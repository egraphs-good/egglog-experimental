//! Ranked syntax-tree extraction from acyclic constructor e-classes.

use egglog::{
    ArcSort, EGraph, Enode, Error, Function, Read, TermDag, Value,
    ast::FunctionSubtype,
    extract::{DagCostModel, ExtractedTerm, ExtractedTermVariants, MonoidCost},
};
use std::{
    cmp::Reverse,
    collections::{BinaryHeap, HashMap, HashSet},
};

type Key<'g> = (&'g str, Value);
type Answers<C> = Vec<ExtractedTerm<C>>;

// Tuning thresholds only. Both scoring paths evaluate the same monoid fold.
const MIN_ARITY_FOR_PREFIX: usize = 32;
const MIN_SUCCESSORS_FOR_PREFIX: usize = 4;

struct Production<'g, C> {
    name: &'g str,
    cost: C,
    children: Vec<Key<'g>>,
}

enum Visit<'g, C> {
    Enter(&'g ArcSort, Value),
    Finish(Key<'g>, Vec<Production<'g, C>>),
}

/// Returns up to `k` distinct syntax trees per root, cheapest first. Each child
/// occurrence pays its own cost and chooses its own representative. All results
/// reference a single shared term arena.
///
/// Equal costs are ordered by constructor name, stored child values, then the
/// lexicographic vector of child ranks. The order is deterministic for a fixed
/// graph. At most `k` distinct answers are retained per reachable class.
/// With `k == 0`, the result contains one empty group per supplied root.
/// The model must give stable marginal costs and its [`MonoidCost`]
/// combination must be monotone in each argument. The accompanying Lean lemmas
/// cover additive natural costs with saturation and the Cartesian rank order.
///
/// Supports ordinary constructors and primitive leaves. A reachable constructor
/// cycle or container returns an extraction error. Proof mode and encoded view
/// tables are also rejected. Core does not expose the term-only mode flag to
/// extensions; before any view exists, primitive leaves have their usual cost.
pub fn extract_ranked_variants<C: MonoidCost, M: DagCostModel<C>>(
    egraph: &EGraph,
    roots: Vec<(ArcSort, Value)>,
    k: usize,
    cost_model: M,
) -> Result<ExtractedTermVariants<C>, Error> {
    let mut termdag = TermDag::default();
    if k == 0 || roots.is_empty() {
        return Ok(ExtractedTermVariants {
            termdag,
            variants: vec![vec![]; roots.len()],
        });
    }
    let mut constructors: HashMap<&str, Vec<&Function>> = HashMap::new();
    if egraph.are_proofs_enabled() {
        return Err(encoded_graph_error());
    }
    for (_, func) in egraph.functions_iter() {
        if func.term_constructor().is_some() {
            return Err(encoded_graph_error());
        }
        if func.func_type().subtype == FunctionSubtype::Constructor
            && !func.is_hidden()
            && !func.is_unextractable()
        {
            constructors
                .entry(func.func_type().output.name())
                .or_default()
                .push(func);
        }
    }

    // Postorder traversal without recursion on the depth of the input.
    let mut answers = HashMap::new();
    let mut active = HashSet::new();
    let mut stack: Vec<_> = roots.iter().map(|(s, v)| Visit::Enter(s, *v)).collect();
    while let Some(visit) = stack.pop() {
        match visit {
            Visit::Enter(sort, value) => {
                let key = (sort.name(), value);
                if answers.contains_key(&key) {
                    continue;
                }
                if sort.is_container_sort() {
                    return Err(Error::ExtractError(format!(
                        "ranked variants do not support container sort {}",
                        sort.name()
                    )));
                }
                if !sort.is_eq_sort() {
                    let term = egraph.reconstruct_base_value(sort, value, &mut termdag);
                    let cost = cost_model.base_value_cost(egraph, sort, value);
                    answers.insert(key, vec![ExtractedTerm { cost, term }]);
                    continue;
                }
                if !active.insert(key) {
                    return Err(Error::ExtractError(format!(
                        "ranked variants reached a cycle in sort {}",
                        sort.name()
                    )));
                }

                // Release the read guard before invoking cost callbacks. A
                // model such as DynamicCostModel may itself read the e-graph.
                let mut enodes = Vec::new();
                egraph.read(|state| -> Result<(), Error> {
                    for &func in constructors.get(sort.name()).into_iter().flatten() {
                        state.constructor_enodes_for_eclass(func.name(), value, |enode| {
                            if !enode.subsumed {
                                enodes.push((func, enode.children.to_vec(), enode.eclass));
                            }
                        })?;
                    }
                    Ok(())
                })?;
                let mut next = Vec::new();
                let mut rows = Vec::new();
                for (func, values, eclass) in enodes {
                    let enode = Enode {
                        name: func.name(),
                        children: &values,
                        eclass,
                        subsumed: false,
                    };
                    let cost = cost_model.enode_cost(egraph, func, &enode);
                    let children = func
                        .func_type()
                        .input
                        .iter()
                        .zip(values)
                        .map(|(s, v)| {
                            next.push(Visit::Enter(s, v));
                            (s.name(), v)
                        })
                        .collect();
                    rows.push(Production {
                        name: func.name(),
                        cost,
                        children,
                    });
                }
                stack.push(Visit::Finish(key, rows));
                stack.extend(next);
            }
            Visit::Finish(key, mut rows) => {
                let ranked = rank_class(&mut rows, &answers, k, &mut termdag);
                active.remove(&key);
                answers.insert(key, ranked);
            }
        }
    }
    let variants = roots
        .iter()
        .map(|(s, v)| answers[&(s.name(), *v)].clone())
        .collect();
    Ok(ExtractedTermVariants { termdag, variants })
}

fn encoded_graph_error() -> Error {
    Error::ExtractError("ranked variants require an e-graph without term/proof encoding".into())
}

// Merge the sorted Cartesian products. A tuple's unique predecessor
// decrements its first nonzero coordinate. The complete heap key increases
// along this edge, including when costs tie or saturate.
fn rank_class<C: MonoidCost>(
    rows: &mut [Production<'_, C>],
    answers: &HashMap<Key<'_>, Answers<C>>,
    k: usize,
    dag: &mut TermDag,
) -> Answers<C> {
    if k == 1 {
        // Monotonicity makes the all-zero child ranks cheapest in each row.
        // Compare row tie keys directly so even a tie needs no sort or heap.
        let best = rows
            .iter()
            .filter_map(|row| {
                let cost = row
                    .children
                    .iter()
                    .try_fold(row.cost.clone(), |cost, key| {
                        Some(cost.combine(&answers[key].first()?.cost))
                    })?;
                Some((cost, row.name, row.children.as_slice()))
            })
            .min();
        return best
            .into_iter()
            .map(|(cost, name, keys)| {
                let args = keys.iter().map(|key| answers[key][0].term).collect();
                ExtractedTerm {
                    cost,
                    term: dag.app(name.to_owned(), args),
                }
            })
            .collect();
    }
    rows.sort_unstable_by(|a, b| a.name.cmp(b.name).then_with(|| a.children.cmp(&b.children)));
    let children: Vec<Vec<&Answers<C>>> = rows
        .iter()
        .map(|row| row.children.iter().map(|key| &answers[key]).collect())
        .collect();
    let score = |row: usize, ranks: &[usize]| {
        children[row]
            .iter()
            .zip(ranks)
            .fold(rows[row].cost.clone(), |cost, (list, &rank)| {
                cost.combine(&list[rank].cost)
            })
    };
    let mut heap = BinaryHeap::new();
    for (i, lists) in children.iter().enumerate() {
        if lists.iter().all(|list| !list.is_empty()) {
            let ranks = vec![0; lists.len()];
            heap.push(Reverse((score(i, &ranks), i, ranks)));
        }
    }
    let mut seen = HashSet::new();
    let mut result = Vec::new();
    let mut suffixes = Vec::new();
    while let Some(Reverse((cost, i, ranks))) = heap.pop() {
        let lists = &children[i];
        let args = lists
            .iter()
            .zip(&ranks)
            .map(|(list, &rank)| list[rank].term)
            .collect();
        let term = dag.app(rows[i].name.to_owned(), args);
        if seen.insert(term) {
            result.push(ExtractedTerm { cost, term });
            if result.len() == k {
                break;
            }
        }
        // An omitted child rank has k earlier, distinct replacements in
        // that same position. They give k distinct earlier parent trees.
        // Only positions through the first nonzero rank can be advanced.
        let slots = ranks
            .iter()
            .position(|&r| r != 0)
            .map_or(ranks.len(), |d| d + 1);
        let live = |&d: &usize| ranks[d] + 1 < lists[d].len();
        let successor = |d: usize| {
            let mut next = ranks.clone();
            next[d] += 1;
            next
        };
        if lists.len() >= MIN_ARITY_FOR_PREFIX
            && (0..slots)
                .filter(live)
                .nth(MIN_SUCCESSORS_FOR_PREFIX - 1)
                .is_some()
        {
            // For s successors of an m-child row, use at most 2m + 2s
            // combines instead of ms. No inverse is required, even for max.
            suffixes.clear();
            let mut suffix = C::identity();
            for (list, &rank) in lists.iter().zip(&ranks).rev() {
                let next = list[rank].cost.clone().combine(&suffix);
                suffixes.push(suffix);
                suffix = next;
            }
            let mut prefix = rows[i].cost.clone();
            for d in 0..slots {
                if live(&d) {
                    let next_cost = prefix
                        .clone()
                        .combine(&lists[d][ranks[d] + 1].cost)
                        .combine(&suffixes[lists.len() - d - 1]);
                    heap.push(Reverse((next_cost, i, successor(d))));
                }
                prefix = prefix.combine(&lists[d][ranks[d]].cost);
            }
        } else {
            for d in (0..slots).filter(live) {
                let next = successor(d);
                heap.push(Reverse((score(i, &next), i, next)));
            }
        }
    }
    result
}
