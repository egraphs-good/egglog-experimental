use std::{collections::BTreeSet, fmt::Write};

use egglog::{CommandOutput, EGraph, Error, extract::AdditiveCostModel};
use egglog_experimental::{
    DynamicCostModel, MultiExtractOutput, extract_ranked_variants, new_experimental_egraph,
};

fn run(g: &mut EGraph, program: &str) -> Vec<CommandOutput> {
    g.parse_and_run_program(None, program).unwrap()
}

fn aggregate(output: &CommandOutput) -> &MultiExtractOutput {
    let CommandOutput::UserDefined(output) = output else {
        panic!("expected a multi-extract result");
    };
    output.as_ref().as_any().downcast_ref().unwrap()
}

fn group(output: &MultiExtractOutput, index: usize) -> Vec<String> {
    output.terms[index]
        .iter()
        .map(|&term| output.termdag.to_string(term))
        .collect()
}

#[test]
fn issue_300_recovers_all_six_without_changing_default_extraction() {
    let mut g = new_experimental_egraph();
    run(
        &mut g,
        r#"(datatype Axis (AxisIndex i64))
           (datatype Array (Input String) (Sum Array Axis))
           (rewrite (Sum (Sum x (AxisIndex j)) (AxisIndex i))
                    (Sum (Sum x (AxisIndex i)) (AxisIndex (- j 1)))
                    :when ((< i j)))
           (rewrite (Sum (Sum x (AxisIndex j)) (AxisIndex i))
                    (Sum (Sum x (AxisIndex (+ i 1))) (AxisIndex j))
                    :when ((> i j)))
           (let $result (Sum (Sum (Sum (Input "y") (AxisIndex 2)) (AxisIndex 1)) (AxisIndex 0)))
           (run-schedule (saturate (run)))"#,
    );
    let outputs = run(
        &mut g,
        "(multi-extract 6 $result :extractor ranked-tree)
         (extract $result 6 :extractor ranked-tree)
         (multi-extract 6 $result)",
    );
    let [multi, CommandOutput::ExtractVariants(dag, terms), default] = outputs.as_slice() else {
        panic!("expected multi, single, and default results");
    };
    let ranked = group(aggregate(multi), 0);
    assert_eq!(ranked.len(), 6);
    let mut expected = BTreeSet::new();
    for i in 0..3 {
        for j in 0..2 {
            expected.insert(format!(
                r#"(Sum (Sum (Sum (Input "y") (AxisIndex {i})) (AxisIndex {j})) (AxisIndex 0))"#
            ));
        }
    }
    assert_eq!(ranked.iter().cloned().collect::<BTreeSet<_>>(), expected);
    let single: Vec<_> = terms.iter().map(|&id| dag.to_string(id)).collect();
    assert_eq!(single, ranked);
    assert_eq!(aggregate(default).terms[0].len(), 3);
}

#[test]
fn merges_rows_and_independent_child_ranks_at_every_prefix() {
    let mut g = new_experimental_egraph();
    run(
        &mut g,
        "(datatype E (A :cost 1) (B :cost 3) (C :cost 0))
         (union (A) (B)) (union (C) (A)) (subsume (C))
         (datatype Root (Box E :cost 6) (Two E E :cost 1) (Missing :unextractable))
         (union (Box (A)) (Two (A) (A)))",
    );
    let expected = [
        "(Two (A) (A))",
        "(Two (A) (B))",
        "(Two (B) (A))",
        "(Box (A))",
        "(Two (B) (B))",
        "(Box (B))",
    ];
    for k in 1..=expected.len() + 1 {
        let command = format!(
            "(multi-extract {k} :dag (Box (A)) 42 (Missing) (Box (A)) :extractor ranked-tree)"
        );
        let outputs = run(&mut g, &command);
        let multi = aggregate(&outputs[0]);
        assert_eq!(multi.terms.len(), 4);
        assert_eq!(group(multi, 0), expected[..k.min(expected.len())]);
        assert_eq!(group(multi, 1), ["42"]);
        assert!(multi.terms[2].is_empty());
        assert_eq!(multi.terms[3], multi.terms[0]);
        // Repeated roots share each selected variant across groups in the renderer.
        let rendered = multi.to_string();
        assert!(rendered.starts_with("(let ("));
        assert!(rendered.contains("?t0"));
    }
}

#[test]
fn dynamic_cost_applies_at_each_child_occurrence() {
    let mut g = new_experimental_egraph();
    run(
        &mut g,
        "(with-dynamic-cost (datatype E (A :cost 0) (B :cost 0) (C :cost 0) (D :cost 0) (Pair E E)))
         (union (A) (B)) (union (A) (C)) (union (A) (D))",
    );
    let command = "(multi-extract 4 (Pair (A) (A)) :extractor ranked-tree)";
    let before = run(&mut g, command);
    assert_eq!(group(aggregate(&before[0]), 0)[0], "(Pair (A) (A))");
    run(&mut g, "(set-cost (A) 3)");
    let after = run(&mut g, command);
    assert_eq!(
        group(aggregate(&after[0]), 0),
        [
            "(Pair (B) (B))",
            "(Pair (B) (C))",
            "(Pair (B) (D))",
            "(Pair (C) (B))",
        ]
    );
}

#[test]
fn refuses_only_reachable_unsupported_rows() {
    let mut g = new_experimental_egraph();
    run(
        &mut g,
        "(sort V (Vec i64))
         (datatype E (A) (B) (S E) (Lit i64) (Hold V) (Hidden E :unextractable))
         (union (A) (S (A))) (union (B) (Hidden (A)))",
    );
    let outputs = run(
        &mut g,
        "(multi-extract 3 (B) (Lit 42) :extractor ranked-tree)",
    );
    let multi = aggregate(&outputs[0]);
    assert_eq!(group(multi, 0), ["(B)"]);
    assert_eq!(group(multi, 1), ["(Lit 42)"]);
    for (expr, reason) in [("(A)", "cycle"), ("(Hold (vec-of 1))", "container")] {
        let command = format!("(multi-extract 1 (B) {expr} :extractor ranked-tree)");
        let result = g.parse_and_run_program(None, &command);
        assert!(matches!(result, Err(Error::ExtractError(s)) if s.contains(reason)));
    }
}

#[test]
fn depth_68_repeated_children_have_a_bounded_shared_prefix() {
    let mut g = new_experimental_egraph();
    let mut program = "(datatype E (A) (B) (Pair E E)) (union (A) (B)) (let $x0 (A))".to_owned();
    for depth in 1..=68 {
        let prev = depth - 1;
        writeln!(program, "(let $x{depth} (Pair $x{prev} $x{prev}))").unwrap();
    }
    run(&mut g, &program);
    let outputs = run(&mut g, "(multi-extract 4 :dag $x68 :extractor ranked-tree)");
    let result = aggregate(&outputs[0]);
    let terms = &result.terms[0];
    assert_eq!(terms.len(), 4);
    assert_eq!(terms.iter().collect::<BTreeSet<_>>().len(), 4);
    assert!(result.termdag.size() <= 2 + 4 * 68);

    let expr = g.parser.get_expr_from_string(None, "$x68").unwrap();
    let root = g.eval_expr(&expr).unwrap();
    let extracted =
        extract_ranked_variants(&g, vec![root.clone()], 4, AdditiveCostModel::default()).unwrap();
    assert_eq!(extracted.variants[0].len(), 4);
    assert!(extracted.variants[0].iter().all(|v| v.cost == u64::MAX));
    let empty = extract_ranked_variants(&g, vec![root], 0, AdditiveCostModel::default()).unwrap();
    assert!(empty.variants[0].is_empty());
    assert_eq!(empty.termdag.size(), 0);
}

#[test]
fn dag_rendering_preserves_tree_cost_ranking() {
    let mut g = new_experimental_egraph();
    run(
        &mut g,
        "(datatype E (A :cost 2) (B :cost 2) (C :cost 3))
         (datatype Root (Pair E E :cost 1))
         (let $r (Pair (A) (B)))
         (union $r (Pair (C) (C)))",
    );
    let outputs = run(
        &mut g,
        "(extract $r :extractor ranked-tree)
         (extract $r 0 :extractor ranked-tree)
         (multi-extract 2 $r :extractor ranked-tree)
         (multi-extract 2 :dag $r :extractor ranked-tree)
         (multi-extract 1 :dag $r :extractor greedy-dag)",
    );
    for output in &outputs[..2] {
        let CommandOutput::ExtractBest(dag, cost, term) = output else {
            panic!("expected best extraction");
        };
        assert_eq!(*cost, 5);
        assert_eq!(dag.to_string(*term), "(Pair (A) (B))");
    }
    let expected = ["(Pair (A) (B))", "(Pair (C) (C))"];
    for output in &outputs[2..4] {
        assert_eq!(group(aggregate(output), 0), expected);
    }
    assert_eq!(group(aggregate(&outputs[4]), 0), ["(Pair (C) (C))"]);
}

#[test]
fn ranked_tree_is_only_selectable_on_extraction_commands() {
    let mut g = new_experimental_egraph();
    run(&mut g, "(datatype E (A)) (A)");
    for command in [
        "(keep-best \"A\" :extractor ranked-tree)",
        "(print-function A :extractor ranked-tree)",
    ] {
        assert!(matches!(
            g.parse_and_run_program(None, command),
            Err(Error::ParseError(_))
        ));
    }
}

#[test]
fn runtime_cost_lookup_uses_the_actual_enode_children() {
    let mut g = new_experimental_egraph();
    let outputs = run(
        &mut g,
        "(with-dynamic-cost (datatype E (Num i64 :cost 2)))
         (union (Num 1) (Num 2))
         (set-cost (Num 1) 9)
         (set-cost (Num 2) 0)
         (multi-extract 2 (Num 1) :extractor ranked-tree)
         (extract (Num 1) :extractor ranked-tree)",
    );
    let [multi, CommandOutput::ExtractBest(dag, cost, term)] = outputs.as_slice() else {
        panic!("expected multi and best outputs");
    };
    assert_eq!(group(aggregate(multi), 0), ["(Num 2)", "(Num 1)"]);
    assert_eq!(*cost, 1);
    assert_eq!(dag.to_string(*term), "(Num 2)");
}

#[test]
fn standalone_keyword_like_names_remain_positional() {
    let mut g = new_experimental_egraph();
    let outputs = run(
        &mut g,
        "(datatype E (A)) (let :ranked-variants 2)
         (multi-extract 1 (A) :ranked-variants)
         (extract (A) :ranked-variants)",
    );
    let [multi, CommandOutput::ExtractVariants(_, variants)] = outputs.as_slice() else {
        panic!("expected multi and variants outputs");
    };
    assert_eq!(group(aggregate(multi), 1), ["2"]);
    assert_eq!(variants.len(), 1);
}

#[test]
fn public_ranker_rejects_proofs_and_encoded_constructor_views() {
    let mut encoded = EGraph::new_with_term_encoding();
    run(&mut encoded, "(datatype E (A)) (A)");
    for g in [EGraph::new_with_proofs(), encoded] {
        let root = (
            g.get_arcsort_for_value_type::<i64>(),
            g.base_to_value(42_i64),
        );
        let result = extract_ranked_variants(&g, vec![root], 1, AdditiveCostModel::default());
        assert!(
            matches!(result, Err(Error::ExtractError(message)) if message.contains("encoding"))
        );
    }
}

#[test]
fn large_language_limits_keep_small_ranked_results() {
    let mut graph = new_experimental_egraph();
    let outputs = run(
        &mut graph,
        "(datatype E (A) (B))
         (union (A) (B))
         (multi-extract 4294967296 (A) :extractor ranked-tree)
         (extract (A) 4294967296 :extractor ranked-tree)",
    );
    let [multi, CommandOutput::ExtractVariants(dag, terms)] = outputs.as_slice() else {
        panic!("expected both variant outputs");
    };
    assert_eq!(group(aggregate(multi), 0), ["(A)", "(B)"]);
    assert_eq!(terms.len(), 2);
    assert_eq!(dag.to_string(terms[1]), "(B)");
}

#[test]
fn ranked_best_and_positive_prefix_agree_on_ties_and_unproductive_rows() {
    let mut graph = new_experimental_egraph();
    let outputs = run(
        &mut graph,
        "(datatype Leaf (Blocked :unextractable))
         (datatype E (Z i64) (A i64) (Cheap Leaf :cost 0))
         (union (Z 9) (A 3))
         (union (Z 9) (A 2))
         (union (Z 9) (Cheap (Blocked)))
         (extract (Z 9) :extractor ranked-tree)
         (multi-extract 1 (Z 9) :extractor ranked-tree)
         (multi-extract 8 (Z 9) :extractor ranked-tree)",
    );
    let [CommandOutput::ExtractBest(dag, cost, best), one, many] = outputs.as_slice() else {
        panic!("expected best, one-term prefix, and all terms");
    };
    let prefix = group(aggregate(many), 0);
    let mut tied_rows = [
        (graph.base_to_value(2_i64), "(A 2)"),
        (graph.base_to_value(3_i64), "(A 3)"),
    ];
    tied_rows.sort_unstable_by_key(|&(value, _)| value);
    assert_eq!(prefix, [tied_rows[0].1, tied_rows[1].1, "(Z 9)"]);
    assert_eq!(dag.to_string(*best), prefix[0]);
    assert_eq!(*cost, 2);
    assert_eq!(group(aggregate(one), 0), prefix[..1]);
}

#[test]
fn wide_row_keeps_weighted_and_saturated_rank_order() {
    const WIDTH: usize = 40;

    let mut graph = new_experimental_egraph();
    let sort_list = vec!["Bit"; WIDTH].join(" ");
    let zero_children = vec!["(Zero)"; WIDTH].join(" ");
    run(
        &mut graph,
        &format!(
            "(with-dynamic-cost (datatype Bit (Zero :cost 1) (One :cost 2)))
             (datatype Word (Pack {sort_list}))
             (union (Zero) (One))
             (let $word (Pack {zero_children}))"
        ),
    );
    let root = graph.parser.get_expr_from_string(None, "$word").unwrap();
    let root = graph.eval_expr(&root).unwrap();
    let term = |bits: u64| {
        let children = (0..WIDTH)
            .rev()
            .map(|bit| {
                if bits & (1 << bit) == 0 {
                    "(Zero)"
                } else {
                    "(One)"
                }
            })
            .collect::<Vec<_>>();
        format!("(Pack {})", children.join(" "))
    };
    let ranked =
        extract_ranked_variants(&graph, vec![root.clone()], WIDTH + 1, DynamicCostModel).unwrap();
    let expected = std::iter::once(0).chain((0..WIDTH).map(|bit| 1_u64 << bit));
    assert_eq!(ranked.variants[0].len(), WIDTH + 1);
    for (variant, bits) in ranked.variants[0].iter().zip(expected) {
        assert_eq!(
            variant.cost,
            WIDTH as u64 + 1 + u64::from(bits.count_ones())
        );
        assert_eq!(ranked.termdag.to_string(variant.term), term(bits));
    }

    run(
        &mut graph,
        "(set-cost (Zero) 9223372036854775806) (set-cost (One) 9223372036854775807)",
    );
    let ranked = extract_ranked_variants(&graph, vec![root], 16, DynamicCostModel).unwrap();
    assert_eq!(ranked.variants[0].len(), 16);
    for (bits, variant) in ranked.variants[0].iter().enumerate() {
        assert_eq!(variant.cost, u64::MAX);
        assert_eq!(ranked.termdag.to_string(variant.term), term(bits as u64));
    }
}
