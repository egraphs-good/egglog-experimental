//! Runtime-configurable extraction costs.
//!
//! Wrap datatype or constructor declarations in `with-dynamic-cost` to create
//! a cost table for each extractable constructor. `set-cost` updates a node's
//! cost, and the replacement `extract` command reads those costs:
//!
//! ```text
//! (with-dynamic-cost
//!   (datatype Math (Num i64) (Add Math Math)))
//! (set-cost (Num 1) 100)
//! (extract (Num 1))
//! ```
//!
//! Nodes without an assigned dynamic cost retain their normal tree-additive
//! cost. Costs must be non-negative.

use crate::{
    Error,
    effsafe_extract::Roots,
    greedy_dag_extract::{Extractor, extract_best_greedy_dag, split_trailing_extractor},
    multi_extract::variant_extractor,
};
use egglog::{
    ArcSort, CommandOutput, EGraph, Enode, Read, TermId, UserDefinedCommand, Value,
    ast::*,
    extract::{DEFAULT_COST_MODEL, DagCostModel, DefaultCost, TreeCostModelFromDag},
    span,
    util::FreshGen,
};
use egglog_ast::span::Span;
use std::sync::Arc;

/// Registers `with-dynamic-cost`, `set-cost`, and the dynamic-cost `extract`
/// command on an e-graph.
///
/// [`new_experimental_egraph`](crate::new_experimental_egraph) calls this
/// automatically.
pub fn add_set_cost(egraph: &mut EGraph) {
    egraph
        .parser
        .add_command_macro(Arc::new(SetCostDeclarations));
    egraph.parser.add_action_macro(Arc::new(SetCost));
    egraph
        .add_command("extract".into(), Arc::new(CustomExtract))
        .unwrap();
}

struct SetCost;

impl Macro<Vec<Action>> for SetCost {
    fn name(&self) -> &str {
        "set-cost"
    }

    fn parse(
        &self,
        args: &[Sexp],
        span: Span,
        parser: &mut Parser,
    ) -> Result<Vec<Action>, ParseError> {
        match args {
            [call, value] => {
                let (func, args, call_span) = call.expect_call("table lookup")?;
                let cost_table_name = get_cost_table_name(func);
                let args = map_fallible(args, parser, Parser::parse_expr)?;
                let value = parser.parse_expr(value)?;

                let vs = (0..args.len())
                    .map(|_| parser.symbol_gen.fresh("set_cost_var"))
                    .collect::<Vec<_>>();
                let (args, mut actions): (Vec<Expr>, Vec<Action>) = vs
                    .into_iter()
                    .zip(args)
                    .map(|(v, e)| {
                        let span = e.span().clone();
                        (Expr::Var(span.clone(), v.clone()), Action::Let(span, v, e))
                    })
                    .unzip();

                // We don't create costs for nodes that don't exist.
                actions.push(Action::Expr(
                    span.clone(),
                    Expr::Call(call_span.clone(), func.to_owned(), args.clone()),
                ));
                actions.push(Action::Set(span, cost_table_name, args, value));
                Ok(actions)
            }
            _ => Err(ParseError(
                span,
                "usage: (set-cost (<table name> <expr>*) <expr>)".to_string(),
            )),
        }
    }
}

struct SetCostDeclarations;

impl Macro<Vec<Command>> for SetCostDeclarations {
    fn name(&self) -> &str {
        "with-dynamic-cost"
    }

    fn parse(
        &self,
        decls: &[Sexp],
        span: Span,
        parser: &mut Parser,
    ) -> Result<Vec<Command>, ParseError> {
        // Each argument must expand to a datatype or constructor declaration.
        // Other macros (`:regions`, say) may expand a declaration into extra
        // commands; those pass through unchanged.
        let mut expanded: Vec<Command> = vec![];
        for decl in decls {
            let commands = parser.parse_command(decl)?;
            if !commands.iter().any(|c| {
                matches!(
                    c,
                    Command::Datatype { .. }
                        | Command::Datatypes { .. }
                        | Command::Constructor { .. }
                )
            }) {
                return Err(ParseError(
                    span,
                    "Expect a datatype declaration".to_string(),
                ));
            }
            expanded.extend(commands);
        }
        let mut cost_table_commands = vec![];
        for decl in expanded.iter() {
            match decl {
                Command::Datatype { variants, .. } => {
                    let commands = generate_cost_table_commands_from_variants(variants);
                    cost_table_commands.extend(commands);
                }
                Command::Datatypes { datatypes, .. } => {
                    let commands =
                        datatypes.iter().flat_map(
                            |(_span, _name, subdatatypes)| match subdatatypes {
                                Subdatatypes::Variants(variants) => {
                                    generate_cost_table_commands_from_variants(variants)
                                }
                                Subdatatypes::NewSort(..) => vec![],
                            },
                        );
                    cost_table_commands.extend(commands);
                }
                Command::Constructor {
                    name,
                    schema,
                    span,
                    unextractable,
                    ..
                } => {
                    if !*unextractable {
                        let cost_table_name = get_cost_table_name(name);
                        let mut cost_table_schema = schema.clone();
                        cost_table_schema.output = "i64".into();
                        cost_table_commands.push(Command::Function {
                            span: span.clone(),
                            name: cost_table_name,
                            schema: cost_table_schema,
                            merge: None,
                            hidden: false,
                            let_binding: false,
                            term_constructor: None,
                            unextractable: false,
                        });
                    }
                }
                _ => {}
            }
        }
        let mut commands = expanded;
        commands.extend(cost_table_commands);
        Ok(commands)
    }
}

fn generate_cost_table_commands_from_variants(variants: &[Variant]) -> Vec<Command> {
    variants
        .iter()
        .map(|v| {
            let cost_table_name = get_cost_table_name(&v.name);
            let cost_table_schema = Schema::new(v.types.clone(), "i64".into());

            Command::Function {
                span: v.span.clone(),
                name: cost_table_name,
                schema: cost_table_schema,
                merge: None,
                hidden: false,
                let_binding: false,
                term_constructor: None,
                unextractable: false,
            }
        })
        .collect::<Vec<_>>()
}

fn get_cost_table_name(name: &str) -> String {
    format!("cost_table_{name}")
}

fn map_fallible<T>(
    slice: &[Sexp],
    parser: &mut Parser,
    func: impl Fn(&mut Parser, &Sexp) -> Result<T, ParseError>,
) -> Result<Vec<T>, ParseError> {
    slice
        .iter()
        .map(|sexp| func(parser, sexp))
        .collect::<Result<_, _>>()
}

/// An extraction cost model that reads costs assigned by `set-cost`.
///
/// It falls back to the marginal costs used by [`DEFAULT_COST_MODEL`] for
/// constructors without an assigned dynamic cost. Use this model for custom
/// extractors that should agree with this crate's replacement `extract`
/// command.
#[derive(Clone)]
pub struct DynamicCostModel;

impl DagCostModel<DefaultCost> for DynamicCostModel {
    fn base_value_cost(&self, egraph: &EGraph, sort: &ArcSort, value: Value) -> DefaultCost {
        DagCostModel::base_value_cost(&DEFAULT_COST_MODEL.0, egraph, sort, value)
    }

    fn enode_cost(
        &self,
        egraph: &EGraph,
        func: &egglog::Function,
        enode: &Enode<'_>,
    ) -> DefaultCost {
        let default_cost = || DagCostModel::enode_cost(&DEFAULT_COST_MODEL.0, egraph, func, enode);
        let name = get_cost_table_name(func.name());
        if egraph.get_function(&name).is_some() {
            egraph
                .read(|state| state.lookup(&name, enode.children))
                .ok()
                .flatten()
                .map(|c| {
                    let cost = egraph.value_to_base::<i64>(c);
                    assert!(cost >= 0);
                    cost as DefaultCost
                })
                .unwrap_or_else(default_cost)
        } else {
            default_cost()
        }
    }
}

struct CustomExtract;

impl UserDefinedCommand for CustomExtract {
    fn update(
        &self,
        egraph: &mut EGraph,
        args: &[Expr],
    ) -> Result<Vec<CommandOutput>, egglog::Error> {
        let (args, include_subsumed) = crate::effsafe_extract::split_include_subsumed(args);
        let (args, extractor) = split_trailing_extractor(args)?;
        if include_subsumed && extractor != Extractor::Effsafe {
            return Err(Error::ParseError(ParseError(
                span!(),
                ":include-subsumed is only supported with :extractor effsafe".into(),
            )));
        }
        let (expr, variants) = match args {
            [] => {
                return Err(Error::ParseError(ParseError(
                    span!(),
                    "extract expects an expression and optional variant count".into(),
                )));
            }
            [expr] => (expr, None),
            [expr, variants] => (expr, Some(variants)),
            [_, _, extra, ..] => {
                return Err(Error::ParseError(ParseError(
                    extra.span(),
                    "extract expects an expression, optional variant count, and optional :extractor"
                        .into(),
                )));
            }
        };

        let (sort, value) = egraph.eval_expr(expr)?;
        let n = variants.map(|arg| egraph.eval_expr(arg)).transpose()?;
        let n = if let Some(nv) = n {
            // TODO: egglog does not yet support u64
            if nv.0.name() != "i64" {
                let i64sort = egraph.get_arcsort_by(|s| s.name() == "i64");
                return Err(egglog::Error::TypeError(egglog::TypeError::Mismatch {
                    expr: variants.unwrap().clone(),
                    expected: i64sort,
                    actual: nv.0,
                }));
            }
            egraph.value_to_base::<i64>(nv.1)
        } else {
            0
        };

        if n < 0 {
            return Err(Error::ParseError(ParseError(
                variants.unwrap().span(),
                "Cannot extract negative number of variants".into(),
            )));
        }

        let roots = vec![(sort, value)];

        if extractor == Extractor::Effsafe {
            if n != 0 {
                return Err(Error::ParseError(ParseError(
                    variants.unwrap().span(),
                    "effect-safe extraction does not support variants".into(),
                )));
            }
            let output = crate::effsafe_extract::extract_with_options(
                egraph,
                include_subsumed,
                &Roots::Values(roots),
                None,
            )?;
            let term = output.terms[0];
            let cost = output.costs[0];
            log::info!(
                "extracted effect-safely with cost {cost}: {}",
                output.termdag.to_string(term)
            );
            return Ok(vec![CommandOutput::ExtractBest(output.termdag, cost, term)]);
        }

        // Ranked best is exactly the first answer of the same ranked stream.
        let (termdag, best) = if n > 0 || extractor == Extractor::RankedTree {
            let extract = variant_extractor(extractor)?;
            let extracted = extract(egraph, roots, n.max(1), DynamicCostModel)?;
            let mut variants = extracted
                .variants
                .into_iter()
                .next()
                .expect("one root was requested")
                .into_iter();
            if n > 0 {
                let terms: Vec<TermId> = variants.map(|variant| variant.term).collect();
                return Ok(vec![CommandOutput::ExtractVariants(
                    extracted.termdag,
                    terms,
                )]);
            }
            (extracted.termdag, variants.next())
        } else {
            let extracted = if extractor == Extractor::GreedyDag {
                extract_best_greedy_dag(egraph, roots, DynamicCostModel)?
            } else {
                egraph
                    .extract_best_with_cost_model(roots, TreeCostModelFromDag(DynamicCostModel))?
            };
            (
                extracted.termdag,
                extracted
                    .terms
                    .into_iter()
                    .next()
                    .expect("one root was requested"),
            )
        };
        let root =
            best.ok_or_else(|| Error::ExtractError("Unable to find any valid extraction".into()))?;
        if extractor == Extractor::RankedTree {
            // A small shared arena can represent an exponentially large tree.
            log::info!("extracted ranked tree with cost {}", root.cost);
        } else {
            log::info!(
                "extracted with cost {}: {}",
                root.cost,
                termdag.to_string(root.term)
            );
        }
        Ok(vec![CommandOutput::ExtractBest(
            termdag, root.cost, root.term,
        )])
    }
}
