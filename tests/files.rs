use std::path::PathBuf;

use egglog::{
    CommandOutput, Error,
    ast::{Command, Expr, sanitize_internal_names},
    extract::TreeCostModelFromDag,
    span,
};
use egglog_experimental::*;
use libtest_mimic::Trial;

#[derive(Clone)]
struct Run {
    path: PathBuf,
    desugar: bool,
}

impl Run {
    fn run(&self) {
        let program = std::fs::read_to_string(&self.path)
            .unwrap_or_else(|err| panic!("Couldn't read {:?}: {:?}", self.path, err));

        if !self.desugar {
            self.test_program(
                self.path.to_str().map(String::from),
                &program,
                "Top level error",
            );
        } else {
            let mut egraph = new_experimental_egraph();
            let resolved = egraph
                .resolve_program(self.path.to_str().map(String::from), &program)
                .unwrap();
            let desugared_str = sanitize_internal_names(&resolved)
                .iter()
                .map(|cmd| cmd.to_string())
                .collect::<Vec<_>>()
                .join("\n");

            self.test_program(
                None,
                &desugared_str,
                "ERROR after parse, to_string, and parse again.",
            );
        }
    }

    fn test_program(&self, filename: Option<String>, program: &str, message: &str) {
        let mut egraph = if self.requires_proofs() {
            // The experimental extensions don't support proofs yet, so run on
            // a plain egglog e-graph, like the web demo does in proof mode.
            EGraph::default().with_proofs_enabled()
        } else {
            new_experimental_egraph()
        };
        let parsed = match egraph.parse_program(filename, program) {
            Ok(parsed) => parsed,
            Err(err) => {
                if !self.should_fail() {
                    panic!("{}: {err}", message)
                }
                return;
            }
        };
        match run_program_with_extract_checks(&mut egraph, parsed) {
            Ok(outputs) => {
                if self.should_fail() {
                    panic!(
                        "Program should have failed! Instead, logged:\n {}",
                        outputs
                            .iter()
                            .map(|output| output.to_string())
                            .collect::<Vec<_>>()
                            .join("\n")
                    );
                } else {
                    for output in outputs {
                        print!("  {}", output);
                    }
                    // Test graphviz dot generation
                    let mut serialized = egraph
                        .serialize(SerializeConfig {
                            max_functions: Some(40),
                            max_calls_per_function: Some(40),
                            ..Default::default()
                        })
                        .egraph;
                    serialized.to_dot();
                    // Also try splitting and inlining
                    serialized.split_classes(|id, _| egraph.from_node_id(id).is_primitive());
                    serialized.inline_leaves();
                    serialized.to_dot();
                }
            }
            Err(err) => {
                if !self.should_fail() {
                    panic!("{}: {err}", message)
                }
            }
        };
    }

    fn into_trial(self) -> Trial {
        let name = self.name().to_string();
        Trial::test(name, move || {
            self.run();
            Ok(())
        })
    }

    fn name(&self) -> impl std::fmt::Display + '_ {
        struct Wrapper<'a>(&'a Run);
        impl std::fmt::Display for Wrapper<'_> {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                let stem = self.0.path.file_stem().unwrap();
                let stem_str = stem.to_string_lossy().replace(['.', '-', ' '], "_");
                write!(f, "{stem_str}")?;
                if self.0.desugar {
                    write!(f, "_resugar")?;
                }
                Ok(())
            }
        }
        Wrapper(self)
    }

    /// Tests in a `proofs` directory (`tests/web-demo/proofs/`) need proofs
    /// enabled, as in egglog's own test suite.
    fn requires_proofs(&self) -> bool {
        self.path.parent().unwrap().ends_with("proofs")
    }

    fn should_fail(&self) -> bool {
        self.path.to_string_lossy().contains("fail-typecheck")
    }
}

fn run_program_with_extract_checks(
    egraph: &mut EGraph,
    program: Vec<Command>,
) -> Result<Vec<CommandOutput>, Error> {
    let mut outputs = Vec::new();

    for command in program {
        let extract = extract_command_parts(&command);
        // Validate from the same pre-command state without letting test
        // instrumentation mutate the program's real e-graph.
        let mut validation_egraph = extract.as_ref().map(|_| egraph.clone());
        let command_outputs = egraph.run_program(vec![command])?;

        let Some(extract) = extract else {
            outputs.extend(command_outputs);
            continue;
        };

        validate_extract_outputs(
            validation_egraph.as_mut().unwrap(),
            &extract,
            &command_outputs,
        )?;
        outputs.extend(command_outputs);
    }

    Ok(outputs)
}

struct ExtractCheck {
    root: Expr,
    variants: Option<Expr>,
    use_greedy_dag: bool,
}

fn extract_command_parts(command: &Command) -> Option<ExtractCheck> {
    match command {
        Command::UserDefined(_, name, args) if name == "extract" => {
            let use_greedy_dag = matches!(
                args.last_chunk::<2>(),
                Some([Expr::Var(_, keyword), Expr::Var(..)]) if keyword == ":extractor"
            );
            let positional = if use_greedy_dag {
                args.get(..args.len() - 2)?
            } else {
                args
            };
            match positional {
                [root] => Some(ExtractCheck {
                    root: root.clone(),
                    variants: None,
                    use_greedy_dag,
                }),
                [root, variants] => Some(ExtractCheck {
                    root: root.clone(),
                    variants: Some(variants.clone()),
                    use_greedy_dag,
                }),
                _ => None,
            }
        }
        _ => None,
    }
}

fn validate_extract_outputs(
    egraph: &mut EGraph,
    extract: &ExtractCheck,
    requested_outputs: &[CommandOutput],
) -> Result<(), Error> {
    // Evaluate the potentially stateful root exactly once, then invoke the
    // opposite extractor directly so both algorithms see that same value.
    let (root_sort, root_value) = egraph.eval_expr(&extract.root)?;
    let nvariants = if let Some(variants) = &extract.variants {
        let (_, value) = egraph.eval_expr(variants)?;
        usize::try_from(egraph.value_to_base::<i64>(value)).map_err(|_| {
            Error::ExtractError("extract variant count must be nonnegative".to_owned())
        })?
    } else {
        0
    };

    let requested_exprs = extracted_exprs(requested_outputs)?;
    let roots = vec![(root_sort.clone(), root_value)];
    let paired_exprs = if nvariants == 0 {
        let extracted = if extract.use_greedy_dag {
            egraph.extract_best_with_cost_model(roots, TreeCostModelFromDag(DynamicCostModel))?
        } else {
            extract_best_greedy_dag(egraph, roots, DynamicCostModel)?
        };
        let root = extracted
            .terms
            .into_iter()
            .next()
            .expect("one root was requested")
            .ok_or_else(|| Error::ExtractError("paired extractor returned no term".to_owned()))?;
        vec![extracted.termdag.term_to_expr(&root.term, span!())]
    } else {
        let extracted = if extract.use_greedy_dag {
            egraph.extract_variants_with_cost_model(
                roots,
                nvariants,
                TreeCostModelFromDag(DynamicCostModel),
            )?
        } else {
            extract_variants_greedy_dag(egraph, roots, nvariants, DynamicCostModel)?
        };
        let variants = extracted
            .variants
            .into_iter()
            .next()
            .expect("one root was requested");
        variants
            .into_iter()
            .map(|variant| extracted.termdag.term_to_expr(&variant.term, span!()))
            .collect()
    };

    if requested_exprs.is_empty() != paired_exprs.is_empty() {
        return Err(Error::ExtractError(
            "only one extractor returned variants for the requested root".to_owned(),
        ));
    }

    for extracted_expr in requested_exprs.iter().chain(&paired_exprs) {
        let (extracted_sort, extracted_value) = egraph.eval_expr(extracted_expr)?;
        if root_sort.name() != extracted_sort.name() || root_value != extracted_value {
            return Err(Error::ExtractError(format!(
                "extractor returned a term unequal to the requested root: root {:?}, extracted {extracted_expr:?}",
                extract.root
            )));
        }
    }

    Ok(())
}

fn extracted_exprs(outputs: &[CommandOutput]) -> Result<Vec<Expr>, Error> {
    let mut saw_extract = false;
    let mut extracted = Vec::new();
    for output in outputs {
        match output {
            CommandOutput::ExtractBest(termdag, _cost, term) => {
                extracted.push(termdag.term_to_expr(term, span!()));
                saw_extract = true;
            }
            CommandOutput::ExtractVariants(termdag, terms) => {
                for term in terms {
                    extracted.push(termdag.term_to_expr(term, span!()));
                }
                saw_extract = true;
            }
            _ => {}
        }
    }
    if saw_extract {
        Ok(extracted)
    } else {
        Err(Error::ExtractError(
            "extract command should produce an extract output".to_owned(),
        ))
    }
}

fn generate_tests(glob: &str) -> Vec<Trial> {
    let mut trials = vec![];
    let mut push_trial = |run: Run| trials.push(run.into_trial());

    for entry in glob::glob(glob).unwrap() {
        let run = Run {
            path: entry.unwrap().clone(),
            desugar: false,
        };
        // let should_fail = run.should_fail();

        push_trial(run.clone());

        // Temporarily removed due to egglog changes. TODO: uncomment once egglog desugar is fixed
        // if !should_fail {
        //     push_trial(Run {
        //         desugar: true,
        //         ..run.clone()
        //     });
        // }
    }

    trials
}

fn main() {
    let args = libtest_mimic::Arguments::from_args();
    let tests = generate_tests("tests/**/*.egg");
    libtest_mimic::run(&args, tests).exit();
}
