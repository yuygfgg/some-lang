//! Regression corpus for the compiler and interpreter.
//!
//! Every `.lang` file under `tests/cases/regression/` has one manifest row below.
//! Accepted cases assert the real acceptance path: source compilation, `main`
//! checking, deterministic MIR rendering, execution, and (where useful) the
//! numeric result of an independently executed compute body. Rejected cases
//! assert a structured diagnostic class and the pipeline stage that rejected
//! them. Known unimplemented surface features are recorded explicitly instead
//! of being mistaken for language conformance.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::diagnostic::{Diagnostic, DiagnosticCode, InternalCode, TypeCode};
use some_lang::driver::{
    check_main, compile_mir_test_source, dump_program, execute_checked, CheckedProgram,
    CompiledProgram, SomeLangDriver, EXIT_SOURCE_ABORT, EXIT_SUCCESS,
};
use some_lang::dump::DumpMode;
use some_lang::ids::{BodyId, Span, TypeId};
use some_lang::runtime::{
    ExecutionLimits, ExecutionOutcome, FieldLayout, Machine, ObservedValue, ParseI64Layout,
    RecordLayout, RuntimeLayouts, RuntimePrelude, RuntimeProgram, VariantLayout,
};
use some_lang::source::SourceMap;
use some_lang::types::definitions::{Definitions, TypeDefKind};
use some_lang::types::{IntType, TypeKind};

const CORPUS_ROOT: &str = "tests/cases/regression";

// ---------------------------------------------------------------------------
// Manifest
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
enum Expectation {
    Valid {
        compute: Option<Compute>,
    },
    /// A valid program whose `main` output and termination are part of the
    /// contract. Both the library execution path and the CLI exit code are
    /// asserted, and execution is repeated to prove stdout is deterministic.
    ValidRun {
        compute: Option<Compute>,
        run: RunExpectation,
    },
    Invalid {
        stage: Stage,
        class: RejectClass,
        needle: Option<&'static str>,
    },
    /// A source construct whose syntax is specified but whose lowering is
    /// explicitly deferred. The row records the contract: a structured
    /// unsupported-feature diagnostic (and, for new rows, the expected CLI exit
    /// code). A current rejection that uses a different class is a finding,
    /// not a reason to weaken the expectation.
    UnsupportedExpected {
        stage: Stage,
        class: RejectClass,
        needle: Option<&'static str>,
        /// The CLI exit code required by the unsupported-feature contract.
        /// `None` records a development diagnostic whose CLI class is not part
        /// of the unsupported-feature contract.
        exit: Option<i32>,
        note: &'static str,
    },
}

#[derive(Clone, Copy, Debug)]
struct Compute {
    function: &'static str,
    expected: Computed,
}

#[derive(Clone, Copy, Debug)]
enum Computed {
    I64(u64),
}

#[derive(Clone, Copy, Debug)]
struct RunExpectation {
    stdout: &'static [u8],
    outcome: RunOutcome,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RunOutcome {
    Return,
    Abort,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stage {
    Compile,
    Check,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RejectClass {
    Syntax,
    Type,
    Capability,
    ResourceLimit,
    MissingMain,
    Unsupported,
    Internal,
}

#[derive(Clone, Copy, Debug)]
struct Case {
    id: &'static str,
    path: &'static str,
    expectation: Expectation,
}

#[derive(Clone, Debug)]
struct CaseFailure {
    class: &'static str,
    category: String,
    span_text: String,
    reason: String,
}

impl CaseFailure {
    fn new(class: &'static str, reason: impl Into<String>) -> Self {
        Self {
            class,
            category: "n/a".to_owned(),
            span_text: "n/a".to_owned(),
            reason: reason.into(),
        }
    }

    fn from_diagnostics(
        class: &'static str,
        reason: impl Into<String>,
        text: &str,
        diagnostics: &[Diagnostic],
    ) -> Self {
        let category = if diagnostics.is_empty() {
            "none".to_owned()
        } else {
            diagnostics
                .iter()
                .map(|diagnostic| diagnostic.code.code())
                .collect::<Vec<_>>()
                .join(",")
        };
        let span_text = diagnostics
            .first()
            .map(|diagnostic| span_text(text, diagnostic.primary))
            .unwrap_or_else(|| "<none>".to_owned());
        Self {
            class,
            category,
            span_text,
            reason: reason.into(),
        }
    }

    fn render(&self) -> String {
        format!(
            "[{}] {} [category={}; primary span={:?}]",
            self.class, self.reason, self.category, self.span_text
        )
    }
}

fn expectation_class(expectation: &Expectation) -> &'static str {
    match expectation {
        Expectation::Valid { .. } => "valid",
        Expectation::ValidRun { .. } => "valid_run",
        Expectation::Invalid { .. } => "invalid",
        Expectation::UnsupportedExpected { .. } => "unsupported",
    }
}

const MANIFEST: &[Case] = &[
    // Exact valid programs required by the corpus brief.
    Case {
        id: "valid/touch1",
        path: "valid/touch1.lang",
        expectation: Expectation::Valid { compute: None },
    },
    Case {
        id: "valid/refcall",
        path: "valid/refcall.lang",
        expectation: Expectation::Valid { compute: None },
    },
    Case {
        id: "valid/reuse3",
        path: "valid/reuse3.lang",
        expectation: Expectation::Valid { compute: None },
    },
    Case {
        id: "valid/reuse4",
        path: "valid/reuse4.lang",
        expectation: Expectation::Valid { compute: None },
    },
    Case {
        id: "valid/reuse2",
        path: "valid/reuse2.lang",
        expectation: Expectation::Valid { compute: None },
    },
    Case {
        id: "valid/set2",
        path: "valid/set2.lang",
        expectation: Expectation::Valid { compute: None },
    },
    // Additional valid surface and execution cases.
    Case {
        id: "valid/arithmetic_assign",
        path: "valid/arithmetic_assign.lang",
        expectation: Expectation::Valid {
            compute: Some(Compute {
                function: "compute",
                expected: Computed::I64(42),
            }),
        },
    },
    Case {
        id: "valid/if_else",
        path: "valid/if_else.lang",
        expectation: Expectation::Valid {
            compute: Some(Compute {
                function: "compute",
                expected: Computed::I64(42),
            }),
        },
    },
    Case {
        id: "valid/while_sum",
        path: "valid/while_sum.lang",
        expectation: Expectation::Valid {
            compute: Some(Compute {
                function: "compute",
                expected: Computed::I64(15),
            }),
        },
    },
    Case {
        id: "valid/move_vacancy",
        path: "valid/move_vacancy.lang",
        expectation: Expectation::Valid { compute: None },
    },
    Case {
        id: "valid/shared_ref_copy",
        path: "valid/shared_ref_copy.lang",
        expectation: Expectation::Valid { compute: None },
    },
    Case {
        id: "valid/tuple_projection",
        path: "valid/tuple_projection.lang",
        expectation: Expectation::Valid { compute: None },
    },
    Case {
        id: "valid/struct_construct_field",
        path: "valid/struct_construct_field.lang",
        expectation: Expectation::Valid {
            compute: Some(Compute {
                function: "compute",
                expected: Computed::I64(42),
            }),
        },
    },
    Case {
        id: "valid/enum_match_exhaustive",
        path: "valid/enum_match_exhaustive.lang",
        expectation: Expectation::Valid {
            compute: Some(Compute {
                function: "compute",
                expected: Computed::I64(42),
            }),
        },
    },
    Case {
        id: "valid/struct_pattern_destructure",
        path: "valid/struct_pattern_destructure.lang",
        expectation: Expectation::Valid {
            compute: Some(Compute {
                function: "compute",
                expected: Computed::I64(42),
            }),
        },
    },
    Case {
        id: "valid/boolean_match",
        path: "valid/boolean_match.lang",
        expectation: Expectation::Valid {
            compute: Some(Compute {
                function: "compute",
                expected: Computed::I64(42),
            }),
        },
    },
    Case {
        id: "valid/generic_identity",
        path: "valid/generic_identity.lang",
        expectation: Expectation::Valid {
            compute: Some(Compute {
                function: "compute",
                expected: Computed::I64(42),
            }),
        },
    },
    Case {
        id: "valid/direct_calls_nested",
        path: "valid/direct_calls_nested.lang",
        expectation: Expectation::Valid {
            compute: Some(Compute {
                function: "compute",
                expected: Computed::I64(42),
            }),
        },
    },
    Case {
        id: "valid/recursion_factorial",
        path: "valid/recursion_factorial.lang",
        expectation: Expectation::Valid {
            compute: Some(Compute {
                function: "compute",
                expected: Computed::I64(120),
            }),
        },
    },
    Case {
        id: "valid/mutual_recursion",
        path: "valid/mutual_recursion.lang",
        expectation: Expectation::Valid {
            compute: Some(Compute {
                function: "compute",
                expected: Computed::I64(42),
            }),
        },
    },
    Case {
        id: "valid/early_return_cleanup",
        path: "valid/early_return_cleanup.lang",
        expectation: Expectation::Valid {
            compute: Some(Compute {
                function: "compute",
                expected: Computed::I64(42),
            }),
        },
    },
    Case {
        id: "valid/try_ok",
        path: "valid/try_ok.lang",
        expectation: Expectation::Valid {
            compute: Some(Compute {
                function: "compute",
                expected: Computed::I64(6),
            }),
        },
    },
    Case {
        id: "valid/try_err",
        path: "valid/try_err.lang",
        expectation: Expectation::Valid {
            compute: Some(Compute {
                function: "compute",
                expected: Computed::I64(42),
            }),
        },
    },
    Case {
        id: "valid/short_circuit",
        path: "valid/short_circuit.lang",
        expectation: Expectation::Valid {
            compute: Some(Compute {
                function: "compute",
                expected: Computed::I64(0),
            }),
        },
    },
    Case {
        id: "valid/block_scoping_shadowing",
        path: "valid/block_scoping_shadowing.lang",
        expectation: Expectation::Valid {
            compute: Some(Compute {
                function: "compute",
                expected: Computed::I64(42),
            }),
        },
    },
    Case {
        id: "valid/drop_order",
        path: "valid/drop_order.lang",
        expectation: Expectation::Valid { compute: None },
    },
    // Output-producing programs. `stdout` is compared byte-for-byte and the
    // execution is repeated to ensure the output stream is deterministic.
    Case {
        id: "valid_run/print_hello",
        path: "valid_run/print_hello.lang",
        expectation: Expectation::ValidRun {
            compute: None,
            run: RunExpectation {
                stdout: b"hello",
                outcome: RunOutcome::Return,
            },
        },
    },
    Case {
        id: "valid_run/print_escapes",
        path: "valid_run/print_escapes.lang",
        expectation: Expectation::ValidRun {
            compute: None,
            run: RunExpectation {
                stdout: b"line1\nline2\ttab\\slash\"quote\r",
                outcome: RunOutcome::Return,
            },
        },
    },
    Case {
        id: "valid_run/print_i64_extremes",
        path: "valid_run/print_i64_extremes.lang",
        expectation: Expectation::ValidRun {
            compute: None,
            run: RunExpectation {
                stdout: b"-7 -9223372036854775808",
                outcome: RunOutcome::Return,
            },
        },
    },
    Case {
        id: "valid_run/print_combined",
        path: "valid_run/print_combined.lang",
        expectation: Expectation::ValidRun {
            compute: None,
            run: RunExpectation {
                stdout: b"a42\n",
                outcome: RunOutcome::Return,
            },
        },
    },
    Case {
        id: "valid_run/string_copy",
        path: "valid_run/string_copy.lang",
        expectation: Expectation::ValidRun {
            compute: None,
            run: RunExpectation {
                stdout: b"leftleftright",
                outcome: RunOutcome::Return,
            },
        },
    },
    Case {
        id: "valid_run/abort_exit_three",
        path: "valid_run/abort_exit_three.lang",
        expectation: Expectation::ValidRun {
            compute: None,
            run: RunExpectation {
                stdout: b"before abort",
                outcome: RunOutcome::Abort,
            },
        },
    },
    Case {
        id: "valid_run/array_literal",
        path: "valid_run/array_literal.lang",
        expectation: Expectation::ValidRun {
            compute: None,
            run: RunExpectation {
                stdout: b"42",
                outcome: RunOutcome::Return,
            },
        },
    },
    Case {
        id: "valid_run/array_intrinsics",
        path: "valid_run/array_intrinsics.lang",
        expectation: Expectation::ValidRun {
            compute: None,
            run: RunExpectation {
                stdout: b"3 2 1 2 0",
                outcome: RunOutcome::Return,
            },
        },
    },
    Case {
        id: "valid_run/for_range",
        path: "valid_run/for_range.lang",
        expectation: Expectation::ValidRun {
            compute: None,
            run: RunExpectation {
                stdout: b"15",
                outcome: RunOutcome::Return,
            },
        },
    },
    Case {
        id: "valid_run/boxed",
        path: "valid_run/boxed.lang",
        expectation: Expectation::ValidRun {
            compute: None,
            run: RunExpectation {
                stdout: b"42",
                outcome: RunOutcome::Return,
            },
        },
    },
    // `parse_i64` Ok/Err source paths also run end-to-end through the CLI in
    // `regression_runtime_intrinsics`; these corpus rows additionally pin the
    // defined results through the independent compute-body path.
    Case {
        id: "valid/parse_i64_ok",
        path: "valid/parse_i64_ok.lang",
        expectation: Expectation::Valid {
            compute: Some(Compute {
                function: "compute",
                expected: Computed::I64(42),
            }),
        },
    },
    Case {
        id: "valid/parse_i64_err",
        path: "valid/parse_i64_err.lang",
        expectation: Expectation::Valid {
            compute: Some(Compute {
                function: "compute",
                expected: Computed::I64(7),
            }),
        },
    },
    // Rejected programs.
    Case {
        id: "invalid/parse_error",
        path: "invalid/parse_error.lang",
        expectation: Expectation::Invalid {
            stage: Stage::Compile,
            class: RejectClass::Syntax,
            needle: Some("expected an expression"),
        },
    },
    Case {
        id: "invalid/duplicate_declaration",
        path: "invalid/duplicate_declaration.lang",
        expectation: Expectation::Invalid {
            stage: Stage::Compile,
            class: RejectClass::Type,
            needle: Some("duplicate value name"),
        },
    },
    Case {
        id: "invalid/unknown_type",
        path: "invalid/unknown_type.lang",
        expectation: Expectation::Invalid {
            stage: Stage::Compile,
            class: RejectClass::Type,
            needle: Some("unknown type"),
        },
    },
    Case {
        id: "invalid/type_mismatch",
        path: "invalid/type_mismatch.lang",
        expectation: Expectation::Invalid {
            stage: Stage::Compile,
            class: RejectClass::Type,
            needle: Some("type mismatch"),
        },
    },
    Case {
        id: "invalid/nonexhaustive_match",
        path: "invalid/nonexhaustive_match.lang",
        expectation: Expectation::Invalid {
            stage: Stage::Compile,
            class: RejectClass::Type,
            needle: Some("non-exhaustive match"),
        },
    },
    Case {
        id: "invalid/unreachable_match_arm",
        path: "invalid/unreachable_match_arm.lang",
        expectation: Expectation::Invalid {
            stage: Stage::Compile,
            class: RejectClass::Type,
            needle: Some("unreachable match arm"),
        },
    },
    Case {
        id: "invalid/duplicate_record_field",
        path: "invalid/duplicate_record_field.lang",
        expectation: Expectation::Invalid {
            stage: Stage::Compile,
            class: RejectClass::Type,
            needle: Some("duplicate field"),
        },
    },
    Case {
        id: "invalid/unknown_record_field",
        path: "invalid/unknown_record_field.lang",
        expectation: Expectation::Invalid {
            stage: Stage::Compile,
            class: RejectClass::Type,
            needle: Some("unknown field"),
        },
    },
    Case {
        id: "invalid/try_on_option",
        path: "invalid/try_on_option.lang",
        expectation: Expectation::Invalid {
            stage: Stage::Compile,
            class: RejectClass::Type,
            needle: Some("requires a Result operand"),
        },
    },
    Case {
        id: "invalid/try_in_gen",
        path: "invalid/try_in_gen.lang",
        expectation: Expectation::Invalid {
            stage: Stage::Compile,
            class: RejectClass::Type,
            needle: Some("cannot be used in a generator body"),
        },
    },
    Case {
        id: "invalid/use_after_move_exclusive_ref",
        path: "invalid/use_after_move_exclusive_ref.lang",
        expectation: Expectation::Invalid {
            stage: Stage::Check,
            class: RejectClass::Capability,
            needle: None,
        },
    },
    Case {
        id: "invalid/return_wrong_type",
        path: "invalid/return_wrong_type.lang",
        expectation: Expectation::Invalid {
            stage: Stage::Compile,
            class: RejectClass::Type,
            needle: Some("type mismatch"),
        },
    },
    Case {
        id: "invalid/missing_move_mut_ref",
        path: "invalid/missing_move_mut_ref.lang",
        expectation: Expectation::Invalid {
            stage: Stage::Compile,
            class: RejectClass::Type,
            needle: Some("move required"),
        },
    },
    Case {
        id: "invalid/parameter_duplicate",
        path: "invalid/parameter_duplicate.lang",
        expectation: Expectation::Invalid {
            stage: Stage::Compile,
            class: RejectClass::Type,
            needle: Some("duplicate parameter"),
        },
    },
    Case {
        id: "invalid/missing_main",
        path: "invalid/missing_main.lang",
        expectation: Expectation::Invalid {
            stage: Stage::Check,
            class: RejectClass::MissingMain,
            needle: Some("no `main`"),
        },
    },
    Case {
        id: "invalid/abort_prior_bad",
        path: "invalid/abort_prior_bad.lang",
        expectation: Expectation::Invalid {
            stage: Stage::Check,
            class: RejectClass::Capability,
            needle: Some("move requires an initialized value"),
        },
    },
    Case {
        id: "invalid/capture_parameter_collision",
        path: "invalid/capture_parameter_collision.lang",
        expectation: Expectation::UnsupportedExpected {
            stage: Stage::Compile,
            class: RejectClass::Type,
            needle: Some("not implemented"),
            exit: None,
            note: "the resolver reports the capture/parameter collision as T001, and the subsequent closure lowering recovery is the structured I003 not-implemented diagnostic",
        },
    },
    Case {
        id: "valid/closure_direct_call",
        path: "valid/closure_direct_call.lang",
        expectation: Expectation::Valid { compute: None },
    },
    Case {
        id: "valid/closure_indirect_call",
        path: "valid/closure_indirect_call.lang",
        expectation: Expectation::Valid { compute: None },
    },
    Case {
        id: "valid/for_loop",
        path: "valid/for_loop.lang",
        expectation: Expectation::Valid { compute: None },
    },
    Case {
        id: "valid/generator_construct",
        path: "valid/generator_construct.lang",
        expectation: Expectation::Valid { compute: None },
    },
    Case {
        id: "valid/matrix",
        path: "valid/matrix.lang",
        expectation: Expectation::Valid { compute: None },
    },
    Case {
        id: "valid/split_at",
        path: "valid/split_at.lang",
        expectation: Expectation::Valid { compute: None },
    },
    // The matrix example is a full check/run case with deterministic stdout.
    Case {
        id: "valid_run/row_pipeline",
        path: "valid_run/row_pipeline.lang",
        expectation: Expectation::ValidRun {
            compute: None,
            run: RunExpectation {
                stdout: include_bytes!("../examples/row_pipeline.stdout"),
                outcome: RunOutcome::Return,
            },
        },
    },
];

// ---------------------------------------------------------------------------
// Case driver
// ---------------------------------------------------------------------------

#[test]
fn regression_corpus() {
    let mut failures = Vec::new();
    let mut passed = 0_usize;

    let discovered = discover_corpus_files();
    let manifest_paths: BTreeSet<String> = MANIFEST
        .iter()
        .map(|case| normalize_path(case.path))
        .collect();

    for missing in discovered.difference(&manifest_paths) {
        let failure = format!("{missing}: fixture exists but is absent from MANIFEST");
        failures.push(failure.clone());
        println!("FAIL manifest {failure}");
    }
    for missing in manifest_paths.difference(&discovered) {
        let failure = format!("{missing}: MANIFEST row names a missing fixture");
        failures.push(failure.clone());
        println!("FAIL manifest {failure}");
    }

    for case in MANIFEST {
        match run_case(case) {
            Ok(()) => {
                passed += 1;
                println!("PASS {}", case.id);
            }
            Err(failure) => {
                println!("FAIL {}\n     {}", case.id, failure.render());
                failures.push(format!("{}: {}", case.id, failure.render()));
            }
        }
    }

    println!(
        "\nregression corpus: {} case(s), {} passed, {} failed",
        MANIFEST.len(),
        passed,
        failures.len()
    );

    if !failures.is_empty() {
        println!("\nFAILURE REPORT");
        for failure in &failures {
            println!("- {failure}");
        }
        panic!("{} regression corpus case(s) failed", failures.len());
    }
}

/// Machine-readable corpus inventory. Each row is tab separated:
/// `CORPUS_CASE`, id, class, status. Failures add a `CORPUS_FAILURE` row with
/// the diagnostic category and primary span text. This test reports rather
/// than gates; `regression_corpus` is the pass/fail gate.
#[test]
fn corpus_summary() {
    use std::collections::BTreeMap;

    let mut counts: BTreeMap<&'static str, (usize, usize)> = BTreeMap::new();
    let mut rows = Vec::new();
    let mut failure_rows = Vec::new();

    for case in MANIFEST {
        let class = expectation_class(&case.expectation);
        let entry = counts.entry(class).or_insert((0, 0));
        entry.0 += 1;
        match run_case(case) {
            Ok(()) => {
                entry.1 += 1;
                rows.push(format!("{}\t{}\tpass", tsv(case.id), class));
            }
            Err(failure) => {
                rows.push(format!("{}\t{}\tfail", tsv(case.id), class));
                failure_rows.push(format!(
                    "{}\t{}\t{}\t{}\t{}",
                    tsv(case.id),
                    class,
                    tsv(&failure.category),
                    tsv(&failure.span_text),
                    tsv(&failure.reason)
                ));
            }
        }
    }

    let total: usize = counts.values().map(|(total, _)| *total).sum();
    let passed: usize = counts.values().map(|(_, passed)| *passed).sum();
    println!(
        "CORPUS_SUMMARY\ttotal={total}\tpassed={passed}\tfailed={}",
        total - passed
    );
    for (class, (class_total, class_passed)) in &counts {
        println!(
            "CORPUS_CLASS\t{class}\ttotal={class_total}\tpassed={class_passed}\tfailed={}",
            class_total - class_passed
        );
    }
    for row in &rows {
        println!("CORPUS_CASE\t{row}");
    }
    for row in &failure_rows {
        println!("CORPUS_FAILURE\t{row}");
    }

    assert_eq!(total, MANIFEST.len(), "every manifest row has one class");
    assert_eq!(
        passed + failure_rows.len(),
        total,
        "every case is either passed or reported as a failure"
    );
}

fn run_case(case: &Case) -> Result<(), CaseFailure> {
    match case.expectation {
        Expectation::Valid { compute } => run_valid(case, compute, None),
        Expectation::ValidRun { compute, run } => run_valid(case, compute, Some(run)),
        Expectation::Invalid {
            stage,
            class,
            needle,
        } => {
            run_invalid(case, stage, class, needle, false)?;
            assert_analysis_dump_hidden(case, "invalid")
        }
        Expectation::UnsupportedExpected {
            stage,
            class,
            needle,
            exit,
            note,
        } => {
            run_invalid(case, stage, class, needle, true).map_err(|mut failure| {
                failure.reason =
                    format!("{}\n     unsupported expectation: {note}", failure.reason);
                failure
            })?;
            if let Some(exit) = exit {
                assert_unsupported_exit(case, exit, "unsupported")?;
            }
            assert_analysis_dump_hidden(case, "unsupported")
        }
    }
}

fn run_valid(
    case: &Case,
    compute: Option<Compute>,
    run: Option<RunExpectation>,
) -> Result<(), CaseFailure> {
    let class = if run.is_some() { "valid_run" } else { "valid" };
    let text = read_fixture(case.path).map_err(|reason| CaseFailure::new(class, reason))?;
    let program = compile_mir_test_source(case.path, &text).map_err(|diagnostics| {
        CaseFailure::from_diagnostics(
            class,
            format!(
                "expected compilation, got {}",
                format_diagnostics(&diagnostics)
            ),
            &text,
            &diagnostics,
        )
    })?;

    let mut first_dump = String::new();
    dump_program(&program, DumpMode::Mir, &mut first_dump)
        .map_err(|error| CaseFailure::new(class, format!("first MIR dump failed: {error:?}")))?;
    let mut second_dump = String::new();
    dump_program(&program, DumpMode::Mir, &mut second_dump)
        .map_err(|error| CaseFailure::new(class, format!("second MIR dump failed: {error:?}")))?;
    if first_dump != second_dump {
        return Err(CaseFailure::new(class, "MIR dump is not deterministic"));
    }
    if first_dump.contains("0x") {
        return Err(CaseFailure::new(
            class,
            "MIR dump contains a pointer-like hexadecimal value",
        ));
    }

    let checked = check_main(program, &AnalysisLimits::default()).map_err(|diagnostics| {
        CaseFailure::from_diagnostics(
            class,
            format!(
                "expected accepted main, got {}",
                format_diagnostics(&diagnostics)
            ),
            &text,
            &diagnostics,
        )
    })?;

    let first_outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    let second_outcome = execute_checked(&checked, ExecutionLimits::unlimited());

    match run {
        Some(run) => {
            let first_output = outcome_output(&first_outcome);
            let second_output = outcome_output(&second_outcome);
            if first_output != second_output {
                return Err(CaseFailure::new(
                    class,
                    format!(
                        "stdout is not deterministic: first {:?}, second {:?}",
                        String::from_utf8_lossy(first_output),
                        String::from_utf8_lossy(second_output)
                    ),
                ));
            }
            if first_output != run.stdout {
                return Err(CaseFailure::new(
                    class,
                    format!(
                        "expected stdout {:?}, got {:?}",
                        String::from_utf8_lossy(run.stdout),
                        String::from_utf8_lossy(first_output)
                    ),
                ));
            }
            match (run.outcome, &first_outcome) {
                (RunOutcome::Return, ExecutionOutcome::Returned { .. }) => {}
                (RunOutcome::Abort, ExecutionOutcome::Aborted { .. }) => {}
                (expected, actual) => {
                    return Err(CaseFailure::new(
                        class,
                        format!(
                            "expected {expected:?} outcome, got {}",
                            describe_outcome(actual)
                        ),
                    ))
                }
            }

            let expected_exit = match run.outcome {
                RunOutcome::Return => EXIT_SUCCESS,
                RunOutcome::Abort => EXIT_SOURCE_ABORT,
            };
            let path = path_text(&fixture_path(case.path));
            let mut sources = SourceMap::new();
            let cli = SomeLangDriver::new(
                &mut sources,
                ["run".to_owned(), "--test-output".to_owned(), path],
            )
            .run();
            if cli.code != expected_exit {
                return Err(CaseFailure::from_diagnostics(
                    class,
                    format!(
                        "CLI run expected exit {expected_exit}, got {} ({})",
                        cli.code,
                        format_diagnostics(&cli.diagnostics)
                    ),
                    &text,
                    &cli.diagnostics,
                ));
            }
            if cli.output != run.stdout {
                return Err(CaseFailure::new(
                    class,
                    format!(
                        "CLI stdout expected {:?}, got {:?}",
                        String::from_utf8_lossy(run.stdout),
                        String::from_utf8_lossy(&cli.output)
                    ),
                ));
            }
        }
        None => {
            if !matches!(first_outcome, ExecutionOutcome::Returned { .. }) {
                return Err(CaseFailure::new(
                    class,
                    format!(
                        "expected main to return normally, got {}",
                        describe_outcome(&first_outcome)
                    ),
                ));
            }
        }
    }

    if let Some(compute) = compute {
        let CheckedProgram { program, .. } = checked;
        let observed = run_compute(program, compute.function)
            .map_err(|reason| CaseFailure::new(class, reason))?;
        match (compute.expected, observed) {
            (Computed::I64(expected), ObservedValue::Integer { ty, bits })
                if ty == IntType::I64 && bits == expected => {}
            (expected, observed) => {
                return Err(CaseFailure::new(
                    class,
                    format!(
                        "compute `{}` expected {expected:?}, observed {observed:?}",
                        compute.function
                    ),
                ))
            }
        }
    }

    Ok(())
}

fn outcome_output(outcome: &ExecutionOutcome) -> &[u8] {
    match outcome {
        ExecutionOutcome::Returned { output, .. }
        | ExecutionOutcome::Aborted { output, .. }
        | ExecutionOutcome::ResourceViolation { output, .. }
        | ExecutionOutcome::Incomplete { output, .. }
        | ExecutionOutcome::Stalled { output, .. }
        | ExecutionOutcome::Unsupported { output, .. }
        | ExecutionOutcome::RuntimeError { output, .. } => output,
    }
}

fn run_invalid(
    case: &Case,
    stage: Stage,
    expected: RejectClass,
    needle: Option<&'static str>,
    unsupported: bool,
) -> Result<(), CaseFailure> {
    let class = if unsupported {
        "unsupported"
    } else {
        "invalid"
    };
    let text = read_fixture(case.path).map_err(|reason| CaseFailure::new(class, reason))?;
    match stage {
        Stage::Compile => match compile_mir_test_source(case.path, &text) {
            Ok(_) => Err(CaseFailure::new(
                class,
                format!("expected compilation to be rejected as {expected:?}, but it succeeded"),
            )),
            Err(diagnostics) => {
                if unsupported {
                    assert_unsupported_marker(&diagnostics).map_err(|reason| {
                        CaseFailure::from_diagnostics(class, reason, &text, &diagnostics)
                    })?;
                }
                assert_diagnostics(stage, &diagnostics, expected, needle).map_err(|reason| {
                    CaseFailure::from_diagnostics(class, reason, &text, &diagnostics)
                })
            }
        },
        Stage::Check => {
            let program = compile_mir_test_source(case.path, &text).map_err(|diagnostics| {
                CaseFailure::from_diagnostics(
                    class,
                    format!(
                        "expected compilation to pass before the {stage:?} stage, got {}",
                        format_diagnostics(&diagnostics)
                    ),
                    &text,
                    &diagnostics,
                )
            })?;
            match check_main(program, &AnalysisLimits::default()) {
                Ok(_) => Err(CaseFailure::new(
                    class,
                    format!(
                        "expected {stage:?} to reject as {expected:?}, but a CheckedProgram was produced"
                    ),
                )),
                Err(diagnostics) => {
                    assert_diagnostics(stage, &diagnostics, expected, needle).map_err(|reason| {
                        CaseFailure::from_diagnostics(class, reason, &text, &diagnostics)
                    })
                }
            }
        }
    }
}

fn assert_unsupported_exit(
    case: &Case,
    expected: i32,
    class: &'static str,
) -> Result<(), CaseFailure> {
    let text = read_fixture(case.path).map_err(|reason| CaseFailure::new(class, reason))?;
    let path = path_text(&fixture_path(case.path));
    let mut sources = SourceMap::new();
    let outcome = SomeLangDriver::new(&mut sources, ["check".to_owned(), path]).run();
    if outcome.code != expected {
        return Err(CaseFailure::from_diagnostics(
            class,
            format!(
                "unsupported feature expected CLI exit {expected}, got {} ({})",
                outcome.code,
                format_diagnostics(&outcome.diagnostics)
            ),
            &text,
            &outcome.diagnostics,
        ));
    }
    Ok(())
}

fn assert_analysis_dump_hidden(case: &Case, class: &'static str) -> Result<(), CaseFailure> {
    let text = read_fixture(case.path).map_err(|reason| CaseFailure::new(class, reason))?;
    let path = path_text(&fixture_path(case.path));
    let mut sources = SourceMap::new();
    let outcome = SomeLangDriver::new(
        &mut sources,
        ["dump".to_owned(), "analysis".to_owned(), path],
    )
    .run();
    if outcome.code == EXIT_SUCCESS {
        return Err(CaseFailure::new(
            class,
            "analysis dump was exposed for a rejected program",
        ));
    }
    let rendered = String::from_utf8_lossy(&outcome.output);
    if rendered.contains("bad-points:")
        || rendered.contains("root:")
        || rendered.contains("contexts:")
    {
        return Err(CaseFailure::from_diagnostics(
            class,
            format!("analysis dump exposed analysis internals: {rendered:?}"),
            &text,
            &outcome.diagnostics,
        ));
    }
    Ok(())
}

fn assert_unsupported_marker(diagnostics: &[Diagnostic]) -> Result<(), String> {
    if diagnostics
        .iter()
        .any(|diagnostic| diagnostic.message.contains("not implemented"))
    {
        Ok(())
    } else {
        Err(format!(
            "expected an explicit not-implemented diagnostic, got {}",
            format_diagnostics(diagnostics)
        ))
    }
}

fn assert_diagnostics(
    stage: Stage,
    diagnostics: &[Diagnostic],
    expected: RejectClass,
    needle: Option<&'static str>,
) -> Result<(), String> {
    if !diagnostics
        .iter()
        .any(|diagnostic| reject_class(diagnostic.code) == expected)
    {
        return Err(format!(
            "{stage:?} rejection did not contain {expected:?}; got {}",
            format_diagnostics(diagnostics)
        ));
    }
    if let Some(needle) = needle {
        if !diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains(needle))
        {
            return Err(format!(
                "{stage:?} rejection did not mention {needle:?}; got {}",
                format_diagnostics(diagnostics)
            ));
        }
    }
    Ok(())
}

fn run_compute(program: CompiledProgram, function: &str) -> Result<ObservedValue, String> {
    let definition = program
        .definitions
        .value(function)
        .ok_or_else(|| format!("missing compute value `{function}`"))?
        .def_id;
    let body = *program
        .body_of
        .get(&definition)
        .ok_or_else(|| format!("compute value `{function}` has no body"))?;
    let runtime = runtime_for(program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    execute_body(&mut machine, body)
}

fn execute_body(machine: &mut Machine<'_>, body: BodyId) -> Result<ObservedValue, String> {
    match machine.execute(body) {
        ExecutionOutcome::Returned { value, .. } => Ok(value),
        other => Err(format!(
            "expected compute body to return normally, got {}",
            describe_outcome(&other)
        )),
    }
}

fn runtime_for(program: CompiledProgram) -> RuntimeProgram {
    let mut layouts = RuntimeLayouts::new();
    for (_, id) in program.definitions.type_names() {
        let Some(definition) = program.definitions.type_def(id) else {
            continue;
        };
        match &definition.kind {
            TypeDefKind::Struct { fields } => {
                layouts.add_record(RecordLayout::new(
                    definition.id,
                    fields
                        .iter()
                        .map(|field| FieldLayout::new(field.id, field.ty))
                        .collect(),
                ));
            }
            TypeDefKind::Enum { variants } => {
                for variant in variants {
                    layouts.add_variant(VariantLayout::new(variant.id, variant.payload.clone()));
                }
            }
            TypeDefKind::Builtin(_) | TypeDefKind::ForeignHandle => {}
        }
    }
    let prelude = RuntimePrelude {
        parse_i64: parse_i64_layout(&program.definitions),
        result_definition: program.definitions.prelude_type_ids().map(|ids| ids.result),
        u8_type: find_u8_type(&program.types),
        ..RuntimePrelude::default()
    };
    let intrinsics = some_lang::driver::intrinsic_registry(&program.definitions);
    RuntimeProgram::new(
        program.signatures,
        program.constants,
        program.types,
        layouts,
        program.bodies,
    )
    .with_intrinsics(intrinsics)
    .with_prelude(prelude)
}

fn find_u8_type(types: &some_lang::types::TypeInterner) -> Option<TypeId> {
    for index in 0..types.len() {
        let raw = u32::try_from(index).ok()?;
        let id = TypeId::from_u32(raw);
        if matches!(types.get(id), Some(TypeKind::Integer(IntType::U8))) {
            return Some(id);
        }
    }
    None
}

fn parse_i64_layout(definitions: &Definitions) -> Option<ParseI64Layout> {
    let ids = definitions.prelude_type_ids()?;
    let result = definitions.type_def(ids.result)?;
    let parse_error = definitions.type_def(ids.parse_error)?;
    let ok = result.variant_by_symbol(definitions.symbol_id("Ok")?)?;
    let err = result.variant_by_symbol(definitions.symbol_id("Err")?)?;
    let invalid = parse_error.variant_by_symbol(definitions.symbol_id("Invalid")?)?;
    Some(ParseI64Layout {
        ok_variant: ok.id,
        err_variant: err.id,
        invalid_variant: invalid.id,
    })
}

// ---------------------------------------------------------------------------
// CLI exit-code matrix
// ---------------------------------------------------------------------------

#[test]
fn cli_exit_code_matrix() {
    let binary = env!("CARGO_BIN_EXE_some-lang");
    let valid = fixture_path("valid/touch1.lang");
    let invalid = fixture_path("invalid/type_mismatch.lang");
    let missing = fixture_path("missing_file.lang");

    assert_exit(binary, &["check", &path_text(&valid)], 0, "valid check");
    assert_exit(binary, &["check", &path_text(&invalid)], 1, "invalid check");
    assert_exit(
        binary,
        &["check", &path_text(&missing)],
        2,
        "missing file check",
    );
    assert_exit(binary, &["dump", "mir", &path_text(&valid)], 0, "dump mir");
    assert_exit(
        binary,
        &["dump", "schema", &path_text(&valid)],
        0,
        "prepared schema dump",
    );
}

fn assert_exit(binary: &str, args: &[&str], expected: i32, label: &str) {
    let output = Command::new(binary)
        .args(args)
        .output()
        .unwrap_or_else(|error| panic!("cannot spawn {binary}: {error}"));
    assert_eq!(
        output.status.code(),
        Some(expected),
        "{label}: expected exit {expected}, got {:?}\nstdout: {}\nstderr: {}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

fn workspace() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn corpus_root() -> PathBuf {
    workspace().join(CORPUS_ROOT)
}

fn fixture_path(relative: &str) -> PathBuf {
    corpus_root().join(relative)
}

fn path_text(path: &Path) -> String {
    path.to_string_lossy().into_owned()
}

fn read_fixture(relative: &str) -> Result<String, String> {
    let path = fixture_path(relative);
    fs::read_to_string(&path)
        .map_err(|error| format!("cannot read fixture {}: {error}", path.display()))
}

fn discover_corpus_files() -> BTreeSet<String> {
    let root = corpus_root();
    let mut files = BTreeSet::new();
    collect_lang_files(&root, &root, &mut files);
    files
}

fn collect_lang_files(root: &Path, directory: &Path, files: &mut BTreeSet<String>) {
    let entries = match fs::read_dir(directory) {
        Ok(entries) => entries,
        Err(error) => panic!("cannot read {}: {error}", directory.display()),
    };
    for entry in entries {
        let entry = entry.unwrap_or_else(|error| panic!("cannot read directory entry: {error}"));
        let path = entry.path();
        if path.is_dir() {
            collect_lang_files(root, &path, files);
        } else if path
            .extension()
            .is_some_and(|extension| extension == "lang")
        {
            let relative = path.strip_prefix(root).unwrap_or_else(|error| {
                panic!("{} is outside the corpus: {error}", path.display())
            });
            files.insert(normalize_path(&path_text(relative)));
        }
    }
}

fn normalize_path(path: &str) -> String {
    path.replace('\\', "/")
}

fn span_text(text: &str, span: Span) -> String {
    if span.is_synthetic() {
        return "<synthetic>".to_owned();
    }
    text.get(span.start as usize..span.end as usize)
        .map(str::to_owned)
        .unwrap_or_else(|| "<invalid-span>".to_owned())
}

fn tsv(value: &str) -> String {
    value
        .replace('\\', "\\\\")
        .replace('\t', "\\t")
        .replace('\n', "\\n")
        .replace('\r', "\\r")
}

fn reject_class(code: DiagnosticCode) -> RejectClass {
    match code {
        DiagnosticCode::Syntax(_) => RejectClass::Syntax,
        DiagnosticCode::Type(TypeCode::MissingMain) => RejectClass::MissingMain,
        DiagnosticCode::Type(_) => RejectClass::Type,
        DiagnosticCode::Capability(_) => RejectClass::Capability,
        DiagnosticCode::ResourceLimit(_) => RejectClass::ResourceLimit,
        DiagnosticCode::Internal(InternalCode::NotImplemented) => RejectClass::Unsupported,
        DiagnosticCode::Internal(_) => RejectClass::Internal,
    }
}

fn format_diagnostics(diagnostics: &[Diagnostic]) -> String {
    if diagnostics.is_empty() {
        return "no diagnostics".to_owned();
    }
    let mut out = String::new();
    for diagnostic in diagnostics {
        out.push_str(&format!(
            "[{}] {}",
            diagnostic.code.code(),
            diagnostic.message
        ));
        for related in &diagnostic.related {
            if !related.label.is_empty() {
                out.push_str(&format!(" | related: {}", related.label));
            }
        }
        for note in &diagnostic.notes {
            out.push_str(&format!(" | note: {note}"));
        }
        out.push_str("; ");
    }
    out
}

fn describe_outcome(outcome: &ExecutionOutcome) -> String {
    match outcome {
        ExecutionOutcome::Returned { .. } => "Returned".to_owned(),
        ExecutionOutcome::Aborted { reason, .. } => format!("Aborted({reason:?})"),
        ExecutionOutcome::ResourceViolation { violation, .. } => {
            format!("ResourceViolation({violation:?})")
        }
        ExecutionOutcome::Incomplete { limit, .. } => format!("Incomplete({limit:?})"),
        ExecutionOutcome::Stalled { .. } => "Stalled".to_owned(),
        ExecutionOutcome::Unsupported { feature, .. } => format!("Unsupported({feature:?})"),
        ExecutionOutcome::RuntimeError { error, .. } => format!("RuntimeError({error:?})"),
    }
}
