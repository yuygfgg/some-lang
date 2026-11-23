//! Driver/dump classification audit.
//!
//! These tests pin structured recovery handling: real internal defects stay
//! visible next to source errors, callable Bad results remain capability
//! rejections, unsupported results stay exit 2, skipped verification is never
//! presented as a checked dump, and a missing analysis root is a structured
//! internal error.

use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use some_lang::analysis::context::{ContextTable, WaiterTable};
use some_lang::analysis::limits::AnalysisLimits;
use some_lang::analysis::prepare::PreparedBodyShapeTable;
use some_lang::analysis::solver::ProgramAnalysis;
use some_lang::diagnostic::{CapabilityCode, DiagnosticCode, InternalCode, SyntaxCode, TypeCode};
use some_lang::driver::{
    check_main, classify_diagnostics, compile_mir_test_source, execute_checked, AnalysisReport,
    CheckedProgram, EXIT_INTERNAL_DEFECT, EXIT_SOURCE_REJECTED, EXIT_USAGE_IO_RESOURCE_LIMIT,
};
use some_lang::frontend::parse_source;
use some_lang::ids::{BlockId, ContextId};
use some_lang::mir::body::{Terminator, TerminatorKind};
use some_lang::mir::finalize::{FinalizeOutput, VerificationStatus};
use some_lang::mir::{finalize_program, lower_program, ConstantPool, SignatureTable};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, RuntimeErrorKind};
use some_lang::source::SourceMap;
use some_lang::types::definitions::Definitions;
use some_lang::types::interner::TypeInterner;

struct TempSource {
    path: PathBuf,
}

impl TempSource {
    fn new(contents: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let ordinal = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "some-lang-audit-driver-{}-{ordinal}.lang",
            std::process::id()
        ));
        std::fs::write(&path, contents).expect("write temporary source");
        Self { path }
    }

    fn display(&self) -> String {
        self.path.to_string_lossy().into_owned()
    }
}

impl Drop for TempSource {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

fn run(args: &[&str]) -> some_lang::driver::CliOutcome {
    let mut sources = SourceMap::new();
    some_lang::driver::SomeLangDriver::new(
        &mut sources,
        args.iter().map(|argument| (*argument).to_owned()),
    )
    .run()
}

fn has_code(outcome: &some_lang::driver::CliOutcome, code: DiagnosticCode) -> bool {
    outcome
        .diagnostics
        .iter()
        .any(|diagnostic| diagnostic.code == code)
}

fn finalize_corrupted_source(text: &str) -> FinalizeOutput {
    let mut sources = SourceMap::new();
    let file = sources.add_file("audit_driver.lang", text).expect("source");
    let parsed = parse_source(file, text);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);

    let mut types = TypeInterner::new();
    let collected = Definitions::collect_into(&parsed.file, Some(&mut sources), &mut types);
    assert!(
        collected.diagnostics.is_empty(),
        "{:?}",
        collected.diagnostics
    );
    let definitions = collected.definitions;
    let check = some_lang::frontend::check::check_source(&parsed.file, &definitions);
    assert!(check.is_empty(), "{check:?}");

    let mut signatures = SignatureTable::new();
    let mut constants = ConstantPool::new();
    let mut lowered = lower_program(
        &parsed.file,
        &definitions,
        &mut types,
        &mut signatures,
        &mut constants,
    );
    assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);

    // Keep a real source rejection while corrupting one CFG edge so
    // verification also reports a genuine internal invariant violation.
    if let Some(body) = lowered.program.bodies.first_mut() {
        let first_block = body.blocks.iter().next().map(|(block_id, _)| block_id);
        if let Some(block_id) = first_block {
            if let Some(block) = body.blocks.get_mut(block_id) {
                block.terminator = Terminator::new(
                    block.terminator.source,
                    TerminatorKind::Goto(BlockId::from_u32(9999)),
                );
            }
        }
    }

    finalize_program(lowered.program, &mut types, &definitions)
}

#[test]
fn a_genuine_invariant_violation_survives_a_source_error_and_exits_four() {
    let finalized = finalize_corrupted_source(
        "fn main() -> void {\n\
             let a: Array<i64> = [1];\n\
             let b = a;\n\
         }\n",
    );
    assert_eq!(finalized.verification, VerificationStatus::Ran);
    assert!(
        finalized
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("move required")),
        "the source error must remain visible: {:?}",
        finalized.diagnostics
    );
    assert!(
        finalized.diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Internal(InternalCode::InvariantViolation)
        )),
        "the genuine internal defect must remain visible: {:?}",
        finalized.diagnostics
    );
    assert_eq!(
        classify_diagnostics(&finalized.diagnostics),
        EXIT_INTERNAL_DEFECT,
        "an internal defect must dominate a co-occurring source error"
    );
}

#[test]
fn a_bad_callable_root_stays_a_capability_rejection() {
    let program = compile_mir_test_source(
        "audit_driver_moved_callable.lang",
        "fn main() -> void {\n\
             let h: i64 = 1;\n\
             let f = || with (h = move h) { move h };\n\
             let g = move f;\n\
             let a = g();\n\
             let b = f();\n\
         }\n",
    )
    .expect("the moved-callable program compiles");
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err("calling the moved callable must be rejected");
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Capability(CapabilityCode::MissingPermission)
        )),
        "the Bad root must stay C001: {diagnostics:?}"
    );
    assert!(
        !diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Internal(InternalCode::NotImplemented)
        )),
        "a Bad callable root must not be downgraded to unsupported: {diagnostics:?}"
    );
    assert_eq!(classify_diagnostics(&diagnostics), EXIT_SOURCE_REJECTED);
}

#[test]
fn unsupported_generator_function_values_exit_two_and_leave_analysis_incomplete() {
    let source = TempSource::new(
        "gen counter() -> i64 { yield 1; }\n\
         fn main() -> void { let make_counter = counter; }\n",
    );
    let outcome = run(&["check", &source.display()]);
    assert_eq!(
        outcome.code, EXIT_USAGE_IO_RESOURCE_LIMIT,
        "{:?}",
        outcome.diagnostics
    );
    assert!(has_code(
        &outcome,
        DiagnosticCode::Internal(InternalCode::NotImplemented)
    ));

    let analysis = run(&["dump", "analysis", &source.display()]);
    assert_eq!(analysis.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
    assert_eq!(analysis.output, b"analysis incomplete\n");
}

#[test]
fn malformed_finalized_bodies_are_internal_defects() {
    let compile = || compile_mir_test_source("main.lang", "fn main() -> void {}").unwrap();
    let mut missing_body = compile();
    missing_body.bodies.clear();
    let mut missing_return = compile();
    missing_return.bodies[0].return_local = some_lang::ids::LocalId::from_u32(u32::MAX);
    for program in [missing_body, missing_return] {
        let diagnostics = check_main(program, &AnalysisLimits::default()).unwrap_err();
        assert_eq!(classify_diagnostics(&diagnostics), EXIT_INTERNAL_DEFECT);
        assert!(diagnostics.iter().all(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Internal(InternalCode::InvariantViolation)
        )));
    }
}

#[test]
fn unresolved_inference_rejects_the_source_and_leaves_dumps_incomplete() {
    // `make::<T>` has no argument or expected type, so finalization records
    // recovery sites and skips structural verification.
    let source = TempSource::new(
        "fn make<T>() -> T { abort() }\n\
         fn main() -> void { let x = make(); }\n",
    );

    let check = run(&["check", &source.display()]);
    assert_eq!(check.code, EXIT_SOURCE_REJECTED);
    assert_eq!(check.code, classify_diagnostics(&check.diagnostics));
    let analysis = run(&["dump", "analysis", &source.display()]);
    assert_eq!(analysis.code, check.code);
    assert_eq!(analysis.output, b"analysis incomplete\n");
    assert!(!String::from_utf8_lossy(&analysis.output).contains("some-lang dump analysis"));

    let schema = run(&["dump", "schema", &source.display()]);
    assert_eq!(schema.code, check.code);
    assert_eq!(schema.output, b"schema dump incomplete\n");
    assert!(!String::from_utf8_lossy(&schema.output).contains("some-lang dump schema"));
}

#[test]
fn dump_schema_labels_parse_and_type_rejections_as_incomplete() {
    let parse = TempSource::new("fn main() -> void { let x = ; }\n");
    let parse_outcome = run(&["dump", "schema", &parse.display()]);
    assert_eq!(parse_outcome.code, EXIT_SOURCE_REJECTED);
    assert_eq!(parse_outcome.output, b"schema dump incomplete\n");
    assert!(has_code(
        &parse_outcome,
        DiagnosticCode::Syntax(SyntaxCode::UnexpectedToken)
    ));

    let typed = TempSource::new(
        "fn main() -> void {\n\
             let x: i64 = 1;\n\
             let y: bool = x;\n\
         }\n",
    );
    let typed_outcome = run(&["dump", "schema", &typed.display()]);
    assert_eq!(typed_outcome.code, EXIT_SOURCE_REJECTED);
    assert_eq!(typed_outcome.output, b"schema dump incomplete\n");
    assert!(has_code(
        &typed_outcome,
        DiagnosticCode::Type(TypeCode::Mismatch)
    ));
}

#[test]
fn dump_analysis_labels_a_bad_root_as_rejected_without_a_checked_header() {
    let source = TempSource::new(
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let y: i64 = move x;\n\
             let z: i64 = x;\n\
         }\n",
    );
    let outcome = run(&["dump", "analysis", &source.display()]);
    assert_eq!(outcome.code, EXIT_SOURCE_REJECTED);
    assert_eq!(outcome.output, b"analysis rejected\n");
    assert!(!String::from_utf8_lossy(&outcome.output).contains("some-lang dump analysis"));
    assert!(has_code(
        &outcome,
        DiagnosticCode::Capability(CapabilityCode::MissingPermission)
    ));
}

#[test]
fn a_missing_analysis_root_is_a_structured_internal_error() {
    let program =
        compile_mir_test_source("audit_driver_missing_root.lang", "fn main() -> void {}\n")
            .expect("empty main compiles");
    let analysis = ProgramAnalysis {
        contexts: ContextTable::new(),
        waiters: WaiterTable::new(),
        roots: Vec::new(),
        processed_items: 0,
        bad: false,
        may_abort: false,
    };
    let checked = CheckedProgram {
        program,
        report: AnalysisReport {
            root: ContextId::from_u32(0),
            analysis,
            bodies_prepared: PreparedBodyShapeTable::new(),
        },
    };
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::RuntimeError { error, .. } => {
            assert_eq!(error.kind, RuntimeErrorKind::InvalidIdentity);
            assert!(
                error.message.contains("root"),
                "the error must identify the missing analysis root: {error:?}"
            );
        }
        other => panic!("expected a structured missing-root error, got {other:?}"),
    }
}

#[test]
fn identical_source_classifies_identically_under_different_file_names() {
    let source = "fn main() -> void { drop 1; }\n";
    let first = TempSource::new(source);
    let second = TempSource::new(source);
    let first_outcome = run(&["check", &first.display()]);
    let second_outcome = run(&["check", &second.display()]);
    assert_eq!(first_outcome.code, second_outcome.code);
    assert_eq!(first_outcome.diagnostics, second_outcome.diagnostics);
    assert_eq!(first_outcome.output, second_outcome.output);
}
