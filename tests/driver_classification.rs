//! Regression coverage for driver-stage diagnostic classification.
//!
//! Unsupported source features must stop the pipeline before finalization,
//! verification, or analysis and must map to the development-stage exit code.
//! Source aborts are not errors and must not be reported as internal defects.

use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use some_lang::diagnostic::{DiagnosticCode, InternalCode};
use some_lang::driver::{
    SomeLangDriver, EXIT_SOURCE_ABORT, EXIT_SOURCE_REJECTED, EXIT_SUCCESS,
    EXIT_USAGE_IO_RESOURCE_LIMIT,
};
use some_lang::source::SourceMap;

fn workspace() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn fixture(relative: &str) -> String {
    workspace().join(relative).to_string_lossy().into_owned()
}

fn run(args: &[&str]) -> some_lang::driver::CliOutcome {
    let mut sources = SourceMap::new();
    SomeLangDriver::new(&mut sources, args.iter().map(|arg| (*arg).to_owned())).run()
}

fn is_internal(code: DiagnosticCode) -> bool {
    matches!(
        code,
        DiagnosticCode::Internal(InternalCode::InvariantViolation)
    )
}

#[test]
fn row_pipeline_check_is_not_an_internal_defect() {
    let path = fixture("examples/row_pipeline.lang");
    let outcome = run(&["check", &path]);
    assert_eq!(
        outcome.code, EXIT_SUCCESS,
        "row_pipeline should now check: {} ({:?})",
        outcome.code, outcome.diagnostics
    );
    assert!(
        outcome.diagnostics.is_empty(),
        "row_pipeline produced diagnostics: {:?}",
        outcome.diagnostics
    );
}

#[test]
fn array_literal_checks_and_dumps_cleanly() {
    let path = fixture("tests/cases/regression/valid_run/array_literal.lang");
    let outcome = run(&["check", &path]);
    assert_eq!(
        outcome.code, EXIT_SUCCESS,
        "array_literal should now check: {:?}",
        outcome.diagnostics
    );
    assert!(
        outcome.diagnostics.is_empty(),
        "array_literal produced diagnostics: {:?}",
        outcome.diagnostics
    );

    let dumped = run(&["dump", "mir", &path]);
    assert_eq!(
        dumped.code, EXIT_SUCCESS,
        "array_literal should dump MIR: {:?}",
        dumped.diagnostics
    );
    assert!(!dumped.output.is_empty(), "array MIR dump is empty");
}

#[test]
fn for_loop_and_closure_direct_call_are_accepted() {
    let for_loop = fixture("tests/cases/regression/valid/for_loop.lang");
    let outcome = run(&["check", &for_loop]);
    assert_eq!(
        outcome.code, EXIT_SUCCESS,
        "slice for-loop should check cleanly: {:?}",
        outcome.diagnostics
    );
    assert!(outcome.diagnostics.is_empty());

    let closure = fixture("tests/cases/regression/valid/closure_direct_call.lang");
    let outcome = run(&["check", &closure]);
    assert_eq!(
        outcome.code, EXIT_SUCCESS,
        "closure direct call should check cleanly: {:?}",
        outcome.diagnostics
    );
    assert!(outcome.diagnostics.is_empty());
}

#[test]
fn unknown_function_with_destructuring_is_a_source_rejection() {
    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let path = std::env::temp_dir().join(format!(
        "some_lang_unknown_fn_{}_{stamp}.lang",
        std::process::id()
    ));
    std::fs::write(
        &path,
        "fn main() -> void {\n    let (a, b) = missing();\n}\n",
    )
    .expect("write temp source");
    let path_text = path.to_string_lossy().into_owned();
    let outcome = run(&["check", &path_text]);
    let _ = std::fs::remove_file(&path);

    assert_eq!(
        outcome.code, EXIT_SOURCE_REJECTED,
        "unknown function + destructuring must exit 1, got {} ({:?})",
        outcome.code, outcome.diagnostics
    );
    assert!(
        outcome
            .diagnostics
            .iter()
            .all(|diagnostic| !is_internal(diagnostic.code)),
        "unknown function must not be classified as an internal defect: {:?}",
        outcome.diagnostics
    );
    assert!(
        outcome
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("unknown function")),
        "expected a source diagnostic for the unknown function: {:?}",
        outcome.diagnostics
    );
}

#[test]
fn abort_run_is_not_an_error_and_preserves_stdout() {
    let path = fixture("tests/cases/regression/valid_run/abort_exit_three.lang");
    let outcome = run(&["run", "--test-output", &path]);
    assert_eq!(
        outcome.code, EXIT_SOURCE_ABORT,
        "abort run must exit 3, got {}",
        outcome.code
    );
    assert!(
        outcome.diagnostics.is_empty(),
        "abort run must not emit error diagnostics: {:?}",
        outcome.diagnostics
    );
    assert_eq!(outcome.output, b"before abort");
    let notice = outcome.notice.as_ref().expect("abort notice");
    assert!(
        notice.message.contains("program aborted"),
        "abort notice should be a clear non-error message: {notice:?}"
    );
    let rendered = outcome.render(&{
        let mut sources = SourceMap::new();
        sources
            .add_file(&path, std::fs::read_to_string(&path).expect("read source"))
            .expect("source file");
        sources
    });
    assert!(
        !rendered.contains("error[I003]"),
        "abort must not render as a not-implemented error: {rendered}"
    );
    assert!(
        rendered.contains("program aborted"),
        "abort should render a plain notice: {rendered}"
    );
}

#[test]
fn source_diagnostics_are_deterministic() {
    let path = fixture("tests/cases/regression/invalid/type_mismatch.lang");
    let first = run(&["check", &path]);
    assert_eq!(first.code, EXIT_SOURCE_REJECTED);
    assert!(!first.diagnostics.is_empty());
    let second = run(&["check", &path]);
    assert_eq!(first.code, second.code);
    assert_eq!(first.diagnostics, second.diagnostics);
    assert_eq!(first.notice, second.notice);
    assert_eq!(first.output, second.output);
}

#[test]
fn dump_mir_on_rejected_source_emits_no_partial_output() {
    let path = fixture("tests/cases/regression/invalid/type_mismatch.lang");
    let outcome = run(&["dump", "mir", &path]);
    assert_eq!(
        outcome.code, EXIT_SOURCE_REJECTED,
        "dump mir on a rejected source should exit 1, got {} ({:?})",
        outcome.code, outcome.diagnostics
    );
    assert!(
        outcome.output.is_empty(),
        "rejected dump must not expose partial MIR: {:?}",
        String::from_utf8_lossy(&outcome.output)
    );
}

#[test]
fn normal_exit_code_matrix_is_unchanged() {
    let valid = fixture("tests/cases/regression/valid/touch1.lang");
    let invalid = fixture("tests/cases/regression/invalid/type_mismatch.lang");
    let missing = workspace()
        .join("tests/cases/regression/does_not_exist.lang")
        .to_string_lossy()
        .into_owned();

    assert_eq!(run(&["check", &valid]).code, EXIT_SUCCESS);
    assert_eq!(run(&["check", &invalid]).code, EXIT_SOURCE_REJECTED);
    assert_eq!(run(&["check", &missing]).code, EXIT_USAGE_IO_RESOURCE_LIMIT);
    assert_eq!(run(&["dump", "mir", &valid]).code, EXIT_SUCCESS);
    assert_eq!(run(&["dump", "schema", &valid]).code, EXIT_SUCCESS);
}
