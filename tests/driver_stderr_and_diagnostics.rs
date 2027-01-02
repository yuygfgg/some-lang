//! Regression coverage for the second confirmed driver/diagnostic/dump batch.

use std::fmt;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use some_lang::diagnostic::{Diagnostic, DiagnosticCode, ResourceLimitCode, SyntaxCode};
use some_lang::driver::{
    classify_diagnostics, compile_source, dump_program, dump_schema, run_cli, DumpError,
    EXIT_SOURCE_ABORT, EXIT_SOURCE_REJECTED, EXIT_SUCCESS, EXIT_USAGE_IO_RESOURCE_LIMIT,
};
use some_lang::dump::DumpMode;
use some_lang::ids::Span;
use some_lang::source::SourceMap;
use some_lang::types::{Definitions, InferenceLimits, TypeInference, TypeInterner, TypeTerm};

const EXPANDING: &str = "fn g<T>(x: T) -> void {\n\
     let @a = array();\n\
     push(&mut a, move x);\n\
     g(move a);\n\
}\n\
fn main() -> void { g(1); }\n";

struct TempSource {
    path: PathBuf,
}

impl TempSource {
    fn new(contents: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let ordinal = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "some-lang-fix2-driver-{}-{ordinal}.lang",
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

fn run_with_closed_stderr(args: &[&str]) -> i32 {
    let status = Command::new("sh")
        .arg("-c")
        .arg("exec \"$0\" \"$@\" 2>&-")
        .arg(env!("CARGO_BIN_EXE_some-lang"))
        .args(args)
        .stdout(Stdio::null())
        .status()
        .expect("spawn some-lang with closed stderr");
    status.code().expect("some-lang exited normally")
}

#[test]
fn closed_stderr_preserves_the_intended_exit_status() {
    let type_error = TempSource::new("fn main() -> void { let x: i64 = true; }\n");
    let abort = TempSource::new("fn main() -> void { abort(); }\n");

    assert_eq!(
        run_with_closed_stderr(&["check", &type_error.display()]),
        EXIT_SOURCE_REJECTED
    );
    assert_eq!(
        run_with_closed_stderr(&["run", &abort.display()]),
        EXIT_SOURCE_ABORT
    );
    assert_eq!(run_with_closed_stderr(&["--help"]), EXIT_SUCCESS);
    assert_eq!(run_with_closed_stderr(&[]), EXIT_USAGE_IO_RESOURCE_LIMIT);
}

#[test]
fn analysis_keeps_successful_checks_silent() {
    let output = Command::new(env!("CARGO_BIN_EXE_some-lang"))
        .args(["check", "examples/row_pipeline.lang"])
        .env("SOME_DBG_MAT", "1")
        .env("SOME_DBG_DROPX", "1")
        .output()
        .expect("run the checker");
    assert!(output.status.success());
    assert!(output.stdout.is_empty());
    assert!(output.stderr.is_empty());
}

#[test]
fn nested_borrow_conflict_reports_both_borrows_at_the_source() {
    let text = r#"import /fmt/raw as out;
fn clash<T>(value: T) -> void {
    let @x: i64 = 0;
    let a = &mut x;
    let b = &mut x;
    out::write_i64(*a + *b);
}
fn main() -> void {
    match (parse_i64("7")) {
        Result::Ok(n) => { clash(n); },
        Result::Err(_) => { clash(false); },
    }
}"#;
    let source = TempSource::new(text);
    let mut sources = SourceMap::new();
    let outcome = run_cli(
        ["check".to_owned(), source.display()].into_iter(),
        &mut sources,
    );
    assert_eq!(outcome.code, EXIT_SOURCE_REJECTED);
    let [error] = outcome.diagnostics.as_slice() else {
        panic!(
            "expected a single diagnostic, got {:?}",
            outcome.diagnostics
        );
    };
    assert_eq!(error.code.code(), "C008");
    assert!(error.message.contains("exclusively a second time"));
    assert_eq!(error.primary.start as usize, text.rfind("&mut x").unwrap());
    assert_eq!(sources.span_text(error.primary), Some("&mut x"));
    let [conflict] = error.related.as_slice() else {
        panic!("expected the conflicting borrow, got {:?}", error.related);
    };
    assert_eq!(conflict.span.start as usize, text.find("&mut x").unwrap());
    assert_eq!(sources.span_text(conflict.span), Some("&mut x"));
}

#[test]
fn an_indirect_call_follows_the_borrowed_array_to_its_callback() {
    let source = TempSource::new(
        "import /fmt/raw as out;
fn invoke(fs: &mut [fn() -> void]) -> void {
    fs[0]();
}
fn main() -> void {
    let @fs: [fn() -> void; 1] = [|| out::write_bytes(\"ok\")];
    invoke(&mut fs[..]);
}",
    );
    let mut sources = SourceMap::new();
    let outcome = run_cli(
        ["run".to_owned(), source.display()].into_iter(),
        &mut sources,
    );
    assert_eq!(outcome.code, EXIT_SUCCESS, "{:?}", outcome.diagnostics);
    assert_eq!(outcome.output, b"ok");
}

#[test]
fn unsupported_indirect_call_points_into_the_callee() {
    // No publication supplies an implementation for this array. The
    // length is unknown inside invoke.
    let source = TempSource::new(
        r#"import /unwrap;
fn invoke(fs: &mut [fn() -> void]) -> void {
    fs[0]();
}
fn main() -> void {
    let fs = array::<fn() -> void>();
    let handle = shared(move fs);
    let @owner = try_claim(&handle).unwrap();
    invoke(&mut (*claim_mut(&mut owner))[..]);
    publish(move owner);
}"#,
    );
    let mut sources = SourceMap::new();
    let outcome = run_cli(
        ["check".to_owned(), source.display()].into_iter(),
        &mut sources,
    );
    assert_eq!(outcome.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
    let [error] = outcome.diagnostics.as_slice() else {
        panic!(
            "expected an unsupported diagnostic, got {:?}",
            outcome.diagnostics
        );
    };
    assert_eq!(error.code.code(), "I003");
    assert_eq!(sources.span_text(error.primary), Some("fs[0]()"));
    assert!(error.message.contains("which function this value calls"));
    assert!(error.notes.is_empty());
}

#[test]
fn ariadne_rendering_never_panics_on_a_reversed_related_span() {
    let mut sources = SourceMap::new();
    let file = sources.add_file("t.lang", "abcdef\n").unwrap();
    let diagnostic = Diagnostic::new(
        DiagnosticCode::Syntax(SyntaxCode::UnexpectedToken),
        "unexpected token",
        Span::new(file, 1, 3),
    )
    .with_related(Span::new(file, 5, 2), "reversed related");

    let rendered = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        diagnostic.render_ariadne(&sources)
    }))
    .expect("ariadne rendering must not panic on a reversed related span");
    assert!(rendered.contains("unexpected token"));
}

#[test]
fn ariadne_rendering_skips_out_of_range_related_spans() {
    let mut sources = SourceMap::new();
    let file = sources.add_file("t.lang", "abcdef\n").unwrap();
    let diagnostic = Diagnostic::new(
        DiagnosticCode::Syntax(SyntaxCode::UnexpectedToken),
        "unexpected token",
        Span::new(file, 1, 3),
    )
    .with_related(Span::new(file, 999, 1000), "out of range");

    let rendered = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        diagnostic.render_ariadne(&sources)
    }))
    .expect("ariadne rendering must not panic on an out-of-range related span");
    assert!(rendered.contains("unexpected token"));
}

struct BadWriter;

impl fmt::Write for BadWriter {
    fn write_str(&mut self, _s: &str) -> fmt::Result {
        Err(fmt::Error)
    }
}

#[test]
fn schema_dump_preserves_writer_errors() {
    let program =
        compile_source("writer.lang", "fn main() -> void {}\n").expect("empty main compiles");

    let mut mir = BadWriter;
    assert!(matches!(
        dump_program(&program, DumpMode::Mir, &mut mir),
        Err(DumpError::Writer(_))
    ));

    let mut schema = BadWriter;
    assert!(matches!(
        dump_program(&program, DumpMode::Schema, &mut schema),
        Err(DumpError::Writer(_))
    ));

    let mut direct = BadWriter;
    assert!(matches!(
        dump_schema(&program, &mut direct),
        Err(DumpError::Writer(_))
    ));
}

#[test]
fn schema_preparation_failures_remain_schema_diagnostics() {
    let program = compile_source("expanding_writer.lang", EXPANDING)
        .expect("the expanding program still compiles");

    let mut out = String::new();
    match dump_program(&program, DumpMode::Schema, &mut out) {
        Err(DumpError::Schema(diagnostics)) => {
            assert!(!diagnostics.is_empty());
            assert!(diagnostics
                .iter()
                .all(|diagnostic| !matches!(diagnostic.code, DiagnosticCode::Internal(_))));
        }
        other => panic!("expected a schema preparation failure, got {other:?}"),
    }
}

#[test]
fn specialization_diagnostics_do_not_leak_internal_ids() {
    let source = TempSource::new(EXPANDING);
    let mut sources = SourceMap::new();
    let outcome = run_cli(
        ["check".to_owned(), source.display()].into_iter(),
        &mut sources,
    );

    assert_eq!(outcome.code, EXIT_SOURCE_REJECTED);
    let rendered = outcome.render(&sources);
    assert!(
        !rendered.contains("BodyId("),
        "rendered diagnostics leaked an internal BodyId:\n{rendered}"
    );
    assert!(
        !rendered.contains("CallSiteId("),
        "rendered diagnostics leaked an internal CallSiteId:\n{rendered}"
    );
    assert!(rendered.contains("function `g`"), "{rendered}");
}

#[test]
fn explicit_inference_limits_report_a_resource_error_at_the_constraint() {
    let mut sources = SourceMap::new();
    let file = sources.add_file("inference_limit.lang", "1 + 2").unwrap();
    let definitions = Definitions::new();
    let mut types = TypeInterner::new();
    let mut inference =
        TypeInference::new(&definitions, &types).with_limits(InferenceLimits::new(1, 100));
    for offset in [0, 4] {
        inference.require_numeric(
            TypeTerm::Resolved(types.i64()),
            Span::new(file, offset, offset + 1),
        );
    }
    let diagnostics = inference.solve(&mut types).diagnostics;
    let [diagnostic] = diagnostics.as_slice() else {
        panic!("expected one inference limit diagnostic, got {diagnostics:?}");
    };
    assert_eq!(
        diagnostic.code,
        DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation)
    );
    let rendered = diagnostic.render_plain(&sources);
    assert!(rendered.contains("error[R001]"), "{rendered}");
    assert!(rendered.contains("inference_limit.lang:1:5"), "{rendered}");
    assert!(
        rendered.contains("constraints: 2 of maximum 1"),
        "{rendered}"
    );
    assert_eq!(
        classify_diagnostics(&diagnostics),
        EXIT_USAGE_IO_RESOURCE_LIMIT
    );
}
