//! Regression coverage for the confirmed driver/dump/CLI fixes.
//!
//! Each test targets one externally visible contract: frozen dump headers,
//! rejection/incompleteness labelling, stdout I/O exit classes, abort span
//! remapping, `dump_program` failure reporting, and `SourceMap::resolve`
//! bounds. The tests intentionally use small temporary sources.

use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use some_lang::diagnostic::{DiagnosticCode, InternalCode};
use some_lang::driver::{
    compile_mir_test_source, dump_program, run_cli, CliOutcome, SomeLangDriver, EXIT_SOURCE_ABORT,
    EXIT_SOURCE_REJECTED, EXIT_SUCCESS,
};
use some_lang::dump::DumpMode;
use some_lang::ids::SymbolId;
use some_lang::source::SourceMap;

struct TempSource {
    path: PathBuf,
}

impl TempSource {
    fn new(contents: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let ordinal = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "some-lang-fix-driver-{}-{ordinal}.lang",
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

fn run(args: &[&str]) -> CliOutcome {
    let mut sources = SourceMap::new();
    run_cli(args.iter().map(|arg| (*arg).to_owned()), &mut sources)
}

const UNSUPPORTED: &str = "fn main() -> void {\n\
     let x: i64 = 1;\n\
     let closure = |x: i64| with (x = 2) x;\n\
}\n";

const UNUSED_EXPAND: &str = "fn g<T>(x: T) -> void {\n\
     let @a = array();\n\
     push(&mut a, move x);\n\
     g(move a);\n\
}\n\
fn main() -> void { }\n";

const EXPANDING_FROM_MAIN: &str = "fn g<T>(x: T) -> void {\n\
     let @a = array();\n\
     push(&mut a, move x);\n\
     g(move a);\n\
}\n\
fn main() -> void { g(1); }\n";

#[test]
fn successful_analysis_dump_has_the_frozen_header() {
    let source = TempSource::new("fn main() -> void {}\n");
    let path = source.display();
    let outcome = run(&["dump", "analysis", &path]);

    assert_eq!(
        outcome.code, EXIT_SUCCESS,
        "analysis dump should succeed: {:?}",
        outcome.diagnostics
    );
    let text = String::from_utf8(outcome.output).expect("analysis dump is UTF-8");
    assert!(
        text.starts_with(&format!(
            "some-lang dump analysis\n# source: {path}\n# format: some-lang-dump-v1\nroot "
        )),
        "analysis dump must carry the stable header, got:\n{text}"
    );
}

#[test]
fn failed_analysis_dump_keeps_the_bare_rejection_notice() {
    let source = TempSource::new("fn main() -> void { let x: i64 = true; }\n");
    let outcome = run(&["dump", "analysis", &source.display()]);

    assert_eq!(outcome.code, EXIT_SOURCE_REJECTED);
    assert_eq!(outcome.output, b"analysis rejected\n");
    assert!(!String::from_utf8_lossy(&outcome.output).contains("some-lang dump analysis"));
}

#[test]
fn source_read_failure_labels_each_dump() {
    let directory = tempfile::tempdir().unwrap();
    let entry = directory.path().join("main.lang");
    std::fs::write(&entry, "import ./lib; fn main() -> void {}").unwrap();
    std::fs::create_dir(directory.path().join("lib.lang")).unwrap();
    for file in [entry.as_path(), directory.path()] {
        for (mode, marker) in [
            ("analysis", "analysis incomplete\n"),
            ("schema", "schema dump incomplete\n"),
            ("mir", ""),
        ] {
            let outcome = run(&["dump", mode, file.to_str().unwrap()]);
            assert_eq!(
                outcome.code,
                some_lang::driver::EXIT_USAGE_IO_RESOURCE_LIMIT
            );
            assert_eq!(outcome.output, marker.as_bytes());
        }
    }
}

#[cfg(unix)]
#[test]
fn cli_rejects_special_files_before_reading() {
    let directory = tempfile::tempdir().unwrap();
    let fifo = directory.path().join("input.lang");
    assert!(std::process::Command::new("mkfifo")
        .arg(&fifo)
        .status()
        .unwrap()
        .success());
    for path in [fifo.as_path(), std::path::Path::new("/dev/null")] {
        let outcome = run(&["check", path.to_str().unwrap()]);
        assert_eq!(
            outcome.code,
            some_lang::driver::EXIT_USAGE_IO_RESOURCE_LIMIT
        );
        assert!(outcome.diagnostics[0].message.contains("regular file"));
    }
}

#[test]
fn source_error_with_unsupported_result_is_a_rejection() {
    let source = TempSource::new(UNSUPPORTED);
    let outcome = run(&["dump", "analysis", &source.display()]);

    assert_eq!(
        outcome.code, EXIT_SOURCE_REJECTED,
        "a real source error must dominate I003: {:?}",
        outcome.diagnostics
    );
    assert_eq!(outcome.output, b"analysis rejected\n");
    assert!(outcome.diagnostics.iter().any(|diagnostic| matches!(
        diagnostic.code,
        DiagnosticCode::Type(_) | DiagnosticCode::Capability(_)
    )));
    assert!(outcome.diagnostics.iter().any(|diagnostic| matches!(
        diagnostic.code,
        DiagnosticCode::Internal(InternalCode::NotImplemented)
    )));
}

#[test]
fn abort_notice_span_is_remapped_to_the_callers_source_map() {
    let source = TempSource::new(
        "fn main() -> void {\n\
             print(\"before\\n\");\n\
             abort();\n\
         }\n",
    );
    let path = source.display();
    let mut sources = SourceMap::new();
    sources
        .add_file("filler.lang", "// filler\n")
        .expect("filler file");

    let outcome = SomeLangDriver::new(
        &mut sources,
        ["run".to_owned(), "--test-output".to_owned(), path.clone()].into_iter(),
    )
    .run();

    assert_eq!(outcome.code, EXIT_SOURCE_ABORT);
    let notice = outcome.notice.as_ref().expect("abort notice");
    assert_ne!(
        notice.span.file,
        some_lang::ids::FileId::from_u32(0),
        "the abort span must not keep the compilation-local file id"
    );
    let rendered = outcome.render(&sources);
    assert!(
        rendered.contains(&format!("{path}:3:1")),
        "abort must render the caller's file and line, got:\n{rendered}"
    );
    assert!(
        !rendered.contains("filler.lang:1:1"),
        "abort must not render the filler file:\n{rendered}"
    );
}

#[test]
fn dump_program_reports_schema_and_analysis_failures_as_err() {
    let program = compile_mir_test_source("expanding_main.lang", EXPANDING_FROM_MAIN)
        .expect("program compiles");

    let mut schema = String::new();
    assert!(
        dump_program(&program, DumpMode::Schema, &mut schema).is_err(),
        "a failed schema dump must not be reported as Ok: {schema}"
    );

    let mut analysis = String::new();
    assert!(
        dump_program(&program, DumpMode::Analysis, &mut analysis).is_err(),
        "analysis mode has no report and must not be reported as Ok: {analysis}"
    );

    let mut mir = String::new();
    dump_program(&program, DumpMode::Mir, &mut mir).expect("MIR dump");
    assert!(mir.starts_with("some-lang dump mir\n# source: expanding_main.lang\n"));
}

#[test]
fn source_map_resolve_panics_on_out_of_range_symbols() {
    let mut sources = SourceMap::new();
    let alpha = sources.intern("alpha");
    assert_eq!(sources.resolve(alpha), "alpha");

    let fabricated = SymbolId::from_u32(99);
    let result =
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| sources.resolve(fabricated)));
    assert!(
        result.is_err(),
        "a fabricated/out-of-range SymbolId must panic"
    );
}

#[test]
fn schema_dump_does_not_fail_on_unreachable_expanding_generic_bodies() {
    let source = TempSource::new(UNUSED_EXPAND);
    let outcome = run(&["dump", "schema", &source.display()]);

    assert_eq!(
        outcome.code, EXIT_SUCCESS,
        "dump schema must match check on dead generics: {:?}",
        outcome.diagnostics
    );
    let text = String::from_utf8(outcome.output).expect("schema dump is UTF-8");
    assert!(text.starts_with("some-lang dump schema\n# source: "));
    assert!(
        text.contains("def g"),
        "every body is still dumped:\n{text}"
    );
    assert!(text.contains("def main"));
}
