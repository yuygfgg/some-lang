use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use some_lang::diagnostic::{DiagnosticCode, InternalCode};
use some_lang::driver::{
    run_cli, CliOutcome, EXIT_SOURCE_REJECTED, EXIT_SUCCESS, EXIT_USAGE_IO_RESOURCE_LIMIT,
};
use some_lang::ids::{FileId, IdCounter};
use some_lang::source::SourceMap;

fn run(args: &[&str]) -> (CliOutcome, SourceMap) {
    let mut sources = SourceMap::new();
    let owned = args.iter().map(|arg| (*arg).to_owned()).collect::<Vec<_>>();
    let outcome = run_cli(owned.into_iter(), &mut sources);
    (outcome, sources)
}

struct TempSource {
    path: PathBuf,
}

impl TempSource {
    fn new(contents: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let ordinal = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "some-lang-cli-{}-{ordinal}.lang",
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

#[test]
fn no_arguments_reports_usage_and_exit_two() {
    let (outcome, sources) = run(&[]);
    assert_eq!(outcome.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
    let usage = outcome.usage.as_deref().expect("usage text");
    assert!(usage.contains("some-lang check [file]"));
    assert!(outcome.render(&sources).contains("missing subcommand"));
}

#[test]
fn unknown_subcommand_reports_usage() {
    let (outcome, sources) = run(&["explain"]);
    assert_eq!(outcome.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
    assert_eq!(
        outcome.diagnostics[0].code,
        DiagnosticCode::Internal(InternalCode::Usage)
    );
    assert!(outcome.render(&sources).contains("unknown subcommand"));
    assert!(outcome.usage.is_some());
}

#[test]
fn missing_file_argument_reports_usage() {
    let (outcome, _sources) = run(&["check"]);
    assert_eq!(outcome.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
    assert!(outcome.usage.is_some());
}

#[test]
fn valid_command_on_missing_file_reports_io_diagnostic() {
    let missing = std::env::temp_dir().join("some-lang-cli-definitely-missing.lang");
    let path = missing.to_string_lossy().into_owned();
    let (outcome, sources) = run(&["check", &path]);

    assert_eq!(outcome.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
    assert_eq!(
        outcome.diagnostics[0].code,
        DiagnosticCode::Internal(InternalCode::Io)
    );
    let rendered = outcome.render(&sources);
    assert!(rendered.contains("cannot read source file"));
    assert!(rendered.contains("some-lang-cli-definitely-missing.lang"));
}

#[test]
fn valid_source_checks_successfully() {
    let source = TempSource::new("fn main() -> void { let @x: i64 = 1; x = x + 2; }\n");
    let path = source.display();
    let (outcome, sources) = run(&["check", &path]);

    assert_eq!(outcome.code, EXIT_SUCCESS);
    assert!(outcome.diagnostics.is_empty());
    assert!(sources.iter_files().any(|(_, file)| file.name() == path));
}

#[test]
fn bounds_failures_name_the_projection_line() {
    for operation in ["print_i64(a[3]);", "let tail = &a[2..1];"] {
        let source = TempSource::new(&format!(
            "fn main() -> void {{\n    let a: Array<i64> = [1, 2];\n    {operation}\n}}"
        ));
        let path = source.display();
        for args in [&["run", &path][..], &["run", "--no-run-checks", &path]] {
            let (outcome, sources) = run(args);
            let rendered = outcome.render(&sources);
            assert_eq!(
                outcome.code,
                some_lang::driver::EXIT_SOURCE_ABORT,
                "{rendered}"
            );
            assert!(rendered.contains(&format!("--> {path}:3:")), "{rendered}");
        }
    }
}

#[test]
fn type_error_is_a_source_rejection() {
    let source = TempSource::new("fn main() -> void { let x: i64 = true; }\n");
    let path = source.display();
    let (outcome, sources) = run(&["check", &path]);

    assert_eq!(outcome.code, EXIT_SOURCE_REJECTED);
    assert_eq!(
        outcome.diagnostics[0].code,
        DiagnosticCode::Type(some_lang::diagnostic::TypeCode::Mismatch)
    );
    assert!(outcome.render(&sources).contains("type mismatch"));
}

#[test]
fn capability_violation_is_a_source_rejection() {
    let source = TempSource::new(
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let y: i64 = move x;\n\
             let z: i64 = x;\n\
         }\n",
    );
    let path = source.display();
    for args in [&["check", &path][..], &["run", "--no-run-checks", &path]] {
        let (outcome, _sources) = run(args);
        assert_eq!(outcome.code, EXIT_SOURCE_REJECTED);
        assert!(outcome.diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Capability(some_lang::diagnostic::CapabilityCode::UseAfterMove)
        )));
    }
}

#[test]
fn disabling_checks_preserves_slice_dependencies_and_destructors() {
    let source = TempSource::new(
        r#"
        struct Guard { count: &mut i64; }
        drop(g: &mut Guard) { *(*g).count += 1; }
        fn main() -> void {
            let @n = 0;
            { let g = boxed(Guard { count: &mut n }); }
            if (n != 1) { abort(); }
            let @a: [i64; 3] = [1, 2, 3];
            let (head, tail) = split_at(&mut a[..], 1);
            let child = &mut (*head)[0];
            match (recombine_slices(move head, move tail)) {
                Result::Ok(all) => { drop all; abort(); },
                Result::Err((left, right)) => {
                    *child = 42;
                    drop child;
                    match (recombine_slices(move left, move right)) {
                        Result::Ok(all) => { if (all[0] != 42) { abort(); } },
                        Result::Err((a, b)) => { drop a; drop b; abort(); },
                    }
                },
            }
        }
    "#,
    );
    let path = source.display();
    for args in [&["run", &path][..], &["run", "--no-run-checks", &path]] {
        let (outcome, sources) = run(args);
        assert_eq!(outcome.code, EXIT_SUCCESS, "{}", outcome.render(&sources));
    }
}

#[test]
fn schema_dump_is_supported_and_deterministic() {
    let source = TempSource::new("fn main() -> void {}\n");
    let path = source.display();
    let (outcome, _sources) = run(&["dump", "schema", &path]);

    assert_eq!(outcome.code, EXIT_SUCCESS);
    assert!(outcome.diagnostics.is_empty());
    let text = String::from_utf8(outcome.output).expect("schema dump is UTF-8");
    assert!(text.contains("some-lang dump schema"));
    assert!(text.contains("body BodyId("));
}

#[test]
fn unknown_dump_mode_is_not_treated_as_a_source_command() {
    let (outcome, sources) = run(&["dump", "trace", "program.lang"]);
    assert_eq!(outcome.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
    assert!(outcome.render(&sources).contains("unknown dump mode"));
    assert!(outcome.usage.is_some());
}

#[test]
fn help_flags_succeed_and_print_usage() {
    for flag in ["--help", "-h"] {
        let (outcome, sources) = run(&[flag]);
        assert_eq!(outcome.code, EXIT_SUCCESS);
        assert!(outcome.diagnostics.is_empty());
        assert!(outcome.render(&sources).contains("usage: some-lang"));
    }
}

#[test]
fn help_with_extra_arguments_is_a_usage_error() {
    let (outcome, _sources) = run(&["--help", "check"]);
    assert_eq!(outcome.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
}

#[test]
fn u32_id_overflow_is_a_structured_error() {
    let mut counter = IdCounter::<FileId>::with_start(u64::from(u32::MAX));
    assert_eq!(counter.alloc().unwrap(), FileId::from_u32(u32::MAX));
    let error = counter.alloc().unwrap_err();
    assert_eq!(error.kind(), "FileId");
    assert!(error.to_string().contains("FileId"));
    assert_eq!(counter.next_raw(), u128::from(u32::MAX) + 1);
}

#[test]
fn library_reports_codes_instead_of_exiting() {
    let codes = [
        run(&["--help"]).0.code,
        run(&["explain"]).0.code,
        run(&["check"]).0.code,
        EXIT_SOURCE_REJECTED,
    ];
    assert_eq!(codes[0], EXIT_SUCCESS);
    assert_eq!(codes[1], EXIT_USAGE_IO_RESOURCE_LIMIT);
    assert_eq!(codes[2], EXIT_USAGE_IO_RESOURCE_LIMIT);
    assert_eq!(codes[3], 1);
    // Reaching this assertion proves none of the library calls exited.
}

#[test]
fn binary_exits_with_the_driver_code() {
    let binary = env!("CARGO_BIN_EXE_some-lang");

    let no_args = Command::new(binary).output().expect("spawn binary");
    assert_eq!(no_args.status.code(), Some(EXIT_USAGE_IO_RESOURCE_LIMIT));
    let stderr = String::from_utf8_lossy(&no_args.stderr);
    assert!(stderr.contains("usage: some-lang"));

    let help = Command::new(binary)
        .arg("--help")
        .output()
        .expect("spawn binary with --help");
    assert_eq!(help.status.code(), Some(EXIT_SUCCESS));
    let help_stderr = String::from_utf8_lossy(&help.stderr);
    assert!(help_stderr.contains("usage: some-lang"));
}
