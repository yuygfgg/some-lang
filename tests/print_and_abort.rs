//! End-to-end coverage for string literals, standard output and source aborts.

#[path = "support/program.rs"]
pub mod program;

use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::diagnostic::DiagnosticCode;
use some_lang::driver::dump_program;
use some_lang::driver::{
    check_main, compile_source, execute_checked, run_cli, CheckedProgram, CompiledProgram,
};
use some_lang::dump::DumpMode;
use some_lang::mir::{Constant, ConstantPool};
use some_lang::runtime::{AbortReasonKind, ExecutionLimits, ExecutionOutcome};
use some_lang::source::SourceMap;

fn compile(text: &str) -> CompiledProgram {
    compile_source("regression_intrinsics.lang", text)
        .unwrap_or_else(|diagnostics| panic!("expected a compiled program, got {diagnostics:?}"))
}

fn checked(text: &str) -> CheckedProgram {
    let program = compile(text);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a checked program, got {diagnostics:?}"))
}

fn output_of(outcome: ExecutionOutcome) -> Vec<u8> {
    match outcome {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

fn run_main(text: &str) -> Vec<u8> {
    output_of(execute_checked(
        &checked(text),
        ExecutionLimits::unlimited(),
    ))
}

fn byte_storage_indices(pool: &ConstantPool) -> Vec<u32> {
    pool.iter()
        .filter_map(|(_, constant)| match constant {
            Constant::ByteString { storage } => Some(*storage),
            _ => None,
        })
        .collect()
}

struct TempSource {
    path: PathBuf,
}

impl TempSource {
    fn new(contents: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let ordinal = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "some-lang-intrinsics-{}-{ordinal}.lang",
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

fn run_cli_args(args: &[&str]) -> some_lang::driver::CliOutcome {
    let mut sources = SourceMap::new();
    let owned = args.iter().map(|arg| (*arg).to_owned()).collect::<Vec<_>>();
    run_cli(owned.into_iter(), &mut sources)
}

#[test]
fn raw_output_writes_exact_bytes_without_a_newline() {
    assert_eq!(
        run_main("import /fmt/raw as out; fn main() -> void { out::write_bytes(\"hello\"); }\n"),
        b"hello"
    );
}

#[test]
fn raw_output_decodes_newline_and_tab_escapes() {
    assert_eq!(
        run_main(
            "import /fmt/raw as out; fn main() -> void { out::write_bytes(\"a\\nb\\tc\"); }\n"
        ),
        b"a\nb\tc"
    );
}

#[test]
fn byte_and_decimal_writes_keep_source_order() {
    assert_eq!(
        run_main("import /fmt/raw as out; fn main() -> void { out::write_bytes(\"a\"); out::write_i64(42); out::write_bytes(\"\\n\"); }\n"),
        b"a42\n"
    );
}

#[test]
fn raw_decimal_output_handles_negative_and_minimum_values() {
    assert_eq!(
        run_main(
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 out::write_i64(-7);\n\
                 out::write_bytes(\" \");\n\
                 let minimum: i64 = -9223372036854775808;\n\
                 out::write_i64(minimum);\n\
             }\n"
        ),
        b"-7 -9223372036854775808"
    );
}

#[test]
fn string_literals_are_copyable_and_assignable_shared_references() {
    let output = run_main(
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let a = \"left\";\n\
             let b = a;\n\
             let @c: &[u8] = \"middle\";\n\
             c = \"right\";\n\
             out::write_bytes(a);\n\
             out::write_bytes(b);\n\
             out::write_bytes(c);\n\
         }\n",
    );
    assert_eq!(output, b"leftleftright");
}

#[test]
fn repeated_writes_preserve_shared_views() {
    let output = run_main(
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let s = \"hi\";\n\
             out::write_bytes(s);\n\
             out::write_bytes(s);\n\
             let t = s;\n\
             out::write_bytes(t);\n\
         }\n",
    );
    assert_eq!(output, b"hihihi");
}

#[test]
fn raw_output_accepts_a_temporary_string_literal() {
    assert_eq!(
        run_main(
            "import /fmt/raw as out; fn main() -> void { out::write_bytes(\"temporary\"); }\n"
        ),
        b"temporary"
    );
}

#[test]
fn distinct_literals_have_distinct_program_lifetime_storage() {
    let program = compile("import /fmt/raw as out; fn main() -> void { out::write_bytes(\"left\"); out::write_bytes(\"right\"); }\n");
    let storage = byte_storage_indices(&program.constants);
    assert_eq!(storage.len(), 2);
    assert_ne!(storage[0], storage[1]);

    let mut pool = program.constants.clone();
    let left = pool.byte_string(b"left").expect("left literal");
    let right = pool.byte_string(b"right").expect("right literal");
    assert_eq!(pool.bytes(left), Some(&b"left"[..]));
    assert_eq!(pool.bytes(right), Some(&b"right"[..]));
    assert_ne!(left, right);
}

#[test]
fn main_example_checks_runs_with_exit_zero_and_exact_output() {
    let source = "import /fmt/raw as out; fn main() -> void { out::write_bytes(\"a\"); out::write_i64(42); out::write_bytes(\"\\n\"); }\n";
    let checked = checked(source);
    assert!(!checked.report.analysis.bad);
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    assert_eq!(output_of(outcome), b"a42\n");

    let temp = TempSource::new(source);
    let outcome = run_cli_args(&["run", &temp.display()]);
    assert_eq!(outcome.code, some_lang::driver::EXIT_SUCCESS);
    assert_eq!(outcome.output, b"a42\n");
}

#[test]
fn abort_returns_exit_three_without_source_cleanup() {
    let source = "import /fmt/raw as out;\n\
                  struct Guard {} drop(g: &mut Guard) { out::write_bytes(\"cleanup\"); }\n\
                  fn main() -> void {\n\
                      let guard = Guard {};\n\
                      let s = \"before abort\";\n\
                      out::write_bytes(s);\n\
                      abort();\n\
                  }\n";
    let outcome = execute_checked(&checked(source), ExecutionLimits::unlimited());
    match outcome {
        ExecutionOutcome::Aborted { reason, output, .. } => {
            assert_eq!(reason.kind, AbortReasonKind::SourceAbort);
            assert_eq!(output, b"before abort");
        }
        other => panic!("expected source abort, got {other:?}"),
    }
    let temp = TempSource::new(source);
    let outcome = run_cli_args(&["run", &temp.display()]);
    assert_eq!(outcome.code, some_lang::driver::EXIT_SOURCE_ABORT);
    assert_eq!(outcome.output, b"before abort");
}

#[test]
fn abort_in_a_callee_propagates_may_abort_and_checks() {
    let source = "fn stop() -> never { abort() }\n\
                  fn main() -> void {\n\
                      let value: i64 = 1;\n\
                      stop();\n\
                  }\n";
    let checked = checked(source);
    assert!(!checked.report.analysis.bad);
    assert!(checked.report.analysis.may_abort);
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    match outcome {
        ExecutionOutcome::Aborted { reason, output, .. } => {
            assert_eq!(reason.kind, AbortReasonKind::SourceAbort);
            assert!(output.is_empty());
        }
        other => panic!("expected abort from callee, got {other:?}"),
    }
}

#[test]
fn prior_bad_before_abort_remains_a_capability_rejection() {
    let source = "fn main() -> void {\n\
                      let @x: i64 = 1;\n\
                      let r = &mut x;\n\
                      let s = move r;\n\
                      let t = move r;\n\
                      abort();\n\
                  }\n";
    let program = compile(source);
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err("the Bad use-after-move must survive the later abort");
    assert!(diagnostics
        .iter()
        .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::Capability(_))));
}

#[test]
fn output_and_trace_are_deterministic() {
    let source = "import /fmt/raw as out;\n\
                  fn main() -> void {\n\
                      out::write_bytes(\"x\");\n\
                      out::write_i64(-1);\n\
                      out::write_bytes(\"y\");\n\
                  }\n";
    let run = || {
        let (outcome, trace) = program::inspect(&checked(source), |machine| {
            machine.trace().events().to_vec()
        });
        (output_of(outcome), trace)
    };
    let first = run();
    assert_eq!(first.0, b"x-1y");
    assert!(!first.1.is_empty());
    assert_eq!(first, run());
}

#[test]
fn mir_dump_is_sparse_for_byte_strings_and_has_no_pointer_text() {
    let program =
        compile("import /fmt/raw as out; fn main() -> void { out::write_bytes(\"hello\"); }\n");
    let mut dump = String::new();
    dump_program(&program, DumpMode::Mir, &mut dump).expect("mir dump");
    assert!(dump.contains("Constant {"));
    assert!(!dump.contains("hello"));
    assert!(!dump.contains("0x"));
    assert!(!dump.contains("Bytes("));
}
