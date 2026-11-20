//! Durable structural audit for completed milestones M0-M3 and partial M4.
//!
//! These assertions are intentionally independent of any one source fixture.
//! They protect invariants that must remain true as the compiler grows:
//!
//! - the library never exits the process or keeps mutable global state;
//! - `analysis` and `runtime` do not depend on each other;
//! - persistent compiler data stays deterministically ordered;
//! - finalized typed MIR has one terminator per block and a real source span on
//!   every operation and terminator;
//! - repeated MIR dumps are byte-identical and contain no pointer text;
//! - a configured analysis limit can never turn into acceptance;
//! - a capability failure remains an ordinary rejection;
//! - the normal check/run path works for a small accepted program.
//!
//! The test is read-only, deterministic, and finishes in well under ten seconds.

use std::fs;
use std::path::{Path, PathBuf};

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::diagnostic::DiagnosticCode;
use some_lang::driver::{check_main, compile_source, dump_program, execute_checked};
use some_lang::dump::DumpMode;
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

fn workspace() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn rust_sources(root: &Path) -> Vec<PathBuf> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        let entries = fs::read_dir(dir).unwrap_or_else(|error| {
            panic!("cannot read source directory {}: {error}", dir.display())
        });
        for entry in entries {
            let path = entry.expect("source directory entry").path();
            if path.is_dir() {
                walk(&path, out);
            } else if path.extension().is_some_and(|extension| extension == "rs") {
                out.push(path);
            }
        }
    }

    let mut files = Vec::new();
    walk(&root.join("src"), &mut files);
    files.sort();
    files
}

fn code_lines(path: &Path) -> Vec<(usize, String)> {
    let text = fs::read_to_string(path)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
    text.lines()
        .enumerate()
        .filter(|(_, line)| {
            let trimmed = line.trim_start();
            !trimmed.starts_with("//")
        })
        .map(|(index, line)| (index + 1, line.to_owned()))
        .collect()
}

fn assert_no_match(needle: &str, allow: impl Fn(&Path) -> bool) {
    let mut hits = Vec::new();
    for path in rust_sources(&workspace()) {
        if allow(&path) {
            continue;
        }
        for (line, text) in code_lines(&path) {
            if text.contains(needle) {
                hits.push(format!("{}:{line}: {}", path.display(), text.trim()));
            }
        }
    }
    assert!(
        hits.is_empty(),
        "forbidden `{needle}` in library code:\n{}",
        hits.join("\n")
    );
}

fn compile(name: &str, text: &str) -> some_lang::driver::CompiledProgram {
    compile_source(name, text).unwrap_or_else(|diagnostics| {
        panic!("{name} failed to compile: {diagnostics:#?}");
    })
}

fn dump(program: &some_lang::driver::CompiledProgram) -> String {
    let mut text = String::new();
    dump_program(program, DumpMode::Mir, &mut text).expect("MIR dump");
    text
}

#[test]
fn library_sources_have_no_exit_todo_or_mutable_global_state() {
    // `main.rs` is the single owner of process status.
    for needle in ["todo!(", "unimplemented!(", "process::exit", "static mut "] {
        assert_no_match(needle, |path| {
            path.file_name().is_some_and(|name| name == "main.rs")
        });
    }
}

#[test]
fn analysis_and_runtime_do_not_import_each_other() {
    let root = workspace().join("src");
    let analysis = root.join("analysis");
    let runtime = root.join("runtime");

    for path in rust_sources(&workspace()) {
        let forbidden = if path.starts_with(&analysis) {
            Some("crate::runtime")
        } else if path.starts_with(&runtime) {
            Some("crate::analysis")
        } else {
            None
        };
        let Some(forbidden) = forbidden else {
            continue;
        };
        for (line, text) in code_lines(&path) {
            assert!(
                !text.contains(forbidden),
                "{}:{line} violates the engine dependency rule: {}",
                path.display(),
                text.trim()
            );
        }
    }
}

#[test]
fn persistent_compiler_data_uses_deterministic_ordered_maps() {
    // Randomized map iteration must not reach compiler decisions or dumps.
    assert_no_match("HashMap", |_| false);
    assert_no_match("HashSet", |_| false);
}

#[test]
fn finalized_mir_has_one_terminator_per_block_and_real_spans() {
    let program = compile(
        "spans.lang",
        "fn id<T>(value: T) -> T { move value }\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let y: i64 = id(1);\n\
             if (y > x) { let z: i64 = y + 1; }\n\
         }\n",
    );

    let mut blocks = 0_usize;
    let mut operations = 0_usize;
    for body in &program.bodies {
        for (block_id, block) in body.iter_blocks() {
            blocks += 1;
            assert!(
                !block.terminator.source.primary.is_synthetic(),
                "block {block_id} in {} has a synthetic terminator span",
                body.id
            );
            let terminator_point = body
                .terminator_point(block_id)
                .expect("every block has a terminator point");
            assert_eq!(terminator_point.operation as usize, block.operations.len());
            assert!(
                body.terminator_at(terminator_point).is_some(),
                "block {block_id} has no resolvable terminator"
            );

            for (index, operation) in block.operations.iter().enumerate() {
                operations += 1;
                assert!(
                    !operation.source.primary.is_synthetic(),
                    "{} operation {index} in block {block_id} has a synthetic span",
                    body.id
                );
                let point = body
                    .point(block_id, index as u32)
                    .expect("operation point is in range");
                assert_eq!(
                    body.operation_at(point).map(|found| found.kind.clone()),
                    Some(operation.kind.clone())
                );
            }
        }
    }
    assert!(blocks > 0, "the sample program must produce blocks");
    assert!(operations > 0, "the sample program must produce operations");

    let text = dump(&program);
    assert!(
        !text.contains("<synthetic>"),
        "a successful compile must not dump synthetic operation spans"
    );
    assert!(
        !text.contains("Unresolved"),
        "finalized typed MIR must not retain unresolved requests"
    );
    assert!(
        !text.contains("0x"),
        "MIR dumps must not expose pointer-shaped addresses"
    );
}

#[test]
fn repeated_mir_dump_is_byte_identical() {
    let source = "fn main() -> void {\n\
                      let @x: i64 = 1;\n\
                      let @y: i64 = x + 2;\n\
                      if (y > 1) { print_i64(y); }\n\
                  }\n";

    let first = dump(&compile("deterministic.lang", source));
    let second = dump(&compile("deterministic.lang", source));
    let third = dump(&compile("deterministic.lang", source));
    assert_eq!(first, second);
    assert_eq!(second, third);
    assert!(!first.is_empty());
}

#[test]
fn analysis_limits_cannot_turn_into_acceptance() {
    let source = "fn main() -> void {\n\
                      let @x: i64 = 1;\n\
                      let @y: i64 = x + 2;\n\
                  }\n";

    let accepted = check_main(compile("limit_ok.lang", source), &AnalysisLimits::default());
    assert!(
        accepted.is_ok(),
        "the sample must be accepted with normal limits: {accepted:#?}"
    );

    let rejected = check_main(
        compile("limit_small.lang", source),
        &AnalysisLimits::new(0, 0, 0),
    );
    let diagnostics = rejected.expect_err("a zero limit cannot produce acceptance");
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::ResourceLimit(_))),
        "limit failure must be reported as a resource-limit diagnostic: {diagnostics:#?}"
    );
}

#[test]
fn capability_failure_is_an_ordinary_rejection() {
    let source = "fn main() -> void {\n\
                      let @x: i64 = 1;\n\
                      let first: i64 = move x;\n\
                      let second: i64 = move x;\n\
                  }\n";

    let diagnostics = check_main(compile("bad_move.lang", source), &AnalysisLimits::default())
        .expect_err("a use-after-move must be rejected");
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::Capability(_))),
        "use-after-move must be a capability rejection: {diagnostics:#?}"
    );
}

#[test]
fn small_accepted_program_checks_runs_and_emits_exact_output() {
    let source = "fn main() -> void {\n\
                      print(\"audit\\n\");\n\
                      print_i64(-7);\n\
                  }\n";

    let checked = check_main(compile("run.lang", source), &AnalysisLimits::default())
        .expect("the sample must check");

    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => {
            assert_eq!(output, b"audit\n-7");
        }
        other => panic!("small accepted program must return normally, got {other:?}"),
    }
}
