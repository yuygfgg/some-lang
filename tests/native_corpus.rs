#![cfg(feature = "native")]

use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{
    check_main, compile_mir_test_file, execute_checked, EXIT_SOURCE_ABORT, EXIT_SUCCESS,
};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};
use some_lang::source::SourceMap;
use std::path::Path;

#[path = "support/native.rs"]
mod native;

fn compare(path: &Path, optimize: bool) -> Result<(), String> {
    let mut sources = SourceMap::new();
    let program = compile_mir_test_file(&mut sources, path, None)
        .map_err(|diagnostics| format!("compile rejected: {diagnostics:?}"))?;
    let checked = check_main(program, &AnalysisLimits::default())
        .map_err(|diagnostics| format!("check rejected: {diagnostics:?}"))?;
    let (expected_status, expected_bytes) =
        match execute_checked(&checked, ExecutionLimits::with_instruction_limit(1_000_000)) {
            ExecutionOutcome::Returned { output, .. } => (EXIT_SUCCESS, output),
            ExecutionOutcome::Aborted { output, .. } => (EXIT_SOURCE_ABORT, output),
            outcome => return Err(format!("unexpected interpreter outcome: {outcome:?}")),
        };
    let native = native::run(&checked, optimize)?;
    if native.status.code() != Some(expected_status) || native.stdout != expected_bytes {
        return Err(format!(
            "expected exit {expected_status} and {expected_bytes:?}, got {} and {:?}\nstderr: {}",
            native.status,
            native.stdout,
            String::from_utf8_lossy(&native.stderr)
        ));
    }
    Ok(())
}

fn run_corpus(optimize: bool) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cases/regression");
    let mut failures = Vec::new();
    for group in ["valid", "valid_run"] {
        let mut paths: Vec<_> = root
            .join(group)
            .read_dir()
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| path.extension().is_some_and(|ext| ext == "lang"))
            .collect();
        paths.sort();
        assert!(!paths.is_empty(), "missing regression corpus: {group}");
        for path in paths {
            if let Err(error) = compare(&path, optimize) {
                failures.push(format!("{}: {error}", path.display()));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn debug_executables_match_the_interpreter() {
    run_corpus(false);
}

#[test]
fn optimized_executables_match_the_interpreter() {
    run_corpus(true);
}
