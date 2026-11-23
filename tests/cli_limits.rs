//! CLI execution-budget regressions.
//!
//! The `run` subcommand installs a finite default `ExecutionLimits` budget.
//! Nonterminating source therefore produces a structured incomplete result and
//! exit 2 instead of running forever, while the documented matrix example still
//! completes under the same default.

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use some_lang::driver::{EXIT_SUCCESS, EXIT_USAGE_IO_RESOURCE_LIMIT};

const RUNAWAY_DEADLINE: Duration = Duration::from_secs(5);
const ROW_PIPELINE_DEADLINE: Duration = Duration::from_secs(30);

struct TempSource {
    path: PathBuf,
}

impl TempSource {
    fn new(contents: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let ordinal = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "some-lang-cli-limit-{}-{ordinal}.lang",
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

fn workspace() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn run_with_deadline(args: &[&str], deadline: Duration) -> (Output, Duration) {
    let binary = env!("CARGO_BIN_EXE_some-lang");
    let mut child = Command::new(binary)
        .args(args)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn some-lang binary");
    let start = Instant::now();

    loop {
        match child.try_wait().expect("poll some-lang process") {
            Some(_) => {
                let elapsed = start.elapsed();
                let output = child.wait_with_output().expect("collect some-lang output");
                return (output, elapsed);
            }
            None if start.elapsed() >= deadline => {
                let _ = child.kill();
                let output = child.wait_with_output().expect("collect killed output");
                panic!(
                    "some-lang did not finish within {deadline:?}\nstdout: {}\nstderr: {}",
                    String::from_utf8_lossy(&output.stdout),
                    String::from_utf8_lossy(&output.stderr)
                );
            }
            None => std::thread::sleep(Duration::from_millis(5)),
        }
    }
}

#[test]
fn nonterminating_run_hits_the_default_limit_and_exits_two() {
    let source = TempSource::new(
        "fn main() -> void {\n\
             print_i64(7);\n\
             while (true) {\n\
                 let x: i64 = 1;\n\
             }\n\
         }\n",
    );
    let path = source.display();
    let (output, elapsed) = run_with_deadline(&["run", "--test-output", &path], RUNAWAY_DEADLINE);

    assert!(
        elapsed < RUNAWAY_DEADLINE,
        "the default execution bound must stop a runaway run promptly, took {elapsed:?}"
    );
    assert_eq!(
        output.status.code(),
        Some(EXIT_USAGE_IO_RESOURCE_LIMIT),
        "expected the resource-limit exit code, stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        output.stdout, b"7",
        "stdout emitted before the limit must be preserved"
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("instruction limit reached"),
        "expected a clear execution-limit diagnostic, got: {stderr}"
    );
    assert!(
        !stderr.contains("internal defect"),
        "a budget exhaustion must not be classified as an internal defect: {stderr}"
    );
}

#[test]
fn row_pipeline_still_runs_to_completion_under_the_default_limit() {
    let path: &Path = &workspace().join("examples/row_pipeline.lang");
    let (output, _) = run_with_deadline(
        &["run", "--test-output", &path.to_string_lossy()],
        ROW_PIPELINE_DEADLINE,
    );

    assert_eq!(
        output.status.code(),
        Some(EXIT_SUCCESS),
        "row_pipeline must still complete, stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        output.stdout,
        include_bytes!("../examples/row_pipeline.stdout"),
        "row_pipeline stdout must match the documented expected output"
    );
}
