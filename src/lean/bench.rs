//! Run with `cargo test --release --lib lean::bench::interpreters -- --ignored --nocapture`.
//! Each input must check, use no host services, and abort on a wrong result.

use super::{abi, capture};
use crate::analysis::AnalysisLimits;
use crate::driver::{
    build_runtime_program, check_main, compile_file, DEFAULT_CLI_INSTRUCTION_LIMIT,
};
use crate::runtime::{ExecutionLimits, ExecutionOutcome, Machine, ObservedValue};
use crate::source::SourceMap;
use std::path::Path;
use std::time::{Duration, Instant};

const ROUNDS: usize = 9;

fn sample(mut run: impl FnMut()) -> Duration {
    let start = Instant::now();
    let mut count = 0;
    loop {
        run();
        count += 1;
        let elapsed = start.elapsed();
        if elapsed >= Duration::from_millis(5) {
            return elapsed / count;
        }
    }
}

fn median(mut times: [Duration; ROUNDS]) -> f64 {
    times.sort_unstable();
    times[ROUNDS / 2].as_secs_f64() * 1000.0
}

fn measure(path: &Path) {
    let start = Instant::now();
    let program = compile_file(&mut SourceMap::default(), path, None).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    let check = start.elapsed().as_secs_f64() * 1000.0;
    let program = &checked.program;
    let entry = program.body_of[&program.entry_main().unwrap().def_id];
    let runtime = build_runtime_program(program);
    // Capture interns concrete types. Keep Rust's type table in its initial state.
    let mut source = build_runtime_program(program);
    let image = capture::compile(program, &mut source, entry).unwrap().value;
    let limits = ExecutionLimits::with_instruction_limit(DEFAULT_CLI_INSTRUCTION_LIMIT);
    let rust = |checks| {
        let mut machine = Machine::for_checked_program(&runtime, limits, checks);
        let outcome = machine.execute(entry);
        assert!(
            matches!(
                outcome,
                ExecutionOutcome::Returned {
                    value: ObservedValue::Unit,
                    ..
                }
            ),
            "{}: {outcome:?}",
            path.display()
        );
        machine.instruction_count()
    };
    let lean = || {
        let report = abi::interpret(image.share(), DEFAULT_CLI_INSTRUCTION_LIMIT);
        if report.code() != 0 {
            panic!("{}: {}", path.display(), abi::report_message(report).text());
        }
    };
    // Warm each machine once. Reuse only the program, never the execution state.
    let steps = rust(true);
    assert_eq!(rust(false), steps);
    lean();
    let mut times = [[Duration::ZERO; ROUNDS]; 3];
    let mut build = [Duration::ZERO; ROUNDS];
    let mut capture = [Duration::ZERO; ROUNDS];
    for round in 0..ROUNDS {
        let start = Instant::now();
        let mut source = build_runtime_program(program);
        build[round] = start.elapsed();
        let start = Instant::now();
        let captured = capture::compile(program, &mut source, entry).unwrap();
        capture[round] = start.elapsed();
        drop(captured);
        drop(source);
        // Rotate the order to distribute cache and clock effects.
        for offset in 0..3 {
            let i = (round + offset) % 3;
            times[i][round] = sample(|| match i {
                0 => {
                    rust(true);
                }
                1 => {
                    rust(false);
                }
                _ => lean(),
            });
        }
    }
    let [rust, fast, lean] = times.map(median);
    println!(
        "{},{steps},{check:.4},{:.4},{:.4},{rust:.4},{fast:.4},{lean:.4},{:.2},{:.2}",
        path.file_stem().unwrap().to_string_lossy(),
        median(build),
        median(capture),
        lean / rust,
        lean / fast
    );
}

#[test]
#[ignore = "manual interpreter benchmark"]
fn interpreters() {
    let start = Instant::now();
    abi::initialize().unwrap();
    println!(
        "Lean initialization {:.3} ms",
        start.elapsed().as_secs_f64() * 1000.0
    );
    println!("case,rust_steps,check_ms,build_ms,capture_ms,rust_ms,rust_no_checks_ms,lean_ms,lean_over_rust,lean_over_no_checks");
    let dir =
        std::env::var_os("SOME_BENCH_DIR").unwrap_or_else(|| "tests/fixtures/interpreters".into());
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "lang"))
        .collect();
    assert!(!paths.is_empty());
    paths.sort();
    for path in paths {
        measure(&path);
    }
}
