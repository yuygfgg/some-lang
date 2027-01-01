//! Deterministic analysis measurements for representative accepted programs.
//!
//! Counts are reported as a compact table. Exact values are pinned only for
//! small stable examples; `row_pipeline` is large enough that only sanity upper
//! bounds are imposed, while equality across two runs still checks determinism.

#[path = "support/program.rs"]
pub mod program;

use program::compile;
use some_lang::analysis::context::{table_counts, TableCounts};
use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::Diagnostic;
use some_lang::driver::{analyze_main, dump_analysis, CompiledProgram};

#[derive(Clone, Debug, Eq, PartialEq)]
struct Measurement {
    counts: MeasurementCounts,
    /// Context and waiter identities in solver table order.
    table_order: Vec<String>,
    /// The full deterministic analysis dump.
    dump: String,
}

fn measure(program: &CompiledProgram) -> Result<Measurement, Vec<Diagnostic>> {
    let report = analyze_main(program, &AnalysisLimits::default())?;
    let TableCounts {
        contexts,
        waiters,
        facts,
    } = table_counts(&report.analysis.contexts, &report.analysis.waiters);

    let mut partition_entries = 0_usize;
    let mut point_facts = 0_usize;
    let mut table_order = Vec::new();
    for (id, data) in report.analysis.contexts.iter() {
        let key = data.key();
        partition_entries = partition_entries.saturating_add(key.entry.entry_count());
        for state in data.nodes.values() {
            partition_entries = partition_entries.saturating_add(state.entry_count());
            point_facts += state.fact_count();
        }
        for state in data.exits.values() {
            partition_entries = partition_entries.saturating_add(state.entry_count());
        }
        table_order.push(format!(
            "context {id} body {} args {:?} status {} may-abort {}",
            key.body, key.type_arguments, data.bad, data.may_abort
        ));
    }
    for (id, waiter) in report.analysis.waiters.iter() {
        let caller = report
            .analysis
            .contexts
            .get(waiter.caller)
            .expect("waiter caller");
        assert!(caller.nodes.contains_key(&waiter.call_point));
        assert!(report.analysis.contexts.get(waiter.callee).is_some());
        partition_entries = partition_entries.saturating_add(waiter.suspended_caller.entry_count());
        table_order.push(format!(
            "waiter {id} caller {} callee {} call-site {}",
            waiter.caller, waiter.callee, waiter.call_site
        ));
    }

    let mut dump = String::new();
    dump_analysis(&report, &mut dump).expect("analysis dump");
    Ok(Measurement {
        counts: MeasurementCounts {
            contexts,
            waiters,
            partition_entries,
            stored_facts: facts,
            point_facts,
            processed_items: report.analysis.processed_items,
        },
        table_order,
        dump,
    })
}

fn measure_source(name: &str, source: &str) -> Measurement {
    let program = compile(name, source);
    measure(&program)
        .unwrap_or_else(|diagnostics| panic!("{name} must analyze, got {diagnostics:?}"))
}

fn assert_repeatable(name: &str, source: &str) -> Measurement {
    let first = measure_source(name, source);
    let second = measure_source(name, source);
    assert_eq!(
        first, second,
        "{name}: repeated analysis must produce identical counts, table order, and dump"
    );
    let counts = first.counts;
    println!(
        "measure {name}: contexts={} waiters={} partition-entries={} stored-facts={} point-facts={} work-items={}",
        counts.contexts, counts.waiters, counts.partition_entries, counts.stored_facts,
        counts.point_facts, counts.processed_items
    );
    first
}

fn assert_counts(name: &str, actual: &Measurement, expected: MeasurementCounts) {
    assert_eq!(
        actual.counts, expected,
        "{name}: pinned measurement changed"
    );
}

// Pin storage and expanded program points separately. A change in the
// encoding can save space without changing any point's input state.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct MeasurementCounts {
    contexts: usize,
    waiters: usize,
    partition_entries: usize,
    stored_facts: usize,
    point_facts: usize,
    processed_items: u64,
}

const ARITHMETIC_LOOP: &str = "fn main() -> void {\n\
        let @total: i64 = 0;\n\
        let @index: i64 = 0;\n\
        while (index < 5) {\n\
            total = total + index;\n\
            index = index + 1;\n\
        }\n\
    }\n";

const CLOSURES: &str = "fn main() -> void {\n\
        let offset: i64 = 10;\n\
        let f = |v: i64| v + offset;\n\
        let _ = f(2);\n\
        let _ = f(3);\n\
    }\n";

const GENERATORS: &str = "gen counter(n: i64) -> i64 {\n\
        let @i: i64 = 0;\n\
        while (i < n) { yield i; i += 1; }\n\
    }\n\
    fn main() -> void {\n\
        let @g = counter(3);\n\
        let a0 = next(&mut g);\n\
        match (move a0) { Option::Some(v) => { drop v; }, Option::None => {} }\n\
        let a1 = next(&mut g);\n\
        match (move a1) { Option::Some(v) => { drop v; }, Option::None => {} }\n\
        let a2 = next(&mut g);\n\
        match (move a2) { Option::Some(v) => { drop v; }, Option::None => {} }\n\
        let a3 = next(&mut g);\n\
        match (move a3) { Option::Some(v) => { drop v; }, Option::None => {} }\n\
    }\n";

const RECURSION: &str = "fn factorial(n: i64) -> i64 {\n\
        if (n <= 1) { 1 } else { n * factorial(n - 1) }\n\
    }\n\
    fn is_even(n: i64) -> bool {\n\
        if (n == 0) { true } else { is_odd(n - 1) }\n\
    }\n\
    fn is_odd(n: i64) -> bool {\n\
        if (n == 0) { false } else { is_even(n - 1) }\n\
    }\n\
    fn main() -> void {\n\
        let a: i64 = factorial(5);\n\
        let b = is_even(4);\n\
    }\n";

const ARRAYS: &str = "fn main() -> void {\n\
        let @a: Array<i64> = [1, 2, 3];\n\
        let x: i64 = a[1];\n\
        push(&mut a, 4);\n\
        let removed = remove(&mut a, 0);\n\
        drop removed;\n\
        drop x;\n\
        drop a;\n\
    }\n";

#[test]
fn arithmetic_and_loop_measurement_is_deterministic() {
    let measured = assert_repeatable("arithmetic_loop", ARITHMETIC_LOOP);
    assert_counts(
        "arithmetic_loop",
        &measured,
        MeasurementCounts {
            contexts: 1,
            waiters: 0,
            partition_entries: 53,
            stored_facts: 221,
            point_facts: 1773,
            processed_items: 70,
        },
    );
}

#[test]
fn closure_measurement_is_deterministic() {
    let measured = assert_repeatable("closures", CLOSURES);
    assert_counts(
        "closures",
        &measured,
        MeasurementCounts {
            contexts: 3,
            waiters: 2,
            partition_entries: 79,
            stored_facts: 451,
            point_facts: 2003,
            processed_items: 73,
        },
    );
}

#[test]
fn generator_measurement_is_deterministic() {
    let measured = assert_repeatable("generators", GENERATORS);
    assert_counts(
        "generators",
        &measured,
        MeasurementCounts {
            contexts: 2,
            waiters: 0,
            partition_entries: 225,
            stored_facts: 2904,
            point_facts: 19211,
            processed_items: 189,
        },
    );
}

#[test]
fn recursion_measurement_is_deterministic() {
    let measured = assert_repeatable("recursion", RECURSION);
    assert_counts(
        "recursion",
        &measured,
        MeasurementCounts {
            contexts: 4,
            waiters: 5,
            partition_entries: 155,
            stored_facts: 680,
            point_facts: 2995,
            processed_items: 164,
        },
    );
}

#[test]
fn array_measurement_is_deterministic() {
    let measured = assert_repeatable("arrays", ARRAYS);
    // The literal establishes the next insertion position until the push.
    assert!(measured.dump.contains("AppendPosition("));
    assert_counts(
        "arrays",
        &measured,
        MeasurementCounts {
            contexts: 1,
            waiters: 0,
            partition_entries: 47,
            stored_facts: 238,
            point_facts: 1629,
            processed_items: 45,
        },
    );
}

#[test]
fn row_pipeline_measurement_is_deterministic_and_sane() {
    let source = include_str!("../examples/row_pipeline.lang");
    let measured = assert_repeatable("row_pipeline", source).counts;
    // The pipeline is large; only sanity bounds are pinned. Re-running must
    // still reproduce the exact counts, table order, and dump (checked above).
    assert!(measured.contexts > 0 && measured.contexts < 1_000);
    assert!(measured.waiters < 1_000);
    assert!(measured.partition_entries > 0);
    assert!(measured.stored_facts > 0);
    assert!(measured.point_facts > 0);
    assert!(measured.processed_items > 0);
    println!(
        "measure row_pipeline bounds: contexts < 1000, waiters < 1000, partition-entries > 0, stored-facts > 0, point-facts > 0, work-items > 0"
    );
}

#[test]
fn equivalent_literal_calls_reuse_the_same_context() {
    let checked = program::checked(
        "literal_calls.lang",
        r#"
        import /fmt/raw as out;
        fn choose(a: &[u8], b: &[u8]) -> &[u8] {
            if (len(a) == 0) { b } else { a }
        }
        fn main() -> void {
            let kept = choose("a", "b");
            out::write_bytes(choose("c", "d"));
            out::write_bytes(choose("", "e"));
            out::write_bytes(kept);
        }
        "#,
    );
    let choose = program::body_id(&checked.program, "choose");
    let calls = checked
        .report
        .analysis
        .contexts
        .iter()
        .filter(|(_, c)| c.key().body == choose)
        .count();
    assert_eq!(calls, 1);
}

/// Run with `cargo test --release --test analysis_measurements gui_player -- --ignored --nocapture`.
/// Read the counts without expanding every stored point or invoking the native backend.
#[test]
#[ignore = "large ownership analysis benchmark"]
fn gui_player() {
    use some_lang::driver::{check_main, compile_project};
    use some_lang::source::SourceMap;
    use std::path::Path;
    use std::time::Instant;

    let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/gui_player/some.toml");
    let program = compile_project(&mut SourceMap::new(), &manifest, None, None).unwrap();
    let start = Instant::now();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    let elapsed = start.elapsed();
    let analysis = &checked.report.analysis;
    let counts = table_counts(&analysis.contexts, &analysis.waiters);
    println!(
        "measure gui_player: check-main={elapsed:?} contexts={} waiters={} stored-facts={} work-items={}",
        counts.contexts, counts.waiters, counts.facts, analysis.processed_items
    );
}
