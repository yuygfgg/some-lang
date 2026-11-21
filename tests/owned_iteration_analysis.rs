//! Regression coverage for coarse owned element movement and borrowing.
//!
//! Dynamic indexed places keep one element family per aggregate slot: every
//! dynamic index of an owned array, inline array, or slice is the same abstract
//! member. Extracting one member keeps the base full and owned, which is enough
//! for owned `for` loops. Provably constant indices over known-length arrays use
//! prepared element children and reject same-index double moves statically.

use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{
    build_runtime_program, check_main, compile_mir_test_source, execute_checked, CheckedProgram,
    CompiledProgram,
};
use some_lang::ids::BodyId;
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine, ObservedValue};
use some_lang::types::IntType;

fn compiled(name: &str, text: &str) -> CompiledProgram {
    compile_mir_test_source(name, text)
        .unwrap_or_else(|diagnostics| panic!("expected compilation, got {diagnostics:?}"))
}

fn checked(name: &str, text: &str) -> CheckedProgram {
    let program = compiled(name, text);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a checked program, got {diagnostics:?}"))
}

fn body_id(program: &CompiledProgram, name: &str) -> BodyId {
    let definition = program.definitions.value(name).expect("value").def_id;
    *program.body_of.get(&definition).expect("body")
}

fn runtime_for(program: CompiledProgram) -> some_lang::runtime::RuntimeProgram {
    build_runtime_program(&program)
}

fn returned(outcome: ExecutionOutcome) -> ObservedValue {
    match outcome {
        ExecutionOutcome::Returned { value, .. } => value,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

fn run_compute(program: CompiledProgram) -> ObservedValue {
    let compute = body_id(&program, "compute");
    let runtime = runtime_for(program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    returned(machine.execute(compute))
}

fn assert_i64(value: &ObservedValue, expected: u64) {
    match value {
        ObservedValue::Integer { ty, bits } if *ty == IntType::I64 && *bits == expected => {}
        other => panic!("expected i64 {expected}, got {other:?}"),
    }
}

fn owned_sum_source() -> &'static str {
    "fn main() -> void {\n\
         let values: Array<i64> = [1, 2, 3];\n\
         let @sum: i64 = 0;\n\
         for (value in move values) { sum += value; }\n\
     }\n\
     fn compute() -> i64 {\n\
         let values: Array<i64> = [1, 2, 3];\n\
         let @sum: i64 = 0;\n\
         for (value in move values) { sum += value; }\n\
         sum\n\
     }\n"
}

#[test]
fn owned_array_loop_sum_checks_and_runs() {
    let program = checked("owned_iteration_sum.lang", owned_sum_source());
    assert!(!program.report.analysis.bad);
    let outcome = execute_checked(&program, ExecutionLimits::unlimited());
    assert!(matches!(outcome, ExecutionOutcome::Returned { .. }));
    assert_i64(
        &run_compute(compiled("owned_iteration_sum.lang", owned_sum_source())),
        6,
    );
}

#[test]
fn tuple_item_pattern_destructures_owned_elements() {
    let source = "fn main() -> void {\n\
         let pairs: Array<(i64, i64)> = [(1, 2), (3, 4)];\n\
         let @sum: i64 = 0;\n\
         for ((left, right) in move pairs) { sum += left + right; }\n\
     }\n\
     fn compute() -> i64 {\n\
         let pairs: Array<(i64, i64)> = [(1, 2), (3, 4)];\n\
         let @sum: i64 = 0;\n\
         for ((left, right) in move pairs) { sum += left + right; }\n\
         sum\n\
     }\n";
    let program = checked("owned_iteration_tuple.lang", source);
    assert!(!program.report.analysis.bad);
    assert_i64(
        &run_compute(compiled("owned_iteration_tuple.lang", source)),
        10,
    );
}

#[test]
fn empty_owned_array_loop_checks_and_runs_zero_times() {
    let source = "fn main() -> void {\n\
         let values: Array<i64> = [];\n\
         let @sum: i64 = 0;\n\
         for (value in move values) { sum += value; }\n\
     }\n\
     fn compute() -> i64 {\n\
         let values: Array<i64> = [];\n\
         let @sum: i64 = 0;\n\
         for (value in move values) { sum += value; }\n\
         sum\n\
     }\n";
    let program = checked("owned_iteration_empty.lang", source);
    assert!(!program.report.analysis.bad);
    assert_i64(
        &run_compute(compiled("owned_iteration_empty.lang", source)),
        0,
    );
}

#[test]
fn early_break_ends_owned_iteration() {
    let source = "fn main() -> void {\n\
         let values: Array<i64> = [1, 2, 3, 4];\n\
         let @sum: i64 = 0;\n\
         for (value in move values) {\n\
             if (value == 2) { break; }\n\
             sum += value;\n\
         }\n\
     }\n\
     fn compute() -> i64 {\n\
         let values: Array<i64> = [1, 2, 3, 4];\n\
         let @sum: i64 = 0;\n\
         for (value in move values) {\n\
             if (value == 2) { break; }\n\
             sum += value;\n\
         }\n\
         sum\n\
     }\n";
    let program = checked("owned_iteration_break.lang", source);
    assert!(!program.report.analysis.bad);
    assert_i64(
        &run_compute(compiled("owned_iteration_break.lang", source)),
        1,
    );
}

#[test]
fn move_two_different_indices_sequentially() {
    let source = "fn main() -> void {\n\
         let @values: Array<i64> = [1, 2, 3];\n\
         let first: i64 = move values[0];\n\
         let second: i64 = move values[1];\n\
         let @sum: i64 = first + second;\n\
     }\n\
     fn compute() -> i64 {\n\
         let @values: Array<i64> = [1, 2, 3];\n\
         let first: i64 = move values[0];\n\
         let second: i64 = move values[1];\n\
         first + second\n\
     }\n";
    let program = checked("owned_iteration_indices.lang", source);
    assert!(!program.report.analysis.bad);
    assert_i64(
        &run_compute(compiled("owned_iteration_indices.lang", source)),
        3,
    );
}

#[test]
fn read_element_after_push_keeps_the_base_family_usable() {
    let source = "fn main() -> void {\n\
         let @values: Array<i64> = [1, 2];\n\
         push(&mut values, 3);\n\
         let first: i64 = values[0];\n\
         let last: i64 = values[2];\n\
         let @sum: i64 = first + last;\n\
     }\n\
     fn compute() -> i64 {\n\
         let @values: Array<i64> = [1, 2];\n\
         push(&mut values, 3);\n\
         let first: i64 = values[0];\n\
         let last: i64 = values[2];\n\
         first + last\n\
     }\n";
    let program = checked("owned_iteration_push.lang", source);
    assert!(!program.report.analysis.bad);
    assert_i64(
        &run_compute(compiled("owned_iteration_push.lang", source)),
        4,
    );
}

#[test]
fn exclusive_slice_loop_writes_check_and_restore_the_base() {
    let source = "fn main() -> void {\n\
         let @values: [i64; 3] = [1, 2, 3];\n\
         for (value in &mut values[..]) { *value += 10; }\n\
     }\n\
     fn compute() -> i64 {\n\
         let @values: [i64; 3] = [1, 2, 3];\n\
         let @sum: i64 = 0;\n\
         for (value in &mut values[..]) { *value += 10; }\n\
         for (value in &values[..]) { sum += *value; }\n\
         sum\n\
     }\n";
    let program = checked("owned_iteration_slice_write.lang", source);
    assert!(!program.report.analysis.bad);
    assert_i64(
        &run_compute(compiled("owned_iteration_slice_write.lang", source)),
        36,
    );
}

#[test]
fn same_index_double_move_is_rejected_statically() {
    // A constant index over a known-length array resolves to one prepared
    // element child, so the first move vacates exactly that child and the
    // second move is rejected by the analysis.
    let source = "fn main() -> void {\n\
         let @values: Array<i64> = [1, 2];\n\
         let first: i64 = move values[0];\n\
         let second: i64 = move values[0];\n\
         let @sum: i64 = first + second;\n\
     }\n";
    let program = compiled("owned_iteration_double_move.lang", source);
    assert!(
        check_main(program, &AnalysisLimits::default()).is_err(),
        "same-index double move must now be rejected statically"
    );
}
