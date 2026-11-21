//! Dynamic element-family moves and sequence cursor soundness.
//!
//! Ordinary dynamic index moves are accepted only once per unproven family
//! member. A second ordinary move with the same index local, or with a second
//! dynamic local the analysis cannot prove distinct, is rejected statically.
//! Sequence `for` lowering uses a private cursor projection whose fixed role is
//! allowed to advance once per backedge while the concrete runtime remains
//! responsible for residual cleanup after an early break.

use std::collections::BTreeSet;

use some_lang::analysis::{analyze_body, AnalysisLimits, MayFact};
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{
    build_runtime_program, check_main, compile_mir_test_source, execute_checked, CheckedProgram,
    CompiledProgram,
};
use some_lang::ids::BodyId;
use some_lang::mir::Projection;
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine, ObservedValue};
use some_lang::types::IntType;

fn compile(name: &str, text: &str) -> CompiledProgram {
    compile_mir_test_source(name, text)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"))
}

fn checked(name: &str, text: &str) -> CheckedProgram {
    let program = compile(name, text);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"))
}

fn accepted(name: &str, text: &str) {
    checked(name, text);
}

fn rejected(name: &str, text: &str) -> Vec<Diagnostic> {
    let program = compile(name, text);
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err("expected the capability analysis to reject the program");
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Capability(CapabilityCode::MissingPermission)
        )),
        "expected a C001 capability rejection, got {diagnostics:?}"
    );
    diagnostics
}

fn body_id(program: &CompiledProgram, name: &str) -> BodyId {
    let definition = program.definitions.value(name).expect("value").def_id;
    *program.body_of.get(&definition).expect("body")
}

fn runtime_for(program: CompiledProgram) -> some_lang::runtime::RuntimeProgram {
    build_runtime_program(&program)
}

fn run_compute(program: CompiledProgram) -> ObservedValue {
    let compute = body_id(&program, "compute");
    let runtime = runtime_for(program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    match machine.execute(compute) {
        ExecutionOutcome::Returned { value, .. } => value,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

fn assert_i64(value: &ObservedValue, expected: u64) {
    match value {
        ObservedValue::Integer { ty, bits } if *ty == IntType::I64 && *bits == expected => {}
        other => panic!("expected i64 {expected}, got {other:?}"),
    }
}

fn run_main(name: &str, source: &str) -> CheckedProgram {
    let checked = checked(name, source);
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { .. } => checked,
        other => panic!("expected `{name}` to return normally, got {other:?}"),
    }
}

#[test]
fn repeated_same_dynamic_index_move_is_rejected() {
    rejected(
        "dynamic_index_repeated.lang",
        "fn pick(value: usize) -> usize { value }\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let i: usize = pick(0);\n\
             let x = move a[i];\n\
             let y = move a[i];\n\
         }\n",
    );
}

#[test]
fn distinct_constant_indices_move_independently() {
    accepted(
        "dynamic_index_distinct_constants.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let x = move a[0];\n\
             let y = move a[1];\n\
             let z = move a[2];\n\
         }\n",
    );
}

#[test]
fn a_written_member_becomes_available_at_the_same_dynamic_index() {
    let program = checked(
        "dynamic_repair.lang",
        r#"
        struct Record { members: [i64; 3]; }
        fn index() -> usize { 1 }
        fn main() -> void {
            let @r = Record { members: [2, 3, 4] };
            let i = index();
            r.members[i] += 10;
            let @a: Array<i64> = [1, 2, 3];
            let old = move a[i];
            a[i] = old + r.members[i];
            print_i64(a[i]);
        }
    "#,
    );
    assert!(matches!(execute_checked(&program, Default::default()),
        ExecutionOutcome::Returned { output, .. } if output == b"15"));
    rejected(
        "different_dynamic_repair.lang",
        r#"
        fn index(n: usize) -> usize { n }
        fn main() -> void {
            let @a: Array<i64> = [1, 2];
            let i = index(0);
            let j = index(1);
            let old = move a[i];
            a[j] = old;
            print_i64(a[i]);
        }
    "#,
    );
}

#[test]
fn moving_a_prepared_element_does_not_consume_an_appended_element() {
    let checked = checked(
        "append_then_move.lang",
        r#"
        fn main() -> void {
            let @a: Array<i64> = [1];
            push(&mut a, 2);
            let x = move a[0];
            let y = move a[1];
            print_i64(x + y);
        }
    "#,
    );
    assert!(matches!(execute_checked(&checked, Default::default()),
        ExecutionOutcome::Returned { output, .. } if output == b"3"));
}

#[test]
fn conditional_dynamic_move_then_reuse_is_rejected() {
    rejected(
        "dynamic_index_conditional.lang",
        "fn pick(value: usize) -> usize { value }\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let c: bool = true;\n\
             let i: usize = pick(0);\n\
             if (c) { let x = move a[i]; drop x; }\n\
             let y = move a[i];\n\
         }\n",
    );
}

#[test]
fn borrowed_and_read_dynamic_reuse_is_accepted() {
    run_main(
        "dynamic_index_reads.lang",
        "fn pick(value: usize) -> usize { value }\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let i: usize = pick(1);\n\
             let x: i64 = a[i];\n\
             let y: i64 = a[i];\n\
             let r = &a[i];\n\
             let s = &a[i];\n\
             drop r;\n\
             drop s;\n\
             drop x;\n\
             drop y;\n\
         }\n",
    );
}

#[test]
fn owned_for_loop_over_array_is_accepted_and_runs() {
    let source = "fn main() -> void {\n\
         let values: Array<i64> = [1, 2, 3];\n\
         let @sum: i64 = 0;\n\
         for (value in move values) { sum += value; }\n\
     }\n\
     fn compute() -> i64 {\n\
         let values: Array<i64> = [1, 2, 3];\n\
         let @sum: i64 = 0;\n\
         for (value in move values) { sum += value; }\n\
         sum\n\
     }\n";
    let program = checked("dynamic_index_owned_array.lang", source);
    assert!(!program.report.analysis.bad);
    assert_i64(
        &run_compute(compile("dynamic_index_owned_array.lang", source)),
        6,
    );
}

#[test]
fn for_loop_over_borrowed_slice_is_accepted_and_runs() {
    let source = "fn main() -> void {\n\
         let values: [i64; 3] = [1, 2, 3];\n\
         let @sum: i64 = 0;\n\
         for (value in &values[..]) { sum += *value; }\n\
     }\n\
     fn compute() -> i64 {\n\
         let values: [i64; 3] = [1, 2, 3];\n\
         let @sum: i64 = 0;\n\
         for (value in &values[..]) { sum += *value; }\n\
         sum\n\
     }\n";
    let program = checked("dynamic_index_borrowed_slice.lang", source);
    assert!(!program.report.analysis.bad);
    assert_i64(
        &run_compute(compile("dynamic_index_borrowed_slice.lang", source)),
        6,
    );
}

#[test]
fn for_loop_early_break_cleans_up_residual_elements() {
    let source = "fn main() -> void {\n\
         let values: Array<(i64, i64)> = [(1, 2), (3, 4), (5, 6)];\n\
         let @sum: i64 = 0;\n\
         for (value in move values) {\n\
             sum += value.0 + value.1;\n\
             break;\n\
         }\n\
     }\n\
     fn compute() -> i64 {\n\
         let values: Array<(i64, i64)> = [(1, 2), (3, 4), (5, 6)];\n\
         let @sum: i64 = 0;\n\
         for (value in move values) {\n\
             sum += value.0 + value.1;\n\
             break;\n\
         }\n\
         sum\n\
     }\n";
    let program = checked("dynamic_index_early_break.lang", source);
    assert!(!program.report.analysis.bad);
    assert_i64(
        &run_compute(compile("dynamic_index_early_break.lang", source)),
        3,
    );
}

#[test]
fn cursor_roles_are_fixed_per_loop() {
    let source = "fn main() -> void {\n\
         let values: Array<i64> = [1, 2, 3];\n\
         let @sum: i64 = 0;\n\
         for (value in move values) { sum += value; }\n\
     }\n";
    let checked = checked("dynamic_index_cursor_roles.lang", source);
    let main = body_id(&checked.program, "main");
    let body = checked
        .program
        .bodies
        .iter()
        .find(|body| body.id == main)
        .expect("main body");
    let cursor_projections = body
        .iter_places()
        .flat_map(|(_, place)| place.iter_projections())
        .filter(|projection| matches!(projection, Projection::IndexCursor(_)))
        .count();
    assert_eq!(cursor_projections, 1, "one cursor place per loop");

    let shape = checked
        .report
        .bodies_prepared
        .get(main)
        .expect("prepared main shape")
        .shape
        .clone();
    let analysis =
        analyze_body(body, &shape, &AnalysisLimits::default()).expect("main body should analyze");
    let mut cursor_facts = BTreeSet::new();
    for state in analysis.node_states.values() {
        for (_, base) in state.iter() {
            let Some(may) = base.may() else {
                continue;
            };
            for fact in may {
                if let MayFact::CursorMemberMoved(base, cursor) = *fact {
                    cursor_facts.insert((base, cursor));
                }
            }
        }
    }
    assert_eq!(
        cursor_facts.len(),
        1,
        "the advancing cursor keeps one fixed fact across loop backedges"
    );
    let again =
        analyze_body(body, &shape, &AnalysisLimits::default()).expect("second main analysis");
    assert_eq!(analysis, again);
}

#[test]
fn copied_array_then_independent_index_moves_are_accepted() {
    let source = "fn pick(value: usize) -> usize { value }\n\
         fn main() -> void {\n\
             let @a: [i64; 3] = [1, 2, 3];\n\
             let b = a;\n\
             let i: usize = pick(0);\n\
             let x = move a[i];\n\
             let y = move b[i];\n\
         }\n\
         fn compute() -> i64 {\n\
             let @a: [i64; 3] = [1, 2, 3];\n\
             let b = a;\n\
             let i: usize = pick(0);\n\
             let x = move a[i];\n\
             let y = move b[i];\n\
             x + y\n\
         }\n";
    let program = checked("dynamic_index_copied_array.lang", source);
    assert!(!program.report.analysis.bad);
    assert_i64(
        &run_compute(compile("dynamic_index_copied_array.lang", source)),
        2,
    );
}

#[test]
fn push_and_remove_do_not_reset_the_same_unknown_index_vacancy() {
    // A dynamic index may still denote the member consumed before the layout
    // change, so a later dynamic move at the same unknown index must be
    // rejected instead of treating push/remove as a repair.
    let source = "fn pick(value: usize) -> usize { value }\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let @i: usize = pick(0);\n\
             let x = move a[i];\n\
             push(&mut a, 4);\n\
             i = pick(1);\n\
             let y = move a[i];\n\
             drop x;\n\
             drop y;\n\
             let @b: Array<i64> = [1, 2, 3];\n\
             let @j: usize = pick(0);\n\
             let p = move b[j];\n\
             let removed = remove(&mut b, 0);\n\
             j = pick(0);\n\
             let q = move b[j];\n\
             drop p;\n\
             drop q;\n\
             drop removed;\n\
         }\n";
    rejected("dynamic_index_push_remove_reset.lang", source);
}

#[test]
fn push_keeps_distinct_constant_element_access_usable() {
    let source = "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let moved = move a[1];\n\
             push(&mut a, 4);\n\
             let kept: i64 = a[0];\n\
             print_i64(moved + kept);\n\
         }\n";
    accepted("dynamic_index_push_distinct_constant.lang", source);
}

#[test]
fn row_pipeline_check_run_and_output_are_unchanged() {
    let source = include_str!("../examples/row_pipeline.lang");
    let checked = checked("examples/row_pipeline.lang", source);
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => {
            assert_eq!(output, include_bytes!("../examples/row_pipeline.stdout"));
        }
        other => panic!("row_pipeline must return normally, got {other:?}"),
    }
}
