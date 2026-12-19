//! Regression coverage for coarse owned element movement and borrowing.
//!
//! Dynamic indexed places keep one element family per aggregate slot: every
//! dynamic index of an owned array, inline array, or slice is the same abstract
//! member. Extracting one member keeps the base full and owned, which is enough
//! for owned `for` loops. Provably constant indices over known-length arrays use
//! prepared element children and reject same-index double moves statically.

#[path = "support/program.rs"]
pub mod program;

use program::{body_id, compile as compiled, returned};
use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};
use some_lang::driver::{
    build_runtime_program, check_main, execute_checked, CheckedProgram, CompiledProgram,
};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine, ObservedValue};
use some_lang::types::IntType;

fn checked(name: &str, text: &str) -> CheckedProgram {
    let program = compiled(name, text);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a checked program, got {diagnostics:?}"))
}

fn runtime_for(program: CompiledProgram) -> some_lang::runtime::RuntimeProgram {
    build_runtime_program(&program)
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

#[test]
fn a_consumed_dynamic_row_keeps_references_from_all_prepared_elements() {
    let source = r#"
        import /fmt/raw as out;
        fn show(text: &[u8]) -> void {
            for (b in text) { out::write_i64(*b as i64); }
        }
        fn main() -> void {
            let a: Array<u8> = [97];
            let b: Array<u8> = [98];
            let rows = [[&a[..], ""], [&b[..], "c"]];
            for (row in move rows) { for (s in move row) { show(s); } }
        }
    "#;
    assert_eq!(program::run("nested_row.lang", source), b"979899");

    let diagnostics = program::capability_rejection(
        "nested_row_retained.lang",
        r#"
        fn first(data: &[u8]) -> &[u8] {
            let rows = [[data]];
            for (row in move rows) { for (s in move row) { return s; } }
            ""
        }
        fn main() -> void {
            let @a: Array<u8> = [97];
            let r = first(&a[..]);
            push(&mut a, 98);
            drop r;
        }
        "#,
    );
    assert!(diagnostics
        .iter()
        .any(|d| d.code == DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow)));
}

#[test]
fn an_empty_row_cannot_yield_a_reference_after_a_result_boundary() {
    let source = r#"
        import /fmt/raw as out;
        import /unwrap;
        fn rows(text: &[u8]) -> Result<Array<Array<Array<&[u8]>>>, i64> {
            let @out = array::<Array<Array<&[u8]>>>();
            for (i in 0..len(text)) {
                let @middle = array::<Array<&[u8]>>();
                let @row = array::<&[u8]>();
                if (i > 0) { push(&mut row, &text[..i]); }
                push(&mut middle, move row);
                push(&mut out, move middle);
            }
            Result::Ok(move out)
        }
        fn show(data: &[u8]) -> void {
            for (b in data) { out::write_i64(*b as i64); }
        }
        fn walk(text: &[u8]) -> Result<void, i64> {
            let outer = rows(text)?;
            for (middle in move outer) {
                for (row in move middle) {
                    for (s in move row) { show(s); }
                }
            }
            Result::Ok(())
        }
        fn main() -> void {
            walk("abc").unwrap();
            walk("").unwrap();
        }
    "#;
    assert_eq!(program::run("nested_empty_rows.lang", source), b"979798");
}

#[test]
fn writing_a_member_invalidates_an_all_empty_rows_guarantee() {
    for write in [
        "push(&mut a, [1]);",
        "if (len(&[1]) == 1) { push(&mut a, [2]); }",
        "a[0] = [3];",
        "push(&mut a[0], 3);",
        "let r = &mut a[0]; push(&mut *r, 3); drop r;",
        "fillrow(&mut a[0]);",
        "let r = &mut a; *r = [[3]]; drop r;",
        "fill(&mut a);",
        "let @f = || with (r = &mut a) { push(&mut *r, [3]); }; f(); drop f;",
        "let @holder = Holder { rows: move a }; change(&mut holder); a = move holder.rows;",
    ] {
        let errors = program::capability_rejection(
            "grown_row.lang",
            &format!(
                r#"
                import /fmt/raw as out;
                struct Holder {{ rows: Array<Array<i64>>; }}
                fn fillrow(row: &mut Array<i64>) -> void {{ push(row, 3); }}
                fn fill(rows: &mut Array<Array<i64>>) -> void {{ push(rows, [3]); }}
                fn change(h: &mut Holder) -> void {{ fill(&mut (*h).rows); }}
                fn main() -> void {{
                    let @a = array::<Array<i64>>();
                    push(&mut a, array::<i64>());
                    {write}
                    let @x = 1;
                    let p = &x;
                    for (row in move a) {{ for (v in move row) {{ x += v; }} }}
                    out::write_i64(*p);
                }}
                "#
            ),
        );
        assert!(
            errors
                .iter()
                .any(|d| d.code == DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow)),
            "{write}: {errors:?}"
        );
    }
}

#[test]
fn exclusive_access_to_nested_arrays_survives_calls_and_overwrites() {
    let source = r#"
        import /fmt/raw as out;
        struct Record { values: Array<i64>; }
        fn append(row: &mut Array<i64>) -> void { push(row, 7); }
        fn main() -> void {
            let @a: Array<Array<i64>> = [[]];
            let r = &mut a;
            *r = [[3]];
            drop r;
            append(&mut a[0]);
            out::write_i64(a[0][0]);
            out::write_i64(a[0][1]);
            let @s = Record { values: [4] };
            append(&mut s.values);
            out::write_i64(s.values[1]);
        }
    "#;
    assert_eq!(program::run("mutate_row.lang", source), b"377");

    for body in [
        "let p = &a[0][0]; append(&mut a[0]); out::write_i64(*p);",
        "let r = &mut a; let p = &r[0][0]; *r = [[3]]; out::write_i64(*p);",
    ] {
        let source = format!(
            "import /fmt/raw as out;
             fn append(row: &mut Array<i64>) -> void {{ push(row, 7); }}
             fn main() -> void {{ let @a = [[1]]; {body} }}"
        );
        let errors = program::capability_rejection("retained_row.lang", &source);
        assert!(errors.iter().any(|d| d.code.code() == "C008"));
    }
}
