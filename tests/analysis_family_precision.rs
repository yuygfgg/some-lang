//! Final adversarial analysis regressions.
//!
//! Invalid programs must be rejected by `check` (C001) before any concrete
//! resource rule can fire at run time. Valid programs must both check and
//! execute normally. The matrix cases also confirm that a rejected program is
//! one the concrete runtime would reject.

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{
    build_runtime_program, check_main, compile_mir_test_source, execute_checked, CompiledProgram,
};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine};

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_mir_test_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"))
}

fn accepts_and_runs(name: &str, source: &str) {
    let program = compile(name, source);
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"));
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { .. } => {}
        other => panic!("expected `{name}` to run normally, got {other:?}"),
    }
}

fn rejects(name: &str, source: &str) -> Vec<Diagnostic> {
    let program = compile(name, source);
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err(&format!("expected `{name}` to be rejected"));
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Capability(CapabilityCode::MissingPermission)
        )),
        "expected `{name}` to fail with C001, got {diagnostics:?}"
    );
    diagnostics
}

/// Execute `main` without running the static analysis. The matrix cases use
/// this to prove that a rejected program is genuinely invalid at run time.
fn run_without_check(name: &str, source: &str) -> ExecutionOutcome {
    let program = compile(name, source);
    let main = program.definitions.value("main").expect("main").def_id;
    let body = *program.body_of.get(&main).expect("main body");
    let runtime = build_runtime_program(&program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    machine.execute(body)
}

#[test]
fn simultaneous_same_group_element_loans_are_rejected() {
    let source = r#"
fn main() -> void {
    let @m: Matrix<i64> = matrix_from_values(4, 1, [10, 20, 30, 40]);
    let v = matrix_rows(&mut m);
    let (a, b) = split_rows(move v, 2);
    let @whole = recombine_rows(move b, move a);
    let c0 = element_mut(&mut whole, 0, 0);
    let c3 = element_mut(&mut whole, 3, 0);
    print_i64(*c0);
    print_i64(*c3);
    drop c0;
    drop c3;
    drop whole;
    drop m;
}
"#;
    rejects("matrix_recombine_swapped.lang", source);
    assert!(
        matches!(
            run_without_check("matrix_recombine_swapped.lang", source),
            ExecutionOutcome::ResourceViolation { .. }
        ),
        "the concrete runtime must also reject simultaneous same-group element loans"
    );
}

#[test]
fn separate_group_element_loans_remain_accepted() {
    accepts_and_runs(
        "matrix_separate_groups.lang",
        r#"
fn main() -> void {
    let @m: Matrix<i64> = matrix_from_values(2, 1, [1, 2]);
    let v = matrix_rows(&mut m);
    let (@a, @b) = split_rows(move v, 1);
    let x = element_mut(&mut a, 0, 0);
    let y = element_mut(&mut b, 0, 0);
    *x = 10;
    *y = 20;
    drop x;
    drop y;
    let @whole = recombine_rows(move a, move b);
    drop whole;
}
"#,
    );
}

#[test]
fn failed_layout_fallback_then_recombine_is_accepted() {
    accepts_and_runs(
        "matrix_stateful_partition.lang",
        r#"
struct Audit { routed: usize; step: usize; }
fn expect(condition: bool) -> void { if (!condition) { abort(); } }
enum RowGroup2 { A, B }
fn partition_rows<T>(
    source: &mut Matrix<T>,
    @classify: fn(usize) -> RowGroup2,
) -> (RowView<T>, RowView<T>) {
    let (@a, rest) = split_rows(matrix_rows(move source), 0);
    let (@b, @remaining) = split_rows(move rest, 0);
    let @index: usize = 0;
    while (true) {
        match (take_row(&mut remaining)) {
            Option::Some(row) => {
                match (classify(index)) {
                    RowGroup2::A => { append_rows(&mut a, move row); },
                    RowGroup2::B => { append_rows(&mut b, move row); },
                }
                index += 1;
            },
            Option::None => { break; },
        }
    }
    drop remaining;
    (move a, move b)
}
fn main() -> void {
    let @m: Matrix<i64> = matrix_from_values(6, 1, [10, 20, 30, 40, 50, 60]);
    let @audit = Audit { routed: 0, step: 0 };
    let (@a, @b) = partition_rows(&mut m, |row: usize| with (routed = &mut audit.routed, step = &mut audit.step) {
        *routed += 1;
        let s = *step;
        *step += 1;
        if (s == 0 || s == 2 || s == 5) { RowGroup2::A }
        else { RowGroup2::B }
    });
    expect(audit.routed == 6);
    expect(row_count(&a) == 3);
    expect(row_count(&b) == 3);
    match (try_row_layout(move a, RowLayout { first: 0, count: 3, step: 1 })) {
        Result::Ok(compact) => { drop compact; abort(); },
        Result::Err((original, error)) => {
            drop error;
            let @ca = match (try_row_layout(move original, RowLayout { first: 2, count: 3, step: 2 })) {
                Result::Ok(c) => move c,
                Result::Err((o, e)) => { drop e; move o },
            };
            let @whole = recombine_rows(move ca, move b);
            expect(row_count(&whole) == 6);
            drop whole;
        },
    }
    drop m;
}
"#,
    );
}

#[test]
fn variant_field_move_through_mut_match_blocks_later_borrow() {
    rejects(
        "variant_field_move_mut_match.lang",
        "struct R { a: i64; b: i64; }\n\
         fn main() -> void {\n\
             let @e = Option::Some(R { a: 1, b: 2 });\n\
             match (&mut e) {\n\
                 Option::Some(r) => { let x = move (*r).a; drop x; },\n\
                 Option::None => { },\n\
             }\n\
             let a = match (&e) { Option::Some(r) => (*r).a, Option::None => 0 };\n\
             print_i64(a);\n\
             drop e;\n\
         }\n",
    );
}

#[test]
fn dropping_a_partially_moved_match_payload_remains_accepted() {
    accepts_and_runs(
        "variant_field_move_mut_match_drop.lang",
        "struct R { a: i64; b: i64; }\n\
         fn main() -> void {\n\
             let @e = Option::Some(R { a: 1, b: 2 });\n\
             match (&mut e) {\n\
                 Option::Some(r) => { let x = move (*r).a; drop x; },\n\
                 Option::None => { },\n\
             }\n\
             drop e;\n\
         }\n",
    );
}

#[test]
fn remove_of_the_same_consumed_element_is_rejected() {
    rejects(
        "remove_same_vacant_index.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let x = move a[1];\n\
             drop x;\n\
             let y = remove(&mut a, 1);\n\
             drop y;\n\
         }\n",
    );
}

#[test]
fn remove_after_unknown_index_consumption_is_rejected() {
    rejects(
        "remove_unknown_vacant_index.lang",
        "fn pick(value: usize) -> usize { value }\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let @i: usize = pick(0);\n\
             let x = move a[i];\n\
             drop x;\n\
             let y = remove(&mut a, 0);\n\
             drop y;\n\
         }\n",
    );
}

#[test]
fn remove_at_a_distinct_constant_index_is_accepted() {
    accepts_and_runs(
        "remove_distinct_constant.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let x = move a[0];\n\
             let y = remove(&mut a, 1);\n\
             drop x;\n\
             drop y;\n\
         }\n",
    );
}

#[test]
fn remove_shifting_a_vacancy_blocks_the_new_index() {
    rejects(
        "remove_shifted_vacancy.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let v = move a[1];\n\
             let w = remove(&mut a, 0);\n\
             print_i64(v + w);\n\
             print_i64(a[0]);\n\
         }\n",
    );
}

#[test]
fn a_write_after_remove_keeps_the_surviving_array_iterable() {
    accepts_and_runs(
        "assign_after_remove_then_iterate.lang",
        r#"
fn main() -> void {
    let @a: Array<i64> = [10, 20, 30];
    remove(&mut a, 1);
    a[0] = a[0];
    for (v in &a[..]) { print_i64(*v); }
}
"#,
    );
}

#[test]
fn remove_shifts_an_appended_value_or_hole_into_a_prepared_element() {
    let source = r#"
fn main() -> void {
    let @a: Array<i64> = [10, 20];
    push(&mut a, 30);
    remove(&mut a, 0);
    a[0] = a[0];
    print_i64(a[1]);
}
"#;
    accepts_and_runs("remove_shifts_appended_value.lang", source);
    let with_hole = source.replace("remove(&mut a, 0);", "drop a[2]; remove(&mut a, 0);");
    rejects("remove_shifts_appended_hole.lang", &with_hole);
}

#[test]
fn element_read_after_move_through_a_distinct_index_local_is_rejected() {
    rejects(
        "element_read_after_move.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let moved = move a[0];\n\
             let kept: i64 = a[0];\n\
             push(&mut a, 9);\n\
             print_i64(moved + kept);\n\
         }\n",
    );
}

#[test]
fn element_borrow_after_move_and_push_is_rejected() {
    rejects(
        "element_borrow_after_push.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let moved = move a[0];\n\
             push(&mut a, 9);\n\
             let r = &mut a[0];\n\
             *r = 4;\n\
             drop r;\n\
             print_i64(moved);\n\
         }\n",
    );
}

#[test]
fn push_preserves_distinct_constant_element_access() {
    accepts_and_runs(
        "push_distinct_constant.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let moved = move a[1];\n\
             push(&mut a, 9);\n\
             let kept: i64 = a[0];\n\
             print_i64(moved + kept);\n\
         }\n",
    );
}

#[test]
fn push_does_not_repair_the_same_unknown_index() {
    rejects(
        "push_same_unknown_index.lang",
        "fn pick(value: usize) -> usize { value }\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let @i: usize = pick(0);\n\
             let x = move a[i];\n\
             push(&mut a, 4);\n\
             i = pick(1);\n\
             let y = move a[i];\n\
             drop x;\n\
             drop y;\n\
         }\n",
    );
}

#[test]
fn moving_a_box_handle_keeps_payload_loans_valid() {
    accepts_and_runs(
        "box_handle_move_payload_loan.lang",
        "fn main() -> void {\n\
             let @b = boxed(1);\n\
             let p = &mut *b;\n\
             let c = move b;\n\
             drop p;\n\
             drop c;\n\
         }\n",
    );
    accepts_and_runs(
        "box_handle_move_field_loan.lang",
        "struct R { a: i64; b: i64; }\n\
         fn main() -> void {\n\
             let @b = boxed(R { a: 1, b: 2 });\n\
             let p = &mut (*b).a;\n\
             let c = move b;\n\
             drop p;\n\
             drop c;\n\
         }\n",
    );
}

#[test]
fn moving_a_box_handle_is_blocked_by_a_handle_borrow() {
    rejects(
        "box_handle_move_handle_borrow.lang",
        "fn main() -> void {\n\
             let @b = boxed(1);\n\
             let r = &mut b;\n\
             let c = move b;\n\
             drop r;\n\
             drop c;\n\
         }\n",
    );
}

#[test]
fn dropped_box_of_a_referencing_struct_releases_its_loan() {
    accepts_and_runs(
        "boxed_struct_reference_drop.lang",
        "struct W { p: &mut i64; }\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let b = boxed(W { p: &mut x });\n\
             drop b;\n\
             drop x;\n\
         }\n",
    );
}

#[test]
fn remove_shifts_an_element_vacated_by_a_call() {
    let source = r#"enum E { Bad }
fn update_vacant<T, E>(vacant slot: &mut T, @transform: fn(T) -> Result<T, E>) -> Result<void, E> {
    let old = move *slot;
    match (transform(move old)) {
        Result::Ok(value) => { *slot = move value; Result::Ok(()) },
        Result::Err(error) => Result::Err(move error),
    }
}
fn main() -> void {
    let @a: Array<i64> = [10, 20, 30];
    match (update_vacant(vacant &mut a[1], |old: i64| {
        if (old > 0) { Result::Err(E::Bad) } else { Result::Ok(old + 1) }
    })) {
        Result::Ok(()) => { },
        Result::Err(E::Bad) => { let y = remove(&mut a, 0); print_i64(y); },
    }
    a[0] = 41;
    print_i64(a[0]);
    drop a;
}"#;
    accepts_and_runs("remove_shifts_an_element_vacated_by_a_call.lang", source);
}
