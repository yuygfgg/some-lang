//! Concrete runtime regressions for adversarial vacancy, array-hole, box, and
//! matrix findings.
//!
//! These cases execute the typed MIR produced by the source pipeline directly
//! through `Machine`, so they observe the concrete resource outcome even when
//! the current abstract checker is deliberately more or less conservative. A
//! vacated array element is a concrete hole: container operations must skip it,
//! while accessing the hole itself must still violate initialization.

use some_lang::driver::{build_runtime_program, compile_mir_test_source};
use some_lang::runtime::{
    AbortReasonKind, ExecutionLimit, ExecutionLimits, ExecutionOutcome, Machine, ResourceErrorKind,
};

fn execute(name: &str, source: &str) -> ExecutionOutcome {
    let compiled = compile_mir_test_source(name, source).unwrap_or_else(|diagnostics| {
        panic!("expected `{name}` to produce typed MIR, got {diagnostics:?}")
    });
    let runtime = build_runtime_program(&compiled);
    let main = compiled
        .definitions
        .value("main")
        .expect("main declaration")
        .def_id;
    let body = *compiled.body_of.get(&main).expect("main body");
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    machine.execute(body)
}

fn returned_output(name: &str, source: &str) -> Vec<u8> {
    match execute(name, source) {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected `{name}` to return normally, got {other:?}"),
    }
}

fn returned(name: &str, source: &str) {
    let _ = returned_output(name, source);
}

fn aborted_as(name: &str, source: &str, expected: AbortReasonKind) {
    match execute(name, source) {
        ExecutionOutcome::Aborted { reason, .. } => {
            assert_eq!(reason.kind, expected, "unexpected abort in `{name}`")
        }
        other => panic!("expected `{name}` to abort with {expected:?}, got {other:?}"),
    }
}

fn violated_as(name: &str, source: &str, expected: ResourceErrorKind) {
    match execute(name, source) {
        ExecutionOutcome::ResourceViolation { violation, .. } => {
            assert_eq!(
                violation.kind, expected,
                "unexpected resource violation in `{name}`"
            )
        }
        other => panic!("expected `{name}` to violate {expected:?}, got {other:?}"),
    }
}

const VACANT_UPDATE: &str = r#"
enum E { Bad }
struct State { data: i64; }

fn update_vacant<T, E>(
    vacant slot: &mut T,
    @transform: fn(T) -> Result<T, E>,
) -> Result<void, E> {
    let old = move *slot;
    match (transform(move old)) {
        Result::Ok(value) => { *slot = move value; Result::Ok(()) },
        Result::Err(error) => Result::Err(move error),
    }
}
"#;

#[test]
fn vacant_call_binds_the_exclusive_reference_operand() {
    let source = r#"
enum E { Bad }
fn upd(vacant slot: &mut i64) -> Result<void, E> {
    *slot += 1;
    Result::Ok(())
}
fn main() -> void {
    let @x: i64 = 1;
    match (upd(vacant &mut x)) {
        Result::Ok(()) => { },
        Result::Err(E::Bad) => { },
    }
    print_i64(x);
}
"#;
    assert_eq!(
        returned_output("vacant_call", source),
        b"2",
        "the vacant marker must still pass the exclusive reference into the callee"
    );
}

#[test]
fn vacant_update_vacant_restores_a_positive_value() {
    let source = format!(
        "{VACANT_UPDATE}
fn main() -> void {{
    let @state = State {{ data: 1 }};
    match (update_vacant(vacant &mut state.data, |old: i64| {{
        if (old < 0) {{ Result::Err(E::Bad) }} else {{ Result::Ok(old + 1) }}
    }})) {{
        Result::Ok(()) => {{ print_i64(state.data); }},
        Result::Err(E::Bad) => {{ abort(); }},
    }}
    drop state;
}}
"
    );
    assert_eq!(
        returned_output("vacant_update_ok", &source),
        b"2",
        "the callee must receive the referent and store the repaired value"
    );
}

#[test]
fn vacant_error_edge_lets_the_caller_repair_the_destination() {
    let source = r#"
enum E { Bad }
fn upd(vacant slot: &mut i64, @flag: bool) -> Result<void, E> {
    let old = move *slot;
    if (flag) { *slot = move old; Result::Ok(()) } else { Result::Err(E::Bad) }
}
fn main() -> void {
    let @x: i64 = 1;
    match (upd(vacant &mut x, false)) {
        Result::Ok(()) => { },
        Result::Err(E::Bad) => { },
    }
    x = 7;
    print_i64(x);
}
"#;
    assert_eq!(
        returned_output("vacant_error_repair", source),
        b"7",
        "a marked error edge may leave the target vacant for the caller to repair"
    );
}

#[test]
fn vacant_restore_of_an_array_handle_keeps_the_original_value() {
    let source = r#"
fn take(vacant slot: &mut Array<i64>) -> Result<void, i64> {
    let x = move *slot;
    *slot = move x;
    Result::Ok(())
}
fn main() -> void {
    let @a: Array<i64> = [1, 2];
    let r = take(vacant &mut a);
    print_i64(len(&a[..]) as i64);
    drop r;
}
"#;
    assert_eq!(returned_output("vacant_restore_array", source), b"2");
}

#[test]
fn vacant_deref_destination_store_does_not_destroy_the_moved_value() {
    // S7b: the deref target is provably vacant after `move *slot`. Dropping the
    // transported array inside the callee is not destruction of an externally
    // borrowed region, and installing the fresh array must not need an old
    // value to destroy.
    let source = r#"
fn swap(slot: &mut Array<i64>) -> Result<void, i64> {
    let x = move *slot;
    drop x;
    *slot = [7];
    Result::Ok(())
}
fn main() -> void {
    let @a: Array<i64> = [1, 2];
    let r = swap(&mut a);
    print_i64(len(&a[..]) as i64);
    drop r;
}
"#;
    assert_eq!(returned_output("vacant_deref_store", source), b"1");
}

#[test]
fn array_hole_clear_skips_vacant_members() {
    let source = r#"
fn main() -> void {
    let @a: Array<i64> = [1, 2, 3];
    if (true) { let x = move a[1]; drop x; }
    clear(&mut a);
}
"#;
    returned("hole_clear", source);
}

#[test]
fn array_hole_push_grows_present_members_and_keeps_the_container_usable() {
    let source = r#"
fn main() -> void {
    let @a: Array<i64> = [1, 2, 3];
    let v = move a[0];
    push(&mut a, 5);
    print_i64(len(&a[..]) as i64);
    print_i64(v);
}
"#;
    assert_eq!(returned_output("hole_push", source), b"41");
}

#[test]
fn array_hole_remove_shifts_present_survivors_only() {
    let source = r#"
fn main() -> void {
    let @a: Array<i64> = [1, 2, 3];
    let x = move a[1];
    drop x;
    let y = remove(&mut a, 2);
    print_i64(y);
    drop a;
}
"#;
    assert_eq!(returned_output("hole_remove_tail", source), b"3");
}

#[test]
fn array_hole_remove_of_the_vacant_element_still_violates() {
    let source = r#"
fn main() -> void {
    let @a: Array<i64> = [1, 2, 3];
    let x = move a[1];
    drop x;
    let y = remove(&mut a, 1);
    drop y;
}
"#;
    violated_as(
        "hole_remove_vacant",
        source,
        ResourceErrorKind::UseAfterMove,
    );
}

#[test]
fn array_hole_record_element_clear_skips_the_vacant_field() {
    let source = r#"
struct P { a: i64; b: i64; }
fn main() -> void {
    let @arr: Array<P> = [P { a: 1, b: 2 }, P { a: 3, b: 4 }];
    let x = move arr[0].a;
    drop x;
    clear(&mut arr);
}
"#;
    returned("hole_record_clear", source);
}

#[test]
fn array_hole_box_element_clear_skips_the_vacant_member() {
    let source = r#"
fn main() -> void {
    let @a: Array<Box<i64>> = array::<Box<i64>>();
    push(&mut a, boxed(1));
    push(&mut a, boxed(2));
    let x = move a[0];
    drop x;
    clear(&mut a);
}
"#;
    returned("hole_box_clear", source);
}

#[test]
fn array_hole_record_growth_relocates_present_fields() {
    let source = r#"
struct P { a: i64; b: i64; }
fn main() -> void {
    let @arr: Array<P> = [P { a: 1, b: 2 }, P { a: 3, b: 4 }];
    let x = move arr[0].a;
    drop x;
    push(&mut arr, P { a: 5, b: 6 });
    print_i64(arr[1].b);
}
"#;
    assert_eq!(returned_output("hole_record_push", source), b"4");
}

#[test]
fn array_hole_box_growth_relocates_present_handles() {
    let source = r#"
fn main() -> void {
    let @a: Array<Box<i64>> = array::<Box<i64>>();
    push(&mut a, boxed(1));
    push(&mut a, boxed(2));
    let x = move a[0];
    drop x;
    push(&mut a, boxed(3));
    print_i64(len(&a[..]) as i64);
}
"#;
    assert_eq!(returned_output("hole_box_push", source), b"3");
}

#[test]
fn array_hole_whole_reference_construction_skips_vacant_members() {
    let source = r#"
fn main() -> void {
    let @a: Array<i64> = [1, 2, 3];
    let x = move a[1];
    drop x;
    let r = &a;
    print_i64(len(&(*r)[..]) as i64);
    drop r;
    drop a;
}
"#;
    assert_eq!(returned_output("hole_whole_ref", source), b"3");
}

#[test]
fn array_hole_drop_is_a_whole_region_cleanup() {
    let source = r#"
fn main() -> void {
    let @a: Array<i64> = [1, 2, 3];
    let x = move a[1];
    drop x;
    drop a;
}
"#;
    returned("hole_drop", source);
}

#[test]
fn box_reference_read_then_unbox_move_survives_cleanup() {
    let source = r#"
fn main() -> void {
    let @b = boxed(5);
    {
        let r = &b;
        print_i64(**r);
    }
    let v = unbox(move b);
    print_i64(v);
}
"#;
    assert_eq!(returned_output("box_unbox_move", source), b"55");
}

#[test]
fn box_deref_write_then_read() {
    let source = r#"
fn main() -> void {
    let @b = boxed(1);
    *b = 5;
    print_i64(*b);
}
"#;
    assert_eq!(returned_output("box_deref_write", source), b"5");
}

#[test]
fn matrix_empty_rows_and_columns_keep_member_identity() {
    let empty_rows = r#"
fn main() -> void {
    let @m: Matrix<i64> = matrix_from_values(0, 3, []);
    let v = matrix_rows(&mut m);
    print_i64(row_count(&v) as i64);
    print_i64(column_count(&v) as i64);
    drop v;
    drop m;
}
"#;
    assert_eq!(returned_output("matrix_empty_rows", empty_rows), b"03");

    let zero_columns = r#"
fn main() -> void {
    let @m: Matrix<i64> = matrix_from_values(3, 0, []);
    let @v = matrix_rows(&mut m);
    let first = take_row(&mut v);
    let (left, right) = split_rows(move v, 1);
    drop first;
    drop left;
    drop right;
    drop m;
}
"#;
    returned("matrix_zero_columns", zero_columns);
}

#[test]
fn matrix_recombine_of_the_complete_split_restores_the_full_view() {
    let source = r#"
fn main() -> void {
    let @m: Matrix<i64> = matrix_from_values(2, 2, [1, 2, 3, 4]);
    let v = matrix_rows(&mut m);
    let (a, b) = split_rows(move v, 0);
    let @whole = recombine_rows(move a, move b);
    print_i64(row_count(&whole) as i64);
    print_i64(column_count(&whole) as i64);
    drop whole;
    drop m;
}
"#;
    assert_eq!(returned_output("matrix_full_recombine", source), b"22");
}

#[test]
fn matrix_huge_row_count_hits_capacity_limit() {
    let source = r#"
fn main() -> void {
    let @m: Matrix<i64> = matrix_from_values(18446744073709551615, 0, []);
    let v = matrix_rows(&mut m);
    drop v;
    drop m;
}
"#;
    assert!(matches!(
        execute("matrix_huge_rows", source),
        ExecutionOutcome::Incomplete {
            limit: ExecutionLimit::Capacity,
            ..
        }
    ));
}

#[test]
fn matrix_dimension_overflow_aborts_without_panicking() {
    let source = r#"
fn main() -> void {
    let @m: Matrix<i64> = matrix_from_values(18446744073709551615, 2, []);
    drop m;
}
"#;
    aborted_as(
        "matrix_dimension_overflow",
        source,
        AbortReasonKind::AllocationFailure,
    );
}

#[test]
fn matrix_huge_rows_hit_capacity_limit_before_split() {
    let source = r#"
fn main() -> void {
    let @m: Matrix<i64> = matrix_from_values(18446744073709551615, 0, []);
    let v = matrix_rows(&mut m);
    let (a, b) = split_rows(move v, 0);
    drop a;
    drop b;
    drop m;
}
"#;
    assert!(matches!(
        execute("matrix_huge_rows_split", source),
        ExecutionOutcome::Incomplete {
            limit: ExecutionLimit::Capacity,
            ..
        }
    ));
}

#[test]
fn closure_copy_with_scalar_capture_keeps_both_environments_usable() {
    let source = r#"
fn main() -> void {
    let offset: i64 = 10;
    let f = |v: i64| v + offset;
    let g = f;
    print_i64(f(1));
    print_i64(g(2));
}
"#;
    assert_eq!(
        returned_output("closure_scalar_copy", source),
        b"1112",
        "copying a scalar capture must leave the source closure and copy independent"
    );
}

#[test]
fn closure_copy_with_empty_environment_reproduces_the_body() {
    let source = r#"
fn main() -> void {
    let f = |v: i64| v + 1;
    let g = f;
    print_i64(g(2));
}
"#;
    assert_eq!(returned_output("closure_empty_copy", source), b"3");
}

#[test]
fn closure_copy_with_shared_capture_shares_the_reference_holder() {
    let source = r#"
fn main() -> void {
    let x: i64 = 10;
    let r = &x;
    let f = |v: i64| v + *r;
    let g = f;
    print_i64(g(2));
}
"#;
    assert_eq!(returned_output("closure_shared_copy", source), b"12");
}

#[test]
fn copied_shared_capture_survives_cleanup_of_the_original_closure() {
    let source = r#"
fn main() -> void {
    let x: i64 = 10;
    let r = &x;
    let f = |v: i64| v + *r;
    let g = f;
    drop f;
    print_i64(g(2));
}
"#;
    assert_eq!(
        returned_output("closure_shared_copy_survives_drop", source),
        b"12",
        "dropping the original closure must not end a loan the copy still holds"
    );
}

#[test]
fn void_closure_call_result_can_be_bound_without_a_phantom_move() {
    let source = r#"
fn main() -> void {
    let f = || { };
    let g = f;
    let a = f();
    let b = g();
}
"#;
    returned("void_closure_call_binding", source);
}
