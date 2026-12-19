//! Final audit2 analysis false-rejection coverage.
//!
//! Each accepted program below currently checks and runs under the concrete
//! interpreter. Invalid controls exercise the same feature area and must stay
//! capability rejections. The disjoint array-removal probe is intentionally kept as a
//! rejection because the concrete runtime reports an exclusive-access conflict
//! for that program rather than accepting it.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as rejects, run as accepts_and_runs};

#[test]
fn shared_reference_copies_may_alias() {
    assert_eq!(
        accepts_and_runs(
            "audit2_last_shared_alias.lang",
            r#"import /fmt/raw as out;
fn read2(a: &i64, b: &i64) -> i64 { *a + *b }
fn main() -> void {
    let @x: i64 = 1;
    let r = &x;
    out::write_i64(read2(r, r));
    drop r;
}
"#,
        ),
        b"2"
    );
}

#[test]
fn generic_callable_forwarding_checks_and_runs() {
    assert_eq!(
        accepts_and_runs(
            "audit2_last_generic_forward.lang",
            r#"enum E { Bad }
fn apply<T, E>(@f: fn(T) -> Result<T, E>, x: T) -> Result<T, E> { f(move x) }
fn forward<T, E>(@f: fn(T) -> Result<T, E>, x: T) -> Result<T, E> { apply::<T, E>(move f, move x) }
fn id(x: i64) -> Result<i64, E> { Result::Ok(x) }
fn main() -> void { let r = forward::<i64, E>(id, 1); drop r; }
"#,
        ),
        b""
    );
    assert_eq!(
        accepts_and_runs(
            "audit2_last_generic_forward_result.lang",
            r#"import /fmt/raw as out;
import /unwrap;
enum E { Bad }
fn apply<T, E>(@f: fn(T) -> Result<T, E>, x: T) -> Result<T, E> { f(move x) }
fn forward<T, E>(@f: fn(T) -> Result<T, E>, x: T) -> Result<T, E> { apply::<T, E>(move f, move x) }
fn id(x: i64) -> Result<i64, E> { Result::Ok(x) }
fn main() -> void {
    out::write_i64(forward::<i64, E>(id, 1).unwrap_or(-1));
}
"#,
        ),
        b"1"
    );
}

#[test]
fn dropping_a_closure_ends_its_captured_exclusive_loan() {
    assert_eq!(
        accepts_and_runs(
            "audit2_last_closure_drop_lender.lang",
            r#"import /fmt/raw as out;
fn main() -> void {
    let @c: i64 = 0;
    let f = |x: i64| with (state = &mut c) { *state += x; };
    f(2);
    drop f;
    out::write_i64(c);
}
"#,
        ),
        b"2"
    );
    assert_eq!(
        accepts_and_runs(
            "audit2_last_closure_scope_lender.lang",
            r#"import /fmt/raw as out;
fn main() -> void {
    let @c: i64 = 0;
    {
        let f = |x: i64| with (state = &mut c) { *state += x; };
        f(2);
    }
    out::write_i64(c);
}
"#,
        ),
        b"2"
    );
}

#[test]
fn owned_array_elements_can_be_reinitialized_after_a_move() {
    assert_eq!(
        accepts_and_runs(
            "audit2_last_array_reassign.lang",
            r#"import /fmt/raw as out;
fn main() -> void {
    let @a: Array<i64> = array::<i64>();
    push(&mut a, 1);
    push(&mut a, 2);
    let x: i64 = move a[0];
    a[0] = 9;
    out::write_i64(a[0] + a[1] + x);
}
"#,
        ),
        b"12"
    );
    assert_eq!(
        accepts_and_runs(
            "audit2_last_array_self_assign.lang",
            r#"import /fmt/raw as out;
fn main() -> void {
    let @a: Array<Box<i64>> = array::<Box<i64>>();
    push(&mut a, boxed(1));
    a[0] = move a[0];
    out::write_i64(unbox(move a[0]));
    drop a;
}
"#,
        ),
        b"1"
    );
}

#[test]
fn box_payload_can_be_restored_after_a_move() {
    assert_eq!(
        accepts_and_runs(
            "audit2_last_box_reassign_after_move.lang",
            r#"import /fmt/raw as out;
fn main() -> void {
    let @b = boxed(1);
    let x: i64 = move *b;
    *b = 9;
    out::write_i64(*b + x);
}
"#,
        ),
        b"10"
    );
}

#[test]
fn vacant_partial_component_err_summaries_reach_the_caller() {
    assert_eq!(
        accepts_and_runs(
            "audit2_last_vacant_partial_err.lang",
            r#"enum E { Bad }
struct S { a: Box<i64>; b: Box<i64>; }
fn vacate_a(vacant slot: &mut S) -> Result<void, E> {
    let a = move (*slot).a;
    drop a;
    Result::Err(E::Bad)
}
fn main() -> void {
    let @s = S { a: boxed(1), b: boxed(2) };
    match (vacate_a(vacant &mut s)) {
        Result::Ok(()) => { abort(); },
        Result::Err(E::Bad) => { },
    }
    drop s;
}
"#,
        ),
        b""
    );
}

#[test]
fn loop_guard_moves_a_conditional_field_at_most_once() {
    assert_eq!(
        accepts_and_runs(
            "audit2_last_loop_conditional_field.lang",
            r#"import /fmt/raw as out;
struct R { a: Box<i64>; b: Box<i64>; }
fn go(n: i64) -> void {
    let @r = R { a: boxed(1), b: boxed(2) };
    let @i: i64 = 0;
    while (i < n) {
        if (i == 0) {
            let a = move r.a;
            drop a;
        }
        i += 1;
    }
    drop r;
    out::write_i64(0);
}
fn main() -> void { go(1); go(0); }
"#,
        ),
        b"00"
    );
}

#[test]
fn invalid_controls_remain_rejected() {
    rejects(
        "audit2_last_double_drop.lang",
        "fn main() -> void { let b = boxed(1); drop b; drop b; }\n",
    );
    rejects(
        "audit2_last_drop_after_move.lang",
        "fn main() -> void { let b = boxed(1); let c = move b; drop b; drop c; }\n",
    );
    rejects(
        "audit2_last_closure_lender_live.lang",
        r#"import /fmt/raw as out;
fn main() -> void {
    let @c: i64 = 0;
    let f = |x: i64| with (state = &mut c) { *state += x; };
    f(2);
    out::write_i64(c);
    f(1);
}
"#,
    );
    rejects(
        "audit2_last_closure_consumed_capture.lang",
        r#"fn main() -> void {
    let h: i64 = 1;
    let f = || with (h = move h) { move h };
    let first: i64 = f();
    let second: i64 = f();
}
"#,
    );
    rejects(
        "audit2_last_array_read_after_move.lang",
        r#"import /fmt/raw as out;
fn main() -> void {
    let @a: Array<i64> = [1, 2, 3];
    let x = move a[0];
    out::write_i64(a[0] + x);
}
"#,
    );
    rejects(
        "audit2_last_box_double_move_payload.lang",
        "fn main() -> void { let b = boxed(boxed(7)); let inner = move *b; let inner2 = move *b; }\n",
    );
    rejects(
        "audit2_last_box_drop_with_payload_loan.lang",
        r#"import /fmt/raw as out;
fn main() -> void {
    let b = boxed(7);
    let r = &*b;
    let c = move b;
    drop c;
    out::write_i64(*r);
}
"#,
    );
    rejects(
        "audit2_last_conditional_field_second_move.lang",
        r#"struct R { a: i64; b: i64; }
fn main() -> void {
    let @r = R { a: 1, b: 2 };
    let c: bool = true;
    if (c) { let a = move r.a; drop a; }
    let b = move r.b;
    let a2 = move r.a;
}
"#,
    );
    rejects(
        "audit2_last_loop_unguarded_field.lang",
        r#"struct R { a: Box<i64>; b: Box<i64>; }
fn go(n: i64) -> void {
    let @r = R { a: boxed(1), b: boxed(2) };
    let @i: i64 = 0;
    while (i < n) {
        let a = move r.a;
        drop a;
        i += 1;
    }
    drop r;
}
fn main() -> void { go(2); }
"#,
    );
    rejects(
        "audit2_last_loop_non_one_shot_guard.lang",
        r#"struct R { a: Box<i64>; b: Box<i64>; }
fn go(n: i64) -> void {
    let @r = R { a: boxed(1), b: boxed(2) };
    let @i: i64 = 0;
    while (i < n) {
        if (i <= 1) { let a = move r.a; drop a; }
        i += 1;
    }
    drop r;
}
fn main() -> void { go(2); }
"#,
    );
    rejects(
        "audit2_last_vacant_whole_err.lang",
        r#"enum E { Bad }
struct S { a: Box<i64>; b: Box<i64>; }
fn vacate(vacant slot: &mut S) -> Result<void, E> {
    let v = move *slot;
    drop v;
    Result::Err(E::Bad)
}
fn main() -> void {
    let @s = S { a: boxed(1), b: boxed(2) };
    match (vacate(vacant &mut s)) {
        Result::Ok(()) => { abort(); },
        Result::Err(E::Bad) => { },
    }
    drop s;
}
"#,
    );
    rejects(
        "audit2_last_double_element_move.lang",
        r#"fn main() -> void {
    let @a: Array<i64> = [1, 2, 3];
    let x = move a[0];
    let y = move a[0];
}
"#,
    );
    // The concrete interpreter reports that the frame drop is blocked by the
    // surviving yielded loan, so this stays rejected to avoid exit 4.
    rejects(
        "audit2_last_generator_box_yield_drop_frame.lang",
        r#"import /fmt/raw as out;
gen g() -> &mut i64 {
    let @b = boxed(1);
    yield &mut *b;
}
fn main() -> void {
    let f = g();
    let @h = move f;
    let item = match (next(&mut h)) { Option::Some(v) => move v, Option::None => abort() };
    let i = move h;
    *item = 5;
    drop i;
    drop item;
    out::write_i64(0);
}
"#,
    );
    rejects(
        "audit2_last_generator_inline_yield_drop_frame.lang",
        r#"import /fmt/raw as out;
gen g() -> &mut i64 {
    let @scratch: [i64; 1] = [1];
    let saved = &mut scratch;
    yield &mut (*saved)[0];
}
fn main() -> void {
    let @f = g();
    let item = match (next(&mut f)) { Option::Some(v) => move v, Option::None => abort() };
    drop f;
    drop item;
    out::write_i64(0);
}
"#,
    );
    // The concrete runtime rejects this program with an exclusive-access
    // conflict, so accepting it statically would create an accepted -> exit 4.
    rejects(
        "audit2_last_array_remove_disjoint.lang",
        r#"import /fmt/raw as out;
fn main() -> void {
    let @arr = array::<Matrix<i64>>();
    push(&mut arr, matrix_from_values(2, 1, [1,2]));
    push(&mut arr, matrix_from_values(2, 1, [3,4]));
    let @v = matrix_rows(&mut arr[0]);
    let @m = remove(&mut arr, 1);
    let x = element_mut(&mut v, 1, 0); out::write_i64(*x); out::write_bytes("\n"); drop x;
    drop v; drop m; clear(&mut arr);
}
"#,
    );
}

#[test]
fn resetting_the_loop_guard_allows_a_second_field_move_and_is_rejected() {
    rejects(
        "resetting_the_loop_guard_allows_a_second_field_move_and_is_rejected.lang",
        r#"struct P { a: i64; b: i64; }
fn main() -> void {
    let @p: P = P { a: 7, b: 2 };
    let @i: i64 = 0;
    while (i < 3) {
        if (i == 2) {
            let x = move p.a;
            drop x;
        }
        i = 1;
        i += 1;
    }
    drop p;
}"#,
    );
}

#[test]
fn one_shot_guard_cannot_move_a_field_vacated_before_the_loop() {
    rejects(
        "one_shot_guard_cannot_move_a_field_vacated_before_the_loop.lang",
        r#"enum E { Bad }
struct P { a: i64; b: i64; }
fn steal(vacant q: &mut i64) -> Result<void, E> {
    let x = move *q;
    drop x;
    Result::Err(E::Bad)
}
fn main() -> void {
    let @p: P = P { a: 7, b: 2 };
    match (steal(vacant &mut p.a)) {
        Result::Ok(()) => { abort(); },
        Result::Err(e) => { drop e; },
    }
    let @i: i64 = 0;
    while (i < 4) {
        if (i == 0) {
            let x = move p.a;
            drop x;
        }
        i += 1;
    }
    drop p;
}"#,
    );
}

#[test]
fn a_closure_can_call_a_captured_callable() {
    let output = accepts_and_runs(
        "a_closure_can_call_a_captured_callable.lang",
        r#"import /fmt/raw as out;
fn main() -> void {
    let f = |v: i64| v + 10;
    let outer = || with (inner = move f) {
        inner(5)
    };
    out::write_i64(outer());
    out::write_bytes("\n");
}"#,
    );
    assert_eq!(output, b"15\n");
}

#[test]
fn erased_callables_keep_their_capture_permissions() {
    rejects(
        "owned_environment.lang",
        r#"
fn main() -> void {
    let a: Array<i64> = [1];
    let f: fn() -> i64 = || with (a = move a) { len(&a[..]) as i64 };
    let copy = f;
    drop copy;
}"#,
    );
    rejects(
        "immutable_environment.lang",
        r#"
import /fmt/raw as out;
fn apply(f: fn() -> i64) -> i64 { f() }
fn main() -> void {
    let f = || with (count = 0) { count += 1; count };
    out::write_i64(apply(move f));
}"#,
    );
    rejects(
        "owned_callable_field.lang",
        r#"
struct Handler { callback: fn() -> i64; }
fn main() -> void {
    let a: Array<i64> = [2];
    let callback: fn() -> i64 = || with (a = move a) { len(&a[..]) as i64 };
    let h = Handler { callback: move callback };
    let duplicate = h;
    drop duplicate;
}"#,
    );
    rejects(
        "dropped_capture.lang",
        r#"
import /fmt/raw as out;
fn main() -> void {
    let f = || with (flag = true) { drop flag; if (flag) { 1 } else { 0 } };
    out::write_i64(f());
}"#,
    );
}

#[test]
fn independent_leaf_closures_share_one_environment_layer() {
    let source = r#"
import /fmt/raw as out;
fn pair(a: fn() -> i64, b: fn() -> i64) -> fn() -> i64 {
    || with (left = move a, right = move b) { left() + right() }
}

fn main() -> void {
    let x = pair(pair(|| 1, || 2), pair(|| 3, || 4));
    let y = pair(pair(|| 5, || 6), pair(|| 7, || 8));
    let z = pair(pair(|| 9, || 10), pair(|| 11, || 12));
    let @sum = pair(pair(move x, move y), move z);
    out::write_i64(sum());
}
"#;
    assert_eq!(accepts_and_runs("closure_tree.lang", source), b"78");
}

#[test]
fn nested_and_reassigned_callable_environments() {
    assert_eq!(
        accepts_and_runs(
            "nested_callable.lang",
            r#"
import /fmt/raw as out;
fn main() -> void {
    let f = || with (v: i64 = 5) { v };
    let mid = || with (inner = move f) { inner() };
    let outer = || with (inner = move mid) { inner() };
    out::write_i64(outer());
}"#
        ),
        b"5"
    );
    assert_eq!(
        accepts_and_runs(
            "reassigned_callable.lang",
            r#"
import /fmt/raw as out;
fn main() -> void {
    let @x: i64 = 3;
    let @f: fn() -> i64 = || 0;
    f = || with (r = &mut x) { *r };
    out::write_i64(f());
    f = || 4;
    out::write_i64(x);
    out::write_i64(f());
}"#
        ),
        b"334"
    );
}

#[test]
fn inferred_callable_arrays_keep_item_signatures() {
    assert_eq!(
        accepts_and_runs(
            "function_items.lang",
            r#"
import /fmt/raw as out;
fn add(x: i64) -> i64 { x + 1 }
fn main() -> void {
    let fs = [add, |x: i64| x + 2];
    out::write_i64(fs[0](3));
    out::write_i64(fs[1](3));
}"#
        ),
        b"45"
    );
    assert_eq!(
        accepts_and_runs(
            "vacant_closures.lang",
            r#"
import /fmt/raw as out;
enum E { Bad }
fn main() -> void {
    let fs = [
        |vacant p: &mut i64| { *p += 1; Result::Ok(()) },
        |vacant p: &mut i64| { *p += 2; Result::Ok(()) }
    ];
    let @x: i64 = 1;
    match (fs[0](vacant &mut x)) { Result::Ok(()) => { out::write_i64(x); }, Result::Err(e) => { drop e; } }
}"#
        ),
        b"2"
    );
}

#[test]
fn captured_generator_reference_can_resume_and_release_the_frame() {
    assert_eq!(
        accepts_and_runs(
            "captured_generator.lang",
            r#"
import /fmt/raw as out;
gen counter(n: i64) -> i64 { let @i: i64 = 0; while (i < n) { yield i; i += 1; } }
fn main() -> void {
    let @g = counter(3);
    let @c = || with (fp = &mut g) { let r = next(&mut *fp); drop r; };
    c();
    drop c;
    for (v in &mut g) { out::write_i64(v); }
}"#
        ),
        b"12"
    );
}

#[test]
fn returning_an_array_of_callables_preserves_the_capture_environment() {
    let output = accepts_and_runs(
        "returning_an_array_of_callables_preserves_the_capture_environment.lang",
        r#"import /fmt/raw as out;
fn make(v: i64) -> Array<fn(i64) -> i64> {
    let @a = array::<fn(i64) -> i64>();
    push(&mut a, |x: i64| x + v);
    move a
}
fn main() -> void {
    let a = make(5);
    out::write_i64(a[0](2));
    drop a;
}"#,
    );
    assert_eq!(output, b"7");
}

#[test]
fn a_closure_can_assign_to_a_captured_array_element() {
    let output = accepts_and_runs(
        "a_closure_can_assign_to_a_captured_array_element.lang",
        r#"import /fmt/raw as out;
fn main() -> void {
    let @f = || with (a = [1, 2]) { a[0] = 5; a[0] };
    out::write_i64(f());
}"#,
    );
    assert_eq!(output, b"5");
}

#[test]
fn nested_loop_counters_allow_exactly_one_field_move() {
    let source = r#"import /fmt/raw as out;
struct P { a: Box<i64>; b: i64; }
fn main() -> void {
    let @p: P = P { a: boxed(1), b: 2 };
    let @i: i64 = 0;
    while (i < 2) {
        let @j: i64 = 0;
        while (j < 2) {
            if (i == 0 && j == 0) { let x = move p.a; drop x; }
            j += 1;
        }
        i += 1;
    }
    drop p;
    out::write_i64(9);
}"#;
    assert_eq!(
        accepts_and_runs(
            "nested_loop_counters_allow_exactly_one_field_move.lang",
            source
        ),
        b"9"
    );
}
