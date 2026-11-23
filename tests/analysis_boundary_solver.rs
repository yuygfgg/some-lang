//! Regression tests for call boundaries and solver entry assumptions.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as rejects, checked as accepts, compile};
use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::DiagnosticCode;
use some_lang::driver::check_main;

#[test]
fn owned_arguments_preserve_active_variant_fields_and_callable_storage() {
    accepts(
        "owned_argument.lang",
        r#"
struct P { f: fn() -> i64; }
fn read(s: (Result<i64, i64>, P)) -> i64 {
    let v = move s.0;
    match (v) { Result::Ok(x) => x + (s.1.f)(), Result::Err(e) => e }
}
fn main() -> void {
    let p = P { f: || 7 };
    print_i64(read((Result::Ok(5), p)));
    print_i64(read((Result::Err(3), p)));
}
"#,
    );
}

#[test]
fn recursion_keeps_the_original_grant_and_suspends_local_reborrow_holders() {
    accepts(
        "recursive_local.lang",
        r#"
fn rec(n: i64, r: &mut i64) -> void {
    if (n > 0) {
        let q = &mut *r;
        rec(n - 1, &mut *q);
        *q = n;
    }
}
fn main() -> void { let @x = 0; rec(3, &mut x); print_i64(x); }
"#,
    );
}

#[test]
fn returned_references_keep_separate_targets() {
    let pair = r#"
fn pair(a: &mut i64, b: &mut i64) -> (&mut i64, &mut i64) { (move b, move a) }
fn main() -> void {
    let @x = 1; let @y = 2;
    let (b, a) = pair(&mut x, &mut y);
    *a = 10;
    *b = 20;
    drop a;
    x = 30;
    drop b;
}"#;
    accepts("pair.lang", pair);
    rejects("pair_live_lender.lang", &pair.replace("x = 30;", "y = 30;"));
}

#[test]
fn generic_value_transfers_preserve_callable_layouts() {
    accepts(
        "forward_callables.lang",
        r#"
struct P { f: fn() -> i64; }
fn id<T>(x: T) -> T { move x }
fn main() -> void {
    let n = 5;
    let f = id(|| n + 1);
    print_i64(f());
    let p = id(P { f: || n + 2 });
    print_i64((p.f)());
    let @a: Array<fn() -> i64> = [|| 1, || 2];
    let b = id(move a);
    print_i64(b[0]());
}
"#,
    );
}

#[test]
fn nested_generic_calls_keep_capture_loans_until_the_result_is_dropped() {
    let source = r#"
struct P { f: fn() -> i64; }
fn id<T>(x: T) -> T { move x }
fn forward<T>(x: T) -> T { id(move x) }
fn main() -> void {
    let @n = 1;
    let p = forward(P { f: || with (r = &n) { *r } });
    print_i64((p.f)());
    drop p;
    n = 2;
}"#;
    accepts("nested_forward.lang", source);
    rejects(
        "nested_forward_lender.lang",
        &source.replace("drop p;", "n = 3; drop p;"),
    );
}

#[test]
fn concrete_generic_layout_exceeding_the_preparation_budget_is_incomplete() {
    let source =
        "fn prepare<T>() -> void { let @x: T; } fn main() -> void { prepare::<[u8; 4097]>(); }";
    let program = compile("oversized_generic_layout.lang", source);
    let errors = check_main(program, &AnalysisLimits::default()).unwrap_err();
    assert_eq!(
        errors[0].code,
        DiagnosticCode::ResourceLimit(some_lang::diagnostic::ResourceLimitCode::Preparation)
    );
}

#[test]
fn consumed_capture_diagnostic_names_the_call_and_the_capture_use() {
    let source = r#"
struct G { n: i64; }
drop(g: &mut G) { print_i64((*g).n); }
fn consume(g: G) -> void { drop g; }
fn main() -> void {
    let @f = || with (a = G { n: 1 }) { consume(move a); };
    f();
    f();
}"#;
    let errors = rejects("consumed_capture.lang", source);
    assert_eq!(errors.len(), 1);
    assert_eq!(
        errors[0].primary.start as usize,
        source.rfind("f()").unwrap()
    );
    assert_eq!(errors[0].related.len(), 1);
}

#[test]
fn entry_assumption_survives_a_write_after_the_last_branch_use() {
    let late_write = r#"
fn f(@b: bool) -> void {
    let @x: i64 = 1;
    let y: i64 = move x;
    if (b) { x = 2; }
    b = false;
    let z: i64 = x;
}
fn main() -> void { f(true); }
"#;
    accepts("fix2_h1_late_write.lang", late_write);

    let overwrite_first = r#"
fn f(@b: bool) -> void {
    b = false;
    let @x: i64 = 1;
    let y: i64 = move x;
    if (b) { x = 2; }
    let z: i64 = x;
}
fn main() -> void { f(true); }
"#;
    rejects("fix2_h1_assume_overwrite.lang", overwrite_first);

    let nonterminating = r#"
fn f(@b: bool) -> void {
    let @x: i64 = 1;
    let y: i64 = move x;
    b = false;
    while (b) { }
    let z: i64 = x;
}
fn main() -> void { f(true); }
"#;
    rejects("fix2_h1_assume_nontermination.lang", nonterminating);
}

#[test]
fn returned_field_loans_keep_the_caller_lender_suspended() {
    let move_lender = r#"
struct S { a: i64; b: i64; }
fn borrow_a(s: &mut S) -> &mut i64 { &mut (*s).a }
fn main() -> void {
    let @s = S { a: 1, b: 2 };
    let r = borrow_a(&mut s);
    let t = move s;
    drop r;
    drop t;
}
"#;
    rejects("fix2_f7a_returned_field_move_lender.lang", move_lender);

    let read_sibling = r#"
struct S { a: i64; b: i64; }
fn borrow_a(s: &mut S) -> &mut i64 { &mut (*s).a }
fn main() -> void {
    let @s = S { a: 1, b: 2 };
    let r = borrow_a(&mut s);
    print_i64(s.b);
    drop r;
}
"#;
    rejects("fix2_f7b_returned_field_read_sibling.lang", read_sibling);

    let ordinary = r#"
struct S { a: i64; b: i64; }
fn borrow_a(s: &mut S) -> &mut i64 { &mut (*s).a }
fn main() -> void {
    let @s = S { a: 1, b: 2 };
    let r = borrow_a(&mut s);
    *r = 5;
    print_i64(*r);
    drop r;
    let t = move s;
    drop t;
}
"#;
    accepts("fix2_returned_field_ordinary.lang", ordinary);
}

#[test]
fn shared_parameters_do_not_authorize_writes_or_moves() {
    let write_through_shared = r#"
fn f(r: &i64) -> void { *r = 5; }
fn main() -> void {
    let @x: i64 = 1;
    f(&x);
    print_i64(x);
}
"#;
    rejects("fix2_f2_shared_param_write.lang", write_through_shared);

    let move_through_shared = r#"
fn f(r: &i64) -> void { let y = move *r; drop y; }
fn main() -> void {
    let @x: i64 = 1;
    f(&x);
    print_i64(x);
}
"#;
    rejects("fix2_shared_param_move.lang", move_through_shared);

    let shared_read = r#"
fn f(r: &i64) -> i64 { *r + 1 }
fn main() -> void {
    let @x: i64 = 1;
    let y = f(&x);
    print_i64(y);
}
"#;
    accepts("fix2_shared_param_read.lang", shared_read);

    let exclusive_write = r#"
fn f(r: &mut i64) -> void { *r = 5; }
fn main() -> void {
    let @x: i64 = 1;
    f(&mut x);
    print_i64(x);
}
"#;
    accepts("fix2_exclusive_param_write.lang", exclusive_write);
}

#[test]
fn generator_resume_inside_a_block_is_not_a_cleanup_survivor_error() {
    let source = r#"
gen each_mut(xs: &mut [i64; 3]) -> &mut i64 {
    let @i: usize = 0;
    while (i < 3) { yield &mut (*xs)[i]; i += 1; }
}
fn main() -> void {
    let @xs: [i64; 3] = [1, 2, 3];
    let @g = each_mut(&mut xs);
    let a = { next(&mut g) };
    drop a;
    drop g;
}
"#;
    accepts("fix2_f14_gen_resume_block.lang", source);
}

#[test]
fn frame_instances_keep_outgoing_loans_and_do_not_conflate() {
    let drop_lender = r#"
gen g(xs: &mut [i64; 2]) -> &mut i64 { yield &mut xs[0]; }
fn main() -> void {
    let @xs: [i64; 2] = [1, 2];
    let @f = g(&mut xs);
    drop xs;
    drop f;
}
"#;
    rejects("fix2_f4_drop_lender_frame.lang", drop_lender);

    let same_body_live_item = r#"
gen each_mut(xs: &mut [i64; 3]) -> &mut i64 {
    let @i: usize = 0;
    while (i < 3) { yield &mut (*xs)[i]; i += 1; }
}
fn main() -> void {
    let @xs: [i64; 3] = [1, 2, 3];
    let @ys: [i64; 3] = [4, 5, 6];
    let @g = each_mut(&mut xs);
    let @h = each_mut(&mut ys);
    let a = next(&mut g);
    let b = next(&mut h);
    drop b;
    let d = next(&mut g);
    drop d;
    drop a;
    drop h;
    drop g;
}
"#;
    rejects("fix2_f17_same_body_live_item.lang", same_body_live_item);
}

#[test]
fn subslice_start_offset_holes_cross_call_boundaries() {
    let moved_view_element = r#"
fn f(s: &mut [i64]) -> void { drop s[0]; }
fn main() -> void {
    let @a: Array<i64> = [10,20,30,40];
    f(&mut a[1..3]);
    print_i64(a[1]);
    drop a;
}
"#;
    rejects("fix2_subslice_offset_moved.lang", moved_view_element);

    let untouched_prefix = r#"
fn f(s: &mut [i64]) -> void { drop s[0]; }
fn main() -> void {
    let @a: Array<i64> = [10,20,30,40];
    f(&mut a[1..3]);
    print_i64(a[0]);
    drop a;
}
"#;
    accepts("fix2_subslice_offset_prefix.lang", untouched_prefix);

    let returned_move = r#"
fn f(s: &mut [i64]) -> i64 { move s[0] }
fn main() -> void {
    let @a: Array<i64> = [10,20,30,40];
    let h = f(&mut a[1..3]);
    print_i64(a[1]);
    drop h;
    drop a;
}
"#;
    rejects("fix2_subslice_offset_returned_move.lang", returned_move);
}

#[test]
fn a_dynamic_subslice_start_keeps_the_moved_member_unknown() {
    for consume in [
        "let s = &mut a[start..3]; drop s[0]; drop s;",
        "take(&mut a[start..3]);",
    ] {
        let source = format!(
            "fn take(s: &mut [i64]) -> void {{ drop s[0]; }}
             fn read(start: usize) -> i64 {{
                 let @a: Array<i64> = [10, 20, 30, 40];
                 {consume}
                 let result = a[1];
                 drop a;
                 result
             }}
             fn main() -> void {{ let result = read(1); drop result; }}"
        );
        rejects("dynamic_subslice_start.lang", &source);
    }
}

#[test]
fn reborrowing_a_subslice_preserves_its_origin() {
    for consume in [
        "let t = &mut s[1..2]; drop t[0]; drop t;",
        "take(&mut s[1..2]);",
    ] {
        let program = |index| {
            format!(
                "fn take(s: &mut [i64]) -> void {{ drop s[0]; }}
             fn main() -> void {{
                 let @a: Array<i64> = [10, 20, 30, 40];
                 let s = &mut a[1..4];
                 {consume}
                 drop s;
                 let result = a[{index}];
                 drop result;
                 drop a;
             }}"
            )
        };
        rejects("nested_subslice_moved.lang", &program(2));
        accepts("nested_subslice_prefix.lang", &program(1));
    }
}
