//! Focused regressions for the round-2 analysis boundary/solver fixes.

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{check_main, compile_source, CompiledProgram};

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"))
}

fn accepts(name: &str, source: &str) {
    let program = compile(name, source);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"));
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

#[test]
fn h1_entry_assumption_survives_a_write_after_the_last_branch_use() {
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
fn n9_returned_field_loans_keep_the_caller_lender_suspended() {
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
fn n2_shared_parameters_do_not_authorize_writes_or_moves() {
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
fn n23_generator_resume_inside_a_block_is_not_a_cleanup_survivor_error() {
    let source = r#"
gen each_mut(xs: &mut [i64; 3]) -> &mut i64 {
    let @i: usize = 0;
    while (i < 3) { yield &mut (*xs)[i]; i += 1; }
}
fn main() -> void {
    let @xs: [i64; 3] = [1, 2, 3];
    let @g = each_mut(&mut xs);
    let a = { resume(&mut g) };
    drop a;
    drop g;
}
"#;
    accepts("fix2_f14_gen_resume_block.lang", source);
}

#[test]
fn n7_frame_instances_keep_outgoing_loans_and_do_not_conflate() {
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
    let a = resume(&mut g);
    let b = resume(&mut h);
    drop b;
    let d = resume(&mut g);
    drop d;
    drop a;
    drop h;
    drop g;
}
"#;
    rejects("fix2_f17_same_body_live_item.lang", same_body_live_item);
}

#[test]
fn n3_subslice_start_offset_holes_cross_call_boundaries() {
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
