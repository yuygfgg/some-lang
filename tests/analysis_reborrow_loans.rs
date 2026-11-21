//! Adversarial loan, holder, reborrow, escape, box, and generator analysis
//! regressions. Invalid programs must be rejected by `check`; valid programs
//! must both check and run normally.

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{check_main, compile_mir_test_source, execute_checked, CompiledProgram};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_mir_test_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"))
}

fn accepts_and_runs(name: &str, source: &str) {
    run(name, source);
}

fn run(name: &str, source: &str) -> Vec<u8> {
    let program = compile(name, source);
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"));
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected `{name}` to return normally, got {other:?}"),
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

const STRUCT_S: &str = "struct S { a: i64; b: i64; }\n";

#[test]
fn recursive_reborrow_restores_write_access_at_each_return() {
    let source = r#"
fn step(r: &mut i64, n: i64) -> void {
    if (n > 0) { step(r, n - 1); *r += 1; }
}
fn main() -> void {
    let @x: i64 = 0;
    step(&mut x, 5);
    print_i64(x);
}"#;
    assert_eq!(run("recursive_reborrow.lang", source), b"5");
}

#[test]
fn mutually_recursive_calls_restore_the_callers_exclusive_reference() {
    let source = r#"
fn a(r: &mut i64, n: i64) -> void { if (n > 0) { b(r, n - 1); } }
fn b(r: &mut i64, n: i64) -> void { if (n > 0) { a(r, n - 1); } }
fn main() -> void {
    let @x: i64 = 1;
    let r = &mut x;
    a(&mut *r, 5);
    *r += 2;
    print_i64(*r);
}"#;
    assert_eq!(run("mutual_reborrow.lang", source), b"3");
}

#[test]
fn parent_access_is_suspended_by_a_live_child_reborrow() {
    for (name, source) in [
        (
            "child_parent_read.lang",
            "fn main() -> void {\n\
                 let @x: i64 = 1;\n\
                 let r = &mut x;\n\
                 let c = &mut *r;\n\
                 let v = *r;\n\
                 drop c;\n\
                 drop r;\n\
                 print_i64(v);\n\
             }\n",
        ),
        (
            "child_parent_write.lang",
            "fn main() -> void {\n\
                 let @x: i64 = 1;\n\
                 let r = &mut x;\n\
                 let c = &mut *r;\n\
                 *c = 2;\n\
                 *r = 3;\n\
                 drop c;\n\
                 drop r;\n\
             }\n",
        ),
        (
            "field_child_reborrow.lang",
            &format!(
                "{STRUCT_S}\
                 fn main() -> void {{\n\
                     let @s = S {{ a: 1, b: 2 }};\n\
                     let r = &mut s;\n\
                     let c = &mut (*r).a;\n\
                     *c = 3;\n\
                     (*r).a = 4;\n\
                     drop c;\n\
                     drop r;\n\
                 }}\n"
            ),
        ),
    ] {
        rejects(name, source);
    }
}

#[test]
fn whole_parent_operations_see_descendant_field_loans() {
    let cases = [
        (
            "borrow_base_while_field_loan.lang",
            "fn main() -> void {\n\
                 let @s = S { a: 1, b: 2 };\n\
                 let r = &mut s.a;\n\
                 let q = &mut s;\n\
                 (*q).a = 5;\n\
                 drop r;\n\
                 drop q;\n\
             }\n",
        ),
        (
            "move_field_while_loan.lang",
            "fn main() -> void {\n\
                 let @s = S { a: 1, b: 2 };\n\
                 let r = &mut s.a;\n\
                 let v = move s.a;\n\
                 *r = 8;\n\
                 drop r;\n\
                 drop s;\n\
                 print_i64(v);\n\
             }\n",
        ),
        (
            "move_base_while_field_loan.lang",
            "fn main() -> void {\n\
                 let @s = S { a: 1, b: 2 };\n\
                 let r = &mut s.a;\n\
                 let t = move s;\n\
                 *r = 9;\n\
                 drop r;\n\
                 drop t;\n\
             }\n",
        ),
        (
            "drop_base_while_field_loan.lang",
            "fn main() -> void {\n\
                 let @s = S { a: 1, b: 2 };\n\
                 let r = &mut s.a;\n\
                 drop s;\n\
                 drop r;\n\
             }\n",
        ),
        (
            "overwrite_field_while_loan.lang",
            "fn main() -> void {\n\
                 let @s = S { a: 1, b: 2 };\n\
                 let r = &mut s.a;\n\
                 s.a = 5;\n\
                 *r = 9;\n\
                 drop r;\n\
             }\n",
        ),
        (
            "overwrite_struct_while_loan.lang",
            "fn main() -> void {\n\
                 let @s = S { a: 1, b: 2 };\n\
                 let r = &mut s.a;\n\
                 s = S { a: 4, b: 5 };\n\
                 *r = 9;\n\
                 drop r;\n\
             }\n",
        ),
    ];
    for (name, source) in cases {
        rejects(name, &format!("{STRUCT_S}{source}"));
    }

    rejects(
        "move_tuple_field_while_loan.lang",
        "fn main() -> void {\n\
             let @t: (i64, i64) = (1, 2);\n\
             let r = &mut t.0;\n\
             let v = move t.0;\n\
             *r = 9;\n\
             drop r;\n\
             print_i64(v);\n\
         }\n",
    );

    rejects(
        "nested_move_while_loan.lang",
        "struct Inner { x: i64; }\n\
         struct Outer { inner: Inner; y: i64; }\n\
         fn main() -> void {\n\
             let @o = Outer { inner: Inner { x: 1 }, y: 2 };\n\
             let r = &mut o.inner.x;\n\
             let v = move o.inner;\n\
             *r = 9;\n\
             drop r;\n\
             print_i64(v.x);\n\
         }\n",
    );
}

#[test]
fn nested_reference_holders_block_lender_invalidation() {
    rejects(
        "tuple_escape.lang",
        "fn f() -> (i64, &mut i64) {\n\
             let @x: i64 = 1;\n\
             (x, &mut x)\n\
         }\n\
         fn main() -> void { let p = f(); drop p; }\n",
    );
    rejects(
        "struct_escape.lang",
        "struct P { a: &mut i64; }\n\
         fn f() -> P {\n\
             let @x: i64 = 1;\n\
             P { a: &mut x }\n\
         }\n\
         fn main() -> void { let p = f(); drop p; }\n",
    );
    rejects(
        "closure_ref_drop_lender.lang",
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let c = || with (v = &x) {\n\
                 print_i64(*v);\n\
             };\n\
             drop x;\n\
             drop c;\n\
         }\n",
    );
}

#[test]
fn write_through_reference_does_not_regrant_parent_access() {
    rejects(
        "write_then_read.lang",
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r = &mut x;\n\
             *r = 5;\n\
             print_i64(x);\n\
         }\n",
    );
    rejects(
        "capture_move_lender.lang",
        "struct S { a: i64; b: i64; }\n\
         fn main() -> void {\n\
             let s = S { a: 1, b: 2 };\n\
             let f = || with (r = &s.a, own = move s) { own.b + *r };\n\
             let v = f();\n\
         }\n",
    );
    rejects(
        "tuple_move_lender.lang",
        "struct S { a: i64; b: i64; }\n\
         fn main() -> void {\n\
             let s = S { a: 1, b: 2 };\n\
             let r = &s.a;\n\
             let t = (move s, r);\n\
         }\n",
    );
}

#[test]
fn ordinary_exclusive_loan_needs_a_present_leaf_target_when_it_ends() {
    rejects(
        "move_star_then_drop_ref.lang",
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let p = &mut x;\n\
             let v = move *p;\n\
             drop v;\n\
             drop p;\n\
             drop x;\n\
         }\n",
    );
}

#[test]
fn box_deref_read_write_and_reborrow_are_valid() {
    accepts_and_runs(
        "box_deref_read.lang",
        "fn main() -> void {\n\
             let b = boxed(5);\n\
             print_i64(*b);\n\
             drop b;\n\
         }\n",
    );
    accepts_and_runs(
        "box_deref_write.lang",
        "fn main() -> void {\n\
             let @b = boxed(5);\n\
             *b = 7;\n\
             print_i64(*b);\n\
             drop b;\n\
         }\n",
    );
    accepts_and_runs(
        "box_reborrow_local.lang",
        "fn main() -> void {\n\
             let @b = boxed(1);\n\
             let r = &mut *b;\n\
             *r = 2;\n\
             drop r;\n\
             print_i64(unbox(move b));\n\
         }\n",
    );
}

#[test]
fn suspended_frame_unbox_rules() {
    rejects(
        "unbox_suspended_with_live_item.lang",
        "gen scratch() -> &mut i64 {\n\
             let @x: i64 = 5;\n\
             yield &mut x;\n\
         }\n\
         fn main() -> void {\n\
             let @b = boxed(scratch());\n\
             let a = next(&mut *b);\n\
             let f = unbox(move b);\n\
             drop a;\n\
             drop f;\n\
         }\n",
    );
    accepts_and_runs(
        "unbox_after_item_drop.lang",
        "gen counter(n: i64) -> i64 {\n\
             let @i: i64 = 0;\n\
             while (i < n) { yield i; i += 1; }\n\
         }\n\
         fn main() -> void {\n\
             let @b = boxed(counter(1));\n\
             let a = next(&mut *b);\n\
             drop a;\n\
             let @f = unbox(move b);\n\
             let r = next(&mut f);\n\
             drop r;\n\
             drop f;\n\
         }\n",
    );
}

#[test]
fn generator_yielded_items_must_not_escape_while_the_frame_is_dropped() {
    rejects(
        "drop_frame_with_live_item.lang",
        "gen scratch() -> &mut i64 {\n\
             let @x: i64 = 5;\n\
             yield &mut x;\n\
         }\n\
         fn main() -> void {\n\
             let @g = scratch();\n\
             let @item: &mut i64;\n\
             match (next(&mut g)) {\n\
                 Option::Some(v) => { item = move v; },\n\
                 Option::None => { return; },\n\
             }\n\
             drop g;\n\
             *item = 9;\n\
             drop item;\n\
         }\n",
    );
    rejects(
        "for_loop_item_escapes_to_array.lang",
        "gen counter(n: i64) -> &mut i64 {\n\
             let @x: i64 = 0;\n\
             while (x < n) {\n\
                 yield &mut x;\n\
                 x += 1;\n\
             }\n\
         }\n\
         fn main() -> void {\n\
             let @g = counter(3);\n\
             let @arr = array::<&mut i64>();\n\
             for (v in &mut g) {\n\
                 push(&mut arr, move v);\n\
             }\n\
             drop arr;\n\
             drop g;\n\
         }\n",
    );
}

#[test]
fn valid_reborrow_and_element_holes_remain_accepted() {
    accepts_and_runs(
        "reborrow_then_assign.lang",
        "fn f(@n: i64, r: &mut i64) -> void {\n\
             if (n > 0) {\n\
                 f(n - 1, &mut *r);\n\
             }\n\
             *r += 1;\n\
         }\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             f(3, &mut x);\n\
             print_i64(x);\n\
         }\n",
    );
    accepts_and_runs(
        "push_after_element_move.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let v = move a[0];\n\
             push(&mut a, 5);\n\
             print_i64(v);\n\
         }\n",
    );
    accepts_and_runs(
        "remove_after_element_move.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let v = move a[1];\n\
             let w = remove(&mut a, 0);\n\
             print_i64(v + w);\n\
         }\n",
    );
    accepts_and_runs(
        "clear_after_element_move.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let v = move a[1];\n\
             clear(&mut a);\n\
             print_i64(v);\n\
         }\n",
    );
}

#[test]
fn match_reborrow_ends_at_arm_exit() {
    accepts_and_runs(
        "result_match_write_move.lang",
        "enum E { Bad }\n\
         fn get(ok: bool) -> Result<i64, E> {\n\
             if (ok) { Result::Ok(1) } else { Result::Err(E::Bad) }\n\
         }\n\
         fn main() -> void {\n\
             let @r = get(true);\n\
             match (&mut r) {\n\
                 Result::Ok(v) => { *v += 1; },\n\
                 Result::Err(e) => { },\n\
             }\n\
             let q = move r;\n\
             drop q;\n\
         }\n",
    );
    rejects(
        "result_match_write_move_under_loan.lang",
        "enum E { Bad }\n\
         fn get(ok: bool) -> Result<i64, E> {\n\
             if (ok) { Result::Ok(1) } else { Result::Err(E::Bad) }\n\
         }\n\
         fn main() -> void {\n\
             let @r = get(true);\n\
             let keep = &mut r;\n\
             match (&mut r) {\n\
                 Result::Ok(v) => { *v += 1; },\n\
                 Result::Err(e) => { },\n\
             }\n\
             let q = move r;\n\
             drop keep;\n\
             drop q;\n\
         }\n",
    );
}

#[test]
fn by_value_record_fields_preserve_exclusive_access_and_restoration() {
    let source = "struct S { r: &mut i64; }
        fn update(s: S) -> void { let old = move *s.r; *s.r = old + 1; }
        fn main() -> void { let @x = 4; update(S { r: &mut x }); print_i64(x); }";
    assert_eq!(run("update_record_referent.lang", source), b"5");
    rejects(
        "vacated_record_referent.lang",
        &source.replace("*s.r = old + 1;", "drop old;"),
    );
}

#[test]
fn two_exclusive_arguments_cannot_borrow_the_same_field() {
    rejects(
        "two_exclusive_arguments_cannot_borrow_the_same_field.lang",
        r#"struct S { a: i64; b: i64; }
fn f(x: &mut i64, y: &mut i64) -> void { *x += 1; *y += 1; }
fn main() -> void {
    let @s = S { a: 1, b: 2 };
    f(&mut s.a, &mut s.a);
    print_i64(s.a);
}"#,
    );
}

#[test]
fn moving_a_frame_preserves_a_yielded_heap_array_element() {
    let source = r#"gen lend() -> &mut i64 {
    let @a: Array<i64> = [7, 8];
    yield &mut a[0];
    yield &mut a[1];
}
fn main() -> void {
    let @g = lend();
    let x = next(&mut g);
    let @h = move g;
    match (move x) {
        Option::Some(r) => { print_i64(*r); },
        Option::None => { print_i64(-1); },
    }
    print("\n");
    drop h;
}"#;
    assert_eq!(
        run(
            "moving_a_frame_preserves_a_yielded_heap_array_element.lang",
            source
        ),
        b"7\n"
    );
}
