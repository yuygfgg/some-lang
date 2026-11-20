//! Regression coverage for the N1/N2/N3/N4/N5/N8/N9/N20/N21/N22/N25 transfer fixes.

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{check_main, compile_source, execute_checked, CompiledProgram};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"))
}

fn accepts(name: &str, source: &str) {
    let program = compile(name, source);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"));
}

fn accepts_and_runs(name: &str, source: &str) -> Vec<u8> {
    let program = compile(name, source);
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"));
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected `{name}` to return normally, got {other:?}"),
    }
}

fn rejects(name: &str, source: &str) {
    let program = compile(name, source);
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err(&format!("expected `{name}` to be rejected"));
    assert!(
        diagnostics.iter().any(|diagnostic: &Diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Capability(CapabilityCode::MissingPermission)
        )),
        "expected `{name}` to fail with C001, got {diagnostics:?}"
    );
}

#[test]
fn a_box_handle_must_be_present_to_restore_its_payload() {
    for (owner, member) in [
        ("R { a: boxed(1) }", "v.a"),
        ("(boxed(1), 0)", "v.0"),
        ("[boxed(1)]", "v[0]"),
        ("(R { a: boxed(1) }, 0)", "v.0.a"),
    ] {
        let source = format!(
            "struct R {{ a: Box<i64>; }} fn main() -> void {{
            let @v = {owner}; let h = move {member}; *{member} = 5; drop h;
        }}"
        );
        rejects("vacant_handle_field.lang", &source);
    }
    rejects(
        "move_handle_through_reference.lang",
        "fn main() -> void {
        let @b = boxed(1); let r = &mut b; let h = move *r;
        **r = 5; *r = move h; drop r;
    }",
    );
    assert_eq!(
        accepts_and_runs(
            "restore_dropped_payload.lang",
            "fn main() -> void {
        let @b = boxed(1); drop *b; *b = 5; print_i64(*b);
    }"
        ),
        b"5"
    );
}

#[test]
fn a_shared_reborrow_remains_read_only() {
    for parent in ["&x", "&mut x"] {
        let source = format!(
            "fn main() -> void {{
            let @x = 1; let parent = {parent}; let child = &*parent; *child = 2;
        }}"
        );
        rejects("shared_child.lang", &source);
    }
}

#[test]
fn borrowed_match_operands_live_until_the_arm_exits() {
    for borrow in ["&mut o", "&o"] {
        let program = format!(
            "fn main() -> void {{
            let @o = Option::Some(5); match ({borrow}) {{
                Option::Some(_) => {{ o = Option::Some(9); }}, Option::None => {{}}
            }}
        }}"
        );
        rejects("match_operand_live.lang", &program);
    }
    for exit in ["break;", "continue;"] {
        let program = format!(
            "fn main() -> void {{
            let @x = 1; let @i = 0; while (i < 1) {{
                i += 1; match (&mut x) {{ _ => {{ {exit} }} }}
            }}
            x = 4; print_i64(x);
        }}"
        );
        assert_eq!(accepts_and_runs("match_loop_exit.lang", &program), b"4");
    }
    assert_eq!(
        accepts_and_runs(
            "match_return.lang",
            "fn f() -> i64 {
        let @x = 4; match (&mut x) { _ => { return 5; } }
    } fn main() -> void { print_i64(f()); }"
        ),
        b"5"
    );
    rejects(
        "escaped_match_reference.lang",
        "fn main() -> void {
        let @x = 4; let child = match (&x) { r => r }; *child = 9;
    }",
    );
}

#[test]
fn a_returned_reference_survives_the_release_of_its_parent_holder() {
    let prefix = "fn child(r: &mut i64) -> &mut i64 { &mut *r }
        fn main() -> void { let @x = 1; let parent = &mut x;
        let result = child(&mut *parent); drop parent;";
    rejects(
        "live_grandchild.lang",
        &format!("{prefix} print_i64(x); drop result; }}"),
    );
    assert_eq!(
        accepts_and_runs(
            "end_grandchild.lang",
            &format!("{prefix} *result = 4; drop result; print_i64(x); }}")
        ),
        b"4"
    );
}

const BOX_OWNER: &str = "struct S { a: Box<i64>; b: Box<i64>; }";

#[test]
fn payload_loans_follow_field_moves_across_scope_cleanup() {
    for (open, close) in [("", ""), ("{", "}")] {
        let source = format!(
            "{BOX_OWNER} fn main() -> void {{
            let @s = S {{ a: boxed(1), b: boxed(2) }}; {open}
            let r = &*s.a; let x = move s.a; print_i64(*r); {close}
        }}"
        );
        assert_eq!(accepts_and_runs("payload_cleanup.lang", &source), b"1");
    }
    rejects(
        "premature_owner_drop.lang",
        &format!(
            "{BOX_OWNER} fn main() -> void {{
        let @s = S {{ a: boxed(1), b: boxed(2) }};
        let r = &*s.a; let x = move s.a; drop x; drop r;
    }}"
        ),
    );
}

#[test]
fn payload_loans_follow_owners_into_aggregate_storage() {
    for aggregate in [
        "(move s, 0)",
        "W { owner: move s }",
        "[move s]",
        "|| with (owner = move s) { 0 }",
    ] {
        let source = format!(
            "{BOX_OWNER} struct W {{ owner: S; }}
            fn main() -> void {{ let @s = S {{ a: boxed(7), b: boxed(2) }};
            let r = &*s.a; let value = {aggregate}; print_i64(*r); drop r; drop value; }}"
        );
        assert_eq!(accepts_and_runs("payload_package.lang", &source), b"7");
        rejects(
            "drop_borrowed_package.lang",
            &source.replace("drop r; drop value;", "drop value; drop r;"),
        );
    }
    assert_eq!(
        accepts_and_runs(
            "payload_element_store.lang",
            "fn main() -> void {
        let @b = boxed(7); let r = &*b; let @a: Array<Box<i64>> = [boxed(0)];
        a[0] = move b; print_i64(*r); drop r; drop a;
    }"
        ),
        b"7"
    );
}

#[test]
fn remove_preserves_holes_in_earlier_elements() {
    let prefix = "struct R { x: i64; xs: [i64; 2]; }
        fn main() -> void { let @a: Array<R> =
        [R { x: 1, xs: [1, 2] }, R { x: 2, xs: [3, 4] }];
        let h = move a[0].x;";
    assert_eq!(
        accepts_and_runs(
            "remove_after_hole.lang",
            &format!(
                "{prefix}
        let r = remove(&mut a, 1); print_i64(r.x); drop h; drop a; }}"
            )
        ),
        b"2"
    );
    rejects(
        "remove_incomplete.lang",
        &format!("{prefix} let r = remove(&mut a, 0); drop r; }}"),
    );
    rejects(
        "remove_keeps_prior_hole.lang",
        &format!(
            "{prefix}
        let r = remove(&mut a, 1); print_i64(a[0].x); drop r; }}"
        ),
    );
}

#[test]
fn n1_split_result_reference_fields_resolve_through_the_parent_loan() {
    assert_eq!(
        accepts_and_runs(
            "fix2_n1_tuple_ref.lang",
            r#"fn main() -> void {
    let @a: Array<i64> = [1, 2, 3];
    let pair = split_at(&mut a[..], 2);
    print_i64(pair.0[1]);
}
"#,
        ),
        b"2"
    );
    // The lowering for a dereferenced struct field is provided by the lowering
    // owner; transfer must at least accept the resolved field path.
    accepts(
        "fix2_n1_deref_field_array_index.lang",
        r#"struct H { r: &mut Array<i64>; }
fn main() -> void {
    let @a: Array<i64> = [10, 20, 30];
    let @h = H { r: &mut a };
    let x: i64 = h.r[0];
    print_i64(x);
    print("\n");
}
"#,
    );
}

#[test]
fn n2_shared_reference_does_not_grant_move_drop_write_or_exclusive_child() {
    rejects(
        "fix2_n2_move_through_shared.lang",
        r#"fn main() -> void {
    let @b = boxed(1);
    let r = &b;
    let x = move *r;
    drop x;
}
"#,
    );
    rejects(
        "fix2_n2_shared_param_write.lang",
        r#"fn f(r: &i64) -> void { *r = 5; }
fn main() -> void {
    let @x: i64 = 1;
    f(&x);
    print_i64(x);
}
"#,
    );
    rejects(
        "fix2_n2_gen_excl_through_shared.lang",
        r#"gen c(n: i64) -> i64 { let @i: i64 = 0; while (i < n) { yield i; i += 1; } }
fn main() -> void {
    let @g = c(2);
    let f = &g;
    for (v in &mut *f) { print_i64(v); }
}
"#,
    );
    rejects(
        "fix2_n2_write_returned_shared.lang",
        r#"fn idp(r: &mut i64) -> &i64 { &*r }
fn main() -> void {
    let @x: i64 = 1;
    let r = idp(&mut x);
    *r = 5;
}
"#,
    );
}

#[test]
fn n3_local_subslice_holes_use_absolute_referent_indices() {
    rejects(
        "fix2_n3_local_slice_off.lang",
        r#"fn main() -> void {
  let @a: Array<i64> = [10,20,30,40];
  let s = &mut a[1..3];
  drop s[0];
  drop s;
  print_i64(a[1]);
  drop a;
}
"#,
    );
    rejects(
        "fix2_n3_local_slice_off_move.lang",
        r#"fn main() -> void {
  let @a: Array<i64> = [10,20,30,40];
  let s = &mut a[1..3];
  let h = move s[0];
  drop s;
  print_i64(a[1]);
  drop h;
  drop a;
}
"#,
    );
}

#[test]
fn n4_nested_hole_indices_are_compared_at_the_view_level() {
    rejects(
        "fix2_n4_nested_inside_view.lang",
        r#"fn main() -> void {
  let @a: Array<[i64;2]> = [[1,2],[3,4]];
  let h = move a[1][0];
  let s = &a[1..2];
  print_i64(s[0][0]);
  drop s;
  drop h; drop a;
}
"#,
    );
    assert_eq!(
        accepts_and_runs(
            "fix2_n4_nested_outside_view.lang",
            r#"fn main() -> void {
  let @a: Array<[i64;2]> = [[1,2],[3,4]];
  let h = move a[1][0];
  let s = &a[0..1];
  print_i64(s[0][0]);
  drop s;
  drop h; drop a;
}
"#,
        ),
        b"1"
    );
}

#[test]
fn n5_recombined_slices_keep_both_half_holes() {
    rejects(
        "fix2_n5_recombine_right_hole.lang",
        r#"fn main() -> void {
  let @a: Array<u8> = [10,20,30,40];
  let (l, r) = split_at(&mut a[..], 1);
  let h = move r[0];
  let j = recombine_slices(move l, move r);
  match (move j) {
    Result::Ok(@v) => { print_i64(v[1] as i64); },
    Result::Err(_e) => { },
  }
  drop h; drop a;
}
"#,
    );
    rejects(
        "fix2_n5_recombine_left_hole.lang",
        r#"fn main() -> void {
  let @a: Array<u8> = [10,20,30,40];
  let (l, r) = split_at(&mut a[..], 2);
  let h = move l[0];
  let j = recombine_slices(move l, move r);
  match (move j) {
    Result::Ok(@v) => { print_i64(v[0] as i64); },
    Result::Err(_e) => { },
  }
  drop h; drop a;
}
"#,
    );
}

#[test]
fn n8_write_through_a_moved_box_handle_is_rejected() {
    rejects(
        "fix2_n8_write_through_moved_box.lang",
        r#"fn main() -> void {
    let @a = boxed(1);
    let x = move a;
    *a = 5;
    drop x;
}
"#,
    );
    assert_eq!(
        accepts_and_runs(
            "fix2_n8_live_box_payload_restore.lang",
            r#"fn main() -> void {
    let @b = boxed(1);
    let x: i64 = move *b;
    *b = 9;
    print_i64(*b + x);
}
"#,
        ),
        b"10"
    );
}

#[test]
fn n9_returned_field_borrow_blocks_moving_the_lender() {
    rejects(
        "fix2_n9_returned_field_move_lender.lang",
        r#"struct S { a: i64; b: i64; }
fn borrow_a(s: &mut S) -> &mut i64 { &mut (*s).a }
fn main() -> void {
    let @s = S { a: 1, b: 2 };
    let r = borrow_a(&mut s);
    let t = move s;
    drop r;
    drop t;
}
"#,
    );
}

#[test]
fn n20_call_returned_aggregate_keeps_untouched_siblings() {
    assert_eq!(
        accepts_and_runs(
            "fix2_n20_partial_call_result.lang",
            r#"struct I { a: i64; b: i64; }
fn id<T>(x: T) -> T { move x }
fn main() -> void {
    let @o = id(I { a: 1, b: 2 });
    drop o.a;
    print_i64(o.b);
    print("\n");
}
"#,
        ),
        b"2\n"
    );
}

#[test]
fn n21_nested_inline_array_element_assignment_is_accepted() {
    assert_eq!(
        accepts_and_runs(
            "fix2_n21_nested_inline_assign.lang",
            r#"fn main() -> void {
    let @a: [[i64; 2]; 2] = [[1, 2], [3, 4]];
    a[0][1] = 9;
    print_i64(a[0][1]);
}
"#,
        ),
        b"9"
    );
}

#[test]
fn n22_length_only_read_of_a_holey_array_is_accepted() {
    assert_eq!(
        accepts_and_runs(
            "fix2_n22_hole_len.lang",
            r#"fn main() -> void {
    let @a: Array<i64> = [1, 2, 3];
    let x = move a[1];
    print_i64(len(&a[..]) as i64);
    drop x;
}
"#,
        ),
        b"3"
    );
}

#[test]
fn n25_componentwise_initialization_allows_the_guarded_field_move() {
    assert_eq!(
        accepts_and_runs(
            "fix2_n25_component_init.lang",
            r#"struct R { a: Box<i64>; b: Box<i64>; }
fn go(n: i64) -> void {
    let @r: R;
    r.a = boxed(1);
    r.b = boxed(2);
    let @i: i64 = 0;
    while (i < n) {
        if (i == 0) { let a = move r.a; drop a; }
        i += 1;
    }
    drop r;
    print_i64(0);
}
fn main() -> void { go(1); }
"#,
        ),
        b"0"
    );
}

#[test]
fn dynamic_element_move_blocks_an_overlapping_constant_move() {
    rejects(
        "dynamic_element_move_blocks_an_overlapping_constant_move.lang",
        r#"fn main() -> void {
    let @a: Array<i64> = [1,2,3];
    let i = 1 + 0;
    let x = move a[i];
    drop x;
    let y = move a[1];
    print_i64(y);
    drop a;
}"#,
    );
}

#[test]
fn constant_element_hole_blocks_an_overlapping_dynamic_read() {
    rejects(
        "constant_element_hole_blocks_an_overlapping_dynamic_read.lang",
        r#"fn main() -> void {
    let @a: Array<i64> = [1,2,3];
    let x = move a[1];
    drop x;
    let j = 1 + 0;
    print_i64(a[j]);
    drop a;
}"#,
    );
}

#[test]
fn repairing_a_vacant_element_on_the_error_path_allows_push() {
    let output = accepts_and_runs(
        "repairing_a_vacant_element_on_the_error_path_allows_push.lang",
        r#"enum E { Bad }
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
        if (old < 0) { Result::Err(E::Bad) } else { Result::Ok(old + 1) }
    })) {
        Result::Ok(()) => { },
        Result::Err(E::Bad) => { a[1] = 99; },
    }
    push(&mut a, 7);
    print_i64(len(&a[..]) as i64);
    drop a;
}"#,
    );
    assert_eq!(output, b"4");
}

#[test]
fn exclusive_payload_reference_can_restore_a_moved_box_value() {
    let output = accepts_and_runs(
        "exclusive_payload_reference_can_restore_a_moved_box_value.lang",
        r#"fn main() -> void {
    let @b = boxed(1);
    let r = &mut *b;
    let x = move *r;
    *r = 9;
    print_i64(*r + x);
}"#,
    );
    assert_eq!(output, b"10");
}

#[test]
fn a_bound_slice_of_a_partially_moved_array_supports_len() {
    let output = accepts_and_runs(
        "a_bound_slice_of_a_partially_moved_array_supports_len.lang",
        r#"fn main() -> void {
    let @a: Array<i64> = [1,2,3];
    let x = move a[1];
    drop x;
    let r = &a[..];
    print_i64(len(r) as i64);
    drop r;
    drop a;
}"#,
    );
    assert_eq!(output, b"3");
}

#[test]
fn shared_result_keeps_exclusive_lender_suspended() {
    let helpers = "struct S { a: i64; b: i64; } fn peek(s: &mut S) -> &i64 { &(*s).a }";
    let caller = "let @s = S { a: 1, b: 2 }; let r = peek(&mut s);";
    rejects(
        "returned_shared.lang",
        &format!("{helpers} fn main() -> void {{ {caller} print_i64(s.b); drop r; }}"),
    );
    assert_eq!(
        accepts_and_runs(
            "released_shared.lang",
            &format!(
                "{helpers} fn main() -> void {{ {caller} print_i64(*r); drop r; print_i64(s.b); }}"
            )
        ),
        b"12"
    );
}

#[test]
fn shared_call_restores_indexed_write() {
    assert_eq!(accepts_and_runs("shared_call_write.lang", "fn noop(x: &Array<i64>) -> void {} fn main() -> void { let @a: Array<i64> = [1]; noop(&a); a[0] = 9; print_i64(a[0]); }"), b"9");
}

#[test]
fn suspended_element_can_be_replaced_after_its_yield_is_dropped() {
    let generator =
        "gen scratch() -> &mut i64 { let @s: [i64; 1] = [1]; let r = &mut s; yield &mut (*r)[0]; }";
    let wrap =
        "fn wrap<T>(x: T) -> Array<T> { let @a = array::<T>(); push(&mut a, move x); move a }";
    let prefix = format!("{generator} {wrap} fn main() -> void {{ let @a = wrap(scratch()); let x = resume(&mut a[0]);");
    for operation in ["clear(&mut a);", "let e = remove(&mut a, 0); drop e;"] {
        rejects(
            "pinned_element.lang",
            &format!("{prefix} drop x; {operation} }}"),
        );
    }
    rejects(
        "live_element_yield.lang",
        &format!("{prefix} a[0] = scratch(); drop x; }}"),
    );
    assert_eq!(accepts_and_runs("replace_element.lang", &format!("{prefix} drop x; a[0] = scratch(); let y = resume(&mut a[0]); match (move y) {{ Option::Some(v) => {{ print_i64(*v); }}, Option::None => {{}}, }} }}")), b"1");
}

#[test]
fn counted_generator_releases_parameters_only_on_completion() {
    let prefix = "gen each(xs: &mut [i64; 3]) -> i64 { let @i: usize = 0; while (i < 3) { yield (*xs)[i]; i += 1; } } fn main() -> void { let @xs: [i64; 3] = [1, 2, 3]; let @g = each(&mut xs);";
    let resume = "{ let x = resume(&mut g); drop x; }";
    let suffix = "print_i64(xs[0]); drop g; }";
    rejects(
        "generator_still_suspended.lang",
        &format!("{prefix} {} {suffix}", resume.repeat(3)),
    );
    assert_eq!(
        accepts_and_runs(
            "generator_finished.lang",
            &format!("{prefix} {} {suffix}", resume.repeat(4))
        ),
        b"1"
    );
}

#[test]
fn inline_array_hole_keeps_length_available() {
    assert_eq!(accepts_and_runs("inline_array_hole.lang", "fn main() -> void { let @a: [i64; 2] = [1, 2]; let x = move a[0]; drop x; print_i64(len(&a[..]) as i64); }"), b"2");
}

#[test]
fn clearing_closures_releases_captured_loans() {
    assert_eq!(accepts_and_runs("clear_closures.lang", "fn main() -> void { let @x: i64 = 1; let @a = array::<fn() -> i64>(); push(&mut a, || with (r = &mut x) { *r }); clear(&mut a); print_i64(x); drop a; }"), b"1");
}
