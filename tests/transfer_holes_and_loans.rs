//! Transfer tests for partial initialization and loans through nested places.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as rejects, checked as accepts, run as accepts_and_runs};

#[test]
fn a_vacancy_does_not_end_the_loan_that_created_it() {
    for (owner, target) in [
        ("1", "owner"),
        ("(1, 2)", "owner"),
        ("(1, 2)", "owner.0"),
        ("[1, 2]", "owner[0]"),
        ("boxed(1)", "*owner"),
    ] {
        let source = |operations: &str| {
            format!(
                "fn main() -> void {{
                    let @owner = {owner};
                    let p = &mut {target};
                    let old = move *p;
                    {operations}
                }}"
            )
        };
        let invalid = source(&format!("owner = {owner}; *p = move old;"));
        let errors = rejects("overwrite_borrowed_hole.lang", &invalid);
        assert_eq!(errors[0].code.code(), "C008", "{invalid}\n{errors:?}");
        let restored = source(&format!("*p = move old; owner = {owner};"));
        accepts_and_runs("overwrite_restored_owner.lang", &restored);
    }
}

#[test]
fn a_reference_initialized_on_one_path_still_protects_its_target() {
    for (declaration, target, action, code) in [
        ("let @x = 1;", "x", "x = 2;", "C008"),
        ("let @x = 1;", "x", "drop x;", "C002"),
        ("let @x = (1, 2);", "x.0", "drop x.0;", "C002"),
        ("let @x = [1, 2];", "x[0]", "x = [3];", "C008"),
        ("let @x = boxed(1);", "*x", "drop x;", "C002"),
    ] {
        let source = |operations: &str| {
            format!(
                "fn test(n: i64) -> void {{
                    {declaration}
                    let @r: &i64;
                    if (n > 0) {{ r = &{target}; }}
                    {operations}
                }}
                fn main() -> void {{ test(1); test(0); }}"
            )
        };
        let errors = rejects(
            "conditional_holder.lang",
            &source(&format!("{action} drop r;")),
        );
        assert_eq!(errors[0].code.code(), code, "{action}: {errors:?}");
        accepts_and_runs(
            "released_holder.lang",
            &source(&format!("drop r; {action}")),
        );
    }
    let errors = rejects(
        "conditional_target.lang",
        "fn test(n: i64) -> void {
            let @x: i64;
            let @r: &i64;
            if (n > 0) { x = 1; r = &x; }
            drop x;
            drop r;
        }
        fn main() -> void { test(1); test(0); }",
    );
    assert_eq!(errors[0].code.code(), "C002", "{errors:?}");
}

#[test]
fn replacing_a_partial_tuple_releases_only_the_old_loan() {
    let source = "import /fmt/raw as out;
    fn main() -> void {
        let @a = 1;
        let @b = 2;
        let @pair = (&a, boxed(1));
        let old = move pair.1;
        pair = (&b, boxed(2));
        a = 3;
        out::write_i64(*pair.0 + a);
    }";
    assert_eq!(accepts_and_runs("release_old.lang", source), b"5");
    rejects("keep_new.lang", &source.replace("a = 3;", "b = 3;"));
}

#[test]
fn replacing_a_partial_tuple_preserves_consuming_obligations() {
    for (first, next, consume, code) in [
        (
            "spawn(|| 1)",
            "spawn(|| 3)",
            "let _ = join(move pair.0);",
            "C014",
        ),
        (
            "try_claim(&a).unwrap()",
            "try_claim(&b).unwrap()",
            "publish(move pair.0);",
            "C015",
        ),
    ] {
        let source = |cleanup: &str| {
            format!(
                "import /unwrap;
                fn main() -> void {{
                    let a = shared(1);
                    let b = shared(2);
                    let @pair = ({first}, 2);
                    let old = move pair.1;
                    {cleanup}
                    pair = ({next}, 4);
                    {consume}
                }}"
            )
        };
        let errors = rejects("overwrite_pending.lang", &source(""));
        assert_eq!(errors[0].code.code(), code, "{errors:?}");
        accepts_and_runs("overwrite_consumed.lang", &source(consume));
    }
}

#[test]
fn replacing_a_box_payload_checks_the_old_value_before_the_write() {
    for (first, next, consume, code) in [
        (
            "spawn(|| 1)",
            "spawn(|| 2)",
            "let _ = join(move *x);",
            "C014",
        ),
        (
            "try_claim(&a).unwrap()",
            "try_claim(&b).unwrap()",
            "publish(move *x);",
            "C015",
        ),
    ] {
        let source = |assignment: &str| {
            format!(
                "import /unwrap;
                fn main() -> void {{
                    let a = shared(1);
                    let b = shared(2);
                    let @x = boxed({first});
                    {assignment}
                    {consume}
                }}"
            )
        };
        for assignment in [
            format!("*x = {next};"),
            format!("let p = &mut *x; *p = {next};"),
        ] {
            let errors = rejects("replace_box_payload.lang", &source(&assignment));
            assert_eq!(errors[0].code.code(), code, "{assignment}: {errors:?}");
        }
        accepts_and_runs(
            "refill_box_payload.lang",
            &source(&format!("{consume} *x = {next};")),
        );
    }
    let source = "import /fmt/raw as out; fn main() -> void { let @x = boxed(0); *x = 1; *x = 2; out::write_i64(*x); }";
    assert_eq!(accepts_and_runs("replace_twice.lang", source), b"2");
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
            "import /fmt/raw as out;
    fn main() -> void {
        let @b = boxed(1); drop *b; *b = 5; out::write_i64(*b);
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
            "import /fmt/raw as out;
        fn main() -> void {{
            let @x = 1; let @i = 0; while (i < 1) {{
                i += 1; match (&mut x) {{ _ => {{ {exit} }} }}
            }}
            x = 4; out::write_i64(x);
        }}"
        );
        assert_eq!(accepts_and_runs("match_loop_exit.lang", &program), b"4");
    }
    assert_eq!(
        accepts_and_runs(
            "match_return.lang",
            "import /fmt/raw as out;
    fn f() -> i64 {
        let @x = 4; match (&mut x) { _ => { return 5; } }
    } fn main() -> void { out::write_i64(f()); }"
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
    let prefix = "import /fmt/raw as out;
        fn child(r: &mut i64) -> &mut i64 { &mut *r }
        fn main() -> void { let @x = 1; let parent = &mut x;
        let result = child(&mut *parent); drop parent;";
    rejects(
        "live_grandchild.lang",
        &format!("{prefix} out::write_i64(x); drop result; }}"),
    );
    assert_eq!(
        accepts_and_runs(
            "end_grandchild.lang",
            &format!("{prefix} *result = 4; drop result; out::write_i64(x); }}")
        ),
        b"4"
    );
}

const BOX_OWNER: &str = "struct S { a: Box<i64>; b: Box<i64>; }";

#[test]
fn payload_loans_follow_field_moves_across_scope_cleanup() {
    for (open, close) in [("", ""), ("{", "}")] {
        let source = format!(
            "import /fmt/raw as out;
            {BOX_OWNER} fn main() -> void {{
            let @s = S {{ a: boxed(1), b: boxed(2) }}; {open}
            let r = &*s.a; let x = move s.a; out::write_i64(*r); {close}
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
            "import /fmt/raw as out;
            {BOX_OWNER} struct W {{ owner: S; }}
            fn main() -> void {{ let @s = S {{ a: boxed(7), b: boxed(2) }};
            let r = &*s.a; let value = {aggregate}; out::write_i64(*r); drop r; drop value; }}"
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
            "import /fmt/raw as out;
    fn main() -> void {
        let @b = boxed(7); let r = &*b; let @a: Array<Box<i64>> = [boxed(0)];
        a[0] = move b; out::write_i64(*r); drop r; drop a;
    }"
        ),
        b"7"
    );
}

#[test]
fn remove_preserves_holes_in_earlier_elements() {
    let prefix = "import /fmt/raw as out;
        struct R { x: i64; xs: [i64; 2]; }
        fn main() -> void { let @a: Array<R> =
        [R { x: 1, xs: [1, 2] }, R { x: 2, xs: [3, 4] }];
        let h = move a[0].x;";
    assert_eq!(
        accepts_and_runs(
            "remove_after_hole.lang",
            &format!(
                "{prefix}
        let r = remove(&mut a, 1); out::write_i64(r.x); drop h; drop a; }}"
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
        let r = remove(&mut a, 1); out::write_i64(a[0].x); drop r; }}"
        ),
    );
}

#[test]
fn split_result_reference_fields_resolve_through_the_parent_loan() {
    assert_eq!(
        accepts_and_runs(
            "fix2_n1_tuple_ref.lang",
            r#"import /fmt/raw as out;
fn main() -> void {
    let @a: Array<i64> = [1, 2, 3];
    let pair = split_at(&mut a[..], 2);
    out::write_i64(pair.0[1]);
}
"#,
        ),
        b"2"
    );
    // The lowering for a dereferenced struct field is provided by the lowering
    // owner; transfer must at least accept the resolved field path.
    accepts(
        "fix2_n1_deref_field_array_index.lang",
        r#"import /fmt/raw as out;
struct H { r: &mut Array<i64>; }
fn main() -> void {
    let @a: Array<i64> = [10, 20, 30];
    let @h = H { r: &mut a };
    let x: i64 = h.r[0];
    out::write_i64(x);
    out::write_bytes("\n");
}
"#,
    );
}

#[test]
fn shared_reference_does_not_grant_move_drop_write_or_exclusive_child() {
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
        r#"import /fmt/raw as out;
fn f(r: &i64) -> void { *r = 5; }
fn main() -> void {
    let @x: i64 = 1;
    f(&x);
    out::write_i64(x);
}
"#,
    );
    rejects(
        "fix2_n2_gen_excl_through_shared.lang",
        r#"import /fmt/raw as out;
gen c(n: i64) -> i64 { let @i: i64 = 0; while (i < n) { yield i; i += 1; } }
fn main() -> void {
    let @g = c(2);
    let f = &g;
    for (v in &mut *f) { out::write_i64(v); }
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
fn local_subslice_holes_use_absolute_referent_indices() {
    rejects(
        "fix2_n3_local_slice_off.lang",
        r#"import /fmt/raw as out;
  fn main() -> void {
  let @a: Array<i64> = [10,20,30,40];
  let s = &mut a[1..3];
  drop s[0];
  drop s;
  out::write_i64(a[1]);
  drop a;
}
"#,
    );
    rejects(
        "fix2_n3_local_slice_off_move.lang",
        r#"import /fmt/raw as out;
  fn main() -> void {
  let @a: Array<i64> = [10,20,30,40];
  let s = &mut a[1..3];
  let h = move s[0];
  drop s;
  out::write_i64(a[1]);
  drop h;
  drop a;
}
"#,
    );
}

#[test]
fn nested_hole_indices_are_compared_at_the_view_level() {
    rejects(
        "fix2_n4_nested_inside_view.lang",
        r#"import /fmt/raw as out;
  fn main() -> void {
  let @a: Array<[i64;2]> = [[1,2],[3,4]];
  let h = move a[1][0];
  let s = &a[1..2];
  out::write_i64(s[0][0]);
  drop s;
  drop h; drop a;
}
"#,
    );
    assert_eq!(
        accepts_and_runs(
            "fix2_n4_nested_outside_view.lang",
            r#"import /fmt/raw as out;
  fn main() -> void {
  let @a: Array<[i64;2]> = [[1,2],[3,4]];
  let h = move a[1][0];
  let s = &a[0..1];
  out::write_i64(s[0][0]);
  drop s;
  drop h; drop a;
}
"#,
        ),
        b"1"
    );
}

#[test]
fn recombined_slices_keep_both_half_holes() {
    rejects(
        "fix2_n5_recombine_right_hole.lang",
        r#"import /fmt/raw as out;
  fn main() -> void {
  let @a: Array<u8> = [10,20,30,40];
  let (l, r) = split_at(&mut a[..], 1);
  let h = move r[0];
  let j = recombine_slices(move l, move r);
  match (move j) {
    Result::Ok(@v) => { out::write_i64(v[1] as i64); },
    Result::Err(_e) => { },
  }
  drop h; drop a;
}
"#,
    );
    rejects(
        "fix2_n5_recombine_left_hole.lang",
        r#"import /fmt/raw as out;
  fn main() -> void {
  let @a: Array<u8> = [10,20,30,40];
  let (l, r) = split_at(&mut a[..], 2);
  let h = move l[0];
  let j = recombine_slices(move l, move r);
  match (move j) {
    Result::Ok(@v) => { out::write_i64(v[0] as i64); },
    Result::Err(_e) => { },
  }
  drop h; drop a;
}
"#,
    );
}

#[test]
fn write_through_a_moved_box_handle_is_rejected() {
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
fn returned_field_borrow_blocks_moving_the_lender() {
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
fn call_returned_aggregate_keeps_untouched_siblings() {
    assert_eq!(
        accepts_and_runs(
            "fix2_n20_partial_call_result.lang",
            r#"import /fmt/raw as out;
struct I { a: i64; b: i64; }
fn id<T>(x: T) -> T { move x }
fn main() -> void {
    let @o = id(I { a: 1, b: 2 });
    drop o.a;
    out::write_i64(o.b);
    out::write_bytes("\n");
}
"#,
        ),
        b"2\n"
    );
}

#[test]
fn nested_inline_array_element_assignment_is_accepted() {
    assert_eq!(
        accepts_and_runs(
            "fix2_n21_nested_inline_assign.lang",
            r#"import /fmt/raw as out;
fn main() -> void {
    let @a: [[i64; 2]; 2] = [[1, 2], [3, 4]];
    a[0][1] = 9;
    out::write_i64(a[0][1]);
}
"#,
        ),
        b"9"
    );
}

#[test]
fn length_only_read_of_a_holey_array_is_accepted() {
    assert_eq!(
        accepts_and_runs(
            "fix2_n22_hole_len.lang",
            r#"import /fmt/raw as out;
fn main() -> void {
    let @a: Array<i64> = [1, 2, 3];
    let x = move a[1];
    out::write_i64(len(&a[..]) as i64);
    drop x;
}
"#,
        ),
        b"3"
    );
}

#[test]
fn a_length_wrapper_must_not_read_or_expose_a_missing_element() {
    let source = r#"
        fn size(xs: &[i64]) -> usize { len(xs) }
        fn count(xs: &[i64]) -> usize { size(xs) }
        fn main() -> void {
            let @a = [1, 2, 3];
            let x = move a[1];
            if (count(&a[..]) != 3) { abort(); }
            drop x;
        }
    "#;
    accepts_and_runs("hole_length.lang", source);
    accepts_and_runs(
        "hole_reborrow.lang",
        &source.replace("size(xs)", "size(&*xs)"),
    );
    let by_array = source
        .replace(
            "fn count(xs: &[i64]) -> usize { size(xs) }",
            "fn count(xs: &Array<i64>) -> usize { size(&(*xs)[..]) }",
        )
        .replace("count(&a[..])", "count(&a)");
    accepts_and_runs("hole_array.lang", &by_array);
    rejects(
        "hole_after_length.lang",
        &source.replace("drop x;", "drop x; let _ = a[1];"),
    );
    for read in [
        "let _ = xs[1]; len(xs)",
        "let alias = xs; let _ = alias[1]; len(xs)",
        "let _ = &xs[1]; len(xs)",
    ] {
        let errors = rejects("hole_read.lang", &source.replace("len(xs)", read));
        assert_eq!(errors[0].code.code(), "C007");
    }
}

#[test]
fn componentwise_initialization_allows_the_guarded_field_move() {
    assert_eq!(
        accepts_and_runs(
            "fix2_n25_component_init.lang",
            r#"import /fmt/raw as out;
struct R { a: Box<i64>; b: Box<i64>; }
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
    out::write_i64(0);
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
        r#"import /fmt/raw as out;
fn main() -> void {
    let @a: Array<i64> = [1,2,3];
    let i = 1 + 0;
    let x = move a[i];
    drop x;
    let y = move a[1];
    out::write_i64(y);
    drop a;
}"#,
    );
}

#[test]
fn constant_element_hole_blocks_an_overlapping_dynamic_read() {
    rejects(
        "constant_element_hole_blocks_an_overlapping_dynamic_read.lang",
        r#"import /fmt/raw as out;
fn main() -> void {
    let @a: Array<i64> = [1,2,3];
    let x = move a[1];
    drop x;
    let j = 1 + 0;
    out::write_i64(a[j]);
    drop a;
}"#,
    );
}

#[test]
fn repairing_a_vacant_element_on_the_error_path_allows_push() {
    let output = accepts_and_runs(
        "repairing_a_vacant_element_on_the_error_path_allows_push.lang",
        r#"import /fmt/raw as out;
enum E { Bad }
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
    out::write_i64(len(&a[..]) as i64);
    drop a;
}"#,
    );
    assert_eq!(output, b"4");
}

#[test]
fn exclusive_payload_reference_can_restore_a_moved_box_value() {
    let output = accepts_and_runs(
        "exclusive_payload_reference_can_restore_a_moved_box_value.lang",
        r#"import /fmt/raw as out;
fn main() -> void {
    let @b = boxed(1);
    let r = &mut *b;
    let x = move *r;
    *r = 9;
    out::write_i64(*r + x);
}"#,
    );
    assert_eq!(output, b"10");
}

#[test]
fn a_bound_slice_of_a_partially_moved_array_supports_len() {
    let output = accepts_and_runs(
        "a_bound_slice_of_a_partially_moved_array_supports_len.lang",
        r#"import /fmt/raw as out;
fn main() -> void {
    let @a: Array<i64> = [1,2,3];
    let x = move a[1];
    drop x;
    let r = &a[..];
    out::write_i64(len(r) as i64);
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
        &format!("import /fmt/raw as out; {helpers} fn main() -> void {{ {caller} out::write_i64(s.b); drop r; }}"),
    );
    assert_eq!(
        accepts_and_runs(
            "released_shared.lang",
            &format!(
                "import /fmt/raw as out; {helpers} fn main() -> void {{ {caller} out::write_i64(*r); drop r; out::write_i64(s.b); }}"
            )
        ),
        b"12"
    );
}

#[test]
fn shared_call_restores_indexed_write() {
    assert_eq!(accepts_and_runs("shared_call_write.lang", "import /fmt/raw as out; fn noop(x: &Array<i64>) -> void {} fn main() -> void { let @a: Array<i64> = [1]; noop(&a); a[0] = 9; out::write_i64(a[0]); }"), b"9");
}

#[path = "support/native.rs"]
mod native;

#[test]
fn suspended_element_can_be_replaced_after_its_yield_is_dropped() {
    let generator =
        "gen scratch() -> &mut i64 { let @s: [i64; 1] = [1]; let r = &mut s; yield &mut (*r)[0]; drop r; }";
    let wrap =
        "fn wrap<T>(x: T) -> Array<T> { let @a = array::<T>(); push(&mut a, move x); move a }";
    let prefix = format!("import /fmt/raw as out; {generator} {wrap} fn main() -> void {{ let @a = wrap(scratch()); let x = next(&mut a[0]);");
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
    let replace = format!("{prefix} drop x; a[0] = scratch(); let y = next(&mut a[0]);");
    let read = format!("{replace} match (move y) {{ Option::Some(v) => {{ out::write_i64(*v); }}, Option::None => {{ abort(); }}, }} }}");
    native::expect(
        &accepts("replace_element.lang", &read),
        &[false, true],
        0,
        b"1",
    );

    let conflicting = format!("{replace} match (move y) {{ Option::Some(v) => {{ let r = move v; let s = move v; }}, Option::None => {{}}, }} }}");
    rejects("replace_element_conflict.lang", &conflicting);
}

#[test]
fn counted_generator_releases_parameters_only_on_completion() {
    let prefix = "import /fmt/raw as out; gen each(xs: &mut [i64; 3]) -> i64 { let @i: usize = 0; while (i < 3) { yield (*xs)[i]; i += 1; } } fn main() -> void { let @xs: [i64; 3] = [1, 2, 3]; let @g = each(&mut xs);";
    let resume = "{ let x = next(&mut g); drop x; }";
    let suffix = "out::write_i64(xs[0]); drop g; }";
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
    assert_eq!(accepts_and_runs("inline_array_hole.lang", "import /fmt/raw as out; fn main() -> void { let @a: [i64; 2] = [1, 2]; let x = move a[0]; drop x; out::write_i64(len(&a[..]) as i64); }"), b"2");
}

#[test]
fn clearing_closures_releases_captured_loans() {
    assert_eq!(accepts_and_runs("clear_closures.lang", "import /fmt/raw as out; fn main() -> void { let @x: i64 = 1; let @a = array::<fn() -> i64>(); push(&mut a, || with (r = &mut x) { *r }); clear(&mut a); out::write_i64(x); drop a; }"), b"1");
}
