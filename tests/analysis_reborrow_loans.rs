//! Adversarial loan, holder, reborrow, escape, box, and generator analysis
//! regressions. Invalid programs must be rejected by `check`; valid programs
//! must both check and run normally.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as rejects, run};

fn accepts_and_runs(name: &str, source: &str) {
    run(name, source);
}

const STRUCT_S: &str = "struct S { a: i64; b: i64; }\n";

#[test]
fn a_field_reborrow_follows_every_grant_of_a_joined_parent() {
    let source = r#"
        struct Queue { items: Array<i64>; }
        fn count(q: &Queue) -> usize { len(&(*q).items[..]) }
        fn read(q: &mut Queue) -> usize { count(&*q) }
        fn visit(q: &mut Queue) -> usize { read(q) }
        fn main() -> void {
            let @q = Queue { items: [1, 2] };
            let r = if (len(&q.items[..]) == 2) { &mut q } else { &mut q };
            if (visit(move r) != 2) { abort(); }
        }
    "#;
    accepts_and_runs("joined_parent.lang", source);
    rejects(
        "joined_parent_live_child.lang",
        &source.replace(
            "count(&*q)",
            "let a = &mut (*q).items; let n = count(&*q); drop a; n",
        ),
    );
}

#[test]
fn a_call_with_a_shared_input_preserves_the_other_holders_storage() {
    let source = r#"
        gen sizes(path: &[u8]) -> usize { yield len(path); yield len(path); }
        fn size(path: &[u8]) -> usize { len(path) }
        fn main() -> void {
            let @path: Array<u8> = [97, 98];
            let @cursor = sizes(&path[..]);
            for (n in &mut cursor) {
                if (size(&path[..]) != n) { abort(); }
            }
        }
    "#;
    accepts_and_runs("shared_cursor_input.lang", source);
    rejects(
        "cursor_still_borrows_input.lang",
        &source.replace("if (size", "push(&mut path, 99); if (size"),
    );
}

#[test]
fn repeated_returns_keep_the_original_field_borrow_precise() {
    let helpers = r#"
        struct Word { text: Array<u8>; }
        struct Pair { first: Word; second: Word; }
        fn bytes(w: &Word) -> &[u8] { &(*w).text[..] }
        fn read(w: &Word) -> u8 { let view = bytes(w); view[0] }
    "#;
    let valid = r#"
        fn visit(pair: &Pair) -> void {
            let word = &(*pair).first;
            for (i in 0..4) {
                if (read(word) != 12) { abort(); }
            }
        }
        fn main() -> void {
            let pair = Pair { first: Word { text: [12] }, second: Word { text: [20] } };
            visit(&pair);
        }
    "#;
    accepts_and_runs("repeated_field.lang", &format!("{helpers}{valid}"));
    let invalid = r#"
        fn main() -> void {
            let @pair = Pair { first: Word { text: [12] }, second: Word { text: [20] } };
            let word = &pair.first;
            let view = bytes(word);
            drop word;
            pair.first.text[0] = 5;
            let _ = view[0];
        }
    "#;
    rejects("returned_view.lang", &format!("{helpers}{invalid}"));
}

#[test]
fn recursive_calls_do_not_import_the_callers_local_shared_holders() {
    let source = r#"
import /fmt/raw as out;
fn visit(text: &[u8], n: usize) -> void {
    if (n == 0) { return; }
    let first = &text[0..1];
    visit(text, n - 1);
    out::write_bytes(first);
}
fn main() -> void {
    let @data: Array<u8> = [65, 66];
    visit(&data[..], 3);
    data[0] = 67;
    out::write_bytes(&data[..]);
}"#;
    for argument in ["text", "first"] {
        let source = source.replace("visit(text, n", &format!("visit({argument}, n"));
        assert_eq!(run("recursive_slice.lang", &source), b"AAACB");
    }
    let kept = source.replace(
        "visit(&data[..], 3);",
        "let kept = &data[..]; visit(kept, 3);",
    );
    assert_eq!(run("recursive_slice_last_call.lang", &kept), b"AAACB");
    rejects(
        "recursive_slice_still_borrowed.lang",
        &kept.replace("out::write_bytes(&data[..]);", "out::write_bytes(kept);"),
    );
}

#[test]
fn recursive_locals_are_distinct_from_their_borrowed_ancestors() {
    // The two incoming references can designate two different activations
    // of the same local. Reuse the finite layouts at greater depths.
    let fib = r#"
import /fmt/raw as out;
fn fib(a: &i64, b: &i64, n: usize) -> i64 {
    if (n == 0) { return *a; }
    let next = *a + *b;
    fib(b, &next, n - 1)
}
fn main() -> void { let a = 0; let b = 1; out::write_i64(fib(&a, &b, 10)); }
"#;
    assert_eq!(run("recursive_targets.lang", fib), b"55");

    let visit = r#"
import /fmt/raw as out;
fn visit(text: &[u8], n: usize) -> void {
    if (n == 0) { return; }
    let child: Array<u8> = [65];
    descend(&child[..], n - 1);
    out::write_bytes(text);
}
fn descend(text: &[u8], n: usize) -> void { visit(text, n); }
fn main() -> void { visit("X", 4); }
"#;
    assert_eq!(run("recursive_array.lang", visit), b"AAAX");
}

#[test]
fn a_recursive_call_does_not_extend_the_lifetime_of_its_argument() {
    let source = r#"
import /fmt/raw as out;
fn borrow(x: &i64, n: usize) -> &i64 {
    if (n == 0) { return x; }
    let @next = *x + 1;
    let child = borrow(&next, n - 1);
    out::write_i64(*child);
    x
}
fn main() -> void { let x = 1; out::write_i64(*borrow(&x, 4)); }
"#;
    assert_eq!(run("recursive_return.lang", source), b"54321");
    rejects(
        "recursive_escape.lang",
        &source.replace("\n    x\n", "\n    child\n"),
    );
    let invalid = source.replace(
        "out::write_i64(*child);",
        "next = 0; out::write_i64(*child);",
    );
    let errors = rejects("recursive_overwrite.lang", &invalid);
    assert_eq!(
        errors[0].primary.start as usize,
        invalid.find("next = 0").unwrap()
    );
}

#[test]
fn recursive_reborrow_restores_write_access_at_each_return() {
    let source = r#"
import /fmt/raw as out;
fn step(r: &mut i64, n: i64) -> void {
    if (n > 0) { step(r, n - 1); *r += 1; }
}
fn main() -> void {
    let @x: i64 = 0;
    step(&mut x, 5);
    out::write_i64(x);
}"#;
    assert_eq!(run("recursive_reborrow.lang", source), b"5");
}

#[test]
fn mutually_recursive_calls_restore_the_callers_exclusive_reference() {
    let source = r#"
import /fmt/raw as out;
fn a(r: &mut i64, n: i64) -> void { if (n > 0) { b(r, n - 1); } }
fn b(r: &mut i64, n: i64) -> void { if (n > 0) { a(r, n - 1); } }
fn main() -> void {
    let @x: i64 = 1;
    let r = &mut x;
    a(&mut *r, 5);
    *r += 2;
    out::write_i64(*r);
}"#;
    assert_eq!(run("mutual_reborrow.lang", source), b"3");
}

#[test]
fn parent_access_is_suspended_by_a_live_child_reborrow() {
    for (name, source) in [
        (
            "child_parent_move.lang",
            "fn take<T>(x: &mut T) -> void {
                 let child = &*x;
                 let value = move *x;
                 drop child;
                 *x = move value;
             }
             fn main() -> void {
                 let @x = boxed(1);
                 take(&mut x);
             }",
        ),
        (
            "child_parent_read.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @x: i64 = 1;\n\
                 let r = &mut x;\n\
                 let c = &mut *r;\n\
                 let v = *r;\n\
                 drop c;\n\
                 drop r;\n\
                 out::write_i64(v);\n\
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
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @s = S { a: 1, b: 2 };\n\
                 let r = &mut s.a;\n\
                 let v = move s.a;\n\
                 *r = 8;\n\
                 drop r;\n\
                 drop s;\n\
                 out::write_i64(v);\n\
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
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @t: (i64, i64) = (1, 2);\n\
             let r = &mut t.0;\n\
             let v = move t.0;\n\
             *r = 9;\n\
             drop r;\n\
             out::write_i64(v);\n\
         }\n",
    );

    rejects(
        "nested_move_while_loan.lang",
        "import /fmt/raw as out;\n\
         struct Inner { x: i64; }\n\
         struct Outer { inner: Inner; y: i64; }\n\
         fn main() -> void {\n\
             let @o = Outer { inner: Inner { x: 1 }, y: 2 };\n\
             let r = &mut o.inner.x;\n\
             let v = move o.inner;\n\
             *r = 9;\n\
             drop r;\n\
             out::write_i64(v.x);\n\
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
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let c = || with (v = &x) {\n\
                 out::write_i64(*v);\n\
             };\n\
             drop x;\n\
             drop c;\n\
         }\n",
    );
}

#[test]
fn write_through_a_live_reference_does_not_regrant_parent_access() {
    let source = "import /fmt/raw as out;
    fn main() -> void {
        let @x: i64 = 1;
        let r = &mut x;
        *r = 5;
        out::write_i64(x);
    }";
    assert_eq!(run("last_write.lang", source), b"5");
    rejects(
        "write_then_read.lang",
        &source.replace("out::write_i64(x);", "out::write_i64(x); *r = 6;"),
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
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let b = boxed(5);\n\
             out::write_i64(*b);\n\
             drop b;\n\
         }\n",
    );
    accepts_and_runs(
        "box_deref_write.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @b = boxed(5);\n\
             *b = 7;\n\
             out::write_i64(*b);\n\
             drop b;\n\
         }\n",
    );
    accepts_and_runs(
        "box_reborrow_local.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @b = boxed(1);\n\
             let r = &mut *b;\n\
             *r = 2;\n\
             drop r;\n\
             out::write_i64(unbox(move b));\n\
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
        "import /fmt/raw as out;\n\
         fn f(@n: i64, r: &mut i64) -> void {\n\
             if (n > 0) {\n\
                 f(n - 1, &mut *r);\n\
             }\n\
             *r += 1;\n\
         }\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             f(3, &mut x);\n\
             out::write_i64(x);\n\
         }\n",
    );
    accepts_and_runs(
        "push_after_element_move.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let v = move a[0];\n\
             push(&mut a, 5);\n\
             out::write_i64(v);\n\
         }\n",
    );
    accepts_and_runs(
        "remove_after_element_move.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let v = move a[1];\n\
             let w = remove(&mut a, 0);\n\
             out::write_i64(v + w);\n\
         }\n",
    );
    accepts_and_runs(
        "clear_after_element_move.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let v = move a[1];\n\
             clear(&mut a);\n\
             out::write_i64(v);\n\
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
    let source = "import /fmt/raw as out;
        struct S { r: &mut i64; }
        fn update(s: S) -> void { let old = move *s.r; *s.r = old + 1; }
        fn main() -> void { let @x = 4; update(S { r: &mut x }); out::write_i64(x); }";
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
        r#"import /fmt/raw as out;
struct S { a: i64; b: i64; }
fn f(x: &mut i64, y: &mut i64) -> void { *x += 1; *y += 1; }
fn main() -> void {
    let @s = S { a: 1, b: 2 };
    f(&mut s.a, &mut s.a);
    out::write_i64(s.a);
}"#,
    );
}

#[test]
fn moving_a_frame_preserves_a_yielded_heap_array_element() {
    let source = r#"import /fmt/raw as out;
gen lend() -> &mut i64 {
    let @a: Array<i64> = [7, 8];
    yield &mut a[0];
    yield &mut a[1];
}
fn main() -> void {
    let @g = lend();
    let x = next(&mut g);
    let @h = move g;
    match (move x) {
        Option::Some(r) => { out::write_i64(*r); },
        Option::None => { out::write_i64(-1); },
    }
    out::write_bytes("\n");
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

#[test]
fn a_dynamic_element_survives_frame_movement_but_still_needs_its_owner() {
    let source = "
        gen lend(i: usize) -> &mut i64 {
            let @a: Array<i64> = [7, 8];
            yield &mut a[i];
        }
        fn main() -> void {
            let @g = lend(1);
            let item = next(&mut g);
            let @h = move g;
            match (move item) {
                Option::Some(r) => { if (*r != 8) { abort(); } *r = 9; },
                Option::None => abort(),
            }
        }";
    accepts_and_runs("moved_frame_index.lang", source);
    for conflict in ["drop h;", "let _ = next(&mut h);"] {
        rejects(
            "live_item.lang",
            &source.replace("match (", &format!("{conflict} match (")),
        );
    }
    rejects(
        "inline_element.lang",
        &source.replace("Array<i64>", "[i64; 2]"),
    );
    let handle = source
        .replace("-> &mut i64", "-> &mut Array<i64>")
        .replace("&mut a[i]", "&mut a")
        .replace("*r", "(*r)[1]");
    rejects("inline_handle.lang", &handle);
}
