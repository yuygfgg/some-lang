//! Regression coverage for the remaining audit2 analysis false rejections.
//!
//! Each accepted program below was rejected by `check` but is valid under the
//! documented owner-handle, external-loan, and returned-reborrow rules; the
//! concrete runtime accepts and executes it. Invalid moved/dropped-storage
//! programs still fail capability analysis, and the matrix-owner moves that the
//! runtime itself rejects stay conservative.

#[path = "support/program.rs"]
pub mod program;

use program::{compile, run as accepts_and_runs};
use some_lang::analysis::AnalysisLimits;
use some_lang::driver::check_main;

fn rejects(name: &str, source: &str) {
    let program = compile(name, source);
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err(&format!("expected `{name}` to be rejected"));
    program::assert_capability(name, &diagnostics);
}

#[test]
fn indexed_writes_require_a_present_array_handle() {
    for source in [
        "let @a: Array<i64>; a[0] = 7;",
        "let @a: Array<i64> = [1]; let b = move a; let @i: usize = 0; a[i] = 7; drop b;",
        "let @a: Array<Array<i64>> = [[1]]; let b = move a; a[0] = [7]; drop b;",
    ] {
        rejects(
            "vacant_array.lang",
            &format!("fn main() -> void {{ {source} }}"),
        );
    }
    assert_eq!(
        accepts_and_runs(
            "restore_member.lang",
            "import /fmt/raw as out;
    fn main() -> void {
        let @a: Array<i64> = [1, 2]; let x = move a[0]; a[0] = 7; out::write_i64(a[0]); }"
        ),
        b"7"
    );
}

#[test]
fn split_results_from_a_helper_keep_the_owner_alive() {
    let program = |cleanup| {
        format!(
            "
        import /fmt/raw as out;
        fn cut(s: &mut [i64]) -> (&mut [i64], &mut [i64]) {{ split_at(s, 1) }}
        fn main() -> void {{
            let @a: Array<i64> = [1, 2]; let (l, r) = cut(&mut a[..]); {cleanup}
        }}"
        )
    };
    rejects(
        "drop_split_owner.lang",
        &program("drop l; let _ = move a; out::write_i64(r[0]);"),
    );
    accepts_and_runs("end_split_views.lang", &program("drop l; drop r; drop a;"));
}

#[test]
fn dropping_a_selected_row_through_an_aggregate_loses_coverage() {
    for discard in [
        "let selected = take_row(&mut tail); drop selected;",
        "match (take_row(&mut tail)) { Option::Some(row) => { drop row; }, Option::None => {} }",
        "let selected = (7, take_row(&mut tail)); drop selected;",
        "let selected = take_row(&mut tail); let f = || with (r = move selected) { 0 }; drop f;",
        "let selected = take_row(&mut tail); discard(move selected);",
    ] {
        rejects(
            "dropped_row.lang",
            &format!(
                "
            fn discard<T>(x: T) -> void {{ drop x; }}
            fn merge(a: RowView<i64>, b: RowView<i64>) -> RowView<i64> {{
                recombine_rows(move a, move b)
            }}
            fn main() -> void {{
                let @m: Matrix<i64> = matrix_from_values(3, 1, [1, 2, 3]);
                let v = matrix_rows(&mut m);
                let (@head, @tail) = split_rows(move v, 0);
                {discard}
                let merged = merge(move head, move tail); drop merged;
            }}"
            ),
        );
    }
}

#[test]
fn dropping_the_yielded_borrow_allows_frame_array_growth() {
    let program = |operations| {
        format!(
            "
        import /fmt/raw as out;
        gen frame() -> &mut i64 {{ let @a = [7]; yield &mut a[0]; }}
        fn main() -> void {{
            let @a = [frame(), frame()]; let item = next(&mut a[0]);
            {operations} out::write_i64(7);
        }}"
        )
    };
    assert_eq!(
        accepts_and_runs(
            "unpinned_frame.lang",
            &program("drop item; push(&mut a, frame());"),
        ),
        b"7"
    );
    rejects(
        "held_frame_item.lang",
        &program("push(&mut a, frame()); drop item;"),
    );
    rejects("saved_frame_reference.lang", "
        gen frame() -> i64 {
            let @a: [i64; 1] = [7]; let r = &mut a[0]; yield *r; *r += 1; yield *r;
        }
        fn main() -> void {
            let @a = [frame(), frame()]; let item = next(&mut a[0]); drop item; push(&mut a, frame());
        }");
}

#[test]
fn closures_keep_their_environment_when_boxed_and_unboxed() {
    assert_eq!(
        accepts_and_runs(
            "boxed_closure.lang",
            "import /fmt/raw as out;
    fn main() -> void {
        let n = 5; let b = boxed(|| with (m = n) { m + 1 });
        out::write_i64((*b)()); let f = unbox(move b); out::write_i64(f());
    }"
        ),
        b"66"
    );
    assert_eq!(
        accepts_and_runs(
            "returned_boxed_closure.lang",
            "
        import /fmt/raw as out;
        fn make() -> Box<fn() -> i64> { let n = 5; boxed(|| n + 1) }
        fn main() -> void { let b = make(); out::write_i64((*b)()); }
    "
        ),
        b"6"
    );
}

#[test]
fn growing_an_array_preserves_destructor_receivers() {
    assert_eq!(
        accepts_and_runs(
            "push_destructible.lang",
            "
        import /fmt/raw as out;
        struct E { n: i64; }
        drop(e: &mut E) { out::write_i64((*e).n); }
        fn main() -> void {
            let @a: Array<E> = [E { n: 1 }];
            push(&mut a, E { n: 2 }); drop a;
        }"
        ),
        b"12"
    );
}

#[test]
fn boolean_values_follow_writes_and_calls() {
    let program = |value: &str, call: &str| {
        format!(
            "import /fmt/raw as out;
         fn id<T>(x: T) -> T {{ move x }}
         fn set(p: &mut bool) -> void {{ *p = {value}; }}
         fn main() -> void {{
             let @x: i64; let @b = true;
             {{ let r = &mut b; {call} }}
             b = id(b);
             if (b) {{ x = 7; }}
             out::write_i64(x);
         }}"
        )
    };
    for write in ["*r = false;", "set(&mut *r);"] {
        rejects("false_after_write.lang", &program("false", write));
    }
    assert_eq!(
        accepts_and_runs("true_after_write.lang", &program("true", "*r = true;")),
        b"7"
    );

    let loop_and_copy = "import /fmt/raw as out;
    fn f(@b: bool) -> void {
        let @i = 0; while (i < 2) { i += 1; }
        let @x: i64; b = b; if (b) { x = 9; b = false; } out::write_i64(x);
    } fn main() -> void { f(true); }";
    assert_eq!(accepts_and_runs("loop_and_copy.lang", loop_and_copy), b"9");
}

#[test]
fn enum_tag_changes_through_an_alias() {
    rejects(
        "changed_tag.lang",
        "import /fmt/raw as out;
        enum E { A, B }
        fn main() -> void {
            let @x: i64; let @e = E::A;
            { let r = &mut e; *r = E::B; }
            match (e) { E::A => { x = 1; }, E::B => {}, }
            out::write_i64(x);
        }",
    );
}

#[test]
fn copied_record_capture_keeps_its_lender_until_drop() {
    let program = |operations| {
        format!(
            "import /fmt/raw as out;
        struct S {{ r: &i64; }}
        fn main() -> void {{
            let @x = 1; let s = S {{ r: &x }};
            let f = || *s.r; drop s; {operations}
        }}"
        )
    };
    assert_eq!(
        accepts_and_runs(
            "capture_drop.lang",
            &program("out::write_i64(f()); drop f; x = 2; out::write_i64(x);")
        ),
        b"12"
    );
    rejects("capture_live.lang", &program("x = 2; out::write_i64(f());"));
}

#[test]
fn nested_capture_preserves_both_reference_targets() {
    let program = |operation| {
        format!(
            "
        import /fmt/raw as out;
        struct Pair {{ left: &i64; right: &i64; }}
        struct Wrapper {{ pair: Pair; }}
        fn main() -> void {{
            let @x = 2; let @y = 5;
            let s = Wrapper {{ pair: Pair {{ left: &x, right: &y }} }};
            let f = || s.pair.right; drop s;
            let selected = f(); drop f;
            {operation}
            out::write_i64(*selected);
        }}"
        )
    };
    assert_eq!(accepts_and_runs("sibling.lang", &program("x = 3;")), b"5");
    rejects("target.lang", &program("y = 3;"));
    let erased = |operation| {
        program(operation).replace(
            "let f =",
            "let n = 0; let other = || n; drop other; let f: fn() -> &i64 =",
        )
    };
    assert_eq!(
        accepts_and_runs("erased_sibling.lang", &erased("x = 3;")),
        b"5"
    );
    rejects("erased_target.lang", &erased("y = 3;"));
}

#[test]
fn unused_bindings_end_their_loans_at_scope_exit() {
    for scope in [
        "{ let r = &mut x; }",
        "if (true) { let r = &x; }",
        "while (true) { let r = &mut x; break; }",
        "match (true) { true => { let r = &x; }, false => {}, }",
    ] {
        let source = format!("import /fmt/raw as out; fn main() -> void {{ let @x = 1; {scope} x = 2; out::write_i64(x); }}");
        assert_eq!(
            accepts_and_runs("unused_borrow.lang", &source),
            b"2",
            "{scope}"
        );
    }
}

#[test]
fn interleaved_sibling_frames_from_one_body_are_distinct() {
    accepts_and_runs(
        "false_rejects_interleaved_sibling_frames.lang",
        r#"gen each_mut(xs: &mut [i64; 3]) -> &mut i64 { let @i: usize = 0; while (i < 3) { yield &mut (*xs)[i]; i += 1; } }
fn main() -> void {
    let @xs: [i64; 3] = [1, 2, 3];
    let @ys: [i64; 3] = [4, 5, 6];
    let @g = each_mut(&mut xs);
    let @h = each_mut(&mut ys);
    let a = next(&mut g);
    drop a;
    let b = next(&mut h);
    drop b;
    let c = next(&mut g);
    drop c;
    drop h;
    drop g;
}
"#,
    );
}

#[test]
fn frames_in_owned_arrays_resume_twice_and_push_siblings() {
    assert_eq!(
        accepts_and_runs(
            "false_rejects_array_resume_twice.lang",
            r#"import /fmt/raw as out;
import /unwrap;
gen counter(n: i64) -> i64 { let @i: i64 = 0; while (i < n) { yield i; i += 1; } }
fn wrap<T>(x: T) -> Array<T> { let @a = array::<T>(); push(&mut a, move x); move a }
fn main() -> void {
    let @a = wrap(counter(2));
    out::write_i64(next(&mut a[0]).unwrap_or(-1));
    out::write_i64(next(&mut a[0]).unwrap_or(-1));
    drop a;
}
"#,
        ),
        b"01"
    );
    assert_eq!(
        accepts_and_runs(
            "false_rejects_array_push_after_resume.lang",
            r#"import /fmt/raw as out;
gen each_mut(xs: &mut [i64; 3]) -> &mut i64 { let @i: usize = 0; while (i < 3) { yield &mut (*xs)[i]; i += 1; } }
fn wrap<T>(x: T) -> Array<T> { let @a = array::<T>(); push(&mut a, move x); move a }
fn main() -> void {
    let @xs: [i64; 3] = [1, 2, 3];
    let @ys: [i64; 3] = [4, 5, 6];
    let @a = wrap(each_mut(&mut xs));
    let x = next(&mut a[0]);
    drop x;
    push(&mut a, each_mut(&mut ys));
    drop a;
    out::write_i64(1);
}
"#,
        ),
        b"1"
    );
    assert_eq!(
        accepts_and_runs(
            "false_rejects_array_two_elements.lang",
            r#"import /fmt/raw as out;
gen each_mut(xs: &mut [i64; 3]) -> &mut i64 { let @i: usize = 0; while (i < 3) { yield &mut (*xs)[i]; i += 1; } }
fn wrap<T>(x: T) -> Array<T> { let @a = array::<T>(); push(&mut a, move x); move a }
fn main() -> void {
    let @xs: [i64; 3] = [1, 2, 3];
    let @ys: [i64; 3] = [4, 5, 6];
    let @a = wrap(each_mut(&mut xs));
    push(&mut a, each_mut(&mut ys));
    let x = next(&mut a[0]);
    match (move x) { Option::Some(v) => { out::write_i64(*v); }, Option::None => { out::write_i64(-1); } }
    let y = next(&mut a[1]);
    match (move y) { Option::Some(v) => { out::write_i64(*v); }, Option::None => { out::write_i64(-1); } }
    drop a;
}
"#,
        ),
        b"14"
    );
}

#[test]
fn external_live_items_allow_unbox_box_and_forward_moves() {
    assert_eq!(
        accepts_and_runs(
            "false_rejects_unbox_external_live_item.lang",
            r#"import /fmt/raw as out;
gen each_mut(xs: &mut [i64; 3]) -> &mut i64 { let @i: usize = 0; while (i < 3) { yield &mut (*xs)[i]; i += 1; } }
fn main() -> void {
    let @xs: [i64; 3] = [1, 2, 3];
    let @b = boxed(each_mut(&mut xs));
    let a = next(&mut *b);
    let d = unbox(move b);
    match (move a) { Option::Some(v) => { out::write_i64(*v); }, Option::None => { out::write_i64(-1); } }
    drop d;
    out::write_i64(4);
}
"#,
        ),
        b"14"
    );
    assert_eq!(
        accepts_and_runs(
            "false_rejects_box_external_live_item.lang",
            r#"import /fmt/raw as out;
gen each_mut(xs: &mut [i64; 3]) -> &mut i64 { let @i: usize = 0; while (i < 3) { yield &mut (*xs)[i]; i += 1; } }
fn main() -> void {
    let @xs: [i64; 3] = [1, 2, 3];
    let @g = each_mut(&mut xs);
    let a = next(&mut g);
    let b = boxed(move g);
    match (move a) { Option::Some(v) => { out::write_i64(*v); }, Option::None => { out::write_i64(-1); } }
    drop b;
    out::write_i64(4);
}
"#,
        ),
        b"14"
    );
    assert_eq!(
        accepts_and_runs(
            "false_rejects_forward_external_live_item.lang",
            r#"import /fmt/raw as out;
gen each_mut(xs: &mut [i64; 3]) -> &mut i64 { let @i: usize = 0; while (i < 3) { yield &mut (*xs)[i]; i += 1; } }
fn fwd<T>(g: T) -> T { move g }
fn main() -> void {
    let @xs: [i64; 3] = [1, 2, 3];
    let @g = each_mut(&mut xs);
    let a = next(&mut g);
    let @h = fwd(move g);
    match (move a) { Option::Some(v) => { out::write_i64(*v); }, Option::None => { out::write_i64(-1); } }
    drop h;
}
"#,
        ),
        b"1"
    );
}

#[test]
fn owner_handle_moves_keep_element_loans_valid() {
    assert_eq!(
        accepts_and_runs(
            "false_rejects_array_handle_move_element_loan.lang",
            r#"import /fmt/raw as out;
fn main() -> void {
    let @a: Array<i64> = [1, 2, 3];
    let r = &mut a[0];
    let b = move a;
    *r = 9;
    drop r;
    out::write_i64(b[0]);
    drop b;
}
"#,
        ),
        b"9"
    );
    assert_eq!(
        accepts_and_runs(
            "false_rejects_move_array_handle_element_loan.lang",
            r#"import /fmt/raw as out;
fn main() -> void {
    let @a: Array<i64> = [1, 2, 3];
    let r = &mut a[1];
    let b = move a;
    *r = 9;
    drop r;
    out::write_i64(b[1]);
    drop b;
}
"#,
        ),
        b"9"
    );
}

#[test]
fn returned_reborrow_pairs_rebase_to_the_surviving_owner() {
    assert_eq!(
        accepts_and_runs(
            "false_rejects_return_reborrow_param_pair.lang",
            r#"import /fmt/raw as out;
fn f(r: &mut i64) -> (&mut i64, i64) { (&mut *r, 0) }
fn main() -> void {
    let @x: i64 = 1;
    let r = &mut x;
    let (c, n) = f(move r);
    *c = 2;
    drop c;
    out::write_i64(n);
    x = 3;
    out::write_i64(x);
}
"#,
        ),
        b"03"
    );
}

#[test]
fn moved_and_double_dropped_storage_stays_rejected() {
    rejects(
        "false_rejects_double_drop_local.lang",
        "fn main() -> void { let b = boxed(1); drop b; drop b; }\n",
    );
    rejects(
        "false_rejects_double_drop_field.lang",
        "struct R { a: Box<i64>; b: Box<i64>; }\n\
         fn main() -> void { let @r = R { a: boxed(1), b: boxed(2) }; drop r.a; drop r.a; }\n",
    );
    rejects(
        "false_rejects_conditional_drop_then_drop.lang",
        "struct R { a: Box<i64>; b: Box<i64>; }\n\
         fn main() -> void {\n\
             let @r = R { a: boxed(1), b: boxed(2) };\n\
             let c: bool = true;\n\
             if (c) { drop r.a; }\n\
             drop r.a;\n\
         }\n",
    );
    rejects(
        "false_rejects_drop_after_move.lang",
        "fn main() -> void { let b = boxed(1); let c = move b; drop b; drop c; }\n",
    );
    // Moving `a[0]` leaves that element vacant. Removing a later index does
    // not repair the hole, so the following read is a genuine use-after-move
    // and the concrete runtime rejects it as well.
    rejects(
        "false_rejects_hole_remove_lower_safe.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let v = move a[0];\n\
             let w = remove(&mut a, 2);\n\
             out::write_i64(v + w);\n\
             out::write_i64(a[0]);\n\
             drop a;\n\
         }\n",
    );
}

#[test]
fn valid_vacant_drop_noops_remain_accepted() {
    assert_eq!(
        accepts_and_runs(
            "false_rejects_vacant_local_drop_only.lang",
            "import /fmt/raw as out; fn main() -> void { let @x: i64; drop x; out::write_i64(0); }\n",
        ),
        b"0"
    );
    assert_eq!(
        accepts_and_runs(
            "false_rejects_vacant_struct_partial_drop.lang",
            "import /fmt/raw as out;\n\
             struct R { a: Box<i64>; b: Box<i64>; }\n\
             fn main() -> void { let @r: R; r.a = boxed(1); drop r; out::write_i64(0); }\n",
        ),
        b"0"
    );
}

#[test]
fn matrix_owner_moves_with_live_views_stay_conservative() {
    // These look like owner-handle moves, but the concrete runtime also blocks
    // them because the matrix payload itself must stay put. Keep the static
    // rejection rather than accepting a program that exits 4.
    rejects(
        "false_rejects_matrix_move_owner_while_view.lang",
        "fn main() -> void {\n\
             let @m: Matrix<i64> = matrix_from_values(1, 1, [1]);\n\
             let v = matrix_rows(&mut m);\n\
             let n = move m;\n\
             drop v;\n\
             drop n;\n\
         }\n",
    );
    rejects(
        "false_rejects_struct_matrix_move_while_view.lang",
        "struct S { m: Matrix<i64>; }\n\
         fn main() -> void {\n\
             let @s = S { m: matrix_from_values(1, 1, [1]) };\n\
             let v = matrix_rows(&mut s.m);\n\
             let t = move s;\n\
             drop v;\n\
             drop t;\n\
         }\n",
    );
    rejects(
        "false_rejects_tuple_matrix_move_while_view.lang",
        "fn main() -> void {\n\
             let @t = (matrix_from_values(1, 1, [1]),);\n\
             let v = matrix_rows(&mut t.0);\n\
             let u = move t;\n\
             drop v;\n\
             drop u;\n\
         }\n",
    );
    rejects(
        "false_rejects_array_matrix_move_element_while_view.lang",
        "fn main() -> void {\n\
             let @a: Array<Matrix<i64>> = [matrix_from_values(1, 1, [1])];\n\
             let v = matrix_rows(&mut a[0]);\n\
             let m = move a[0];\n\
             drop v;\n\
             drop m;\n\
             drop a;\n\
         }\n",
    );
}

#[test]
fn immutable_string_storage_survives_control_flow_and_call_joins() {
    assert_eq!(
        accepts_and_runs(
            "literal_exits.lang",
            r#"
            import /fmt/raw as out;
            import /unwrap;
            struct Error { message: &[u8]; }
            fn label() -> &[u8] { "empty" }
            fn choose(text: &[u8]) -> &[u8] {
                if (len(text) == 0) { label() } else { text }
            }
            fn read(text: &[u8]) -> Result<&[u8], Error> {
                if (len(text) > 2) { return Result::Err(Error { message: "long" }); }
                Result::Ok(text)
            }
            fn check(text: &[u8]) -> Result<void, Error> {
                let value = read(text)?;
                if (len(value) == 0) { return Result::Err(Error { message: "missing" }); }
                Result::Ok(())
            }
            fn main() -> void {
                let data: Array<u8> = [65];
                out::write_bytes(choose(&data[..]));
                out::write_bytes(choose(&data[..0]));
                for (s in ["abc", ""]) {
                    out::write_bytes(check(s).unwrap_err().message);
                }
            }
            "#,
        ),
        b"Aemptylongmissing"
    );
    // A literal alternative does not extend the other target's lifetime.
    rejects(
        "local_or_literal.lang",
        r#"import /fmt/raw as out;
        fn choose(n: usize) -> &[u8] {
            let xs: Array<u8> = [65];
            if (n == 0) { "literal" } else { &xs[..] }
        }
        fn main() -> void { out::write_bytes(choose(1)); }"#,
    );
}

#[test]
fn an_unrelated_literal_call_keeps_the_returned_view_valid() {
    assert_eq!(
        accepts_and_runs(
            "literal_holders.lang",
            r#"
            import /fmt/raw as out;
            fn source() -> &[u8] { "ax" }
            fn show(b: &[u8]) -> void { out::write_bytes(b); }
            fn main() -> void {
                let a = source();
                let b = "b";
                show(b);
                out::write_i64(a[0] as i64);
            }
            "#,
        ),
        b"b97"
    );
}
