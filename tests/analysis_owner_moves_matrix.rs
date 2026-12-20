//! Final audit2 analysis residuals.
//!
//! These regressions cover unit variants inside aggregates, recursive `Box`
//! layouts, owner-handle moves whose payload loans remain stable, returned
//! reborrows, and stale matrix coverage. Every rejected program is rejected by
//! `check`; none is accepted and later turned into a runtime `I004`.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as rejects, compile, run as accepts_and_runs};
use some_lang::driver::build_runtime_program;
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine};

fn run_without_check(name: &str, source: &str) -> ExecutionOutcome {
    let program = compile(name, source);
    let main = program.entry_main().expect("main").def_id;
    let body = *program.body_of.get(&main).expect("main body");
    let runtime = build_runtime_program(&program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    machine.execute(body)
}

#[test]
fn unit_variants_inside_aggregates_are_definitely_full() {
    accepts_and_runs(
        "final2_unit_variant_struct_move.lang",
        "struct S { value: Option<i64>; }\n\
         fn main() -> void {\n\
             let @s = S { value: Option::None };\n\
             let r = &s;\n\
             drop r;\n\
             let t = move s;\n\
             drop t;\n\
         }\n",
    );
    assert_eq!(
        accepts_and_runs(
            "final2_unit_variant_array_len.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let values: Array<Option<i64>> = [Option::None, Option::Some(1)];\n\
                 out::write_i64(len(&values[..]) as i64);\n\
             }\n",
        ),
        b"2"
    );
    accepts_and_runs(
        "final2_unit_variant_tuple_move.lang",
        "fn main() -> void {\n\
             let t: (Option<i64>, i64) = (Option::None, 1);\n\
             let u = move t;\n\
             drop u;\n\
         }\n",
    );
    accepts_and_runs(
        "final2_node_unit_none.lang",
        "struct Node { value: i64; next: Option<Box<Node>>; }\n\
         fn main() -> void {\n\
             let leaf = Node { value: 1, next: Option::None };\n\
             let parent = Node { value: 2, next: Option::Some(boxed(move leaf)) };\n\
             drop parent;\n\
         }\n",
    );
}

#[test]
fn recursive_box_layouts_stop_expanding() {
    assert_eq!(
        accepts_and_runs(
            "final2_recursive_box_enum.lang",
            "import /fmt/raw as out;\n\
             enum L { N, C(Box<L>) }\n\
             fn main() -> void {\n\
                 let x: L = L::C(boxed::<L>(L::N));\n\
                 drop x;\n\
                 out::write_i64(0);\n\
             }\n",
        ),
        b"0"
    );
    assert_eq!(
        accepts_and_runs(
            "final2_recursive_box_tree.lang",
            "import /fmt/raw as out;\n\
             enum Expr { Num(i64), Add(Box<Expr>, Box<Expr>) }\n\
             fn main() -> void {\n\
                 let a = Expr::Num(1);\n\
                 let b = Expr::Num(2);\n\
                 let e = Expr::Add(boxed(move a), boxed(move b));\n\
                 drop e;\n\
                 out::write_i64(7);\n\
             }\n",
        ),
        b"7"
    );
}

#[test]
fn owner_handle_moves_keep_stable_payload_loans() {
    assert_eq!(
        accepts_and_runs(
            "final2_array_handle_slice_view.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @a: Array<i64> = [1, 2, 3];\n\
                 let v = &mut a[..];\n\
                 let b = move a;\n\
                 (*v)[0] = 9;\n\
                 drop v;\n\
                 out::write_i64(b[0]);\n\
                 drop b;\n\
             }\n",
        ),
        b"9"
    );
    accepts_and_runs(
        "final2_struct_array_handle_view.lang",
        "import /fmt/raw as out;\n\
         struct S { a: Array<i64>; }\n\
         fn main() -> void {\n\
             let @s = S { a: [1, 2, 3] };\n\
             let v = &mut s.a[..];\n\
             let t = move s;\n\
             (*v)[0] = 9;\n\
             drop v;\n\
             out::write_i64(t.a[0]);\n\
             drop t;\n\
         }\n",
    );
    assert_eq!(
        accepts_and_runs(
            "final2_struct_box_payload_loan.lang",
            "import /fmt/raw as out;\n\
             struct S { b: Box<i64>; }\n\
             fn main() -> void {\n\
                 let @s = S { b: boxed(1) };\n\
                 let r = &mut *s.b;\n\
                 let t = move s;\n\
                 *r = 9;\n\
                 drop r;\n\
                 out::write_i64(*t.b);\n\
                 drop t;\n\
             }\n",
        ),
        b"9"
    );
    accepts_and_runs(
        "final2_array_matrix_handle_view.lang",
        "fn main() -> void {\n\
             let @a: Array<Matrix<i64>> = [matrix_from_values(1, 1, [1])];\n\
             let v = matrix_rows(&mut a[0]);\n\
             let b = move a;\n\
             drop v;\n\
             drop b;\n\
         }\n",
    );
}

#[test]
fn opening_a_box_field_preserves_the_current_access_grant() {
    for access in ["s.x", "(*record).x"] {
        let record = if access == "s.x" {
            ""
        } else {
            "let record = &mut s;"
        };
        let program = |first: &str, second: &str| {
            format!(
                "struct S {{ x: Box<i64>; y: Box<i64>; }}
             fn main() -> void {{
                 let @s = S {{ x: boxed(3), y: boxed(5) }};
                 {record}
                 let old = {first} *{access};
                 let other = &mut *{second};
                 *other = 7;
                 drop other;
                 let _ = *old;
             }}"
            )
        };
        for kind in ["&", "&mut"] {
            rejects("overlapping_box_field.lang", &program(kind, access));
            let sibling = access.replace(".x", ".y");
            accepts_and_runs("separate_box_fields.lang", &program(kind, &sibling));
        }
    }
}

#[test]
fn field_moves_transfer_payload_loans_to_the_new_owner() {
    for (kind, initial, payload, selected) in [
        ("Box<i64>", "boxed(3)", "*s.x", "*moved"),
        ("Array<i64>", "[3, 4]", "s.x[0]", "moved[0]"),
    ] {
        let program = |end: &str| {
            format!(
                r#"struct S {{ x: {kind}; n: i64; }}
fn main() -> void {{
    let @s = S {{ x: {initial}, n: 2 }};
    let loan = &mut {payload};
    let moved = move s.x;
    s.x = {initial};
    {end}
}}"#
            )
        };
        let source = program(&format!(
            r#"*loan = 7;
    drop loan;
    if ({selected} != 7 || {payload} != 3 || s.n != 2) {{ abort(); }}"#
        ));
        accepts_and_runs("field_move.lang", &source);
        for conflict in ["drop moved;", &format!("let _ = {selected};")] {
            let bad = program(&format!("{conflict} *loan = 7;"));
            rejects("moved_payload_still_borrowed.lang", &bad);
            assert!(matches!(
                run_without_check("moved_payload_still_borrowed.lang", &bad),
                ExecutionOutcome::ResourceViolation { .. }
            ));
        }
    }
}

#[test]
fn projecting_to_a_handle_still_pins_its_inline_address() {
    for (kind, initial, read) in [
        ("Box<i64>", "boxed(3)", "**loan"),
        ("Array<i64>", "[3, 4]", "(*loan)[0]"),
    ] {
        let source = format!(
            r#"struct S {{ x: {kind}; }}
fn main() -> void {{
    let @s = S {{ x: {initial} }};
    let parent = &mut s;
    let loan = &(*parent).x;
    drop parent;
    let moved = move s;
    if ({read} != 3) {{ abort(); }}
}}"#
        );
        let indexed = format!(
            r#"struct S {{ x: {kind}; }}
fn main() -> void {{
    let @s: [S; 1] = [S {{ x: {initial} }}];
    let loan = &s[0].x;
    let moved = move s[0].x;
    if ({read} != 3) {{ abort(); }}
}}"#
        );
        for bad in [source, indexed] {
            rejects("borrowed_handle_move.lang", &bad);
            assert!(matches!(
                run_without_check("borrowed_handle_move.lang", &bad),
                ExecutionOutcome::ResourceViolation { .. }
            ));
        }
    }
}

#[test]
fn inline_array_moves_still_respect_live_element_loans() {
    let source = "import /fmt/raw as out;\n\
     fn main() -> void {\n\
         let a: [i64; 2] = [1, 2];\n\
         let r = &a[0];\n\
         let b = move a;\n\
         out::write_i64(*r);\n\
     }\n";
    rejects("final2_inline_array_move_element_loan.lang", source);
    assert!(matches!(
        run_without_check("final2_inline_array_move_element_loan.lang", source),
        ExecutionOutcome::ResourceViolation { .. }
    ));
}

#[test]
fn returned_reborrows_rebase_to_the_surviving_owner() {
    assert_eq!(
        accepts_and_runs(
            "final2_returned_reborrow.lang",
            "import /fmt/raw as out;\n\
             fn f(r: &mut i64) -> &mut i64 { &mut *r }\n\
             fn main() -> void {\n\
                 let @x: i64 = 1;\n\
                 let r = &mut x;\n\
                 let c = f(&mut *r);\n\
                 *c = 2;\n\
                 drop c;\n\
                 drop r;\n\
                 out::write_i64(x);\n\
             }\n",
        ),
        b"2"
    );
    let source = "import /fmt/raw as out;\n\
         fn f(r: &mut i64) -> &mut i64 { &mut *r }\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r = &mut x;\n\
             let c = f(&mut *r);\n\
             *r = 2;\n\
             *c = 3;\n\
             drop c;\n\
             drop r;\n\
             out::write_i64(x);\n\
         }\n";
    rejects("final2_parent_write_with_live_child.lang", source);
    assert!(
        matches!(
            run_without_check("final2_parent_write_with_live_child.lang", source),
            ExecutionOutcome::ResourceViolation { .. }
        ),
        "the concrete runtime must also reject a parent write while the child loan is live"
    );
}

#[test]
fn forwarding_an_array_element_keeps_its_member_and_allocation() {
    let source = r#"
fn relay(r: &mut i64) -> &mut i64 { &mut *r }
fn first(a: &mut Array<i64>) -> &mut i64 { relay(&mut a[0]) }
fn main() -> void {
    let @a: Array<i64> = [2, 3];
    let r = first(&mut a);
    let moved = move a;
    *r += 5;
    let sibling = moved[1];
    drop r;
    if (moved[0] + sibling != 10) { abort(); }
}"#;
    accepts_and_runs("forward_array_member.lang", source);
    for conflict in ["let sibling = moved[0];", "drop moved; let sibling = 3;"] {
        let invalid = source
            .replace("let sibling = moved[1];", conflict)
            .replace("if (moved[0] + sibling != 10) { abort(); }", "");
        rejects("forward_array_conflict.lang", &invalid);
        assert!(matches!(
            run_without_check("forward_array_conflict.lang", &invalid),
            ExecutionOutcome::ResourceViolation { .. }
        ));
    }
    let inline = source.replace("Array<i64>", "[i64; 2]");
    rejects("forward_inline_member.lang", &inline);
}

#[test]
fn dynamic_reborrows_preserve_the_payload_but_not_the_handle_address() {
    let source = r#"
fn relay<T>(p: &mut T) -> &mut T { &mut *p }
fn select(a: &mut Array<i64>, i: usize) -> &mut i64 { relay(&mut a[i]) }
fn main() -> void {
    let @a: Array<i64> = [2, 3];
    let r = select(&mut a, 1);
    let moved = move a;
    *r = 5;
    drop r;
    if (moved[1] != 5) { abort(); }
}"#;
    accepts_and_runs("forward_dynamic_member.lang", source);
    let pinned = source
        .replace("select(&mut a, 1)", "relay(&mut a)")
        .replace("*r = 5", "r[1] = 5");
    rejects("forward_handle.lang", &pinned);
    assert!(matches!(
        run_without_check("forward_handle.lang", &pinned),
        ExecutionOutcome::ResourceViolation { .. }
    ));
}

#[test]
fn forwarding_a_row_does_not_turn_it_into_a_loan_of_a_row_member() {
    let source = r#"
fn relay(row: &mut Array<i64>) -> &mut Array<i64> { &mut *row }
fn first(a: &mut Array<Array<i64>>) -> &mut Array<i64> { &mut a[0] }
fn main() -> void {
    let @a: Array<Array<i64>> = [[1, 2], [3, 4]];
    let row = first(&mut a);
    let moved = move a;
    if (len(&row[..]) != 2) { abort(); }
    drop row;
    drop moved;
}"#;
    for expr in ["first(&mut a)", "relay(&mut a[0])"] {
        let valid = source.replace("first(&mut a)", expr);
        accepts_and_runs("forward_table.lang", &valid);
        let bad = valid.replace("move a;", "move a[0];");
        rejects("forward_row.lang", &bad);
        assert!(matches!(
            run_without_check("forward_row.lang", &bad),
            ExecutionOutcome::ResourceViolation { .. }
        ));
    }
}

#[test]
fn box_payload_holes_and_generic_matrix_unbox_are_statically_rejected() {
    let hole = "import /fmt/raw as out;\n\
     fn main() -> void {\n\
         let @b = boxed([1, 2, 3]);\n\
         let x = move (*b)[0];\n\
         let c = unbox(move b);\n\
         out::write_i64(c[0]);\n\
         drop c;\n\
         drop x;\n\
     }\n";
    rejects("final2_box_array_hole_unbox.lang", hole);
    assert!(matches!(
        run_without_check("final2_box_array_hole_unbox.lang", hole),
        ExecutionOutcome::ResourceViolation { .. }
    ));

    let wrapper = "fn id<T>(v: T) -> T { move v }\n\
         fn main() -> void {\n\
             let @b = boxed(matrix_from_values(1, 1, [1]));\n\
             let v = matrix_rows(&mut *b);\n\
             let c = id(move b);\n\
             let m = unbox(move c);\n\
             drop v;\n\
             drop m;\n\
         }\n";
    rejects("final2_generic_wrapper_box_matrix_unbox.lang", wrapper);
    assert!(matches!(
        run_without_check("final2_generic_wrapper_box_matrix_unbox.lang", wrapper),
        ExecutionOutcome::ResourceViolation { .. }
    ));
}

#[test]
fn stale_matrix_coverage_is_rejected_before_runtime() {
    let source = "fn main() -> void {\n\
         let @m = matrix_from_values(5, 1, [10,20,30,40,50]);\n\
         let @v = matrix_rows(&mut m);\n\
         let (@even, @r) = split_rows(move v, 0);\n\
         let @i: usize = 0;\n\
         while (true) {\n\
             match (take_row(&mut r)) {\n\
                 Option::Some(@row) => {\n\
                     if (i % 2 == 0) { append_rows(&mut even, move row); }\n\
                     else { drop row; }\n\
                     i += 1;\n\
                 },\n\
                 Option::None => { break; },\n\
             }\n\
         }\n\
         let @w = recombine_rows(move even, move r);\n\
         drop w; drop m;\n\
     }\n";
    rejects("final2_stale_coverage_recombine.lang", source);
    assert!(
        matches!(
            run_without_check("final2_stale_coverage_recombine.lang", source),
            ExecutionOutcome::ResourceViolation { .. }
        ),
        "the concrete runtime must also reject the stale coverage recombine"
    );
}

#[test]
fn matrix_helper_and_empty_recombine_paths_remain_accepted() {
    accepts_and_runs(
        "final2_matrix_two_mut_helper.lang",
        "fn noop(a: &mut RowView<i64>, b: &mut RowView<i64>) -> void { }\n\
         fn main() -> void {\n\
             let @m = matrix_from_values(4, 1, [1,2,3,4]);\n\
             let @v = matrix_rows(&mut m);\n\
             let (@a, @b) = split_rows(move v, 2);\n\
             noop(&mut a, &mut b);\n\
             let @w = recombine_rows(move a, move b);\n\
             drop w; drop m;\n\
         }\n",
    );
    accepts_and_runs(
        "final2_matrix_rmw_element.lang",
        "fn main() -> void {\n\
             let @m = matrix_from_values(2, 2, [1,2,3,4]);\n\
             let @v = matrix_rows(&mut m);\n\
             let x = element_mut(&mut v, 0, 0);\n\
             *x = *x + 1;\n\
             drop x;\n\
         }\n",
    );
    assert_eq!(
        accepts_and_runs(
            "final2_matrix_empty_recombine.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @m: Matrix<i64> = matrix_from_values(0, 4, []);\n\
                 let @v = matrix_rows(&mut m);\n\
                 let (@a, @b) = split_rows(move v, 0);\n\
                 let @w = recombine_rows(move a, move b);\n\
                 out::write_i64(row_count(&w) as i64); out::write_bytes(\" \"); out::write_i64(column_count(&w) as i64); out::write_bytes(\"\\n\");\n\
                 drop w; drop m;\n\
             }\n",
        ),
        b"0 4\n"
    );
}

#[test]
fn dropping_a_moved_array_handle_with_a_live_element_borrow_is_rejected() {
    rejects(
        "dropping_a_moved_array_handle_with_a_live_element_borrow_is_rejected.lang",
        r#"import /fmt/raw as out;
fn main() -> void {
    let a: Array<i64> = [1, 2];
    let r = &a[0];
    let b = move a;
    drop b;
    out::write_i64(*r);
}"#,
    );
}

#[test]
fn dropping_a_moved_box_handle_with_a_live_field_borrow_is_rejected() {
    rejects(
        "dropping_a_moved_box_handle_with_a_live_field_borrow_is_rejected.lang",
        r#"import /fmt/raw as out;
struct S { a: i64; b: i64; }
fn main() -> void {
    let b = boxed(S { a: 1, b: 2 });
    let r = &(*b).a;
    let c = move b;
    out::write_i64((*c).b);
    drop c;
    out::write_i64(*r);
}"#,
    );
}

#[test]
fn row_splits_from_distinct_matrix_instances_cannot_be_appended() {
    rejects(
        "row_splits_from_distinct_matrix_instances_cannot_be_appended.lang",
        r#"fn make() -> Matrix<i64> { matrix_from_values(2, 1, [1,2]) }
fn main() -> void {
    let @a = make();
    let @b = make();
    let va = matrix_rows(&mut a);
    let vb = matrix_rows(&mut b);
    let (@ea, @ra) = split_rows(move va, 1);
    let (@eb, @rb) = split_rows(move vb, 1);
    append_rows(&mut ea, move eb);
    drop ea; drop ra; drop rb;
}"#,
    );
}
