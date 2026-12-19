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
