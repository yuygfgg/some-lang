//! Abstract capability coverage for matrix and row-view intrinsics.
//!
//! The contracts are deliberately coarse and conservative: they track fixed
//! source ports, domain and element-child loans, source association, and group
//! separation. Exact membership, layout coverage, and index bounds remain
//! runtime obligations.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as check_rejected, checked as check_ok};
use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};

const MATRIX_HEADER: &str = "fn main() -> void {\n";

#[test]
fn minimal_matrix_construction_and_metadata_check() {
    check_ok(
        "row_matrix_minimal.lang",
        &format!(
            "{MATRIX_HEADER}\
                 let @m = matrix_from_values(2, 3, [1, 2, 3, 4, 5, 6]);\n\
                 let @v = matrix_rows(&mut m);\n\
                 let rows = row_count(&v);\n\
                 let columns = column_count(&v);\n\
                 drop v;\n\
                 drop m;\n\
             }}\n"
        ),
    );
}

#[test]
fn split_take_append_and_recombine_are_accepted() {
    check_ok(
        "row_matrix_partition.lang",
        &format!(
            "{MATRIX_HEADER}\
                 let @m = matrix_from_values(4, 2, [1, 2, 3, 4, 5, 6, 7, 8]);\n\
                 let @v = matrix_rows(&mut m);\n\
                 let (@left, @rest) = split_rows(move v, 2);\n\
                 match (take_row(&mut rest)) {{\n\
                     Option::Some(row) => {{ append_rows(&mut left, move row); }},\n\
                     Option::None => {{}},\n\
                 }}\n\
                 *element_mut(&mut rest, 0, 0) *= 2;\n\
                 let @whole = recombine_rows(move left, move rest);\n\
                 drop whole;\n\
                 drop m;\n\
             }}\n"
        ),
    );
}

#[test]
fn recombine_after_writing_through_a_row_view_field() {
    let source = r#"
        struct Wrap<T> { base: T; }
        fn main() -> void {
            let @m = matrix_from_values(2, 1, [1, 3]);
            let (top, bottom) = split_rows(matrix_rows(&mut m), 1);
            let @a = Wrap { base: move top };
            let b = Wrap { base: move bottom };
            *element_mut(&mut a.base, 0, 0) += 1;
            let @whole = recombine_rows(move a.base, move b.base);
            if (row_count(&whole) != 2 || *element_mut(&mut whole, 0, 0) != 2) { abort(); }
            if (*element_mut(&mut whole, 1, 0) != 3) { abort(); }
        }
    "#;
    program::run("row_field.lang", source);
    let missing = source.replace(
        "let b = Wrap { base: move bottom };",
        "let (lost, last) = split_rows(move bottom, 1);
         drop lost;
         let b = Wrap { base: move last };",
    );
    let errors = check_rejected("row_field_missing.lang", &missing);
    assert_eq!(
        errors[0].code,
        DiagnosticCode::Capability(CapabilityCode::InvalidRowView)
    );
    let live = source
        .replace(
            "let @whole",
            "let child = element_mut(&mut a.base, 0, 0); let @whole",
        )
        .replace("if (row_count", "drop child; if (row_count");
    check_rejected("row_field_live_child.lang", &live);
}

#[test]
fn a_reference_written_through_a_row_view_field_stays_with_the_matrix() {
    let source = r#"
        struct Wrap<T> { base: T; }
        fn main() -> void {
            let old = 1;
            let @new = 2;
            let @m = matrix_from_values(2, 1, [&old, &old]);
            let (top, bottom) = split_rows(matrix_rows(&mut m), 1);
            let @a = Wrap { base: move top };
            *element_mut(&mut a.base, 0, 0) = &new;
            let @whole = recombine_rows(move a.base, move bottom);
            let value = *element_mut(&mut whole, 0, 0);
            if (*value != 2) { abort(); }
        }
    "#;
    program::run("row_field_reference.lang", source);
    check_rejected(
        "row_field_lender.lang",
        &source.replace("let value =", "new = 3; let value ="),
    );
}

#[test]
fn two_group_element_writes_are_accepted() {
    check_ok(
        "row_matrix_two_groups.lang",
        &format!(
            "{MATRIX_HEADER}\
                 let @m = matrix_from_values(2, 2, [1, 2, 3, 4]);\n\
                 let @v = matrix_rows(&mut m);\n\
                 let (@a, @b) = split_rows(move v, 1);\n\
                 let cell_a = element_mut(&mut a, 0, 0);\n\
                 *cell_a = 9;\n\
                 let cell_b = element_mut(&mut b, 0, 0);\n\
                 *cell_b = 8;\n\
                 drop cell_a;\n\
                 drop cell_b;\n\
                 let @whole = recombine_rows(move a, move b);\n\
                 drop whole;\n\
                 drop m;\n\
             }}\n"
        ),
    );
}

#[test]
fn two_same_group_exclusive_element_loans_are_rejected() {
    check_rejected(
        "row_matrix_same_group.lang",
        &format!(
            "{MATRIX_HEADER}\
                 let @m = matrix_from_values(1, 2, [1, 2]);\n\
                 let @v = matrix_rows(&mut m);\n\
                 let first = element_mut(&mut v, 0, 0);\n\
                 let second = element_mut(&mut v, 0, 1);\n\
                 drop first;\n\
                 drop second;\n\
                 drop v;\n\
                 drop m;\n\
             }}\n"
        ),
    );
}

#[test]
fn a_live_cell_suspends_the_borrowed_group() {
    for (name, row, column) in [("same", 0, 0), ("column", 0, 1), ("row", 1, 0)] {
        let source = format!(
            "fn edit(v: &mut RowView<i64>) -> void {{
                 let a = element_mut(&mut *v, 0, 0);
                 let b = element_mut(&mut *v, {row}, {column});
                 *a += *b;
             }}
             fn main() -> void {{
                 let @m = matrix_from_values(2, 2, [1, 2, 3, 4]);
                 let @rows = matrix_rows(&mut m);
                 edit(&mut rows);
             }}"
        );
        let diagnostics = check_rejected(&format!("row_matrix_{name}.lang"), &source);
        assert!(diagnostics
            .iter()
            .any(|d| d.code == DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow)));
    }
}

#[test]
fn every_live_group_suspends_the_borrowed_matrix() {
    for (name, make_view) in [
        ("direct", "let v = matrix_rows(&mut *p);"),
        (
            "nested",
            "let v = { let q = &mut *p; matrix_rows(&mut *q) };",
        ),
        (
            "split",
            "let (left, v) = split_rows(matrix_rows(&mut *p), 1); drop left;",
        ),
        (
            "append",
            "let (@v, right) = split_rows(matrix_rows(&mut *p), 1);
                    append_rows(&mut v, move right);",
        ),
        (
            "take",
            "let @rows = matrix_rows(&mut *p);
                  let v = match (take_row(&mut rows)) {
                      Option::Some(row) => move row,
                      Option::None => abort(),
                  };
                  drop rows;",
        ),
    ] {
        let source = format!(
            "fn main() -> void {{
                 let @m = matrix_from_values(2, 1, [1, 2]);
                 let p = &mut m;
                 {make_view}
                 let again = matrix_rows(&mut *p);
                 let _ = row_count(&v) + row_count(&again);
             }}"
        );
        let diagnostics = check_rejected(&format!("matrix_grant_{name}.lang"), &source);
        assert!(diagnostics
            .iter()
            .any(|d| d.code == DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow)));
    }
}

#[test]
fn separate_groups_and_sequential_reborrows_run() {
    program::run(
        "matrix_grant_release.lang",
        "fn main() -> void {
             let @m = matrix_from_values(2, 1, [1, 2]);
             let p = &mut m;
             {
                 let (@left, @right) = split_rows(matrix_rows(&mut *p), 1);
                 let v = &mut left;
                 let a = element_mut(&mut *v, 0, 0);
                 let b = element_mut(&mut right, 0, 0);
                 *a += *b;
                 *element_mut(&mut *v, 0, 0) += 1;
             }
             let @whole = matrix_rows(&mut *p);
             if (*element_mut(&mut whole, 0, 0) != 4) { abort(); }
         }",
    );
}

#[test]
fn extracted_rows_keep_their_source_across_helpers_and_cell_updates() {
    let source = "fn first(rest: &mut RowView<i64>) -> RowView<i64> {
                      match (take_row(move rest)) {
                          Option::Some(view) => move view,
                          Option::None => abort(),
                      }
                  }
                  fn compact(v: RowView<i64>) -> RowView<i64> {
                      let layout = RowLayout { first: 0, count: 1, step: 1 };
                      match (try_row_layout(move v, layout)) {
                          Result::Ok(view) => move view,
                          Result::Err(_) => abort(),
                      }
                  }
                  fn main() -> void {
                      let @m = matrix_from_values(2, 1, [2, 3]);
                      let (@head, @rest) = split_rows(matrix_rows(&mut m), 0);
                      let row = first(&mut rest);
                      append_rows(&mut head, move row);
                      *element_mut(&mut rest, 0, 0) *= 2;
                      let @whole = recombine_rows(compact(move head), move rest);
                      if (*element_mut(&mut whole, 1, 0) != 6) { abort(); }
                  }";
    program::run("matrix_transfer_row.lang", source);
    let invalid = source.replace(
        "let row = first(&mut rest);",
        "let @other = matrix_from_values(2, 1, [4, 5]);
         let @rows = matrix_rows(&mut other);
         let row = first(&mut rows);",
    );
    check_rejected("matrix_transfer_other_source.lang", &invalid);
}

#[test]
fn splitting_after_a_take_cannot_hide_a_discarded_group() {
    for matrix in [
        "matrix_from_values(3, 1, [1, 2, 3])",
        "matrix_from_values(3, 0, [])",
    ] {
        for (kept, discarded) in [("row", "rest"), ("rest", "row")] {
            let source = format!(
                "import /unwrap;
                 fn main() -> void {{
                     let @m: Matrix<i64> = {matrix};
                     let @rest = matrix_rows(&mut m);
                     let row = take_row(&mut rest).unwrap();
                     let (a, b) = split_rows(move {kept}, 0);
                     drop {discarded};
                     let all = recombine_rows(move a, move b);
                     drop all;
                 }}"
            );
            let discard = format!("drop {discarded};");
            for code in [
                source.replace(&discard, ""),
                source.replace(&discard, &format!("let r = move {discarded}; drop r;")),
                source,
            ] {
                let diagnostics = check_rejected("matrix_split_discard.lang", &code);
                assert_eq!(diagnostics[0].code.code(), "C013", "{diagnostics:?}");
            }
        }
    }
    program::run(
        "matrix_new_partition.lang",
        "import /unwrap;
         fn main() -> void {
             let @m = matrix_from_values(3, 1, [1, 2, 3]);
             {
                 let @rest = matrix_rows(&mut m);
                 let row = take_row(&mut rest).unwrap();
                 drop row;
                 drop rest;
             }
             let (a, b) = split_rows(matrix_rows(&mut m), 1);
             let all = recombine_rows(move a, move b);
             if (row_count(&all) != 3) { abort(); }
         }",
    );
}

#[test]
fn matrix_reference_cells_retain_their_lenders_after_view_cleanup() {
    let source = r#"
        fn main() -> void {
            let @a = 1;
            let @b = 2;
            let @m = matrix_from_values(1, 1, [&a]);
            {
                let @rows = matrix_rows(&mut m);
                let cell = element_mut(&mut rows, 0, 0);
                let old = move *cell;
                *cell = &b;
                if (*old != 1) { abort(); }
            }
            drop m;
            b = 3;
        }
    "#;
    program::run("reference_cell.lang", source);
    let nested = source
        .replace("[&a]", "[Option::Some(&a)]")
        .replace("*cell = &b;", "*cell = Option::Some(&b);")
        .replace("if (*old != 1) { abort(); }", "drop old;");
    program::run("reference_payload.lang", &nested);
    check_rejected(
        "reference_payload_lender.lang",
        &nested
            .replace("drop m;", "")
            .replace("b = 3;", "b = 3; drop m;"),
    );
    for write in ["let old = move *cell;", "drop *cell;", ""] {
        let case = source
            .replace("let old = move *cell;", write)
            .replace("if (*old != 1) { abort(); }", "");
        check_rejected(
            "reference_cell_lender.lang",
            &case
                .replace("drop m;", "")
                .replace("b = 3;", "b = 3; drop m;"),
        );
        if !write.is_empty() {
            check_rejected(
                "vacant_reference_cell.lang",
                &case.replace("*cell = &b;", ""),
            );
        }
    }
}

#[test]
fn replacing_a_cell_keeps_the_view_loan_with_the_group() {
    let source = "import /mem as mem;
                  fn main() -> void {
                      let @m = matrix_from_values(1, 1, [Option::Some(boxed(3))]);
                      let old = {
                          let @rows = matrix_rows(&mut m);
                          let slot = element_mut(&mut rows, 0, 0);
                          match (&*slot) {
                              Option::Some(p) => { if (**p != 3) { abort(); } },
                              Option::None => abort(),
                          }
                          mem::take(move slot)
                      };
                      let @all = matrix_rows(&mut m);
                      match (&*element_mut(&mut all, 0, 0)) {
                          Option::Some(_) => abort(),
                          Option::None => {},
                      }
                      drop old;
                  }";
    program::run("matrix_replace_cell.lang", source);
    // Only the shared payload survives the last use of the cell reference.
    let invalid = source
        .replace("mem::take(move slot)", "Option::Some(boxed(0))")
        .replace(
            "if (**p != 3)",
            "let again = element_mut(&mut rows, 0, 0); drop again; if (**p != 3)",
        );
    let diagnostics = check_rejected("matrix_live_payload.lang", &invalid);
    assert!(diagnostics
        .iter()
        .any(|d| d.code == DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow)));
    check_rejected(
        "matrix_vacant_cell.lang",
        &source.replace("mem::take(move slot)", "move *slot"),
    );
    let explicit = source.replace(
        "mem::take(move slot)",
        "drop *slot; *slot = Option::None; Option::Some(boxed(3))",
    );
    program::run("matrix_restore_drop.lang", &explicit);
    check_rejected(
        "matrix_unrestored_drop.lang",
        &explicit.replace("*slot = Option::None;", ""),
    );
}

#[test]
fn recombine_of_different_sources_is_rejected() {
    check_rejected(
        "row_matrix_wrong_source.lang",
        &format!(
            "{MATRIX_HEADER}\
                 let @left = matrix_from_values(1, 1, [1]);\n\
                 let @right = matrix_from_values(1, 1, [2]);\n\
                 let a = matrix_rows(&mut left);\n\
                 let b = matrix_rows(&mut right);\n\
                 let @whole = recombine_rows(move a, move b);\n\
                 drop whole;\n\
                 drop left;\n\
                 drop right;\n\
             }}\n"
        ),
    );
}

#[test]
fn layout_failure_preserves_the_view_package() {
    check_ok(
        "row_matrix_layout.lang",
        &format!(
            "{MATRIX_HEADER}\
                 let @m = matrix_from_values(2, 2, [1, 2, 3, 4]);\n\
                 let @v = matrix_rows(&mut m);\n\
                 match (try_row_layout(move v, RowLayout {{ first: 0, count: 2, step: 1 }})) {{\n\
                     Result::Ok(compact) => {{ drop compact; }},\n\
                     Result::Err((original, error)) => {{ drop error; drop original; }},\n\
                 }}\n\
                 drop m;\n\
             }}\n"
        ),
    );
}

#[test]
fn drop_with_a_live_element_loan_is_rejected() {
    check_rejected(
        "row_matrix_drop_live_element.lang",
        &format!(
            "{MATRIX_HEADER}\
                 let @m = matrix_from_values(1, 1, [1]);\n\
                 let @v = matrix_rows(&mut m);\n\
                 let cell = element_mut(&mut v, 0, 0);\n\
                 drop v;\n\
                 drop cell;\n\
                 drop m;\n\
             }}\n"
        ),
    );
}

#[test]
fn recombine_with_a_live_element_loan_is_rejected() {
    check_rejected(
        "row_matrix_recombine_live_element.lang",
        &format!(
            "{MATRIX_HEADER}\
                 let @m = matrix_from_values(1, 2, [1, 2]);\n\
                 let @v = matrix_rows(&mut m);\n\
                 let (@a, @b) = split_rows(move v, 1);\n\
                 let cell = element_mut(&mut a, 0, 0);\n\
                 let @whole = recombine_rows(move a, move b);\n\
                 drop whole;\n\
                 drop cell;\n\
                 drop m;\n\
             }}\n"
        ),
    );
}

#[test]
fn full_partition_body_with_closure_classifier_is_accepted() {
    check_ok(
        "row_matrix_partition_closure.lang",
        "enum Group { A, B }\n\
         fn expect(condition: bool) -> void { if (!condition) { abort(); } }\n\
         fn partition(\n\
             source: &mut Matrix<i64>,\n\
             @classify: fn(usize) -> Group,\n\
         ) -> (RowView<i64>, RowView<i64>) {\n\
             let (@a, rest) = split_rows(matrix_rows(move source), 0);\n\
             let (@b, @remaining) = split_rows(move rest, 0);\n\
             let @index: usize = 0;\n\
             while (true) {\n\
                 match (take_row(&mut remaining)) {\n\
                     Option::Some(row) => {\n\
                         match (classify(index)) {\n\
                             Group::A => { append_rows(&mut a, move row); },\n\
                             Group::B => { append_rows(&mut b, move row); },\n\
                         }\n\
                         index += 1;\n\
                     },\n\
                     Option::None => { break; },\n\
                 }\n\
             }\n\
             drop remaining;\n\
             (move a, move b)\n\
         }\n\
         fn main() -> void {\n\
             let @m = matrix_from_values(4, 2, [1, 2, 3, 4, 5, 6, 7, 8]);\n\
             let (@a, @b) = partition(&mut m, |row: usize| {\n\
                 if (row % 2 == 0) { Group::A } else { Group::B }\n\
             });\n\
             expect(row_count(&a) + row_count(&b) == 4);\n\
             let @whole = recombine_rows(move a, move b);\n\
             drop whole;\n\
             drop m;\n\
         }\n",
    );
}

#[test]
fn transform_groups_with_generator_cells_and_zip_is_accepted() {
    // The complete example contains the ordinary `cells_mut` and `zip`
    // generators plus the closure callbacks. Its acceptance covers the full
    // generator/frame cleanup sequence in `transform_groups`.
    let source = include_str!("../examples/row_pipeline.lang");
    check_ok("examples/row_pipeline.lang", source);
}
