//! Abstract capability coverage for matrix and row-view intrinsics.
//!
//! The contracts are deliberately coarse and conservative: they track fixed
//! source ports, domain and element-child loans, source association, and group
//! separation. Exact membership, layout coverage, and index bounds remain
//! runtime obligations.

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};
use some_lang::driver::{
    check_main, compile_mir_test_source, execute_checked, CheckedProgram, CompiledProgram,
};
use some_lang::runtime::ExecutionLimits;

fn compile(name: &str, text: &str) -> CompiledProgram {
    compile_mir_test_source(name, text)
        .unwrap_or_else(|diagnostics| panic!("expected a compiled program, got {diagnostics:?}"))
}

fn check_ok(name: &str, text: &str) -> CheckedProgram {
    let program = compile(name, text);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a checked program, got {diagnostics:?}"))
}

fn check_rejected(name: &str, text: &str) -> Vec<some_lang::diagnostic::Diagnostic> {
    let program = compile(name, text);
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err("expected the capability analysis to reject the program");
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Capability(CapabilityCode::MissingPermission)
        )),
        "expected a C001 capability rejection, got {diagnostics:?}"
    );
    diagnostics
}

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
                 let @whole = recombine_rows(move left, move rest);\n\
                 drop whole;\n\
                 drop m;\n\
             }}\n"
        ),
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

#[test]
fn row_pipeline_checks_and_matches_expected_stdout() {
    let source = include_str!("../examples/row_pipeline.lang");
    let checked = check_ok("examples/row_pipeline.lang", source);
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    let output = match outcome {
        some_lang::runtime::ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected row_pipeline to return normally, got {other:?}"),
    };
    assert_eq!(
        output,
        include_bytes!("../examples/row_pipeline.stdout").as_slice()
    );
}
