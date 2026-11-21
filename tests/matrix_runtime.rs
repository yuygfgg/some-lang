//! Concrete runtime regression coverage for matrix storage and row groups.
//!
//! These tests execute typed MIR produced by the source pipeline directly
//! through `Machine`, bypassing the abstract capability analysis. They check
//! the concrete representation, membership transfer, layout conversion, and
//! recombination contracts independently of the checker.
//!
//! Successful metadata cases deliberately end in a source `abort()`. A source
//! abort performs no cleanup, so the owning matrix and every live row view stay
//! observable. Returning a view while its owning matrix local is dropped at
//! function exit is correctly rejected as an external survivor.

use std::collections::{BTreeMap, BTreeSet};

use some_lang::driver::{build_runtime_program, compile_mir_test_source};
use some_lang::ids::{AllocationId, DomainInstanceId, GroupInstanceId};
use some_lang::runtime::{
    recombine_membership, validate_stride, AbortReasonKind, ExecutionLimits, ExecutionOutcome,
    LayoutError, Machine, ObservedValue, RecombinationError, ResourceErrorKind, RowLayoutValue,
    TraceEvent, TraceEventKind, TraceSink,
};

struct Run {
    outcome: ExecutionOutcome,
    trace: TraceSink,
    live: BTreeSet<AllocationId>,
    observed: Vec<ObservedValue>,
}

fn compile(text: &str) {
    compile_mir_test_source("regression_matrix_runtime.lang", text)
        .unwrap_or_else(|diagnostics| panic!("expected a compiled program, got {diagnostics:?}"));
}

fn execute(source: &str) -> Run {
    let compiled = compile_mir_test_source("regression_matrix_runtime.lang", source)
        .unwrap_or_else(|diagnostics| panic!("expected a compiled program, got {diagnostics:?}"));
    let runtime = build_runtime_program(&compiled);
    let main = compiled
        .definitions
        .value("main")
        .expect("main declaration")
        .def_id;
    let body = *compiled.body_of.get(&main).expect("main body");
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(body);
    let live = machine
        .storage()
        .iter_allocations()
        .filter(|(_, allocation)| allocation.live)
        .map(|(id, _)| id)
        .collect();
    let observed = machine
        .storage()
        .iter_cells()
        .filter(|(cell, _)| machine.storage().is_live(*cell))
        .map(|(cell, _)| machine.storage().observe(cell))
        .filter(|value| !matches!(value, ObservedValue::Vacant))
        .collect();
    let trace = machine.trace().clone();
    Run {
        outcome,
        trace,
        live,
        observed,
    }
}

fn output(run: &Run) -> &[u8] {
    match &run.outcome {
        ExecutionOutcome::Returned { output, .. }
        | ExecutionOutcome::Aborted { output, .. }
        | ExecutionOutcome::ResourceViolation { output, .. }
        | ExecutionOutcome::Incomplete { output, .. }
        | ExecutionOutcome::Stalled { output, .. }
        | ExecutionOutcome::Unsupported { output, .. }
        | ExecutionOutcome::RuntimeError { output, .. } => output,
    }
}

#[derive(Debug, Clone)]
struct ViewMeta {
    source: DomainInstanceId,
    permission: GroupInstanceId,
    source_rows: u64,
    rows: u64,
    columns: u64,
    layout: RowLayoutValue,
    loans: Vec<some_lang::ids::LoanInstanceId>,
}

fn view(value: &ObservedValue) -> ViewMeta {
    match value {
        ObservedValue::RowView {
            source,
            permission,
            source_rows,
            rows,
            columns,
            layout,
            loans,
            ..
        } => ViewMeta {
            source: *source,
            permission: *permission,
            source_rows: *source_rows,
            rows: *rows,
            columns: *columns,
            layout: layout.clone(),
            loans: loans.clone(),
        },
        other => panic!("expected a row-view observation, got {other:?}"),
    }
}

#[derive(Debug, Clone)]
struct MatrixMeta {
    allocation: AllocationId,
    rows: u64,
    columns: u64,
    values: Vec<i64>,
}

fn matrix_meta(value: &ObservedValue) -> MatrixMeta {
    match value {
        ObservedValue::Matrix {
            allocation,
            rows,
            columns,
            elements,
            ..
        } => MatrixMeta {
            allocation: *allocation,
            rows: *rows,
            columns: *columns,
            values: elements
                .iter()
                .map(|element| match element {
                    ObservedValue::Integer { bits, .. } => *bits as i64,
                    other => panic!("expected an integer matrix element, got {other:?}"),
                })
                .collect(),
        },
        other => panic!("expected a matrix observation, got {other:?}"),
    }
}

fn collect_views(value: &ObservedValue, views: &mut BTreeMap<GroupInstanceId, ViewMeta>) {
    match value {
        ObservedValue::RowView { .. } => {
            let meta = view(value);
            views.insert(meta.permission, meta);
        }
        ObservedValue::Aggregate { components, .. } => {
            for component in components {
                collect_views(component, views);
            }
        }
        ObservedValue::Array { elements, .. } => {
            for element in elements {
                collect_views(element, views);
            }
        }
        ObservedValue::Matrix { elements, .. } => {
            for element in elements {
                collect_views(element, views);
            }
        }
        ObservedValue::Box { payload, .. } => collect_views(payload, views),
        ObservedValue::Closure { fields, .. } => {
            for field in fields {
                collect_views(field, views);
            }
        }
        ObservedValue::GeneratorFrame { locals, .. } => {
            for local in locals {
                collect_views(local, views);
            }
        }
        _ => {}
    }
}

fn all_views(run: &Run) -> Vec<ViewMeta> {
    let mut views = BTreeMap::new();
    for value in &run.observed {
        collect_views(value, &mut views);
    }
    views.into_values().collect()
}

fn view_with_indices(run: &Run, expected: &[u64]) -> ViewMeta {
    all_views(run)
        .into_iter()
        .find(|view| view.layout.indices().as_deref() == Ok(expected))
        .unwrap_or_else(|| {
            panic!(
                "no view with indices {expected:?}; found {:?}",
                all_views(run)
                    .iter()
                    .map(|view| view.layout.indices())
                    .collect::<Vec<_>>()
            )
        })
}

fn all_matrices(run: &Run) -> Vec<MatrixMeta> {
    let mut matrices = BTreeMap::new();
    fn collect(value: &ObservedValue, matrices: &mut BTreeMap<AllocationId, MatrixMeta>) {
        match value {
            ObservedValue::Matrix { elements, .. } => {
                let meta = matrix_meta(value);
                matrices.insert(meta.allocation, meta);
                for element in elements {
                    collect(element, matrices);
                }
            }
            ObservedValue::Aggregate { components, .. } => {
                for component in components {
                    collect(component, matrices);
                }
            }
            ObservedValue::Array { elements, .. } => {
                for element in elements {
                    collect(element, matrices);
                }
            }
            ObservedValue::Box { payload, .. } => collect(payload, matrices),
            ObservedValue::Closure { fields, .. } => {
                for field in fields {
                    collect(field, matrices);
                }
            }
            ObservedValue::GeneratorFrame { locals, .. } => {
                for local in locals {
                    collect(local, matrices);
                }
            }
            _ => {}
        }
    }
    for value in &run.observed {
        collect(value, &mut matrices);
    }
    matrices.into_values().collect()
}

fn aborted(run: &Run) -> AbortReasonKind {
    match &run.outcome {
        ExecutionOutcome::Aborted { reason, .. } => reason.kind,
        other => panic!("expected a source abort, got {other:?}"),
    }
}

fn violation(run: &Run) -> ResourceErrorKind {
    match &run.outcome {
        ExecutionOutcome::ResourceViolation { violation, .. } => violation.kind,
        other => panic!("expected a resource violation, got {other:?}"),
    }
}

fn index_table_allocations(trace: &TraceSink) -> Vec<AllocationId> {
    trace
        .events()
        .iter()
        .filter_map(|event| match event {
            TraceEvent::IndexTableAllocated { allocation, .. } => Some(*allocation),
            _ => None,
        })
        .collect()
}

#[test]
fn a_row_table_over_capacity_stops_before_allocation() {
    let run = execute(
        "fn main() -> void {
        let @m: Matrix<i64> = matrix_from_values(1048577, 0, []);
        let v = matrix_rows(&mut m);
        drop v;
    }",
    );
    assert!(matches!(
        run.outcome,
        ExecutionOutcome::Incomplete {
            limit: some_lang::runtime::ExecutionLimit::Capacity,
            ..
        }
    ));
    assert!(index_table_allocations(&run.trace).is_empty());
}

fn index_table_releases(trace: &TraceSink) -> Vec<AllocationId> {
    trace
        .events()
        .iter()
        .filter_map(|event| match event {
            TraceEvent::IndexTableReleased { allocation, .. } => Some(*allocation),
            _ => None,
        })
        .collect()
}

const FIVE_BY_FOUR: &str = "1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20";

#[test]
fn dense_matrix_and_full_row_view_preserve_elements_and_metadata() {
    let source = format!(
        "fn main() -> void {{\n\
             let @m: Matrix<i64> = matrix_from_values(5, 4, [{FIVE_BY_FOUR}]);\n\
             let @v = matrix_rows(&mut m);\n\
             let r = row_count(&v);\n\
             let c = column_count(&v);\n\
             print_i64(r as i64);\n\
             print_i64(c as i64);\n\
             abort();\n\
         }}\n"
    );
    let run = execute(&source);
    assert_eq!(aborted(&run), AbortReasonKind::SourceAbort);
    assert_eq!(output(&run), b"54");
    let matrices = all_matrices(&run);
    assert_eq!(matrices.len(), 1);
    assert_eq!(matrices[0].rows, 5);
    assert_eq!(matrices[0].columns, 4);
    assert_eq!(matrices[0].values, (1..=20).collect::<Vec<i64>>());
    let full = view_with_indices(&run, &[0, 1, 2, 3, 4]);
    assert_eq!(full.rows, 5);
    assert_eq!(full.columns, 4);
    assert_eq!(full.source_rows, 5);
    assert!(!full.loans.is_empty());
    assert_eq!(run.trace.count(TraceEventKind::GroupTransferred), 1);
    assert_eq!(run.trace.count(TraceEventKind::IndexTableAllocated), 1);
    assert_eq!(index_table_allocations(&run.trace).len(), 1);
}

#[test]
fn split_at_zero_yields_empty_and_complete_groups() {
    let source = "fn main() -> void {\n\
                      let @m: Matrix<i64> = matrix_from_values(4, 2, [1, 2, 3, 4, 5, 6, 7, 8]);\n\
                      let v = matrix_rows(&mut m);\n\
                      let (empty, all) = split_rows(move v, 0);\n\
                      abort();\n\
                  }\n";
    let run = execute(source);
    assert_eq!(aborted(&run), AbortReasonKind::SourceAbort);
    let empty = view_with_indices(&run, &[]);
    let all = view_with_indices(&run, &[0, 1, 2, 3]);
    assert_eq!(empty.rows, 0);
    assert_eq!(empty.source, all.source);
    assert_eq!(empty.source_rows, 4);
    assert_eq!(empty.columns, 2);
    assert_eq!(all.rows, 4);
    assert!(!empty.loans.is_empty());
}

#[test]
fn split_again_preserves_order_coverage_and_source_identity() {
    let source = "fn main() -> void {\n\
                      let @m: Matrix<i64> = matrix_from_values(5, 1, [10, 20, 30, 40, 50]);\n\
                      let v = matrix_rows(&mut m);\n\
                      let (prefix, rest) = split_rows(move v, 2);\n\
                      let (middle, suffix) = split_rows(move rest, 1);\n\
                      abort();\n\
                  }\n";
    let run = execute(source);
    assert_eq!(aborted(&run), AbortReasonKind::SourceAbort);
    let prefix = view_with_indices(&run, &[0, 1]);
    let middle = view_with_indices(&run, &[2]);
    let suffix = view_with_indices(&run, &[3, 4]);
    for current in [&prefix, &middle, &suffix] {
        assert_eq!(current.source, prefix.source);
        assert_eq!(current.source_rows, 5);
        assert_eq!(current.columns, 1);
        assert!(!current.loans.is_empty());
    }
}

#[test]
fn take_row_sequence_transfers_one_row_and_proves_exhaustion() {
    let source = "fn main() -> void {\n\
                      let @m: Matrix<i64> = matrix_from_values(3, 1, [1, 2, 3]);\n\
                      let @v = matrix_rows(&mut m);\n\
                      let first = take_row(&mut v);\n\
                      let second = take_row(&mut v);\n\
                      abort();\n\
                  }\n";
    let run = execute(source);
    assert_eq!(aborted(&run), AbortReasonKind::SourceAbort);
    assert_eq!(view_with_indices(&run, &[0]).rows, 1);
    assert_eq!(view_with_indices(&run, &[1]).rows, 1);
    assert_eq!(view_with_indices(&run, &[2]).rows, 1);

    let empty_source = "fn main() -> void {\n\
                            let @m: Matrix<i64> = matrix_from_values(1, 2, [7, 8]);\n\
                            let @v = matrix_rows(&mut m);\n\
                            let first = take_row(&mut v);\n\
                            let exhausted = take_row(&mut v);\n\
                            abort();\n\
                        }\n";
    let empty_run = execute(empty_source);
    assert_eq!(aborted(&empty_run), AbortReasonKind::SourceAbort);
    assert_eq!(view_with_indices(&empty_run, &[0]).rows, 1);
    assert_eq!(view_with_indices(&empty_run, &[]).rows, 0);
}

#[test]
fn append_accumulates_disjoint_groups_in_stored_order() {
    let source = "fn main() -> void {\n\
                      let @m: Matrix<i64> = matrix_from_values(5, 1, [1, 2, 3, 4, 5]);\n\
                      let v = matrix_rows(&mut m);\n\
                      let (@a, rest) = split_rows(move v, 0);\n\
                      let (first, rest2) = split_rows(move rest, 2);\n\
                      let (third, tail) = split_rows(move rest2, 1);\n\
                      append_rows(&mut a, move first);\n\
                      append_rows(&mut a, move third);\n\
                      abort();\n\
                  }\n";
    let run = execute(source);
    assert_eq!(aborted(&run), AbortReasonKind::SourceAbort);
    assert_eq!(view_with_indices(&run, &[0, 1, 2]).rows, 3);
    assert_eq!(view_with_indices(&run, &[3, 4]).rows, 2);
    assert!(run.trace.count(TraceEventKind::GroupTransferred) >= 6);
    assert!(run.trace.count(TraceEventKind::IndexTableAllocated) >= 6);
}

#[test]
fn append_and_recombine_reject_wrong_source_and_incomplete_coverage() {
    let wrong_source_append = "fn main() -> void {\n\
                                   let @left: Matrix<i64> = matrix_from_values(1, 1, [1]);\n\
                                   let @right: Matrix<i64> = matrix_from_values(1, 1, [2]);\n\
                                   let @a: RowView<i64> = matrix_rows(&mut left);\n\
                                   let b: RowView<i64> = matrix_rows(&mut right);\n\
                                   append_rows(&mut a, move b);\n\
                               }\n";
    let run = execute(wrong_source_append);
    assert_eq!(violation(&run), ResourceErrorKind::InvalidIdentity);

    let wrong_source_recombine = "fn main() -> void {\n\
                                      let @left: Matrix<i64> = matrix_from_values(1, 1, [1]);\n\
                                      let @right: Matrix<i64> = matrix_from_values(1, 1, [2]);\n\
                                      let a: RowView<i64> = matrix_rows(&mut left);\n\
                                      let b: RowView<i64> = matrix_rows(&mut right);\n\
                                      let @whole = recombine_rows(move a, move b);\n\
                                      drop whole;\n\
                                  }\n";
    let run = execute(wrong_source_recombine);
    assert_eq!(violation(&run), ResourceErrorKind::InvalidIdentity);

    let incomplete = "fn main() -> void {\n\
                          let @m: Matrix<i64> = matrix_from_values(5, 1, [1, 2, 3, 4, 5]);\n\
                          let v = matrix_rows(&mut m);\n\
                          let (a, rest) = split_rows(move v, 2);\n\
                          let (b, tail) = split_rows(move rest, 1);\n\
                          drop tail;\n\
                          let @whole = recombine_rows(move a, move b);\n\
                          drop whole;\n\
                      }\n";
    let run = execute(incomplete);
    assert_eq!(violation(&run), ResourceErrorKind::PermissionInvariant);

    assert_eq!(
        recombine_membership(3, &[0, 1], &[1, 2]),
        Err(RecombinationError::DuplicateRow(1))
    );
    assert_eq!(recombine_membership(3, &[0, 1], &[2]), Ok(vec![0, 1, 2]));
    assert!(matches!(
        recombine_membership(3, &[0, 1], &[2, 3]),
        Err(RecombinationError::OutOfDomain(3))
    ));
}

#[test]
fn recombine_restores_source_order_and_keeps_matrix_elements() {
    let source = format!(
        "fn main() -> void {{\n\
             let @m: Matrix<i64> = matrix_from_values(5, 4, [{FIVE_BY_FOUR}]);\n\
             let v = matrix_rows(&mut m);\n\
             let (a, b) = split_rows(move v, 3);\n\
             let @whole = recombine_rows(move a, move b);\n\
             drop whole;\n\
             abort();\n\
         }}\n"
    );
    let run = execute(&source);
    assert_eq!(aborted(&run), AbortReasonKind::SourceAbort);
    let matrices = all_matrices(&run);
    assert_eq!(matrices.len(), 1);
    assert_eq!((matrices[0].rows, matrices[0].columns), (5, 4));
    assert_eq!(matrices[0].values, (1..=20).collect::<Vec<i64>>());
}

#[test]
fn successful_stride_conversion_releases_the_membership_table() {
    let source = "fn main() -> void {\n\
                      let @m: Matrix<i64> = matrix_from_values(5, 1, [1, 2, 3, 4, 5]);\n\
                      let v = matrix_rows(&mut m);\n\
                      let (prefix, rest) = split_rows(move v, 3);\n\
                      drop rest;\n\
                      match (try_row_layout(move prefix, RowLayout { first: 0, count: 3, step: 1 })) {\n\
                          Result::Ok(compact) => { abort(); },\n\
                          Result::Err((original, error)) => { drop error; drop original; abort(); },\n\
                      }\n\
                  }\n";
    let run = execute(source);
    assert_eq!(aborted(&run), AbortReasonKind::SourceAbort);
    let compact = view_with_indices(&run, &[0, 1, 2]);
    assert!(matches!(
        compact.layout,
        RowLayoutValue::Stride {
            first: 0,
            count: 3,
            step: 1
        }
    ));
    let released = index_table_releases(&run.trace);
    assert!(!released.is_empty());
    assert!(released
        .iter()
        .all(|allocation| !run.live.contains(allocation)));
    assert!(index_table_allocations(&run.trace)
        .iter()
        .any(|allocation| released.contains(allocation)));
    assert_eq!(compact.rows, 3);
}

#[test]
fn failed_stride_conversion_returns_original_view_and_retains_table() {
    let source = "fn main() -> void {\n\
                      let @m: Matrix<i64> = matrix_from_values(5, 1, [1, 2, 3, 4, 5]);\n\
                      let v = matrix_rows(&mut m);\n\
                      let (prefix, rest) = split_rows(move v, 3);\n\
                      drop rest;\n\
                      match (try_row_layout(move prefix, RowLayout { first: 0, count: 3, step: 2 })) {\n\
                          Result::Ok(compact) => { drop compact; abort(); },\n\
                          Result::Err((original, error)) => { drop error; abort(); },\n\
                      }\n\
                  }\n";
    let run = execute(source);
    assert_eq!(aborted(&run), AbortReasonKind::SourceAbort);
    let original = view_with_indices(&run, &[0, 1, 2]);
    assert!(original.layout.is_index_table());
    let table = original.layout.table().expect("index table retained");
    assert!(run.live.contains(&table));
    assert!(!index_table_releases(&run.trace).contains(&table));
}

#[test]
fn empty_layout_allows_unused_first_but_still_requires_positive_step() {
    assert_eq!(validate_stride(2, &[], u64::MAX, 0, 1), Ok(vec![]));
    assert_eq!(
        validate_stride(2, &[0, 1], u64::MAX, 0, 1),
        Err(LayoutError::IncompleteCoverage)
    );
    let success = "fn main() -> void {\n\
                       let @m: Matrix<i64> = matrix_from_values(0, 4, []);\n\
                       let v = matrix_rows(&mut m);\n\
                       match (try_row_layout(move v, RowLayout { first: 99, count: 0, step: 1 })) {\n\
                           Result::Ok(compact) => { abort(); },\n\
                           Result::Err((original, error)) => { drop error; drop original; abort(); },\n\
                       }\n\
                   }\n";
    let run = execute(success);
    assert_eq!(aborted(&run), AbortReasonKind::SourceAbort);
    let compact = view_with_indices(&run, &[]);
    assert!(matches!(
        compact.layout,
        RowLayoutValue::Stride {
            first: 99,
            count: 0,
            step: 1
        }
    ));

    let failure = "fn main() -> void {\n\
                       let @m: Matrix<i64> = matrix_from_values(0, 4, []);\n\
                       let v = matrix_rows(&mut m);\n\
                       match (try_row_layout(move v, RowLayout { first: 0, count: 0, step: 0 })) {\n\
                           Result::Ok(compact) => { drop compact; abort(); },\n\
                           Result::Err((original, error)) => { drop error; abort(); },\n\
                       }\n\
                   }\n";
    let run = execute(failure);
    assert_eq!(aborted(&run), AbortReasonKind::SourceAbort);
    assert!(view_with_indices(&run, &[]).layout.is_index_table());
}

#[test]
fn matrix_edge_shapes_and_invalid_counts() {
    for (rows, columns, values, expected_rows, expected_columns) in [
        (0_u64, 3_u64, "[]", 0_u64, 3_u64),
        (3, 0, "[]", 3, 0),
        (1, 4, "[1, 2, 3, 4]", 1, 4),
        (3, 3, "[1, 2, 3, 4, 5, 6, 7, 8, 9]", 3, 3),
    ] {
        let source = format!(
            "fn main() -> void {{\n\
                 let @m: Matrix<i64> = matrix_from_values({rows}, {columns}, {values});\n\
                 let v = matrix_rows(&mut m);\n\
                 let r = row_count(&v);\n\
                 let c = column_count(&v);\n\
                 print_i64(r as i64);\n\
                 print_i64(c as i64);\n\
                 abort();\n\
             }}\n"
        );
        let run = execute(&source);
        assert_eq!(aborted(&run), AbortReasonKind::SourceAbort);
        assert_eq!(
            output(&run),
            format!("{expected_rows}{expected_columns}").as_bytes()
        );
        let matrices = all_matrices(&run);
        assert_eq!(matrices.len(), 1);
        assert_eq!(
            (matrices[0].rows, matrices[0].columns),
            (expected_rows, expected_columns)
        );
        assert_eq!(
            matrices[0].values.len() as u64,
            expected_rows * expected_columns
        );
        let full = view_with_indices(&run, &(0..expected_rows).collect::<Vec<u64>>());
        assert_eq!(full.rows, expected_rows);
        assert_eq!(full.columns, expected_columns);
    }

    let invalid = "fn main() -> void {\n\
                       let @m: Matrix<i64> = matrix_from_values(2, 2, [1, 2, 3]);\n\
                       drop m;\n\
                   }\n";
    let run = execute(invalid);
    assert_eq!(aborted(&run), AbortReasonKind::BoundsFailure);
    assert_eq!(run.trace.count(TraceEventKind::Cleanup), 0);
}

#[test]
fn row_pipeline_style_routing_construction_executes_bypassing_the_checker() {
    let source = format!(
        "fn main() -> void {{\n\
             let @m: Matrix<i64> = matrix_from_values(5, 4, [{FIVE_BY_FOUR}]);\n\
             let @v = matrix_rows(&mut m);\n\
             let (@a, rest) = split_rows(move v, 0);\n\
             let (@b, @remaining) = split_rows(move rest, 0);\n\
             let @take_a: bool = true;\n\
             while (true) {{\n\
                 match (take_row(&mut remaining)) {{\n\
                     Option::Some(row) => {{\n\
                         if (take_a) {{ append_rows(&mut a, move row); take_a = false; }}\n\
                         else {{ append_rows(&mut b, move row); take_a = true; }}\n\
                     }},\n\
                     Option::None => {{ break; }},\n\
                 }}\n\
             }}\n\
             let a_rows = row_count(&a);\n\
             let b_rows = row_count(&b);\n\
             print_i64(a_rows as i64);\n\
             print_i64(b_rows as i64);\n\
             drop remaining;\n\
             let @whole = recombine_rows(move a, move b);\n\
             drop whole;\n\
             abort();\n\
         }}\n"
    );
    compile(&source);
    let run = execute(&source);
    assert_eq!(aborted(&run), AbortReasonKind::SourceAbort);
    assert_eq!(output(&run), b"32");
    let matrices = all_matrices(&run);
    assert_eq!(matrices.len(), 1);
    assert_eq!((matrices[0].rows, matrices[0].columns), (5, 4));
    assert_eq!(matrices[0].values, (1..=20).collect::<Vec<i64>>());
    assert!(run.trace.count(TraceEventKind::GroupTransferred) >= 5);
    assert!(run.trace.count(TraceEventKind::IndexTableAllocated) >= 5);
    assert!(run.trace.count(TraceEventKind::IndexTableReleased) >= 1);
}

#[test]
fn layout_validation_distinguishes_structured_failures() {
    assert_eq!(
        validate_stride(5, &[0, 2], u64::MAX - 1, 2, 2),
        Err(LayoutError::Overflow)
    );
    assert_eq!(
        validate_stride(5, &[], 0, 0, 0),
        Err(LayoutError::NonPositiveStep)
    );
    assert_eq!(validate_stride(5, &[0, 2, 4], 0, 3, 2), Ok(vec![0, 2, 4]));
    assert_eq!(
        validate_stride(5, &[2, 0], 0, 2, 2),
        Err(LayoutError::OutOfOrder)
    );
    assert_eq!(
        validate_stride(5, &[0, 2, 4], 0, 2, 1),
        Err(LayoutError::IncompleteCoverage)
    );
    assert_eq!(
        validate_stride(5, &[1, 3], 1, 3, 2),
        Err(LayoutError::OutOfBounds)
    );
    assert_eq!(validate_stride(5, &[0, 2, 4], 0, 3, 2), Ok(vec![0, 2, 4]));
}

#[test]
fn zero_column_rows_keep_member_identity_without_element_cells() {
    let source = "fn main() -> void {\n\
                      let @m: Matrix<i64> = matrix_from_values(3, 0, []);\n\
                      let @v = matrix_rows(&mut m);\n\
                      let first = take_row(&mut v);\n\
                      let (left, right) = split_rows(move v, 1);\n\
                      abort();\n\
                  }\n";
    let run = execute(source);
    assert_eq!(aborted(&run), AbortReasonKind::SourceAbort);
    let first = view_with_indices(&run, &[0]);
    assert_eq!(first.rows, 1);
    assert_eq!(first.columns, 0);
    assert_eq!(first.source_rows, 3);
    let left = view_with_indices(&run, &[1]);
    let right = view_with_indices(&run, &[2]);
    assert_eq!(left.columns, 0);
    assert_eq!(right.columns, 0);
    assert_eq!(left.source, right.source);
}
