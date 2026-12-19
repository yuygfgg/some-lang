//! Full runtime acceptance for `examples/row_pipeline.lang` plus focused
//! element-projection coverage.
//!
//! The full example runs through the checked driver with its standard output.
//! The focused fixtures use raw MIR execution to inspect concrete loan failures.

#[path = "support/program.rs"]
pub mod program;

use std::collections::BTreeMap;

use program::body_id as body_of;
use some_lang::driver::{build_runtime_program, compile_source, CompiledProgram};
use some_lang::ids::{AllocationId, BodyId, CellId, FieldId, LoanOriginId, TypeDefId};
use some_lang::mir::BodyKind;
use some_lang::runtime::{
    AbortReasonKind, ExecutionLimits, ExecutionOutcome, Machine, ObservedValue, ResourceErrorKind,
    TraceEvent, TraceEventKind, TraceSink,
};

struct Run {
    outcome: ExecutionOutcome,
    trace: TraceSink,
    live: Vec<AllocationId>,
    observed: Vec<ObservedValue>,
}

fn execute_compiled(compiled: &CompiledProgram) -> Run {
    let runtime = build_runtime_program(compiled);
    let main = compiled
        .definitions
        .value("main")
        .expect("main declaration")
        .def_id;
    let body = *compiled.body_of.get(&main).expect("main body");
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(body);
    snapshot(&machine, outcome)
}

fn snapshot(machine: &Machine, outcome: ExecutionOutcome) -> Run {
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

fn execute(source: &str) -> Run {
    let compiled = compile_source("regression_matrix_full_runtime.lang", source)
        .unwrap_or_else(|diagnostics| panic!("expected compiled MIR, got {diagnostics:?}"));
    execute_compiled(&compiled)
}

fn execute_root(compiled: &CompiledProgram, body: BodyId) -> ExecutionOutcome {
    let runtime = build_runtime_program(compiled);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    machine.execute(body)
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

fn find_record(value: &ObservedValue, definition: TypeDefId) -> Option<&ObservedValue> {
    if let ObservedValue::Aggregate {
        shape:
            some_lang::runtime::AggregateShape::Record {
                definition: candidate,
                ..
            },
        ..
    } = value
    {
        if *candidate == definition {
            return Some(value);
        }
    }
    match value {
        ObservedValue::Aggregate { components, .. } => components
            .iter()
            .find_map(|component| find_record(component, definition)),
        ObservedValue::Array { elements, .. } | ObservedValue::Matrix { elements, .. } => elements
            .iter()
            .find_map(|element| find_record(element, definition)),
        ObservedValue::Box { payload, .. } => find_record(payload, definition),
        ObservedValue::Closure { fields, .. } => fields
            .iter()
            .find_map(|field| find_record(field, definition)),
        ObservedValue::GeneratorFrame { locals, .. } => locals
            .iter()
            .find_map(|local| find_record(local, definition)),
        _ => None,
    }
}

fn record_field(record: &ObservedValue, field: FieldId) -> &ObservedValue {
    let ObservedValue::Aggregate {
        shape: some_lang::runtime::AggregateShape::Record { fields, .. },
        components,
    } = record
    else {
        panic!("expected a record value, got {record:?}");
    };
    let index = fields
        .iter()
        .position(|(candidate, _)| *candidate == field)
        .unwrap_or_else(|| panic!("record has no field {field}"));
    &components[index]
}

fn entry_type(compiled: &CompiledProgram, name: &str) -> TypeDefId {
    // The compiler qualifies declarations when the example imports modules.
    let defs = &compiled.definitions;
    defs.type_names()
        .find_map(|(symbol, id)| {
            let local = defs.symbol_name(symbol)?.rsplit("::").next()?;
            (local == name && defs.type_def(id)?.span.file == compiled.file).then_some(id)
        })
        .unwrap_or_else(|| panic!("missing entry type {name}"))
}

fn field_id(compiled: &CompiledProgram, type_name: &str, field_name: &str) -> FieldId {
    compiled
        .definitions
        .field_by_name(entry_type(compiled, type_name), field_name)
        .unwrap_or_else(|| panic!("{type_name} has no field {field_name}"))
        .id
}

fn integer(value: &ObservedValue) -> i64 {
    match value {
        ObservedValue::Integer { bits, .. } => *bits as i64,
        other => panic!("expected an integer, got {other:?}"),
    }
}

#[derive(Debug)]
struct MatrixData {
    rows: u64,
    columns: u64,
    values: Vec<i64>,
}

fn collect_matrices(value: &ObservedValue, matrices: &mut Vec<MatrixData>) {
    if let ObservedValue::Matrix {
        rows,
        columns,
        elements,
        ..
    } = value
    {
        matrices.push(MatrixData {
            rows: *rows,
            columns: *columns,
            values: elements
                .iter()
                .map(|element| match element {
                    ObservedValue::Integer { bits, .. } => *bits as i64,
                    other => panic!("expected an integer matrix element, got {other:?}"),
                })
                .collect(),
        });
    }
    match value {
        ObservedValue::Aggregate { components, .. } => {
            for component in components {
                collect_matrices(component, matrices);
            }
        }
        ObservedValue::Array { elements, .. } => {
            for element in elements {
                collect_matrices(element, matrices);
            }
        }
        ObservedValue::Matrix { elements, .. } => {
            for element in elements {
                collect_matrices(element, matrices);
            }
        }
        ObservedValue::Box { payload, .. } => collect_matrices(payload, matrices),
        ObservedValue::Closure { fields, .. } => {
            for field in fields {
                collect_matrices(field, matrices);
            }
        }
        ObservedValue::GeneratorFrame { locals, .. } => {
            for local in locals {
                collect_matrices(local, matrices);
            }
        }
        _ => {}
    }
}

fn all_matrices(run: &Run) -> Vec<MatrixData> {
    let mut matrices = Vec::new();
    for value in &run.observed {
        collect_matrices(value, &mut matrices);
    }
    matrices
}

fn matrix_of_shape(run: &Run, rows: u64, columns: u64) -> MatrixData {
    let matrices = all_matrices(run);
    let mut matching = matrices
        .into_iter()
        .filter(|matrix| matrix.rows == rows && matrix.columns == columns);
    let matrix = matching.next().unwrap_or_else(|| {
        panic!("no {rows}x{columns} matrix in final state");
    });
    assert!(matching.next().is_none(), "multiple matching matrices");
    matrix
}

fn count(trace: &TraceSink, kind: TraceEventKind) -> u64 {
    trace.count(kind)
}

#[derive(Debug, Clone, Copy)]
struct SourceWrite {
    index: usize,
    cell: CellId,
    row: u64,
    column: u64,
    source_row: u64,
    origin: LoanOriginId,
}

#[derive(Debug, Clone, Copy)]
struct ElementBorrow {
    index: usize,
    cell: CellId,
    row: u64,
    column: u64,
    source_row: u64,
}

fn source_writes(trace: &TraceSink) -> Vec<SourceWrite> {
    trace
        .events()
        .iter()
        .enumerate()
        .filter_map(|(index, event)| match event {
            TraceEvent::SourceCellWritten {
                cell,
                row,
                column,
                source_row,
                origin,
                ..
            } => Some(SourceWrite {
                index,
                cell: *cell,
                row: *row,
                column: *column,
                source_row: *source_row,
                origin: *origin,
            }),
            _ => None,
        })
        .collect()
}

fn element_borrows(trace: &TraceSink) -> Vec<ElementBorrow> {
    trace
        .events()
        .iter()
        .enumerate()
        .filter_map(|(index, event)| match event {
            TraceEvent::ElementBorrowed {
                cell,
                row,
                column,
                source_row,
                ..
            } => Some(ElementBorrow {
                index,
                cell: *cell,
                row: *row,
                column: *column,
                source_row: *source_row,
            }),
            _ => None,
        })
        .collect()
}

#[test]
fn full_row_pipeline_executes_with_standard_output_and_a_concrete_trace() {
    let compiled = compile_source(
        "row_pipeline.lang",
        include_str!("../examples/row_pipeline.lang"),
    )
    .unwrap_or_else(|diagnostics| {
        panic!("row_pipeline must lower and type-check: {diagnostics:?}")
    });
    let checked = some_lang::driver::check_main(compiled, &Default::default()).unwrap();
    let compiled = &checked.program;
    let mut run = None;
    let outcome = some_lang::driver::execute_checked_with_observer(
        &checked,
        ExecutionLimits::unlimited(),
        |machine, result| {
            if let Some(result) = result {
                run = Some(snapshot(machine, result.clone()));
            }
        },
    );
    let run = run.unwrap_or_else(|| panic!("{outcome:?}"));

    match &run.outcome {
        ExecutionOutcome::Returned { .. } => {}
        other => panic!("row_pipeline did not return normally: {other:?}"),
    }
    assert_eq!(
        output(&run),
        include_bytes!("../examples/row_pipeline.stdout").as_slice(),
        "stdout must match byte for byte"
    );

    // `main` destroys the Report before returning. Execute `run_pipeline` as a
    // second root to observe the complete returned Report, then read the matrix
    // and audit from that concrete value.
    let report_run = execute_root(compiled, body_of(compiled, "run_pipeline"));
    let report_value = match &report_run {
        ExecutionOutcome::Returned { value, .. } => value,
        other => panic!("run_pipeline did not return normally: {other:?}"),
    };
    let mut report_matrices = Vec::new();
    collect_matrices(report_value, &mut report_matrices);
    let matrix = report_matrices
        .into_iter()
        .find(|matrix| matrix.rows == 5 && matrix.columns == 4)
        .expect("returned Report contains the final matrix");
    assert_eq!(
        matrix.values,
        vec![15, 14, 19, 26, 24, 38, 34, 28, 19, 30, 43, 58, 72, 62, 50, 36, 27, 46, 67, 90,]
    );

    // Audit values are read from the returned report's concrete Audit record.
    let audit_def = entry_type(compiled, "Audit");
    let audit = find_record(report_value, audit_def).expect("returned Audit record is observable");
    let routed = integer(record_field(audit, field_id(compiled, "Audit", "routed")));
    let zipped_pairs = integer(record_field(
        audit,
        field_id(compiled, "Audit", "zipped_pairs"),
    ));
    let fallbacks = integer(record_field(
        audit,
        field_id(compiled, "Audit", "layout_fallbacks"),
    ));
    let a_stats = record_field(audit, field_id(compiled, "Audit", "a"));
    let b_stats = record_field(audit, field_id(compiled, "Audit", "b"));
    let a_writes = integer(record_field(
        a_stats,
        field_id(compiled, "GroupStats", "writes"),
    ));
    let b_writes = integer(record_field(
        b_stats,
        field_id(compiled, "GroupStats", "writes"),
    ));
    let a_total = integer(record_field(
        a_stats,
        field_id(compiled, "GroupStats", "total"),
    ));
    let b_total = integer(record_field(
        b_stats,
        field_id(compiled, "GroupStats", "total"),
    ));
    assert_eq!(routed, 5);
    assert_eq!(zipped_pairs, 8);
    assert_eq!(fallbacks, 1);
    assert_eq!(a_writes, 12);
    assert_eq!(b_writes, 8);
    assert_eq!(a_total, 454);
    assert_eq!(b_total, 344);
    assert_eq!(a_total + b_total, 798);

    // The classifier is the only closure invoked exactly five times.
    let mut call_counts: BTreeMap<BodyId, usize> = BTreeMap::new();
    for event in run.trace.events() {
        if let TraceEvent::Call { callee, .. } = event {
            *call_counts.entry(*callee).or_default() += 1;
        }
    }
    let closure_bodies = compiled
        .bodies
        .iter()
        .filter(|body| body.kind == BodyKind::Closure)
        .map(|body| body.id)
        .collect::<Vec<_>>();
    let classifiers = closure_bodies
        .iter()
        .filter(|body| call_counts.get(body).copied() == Some(5))
        .count();
    assert_eq!(classifiers, 1, "exactly one closure must run five times");

    // Zip yields eight pairs, and its children yield 17 cells (16 paired plus
    // the unmatched ninth left projection).
    let zip_body = body_of(compiled, "zip");
    let zip_suspensions = run
        .trace
        .events()
        .iter()
        .filter(|event| {
            matches!(
                event,
                TraceEvent::Suspension { body, .. } if *body == zip_body
            )
        })
        .count();
    assert_eq!(zip_suspensions, 8);

    // Two swap writes plus twenty calibration writes.
    let writes = source_writes(&run.trace);
    assert_eq!(writes.len(), 22);
    assert_eq!(count(&run.trace, TraceEventKind::SourceCellWritten), 22);
    let swaps = &writes[..2];
    assert_eq!(swaps[0].row, 0);
    assert_eq!(swaps[0].column, 0);
    assert_eq!(swaps[0].source_row, 0);
    assert_eq!(swaps[1].row, 0);
    assert_eq!(swaps[1].column, 0);
    assert_eq!(swaps[1].source_row, 1);
    assert_ne!(swaps[0].cell, swaps[1].cell);
    let calibration = &writes[2..];
    assert_eq!(calibration.len(), 20);
    assert_ne!(
        swaps[0].origin, calibration[0].origin,
        "swap call sites and calibration call sites keep distinct static origins"
    );
    let tail = &calibration[calibration.len() - 4..];
    assert_eq!(
        tail.iter().map(|write| write.column).collect::<Vec<_>>(),
        vec![0, 1, 2, 3]
    );
    assert!(tail.iter().all(|write| write.row == 2));
    assert!(tail.iter().all(|write| write.source_row == 4));
    assert!(tail.iter().all(|write| calibration
        .iter()
        .any(|earlier| earlier.index < write.index)));
    // The previously yielded, unprocessed tail cell is revisited and becomes 27.
    assert_eq!(matrix.values[16], 27);

    // The ninth zip attempt borrows the unmatched left cell but writes nothing.
    let ninth_candidates = element_borrows(&run.trace)
        .into_iter()
        .filter(|borrow| borrow.row == 2 && borrow.column == 0 && borrow.source_row == 4)
        .collect::<Vec<_>>();
    assert_eq!(
        ninth_candidates.len(),
        2,
        "ninth projection plus tail reborrow"
    );
    let unmatched = ninth_candidates[0];
    let tail_reborrow = ninth_candidates[1];
    assert!(
        unmatched.index < tail_reborrow.index,
        "the unmatched projection is created before the tail reborrow"
    );
    assert!(
        writes
            .iter()
            .filter(|write| write.cell == unmatched.cell)
            .all(|write| write.index > tail_reborrow.index),
        "the unmatched projection is destroyed without a calibration write"
    );
    assert!(
        tail_reborrow.index > unmatched.index,
        "the tail reborrows the view only after the unmatched child ends"
    );

    // Layout conversion trace: one rejected candidate keeps its table, and the
    // two successful conversions release their compacted membership tables.
    let conversions = run
        .trace
        .events()
        .iter()
        .enumerate()
        .filter_map(|(index, event)| match event {
            TraceEvent::RowLayoutConverted {
                group,
                accepted,
                table,
                released,
            } => Some((index, *group, *accepted, *table, *released)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(conversions.len(), 3);
    let rejected = conversions
        .iter()
        .filter(|(_, _, accepted, _, _)| !*accepted)
        .collect::<Vec<_>>();
    assert_eq!(rejected.len(), 1);
    let (rejected_index, _, _, rejected_table, rejected_released) = rejected[0];
    assert!(
        rejected_table.is_some(),
        "failed conversion retained its table"
    );
    assert_eq!(*rejected_released, None);
    let rejected_table = rejected_table.expect("retained table");
    let released_after_rejection = run.trace.events().iter().enumerate().any(|(index, event)| {
        matches!(
            event,
            TraceEvent::IndexTableReleased { allocation, .. }
                if *allocation == rejected_table && index > *rejected_index
        )
    });
    assert!(
        released_after_rejection,
        "the original view's table is released only when it is later compacted"
    );
    let accepted = conversions
        .iter()
        .filter(|(_, _, accepted, _, _)| *accepted)
        .collect::<Vec<_>>();
    assert_eq!(accepted.len(), 2);
    for (_, _, _, table, released) in accepted {
        assert!(table.is_some());
        assert_eq!(*released, *table);
        let released_table = released.expect("released table");
        assert!(run.trace.events().iter().any(|event| {
            matches!(
                event,
                TraceEvent::IndexTableReleased { allocation, .. }
                    if *allocation == released_table
            )
        }));
        assert!(!run.live.contains(&released_table));
    }
}

#[test]
fn element_mut_writes_the_exact_source_cell_after_stride_compaction() {
    let source = "fn main() -> void {\n\
                      let @m: Matrix<i64> = matrix_from_values(3, 2, [1, 2, 3, 4, 5, 6]);\n\
                      let @v = matrix_rows(&mut m);\n\
                      let compact = match (try_row_layout(move v, RowLayout { first: 0, count: 3, step: 1 })) {\n\
                          Result::Ok(value) => move value,\n\
                          Result::Err((original, error)) => { drop error; move original },\n\
                      };\n\
                      v = move compact;\n\
                      let cell = element_mut(&mut v, 1, 1);\n\
                      *cell = 99;\n\
                      drop cell;\n\
                      abort();\n\
                  }\n";
    let run = execute(source);
    assert_eq!(aborted(&run), AbortReasonKind::SourceAbort);
    let matrix = matrix_of_shape(&run, 3, 2);
    assert_eq!(matrix.values, vec![1, 2, 3, 99, 5, 6]);
    let writes = source_writes(&run.trace);
    assert_eq!(writes.len(), 1);
    assert_eq!(writes[0].row, 1);
    assert_eq!(writes[0].column, 1);
    assert_eq!(writes[0].source_row, 1);
    assert_eq!(writes[0].cell, unmatched_cell(&run, 1, 1, 1));
    let conversions = run
        .trace
        .events()
        .iter()
        .filter(|event| matches!(event, TraceEvent::RowLayoutConverted { accepted: true, .. }))
        .count();
    assert_eq!(conversions, 1);
}

fn unmatched_cell(run: &Run, row: u64, column: u64, source_row: u64) -> CellId {
    element_borrows(&run.trace)
        .into_iter()
        .find(|borrow| {
            borrow.row == row && borrow.column == column && borrow.source_row == source_row
        })
        .unwrap_or_else(|| panic!("no element borrow for ({row}, {column})"))
        .cell
}

#[test]
fn element_mut_bounds_fail_for_empty_and_zero_column_views() {
    for (rows, columns, values) in [(0_u64, 3_u64, "[]"), (3, 0, "[]")] {
        let source = format!(
            "fn main() -> void {{\n\
                 let @m: Matrix<i64> = matrix_from_values({rows}, {columns}, {values});\n\
                 let @v = matrix_rows(&mut m);\n\
                 let cell = element_mut(&mut v, 0, 0);\n\
                 drop cell;\n\
                 abort();\n\
             }}\n"
        );
        let run = execute(&source);
        assert_eq!(aborted(&run), AbortReasonKind::BoundsFailure);
        assert_eq!(count(&run.trace, TraceEventKind::SourceCellWritten), 0);
    }
}

#[test]
fn element_mut_edge_shapes_write_the_last_logical_cell() {
    for (rows, columns, initial, source_values, row, column, index, replacement) in [
        (
            1_u64,
            4_u64,
            vec![10_i64, 20, 30, 40],
            "[10, 20, 30, 40]",
            0_u64,
            3_u64,
            3_usize,
            49_i64,
        ),
        (
            3,
            3,
            vec![1_i64, 2, 3, 4, 5, 6, 7, 8, 9],
            "[1, 2, 3, 4, 5, 6, 7, 8, 9]",
            2,
            2,
            8,
            99,
        ),
        (
            5,
            1,
            vec![1_i64, 2, 3, 4, 5],
            "[1, 2, 3, 4, 5]",
            4,
            0,
            4,
            50,
        ),
    ] {
        let source = format!(
            "fn main() -> void {{\n\
                 let @m: Matrix<i64> = matrix_from_values({rows}, {columns}, {source_values});\n\
                 let @v = matrix_rows(&mut m);\n\
                 let cell = element_mut(&mut v, {row}, {column});\n\
                 *cell = {replacement};\n\
                 drop cell;\n\
                 abort();\n\
             }}\n"
        );
        let run = execute(&source);
        assert_eq!(aborted(&run), AbortReasonKind::SourceAbort);
        let matrix = matrix_of_shape(&run, rows, columns);
        let mut expected = initial;
        expected[index] = replacement;
        assert_eq!(matrix.values, expected);
        let writes = source_writes(&run.trace);
        assert_eq!(writes.len(), 1);
        assert_eq!(writes[0].row, row);
        assert_eq!(writes[0].column, column);
        assert_eq!(writes[0].source_row, row);
    }
}

#[test]
fn separate_groups_may_hold_live_element_loans_simultaneously() {
    for at in [1_usize, 3] {
        let source = format!(
            "fn main() -> void {{\n\
                 let @m: Matrix<i64> = matrix_from_values(4, 1, [1, 2, 3, 4]);\n\
                 let v = matrix_rows(&mut m);\n\
                 let (left, right) = split_rows(move v, {at});\n\
                 let @a = move left;\n\
                 let @b = move right;\n\
                 let first = element_mut(&mut a, 0, 0);\n\
                 let second = element_mut(&mut b, 0, 0);\n\
                 *first = 10;\n\
                 *second = 20;\n\
                 drop first;\n\
                 drop second;\n\
                 abort();\n\
             }}\n"
        );
        let run = execute(&source);
        assert_eq!(aborted(&run), AbortReasonKind::SourceAbort);
        let matrix = matrix_of_shape(&run, 4, 1);
        let mut expected = vec![1, 2, 3, 4];
        expected[0] = 10;
        expected[at] = 20;
        assert_eq!(matrix.values, expected);
        assert_eq!(source_writes(&run.trace).len(), 2);
    }
}

#[test]
fn live_element_loans_in_one_group_block_other_indices_until_they_end() {
    let conflicting = "fn main() -> void {\n\
                            let @m: Matrix<i64> = matrix_from_values(2, 2, [1, 2, 3, 4]);\n\
                            let @v = matrix_rows(&mut m);\n\
                            let first = element_mut(&mut v, 0, 0);\n\
                            let second = element_mut(&mut v, 0, 1);\n\
                            *first = 10;\n\
                            *second = 20;\n\
                        }\n";
    let run = execute(conflicting);
    assert_eq!(violation(&run), ResourceErrorKind::ExclusiveConflict);

    let sequential = "fn main() -> void {\n\
                          let @m: Matrix<i64> = matrix_from_values(2, 2, [1, 2, 3, 4]);\n\
                          let @v = matrix_rows(&mut m);\n\
                          let first = element_mut(&mut v, 0, 0);\n\
                          *first = 10;\n\
                          drop first;\n\
                          let second = element_mut(&mut v, 0, 1);\n\
                          *second = 20;\n\
                          drop second;\n\
                          abort();\n\
                      }\n";
    let run = execute(sequential);
    assert_eq!(aborted(&run), AbortReasonKind::SourceAbort);
    let matrix = matrix_of_shape(&run, 2, 2);
    assert_eq!(matrix.values, vec![10, 20, 3, 4]);
    assert_eq!(source_writes(&run.trace).len(), 2);
}

#[test]
fn dropping_a_view_with_a_live_element_loan_is_rejected() {
    let source = "fn main() -> void {\n\
                      let @m: Matrix<i64> = matrix_from_values(2, 2, [1, 2, 3, 4]);\n\
                      let @v = matrix_rows(&mut m);\n\
                      let cell = element_mut(&mut v, 0, 0);\n\
                      drop v;\n\
                      drop cell;\n\
                  }\n";
    let run = execute(source);
    assert_eq!(violation(&run), ResourceErrorKind::ExternalSurvivor);
}

#[test]
fn recombination_requires_conflicting_element_loans_to_end_first() {
    let blocked = "fn main() -> void {\n\
                       let @m: Matrix<i64> = matrix_from_values(2, 2, [1, 2, 3, 4]);\n\
                       let v = matrix_rows(&mut m);\n\
                       let (left, right) = split_rows(move v, 1);\n\
                       let @a = move left;\n\
                       let b = move right;\n\
                       let cell = element_mut(&mut a, 0, 0);\n\
                       let @whole = recombine_rows(move a, move b);\n\
                       *cell = 11;\n\
                   }\n";
    let run = execute(blocked);
    assert_eq!(violation(&run), ResourceErrorKind::MoveBlockedByLoan);

    let allowed = "fn main() -> void {\n\
                       let @m: Matrix<i64> = matrix_from_values(2, 2, [1, 2, 3, 4]);\n\
                       let v = matrix_rows(&mut m);\n\
                       let (left, right) = split_rows(move v, 1);\n\
                       let @a = move left;\n\
                       let b = move right;\n\
                       let cell = element_mut(&mut a, 0, 0);\n\
                       *cell = 11;\n\
                       drop cell;\n\
                       let @whole = recombine_rows(move a, move b);\n\
                       drop whole;\n\
                       abort();\n\
                   }\n";
    let run = execute(allowed);
    assert_eq!(aborted(&run), AbortReasonKind::SourceAbort);
    let matrix = matrix_of_shape(&run, 2, 2);
    assert_eq!(matrix.values, vec![11, 2, 3, 4]);
}

#[test]
fn failed_layout_returns_an_index_table_view_that_element_mut_can_still_use() {
    let source = "fn main() -> void {\n\
                      let @m: Matrix<i64> = matrix_from_values(3, 2, [1, 2, 3, 4, 5, 6]);\n\
                      let v = matrix_rows(&mut m);\n\
                      let (prefix, rest) = split_rows(move v, 2);\n\
                      drop rest;\n\
                      match (try_row_layout(move prefix, RowLayout { first: 0, count: 2, step: 2 })) {\n\
                          Result::Ok(value) => { drop value; abort(); },\n\
                          Result::Err((original, error)) => {\n\
                              drop error;\n\
                              let @restored = move original;\n\
                              let cell = element_mut(&mut restored, 1, 1);\n\
                              *cell = 42;\n\
                              drop cell;\n\
                              abort();\n\
                          },\n\
                      }\n\
                  }\n";
    let run = execute(source);
    assert_eq!(aborted(&run), AbortReasonKind::SourceAbort);
    let matrix = matrix_of_shape(&run, 3, 2);
    assert_eq!(matrix.values, vec![1, 2, 3, 42, 5, 6]);
    let conversions = run
        .trace
        .events()
        .iter()
        .filter_map(|event| match event {
            TraceEvent::RowLayoutConverted {
                accepted,
                table,
                released,
                ..
            } => Some((*accepted, *table, *released)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(conversions.len(), 1);
    let (accepted, table, released) = conversions[0];
    assert!(!accepted);
    assert!(table.is_some());
    assert_eq!(released, None);
    let table = table.expect("retained table");
    assert!(run.live.contains(&table));
    assert_eq!(source_writes(&run.trace).len(), 1);
}
