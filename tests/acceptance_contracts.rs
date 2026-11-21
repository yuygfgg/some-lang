//! Plan 15.3/15.4 acceptance assertions that were not previously explicit.
//!
//! These tests use only the compiler driver and public runtime APIs. They
//! execute the matrix example without the abstract checker so the concrete
//! trace is the oracle, and they exercise the solver plus source-level
//! initialization/reference negatives.

mod support;

use std::collections::{BTreeMap, BTreeSet};

use some_lang::analysis::{
    analyze_body, analyze_program, definitely_full, prepare_body_shape, AnalysisLimits,
    ContextShape, PreparedBodyShapeTable, ProgramAnalysis, RoleAllocator,
};
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{build_runtime_program, check_main, compile_mir_test_source, CompiledProgram};
use some_lang::ids::{
    AllocationId, BlockId, BodyId, CallSiteId, CellId, FieldId, LoanInstanceId, LoanOriginId,
    ProgramPoint, SignatureId, SlotId, StorageRoleId,
};
use some_lang::mir::{
    BodyKind, CallArgument, CallTarget, CleanupReason, Operand, Projection, TypedBody,
};
use some_lang::runtime::{
    AllocationKind, ExecutionLimits, ExecutionOutcome, Machine, ObservedValue, ResourceErrorKind,
    RuntimeValue, TraceEvent, TraceEventKind, TraceSink,
};
use some_lang::types::definitions::Definitions as TypeDefinitions;
use some_lang::types::{IntType, ParameterContract, RefMode};
use support::mir_builder::ProgramBuilder;

struct Run {
    outcome: ExecutionOutcome,
    trace: TraceSink,
    live: Vec<(AllocationId, AllocationKind)>,
    observed: Vec<ObservedValue>,
}

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_mir_test_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected compiled MIR, got {diagnostics:?}"))
}

fn body_of(compiled: &CompiledProgram, name: &str) -> BodyId {
    let definition = compiled
        .definitions
        .value(name)
        .unwrap_or_else(|| panic!("missing value {name}"));
    *compiled
        .body_of
        .get(&definition.def_id)
        .unwrap_or_else(|| panic!("missing body for {name}"))
}

fn prepare_all(program: &CompiledProgram) -> PreparedBodyShapeTable {
    let mut allocator = RoleAllocator::new();
    let mut prepared = PreparedBodyShapeTable::new();
    let bodies: BTreeMap<BodyId, &TypedBody> =
        program.bodies.iter().map(|body| (body.id, body)).collect();
    let declared: BTreeMap<BodyId, SignatureId> = program
        .body_of
        .iter()
        .filter_map(|(definition, body)| {
            program
                .definitions
                .signature_for(*definition)
                .map(|signature| (*body, signature.id))
        })
        .collect();
    for (body_id, body) in bodies {
        let adjusted = declared
            .get(&body_id)
            .copied()
            .filter(|signature| *signature != body.signature)
            .map(|signature| {
                let mut clone = body.clone();
                clone.signature = signature;
                clone
            });
        let input = adjusted.as_ref().unwrap_or(body);
        prepared.insert(
            prepare_body_shape(input, &program.types, &program.definitions, &mut allocator)
                .unwrap(),
        );
    }
    prepared
}

fn analyze_source_root(
    program: &mut CompiledProgram,
    root: BodyId,
    limits: &AnalysisLimits,
) -> ProgramAnalysis {
    let prepared = prepare_all(program);
    let bodies: BTreeMap<BodyId, TypedBody> = program
        .bodies
        .iter()
        .map(|body| (body.id, body.clone()))
        .collect();
    let definitions = program.definitions.clone();
    analyze_program(
        root,
        &bodies,
        &prepared,
        &mut program.types,
        &definitions,
        limits,
    )
    .unwrap_or_else(|failure| panic!("analysis failed: {failure:?}"))
}

fn analyze_test_program(
    program: support::mir_builder::TestProgram,
    root: BodyId,
    limits: &AnalysisLimits,
) -> ProgramAnalysis {
    let bodies: BTreeMap<BodyId, TypedBody> = program
        .bodies
        .iter()
        .map(|body| (body.id, body.clone()))
        .collect();
    let mut allocator = RoleAllocator::new();
    let mut prepared = PreparedBodyShapeTable::new();
    let definitions = TypeDefinitions::new();
    for body in bodies.values() {
        prepared.insert(
            prepare_body_shape(body, &program.types, &definitions, &mut allocator).unwrap(),
        );
    }
    let mut types = program.types;
    analyze_program(root, &bodies, &prepared, &mut types, &definitions, limits)
        .unwrap_or_else(|failure| panic!("analysis failed: {failure:?}"))
}

fn contexts_for_body(analysis: &ProgramAnalysis, body: BodyId) -> Vec<some_lang::ids::ContextId> {
    analysis
        .contexts
        .iter()
        .filter(|(_, data)| data.key().body == body)
        .map(|(context, _)| context)
        .collect()
}

fn point(block: BlockId, operation: u32) -> ProgramPoint {
    ProgramPoint::new(block, operation)
}

fn slot(raw: u32) -> SlotId {
    SlotId::from_u32(raw)
}

fn storage(raw: u32) -> StorageRoleId {
    StorageRoleId::from_u32(raw)
}

fn execute_compiled(compiled: &CompiledProgram) -> Run {
    let runtime = build_runtime_program(compiled);
    let main = body_of(compiled, "main");
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(main);
    let live = machine
        .storage()
        .iter_allocations()
        .filter(|(_, allocation)| allocation.live)
        .map(|(id, allocation)| (id, allocation.kind))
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

fn execute_source(name: &str, source: &str) -> Run {
    execute_compiled(&compile(name, source))
}

fn rejected(name: &str, source: &str) -> Vec<Diagnostic> {
    let program = compile(name, source);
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

fn accepted(name: &str, source: &str) {
    let program = compile(name, source);
    if let Err(diagnostics) = check_main(program, &AnalysisLimits::default()) {
        panic!("expected `{name}` to be accepted, got {diagnostics:?}");
    }
}

fn violation(run: &Run) -> ResourceErrorKind {
    match &run.outcome {
        ExecutionOutcome::ResourceViolation { violation, .. } => violation.kind,
        other => panic!("expected a resource violation, got {other:?}"),
    }
}

fn execute_root(compiled: &CompiledProgram, name: &str) -> ExecutionOutcome {
    let runtime = build_runtime_program(compiled);
    let body = body_of(compiled, name);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    machine.execute(body)
}

fn find_matrix(value: &ObservedValue, rows: u64, columns: u64) -> Option<Vec<i64>> {
    if let ObservedValue::Matrix {
        rows: found_rows,
        columns: found_columns,
        elements,
        ..
    } = value
    {
        if *found_rows == rows && *found_columns == columns {
            return Some(
                elements
                    .iter()
                    .map(|element| match element {
                        ObservedValue::Integer { bits, .. } => *bits as i64,
                        other => panic!("expected an integer matrix element, got {other:?}"),
                    })
                    .collect(),
            );
        }
    }
    match value {
        ObservedValue::Aggregate { components, .. } => components
            .iter()
            .find_map(|component| find_matrix(component, rows, columns)),
        ObservedValue::Array { elements, .. } | ObservedValue::Matrix { elements, .. } => elements
            .iter()
            .find_map(|element| find_matrix(element, rows, columns)),
        ObservedValue::Box { payload, .. } => find_matrix(payload, rows, columns),
        ObservedValue::Closure { fields, .. } => fields
            .iter()
            .find_map(|field| find_matrix(field, rows, columns)),
        ObservedValue::GeneratorFrame { locals, .. } => locals
            .iter()
            .find_map(|local| find_matrix(local, rows, columns)),
        _ => None,
    }
}

#[derive(Debug, Clone, Copy)]
struct SourceWrite {
    index: usize,
    cell: CellId,
    origin: LoanOriginId,
}

#[derive(Debug, Clone, Copy)]
struct ElementBorrow {
    index: usize,
    cell: CellId,
    row: u64,
    column: u64,
    source_row: u64,
    origin: LoanOriginId,
    loan: LoanInstanceId,
}

fn source_writes(trace: &TraceSink) -> Vec<SourceWrite> {
    trace
        .events()
        .iter()
        .enumerate()
        .filter_map(|(index, event)| match event {
            TraceEvent::SourceCellWritten { cell, origin, .. } => Some(SourceWrite {
                index,
                cell: *cell,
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
                loan,
                cell,
                row,
                column,
                source_row,
                origin,
                ..
            } => Some(ElementBorrow {
                index,
                cell: *cell,
                row: *row,
                column: *column,
                source_row: *source_row,
                origin: *origin,
                loan: *loan,
            }),
            _ => None,
        })
        .collect()
}

fn call_positions(trace: &TraceSink, callee: BodyId) -> Vec<usize> {
    trace
        .events()
        .iter()
        .enumerate()
        .filter_map(|(index, event)| match event {
            TraceEvent::Call { callee: body, .. } if *body == callee => Some(index),
            _ => None,
        })
        .collect()
}

fn is_suspension(event: &TraceEvent) -> bool {
    matches!(event, TraceEvent::Suspension { .. })
}

#[test]
fn row_pipeline_layout_classifier_zip_and_authority_trace_is_explicit() {
    let compiled = compile(
        "row_pipeline.lang",
        include_str!("../examples/row_pipeline.lang"),
    );
    let run = execute_compiled(&compiled);
    assert!(
        matches!(run.outcome, ExecutionOutcome::Returned { .. }),
        "row_pipeline must return normally, got {:?}",
        run.outcome
    );
    let events = run.trace.events();

    // The classifier is the unique closure invoked five times. Every element
    // access and source write happens only after all five routing calls.
    let closures = compiled
        .bodies
        .iter()
        .filter(|body| body.kind == BodyKind::Closure)
        .map(|body| body.id)
        .collect::<Vec<_>>();
    let classifiers = closures
        .iter()
        .copied()
        .filter(|body| call_positions(&run.trace, *body).len() == 5)
        .collect::<Vec<_>>();
    assert_eq!(classifiers.len(), 1, "exactly one closure runs five times");
    let classifier = classifiers[0];
    let classifier_calls = call_positions(&run.trace, classifier);
    assert_eq!(classifier_calls.len(), 5);
    let first_element = events
        .iter()
        .position(|event| matches!(event, TraceEvent::ElementBorrowed { .. }))
        .expect("row pipeline borrows at least one element");
    assert!(
        classifier_calls.iter().all(|call| *call < first_element),
        "routing must finish before the first element access"
    );
    for (index, event) in events.iter().enumerate() {
        if matches!(
            event,
            TraceEvent::ElementBorrowed { .. } | TraceEvent::SourceCellWritten { .. }
        ) {
            let prior_classifier_calls = classifier_calls
                .iter()
                .filter(|call| **call < index)
                .count();
            assert_eq!(
                prior_classifier_calls, 5,
                "indexing or writing at event {index} must not invoke the classifier again"
            );
        }
    }

    // The first conversion fails and keeps its index table. The same group's
    // later successful conversion releases exactly that table.
    let conversions = events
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
    let (rejected_index, rejected_group, rejected_accepted, rejected_table, rejected_released) =
        conversions[0];
    assert!(
        !rejected_accepted,
        "the first layout conversion must return the original view with an error"
    );
    assert_eq!(rejected_released, None);
    let rejected_table = rejected_table.expect("a failed conversion retains its index table");
    assert!(
        !events[..=rejected_index].iter().any(|event| matches!(
            event,
            TraceEvent::IndexTableReleased { allocation, .. } if *allocation == rejected_table
        )),
        "the failed conversion must not release its table"
    );
    let recovery = conversions
        .iter()
        .skip(1)
        .find(|(_, group, accepted, table, _)| {
            *accepted && *group == rejected_group && *table == Some(rejected_table)
        })
        .expect("the original view is later converted successfully");
    assert_eq!(recovery.4, Some(rejected_table));

    let accepted = conversions
        .iter()
        .filter(|(_, _, accepted, _, _)| *accepted)
        .collect::<Vec<_>>();
    assert_eq!(accepted.len(), 2);
    for (index, group, _, table, released) in accepted {
        let table = table.expect("a successful conversion names its source table");
        assert_eq!(*released, Some(table));
        let allocated_group = events
            .iter()
            .find_map(|event| match event {
                TraceEvent::IndexTableAllocated {
                    allocation,
                    group: owner,
                    ..
                } if *allocation == table => Some(*owner),
                _ => None,
            })
            .expect("the converted table was allocated");
        assert_eq!(allocated_group, *group);
        let release_index = events
            .iter()
            .enumerate()
            .find_map(|(position, event)| match event {
                TraceEvent::IndexTableReleased {
                    allocation,
                    group: owner,
                } if *allocation == table && *owner == *group => Some(position),
                _ => None,
            })
            .expect("successful conversion emits a release event");
        assert!(
            release_index < *index,
            "the table is released as part of the successful conversion"
        );
        assert!(
            !run.live.iter().any(|(id, _)| *id == table),
            "a released membership table is not live"
        );
    }
    let live_tables = run
        .live
        .iter()
        .filter(|(_, kind)| *kind == AllocationKind::IndexTable)
        .count();
    assert_eq!(
        live_tables, 0,
        "the final live membership-table count is zero"
    );

    // Every source-cell write is authorized by an earlier borrow holding the
    // same exact cell under the same static projection origin.
    let writes = source_writes(&run.trace);
    let borrows = element_borrows(&run.trace);
    assert_eq!(writes.len(), 22);
    for write in &writes {
        let borrow = borrows
            .iter()
            .rfind(|borrow| {
                borrow.index < write.index
                    && borrow.cell == write.cell
                    && borrow.origin == write.origin
            })
            .unwrap_or_else(|| {
                panic!(
                    "source write at event {} to cell {} has no matching held borrow",
                    write.index, write.cell
                )
            });
        assert!(
            !events[borrow.index + 1..write.index]
                .iter()
                .any(|event| matches!(
                    event,
                    TraceEvent::BorrowEnded { loan } if *loan == borrow.loan
                )),
            "the authorizing loan for event {} ended before the write",
            write.index
        );
    }

    // The ninth zip attempt runs the left step first, suspends the left child,
    // then runs the right step which completes. No later suspension occurs.
    let step_closures = closures
        .iter()
        .copied()
        .filter(|body| call_positions(&run.trace, *body).len() == 9)
        .collect::<Vec<_>>();
    assert_eq!(
        step_closures.len(),
        2,
        "zip's two ordinary step closures run nine times each"
    );
    let first_call = |body: BodyId| call_positions(&run.trace, body)[0];
    let (left_step, right_step) = if first_call(step_closures[0]) < first_call(step_closures[1]) {
        (step_closures[0], step_closures[1])
    } else {
        (step_closures[1], step_closures[0])
    };
    let left_calls = call_positions(&run.trace, left_step);
    let right_calls = call_positions(&run.trace, right_step);
    assert_eq!(left_calls.len(), 9);
    assert_eq!(right_calls.len(), 9);
    let ninth_left = left_calls[8];
    let ninth_right = right_calls[8];
    assert!(
        ninth_left < ninth_right,
        "the ninth attempt resumes the left child before the right child"
    );
    let suspensions = events
        .iter()
        .enumerate()
        .filter_map(|(index, event)| is_suspension(event).then_some(index))
        .collect::<Vec<_>>();
    let between = suspensions
        .iter()
        .filter(|index| **index > ninth_left && **index < ninth_right)
        .collect::<Vec<_>>();
    assert_eq!(
        between.len(),
        1,
        "the left child yields and suspends before the right child is resumed"
    );
    let last_suspension = *suspensions.last().expect("generators suspend");
    assert!(
        last_suspension < ninth_right,
        "the right child completes without a ninth suspension, so the left child is the last suspended child"
    );

    let ninth_candidates = borrows
        .iter()
        .filter(|borrow| borrow.row == 2 && borrow.column == 0 && borrow.source_row == 4)
        .collect::<Vec<_>>();
    assert_eq!(
        ninth_candidates.len(),
        2,
        "ninth projection plus tail reborrow"
    );
    let unmatched = ninth_candidates[0];
    let tail = ninth_candidates[1];
    assert!(
        unmatched.index > ninth_left && unmatched.index < ninth_right,
        "the unmatched left projection is created by the left step"
    );
    assert!(
        !writes
            .iter()
            .any(|write| write.cell == unmatched.cell && write.index < tail.index),
        "the unmatched left projection is cleaned without a calibration write"
    );
    assert!(
        tail.index > ninth_right,
        "the tail reborrow happens after zip completes the pair attempt"
    );
    assert!(
        events[unmatched.index + 1..tail.index]
            .iter()
            .any(|event| matches!(event, TraceEvent::Cleanup { .. })),
        "the unmatched left projection is cleaned before the tail reborrows the cell"
    );

    let outcome = execute_root(&compiled, "run_pipeline");
    let report = match &outcome {
        ExecutionOutcome::Returned { value, .. } => value,
        other => panic!("run_pipeline did not return normally: {other:?}"),
    };
    let matrix = find_matrix(report, 5, 4).expect("the returned Report contains the matrix");
    assert_eq!(
        matrix,
        vec![15, 14, 19, 26, 24, 38, 34, 28, 19, 30, 43, 58, 72, 62, 50, 36, 27, 46, 67, 90,],
        "the tail revisits the unprocessed source cell and writes 27"
    );
    assert_eq!(matrix[16], 27);
}

#[test]
fn recombined_groups_allow_a_fresh_full_view_without_rerunning_the_classifier() {
    let compiled = compile(
        "row_pipeline.lang",
        include_str!("../examples/row_pipeline.lang"),
    );
    let run = execute_compiled(&compiled);
    assert!(
        matches!(run.outcome, ExecutionOutcome::Returned { .. }),
        "row_pipeline must return normally, got {:?}",
        run.outcome
    );
    let events = run.trace.events();

    let classifier = compiled
        .bodies
        .iter()
        .filter(|body| body.kind == BodyKind::Closure)
        .map(|body| body.id)
        .find(|body| call_positions(&run.trace, *body).len() == 5)
        .expect("the classifier closure runs five times during routing");
    let classifier_calls = call_positions(&run.trace, classifier);
    assert_eq!(classifier_calls.len(), 5);

    let last_write = events
        .iter()
        .rposition(|event| matches!(event, TraceEvent::SourceCellWritten { .. }))
        .expect("calibration writes happen before recombination");
    let fresh_group = events
        .iter()
        .rposition(|event| matches!(event, TraceEvent::GroupTransferred { .. }))
        .expect("the fresh full view creates its own group");
    assert!(
        fresh_group > last_write,
        "the fresh full view is requested from the matrix owner after recombination"
    );
    assert!(
        classifier_calls.iter().all(|call| *call < fresh_group),
        "obtaining and reading the fresh full view must not rerun the classifier"
    );
    assert!(
        !events[fresh_group + 1..]
            .iter()
            .any(|event| matches!(event, TraceEvent::SourceCellWritten { .. })),
        "reading the fresh full view performs no calibration writes"
    );
    let fresh_borrows: Vec<_> = events
        .iter()
        .enumerate()
        .filter_map(|(index, event)| match event {
            TraceEvent::ElementBorrowed { cell, .. } if index > fresh_group => Some(*cell),
            _ => None,
        })
        .collect();
    assert_eq!(
        fresh_borrows.len(),
        20,
        "the fresh full view re-reads every source cell"
    );
    let distinct_cells: BTreeSet<_> = fresh_borrows.iter().copied().collect();
    assert_eq!(
        distinct_cells.len(),
        20,
        "the fresh full view names each source cell exactly once"
    );

    let outcome = execute_root(&compiled, "run_pipeline");
    let report = match &outcome {
        ExecutionOutcome::Returned { value, .. } => value,
        other => panic!("run_pipeline did not return normally: {other:?}"),
    };
    let matrix = find_matrix(report, 5, 4).expect("the returned Report contains the matrix");
    assert_eq!(
        matrix,
        vec![15, 14, 19, 26, 24, 38, 34, 28, 19, 30, 43, 58, 72, 62, 50, 36, 27, 46, 67, 90,],
        "the fresh full view observes the recombined source values"
    );
}

#[test]
fn row_pipeline_destroys_zip_before_children_and_children_before_view_reborrows() {
    let compiled = compile(
        "row_pipeline.lang",
        include_str!("../examples/row_pipeline.lang"),
    );
    let runtime = build_runtime_program(&compiled);
    let main = body_of(&compiled, "main");
    let zip_body = body_of(&compiled, "zip");
    let cells_body = body_of(&compiled, "cells_mut");
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());

    let mut seen_zip = false;
    let mut zip_gone_at = None;
    let mut seen_children = false;
    let mut children_gone_at = None;
    let mut state_at_zip_gone: Option<Vec<(BodyId, bool)>> = None;
    let mut tail_reborrow_at = None;
    let mut previous_trace_len = 0usize;

    let outcome = machine.execute_with_boundary(main, |machine| {
        let at = machine.instruction_count();
        let mut zip_live = 0usize;
        let mut children = Vec::new();
        for (cell, _) in machine.storage().iter_cells() {
            if !machine.storage().is_live(cell) {
                continue;
            }
            if let Ok(RuntimeValue::GeneratorFrame {
                body, completed, ..
            }) = machine.storage().value(cell)
            {
                if *body == zip_body {
                    zip_live += 1;
                } else if *body == cells_body {
                    children.push((*body, *completed));
                }
            }
        }
        if zip_live > 0 {
            seen_zip = true;
        }
        if seen_zip && zip_live == 0 && zip_gone_at.is_none() {
            zip_gone_at = Some(at);
            state_at_zip_gone = Some(children.clone());
        }
        if !children.is_empty() {
            seen_children = true;
        }
        if seen_children && children.is_empty() && children_gone_at.is_none() {
            children_gone_at = Some(at);
        }
        let events = machine.trace().events();
        for event in &events[previous_trace_len..] {
            if let TraceEvent::ElementBorrowed {
                row: 2,
                column: 0,
                source_row: 4,
                ..
            } = event
            {
                if zip_gone_at.is_some() && tail_reborrow_at.is_none() {
                    tail_reborrow_at = Some(at);
                }
            }
        }
        previous_trace_len = events.len();
    });

    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "row_pipeline must return normally, got {outcome:?}"
    );
    let zip_gone_at = zip_gone_at.expect("zip frame is destroyed during cleanup");
    let children_gone_at = children_gone_at.expect("child frames are destroyed during cleanup");
    let tail_reborrow_at = tail_reborrow_at.expect("the tail reborrows the view");
    assert!(
        zip_gone_at <= children_gone_at,
        "zip must be destroyed before its borrowed children"
    );
    assert!(
        children_gone_at < tail_reborrow_at,
        "both child frames must be destroyed before the view is reborrowed"
    );
    let children_when_zip_died = state_at_zip_gone.expect("zip destruction is observed");
    assert_eq!(
        children_when_zip_died.len(),
        2,
        "both child frames survive zip destruction"
    );
    let suspended = children_when_zip_died
        .iter()
        .filter(|(_, completed)| !*completed)
        .count();
    let completed = children_when_zip_died
        .iter()
        .filter(|(_, completed)| *completed)
        .count();
    assert_eq!(
        suspended, 1,
        "the left child remains suspended when zip is destroyed"
    );
    assert_eq!(completed, 1, "the right child completed before zip");
}

#[test]
fn a_bad_callee_without_exits_reaches_an_existing_waiter() {
    let mut compiled = compile(
        "plan_status.lang",
        "fn bad() -> i64 {\n\
             let @x: i64 = 1;\n\
             let y: i64 = move x;\n\
             let z: i64 = x;\n\
             0\n\
         }\n\
         fn choose(flag: bool) -> i64 {\n\
             if (flag) { bad() } else { 0 }\n\
         }\n\
         fn main() -> void {\n\
             let a: i64 = choose(false);\n\
             let b: i64 = choose(true);\n\
         }\n",
    );
    let main = body_of(&compiled, "main");
    let analysis = analyze_source_root(&mut compiled, main, &AnalysisLimits::default());
    assert!(analysis.bad, "the bad path must reach main");

    let bad = body_of(&compiled, "bad");
    let choose = body_of(&compiled, "choose");
    let bad_contexts = contexts_for_body(&analysis, bad);
    let choose_contexts = contexts_for_body(&analysis, choose);
    assert_eq!(bad_contexts.len(), 1);
    assert_eq!(choose_contexts.len(), 1);
    let bad_id = bad_contexts[0];
    let choose_id = choose_contexts[0];
    let bad_data = analysis.contexts.get(bad_id).expect("bad context");
    let choose_data = analysis.contexts.get(choose_id).expect("choose context");
    assert!(bad_data.bad);
    assert!(
        bad_data.exits.is_empty(),
        "a callee that is Bad before returning has no exits"
    );
    assert!(
        choose_data.bad,
        "the existing choose waiter must receive the late Bad status"
    );
    assert!(
        !choose_data.exits.is_empty(),
        "choose already had a normal exit before the late Bad status arrived"
    );
    let receives_bad = analysis
        .waiters
        .iter()
        .any(|(_, waiter)| waiter.callee == bad_id && waiter.caller == choose_id);
    assert!(
        receives_bad,
        "the Bad callee status is propagated through a registered waiter"
    );
    let main_waiter = analysis.waiters.iter().any(|(_, waiter)| {
        waiter.callee == choose_id
            && analysis
                .contexts
                .get(waiter.caller)
                .is_some_and(|data| data.key().body == main)
    });
    assert!(
        main_waiter,
        "main's existing waiter to choose also receives the propagated status"
    );
}

#[test]
fn a_third_caller_with_different_alias_or_loan_state_is_not_merged() {
    let mut pb = ProgramBuilder::new();
    let i64_ty = pb.integer_type(IntType::I64);
    let i64_contract = ParameterContract {
        passing_type: i64_ty,
        permits_vacancy_on_error: false,
    };
    let pick_sig = pb.register_signature(vec![i64_contract], i64_ty, BodyKind::Function);
    let mut pick_builder = pb.body_builder(pick_sig, BodyKind::Function);
    let pick_id = pick_builder.body_id();
    let pick_scope = pick_builder.root_scope();
    let pick_parameter = pick_builder.parameter(i64_ty, pick_scope);
    let pick_parameter_place = pick_builder.direct_place(pick_parameter);
    let pick_return = pick_builder.return_local(i64_ty, pick_scope);
    let pick_return_place = pick_builder.direct_place(pick_return);
    pick_builder.block();
    pick_builder.emit_storage_live(pick_parameter);
    pick_builder.emit_storage_live(pick_return);
    pick_builder.emit_move(pick_parameter_place, pick_return_place);
    pick_builder.return_();
    let body = pick_builder.finish();
    pb.add_body(body);

    let void_ty = pb.void_type();
    let mut callers = Vec::new();
    for (site, value) in [(0_u32, 1_u128), (1, 2)] {
        let signature = pb.register_signature(Vec::new(), i64_ty, BodyKind::Function);
        let mut builder = pb.body_builder(signature, BodyKind::Function);
        callers.push(builder.body_id());
        let scope = builder.root_scope();
        let ret = builder.return_local(i64_ty, scope);
        let ret_place = builder.direct_place(ret);
        let entry = builder.block();
        let continuation = builder.block();
        builder.set_current(entry);
        builder.emit_storage_live(ret);
        let constant = builder.int_constant(i64_ty, value);
        builder.call(
            CallSiteId::from_u32(site),
            CallTarget::Direct(pick_id),
            vec![CallArgument::value(Operand::Constant(constant))],
            ret_place,
            continuation,
        );
        builder.set_current(continuation);
        builder.return_();
        let body = builder.finish();
        pb.add_body(body);
    }

    let reference_ty = pb.reference_type(RefMode::Shared, i64_ty);
    let signature = pb.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut builder = pb.body_builder(signature, BodyKind::Function);
    let third_caller = builder.body_id();
    let scope = builder.root_scope();
    let ret = builder.return_local(i64_ty, scope);
    let ret_place = builder.direct_place(ret);
    let x = builder.binding(i64_ty, scope);
    let x_place = builder.direct_place(x);
    let reference = builder.binding(reference_ty, scope);
    let reference_place = builder.direct_place(reference);
    let entry = builder.block();
    let continuation = builder.block();
    builder.set_current(entry);
    builder.emit_storage_live(ret);
    builder.emit_storage_live(x);
    builder.emit_storage_live(reference);
    let three = builder.int_constant(i64_ty, 3);
    builder.emit_constant(three, x_place);
    builder.emit_borrow(x_place, RefMode::Shared, reference_place);
    builder.call(
        CallSiteId::from_u32(2),
        CallTarget::Direct(pick_id),
        vec![CallArgument::value(Operand::local(x))],
        ret_place,
        continuation,
    );
    builder.set_current(continuation);
    builder.emit_drop(reference_place, CleanupReason::ExplicitDrop);
    builder.return_();
    let body = builder.finish();
    pb.add_body(body);

    let signature = pb.register_signature(Vec::new(), void_ty, BodyKind::Function);
    let mut builder = pb.body_builder(signature, BodyKind::Function);
    let main_id = builder.body_id();
    let scope = builder.root_scope();
    let ret = builder.return_local(void_ty, scope);
    let _ret_place = builder.direct_place(ret);
    let entry = builder.block();
    let first = builder.block();
    let second = builder.block();
    let third = builder.block();
    builder.set_current(entry);
    builder.emit_storage_live(ret);
    for (site, caller_id, continuation) in [
        (0_u32, callers[0], first),
        (1, callers[1], second),
        (2, third_caller, third),
    ] {
        let destination = builder.binding(i64_ty, scope);
        let destination_place = builder.direct_place(destination);
        builder.emit_storage_live(destination);
        builder.call(
            CallSiteId::from_u32(site),
            CallTarget::Direct(caller_id),
            Vec::new(),
            destination_place,
            continuation,
        );
        builder.set_current(continuation);
    }
    builder.return_();
    let body = builder.finish();
    pb.add_body(body);

    let analysis = analyze_test_program(pb.finish(), main_id, &AnalysisLimits::default());
    assert!(!analysis.bad);
    let pick_contexts = contexts_for_body(&analysis, pick_id);
    assert_eq!(
        pick_contexts.len(),
        2,
        "two plain callers share one context; the loan-bearing caller is separate"
    );
    let mut waiter_counts = BTreeMap::new();
    for context in &pick_contexts {
        let count = analysis
            .waiters
            .iter()
            .filter(|(_, waiter)| waiter.callee == *context)
            .count();
        waiter_counts.insert(*context, count);
    }
    let shared = pick_contexts
        .iter()
        .copied()
        .find(|context| waiter_counts[context] == 2)
        .expect("the plain callers share the callee context");
    let separate = pick_contexts
        .iter()
        .copied()
        .find(|context| waiter_counts[context] == 1)
        .expect("the third caller has its own callee context");
    assert_ne!(shared, separate);
    let third_waiter = analysis
        .waiters
        .iter()
        .find(|(_, waiter)| waiter.callee == separate)
        .map(|(_, waiter)| waiter)
        .expect("third waiter");
    let third_caller_body = analysis
        .contexts
        .get(third_waiter.caller)
        .expect("third caller context")
        .key()
        .body;
    assert_eq!(third_caller_body, third_caller);
    let shared_waiters = analysis
        .waiters
        .iter()
        .filter(|(_, waiter)| waiter.callee == shared)
        .map(|(_, waiter)| waiter)
        .collect::<Vec<_>>();
    assert_ne!(shared_waiters[0].caller, shared_waiters[1].caller);
    assert_ne!(
        shared_waiters[0].mapping.caller_destination_slot,
        shared_waiters[1].mapping.caller_destination_slot,
        "the shared callee keeps independent caller destinations"
    );
}

#[test]
fn uncertain_vacancy_and_moved_field_joins_do_not_preserve_full() {
    let built = branch_vacancy_fixture();
    let analysis = analyze_body(&built.0, &built.2, &AnalysisLimits::default()).expect("analysis");
    let merge = analysis
        .node_states
        .get(&point(built.1, 0))
        .expect("merge state");
    assert!(
        !definitely_full(merge, slot(0)).is_guaranteed(),
        "a conditional move must not leave the source definitely full"
    );
    assert!(
        !some_lang::analysis::definitely_vacant(merge, slot(0)).is_guaranteed(),
        "a conditional move must not leave the source definitely vacant"
    );

    let built = branch_moved_field_fixture();
    let analysis = analyze_body(&built.0, &built.2, &AnalysisLimits::default()).expect("analysis");
    let merge = analysis
        .node_states
        .get(&point(built.1, 0))
        .expect("merge state");
    assert!(
        !definitely_full(merge, slot(1)).is_guaranteed(),
        "a conditionally moved field is not definitely full"
    );
    assert!(
        definitely_full(merge, slot(2)).is_guaranteed(),
        "the untouched sibling field remains definitely full"
    );
}

fn branch_vacancy_fixture() -> (TypedBody, BlockId, ContextShape) {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let bool_ty = builder.bool_type();
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let ret_place = body.direct_place(ret);
    let x = body.binding(i64_ty, scope);
    let x_place = body.direct_place(x);
    let moved = body.binding(i64_ty, scope);
    let moved_place = body.direct_place(moved);
    let condition = body.binding(bool_ty, scope);
    let condition_place = body.direct_place(condition);
    let entry = body.block();
    let then_block = body.block();
    let else_block = body.block();
    let merge = body.block();
    body.set_current(entry);
    body.emit_storage_live(x);
    let _ = condition_place;
    let _ = ret_place;
    body.branch(Operand::local(condition), then_block, else_block);
    body.set_current(then_block);
    body.emit_move(x_place, moved_place);
    body.goto(merge);
    body.set_current(else_block);
    body.goto(merge);
    body.set_current(merge);
    body.abort();
    let finished = body.finish();
    builder.add_body(finished);
    let shape = ContextShape::builder()
        .place(x_place, slot(0))
        .place(moved_place, slot(1))
        .place(ret_place, slot(2))
        .direct_local(x, slot(0))
        .direct_local(moved, slot(1))
        .direct_local(ret, slot(2))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(1)])
        .slot_footprint(slot(2), [storage(2)])
        .value_parameter(slot(0))
        .build();
    let body = builder.finish().body(body_id).expect("body").clone();
    (body, merge, shape)
}

fn branch_moved_field_fixture() -> (TypedBody, BlockId, ContextShape) {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let bool_ty = builder.bool_type();
    let record_ty = builder.nominal_type(some_lang::ids::TypeDefId::from_u32(10), Vec::new());
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let ret_place = body.direct_place(ret);
    let pair = body.binding(record_ty, scope);
    let pair_place = body.direct_place(pair);
    let left = body.place(pair, vec![Projection::Field(FieldId::from_u32(0))]);
    let right = body.place(pair, vec![Projection::Field(FieldId::from_u32(1))]);
    let moved = body.binding(i64_ty, scope);
    let moved_place = body.direct_place(moved);
    let condition = body.binding(bool_ty, scope);
    let condition_place = body.direct_place(condition);
    let entry = body.block();
    let then_block = body.block();
    let else_block = body.block();
    let merge = body.block();
    body.set_current(entry);
    body.emit_storage_live(pair);
    let _ = condition_place;
    let _ = ret_place;
    body.branch(Operand::local(condition), then_block, else_block);
    body.set_current(then_block);
    body.emit_move(left, moved_place);
    body.goto(merge);
    body.set_current(else_block);
    body.goto(merge);
    body.set_current(merge);
    body.abort();
    let finished = body.finish();
    builder.add_body(finished);
    let shape = ContextShape::builder()
        .place(pair_place, slot(0))
        .place(left, slot(1))
        .place(right, slot(2))
        .place(moved_place, slot(3))
        .place(ret_place, slot(4))
        .direct_local(pair, slot(0))
        .direct_local(moved, slot(3))
        .direct_local(ret, slot(4))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(1)])
        .slot_footprint(slot(2), [storage(2)])
        .slot_footprint(slot(3), [storage(3)])
        .slot_footprint(slot(4), [storage(4)])
        .value_parameter(slot(1))
        .value_parameter(slot(2))
        .build();
    let body = builder.finish().body(body_id).expect("body").clone();
    (body, merge, shape)
}

#[test]
fn an_ignored_owned_value_is_still_cleaned_at_scope_exit() {
    let run = execute_source(
        "plan_ignored_value.lang",
        "fn make() -> Box<i64> { boxed(7) }\n\
         fn main() -> void {\n\
             let _ = make();\n\
         }\n",
    );
    assert!(matches!(run.outcome, ExecutionOutcome::Returned { .. }));
    assert!(
        run.trace.count(TraceEventKind::Cleanup) >= 1,
        "the ignored Box temporary must be cleaned up"
    );
    let live_boxes = run
        .observed
        .iter()
        .any(|value| matches!(value, ObservedValue::Box { .. }));
    assert!(!live_boxes, "the ignored Box value does not survive");
}

#[test]
fn lender_escape_and_shared_access_to_an_exclusive_descriptor_are_rejected() {
    rejected(
        "plan_lender_escape.lang",
        "fn escape() -> &i64 {\n\
             let @x: i64 = 1;\n\
             &x\n\
         }\n\
         fn main() -> void {\n\
             let r = escape();\n\
             let value: i64 = *r;\n\
         }\n",
    );
    rejected(
        "plan_shared_exclusive_descriptor.lang",
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let p = &mut x;\n\
             let q = &p;\n\
             **q = 9;\n\
         }\n",
    );
    rejected(
        "plan_immutable_shared_descriptor.lang",
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let p = &x;\n\
             *p = 9;\n\
         }\n",
    );
}

#[test]
fn an_immutable_binding_owning_an_exclusive_descriptor_can_mutate_its_referent() {
    accepted(
        "plan_immutable_exclusive_descriptor.lang",
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let p = &mut x;\n\
             *p = 9;\n\
             drop p;\n\
             let value: i64 = x;\n\
         }\n",
    );
    let run = execute_source(
        "plan_immutable_exclusive_descriptor.lang",
        "fn write() -> i64 {\n\
             let @x: i64 = 1;\n\
             let p = &mut x;\n\
             *p = 9;\n\
             drop p;\n\
             x\n\
         }\n\
         fn main() -> void { let value: i64 = write(); abort(); }\n",
    );
    assert!(matches!(run.outcome, ExecutionOutcome::Aborted { .. }));
    let observed = run
        .observed
        .iter()
        .filter_map(|value| match value {
            ObservedValue::Integer { bits, .. } => Some(*bits),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert!(
        observed.contains(&9),
        "the immutable exclusive descriptor writes through to its referent"
    );
}

#[test]
fn a_consumed_callable_cannot_be_invoked_a_second_time() {
    let source = "fn consume_twice() -> i64 {\n\
                      let h: i64 = 1;\n\
                      let f = || with (h = move h) { move h };\n\
                      let first: i64 = f();\n\
                      f()\n\
                  }\n\
                  fn main() -> void { let value: i64 = consume_twice(); }\n";
    let diagnostics = rejected("plan_consumed_callable.lang", source);
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Capability(CapabilityCode::MissingPermission)
        )),
        "the second invocation must be a capability rejection"
    );
    let run = execute_source("plan_consumed_callable.lang", source);
    assert!(
        matches!(
            violation(&run),
            ResourceErrorKind::UseAfterMove | ResourceErrorKind::UninitializedUse
        ),
        "the concrete second invocation must be a structured resource violation"
    );
}
