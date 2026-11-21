//! Explicit cleanup-set and whole-region cleanup regressions.
//!
//! Source cases exercise the prepared table and the normal checker/runtime
//! pipeline. Typed-MIR cases cover deliberate malformed cleanup input and
//! dependency order directly.

mod support;

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::driver::{
    analyze_main, build_runtime_program, check_main, compile_mir_test_source, execute_checked,
    CompiledProgram,
};
use some_lang::ids::{BodyId, CleanupSetId, FieldId, TypeDefId, TypeId};
use some_lang::mir::{
    AggregateKind, BodyKind, CleanupReason, CleanupSet, CleanupSetTable, Operand, OperationKind,
    Projection,
};
use some_lang::runtime::{
    AbortReasonKind, ExecutionLimits, ExecutionOutcome, FieldLayout, Machine, ObservedValue,
    RecordLayout, ResourceErrorKind, RuntimeLayouts, RuntimeProgram, TraceEventKind,
};
use some_lang::types::{IntType, RefMode};

use support::mir_builder::ProgramBuilder;

fn compile(name: &str, text: &str) -> CompiledProgram {
    compile_mir_test_source(name, text)
        .unwrap_or_else(|diagnostics| panic!("expected compiled source, got {diagnostics:?}"))
}

fn body_id(program: &CompiledProgram, name: &str) -> BodyId {
    let definition = program
        .definitions
        .value(name)
        .unwrap_or_else(|| panic!("missing value {name}"))
        .def_id;
    *program
        .body_of
        .get(&definition)
        .unwrap_or_else(|| panic!("missing body for {name}"))
}

struct RunResult {
    outcome: ExecutionOutcome,
    trace: some_lang::runtime::TraceSink,
}

fn run_body(program: &CompiledProgram, name: &str) -> RunResult {
    let runtime = build_runtime_program(program);
    let id = body_id(program, name);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(id);
    RunResult {
        outcome,
        trace: machine.trace().clone(),
    }
}

fn returned(outcome: &ExecutionOutcome) -> &ObservedValue {
    match outcome {
        ExecutionOutcome::Returned { value, .. } => value,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

fn integer(value: &ObservedValue, expected: u64) -> bool {
    matches!(
        value,
        ObservedValue::Integer {
            ty: IntType::I64,
            bits,
        } if *bits == expected
    )
}

fn violation(outcome: ExecutionOutcome) -> ResourceErrorKind {
    match outcome {
        ExecutionOutcome::ResourceViolation { violation, .. } => violation.kind,
        other => panic!("expected a resource violation, got {other:?}"),
    }
}

fn finish(builder: ProgramBuilder, layouts: RuntimeLayouts) -> RuntimeProgram {
    let program = builder.finish();
    RuntimeProgram::new(
        program.signatures,
        program.constants,
        program.types,
        layouts,
        program.bodies,
    )
}

fn array_type(builder: &mut ProgramBuilder, element: TypeId) -> TypeId {
    builder.nominal_type(TypeDefId::from_u32(0), vec![element])
}

const BLOCK_CLEANUP: &str = "fn compute() -> i64 {\n\
    let outer: i64 = 5;\n\
    let inner: i64 = {\n\
        let @a: i64 = 1;\n\
        let @b: i64 = 2;\n\
        a + b\n\
    };\n\
    inner + outer\n\
}\n\
fn main() -> void {}\n";

#[test]
fn prepared_cleanup_sets_expose_block_roots_and_surviving_return() {
    let program = compile("cleanup_blocks.lang", BLOCK_CLEANUP);
    let compute = body_id(&program, "compute");
    let body = program
        .bodies
        .iter()
        .find(|body| body.id == compute)
        .expect("compute body");

    let set = program
        .cleanup_sets
        .iter()
        .find(|(_, set)| set.body == compute && set.scope.is_some() && !set.roots.is_empty())
        .map(|(_, set)| set)
        .expect("nested block cleanup set");
    assert!(!set.roots.is_empty());
    assert!(!set.survivors.is_empty());
    for root in &set.roots {
        assert!(!set.is_survivor(*root));
        assert!(body.place(*root).is_some());
    }
    assert!(set
        .survivors
        .iter()
        .all(|place| body.place(*place).is_some()));

    let scope = set.scope.expect("scope-based set");
    assert_eq!(
        body.scope(scope).and_then(|data| data.cleanup_set),
        Some(set.id)
    );
    assert!(body.iter_blocks().any(|(_, block)| {
        block.operations.iter().any(|operation| {
            matches!(operation.kind, OperationKind::Cleanup { set: id, .. } if id == set.id)
        })
    }));
}

#[test]
fn block_cleanup_preserves_the_return_value_and_destroys_only_scope_roots() {
    let program = compile("cleanup_return.lang", BLOCK_CLEANUP);
    analyze_main(&program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected checked source, got {diagnostics:?}"));
    let run = run_body(&program, "compute");
    assert!(integer(returned(&run.outcome), 8));
    assert!(run.trace.count(TraceEventKind::Cleanup) >= 2);
}

#[test]
fn partial_record_cleanup_destroys_only_present_components() {
    let record_def = TypeDefId::from_u32(30);
    let left = FieldId::from_u32(0);
    let right = FieldId::from_u32(1);
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let record_ty = builder.nominal_type(record_def, Vec::new());
    let layouts = RuntimeLayouts::new().with_record(RecordLayout::new(
        record_def,
        vec![
            FieldLayout::new(left, i64_ty),
            FieldLayout::new(right, i64_ty),
        ],
    ));
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let root = body.root_scope();
    let child = body.scope(Some(root), Some(CleanupSetId::from_u32(0)));
    let return_local = body.return_local(i64_ty, root);
    let return_place = body.direct_place(return_local);
    let out = body.binding(i64_ty, root);
    let out_place = body.direct_place(out);
    let record = body.binding(record_ty, child);
    let record_place = body.direct_place(record);
    let left_place = body.place(record, vec![Projection::Field(left)]);
    let one = body.int_constant(i64_ty, 1);
    let two = body.int_constant(i64_ty, 2);
    body.block();
    for local in [return_local, out, record] {
        body.emit_storage_live(local);
    }
    body.emit_construct(
        AggregateKind::Record(record_def),
        vec![Operand::constant(one), Operand::constant(two)],
        record_place,
    );
    body.emit_move(left_place, out_place);
    body.emit_cleanup(CleanupSetId::from_u32(0), CleanupReason::ScopeExit);
    body.emit_move(out_place, return_place);
    body.return_();
    let body = body.finish();
    builder.add_body(body);
    let program = finish(builder, layouts);

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert!(integer(returned(&outcome), 1));
    // The record base and its still-present right field are destroyed. The
    // moved left field is already vacant and produces no cleanup event.
    assert_eq!(machine.trace().count(TraceEventKind::Cleanup), 2);
    assert!(machine.trace().events().iter().any(|event| matches!(
        event,
        some_lang::runtime::TraceEvent::Cleanup {
            reason: CleanupReason::ScopeExit,
            ..
        }
    )));
}

#[test]
fn array_whole_region_cleanup_rejects_a_surviving_external_loan() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let array_ty = array_type(&mut builder, i64_ty);
    let shared = builder.reference_type(RefMode::Shared, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let root = body.root_scope();
    let child = body.scope(Some(root), Some(CleanupSetId::from_u32(0)));
    let return_local = body.return_local(i64_ty, root);
    let array = body.binding(array_ty, child);
    let array_place = body.direct_place(array);
    let index = body.binding(i64_ty, root);
    let index_place = body.direct_place(index);
    let reference = body.binding(shared, root);
    let reference_place = body.direct_place(reference);
    let element = body.place(array, vec![Projection::Index(index)]);
    let zero = body.int_constant(i64_ty, 0);
    let seven = body.int_constant(i64_ty, 7);
    let nine = body.int_constant(i64_ty, 9);
    body.block();
    for local in [return_local, array, index, reference] {
        body.emit_storage_live(local);
    }
    body.emit_constant(zero, index_place);
    body.emit_construct(
        AggregateKind::Array { element: i64_ty },
        vec![Operand::constant(seven), Operand::constant(nine)],
        array_place,
    );
    body.emit_borrow(element, RefMode::Shared, reference_place);
    body.emit_cleanup(CleanupSetId::from_u32(0), CleanupReason::ScopeExit);
    body.return_();
    let body = body.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    assert_eq!(
        violation(machine.execute(body_id)),
        ResourceErrorKind::ExternalSurvivor
    );
    assert_eq!(machine.trace().count(TraceEventKind::Cleanup), 0);
}

#[test]
fn box_whole_region_cleanup_releases_payload_and_rejects_external_loan() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let shared = builder.reference_type(RefMode::Shared, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let root = body.root_scope();
    let child = body.scope(Some(root), Some(CleanupSetId::from_u32(0)));
    let return_local = body.return_local(i64_ty, root);
    let boxed = body.binding(i64_ty, child);
    let boxed_place = body.direct_place(boxed);
    let reference = body.binding(shared, root);
    let reference_place = body.direct_place(reference);
    let payload = body.place(boxed, vec![Projection::Dereference]);
    let seven = body.int_constant(i64_ty, 7);
    body.block();
    for local in [return_local, boxed, reference] {
        body.emit_storage_live(local);
    }
    body.emit_construct(
        AggregateKind::Box(i64_ty),
        vec![Operand::constant(seven)],
        boxed_place,
    );
    body.emit_borrow(payload, RefMode::Shared, reference_place);
    body.emit_cleanup(CleanupSetId::from_u32(0), CleanupReason::ScopeExit);
    body.return_();
    let body = body.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    assert_eq!(
        violation(machine.execute(body_id)),
        ResourceErrorKind::ExternalSurvivor
    );
    assert_eq!(machine.trace().count(TraceEventKind::Cleanup), 0);
}

#[test]
fn nested_aggregate_cleanup_destroys_children_before_parents() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let bool_ty = builder.bool_type();
    let tuple_ty = builder.tuple_type(vec![i64_ty, bool_ty]);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let root = body.root_scope();
    let return_local = body.return_local(i64_ty, root);
    let return_place = body.direct_place(return_local);
    let tuple = body.binding(tuple_ty, root);
    let tuple_place = body.direct_place(tuple);
    let child_place = body.place(tuple, vec![Projection::TupleField(0)]);
    let one = body.int_constant(i64_ty, 1);
    let three = body.int_constant(i64_ty, 3);
    let unit = body.unit_constant();
    body.block();
    for local in [return_local, tuple] {
        body.emit_storage_live(local);
    }
    body.emit_construct(
        AggregateKind::Tuple(vec![i64_ty, bool_ty]),
        vec![Operand::constant(one), Operand::constant(unit)],
        tuple_place,
    );
    body.emit_cleanup(CleanupSetId::from_u32(0), CleanupReason::ScopeExit);
    body.emit_constant(three, return_place);
    body.return_();
    let body = body.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut table = CleanupSetTable::new();
    table.insert(
        CleanupSet::new(CleanupSetId::from_u32(0), body_id)
            .with_roots(vec![tuple_place, child_place])
            .with_survivors(vec![body_direct_place(&program, body_id, return_local)]),
    );
    let program = program.with_cleanup_sets(table);
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert!(integer(returned(&outcome), 3));

    let cleaned: Vec<_> = machine
        .trace()
        .events()
        .iter()
        .filter_map(|event| match event {
            some_lang::runtime::TraceEvent::Cleanup { cell, .. } => Some(*cell),
            _ => None,
        })
        .collect();
    assert!(
        cleaned.len() >= 2,
        "child and parent cleanup expected: {cleaned:?}"
    );
    let parent_cell = machine.activations()[0].locals[tuple_local_index(&program, body_id)];
    assert_ne!(
        cleaned[0], parent_cell,
        "the projected child is destroyed before its parent"
    );
    assert!(
        cleaned.contains(&parent_cell),
        "the parent is destroyed after its child"
    );
}

fn body_direct_place(
    program: &RuntimeProgram,
    body_id: BodyId,
    local: some_lang::ids::LocalId,
) -> some_lang::ids::PlaceId {
    program
        .body(body_id)
        .expect("body")
        .iter_places()
        .find(|(_, place)| place.base == local && place.is_direct())
        .map(|(id, _)| id)
        .expect("direct place")
}

fn tuple_local_index(program: &RuntimeProgram, body_id: BodyId) -> usize {
    let body = program.body(body_id).expect("body");
    body.iter_places()
        .find(|(_, place)| place.projections.is_empty() && place.base != body.return_local)
        .map(|(_, place)| place.base.index())
        .expect("non-return direct place")
}

#[test]
fn cleanup_with_a_surviving_return_carrier_is_accepted() {
    let program = compile("cleanup_survivor.lang", BLOCK_CLEANUP);
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected checked program, got {diagnostics:?}"));
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    assert!(matches!(outcome, ExecutionOutcome::Returned { .. }));
}

#[test]
fn source_abort_performs_no_cleanup() {
    let program = compile(
        "cleanup_abort.lang",
        "fn main() -> void {\n\
             {\n\
                 let @x: i64 = 1;\n\
                 abort();\n\
             }\n\
         }\n",
    );
    let run = run_body(&program, "main");
    match run.outcome {
        ExecutionOutcome::Aborted { reason, .. } => {
            assert_eq!(reason.kind, AbortReasonKind::SourceAbort);
        }
        other => panic!("expected a source abort, got {other:?}"),
    }
    assert_eq!(run.trace.count(TraceEventKind::Cleanup), 0);
}

#[test]
fn cleanup_tables_are_deterministic() {
    let first = compile("cleanup_deterministic.lang", BLOCK_CLEANUP);
    let second = compile("cleanup_deterministic.lang", BLOCK_CLEANUP);
    assert_eq!(first.cleanup_sets, second.cleanup_sets);
    let first_ids: Vec<_> = first.cleanup_sets.iter().map(|(id, _)| id).collect();
    let second_ids: Vec<_> = second.cleanup_sets.iter().map(|(id, _)| id).collect();
    assert_eq!(first_ids, second_ids);
}

#[test]
fn row_pipeline_cleanup_sets_preserve_output() {
    let source = include_str!("../examples/row_pipeline.lang");
    let program = compile("examples/row_pipeline.lang", source);
    assert!(!program.cleanup_sets.is_empty());
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected row_pipeline to check: {diagnostics:?}"));
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { value, output } => {
            assert_eq!(value, ObservedValue::Unit);
            assert_eq!(output, include_bytes!("../examples/row_pipeline.stdout"));
        }
        other => panic!("row_pipeline must return normally, got {other:?}"),
    }
}
