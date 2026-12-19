//! Concrete runtime coverage for owned arrays, indexing, slices, and the
//! array-related intrinsic set.
//!
//! The typed-MIR cases execute deliberately valid and invalid programs directly
//! so bounds, relocation, and loan behavior are observable independently of the
//! abstract analysis. A source-level case records whether the current checker
//! admits the corresponding program.

#[path = "support/program.rs"]
pub mod program;
mod support;

use std::collections::BTreeMap;

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::driver::{check_main, compile_source, execute_checked, CompiledProgram};
use some_lang::ids::{BodyId, CallSiteId, IntrinsicId, LocalId, TypeDefId, TypeId, VariantId};
use some_lang::mir::{
    AggregateKind, ArgumentConvention, BodyKind, CallArgument, CallTarget, CleanupReason, Operand,
    Projection,
};
use some_lang::runtime::{
    AbortReasonKind, ExecutionLimits, ExecutionOutcome, Machine, ObservedValue, ParseI64Layout,
    ResourceErrorKind, RuntimeLayouts, RuntimePrelude, RuntimeProgram, TraceEvent, TraceEventKind,
};
use some_lang::types::prelude::IntrinsicKind;
use some_lang::types::{IntType, RefMode};

use program::returned;
use support::mir_builder::{value_argument, ProgramBuilder};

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

fn cell_for(machine: &Machine<'_>, local: LocalId) -> some_lang::ids::CellId {
    machine.activations()[0].locals[local.index()]
}

fn aborted(outcome: ExecutionOutcome) -> AbortReasonKind {
    match outcome {
        ExecutionOutcome::Aborted { reason, .. } => reason.kind,
        other => panic!("expected a source abort, got {other:?}"),
    }
}

fn violation(outcome: ExecutionOutcome) -> ResourceErrorKind {
    match outcome {
        ExecutionOutcome::ResourceViolation { violation, .. } => violation.kind,
        other => panic!("expected a resource violation, got {other:?}"),
    }
}

fn integer_i64(value: &ObservedValue, expected: i64) -> bool {
    matches!(
        value,
        ObservedValue::Integer {
            ty: IntType::I64,
            bits,
        } if *bits == expected as u64
    )
}

fn array_observation(value: &ObservedValue) -> (&[ObservedValue], TypeId) {
    match value {
        ObservedValue::Array {
            element_ty,
            elements,
            ..
        } => (elements, *element_ty),
        other => panic!("expected an array observation, got {other:?}"),
    }
}

fn reference_argument(local: LocalId, mode: RefMode) -> CallArgument {
    CallArgument {
        operand: Operand::local(local),
        convention: ArgumentConvention::Reference(mode),
    }
}

#[test]
fn replacing_an_aggregate_element_does_not_pin_the_array_backing() {
    let source = r#"
        import /fmt/raw as out;
        struct Buffer { items: Array<(i64, i64)>; }
        fn replace(a: &mut Array<(i64, i64)>) -> void {
            a[0] = (3, 4);
            push(a, (5, 6));
        }
        fn grow(b: &mut Buffer) -> void {
            (*b).items[1] = (7, 8);
            push(&mut (*b).items, (9, 0));
        }
        fn main() -> void {
            let @b = Buffer { items: [(1, 2)] };
            replace(&mut b.items);
            grow(&mut b);
            out::write_i64(b.items[0].0);
            out::write_i64(b.items[1].1);
            out::write_i64(b.items[2].0);
        }
    "#;
    assert_eq!(program::run("replace_then_grow.lang", source), b"389");

    // A real borrow into the replacement must still block relocation.
    let pinned = source.replace(
        "push(a, (5, 6));",
        "let r = &a[0].0; push(a, (5, 6)); out::write_i64(*r);",
    );
    program::capability_rejection("pinned_after_replace.lang", &pinned);
    let program = program::compile("pinned_after_replace.lang", &pinned);
    let main = program::body_id(&program, "main");
    let runtime = some_lang::driver::build_runtime_program(&program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    assert!(matches!(
        machine.execute(main),
        ExecutionOutcome::ResourceViolation { .. }
    ));
}

#[test]
fn owned_array_literal_index_read_write_and_move() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let array_ty = array_type(&mut builder, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let return_local = body.return_local(i64_ty, scope);
    let return_place = body.direct_place(return_local);
    let array = body.binding(array_ty, scope);
    let array_place = body.direct_place(array);
    let index = body.binding(i64_ty, scope);
    let index_place = body.direct_place(index);
    let read = body.binding(i64_ty, scope);
    let read_place = body.direct_place(read);
    let moved = body.binding(i64_ty, scope);
    let moved_place = body.direct_place(moved);
    let element_zero = body.place(array, vec![Projection::Index(index)]);
    let ten = body.int_constant(i64_ty, 10);
    let twenty = body.int_constant(i64_ty, 20);
    let thirty = body.int_constant(i64_ty, 30);
    let ninety_nine = body.int_constant(i64_ty, 99);
    let zero = body.int_constant(i64_ty, 0);
    let one = body.int_constant(i64_ty, 1);
    let two = body.int_constant(i64_ty, 2);
    body.block();
    for local in [array, index, read, moved, return_local] {
        body.emit_storage_live(local);
    }
    body.emit_construct(
        AggregateKind::Array { element: i64_ty },
        vec![
            Operand::constant(ten),
            Operand::constant(twenty),
            Operand::constant(thirty),
        ],
        array_place,
    );
    // Read element 0.
    body.emit_constant(zero, index_place);
    body.emit_copy(element_zero, read_place);
    // Write element 1 after cleaning the old value in place.
    body.emit_store(index, Operand::constant(one));
    body.emit_drop(element_zero, CleanupReason::AssignmentOverwrite);
    body.emit_constant(ninety_nine, element_zero);
    // Move element 2 out.
    body.emit_store(index, Operand::constant(two));
    body.emit_move(element_zero, moved_place);
    body.emit_move(moved_place, return_place);
    body.return_();
    let body = body.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert_eq!(
        returned(outcome),
        ObservedValue::Integer {
            ty: IntType::I64,
            bits: 30,
        }
    );
    assert!(integer_i64(
        &machine.storage().observe(cell_for(&machine, read)),
        10
    ));
    let observed = machine.storage().observe(cell_for(&machine, array));
    let (elements, _) = array_observation(&observed);
    assert_eq!(elements.len(), 3);
    assert!(integer_i64(&elements[0], 10));
    assert!(integer_i64(&elements[1], 99));
    assert_eq!(elements[2], ObservedValue::Vacant);
    assert_eq!(machine.trace().count(TraceEventKind::ArrayAllocation), 1);
    assert_eq!(machine.trace().count(TraceEventKind::ArrayGrowth), 0);
}

#[test]
fn owned_array_out_of_bounds_aborts_without_cleanup() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let array_ty = array_type(&mut builder, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let return_local = body.return_local(i64_ty, scope);
    let return_place = body.direct_place(return_local);
    let array = body.binding(array_ty, scope);
    let array_place = body.direct_place(array);
    let index = body.binding(i64_ty, scope);
    let index_place = body.direct_place(index);
    let element = body.place(array, vec![Projection::Index(index)]);
    let one = body.int_constant(i64_ty, 1);
    let two = body.int_constant(i64_ty, 2);
    body.block();
    for local in [array, index, return_local] {
        body.emit_storage_live(local);
    }
    body.emit_construct(
        AggregateKind::Array { element: i64_ty },
        vec![Operand::constant(one), Operand::constant(two)],
        array_place,
    );
    body.emit_constant(two, index_place);
    body.emit_copy(element, return_place);
    body.return_();
    let body = body.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert_eq!(aborted(outcome), AbortReasonKind::BoundsFailure);
    assert_eq!(machine.trace().count(TraceEventKind::Cleanup), 0);
    assert_eq!(machine.trace().count(TraceEventKind::StorageDead), 0);
}

#[test]
fn empty_array_indexing_aborts() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let array_ty = array_type(&mut builder, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let return_local = body.return_local(i64_ty, scope);
    let return_place = body.direct_place(return_local);
    let array = body.binding(array_ty, scope);
    let array_place = body.direct_place(array);
    let index = body.binding(i64_ty, scope);
    let index_place = body.direct_place(index);
    let element = body.place(array, vec![Projection::Index(index)]);
    let zero = body.int_constant(i64_ty, 0);
    body.block();
    for local in [array, index, return_local] {
        body.emit_storage_live(local);
    }
    body.emit_construct(
        AggregateKind::Array { element: i64_ty },
        Vec::new(),
        array_place,
    );
    body.emit_constant(zero, index_place);
    body.emit_copy(element, return_place);
    body.return_();
    let body = body.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    assert_eq!(
        aborted(machine.execute(body_id)),
        AbortReasonKind::BoundsFailure
    );
}

#[test]
fn inline_array_index_reads_and_writes_in_place() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let array_ty = builder.inline_array_type(i64_ty, 3);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let return_local = body.return_local(i64_ty, scope);
    let return_place = body.direct_place(return_local);
    let array = body.binding(array_ty, scope);
    let array_place = body.direct_place(array);
    let index = body.binding(i64_ty, scope);
    let index_place = body.direct_place(index);
    let element = body.place(array, vec![Projection::Index(index)]);
    let ten = body.int_constant(i64_ty, 10);
    let twenty = body.int_constant(i64_ty, 20);
    let thirty = body.int_constant(i64_ty, 30);
    let one = body.int_constant(i64_ty, 1);
    let two = body.int_constant(i64_ty, 2);
    body.block();
    for local in [array, index, return_local] {
        body.emit_storage_live(local);
    }
    body.emit_construct(
        AggregateKind::InlineArray {
            element: i64_ty,
            length: 3,
        },
        vec![
            Operand::constant(ten),
            Operand::constant(twenty),
            Operand::constant(thirty),
        ],
        array_place,
    );
    body.emit_constant(two, index_place);
    body.emit_drop(element, CleanupReason::AssignmentOverwrite);
    body.emit_constant(thirty, element);
    body.emit_store(index, Operand::constant(one));
    body.emit_copy(element, return_place);
    body.return_();
    let body = body.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    assert!(integer_i64(&returned(machine.execute(body_id)), 20));
    assert_eq!(machine.trace().count(TraceEventKind::ArrayAllocation), 0);
}

#[test]
fn slice_range_accesses_elements_and_checks_bounds() {
    let build = |end: i128| {
        let mut builder = ProgramBuilder::new();
        let i64_ty = builder.integer_type(IntType::I64);
        let array_ty = builder.inline_array_type(i64_ty, 4);
        let slice_ty = builder.slice_type(i64_ty);
        let reference_ty = builder.reference_type(RefMode::Shared, slice_ty);
        let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
        let mut body = builder.body_builder(signature, BodyKind::Function);
        let body_id = body.body_id();
        let scope = body.root_scope();
        let return_local = body.return_local(i64_ty, scope);
        let return_place = body.direct_place(return_local);
        let data = body.binding(array_ty, scope);
        let data_place = body.direct_place(data);
        let view = body.binding(reference_ty, scope);
        let view_place = body.direct_place(view);
        let start = body.binding(i64_ty, scope);
        let start_place = body.direct_place(start);
        let end_local = body.binding(i64_ty, scope);
        let end_place = body.direct_place(end_local);
        let index = body.binding(i64_ty, scope);
        let index_place = body.direct_place(index);
        let slice_place = body.place(
            data,
            vec![Projection::Subslice {
                start: Some(start),
                end: Some(end_local),
            }],
        );
        let view_element = body.place(
            view,
            vec![Projection::Dereference, Projection::Index(index)],
        );
        let ten = body.int_constant(i64_ty, 10);
        let twenty = body.int_constant(i64_ty, 20);
        let thirty = body.int_constant(i64_ty, 30);
        let forty = body.int_constant(i64_ty, 40);
        let one = body.int_constant(i64_ty, 1);
        let end_constant = body.int_constant(i64_ty, end as u128);
        body.block();
        for local in [data, view, start, end_local, index, return_local] {
            body.emit_storage_live(local);
        }
        body.emit_construct(
            AggregateKind::InlineArray {
                element: i64_ty,
                length: 4,
            },
            vec![
                Operand::constant(ten),
                Operand::constant(twenty),
                Operand::constant(thirty),
                Operand::constant(forty),
            ],
            data_place,
        );
        body.emit_constant(one, start_place);
        body.emit_constant(end_constant, end_place);
        body.emit_borrow(slice_place, RefMode::Shared, view_place);
        body.emit_constant(one, index_place);
        body.emit_copy(view_element, return_place);
        body.return_();
        let body = body.finish();
        builder.add_body(body);
        (body_id, finish(builder, RuntimeLayouts::new()))
    };

    let (body_id, program) = build(3);
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    assert!(integer_i64(&returned(machine.execute(body_id)), 30));
    assert_eq!(machine.trace().count(TraceEventKind::BorrowCreated), 1);

    let (body_id, program) = build(9);
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    assert_eq!(
        aborted(machine.execute(body_id)),
        AbortReasonKind::BoundsFailure
    );
    assert_eq!(machine.trace().count(TraceEventKind::BorrowCreated), 0);
}

#[test]
fn borrowed_element_blocks_array_drop() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let array_ty = array_type(&mut builder, i64_ty);
    let shared_i64 = builder.reference_type(RefMode::Shared, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let return_local = body.return_local(i64_ty, scope);
    let array = body.binding(array_ty, scope);
    let array_place = body.direct_place(array);
    let index = body.binding(i64_ty, scope);
    let index_place = body.direct_place(index);
    let reference = body.binding(shared_i64, scope);
    let reference_place = body.direct_place(reference);
    let element = body.place(array, vec![Projection::Index(index)]);
    let zero = body.int_constant(i64_ty, 0);
    let one = body.int_constant(i64_ty, 1);
    body.block();
    for local in [array, index, reference, return_local] {
        body.emit_storage_live(local);
    }
    body.emit_construct(
        AggregateKind::Array { element: i64_ty },
        vec![Operand::constant(one)],
        array_place,
    );
    body.emit_constant(zero, index_place);
    body.emit_borrow(element, RefMode::Shared, reference_place);
    body.emit_drop(array_place, CleanupReason::ExplicitDrop);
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

struct ProgramBuilderFinish;
impl ProgramBuilderFinish {
    fn finish(
        builder: ProgramBuilder,
        layouts: RuntimeLayouts,
        intrinsics: BTreeMap<IntrinsicId, IntrinsicKind>,
    ) -> RuntimeProgram {
        let program = builder.finish();
        RuntimeProgram::new(
            program.signatures,
            program.constants,
            program.types,
            layouts,
            program.bodies,
        )
        .with_intrinsics(intrinsics)
    }
}

#[test]
fn oversized_inline_array_projection_reports_a_capacity_limit() {
    let mut builder = ProgramBuilder::new();
    let ty = builder.integer_type(IntType::I64);
    let array_ty = builder.inline_array_type(ty, u64::MAX);
    let signature = builder.register_signature(Vec::new(), ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let id = body.body_id();
    let scope = body.root_scope();
    let result = body.return_local(ty, scope);
    let array = body.binding(array_ty, scope);
    let index = body.binding(ty, scope);
    let element = body.place(array, vec![Projection::Index(index)]);
    let destination = body.direct_place(result);
    body.block();
    body.emit_storage_live(array);
    body.emit_storage_live(result);
    body.emit_copy(element, destination);
    body.return_();
    let body = body.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    assert!(matches!(
        machine.execute(id),
        ExecutionOutcome::Incomplete {
            limit: some_lang::runtime::ExecutionLimit::Capacity,
            ..
        }
    ));
}

#[test]
fn push_growth_relocates_and_rejects_surviving_element_loans() {
    let (body_id, program, _array) = push_program_with_result();
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let observed = returned(machine.execute(body_id));
    assert!(matches!(observed, ObservedValue::Array { capacity: 4, .. }));
    let (elements, _) = array_observation(&observed);
    assert_eq!(elements.len(), 3);
    assert!(integer_i64(&elements[0], 1));
    assert!(integer_i64(&elements[1], 2));
    assert!(integer_i64(&elements[2], 3));
    assert_eq!(machine.trace().count(TraceEventKind::ArrayGrowth), 1);
    assert!(machine.trace().count(TraceEventKind::Relocation) >= 1);

    let (body_id, program) = push_program_reject();
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    assert_eq!(
        violation(machine.execute(body_id)),
        ResourceErrorKind::MoveBlockedByLoan
    );
    assert_eq!(machine.trace().count(TraceEventKind::ArrayGrowth), 0);
}

fn push_program_with_result() -> (BodyId, RuntimeProgram, LocalId) {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let array_ty = array_type(&mut builder, i64_ty);
    let exclusive_array = builder.reference_type(RefMode::Exclusive, array_ty);
    let signature = builder.register_signature(Vec::new(), array_ty, BodyKind::Function);
    let intrinsic = IntrinsicId::from_u32(2);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let return_local = body.return_local(array_ty, scope);
    let return_place = body.direct_place(return_local);
    let array = body.binding(array_ty, scope);
    let array_place = body.direct_place(array);
    let array_ref = body.binding(exclusive_array, scope);
    let array_ref_place = body.direct_place(array_ref);
    let item = body.binding(i64_ty, scope);
    let item_place = body.direct_place(item);
    let one = body.int_constant(i64_ty, 1);
    let two = body.int_constant(i64_ty, 2);
    let three = body.int_constant(i64_ty, 3);
    body.block();
    for local in [array, array_ref, item, return_local] {
        body.emit_storage_live(local);
    }
    body.emit_construct(
        AggregateKind::Array { element: i64_ty },
        vec![Operand::constant(one), Operand::constant(two)],
        array_place,
    );
    body.emit_borrow(array_place, RefMode::Exclusive, array_ref_place);
    body.emit_constant(three, item_place);
    let destination = body.temporary(i64_ty, scope);
    let destination_place = body.direct_place(destination);
    body.emit_storage_live(destination);
    let call_block = body.current_block().expect("setup block");
    let after = body.block();
    body.set_current(call_block);
    body.call(
        CallSiteId::from_u32(0),
        CallTarget::Intrinsic(intrinsic),
        vec![
            reference_argument(array_ref, RefMode::Exclusive),
            value_argument(Operand::local(item)),
        ],
        destination_place,
        after,
    );
    body.set_current(after);
    body.emit_move(array_place, return_place);
    body.return_();
    let body = body.finish();
    builder.add_body(body);
    let program = ProgramBuilderFinish::finish(
        builder,
        RuntimeLayouts::new(),
        BTreeMap::from([(intrinsic, IntrinsicKind::Push)]),
    );
    (body_id, program, array)
}

fn push_program_reject() -> (BodyId, RuntimeProgram) {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let array_ty = array_type(&mut builder, i64_ty);
    let exclusive_array = builder.reference_type(RefMode::Exclusive, array_ty);
    let shared_i64 = builder.reference_type(RefMode::Shared, i64_ty);
    let signature = builder.register_signature(Vec::new(), array_ty, BodyKind::Function);
    let intrinsic = IntrinsicId::from_u32(2);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let return_local = body.return_local(array_ty, scope);
    let array = body.binding(array_ty, scope);
    let array_place = body.direct_place(array);
    let array_ref = body.binding(exclusive_array, scope);
    let array_ref_place = body.direct_place(array_ref);
    let index = body.binding(i64_ty, scope);
    let index_place = body.direct_place(index);
    let surviving = body.binding(shared_i64, scope);
    let surviving_place = body.direct_place(surviving);
    let item = body.binding(i64_ty, scope);
    let item_place = body.direct_place(item);
    let one = body.int_constant(i64_ty, 1);
    let two = body.int_constant(i64_ty, 2);
    let three = body.int_constant(i64_ty, 3);
    let zero = body.int_constant(i64_ty, 0);
    body.block();
    for local in [array, array_ref, index, surviving, item, return_local] {
        body.emit_storage_live(local);
    }
    body.emit_construct(
        AggregateKind::Array { element: i64_ty },
        vec![Operand::constant(one), Operand::constant(two)],
        array_place,
    );
    body.emit_constant(zero, index_place);
    body.emit_borrow(array_place, RefMode::Exclusive, array_ref_place);
    let child_element = body.place(
        array_ref,
        vec![Projection::Dereference, Projection::Index(index)],
    );
    body.emit_borrow(child_element, RefMode::Shared, surviving_place);
    body.emit_constant(three, item_place);
    let destination = body.temporary(i64_ty, scope);
    let destination_place = body.direct_place(destination);
    body.emit_storage_live(destination);
    let call_block = body.current_block().expect("setup block");
    let after = body.block();
    body.set_current(call_block);
    body.call(
        CallSiteId::from_u32(0),
        CallTarget::Intrinsic(intrinsic),
        vec![
            reference_argument(array_ref, RefMode::Exclusive),
            value_argument(Operand::local(item)),
        ],
        destination_place,
        after,
    );
    body.set_current(after);
    body.return_();
    let body = body.finish();
    builder.add_body(body);
    let program = ProgramBuilderFinish::finish(
        builder,
        RuntimeLayouts::new(),
        BTreeMap::from([(intrinsic, IntrinsicKind::Push)]),
    );
    (body_id, program)
}

#[test]
fn moving_an_array_handle_preserves_backing_element_addresses() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let array_ty = array_type(&mut builder, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let return_local = body.return_local(i64_ty, scope);
    let return_place = body.direct_place(return_local);
    let first = body.binding(array_ty, scope);
    let first_place = body.direct_place(first);
    let second = body.binding(array_ty, scope);
    let second_place = body.direct_place(second);
    let index = body.binding(i64_ty, scope);
    let index_place = body.direct_place(index);
    let element = body.place(second, vec![Projection::Index(index)]);
    let ten = body.int_constant(i64_ty, 10);
    let twenty = body.int_constant(i64_ty, 20);
    let one = body.int_constant(i64_ty, 1);
    body.block();
    for local in [first, second, index, return_local] {
        body.emit_storage_live(local);
    }
    body.emit_construct(
        AggregateKind::Array { element: i64_ty },
        vec![Operand::constant(ten), Operand::constant(twenty)],
        first_place,
    );
    body.emit_move(first_place, second_place);
    body.emit_constant(one, index_place);
    body.emit_copy(element, return_place);
    body.return_();
    let body = body.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    assert!(integer_i64(&returned(machine.execute(body_id)), 20));
    let handle = match machine
        .storage()
        .cell(cell_for(&machine, second))
        .map(|cell| &cell.state)
    {
        Some(some_lang::runtime::CellState::Present(some_lang::runtime::RuntimeValue::Array(
            handle,
        ))) => handle,
        other => panic!("expected an array handle, got {other:?}"),
    };
    assert!(machine.storage().allocation_is_live(handle.allocation));
    assert!(handle
        .elements
        .iter()
        .all(|cell| machine.storage().is_live(*cell)));
    let moved_cells: Vec<_> = machine
        .trace()
        .events()
        .iter()
        .filter_map(|event| match event {
            TraceEvent::Move { cells, .. } => Some(cells.clone()),
            _ => None,
        })
        .flatten()
        .collect();
    assert_eq!(moved_cells, vec![cell_for(&machine, first)]);
}

#[test]
fn remove_shifts_left_and_returns_the_removed_element() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let array_ty = array_type(&mut builder, i64_ty);
    let exclusive_array = builder.reference_type(RefMode::Exclusive, array_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let intrinsic = IntrinsicId::from_u32(3);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let return_local = body.return_local(i64_ty, scope);
    let return_place = body.direct_place(return_local);
    let array = body.binding(array_ty, scope);
    let array_place = body.direct_place(array);
    let array_ref = body.binding(exclusive_array, scope);
    let array_ref_place = body.direct_place(array_ref);
    let index = body.binding(i64_ty, scope);
    let index_place = body.direct_place(index);
    let ten = body.int_constant(i64_ty, 10);
    let twenty = body.int_constant(i64_ty, 20);
    let thirty = body.int_constant(i64_ty, 30);
    let one = body.int_constant(i64_ty, 1);
    body.block();
    for local in [array, array_ref, index, return_local] {
        body.emit_storage_live(local);
    }
    body.emit_construct(
        AggregateKind::Array { element: i64_ty },
        vec![
            Operand::constant(ten),
            Operand::constant(twenty),
            Operand::constant(thirty),
        ],
        array_place,
    );
    body.emit_borrow(array_place, RefMode::Exclusive, array_ref_place);
    body.emit_constant(one, index_place);
    let destination = body.temporary(i64_ty, scope);
    let destination_place = body.direct_place(destination);
    body.emit_storage_live(destination);
    let call_block = body.current_block().expect("setup block");
    let after = body.block();
    body.set_current(call_block);
    body.call(
        CallSiteId::from_u32(0),
        CallTarget::Intrinsic(intrinsic),
        vec![
            reference_argument(array_ref, RefMode::Exclusive),
            value_argument(Operand::local(index)),
        ],
        destination_place,
        after,
    );
    body.set_current(after);
    body.emit_move(destination_place, return_place);
    body.return_();
    let body = body.finish();
    builder.add_body(body);
    let program = ProgramBuilderFinish::finish(
        builder,
        RuntimeLayouts::new(),
        BTreeMap::from([(intrinsic, IntrinsicKind::Remove)]),
    );

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    assert!(integer_i64(&returned(machine.execute(body_id)), 20));
    let observed = machine.storage().observe(cell_for(&machine, array));
    let (elements, _) = array_observation(&observed);
    assert_eq!(elements.len(), 2);
    assert!(integer_i64(&elements[0], 10));
    assert!(integer_i64(&elements[1], 30));
    assert_eq!(machine.trace().count(TraceEventKind::ArrayRemoval), 1);
}

#[test]
fn clear_destroys_elements_and_retains_the_backing_allocation() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let array_ty = array_type(&mut builder, i64_ty);
    let exclusive_array = builder.reference_type(RefMode::Exclusive, array_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let intrinsic = IntrinsicId::from_u32(4);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let return_local = body.return_local(i64_ty, scope);
    let return_place = body.direct_place(return_local);
    let array = body.binding(array_ty, scope);
    let array_place = body.direct_place(array);
    let array_ref = body.binding(exclusive_array, scope);
    let array_ref_place = body.direct_place(array_ref);
    let ten = body.int_constant(i64_ty, 10);
    let twenty = body.int_constant(i64_ty, 20);
    let zero = body.int_constant(i64_ty, 0);
    body.block();
    for local in [array, array_ref, return_local] {
        body.emit_storage_live(local);
    }
    body.emit_construct(
        AggregateKind::Array { element: i64_ty },
        vec![Operand::constant(ten), Operand::constant(twenty)],
        array_place,
    );
    body.emit_borrow(array_place, RefMode::Exclusive, array_ref_place);
    let destination = body.temporary(i64_ty, scope);
    let destination_place = body.direct_place(destination);
    body.emit_storage_live(destination);
    let call_block = body.current_block().expect("setup block");
    let after = body.block();
    body.set_current(call_block);
    body.call(
        CallSiteId::from_u32(0),
        CallTarget::Intrinsic(intrinsic),
        vec![reference_argument(array_ref, RefMode::Exclusive)],
        destination_place,
        after,
    );
    body.set_current(after);
    body.emit_constant(zero, return_place);
    body.return_();
    let body = body.finish();
    builder.add_body(body);
    let program = ProgramBuilderFinish::finish(
        builder,
        RuntimeLayouts::new(),
        BTreeMap::from([(intrinsic, IntrinsicKind::Clear)]),
    );

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    assert!(integer_i64(&returned(machine.execute(body_id)), 0));
    let observed = machine.storage().observe(cell_for(&machine, array));
    let (elements, _) = array_observation(&observed);
    assert!(elements.is_empty());
    assert!(matches!(observed, ObservedValue::Array { capacity: 2, .. }));
    assert_eq!(machine.trace().count(TraceEventKind::ArrayClear), 1);
    assert!(machine.trace().count(TraceEventKind::Cleanup) >= 2);
    let allocation = match observed {
        ObservedValue::Array { .. } => match machine
            .storage()
            .cell(cell_for(&machine, array))
            .map(|cell| &cell.state)
        {
            Some(some_lang::runtime::CellState::Present(
                some_lang::runtime::RuntimeValue::Array(handle),
            )) => handle.allocation,
            other => panic!("expected an array handle, got {other:?}"),
        },
        _ => unreachable!(),
    };
    assert!(machine.storage().allocation_is_live(allocation));
}

#[test]
fn nested_arrays_index_through_each_layer() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let inner_ty = array_type(&mut builder, i64_ty);
    let outer_ty = array_type(&mut builder, inner_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let return_local = body.return_local(i64_ty, scope);
    let return_place = body.direct_place(return_local);
    let first = body.binding(inner_ty, scope);
    let first_place = body.direct_place(first);
    let second = body.binding(inner_ty, scope);
    let second_place = body.direct_place(second);
    let outer = body.binding(outer_ty, scope);
    let outer_place = body.direct_place(outer);
    let outer_index = body.binding(i64_ty, scope);
    let outer_index_place = body.direct_place(outer_index);
    let inner_index = body.binding(i64_ty, scope);
    let inner_index_place = body.direct_place(inner_index);
    let element = body.place(
        outer,
        vec![
            Projection::Index(outer_index),
            Projection::Index(inner_index),
        ],
    );
    let one = body.int_constant(i64_ty, 1);
    let two = body.int_constant(i64_ty, 2);
    let three = body.int_constant(i64_ty, 3);
    let four = body.int_constant(i64_ty, 4);
    let zero = body.int_constant(i64_ty, 0);
    body.block();
    for local in [first, second, outer, outer_index, inner_index, return_local] {
        body.emit_storage_live(local);
    }
    body.emit_construct(
        AggregateKind::Array { element: i64_ty },
        vec![Operand::constant(one), Operand::constant(two)],
        first_place,
    );
    body.emit_construct(
        AggregateKind::Array { element: i64_ty },
        vec![Operand::constant(three), Operand::constant(four)],
        second_place,
    );
    body.emit_construct(
        AggregateKind::Array { element: inner_ty },
        vec![Operand::local(first), Operand::local(second)],
        outer_place,
    );
    body.emit_constant(one, outer_index_place);
    body.emit_constant(zero, inner_index_place);
    body.emit_copy(element, return_place);
    body.return_();
    let body = body.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    assert!(integer_i64(&returned(machine.execute(body_id)), 3));
}

fn parse_program(input: &[u8]) -> (BodyId, RuntimeProgram) {
    let mut builder = ProgramBuilder::new();
    let u8_ty = builder.types_mut().u8();
    let i64_ty = builder.integer_type(IntType::I64);
    let parse_error_ty = builder.nominal_type(TypeDefId::from_u32(9), Vec::new());
    let result_ty = builder.nominal_type(TypeDefId::from_u32(6), vec![i64_ty, parse_error_ty]);
    let signature = builder.register_signature(Vec::new(), result_ty, BodyKind::Function);
    let intrinsic = IntrinsicId::from_u32(19);
    let text = builder.byte_string_constant(input);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let return_local = body.return_local(result_ty, scope);
    let return_place = body.direct_place(return_local);
    let destination = body.temporary(result_ty, scope);
    let destination_place = body.direct_place(destination);
    body.block();
    body.emit_storage_live(return_local);
    body.emit_storage_live(destination);
    let call_block = body.current_block().expect("setup block");
    let after = body.block();
    body.set_current(call_block);
    body.call(
        CallSiteId::from_u32(0),
        CallTarget::Intrinsic(intrinsic),
        vec![value_argument(Operand::Constant(text))],
        destination_place,
        after,
    );
    body.set_current(after);
    body.emit_move(destination_place, return_place);
    body.return_();
    let body = body.finish();
    builder.add_body(body);
    let program = ProgramBuilderFinish::finish(
        builder,
        RuntimeLayouts::new(),
        BTreeMap::from([(intrinsic, IntrinsicKind::ParseI64)]),
    )
    .with_prelude(RuntimePrelude {
        parse_i64: Some(ParseI64Layout {
            ok_variant: VariantId::from_u32(2),
            err_variant: VariantId::from_u32(3),
            invalid_variant: VariantId::from_u32(10),
        }),
        result_definition: Some(TypeDefId::from_u32(6)),
        u8_type: Some(u8_ty),
        ..RuntimePrelude::default()
    });
    (body_id, program)
}

#[test]
fn parse_i64_is_exact_and_returns_an_ordinary_result() {
    let (body_id, program) = parse_program(b"-42");
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    match returned(machine.execute(body_id)) {
        ObservedValue::Aggregate { shape, components } => {
            assert!(matches!(
                shape,
                some_lang::runtime::AggregateShape::Variant { variant, payload_types }
                    if variant == VariantId::from_u32(2) && payload_types.len() == 1
            ));
            assert!(integer_i64(&components[0], -42));
        }
        other => panic!("expected an Ok result, got {other:?}"),
    }
    assert_eq!(
        machine.loans().len(),
        0,
        "parse must not retain an input loan"
    );

    for input in [
        b" 42".as_slice(),
        b"42 ".as_slice(),
        b"+".as_slice(),
        b"1_0".as_slice(),
    ] {
        let (body_id, program) = parse_program(input);
        let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
        match returned(machine.execute(body_id)) {
            ObservedValue::Aggregate { shape, components } => {
                assert!(matches!(
                    shape,
                    some_lang::runtime::AggregateShape::Variant { variant, payload_types }
                        if variant == VariantId::from_u32(3) && payload_types.len() == 1
                ));
                match &components[0] {
                    ObservedValue::Aggregate { shape, .. } => assert_eq!(
                        shape,
                        &some_lang::runtime::AggregateShape::Variant {
                            variant: VariantId::from_u32(10),
                            payload_types: Vec::new(),
                        }
                    ),
                    other => panic!("expected a ParseError value, got {other:?}"),
                }
            }
            other => panic!("expected an Err result, got {other:?}"),
        }
        assert_eq!(machine.loans().len(), 0);
    }
}

#[test]
fn parse_i64_range_failure_is_err_not_abort() {
    let (body_id, program) = parse_program(b"9223372036854775808");
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    match returned(machine.execute(body_id)) {
        ObservedValue::Aggregate { shape, .. } => assert!(matches!(
            shape,
            some_lang::runtime::AggregateShape::Variant { variant, payload_types }
                if variant == VariantId::from_u32(3) && payload_types.len() == 1
        )),
        other => panic!("expected an Err result, got {other:?}"),
    }
}

#[test]
fn array_intrinsic_creates_an_empty_owned_array() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let array_ty = array_type(&mut builder, i64_ty);
    let signature = builder.register_signature(Vec::new(), array_ty, BodyKind::Function);
    let intrinsic = IntrinsicId::from_u32(0);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let return_local = body.return_local(array_ty, scope);
    let return_place = body.direct_place(return_local);
    let destination = body.temporary(array_ty, scope);
    let destination_place = body.direct_place(destination);
    body.block();
    body.emit_storage_live(return_local);
    body.emit_storage_live(destination);
    let call_block = body.current_block().expect("setup block");
    let after = body.block();
    body.set_current(call_block);
    body.call_with_type_args(
        CallSiteId::from_u32(0),
        CallTarget::Intrinsic(intrinsic),
        Vec::new(),
        destination_place,
        after,
        vec![i64_ty],
    );
    body.set_current(after);
    body.emit_move(destination_place, return_place);
    body.return_();
    let body = body.finish();
    builder.add_body(body);
    let program = ProgramBuilderFinish::finish(
        builder,
        RuntimeLayouts::new(),
        BTreeMap::from([(intrinsic, IntrinsicKind::Array)]),
    );

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let observed = returned(machine.execute(body_id));
    let (elements, element_ty) = array_observation(&observed);
    assert_eq!(element_ty, i64_ty);
    assert!(elements.is_empty());
    assert_eq!(machine.trace().count(TraceEventKind::ArrayAllocation), 1);
}

#[test]
fn len_reports_slice_length_from_reference_metadata() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let usize_ty = builder.types_mut().usize();
    let array_ty = builder.inline_array_type(i64_ty, 4);
    let slice_ty = builder.slice_type(i64_ty);
    let reference_ty = builder.reference_type(RefMode::Shared, slice_ty);
    let signature = builder.register_signature(Vec::new(), usize_ty, BodyKind::Function);
    let intrinsic = IntrinsicId::from_u32(1);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let return_local = body.return_local(usize_ty, scope);
    let return_place = body.direct_place(return_local);
    let data = body.binding(array_ty, scope);
    let data_place = body.direct_place(data);
    let view = body.binding(reference_ty, scope);
    let view_place = body.direct_place(view);
    let sliced = body.place(
        data,
        vec![Projection::Subslice {
            start: None,
            end: None,
        }],
    );
    let ten = body.int_constant(i64_ty, 10);
    let twenty = body.int_constant(i64_ty, 20);
    let thirty = body.int_constant(i64_ty, 30);
    let forty = body.int_constant(i64_ty, 40);
    let destination = body.temporary(usize_ty, scope);
    let destination_place = body.direct_place(destination);
    body.block();
    for local in [data, view, return_local, destination] {
        body.emit_storage_live(local);
    }
    body.emit_construct(
        AggregateKind::InlineArray {
            element: i64_ty,
            length: 4,
        },
        vec![
            Operand::constant(ten),
            Operand::constant(twenty),
            Operand::constant(thirty),
            Operand::constant(forty),
        ],
        data_place,
    );
    body.emit_borrow(sliced, RefMode::Shared, view_place);
    let call_block = body.current_block().expect("setup block");
    let after = body.block();
    body.set_current(call_block);
    body.call(
        CallSiteId::from_u32(0),
        CallTarget::Intrinsic(intrinsic),
        vec![reference_argument(view, RefMode::Shared)],
        destination_place,
        after,
    );
    body.set_current(after);
    body.emit_copy(destination_place, return_place);
    body.return_();
    let body = body.finish();
    builder.add_body(body);
    let program = ProgramBuilderFinish::finish(
        builder,
        RuntimeLayouts::new(),
        BTreeMap::from([(intrinsic, IntrinsicKind::Len)]),
    );

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    assert_eq!(
        returned(machine.execute(body_id)),
        ObservedValue::Integer {
            ty: IntType::Usize,
            bits: 4,
        }
    );
}

#[test]
fn boxed_and_unbox_round_trip_a_value() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let box_ty = builder.nominal_type(TypeDefId::from_u32(1), vec![i64_ty]);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let boxed_intrinsic = IntrinsicId::from_u32(5);
    let unbox_intrinsic = IntrinsicId::from_u32(6);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let return_local = body.return_local(i64_ty, scope);
    let return_place = body.direct_place(return_local);
    let value = body.binding(i64_ty, scope);
    let value_place = body.direct_place(value);
    let boxed = body.binding(box_ty, scope);
    let boxed_place = body.direct_place(boxed);
    let unboxed = body.temporary(i64_ty, scope);
    let unboxed_place = body.direct_place(unboxed);
    let seven = body.int_constant(i64_ty, 7);
    body.block();
    for local in [value, boxed, unboxed, return_local] {
        body.emit_storage_live(local);
    }
    body.emit_constant(seven, value_place);
    let box_call = body.current_block().expect("setup block");
    let after_box = body.block();
    body.set_current(box_call);
    body.call_with_type_args(
        CallSiteId::from_u32(0),
        CallTarget::Intrinsic(boxed_intrinsic),
        vec![value_argument(Operand::local(value))],
        boxed_place,
        after_box,
        vec![i64_ty],
    );
    body.set_current(after_box);
    let unbox_call = body.current_block().expect("box continuation");
    let after_unbox = body.block();
    body.set_current(unbox_call);
    body.call_with_type_args(
        CallSiteId::from_u32(1),
        CallTarget::Intrinsic(unbox_intrinsic),
        vec![value_argument(Operand::local(boxed))],
        unboxed_place,
        after_unbox,
        vec![i64_ty],
    );
    body.set_current(after_unbox);
    body.emit_move(unboxed_place, return_place);
    body.return_();
    let body = body.finish();
    builder.add_body(body);
    let program = ProgramBuilderFinish::finish(
        builder,
        RuntimeLayouts::new(),
        BTreeMap::from([
            (boxed_intrinsic, IntrinsicKind::Boxed),
            (unbox_intrinsic, IntrinsicKind::Unbox),
        ]),
    );

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    assert!(integer_i64(&returned(machine.execute(body_id)), 7));
}

fn compile(text: &str) -> CompiledProgram {
    compile_source("regression_arrays_runtime.lang", text)
        .unwrap_or_else(|diagnostics| panic!("expected a compiled program, got {diagnostics:?}"))
}

#[test]
fn source_level_array_reads_execute_when_the_checker_admits_them() {
    let source = "import /fmt/raw as out;\n\
                  fn main() -> void {\n\
                      let @a: Array<i64> = [1, 2, 3];\n\
                      let x: i64 = a[1];\n\
                      let y: i64 = a[0];\n\
                      out::write_i64(x);\n\
                      out::write_bytes(\" \");\n\
                      out::write_i64(y);\n\
                  }\n";
    let program = compile(source);
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a checked program, got {diagnostics:?}"));
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    assert_eq!(
        match outcome {
            ExecutionOutcome::Returned { output, .. } => output,
            other => panic!("expected a normal return, got {other:?}"),
        },
        b"2 1"
    );
}
