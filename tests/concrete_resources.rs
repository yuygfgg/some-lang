//! Concrete resource-model tests.
//!
//! These tests execute deliberately valid and invalid typed MIR directly. They
//! use only the public runtime API and keep all helpers in this file.

#[path = "support/program.rs"]
pub mod program;
mod support;

use some_lang::ids::{CellId, FieldId, LocalId, TypeDefId, VariantId};
use some_lang::mir::{AggregateKind, BinaryOp, BodyKind, CleanupReason, Operand, Projection};
use some_lang::runtime::{
    ExecutionLimit, ExecutionLimits, ExecutionOutcome, FieldLayout, Machine, ObservedValue,
    RecordLayout, ResourceErrorKind, RuntimeLayouts, RuntimeProgram, TraceEventKind, VariantLayout,
};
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

fn cell_for(machine: &Machine<'_>, local: LocalId) -> CellId {
    machine.activations()[0].locals[local.index()]
}

fn observed(machine: &Machine<'_>, local: LocalId) -> ObservedValue {
    machine.storage().observe(cell_for(machine, local))
}

fn violation(outcome: ExecutionOutcome) -> ResourceErrorKind {
    match outcome {
        ExecutionOutcome::ResourceViolation { violation, .. } => violation.kind,
        other => panic!("expected a resource violation, got {other:?}"),
    }
}

fn integer_i64(value: &ObservedValue, expected: u64) -> bool {
    matches!(
        value,
        ObservedValue::Integer {
            ty: IntType::I64,
            bits,
        } if *bits == expected
    )
}

#[test]
fn a_slice_loan_preserves_vacant_addresses_across_cleanup_and_relocation() {
    use some_lang::ids::LoanOriginId;
    use some_lang::runtime::{ConcreteFootprint, LoanStore, TraceSink, ValueOccurrenceId};
    use std::collections::BTreeSet;

    let mut loans = LoanStore::new();
    let loan = loans
        .create(
            LoanOriginId::from_u32(0),
            RefMode::Exclusive,
            ConcreteFootprint::from_cells([CellId::from_u64(0)]),
            BTreeSet::new(),
            ValueOccurrenceId::from_u64(1),
            vec![],
        )
        .unwrap();
    // Only the first cell is occupied. The slice still needs every even address.
    loans.set_address_requirements(loan, (0..8192).step_by(2).map(CellId::from_u64).collect());
    let unrelated = BTreeSet::from([CellId::from_u64(4095)]);
    let vacant = BTreeSet::from([CellId::from_u64(4096)]);
    assert!(loans.loans_blocking_relocation(&unrelated).is_empty());
    assert_eq!(loans.loans_blocking_relocation(&vacant), [loan]);

    let mut trace = TraceSink::new();
    let mut cleanup = |cells| {
        loans.end_internal_loans_allowing(cells, &BTreeSet::new(), &BTreeSet::new(), &mut trace)
    };
    assert!(cleanup(&unrelated).unwrap().is_empty());
    assert_eq!(
        cleanup(&vacant).unwrap_err().kind,
        ResourceErrorKind::ExternalSurvivor
    );
}

#[test]
fn integer_replacement_cleans_the_old_value() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body_builder = builder.body_builder(signature, BodyKind::Function);
    let body_id = body_builder.body_id();
    let scope = body_builder.root_scope();
    let return_local = body_builder.return_local(i64_ty, scope);
    let return_place = body_builder.direct_place(return_local);
    let x = body_builder.binding(i64_ty, scope);
    let x_place = body_builder.direct_place(x);
    body_builder.block();
    body_builder.emit_storage_live(x);
    body_builder.emit_storage_live(return_local);
    let one = body_builder.int_constant(i64_ty, 1);
    let two = body_builder.int_constant(i64_ty, 2);
    body_builder.emit_constant(one, x_place);
    body_builder.emit_store(x, Operand::constant(two));
    body_builder.emit_move(x_place, return_place);
    body_builder.return_();
    let body = body_builder.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert!(integer_i64(&returned(outcome), 2));

    assert!(machine.trace().count(TraceEventKind::Cleanup) >= 1);
    assert!(machine.trace().count(TraceEventKind::StorageLive) >= 2);
    assert_eq!(machine.activations()[0].id.raw_u64(), 0);
}

#[test]
fn partially_moved_record_cleans_only_present_components() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let record_def = TypeDefId::from_u32(10);
    let field_a = FieldId::from_u32(0);
    let field_b = FieldId::from_u32(1);
    let record_ty = builder.nominal_type(record_def, Vec::new());
    let layouts = RuntimeLayouts::new().with_record(RecordLayout::new(
        record_def,
        vec![
            FieldLayout::new(field_a, i64_ty),
            FieldLayout::new(field_b, i64_ty),
        ],
    ));
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body_builder = builder.body_builder(signature, BodyKind::Function);
    let body_id = body_builder.body_id();
    let scope = body_builder.root_scope();
    let return_local = body_builder.return_local(i64_ty, scope);
    let return_place = body_builder.direct_place(return_local);
    let record = body_builder.binding(record_ty, scope);
    let record_place = body_builder.direct_place(record);
    let moved = body_builder.binding(i64_ty, scope);
    let moved_place = body_builder.direct_place(moved);
    let field_a_place = body_builder.place(record, vec![Projection::Field(field_a)]);
    let one = body_builder.int_constant(i64_ty, 1);
    let two = body_builder.int_constant(i64_ty, 2);
    body_builder.block();
    body_builder.emit_storage_live(record);
    body_builder.emit_storage_live(moved);
    body_builder.emit_storage_live(return_local);
    body_builder.emit_construct(
        AggregateKind::Record(record_def),
        vec![Operand::constant(one), Operand::constant(two)],
        record_place,
    );
    body_builder.emit_move(field_a_place, moved_place);
    body_builder.emit_storage_dead(record);
    body_builder.emit_move(moved_place, return_place);
    body_builder.return_();
    let body = body_builder.finish();
    builder.add_body(body);
    let program = finish(builder, layouts);

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert!(integer_i64(&returned(outcome), 1));

    let record_cell = cell_for(&machine, record);
    assert!(!machine.storage().is_live(record_cell));
    assert!(machine.trace().count(TraceEventKind::Cleanup) >= 2);
}

#[test]
fn shared_reference_copy_adds_a_holder_and_blocks_move() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let reference_ty = builder.reference_type(RefMode::Shared, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body_builder = builder.body_builder(signature, BodyKind::Function);
    let body_id = body_builder.body_id();
    let scope = body_builder.root_scope();
    let return_local = body_builder.return_local(i64_ty, scope);
    let return_place = body_builder.direct_place(return_local);
    let x = body_builder.binding(i64_ty, scope);
    let x_place = body_builder.direct_place(x);
    let first = body_builder.binding(reference_ty, scope);
    let first_place = body_builder.direct_place(first);
    let second = body_builder.binding(reference_ty, scope);
    let second_place = body_builder.direct_place(second);
    let read_a = body_builder.binding(i64_ty, scope);
    let read_a_place = body_builder.direct_place(read_a);
    let read_b = body_builder.binding(i64_ty, scope);
    let read_b_place = body_builder.direct_place(read_b);
    let first_target = body_builder.place(first, vec![Projection::Dereference]);
    let second_target = body_builder.place(second, vec![Projection::Dereference]);
    let five = body_builder.int_constant(i64_ty, 5);
    body_builder.block();
    for local in [x, first, second, read_a, read_b, return_local] {
        body_builder.emit_storage_live(local);
    }
    body_builder.emit_constant(five, x_place);
    body_builder.emit_borrow(x_place, RefMode::Shared, first_place);
    body_builder.emit_copy(first_place, second_place);
    body_builder.emit_copy(first_target, read_a_place);
    body_builder.emit_copy(second_target, read_b_place);
    body_builder.emit_move(x_place, return_place);
    body_builder.return_();
    let body = body_builder.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(
        &program,
        ExecutionLimits {
            max_instructions: Some(1_000),
            ..ExecutionLimits::unlimited()
        },
    );
    let outcome = machine.execute(body_id);
    assert_eq!(violation(outcome), ResourceErrorKind::MoveBlockedByLoan);
    assert_eq!(machine.loans().len(), 1);
    assert_eq!(
        machine.loans().iter().next().unwrap().1.holders.len(),
        2,
        "shared copy must add a second holder"
    );
    assert!(integer_i64(&observed(&machine, read_a), 5));
    assert!(integer_i64(&observed(&machine, read_b), 5));
    assert_eq!(machine.trace().count(TraceEventKind::BorrowCreated), 1);
}

#[test]
fn child_reborrow_suspends_and_then_restores_the_parent() {
    let build = |end_child: bool| {
        let mut builder = ProgramBuilder::new();
        let i64_ty = builder.integer_type(IntType::I64);
        let exclusive_ty = builder.reference_type(RefMode::Exclusive, i64_ty);
        let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
        let mut body_builder = builder.body_builder(signature, BodyKind::Function);
        let body_id = body_builder.body_id();
        let scope = body_builder.root_scope();
        let return_local = body_builder.return_local(i64_ty, scope);
        let return_place = body_builder.direct_place(return_local);
        let x = body_builder.binding(i64_ty, scope);
        let x_place = body_builder.direct_place(x);
        let outer = body_builder.binding(exclusive_ty, scope);
        let outer_place = body_builder.direct_place(outer);
        let child = body_builder.binding(exclusive_ty, scope);
        let child_place = body_builder.direct_place(child);
        let read = body_builder.binding(i64_ty, scope);
        let read_place = body_builder.direct_place(read);
        let outer_target = body_builder.place(outer, vec![Projection::Dereference]);
        let five = body_builder.int_constant(i64_ty, 5);
        body_builder.block();
        for local in [x, outer, child, read, return_local] {
            body_builder.emit_storage_live(local);
        }
        body_builder.emit_constant(five, x_place);
        body_builder.emit_borrow(x_place, RefMode::Exclusive, outer_place);
        body_builder.emit_borrow(outer_target, RefMode::Exclusive, child_place);
        if end_child {
            body_builder.emit_storage_dead(child);
        }
        body_builder.emit_copy(outer_target, read_place);
        if end_child {
            body_builder.emit_storage_dead(outer);
            body_builder.emit_move(x_place, return_place);
        }
        body_builder.return_();
        let body = body_builder.finish();
        builder.add_body(body);
        (finish(builder, RuntimeLayouts::new()), body_id)
    };

    let (program, body_id) = build(false);
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert_eq!(violation(outcome), ResourceErrorKind::SuspendedAuthority);

    let (program, body_id) = build(true);
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert!(integer_i64(&returned(outcome), 5));
    assert!(machine.trace().count(TraceEventKind::Restoration) >= 1);
}

#[test]
fn internal_address_requirement_blocks_move_until_cleanup() {
    let record_def = TypeDefId::from_u32(20);
    let field_a = FieldId::from_u32(0);
    let field_b = FieldId::from_u32(1);

    let build = |drop_internal: bool| {
        let mut builder = ProgramBuilder::new();
        let i64_ty = builder.integer_type(IntType::I64);
        let shared_i64 = builder.reference_type(RefMode::Shared, i64_ty);
        let record_ty = builder.nominal_type(record_def, Vec::new());
        let layouts = RuntimeLayouts::new().with_record(RecordLayout::new(
            record_def,
            vec![
                FieldLayout::new(field_a, i64_ty),
                FieldLayout::new(field_b, shared_i64),
            ],
        ));
        let signature = builder.register_signature(Vec::new(), record_ty, BodyKind::Function);
        let mut body_builder = builder.body_builder(signature, BodyKind::Function);
        let body_id = body_builder.body_id();
        let scope = body_builder.root_scope();
        let return_local = body_builder.return_local(record_ty, scope);
        let return_place = body_builder.direct_place(return_local);
        let seed_target = body_builder.binding(i64_ty, scope);
        let seed_target_place = body_builder.direct_place(seed_target);
        let seed = body_builder.binding(shared_i64, scope);
        let seed_place = body_builder.direct_place(seed);
        let record = body_builder.binding(record_ty, scope);
        let record_place = body_builder.direct_place(record);
        let field_a_place = body_builder.place(record, vec![Projection::Field(field_a)]);
        let field_b_place = body_builder.place(record, vec![Projection::Field(field_b)]);
        let seven = body_builder.int_constant(i64_ty, 7);
        let nine = body_builder.int_constant(i64_ty, 9);
        body_builder.block();
        for local in [seed_target, seed, record, return_local] {
            body_builder.emit_storage_live(local);
        }
        body_builder.emit_constant(nine, seed_target_place);
        body_builder.emit_borrow(seed_target_place, RefMode::Shared, seed_place);
        body_builder.emit_construct(
            AggregateKind::Record(record_def),
            vec![Operand::constant(seven), Operand::local(seed)],
            record_place,
        );
        body_builder.emit_drop(field_b_place, CleanupReason::ExplicitDrop);
        body_builder.emit_borrow(field_a_place, RefMode::Shared, field_b_place);
        if drop_internal {
            body_builder.emit_drop(field_b_place, CleanupReason::ExplicitDrop);
        }
        body_builder.emit_move(record_place, return_place);
        body_builder.return_();
        let body = body_builder.finish();
        builder.add_body(body);
        (finish(builder, layouts), body_id)
    };

    let (program, body_id) = build(false);
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert_eq!(violation(outcome), ResourceErrorKind::MoveBlockedByLoan);

    let (program, body_id) = build(true);
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    match returned(outcome) {
        ObservedValue::Aggregate { components, .. } => {
            assert!(integer_i64(&components[0], 7));
            assert_eq!(components[1], ObservedValue::Vacant);
        }
        other => panic!("expected a record observation, got {other:?}"),
    }
}

#[test]
fn external_loan_blocks_move() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let shared_ty = builder.reference_type(RefMode::Shared, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body_builder = builder.body_builder(signature, BodyKind::Function);
    let body_id = body_builder.body_id();
    let scope = body_builder.root_scope();
    let return_local = body_builder.return_local(i64_ty, scope);
    let return_place = body_builder.direct_place(return_local);
    let x = body_builder.binding(i64_ty, scope);
    let x_place = body_builder.direct_place(x);
    let borrow = body_builder.binding(shared_ty, scope);
    let borrow_place = body_builder.direct_place(borrow);
    let one = body_builder.int_constant(i64_ty, 1);
    body_builder.block();
    for local in [x, borrow, return_local] {
        body_builder.emit_storage_live(local);
    }
    body_builder.emit_constant(one, x_place);
    body_builder.emit_borrow(x_place, RefMode::Shared, borrow_place);
    body_builder.emit_move(x_place, return_place);
    body_builder.return_();
    let body = body_builder.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert_eq!(violation(outcome), ResourceErrorKind::MoveBlockedByLoan);
    assert_eq!(machine.loans().len(), 1);
}

#[test]
fn abort_performs_no_source_cleanup() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let shared_ty = builder.reference_type(RefMode::Shared, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body_builder = builder.body_builder(signature, BodyKind::Function);
    let body_id = body_builder.body_id();
    let scope = body_builder.root_scope();
    let return_local = body_builder.return_local(i64_ty, scope);
    let x = body_builder.binding(i64_ty, scope);
    let x_place = body_builder.direct_place(x);
    let borrow = body_builder.binding(shared_ty, scope);
    let borrow_place = body_builder.direct_place(borrow);
    let one = body_builder.int_constant(i64_ty, 1);
    body_builder.block();
    for local in [x, borrow, return_local] {
        body_builder.emit_storage_live(local);
    }
    body_builder.emit_constant(one, x_place);
    body_builder.emit_borrow(x_place, RefMode::Shared, borrow_place);
    body_builder.abort();
    let body = body_builder.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert!(matches!(outcome, ExecutionOutcome::Aborted { .. }));
    assert_eq!(machine.trace().count(TraceEventKind::Cleanup), 0);
    assert_eq!(machine.trace().count(TraceEventKind::StorageDead), 0);
    assert_eq!(machine.loans().len(), 1);
    assert!(integer_i64(&observed(&machine, x), 1));
}

#[test]
fn store_overwrite_cleans_the_old_reference() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let shared_ty = builder.reference_type(RefMode::Shared, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body_builder = builder.body_builder(signature, BodyKind::Function);
    let body_id = body_builder.body_id();
    let scope = body_builder.root_scope();
    let return_local = body_builder.return_local(i64_ty, scope);
    let return_place = body_builder.direct_place(return_local);
    let x = body_builder.binding(i64_ty, scope);
    let x_place = body_builder.direct_place(x);
    let y = body_builder.binding(i64_ty, scope);
    let y_place = body_builder.direct_place(y);
    let reference = body_builder.binding(shared_ty, scope);
    let reference_place = body_builder.direct_place(reference);
    let incoming = body_builder.binding(shared_ty, scope);
    let incoming_place = body_builder.direct_place(incoming);
    let reference_target = body_builder.place(reference, vec![Projection::Dereference]);
    let five = body_builder.int_constant(i64_ty, 5);
    let nine = body_builder.int_constant(i64_ty, 9);
    body_builder.block();
    for local in [x, y, reference, incoming, return_local] {
        body_builder.emit_storage_live(local);
    }
    body_builder.emit_constant(five, x_place);
    body_builder.emit_constant(nine, y_place);
    body_builder.emit_borrow(x_place, RefMode::Shared, reference_place);
    body_builder.emit_borrow(y_place, RefMode::Shared, incoming_place);
    body_builder.emit_store(reference, Operand::local(incoming));
    body_builder.emit_copy(reference_target, return_place);
    body_builder.return_();
    let body = body_builder.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert!(integer_i64(&returned(outcome), 9));
    assert_eq!(machine.loans().len(), 1);
    assert!(machine.trace().count(TraceEventKind::Cleanup) >= 1);
    assert!(machine.trace().count(TraceEventKind::BorrowEnded) >= 1);
}

#[test]
fn checked_arithmetic_and_bounds_abort_without_cleanup() {
    let mut builder = ProgramBuilder::new();
    let i8_ty = builder.integer_type(IntType::I8);
    let signature = builder.register_signature(Vec::new(), i8_ty, BodyKind::Function);
    let mut body_builder = builder.body_builder(signature, BodyKind::Function);
    let body_id = body_builder.body_id();
    let scope = body_builder.root_scope();
    let return_local = body_builder.return_local(i8_ty, scope);
    let return_place = body_builder.direct_place(return_local);
    let max = body_builder.int_constant(i8_ty, 127);
    let one = body_builder.int_constant(i8_ty, 1);
    body_builder.block();
    body_builder.emit_storage_live(return_local);
    body_builder.emit_binary(
        BinaryOp::Add,
        Operand::constant(max),
        Operand::constant(one),
        return_place,
    );
    body_builder.return_();
    let body = body_builder.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    match outcome {
        ExecutionOutcome::Aborted { reason, .. } => {
            assert_eq!(
                reason.kind,
                some_lang::runtime::AbortReasonKind::ArithmeticOverflow
            );
        }
        other => panic!("expected arithmetic abort, got {other:?}"),
    }
    assert_eq!(machine.trace().count(TraceEventKind::Cleanup), 0);

    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let array_ty = builder.inline_array_type(i64_ty, 2);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body_builder = builder.body_builder(signature, BodyKind::Function);
    let body_id = body_builder.body_id();
    let scope = body_builder.root_scope();
    let return_local = body_builder.return_local(i64_ty, scope);
    let return_place = body_builder.direct_place(return_local);
    let array = body_builder.binding(array_ty, scope);
    let array_place = body_builder.direct_place(array);
    let index = body_builder.binding(i64_ty, scope);
    let index_place = body_builder.direct_place(index);
    let element_place = body_builder.place(array, vec![Projection::Index(index)]);
    let zero = body_builder.int_constant(i64_ty, 0);
    let five = body_builder.int_constant(i64_ty, 5);
    let six = body_builder.int_constant(i64_ty, 6);
    body_builder.block();
    for local in [array, index, return_local] {
        body_builder.emit_storage_live(local);
    }
    body_builder.emit_construct(
        AggregateKind::InlineArray {
            element: i64_ty,
            length: 2,
        },
        vec![Operand::constant(five), Operand::constant(six)],
        array_place,
    );
    let three = body_builder.int_constant(i64_ty, 3);
    body_builder.emit_constant(zero, index_place);
    body_builder.emit_store(index, Operand::constant(three));
    body_builder.emit_copy(element_place, return_place);
    body_builder.return_();
    let body = body_builder.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    match outcome {
        ExecutionOutcome::Aborted { reason, .. } => {
            assert_eq!(
                reason.kind,
                some_lang::runtime::AbortReasonKind::BoundsFailure
            );
        }
        other => panic!("expected bounds abort, got {other:?}"),
    }
}

#[test]
fn instruction_limit_reports_incomplete_without_cleanup() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body_builder = builder.body_builder(signature, BodyKind::Function);
    let body_id = body_builder.body_id();
    let scope = body_builder.root_scope();
    let return_local = body_builder.return_local(i64_ty, scope);
    let return_place = body_builder.direct_place(return_local);
    let one = body_builder.int_constant(i64_ty, 1);
    body_builder.block();
    body_builder.emit_storage_live(return_local);
    body_builder.emit_constant(one, return_place);
    body_builder.return_();
    let body = body_builder.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::with_instruction_limit(1));
    let outcome = machine.execute(body_id);
    match outcome {
        ExecutionOutcome::Incomplete { limit, .. } => {
            assert_eq!(limit, ExecutionLimit::Instructions)
        }
        other => panic!("expected incomplete execution, got {other:?}"),
    }
    assert_eq!(machine.instruction_count(), 1);
    assert_eq!(machine.trace().count(TraceEventKind::Cleanup), 0);
    assert_eq!(machine.trace().count(TraceEventKind::StorageDead), 0);
}

#[test]
fn stale_reference_after_storage_dead_is_a_violation() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let shared_ty = builder.reference_type(RefMode::Shared, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body_builder = builder.body_builder(signature, BodyKind::Function);
    let body_id = body_builder.body_id();
    let scope = body_builder.root_scope();
    let return_local = body_builder.return_local(i64_ty, scope);
    let x = body_builder.binding(i64_ty, scope);
    let x_place = body_builder.direct_place(x);
    let borrow = body_builder.binding(shared_ty, scope);
    let borrow_place = body_builder.direct_place(borrow);
    let read = body_builder.binding(i64_ty, scope);
    let read_place = body_builder.direct_place(read);
    let target = body_builder.place(borrow, vec![Projection::Dereference]);
    let one = body_builder.int_constant(i64_ty, 1);
    body_builder.block();
    for local in [x, borrow, read, return_local] {
        body_builder.emit_storage_live(local);
    }
    body_builder.emit_constant(one, x_place);
    body_builder.emit_borrow(x_place, RefMode::Shared, borrow_place);
    body_builder.emit_storage_dead(x);
    body_builder.emit_copy(target, read_place);
    body_builder.return_();
    let body = body_builder.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert_eq!(violation(outcome), ResourceErrorKind::StaleReference);
    assert_eq!(machine.trace().count(TraceEventKind::StorageDead), 1);
}

#[test]
fn use_after_move_is_a_violation() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body_builder = builder.body_builder(signature, BodyKind::Function);
    let body_id = body_builder.body_id();
    let scope = body_builder.root_scope();
    let return_local = body_builder.return_local(i64_ty, scope);
    let x = body_builder.binding(i64_ty, scope);
    let x_place = body_builder.direct_place(x);
    let y = body_builder.binding(i64_ty, scope);
    let y_place = body_builder.direct_place(y);
    let z = body_builder.binding(i64_ty, scope);
    let z_place = body_builder.direct_place(z);
    let one = body_builder.int_constant(i64_ty, 1);
    body_builder.block();
    for local in [x, y, z, return_local] {
        body_builder.emit_storage_live(local);
    }
    body_builder.emit_constant(one, x_place);
    body_builder.emit_move(x_place, y_place);
    body_builder.emit_copy(x_place, z_place);
    body_builder.return_();
    let body = body_builder.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert_eq!(violation(outcome), ResourceErrorKind::UseAfterMove);
}

#[test]
fn double_exclusive_borrow_is_a_violation() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let exclusive_ty = builder.reference_type(RefMode::Exclusive, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body_builder = builder.body_builder(signature, BodyKind::Function);
    let body_id = body_builder.body_id();
    let scope = body_builder.root_scope();
    let return_local = body_builder.return_local(i64_ty, scope);
    let x = body_builder.binding(i64_ty, scope);
    let x_place = body_builder.direct_place(x);
    let first = body_builder.binding(exclusive_ty, scope);
    let first_place = body_builder.direct_place(first);
    let second = body_builder.binding(exclusive_ty, scope);
    let second_place = body_builder.direct_place(second);
    let one = body_builder.int_constant(i64_ty, 1);
    body_builder.block();
    for local in [x, first, second, return_local] {
        body_builder.emit_storage_live(local);
    }
    body_builder.emit_constant(one, x_place);
    body_builder.emit_borrow(x_place, RefMode::Exclusive, first_place);
    body_builder.emit_borrow(x_place, RefMode::Exclusive, second_place);
    body_builder.return_();
    let body = body_builder.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert_eq!(violation(outcome), ResourceErrorKind::ExclusiveConflict);
}

#[test]
fn moving_a_borrowed_place_is_a_violation() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let shared_ty = builder.reference_type(RefMode::Shared, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body_builder = builder.body_builder(signature, BodyKind::Function);
    let body_id = body_builder.body_id();
    let scope = body_builder.root_scope();
    let return_local = body_builder.return_local(i64_ty, scope);
    let return_place = body_builder.direct_place(return_local);
    let x = body_builder.binding(i64_ty, scope);
    let x_place = body_builder.direct_place(x);
    let borrow = body_builder.binding(shared_ty, scope);
    let borrow_place = body_builder.direct_place(borrow);
    let one = body_builder.int_constant(i64_ty, 1);
    body_builder.block();
    for local in [x, borrow, return_local] {
        body_builder.emit_storage_live(local);
    }
    body_builder.emit_constant(one, x_place);
    body_builder.emit_borrow(x_place, RefMode::Shared, borrow_place);
    body_builder.emit_move(x_place, return_place);
    body_builder.return_();
    let body = body_builder.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert_eq!(violation(outcome), ResourceErrorKind::MoveBlockedByLoan);
}

#[test]
fn box_handle_movement_preserves_payload_and_unboxing_relocates() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let box_ty = builder.nominal_type(TypeDefId::from_u32(30), Vec::new());
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body_builder = builder.body_builder(signature, BodyKind::Function);
    let body_id = body_builder.body_id();
    let scope = body_builder.root_scope();
    let return_local = body_builder.return_local(i64_ty, scope);
    let return_place = body_builder.direct_place(return_local);
    let first = body_builder.binding(box_ty, scope);
    let first_place = body_builder.direct_place(first);
    let second = body_builder.binding(box_ty, scope);
    let second_place = body_builder.direct_place(second);
    let payload = body_builder.place(second, vec![Projection::Dereference]);
    let seven = body_builder.int_constant(i64_ty, 7);
    body_builder.block();
    for local in [first, second, return_local] {
        body_builder.emit_storage_live(local);
    }
    body_builder.emit_construct(
        AggregateKind::Box(i64_ty),
        vec![Operand::constant(seven)],
        first_place,
    );
    body_builder.emit_move(first_place, second_place);
    body_builder.emit_move(payload, return_place);
    body_builder.return_();
    let body = body_builder.finish();
    builder.add_body(body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert!(integer_i64(&returned(outcome), 7));
    assert!(machine.trace().count(TraceEventKind::Move) >= 2);
}

#[test]
fn variant_construction_and_switch_tag_select_the_active_payload() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let variant_id = VariantId::from_u32(3);
    let enum_def = TypeDefId::from_u32(31);
    let enum_ty = builder.nominal_type(enum_def, Vec::new());
    let layouts = RuntimeLayouts::new().with_variant(VariantLayout::new(variant_id, vec![i64_ty]));
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body_builder = builder.body_builder(signature, BodyKind::Function);
    let body_id = body_builder.body_id();
    let scope = body_builder.root_scope();
    let return_local = body_builder.return_local(i64_ty, scope);
    let return_place = body_builder.direct_place(return_local);
    let value = body_builder.binding(enum_ty, scope);
    let value_place = body_builder.direct_place(value);
    let payload = body_builder.place(value, vec![Projection::VariantPayload(variant_id, 0)]);
    let nine = body_builder.int_constant(i64_ty, 9);
    let entry = body_builder.block();
    body_builder.emit_storage_live(value);
    body_builder.emit_storage_live(return_local);
    body_builder.emit_construct(
        AggregateKind::Variant(variant_id, 1),
        vec![Operand::constant(nine)],
        value_place,
    );
    let matched = body_builder.block();
    body_builder.set_current(entry);
    body_builder.switch_tag(value_place, vec![(variant_id, matched)]);
    body_builder.set_current(matched);
    body_builder.emit_move(payload, return_place);
    body_builder.return_();
    let body = body_builder.finish();
    builder.add_body(body);
    let program = finish(builder, layouts);

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert!(integer_i64(&returned(outcome), 9));
}

#[test]
fn direct_call_uses_the_explicit_activation_stack() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let parameter = some_lang::types::ParameterContract {
        passing_type: i64_ty,
        permits_vacancy_on_error: false,
    };
    let callee_signature = builder.register_signature(vec![parameter], i64_ty, BodyKind::Function);
    let mut callee = builder.body_builder(callee_signature, BodyKind::Function);
    let callee_id = callee.body_id();
    let callee_scope = callee.root_scope();
    let parameter_local = callee.parameter(i64_ty, callee_scope);
    let parameter_place = callee.direct_place(parameter_local);
    let callee_return = callee.return_local(i64_ty, callee_scope);
    let callee_return_place = callee.direct_place(callee_return);
    callee.block();
    callee.emit_storage_live(callee_return);
    callee.emit_move(parameter_place, callee_return_place);
    callee.return_();
    let callee_body = callee.finish();
    builder.add_body(callee_body);

    let caller_signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut caller = builder.body_builder(caller_signature, BodyKind::Function);
    let caller_id = caller.body_id();
    let caller_scope = caller.root_scope();
    let caller_return = caller.return_local(i64_ty, caller_scope);
    let caller_return_place = caller.direct_place(caller_return);
    let seven = caller.int_constant(i64_ty, 7);
    let entry = caller.block();
    caller.emit_storage_live(caller_return);
    let continuation = caller.block();
    caller.set_current(entry);
    caller.call(
        some_lang::ids::CallSiteId::from_u32(0),
        some_lang::mir::CallTarget::Direct(callee_id),
        vec![value_argument(Operand::constant(seven))],
        caller_return_place,
        continuation,
    );
    caller.set_current(continuation);
    caller.return_();
    let caller_body = caller.finish();
    builder.add_body(caller_body);
    let program = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let outcome = machine.execute(caller_id);
    assert!(integer_i64(&returned(outcome), 7));
    assert!(machine.trace().count(TraceEventKind::StorageLive) >= 2);
}
