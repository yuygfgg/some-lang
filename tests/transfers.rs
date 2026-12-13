//! Abstract transfer rule tests.
//!
//! These tests drive `analysis::transfer` with explicit prepared shapes and
//! small typed MIR bodies. State seeds are constructed directly so each test
//! names the exact guarantee or possible fact it is exercising.

mod support;

use std::collections::BTreeSet;

use proptest::prelude::*;
use some_lang::analysis::{
    definitely_full, definitely_vacant, transfer_operation, transfer_terminator, AbstractState,
    BaseState, BorrowRoles, CheckedEdges, CheckedStep, ContextShape, DependencyTarget, MayFact,
    MustFact, PartitionKey, UnsupportedFeature,
};
use some_lang::ids::{
    AllocationRoleId, BlockId, BodyId, CallSiteId, CleanupSetId, FieldId, LoanRoleId, LocalId,
    PlaceId, ProgramPoint, SlotId, StorageRoleId, TypeDefId,
};
use some_lang::mir::{BodyKind, CallTarget, CleanupReason, Operand, Projection, TypedBody};
use some_lang::types::{IntType, RefMode};
use support::mir_builder::ProgramBuilder;

fn point(block: BlockId, operation: u32) -> ProgramPoint {
    ProgramPoint::new(block, operation)
}

fn slot(raw: u32) -> SlotId {
    SlotId::from_u32(raw)
}

fn storage(raw: u32) -> StorageRoleId {
    StorageRoleId::from_u32(raw)
}

fn loan(raw: u32) -> LoanRoleId {
    LoanRoleId::from_u32(raw)
}

fn allocation(raw: u32) -> AllocationRoleId {
    AllocationRoleId::from_u32(raw)
}

fn state_with(
    may: impl IntoIterator<Item = MayFact>,
    must: impl IntoIterator<Item = MustFact>,
) -> AbstractState {
    AbstractState::single(
        PartitionKey::empty(),
        BaseState::reachable(may.into_iter().collect(), must.into_iter().collect()),
    )
}

fn empty_state() -> AbstractState {
    state_with([], [])
}

fn step_ok(step: CheckedStep) -> AbstractState {
    assert!(!step.is_bad(), "unexpected Bad step: {step}");
    assert!(!step.is_may_abort(), "unexpected abort step: {step}");
    step.into_successor()
        .expect("expected a continuing successor")
}

fn step_bad(step: CheckedStep) {
    assert!(step.is_bad(), "expected Bad, got {step}");
    assert!(step.into_successor().is_none());
}

fn guaranteed(check: some_lang::analysis::FactCheck) -> bool {
    check.is_guaranteed()
}

fn base_may_has(state: &AbstractState, fact: MayFact) -> bool {
    state
        .get(&PartitionKey::empty())
        .and_then(BaseState::may)
        .is_some_and(|may| may.contains(&fact))
}

fn base_must_has(state: &AbstractState, fact: MustFact) -> bool {
    state
        .get(&PartitionKey::empty())
        .and_then(BaseState::must)
        .is_some_and(|must| must.contains(&fact))
}

#[test]
fn a_scalar_write_joins_the_effect_on_each_possible_target() {
    use some_lang::analysis::{prepare_body_shape, RoleAllocator};
    use some_lang::types::definitions::Definitions;

    let mut builder = ProgramBuilder::new();
    let boolean = builder.bool_type();
    let reference = builder.reference_type(RefMode::Exclusive, boolean);
    let signature = builder.register_signature(Vec::new(), boolean, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let scope = bb.root_scope();
    bb.return_local(boolean, scope);
    let a = bb.binding(boolean, scope);
    let b = bb.binding(boolean, scope);
    let incoming = bb.binding(boolean, scope);
    let holder = bb.binding(reference, scope);
    let source = bb.direct_place(incoming);
    let destination = bb.place(holder, vec![Projection::Dereference]);
    let block = bb.block();
    bb.emit_copy(source, destination);
    bb.return_();
    let body = bb.finish();
    let shape = prepare_body_shape(
        &body,
        builder.types(),
        &Definitions::new(),
        &mut RoleAllocator::new(),
    )
    .expect("prepare scalar write")
    .shape;
    let [a, b, incoming, holder] =
        [a, b, incoming, holder].map(|id| shape.direct_local_slot(id).unwrap());
    let mut state = state_with(
        [
            MayFact::live_loan(loan(0)),
            MayFact::held_by(loan(0), holder),
            MayFact::targets(loan(0), a),
            MayFact::live_loan(loan(1)),
            MayFact::held_by(loan(1), holder),
            MayFact::targets(loan(1), b),
        ],
        [
            MustFact::full(holder),
            MustFact::can_write(holder),
            MustFact::full(a),
            MustFact::full(b),
            MustFact::full(incoming),
            MustFact::can_read(incoming),
            MustFact::BoolValue(incoming, false),
            MustFact::BoolValue(a, false),
            MustFact::BoolValue(b, true),
        ],
    );

    let after = step_ok(transfer_operation(&shape, &body, point(block, 0), &state));
    assert!(base_must_has(&after, MustFact::BoolValue(a, false)));
    for value in [false, true] {
        assert!(!base_must_has(&after, MustFact::BoolValue(b, value)));
    }

    // Suspending only the grant to b must block the entire write.
    let base = state.get_mut(&PartitionKey::empty()).unwrap();
    base.insert_may(MayFact::live_loan(loan(2)));
    base.insert_may(MayFact::parent(loan(2), loan(1)));
    base.insert_may(MayFact::targets(loan(2), b));
    step_bad(transfer_operation(&shape, &body, point(block, 0), &state));
}

#[test]
fn integer_move_leaves_the_source_vacant() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let ret_place = bb.direct_place(ret);
    let x = bb.binding(i64_ty, scope);
    let x_place = bb.direct_place(x);
    let y = bb.binding(i64_ty, scope);
    let y_place = bb.direct_place(y);
    let block = bb.block();
    bb.emit_storage_live(x);
    bb.emit_storage_live(y);
    let one = bb.int_constant(i64_ty, 1);
    bb.emit_constant(one, x_place);
    bb.emit_move(x_place, y_place);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);

    let shape = ContextShape::builder()
        .place(x_place, slot(0))
        .place(y_place, slot(1))
        .place(ret_place, slot(2))
        .direct_local(x, slot(0))
        .direct_local(y, slot(1))
        .direct_local(ret, slot(2))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(1)])
        .slot_footprint(slot(2), [storage(2)])
        .copyable(slot(0), true)
        .build();
    let program = builder.finish();
    let body = program.body(body_id).expect("body");

    let mut state = shape.entry_state().clone();
    for index in 0..4 {
        state = step_ok(transfer_operation(
            &shape,
            body,
            point(block, index),
            &state,
        ));
    }

    assert!(guaranteed(definitely_vacant(&state, slot(0))));
    assert!(guaranteed(definitely_full(&state, slot(1))));
    assert!(!base_must_has(&state, MustFact::owns(slot(0))));
}

#[test]
fn partial_record_field_move_then_drop_present_only() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let record_ty = builder.nominal_type(TypeDefId::from_u32(10), Vec::new());
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let ret_place = bb.direct_place(ret);
    let record = bb.binding(record_ty, scope);
    let record_place = bb.direct_place(record);
    let field_a = bb.place(record, vec![Projection::Field(FieldId::from_u32(0))]);
    let moved = bb.binding(i64_ty, scope);
    let moved_place = bb.direct_place(moved);
    let block = bb.block();
    bb.emit_move(field_a, moved_place);
    bb.emit_drop(record_place, CleanupReason::ExplicitDrop);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);

    let shape = ContextShape::builder()
        .place(record_place, slot(0))
        .place(field_a, slot(1))
        .place(moved_place, slot(2))
        .place(ret_place, slot(3))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(1)])
        .slot_footprint(slot(2), [storage(2)])
        .slot_footprint(slot(3), [storage(3)])
        .build();
    let program = builder.finish();
    let body = program.body(body_id).expect("body");

    // The record root is present only through ownership/read access; definite
    // Full is deliberately absent to model a partially initialized aggregate.
    let mut state = state_with(
        [],
        [
            MustFact::owns(slot(0)),
            MustFact::can_read(slot(0)),
            MustFact::full(slot(1)),
            MustFact::owns(slot(1)),
            MustFact::can_read(slot(1)),
        ],
    );

    state = step_ok(transfer_operation(&shape, body, point(block, 0), &state));
    assert!(guaranteed(definitely_vacant(&state, slot(1))));
    assert!(guaranteed(definitely_full(&state, slot(2))));

    state = step_ok(transfer_operation(&shape, body, point(block, 1), &state));
    assert!(guaranteed(definitely_vacant(&state, slot(0))));
    assert!(!base_must_has(&state, MustFact::owns(slot(0))));
}

#[test]
fn shared_reference_copy_duplicates_holder_and_dependencies() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let ret_place = bb.direct_place(ret);
    let source = bb.binding(i64_ty, scope);
    let source_place = bb.direct_place(source);
    let destination = bb.binding(i64_ty, scope);
    let destination_place = bb.direct_place(destination);
    let block = bb.block();
    bb.emit_copy(source_place, destination_place);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);

    let shape = ContextShape::builder()
        .place(source_place, slot(0))
        .place(destination_place, slot(1))
        .place(ret_place, slot(2))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(1)])
        .slot_footprint(slot(2), [storage(2)])
        .copyable(slot(0), true)
        .build();
    let program = builder.finish();
    let body = program.body(body_id).expect("body");

    let state = state_with(
        [
            MayFact::live_loan(loan(0)),
            MayFact::held_by(loan(0), slot(0)),
            MayFact::targets(loan(0), slot(9)),
            MayFact::depends(slot(0), DependencyTarget::Cell(storage(9))),
        ],
        [
            MustFact::full(slot(0)),
            MustFact::owns(slot(0)),
            MustFact::can_read(slot(0)),
        ],
    );

    let next = step_ok(transfer_operation(&shape, body, point(block, 0), &state));

    assert!(guaranteed(definitely_full(&next, slot(1))));
    assert!(base_may_has(&next, MayFact::held_by(loan(0), slot(1))));
    assert!(base_may_has(
        &next,
        MayFact::depends(slot(1), DependencyTarget::Cell(storage(9)))
    ));
    assert!(base_may_has(&next, MayFact::held_by(loan(0), slot(0))));
}

#[test]
fn child_reborrow_ends_child_first_and_restores_parent_access() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let ret_place = bb.direct_place(ret);
    let child_holder = bb.binding(i64_ty, scope);
    let child_place = bb.direct_place(child_holder);
    let parent_holder = bb.binding(i64_ty, scope);
    let parent_place = bb.direct_place(parent_holder);
    let block = bb.block();
    bb.emit_drop(child_place, CleanupReason::ExplicitDrop);
    bb.emit_drop(parent_place, CleanupReason::ExplicitDrop);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);

    let child_loan = loan(1);
    let parent_loan = loan(2);
    let shape = ContextShape::builder()
        .place(child_place, slot(1))
        .place(parent_place, slot(2))
        .place(ret_place, slot(3))
        .slot_footprint(slot(1), [storage(1)])
        .slot_footprint(slot(2), [storage(2)])
        .slot_footprint(slot(3), [storage(3)])
        .borrow(
            point(BlockId::from_u32(9), 0),
            BorrowRoles::new(child_loan, allocation(1), vec![storage(0)]),
            RefMode::Shared,
        )
        .borrow(
            point(BlockId::from_u32(9), 1),
            BorrowRoles::new(parent_loan, allocation(2), vec![storage(0)]),
            RefMode::Exclusive,
        )
        .build();
    let program = builder.finish();
    let body = program.body(body_id).expect("body");

    let seed = || {
        state_with(
            [
                MayFact::live_loan(parent_loan),
                MayFact::live_loan(child_loan),
                MayFact::held_by(parent_loan, slot(2)),
                MayFact::held_by(child_loan, slot(1)),
                MayFact::targets(parent_loan, slot(0)),
                MayFact::targets(child_loan, slot(0)),
                MayFact::parent(child_loan, parent_loan),
                MayFact::needs_address(parent_loan, storage(0)),
                MayFact::needs_address(child_loan, storage(0)),
            ],
            [
                MustFact::full(slot(0)),
                MustFact::owns(slot(0)),
                MustFact::full(slot(1)),
                MustFact::full(slot(2)),
            ],
        )
    };

    // Ending the child alone leaves the parent loan targeting the owner, so
    // owner access stays suspended.
    let child_ended = step_ok(transfer_operation(&shape, body, point(block, 0), &seed()));
    assert!(!base_may_has(&child_ended, MayFact::live_loan(child_loan)));
    assert!(base_may_has(&child_ended, MayFact::live_loan(parent_loan)));
    assert!(!base_must_has(&child_ended, MustFact::can_read(slot(0))));
    assert!(!base_must_has(&child_ended, MustFact::can_write(slot(0))));

    // The child has a separate live holder, so its authority survives the
    // parent's release. The final child drop restores access to the owner.
    let parent_ended = step_ok(transfer_operation(&shape, body, point(block, 1), &seed()));
    assert!(base_may_has(&parent_ended, MayFact::live_loan(child_loan)));
    assert!(!base_may_has(
        &parent_ended,
        MayFact::live_loan(parent_loan)
    ));
    assert!(!base_must_has(&parent_ended, MustFact::can_write(slot(0))));
    let both_ended = step_ok(transfer_operation(
        &shape,
        body,
        point(block, 0),
        &parent_ended,
    ));
    assert!(base_must_has(&both_ended, MustFact::can_read(slot(0))));
    assert!(base_must_has(&both_ended, MustFact::can_write(slot(0))));
}

#[test]
fn move_while_borrowed_is_bad_until_the_reference_is_dropped() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let ret_place = bb.direct_place(ret);
    let x = bb.binding(i64_ty, scope);
    let x_place = bb.direct_place(x);
    let y = bb.binding(i64_ty, scope);
    let y_place = bb.direct_place(y);
    let reference = bb.binding(i64_ty, scope);
    let reference_place = bb.direct_place(reference);
    let block = bb.block();
    bb.emit_move(x_place, y_place);
    bb.emit_drop(reference_place, CleanupReason::ExplicitDrop);
    bb.emit_move(x_place, y_place);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);

    let shape = ContextShape::builder()
        .place(x_place, slot(0))
        .place(y_place, slot(1))
        .place(reference_place, slot(2))
        .place(ret_place, slot(3))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(1)])
        .slot_footprint(slot(2), [storage(2)])
        .slot_footprint(slot(3), [storage(3)])
        .build();
    let program = builder.finish();
    let body = program.body(body_id).expect("body");

    let seed = state_with(
        [
            MayFact::live_loan(loan(0)),
            MayFact::held_by(loan(0), slot(2)),
            MayFact::targets(loan(0), slot(0)),
            MayFact::needs_address(loan(0), storage(0)),
        ],
        [
            MustFact::full(slot(0)),
            MustFact::owns(slot(0)),
            MustFact::can_read(slot(0)),
        ],
    );

    step_bad(transfer_operation(&shape, body, point(block, 0), &seed));

    let after_drop = step_ok(transfer_operation(&shape, body, point(block, 1), &seed));
    assert!(!base_may_has(&after_drop, MayFact::live_loan(loan(0))));

    let moved = step_ok(transfer_operation(
        &shape,
        body,
        point(block, 2),
        &after_drop,
    ));
    assert!(guaranteed(definitely_vacant(&moved, slot(0))));
    assert!(guaranteed(definitely_full(&moved, slot(1))));
}

#[test]
fn internal_borrow_cleanup_allows_the_owner_to_move() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let ret_place = bb.direct_place(ret);
    let owner = bb.binding(i64_ty, scope);
    let owner_place = bb.direct_place(owner);
    let field = bb.binding(i64_ty, scope);
    let field_place = bb.direct_place(field);
    let destination = bb.binding(i64_ty, scope);
    let destination_place = bb.direct_place(destination);
    let block = bb.block();
    bb.emit_move(owner_place, destination_place);
    bb.emit_drop(field_place, CleanupReason::ExplicitDrop);
    bb.emit_move(owner_place, destination_place);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);

    let shape = ContextShape::builder()
        .place(owner_place, slot(0))
        .place(field_place, slot(1))
        .place(destination_place, slot(2))
        .place(ret_place, slot(3))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(0)])
        .slot_footprint(slot(2), [storage(2)])
        .slot_footprint(slot(3), [storage(3)])
        .build();
    let program = builder.finish();
    let body = program.body(body_id).expect("body");

    let seed = state_with(
        [
            MayFact::live_loan(loan(0)),
            MayFact::held_by(loan(0), slot(1)),
            MayFact::targets(loan(0), slot(0)),
            MayFact::needs_address(loan(0), storage(0)),
        ],
        [
            MustFact::full(slot(0)),
            MustFact::owns(slot(0)),
            MustFact::can_read(slot(0)),
        ],
    );

    step_bad(transfer_operation(&shape, body, point(block, 0), &seed));

    let cleaned = step_ok(transfer_operation(&shape, body, point(block, 1), &seed));
    assert!(!base_may_has(&cleaned, MayFact::live_loan(loan(0))));

    let moved = step_ok(transfer_operation(&shape, body, point(block, 2), &cleaned));
    assert!(guaranteed(definitely_vacant(&moved, slot(0))));
    assert!(guaranteed(definitely_full(&moved, slot(2))));
}

#[test]
fn store_requires_a_cleaned_destination() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let ret_place = bb.direct_place(ret);
    let destination = bb.binding(i64_ty, scope);
    let destination_place = bb.direct_place(destination);
    let source = bb.binding(i64_ty, scope);
    let block = bb.block();
    bb.emit_store(destination, Operand::local(source));
    bb.emit_drop(destination_place, CleanupReason::AssignmentOverwrite);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);

    let shape = ContextShape::builder()
        .place(destination_place, slot(0))
        .place(ret_place, slot(2))
        .direct_local(destination, slot(0))
        .direct_local(source, slot(1))
        .direct_local(ret, slot(2))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(1)])
        .slot_footprint(slot(2), [storage(2)])
        .build();
    let program = builder.finish();
    let body = program.body(body_id).expect("body");

    let seed = state_with(
        [],
        [
            MustFact::full(slot(0)),
            MustFact::owns(slot(0)),
            MustFact::can_read(slot(0)),
            MustFact::valid_storage(storage(0)),
            MustFact::full(slot(1)),
            MustFact::owns(slot(1)),
            MustFact::can_read(slot(1)),
        ],
    );

    step_bad(transfer_operation(&shape, body, point(block, 0), &seed));

    let dropped = step_ok(transfer_operation(&shape, body, point(block, 1), &seed));
    assert!(guaranteed(definitely_vacant(&dropped, slot(0))));
    assert!(base_must_has(&dropped, MustFact::valid_storage(storage(0))));

    let stored = step_ok(transfer_operation(&shape, body, point(block, 0), &dropped));
    assert!(guaranteed(definitely_full(&stored, slot(0))));
    assert!(base_must_has(&stored, MustFact::owns(slot(0))));
    assert!(!base_must_has(&stored, MustFact::vacant(slot(0))));
}

#[test]
fn abort_has_no_edge_and_preserves_prior_bad() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let _ret = bb.return_local(i64_ty, scope);
    let block = bb.block();
    bb.abort();
    let finished = bb.finish();
    builder.add_body(finished);

    let shape = ContextShape::builder().build();
    let program = builder.finish();
    let body = program.body(body_id).expect("body");

    let edges = transfer_terminator(&shape, body, point(block, 0), &empty_state());
    assert!(edges.edges.is_empty());
    assert!(edges.may_abort);
    assert!(!edges.bad);
    assert!(edges.unsupported.is_none());

    let combined = edges.clone().preserve(true, false);
    assert_eq!(combined, CheckedEdges::bad());

    let aborts_later = CheckedEdges::success(Vec::new()).preserve(false, true);
    assert!(aborts_later.may_abort);
    assert!(!aborts_later.bad);
}

#[test]
fn storage_dead_with_a_live_address_requirement_is_bad() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let _ret_place = bb.direct_place(ret);
    let x = bb.binding(i64_ty, scope);
    let block = bb.block();
    bb.emit_storage_dead(x);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);

    let shape = ContextShape::builder()
        .direct_local(x, slot(0))
        .slot_footprint(slot(0), [storage(0)])
        .build();
    let program = builder.finish();
    let body = program.body(body_id).expect("body");

    let live = state_with(
        [
            MayFact::live_loan(loan(0)),
            MayFact::needs_address(loan(0), storage(0)),
        ],
        [MustFact::valid_storage(storage(0)), MustFact::full(slot(0))],
    );
    step_bad(transfer_operation(&shape, body, point(block, 0), &live));

    let harmless = state_with(
        [
            MayFact::live_loan(loan(0)),
            MayFact::needs_address(loan(0), storage(9)),
        ],
        [MustFact::valid_storage(storage(0)), MustFact::full(slot(0))],
    );
    let cleared = step_ok(transfer_operation(&shape, body, point(block, 0), &harmless));
    assert!(!base_must_has(
        &cleared,
        MustFact::valid_storage(storage(0))
    ));
    assert!(!base_must_has(&cleared, MustFact::full(slot(0))));
}

#[test]
fn unreachable_terminator_is_bad() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let _ret = bb.return_local(i64_ty, scope);
    let block = bb.block();
    bb.unreachable();
    let finished = bb.finish();
    builder.add_body(finished);

    let shape = ContextShape::builder().build();
    let program = builder.finish();
    let body = program.body(body_id).expect("body");

    let edges = transfer_terminator(&shape, body, point(block, 0), &empty_state());
    assert!(edges.bad);
    assert!(edges.edges.is_empty());
    assert!(!edges.may_abort);
    assert!(edges.unsupported.is_none());
}

#[test]
fn unsupported_terminators_and_operations_are_reported_structurally() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let ret_place = bb.direct_place(ret);
    let destination = bb.binding(i64_ty, scope);
    let destination_place = bb.direct_place(destination);
    let call_block = bb.block();
    let continuation = bb.block();
    bb.set_current(call_block);
    bb.call(
        CallSiteId::from_u32(0),
        CallTarget::Direct(BodyId::from_u32(77)),
        Vec::new(),
        destination_place,
        continuation,
    );
    bb.set_current(continuation);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);

    let shape = ContextShape::builder().build();
    let program = builder.finish();
    let body = program.body(body_id).expect("body");

    let edges = transfer_terminator(&shape, body, point(call_block, 0), &empty_state());
    assert!(!edges.bad);
    assert!(edges.edges.is_empty());
    let report = edges.unsupported.expect("structured report");
    assert_eq!(report.feature, UnsupportedFeature::Call);
    assert_eq!(report.point, point(call_block, 0));

    // A cleanup-set operation has a structured (non-Bad) unsupported result.
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let _ret = bb.return_local(i64_ty, scope);
    let block = bb.block();
    bb.emit_cleanup(CleanupSetId::from_u32(0), CleanupReason::ScopeExit);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);
    let shape = ContextShape::builder().build();
    let program = builder.finish();
    let body = program.body(body_id).expect("body");

    let step = transfer_operation(&shape, body, point(block, 0), &empty_state());
    let CheckedStep::Unsupported(report) = step else {
        panic!("expected a missing cleanup set, got {step}");
    };
    assert_eq!(report.feature, UnsupportedFeature::Cleanup);
    assert_eq!(report.body, body_id);
    assert_eq!(report.point, point(block, 0));
    let _ = ret_place;
}

#[test]
fn output_facts_and_shape_maps_are_deterministic() {
    let first = deterministic_move_state();
    let second = deterministic_move_state();
    assert_eq!(first, second);
    assert_eq!(first.to_string(), second.to_string());

    let shape = ContextShape::builder()
        .place(PlaceId::from_u32(2), slot(2))
        .place(PlaceId::from_u32(1), slot(1))
        .direct_local(LocalId::from_u32(2), slot(2))
        .direct_local(LocalId::from_u32(1), slot(1))
        .slot_footprint(slot(2), [storage(3), storage(1), storage(3)])
        .slot_footprint(slot(1), [storage(2), storage(0)])
        .build();

    assert_eq!(
        shape.places().keys().copied().collect::<Vec<_>>(),
        vec![PlaceId::from_u32(1), PlaceId::from_u32(2)]
    );
    assert_eq!(
        shape.direct_locals().keys().copied().collect::<Vec<_>>(),
        vec![LocalId::from_u32(1), LocalId::from_u32(2)]
    );
    assert_eq!(
        shape.slot_footprint(slot(2)),
        Some(&[storage(1), storage(3)][..])
    );
}

fn deterministic_move_state() -> AbstractState {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let ret_place = bb.direct_place(ret);
    let source = bb.binding(i64_ty, scope);
    let source_place = bb.direct_place(source);
    let destination = bb.binding(i64_ty, scope);
    let destination_place = bb.direct_place(destination);
    let block = bb.block();
    bb.emit_move(source_place, destination_place);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);

    let shape = ContextShape::builder()
        .place(source_place, slot(0))
        .place(destination_place, slot(1))
        .place(ret_place, slot(2))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(1)])
        .slot_footprint(slot(2), [storage(2)])
        .build();
    let program = builder.finish();
    let body = program.body(body_id).expect("body");

    let seed = state_with(
        [
            MayFact::cardinality(slot(0), some_lang::analysis::CardinalityClass::One),
            MayFact::depends(slot(0), DependencyTarget::Cell(storage(0))),
            MayFact::initialization(slot(0), some_lang::analysis::InitAlternative::Full),
        ],
        [
            MustFact::full(slot(0)),
            MustFact::owns(slot(0)),
            MustFact::can_read(slot(0)),
        ],
    );
    step_ok(transfer_operation(&shape, body, point(block, 0), &seed))
}

const MAY_POOL: [MayFact; 6] = [
    MayFact::Depends(
        SlotId::from_u32(0),
        DependencyTarget::Cell(StorageRoleId::from_u32(0)),
    ),
    MayFact::Cardinality(
        SlotId::from_u32(0),
        some_lang::analysis::CardinalityClass::One,
    ),
    MayFact::Initialization(
        SlotId::from_u32(0),
        some_lang::analysis::InitAlternative::Full,
    ),
    MayFact::Depends(
        SlotId::from_u32(3),
        DependencyTarget::Cell(StorageRoleId::from_u32(3)),
    ),
    MayFact::Cardinality(
        SlotId::from_u32(3),
        some_lang::analysis::CardinalityClass::One,
    ),
    MayFact::Initialization(
        SlotId::from_u32(3),
        some_lang::analysis::InitAlternative::Full,
    ),
];

const MUST_POOL: [MustFact; 8] = [
    MustFact::Full(SlotId::from_u32(0)),
    MustFact::Owns(SlotId::from_u32(0)),
    MustFact::CanRead(SlotId::from_u32(0)),
    MustFact::Full(SlotId::from_u32(3)),
    MustFact::Owns(SlotId::from_u32(3)),
    MustFact::CanRead(SlotId::from_u32(3)),
    MustFact::ValidStorage(StorageRoleId::from_u32(0)),
    MustFact::ValidStorage(StorageRoleId::from_u32(3)),
];

fn monotonicity_fixture() -> (ContextShape, TypedBody, BlockId) {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let ret_place = bb.direct_place(ret);
    let x = bb.binding(i64_ty, scope);
    let x_place = bb.direct_place(x);
    let y = bb.binding(i64_ty, scope);
    let y_place = bb.direct_place(y);
    let z = bb.binding(i64_ty, scope);
    let z_place = bb.direct_place(z);
    let d = bb.binding(i64_ty, scope);
    let d_place = bb.direct_place(d);
    let block = bb.block();
    bb.emit_move(x_place, y_place);
    bb.emit_copy(x_place, z_place);
    bb.emit_drop(d_place, CleanupReason::ExplicitDrop);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);

    let shape = ContextShape::builder()
        .place(x_place, slot(0))
        .place(y_place, slot(1))
        .place(z_place, slot(2))
        .place(d_place, slot(3))
        .place(ret_place, slot(4))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(1)])
        .slot_footprint(slot(2), [storage(2)])
        .slot_footprint(slot(3), [storage(3)])
        .slot_footprint(slot(4), [storage(4)])
        .copyable(slot(0), true)
        .build();
    let program = builder.finish();
    let body = program.body(body_id).expect("body").clone();
    (shape, body, block)
}

fn monotonicity_seed(may_bits: &[bool], must_bits: &[bool]) -> (AbstractState, AbstractState) {
    let mut strict_must = BTreeSet::new();
    let mut loose_must = BTreeSet::new();
    for (index, fact) in MUST_POOL.iter().enumerate() {
        strict_must.insert(*fact);
        if !must_bits.get(index).copied().unwrap_or(false) {
            loose_must.insert(*fact);
        }
    }
    let mut loose_may = BTreeSet::new();
    for (index, fact) in MAY_POOL.iter().enumerate() {
        if may_bits.get(index).copied().unwrap_or(false) {
            loose_may.insert(*fact);
        }
    }

    let strict = AbstractState::single(
        PartitionKey::empty(),
        BaseState::reachable(BTreeSet::new(), strict_must),
    );
    let loose = AbstractState::single(
        PartitionKey::empty(),
        BaseState::reachable(loose_may, loose_must),
    );
    (strict, loose)
}

fn step_leq(left: &CheckedStep, right: &CheckedStep) -> bool {
    match (left, right) {
        (_, CheckedStep::Bad(_)) => true,
        (CheckedStep::Bad(_), _) => false,
        (CheckedStep::Unsupported(_), _) => true,
        (_, CheckedStep::Unsupported(_)) => false,
        (
            CheckedStep::Continue {
                successor: a,
                may_abort: x,
            },
            CheckedStep::Continue {
                successor: b,
                may_abort: y,
            },
        ) => (!x || *y) && a.leq(b),
    }
}

proptest! {
    #[test]
    fn move_copy_drop_are_monotone(
        may_bits in prop::collection::vec(any::<bool>(), MAY_POOL.len()..=MAY_POOL.len()),
        must_bits in prop::collection::vec(any::<bool>(), MUST_POOL.len()..=MUST_POOL.len()),
    ) {
        let (shape, body, block) = monotonicity_fixture();
        let (strict, loose) = monotonicity_seed(&may_bits, &must_bits);
        prop_assert!(strict.leq(&loose));

        for index in 0..3 {
            let strict_step = transfer_operation(&shape, &body, point(block, index), &strict);
            let loose_step = transfer_operation(&shape, &body, point(block, index), &loose);
            prop_assert!(
                step_leq(&strict_step, &loose_step),
                "op {}: {:?} !<= {:?}", index, strict_step, loose_step
            );
            if strict_step.is_bad() {
                prop_assert!(loose_step.is_bad());
            }
        }
    }
}
