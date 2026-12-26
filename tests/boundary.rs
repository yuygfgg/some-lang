//! Interprocedural preparation, context-table, and boundary tests.

mod support;

use std::collections::{BTreeMap, BTreeSet};

use some_lang::analysis::{
    apply_exit, enter_call, prepare_body_shape, AbstractState, BaseState, BorrowRoles,
    CallBoundaryFeature, CallMapping, ContextKey, ContextShape, ContextTable, MayFact, MustFact,
    PartitionKey, PreparedBodyShape, RoleAllocator, Waiter, WaiterTable,
};
use some_lang::ids::{
    AllocationRoleId, BlockId, BodyId, CallSiteId, GenericParamId, LoanRoleId, PlaceId,
    ProgramPoint, SlotId, StorageRoleId, TypeId,
};
use some_lang::mir::{BodyKind, CallArgument, CallTarget, Operand, TypedBody};
use some_lang::types::definitions::Definitions;
use some_lang::types::RefMode;
use support::mir_builder::ProgramBuilder;

fn slot(raw: u32) -> SlotId {
    SlotId::from_u32(raw)
}

fn point(block: BlockId, operation: u32) -> ProgramPoint {
    ProgramPoint::new(block, operation)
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

fn base(state: &AbstractState) -> &BaseState {
    state.get(&PartitionKey::empty()).expect("empty partition")
}

fn must_has(state: &AbstractState, fact: MustFact) -> bool {
    base(state).must().is_some_and(|must| must.contains(&fact))
}

fn may_has(state: &AbstractState, fact: MayFact) -> bool {
    base(state).may().is_some_and(|may| may.contains(&fact))
}

fn prepare(
    body: &TypedBody,
    types: &some_lang::types::interner::TypeInterner,
    allocator: &mut RoleAllocator,
) -> PreparedBodyShape {
    prepare_body_shape(body, types, &Definitions::new(), allocator).expect("prepare body")
}

fn callee_mapping(callee: &PreparedBodyShape, destination: SlotId) -> CallMapping {
    let mut slots = BTreeSet::new();
    slots.extend(callee.local_types.keys().copied());
    let mut storage = BTreeSet::new();
    for footprint in callee.shape.slot_footprints().values() {
        storage.extend(footprint.iter().copied());
    }
    let mut loans = BTreeSet::new();
    for roles in callee.shape.borrows().values() {
        loans.insert(roles.loan);
    }
    let allocations = callee
        .shape
        .storage_allocations()
        .values()
        .copied()
        .collect();
    CallMapping {
        parameter_pairs: callee
            .parameter_slots
            .iter()
            .map(|parameter| (destination, *parameter))
            .collect(),
        shared_storage: BTreeSet::new(),
        shared_loans: BTreeSet::new(),
        argument_slots: Vec::new(),
        callee_return_slot: callee.return_slot,
        caller_destination_slot: destination,
        callee_local_roles: slots,
        callee_local_storage: storage,
        callee_local_loans: loans,
        callee_local_allocations: allocations,
        shared_targets: BTreeSet::new(),
        vacant_targets: BTreeSet::new(),
        ordinary_targets: BTreeSet::new(),
        ..CallMapping::default()
    }
}

#[test]
fn exhausted_role_domain_never_reuses_the_last_id() {
    let mut allocator = RoleAllocator::with_stride(u32::MAX);
    allocator.begin_body().finish();
    let mut last = allocator.begin_body();
    assert_eq!(last.alloc_slot().unwrap(), SlotId::from_u32(u32::MAX));
    assert!(last.alloc_slot().is_err());
    last.finish();
    let mut exhausted = allocator.begin_body();
    assert!(exhausted.alloc_slot().is_err());
    assert!(exhausted.alloc_slot().is_err());
}

#[test]
fn prepared_shapes_have_globally_unique_roles_and_stable_places() {
    let mut pb = ProgramBuilder::new();
    let i64_ty = pb.integer_type(some_lang::types::IntType::I64);

    let mut bodies = Vec::new();
    for _ in 0..2 {
        let signature = pb.register_signature(Vec::new(), i64_ty, BodyKind::Function);
        let mut bb = pb.body_builder(signature, BodyKind::Function);
        let body_id = bb.body_id();
        let scope = bb.root_scope();
        let x = bb.binding(i64_ty, scope);
        let x_place = bb.direct_place(x);
        let y = bb.binding(i64_ty, scope);
        let y_place = bb.direct_place(y);
        let ret = bb.return_local(i64_ty, scope);
        let ret_place = bb.direct_place(ret);
        bb.block();
        bb.emit_move(x_place, y_place);
        bb.return_();
        let body = bb.finish();
        bodies.push((
            body_id,
            body,
            vec![x_place, y_place, ret_place],
            vec![x, y, ret],
        ));
        pb.add_body(bodies.last().unwrap().1.clone());
    }
    let program = pb.finish();
    let mut allocator = RoleAllocator::with_stride(8);
    let mut prepared = Vec::new();
    for (body_id, _, places, locals) in &bodies {
        let body = program.body(*body_id).expect("body");
        let shape = prepare(body, &program.types, &mut allocator);
        for (place, local) in places.iter().zip(locals.iter()) {
            assert_eq!(
                shape.shape.place_slot(*place),
                shape.shape.direct_local_slot(*local)
            );
        }
        prepared.push(shape);
    }

    let mut seen_slots = BTreeSet::new();
    let mut seen_storage = BTreeSet::new();
    for shape in &prepared {
        for slot in shape.local_types.keys() {
            assert!(
                seen_slots.insert(*slot),
                "slot {slot} collided across bodies"
            );
        }
        for footprint in shape.shape.slot_footprints().values() {
            for storage in footprint {
                assert!(
                    seen_storage.insert(*storage),
                    "storage {storage} collided across bodies"
                );
            }
        }
    }

    let mut second_allocator = RoleAllocator::with_stride(8);
    let first = prepare(
        program.body(bodies[0].0).expect("first body"),
        &program.types,
        &mut second_allocator,
    );
    let second = prepare(
        program.body(bodies[1].0).expect("second body"),
        &program.types,
        &mut second_allocator,
    );
    assert_eq!(first, prepared[0]);
    assert_eq!(second, prepared[1]);
}

#[test]
fn borrow_sites_reserve_loan_roles_and_origins() {
    let mut pb = ProgramBuilder::new();
    let i64_ty = pb.integer_type(some_lang::types::IntType::I64);
    let reference_ty = pb.reference_type(RefMode::Shared, i64_ty);
    let signature = pb.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = pb.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let x = bb.binding(i64_ty, scope);
    let x_place = bb.direct_place(x);
    let r = bb.binding(reference_ty, scope);
    let r_place = bb.direct_place(r);
    let _ret = bb.return_local(i64_ty, scope);
    let block = bb.block();
    bb.emit_borrow(x_place, RefMode::Shared, r_place);
    bb.return_();
    let body = bb.finish();
    pb.add_body(body);
    let program = pb.finish();
    let mut allocator = RoleAllocator::new();
    let prepared = prepare(
        program.body(body_id).expect("body"),
        &program.types,
        &mut allocator,
    );
    let borrow_point = point(block, 0);
    let roles = prepared
        .shape
        .borrow_roles(borrow_point)
        .expect("borrow roles");
    assert_eq!(
        prepared.shape.borrow_mode(borrow_point),
        Some(RefMode::Shared)
    );
    assert!(prepared.shape.loan_origin(roles.loan).is_some());
    assert_eq!(prepared.shape.loan_mode(roles.loan), Some(RefMode::Shared));
}

#[test]
fn instantiation_recomputes_copyability_and_validates_arity() {
    let mut pb = ProgramBuilder::new();
    let generic = GenericParamId::from_u32(0);
    let parameter_ty = pb.types_mut().parameter(generic);
    let i64_ty = pb.integer_type(some_lang::types::IntType::I64);
    let signature = pb.register_signature(Vec::new(), parameter_ty, BodyKind::Function);
    let mut bb = pb.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let value = bb.binding(parameter_ty, scope);
    let _ret = bb.return_local(parameter_ty, scope);
    bb.block();
    bb.return_();
    let body = bb.finish();
    pb.add_body(body);
    let mut program = pb.finish();
    let mut allocator = RoleAllocator::new();
    let mut prepared = prepare(
        program.body(body_id).expect("body"),
        &program.types,
        &mut allocator,
    );
    prepared.generic_params = vec![generic];
    let value_slot = prepared.shape.direct_local_slot(value).expect("value slot");
    assert_eq!(prepared.shape.slot_copyable(value_slot), Some(false));

    let instantiated = prepared
        .instantiate(&[i64_ty], &mut program.types, &Definitions::new())
        .expect("instantiate");
    assert_eq!(instantiated.slot_copyable(value_slot), Some(true));
    assert_eq!(
        instantiated.slot_convention(value_slot),
        Some(some_lang::analysis::OwnershipConvention::OrdinaryValue)
    );

    // A second substitution adds its own fields without allocating a new
    // root or changing the template and the earlier scalar instance.
    let pair = program.types.tuple(vec![i64_ty, i64_ty]);
    let aggregate = prepared
        .instantiate(&[pair], &mut program.types, &Definitions::new())
        .expect("instantiate tuple");
    assert_eq!(aggregate.direct_local_slot(value), Some(value_slot));
    assert_eq!(
        aggregate.footprint(value_slot),
        prepared.shape.footprint(value_slot)
    );
    assert_eq!(aggregate.field_children(value_slot).len(), 2);
    assert!(instantiated.field_children(value_slot).is_empty());
    assert!(prepared.shape.field_children(value_slot).is_empty());

    let error = prepared
        .instantiate(&[], &mut program.types, &Definitions::new())
        .expect_err("arity mismatch");
    assert!(matches!(
        error,
        some_lang::analysis::PrepareError::GenericArityMismatch {
            expected: 1,
            found: 0
        }
    ));
}

#[test]
fn value_argument_copies_dependencies_and_omits_unrelated_caller_facts() {
    let mut pb = ProgramBuilder::new();
    let i64_ty = pb.integer_type(some_lang::types::IntType::I64);
    let callee_signature = pb.register_signature(
        vec![some_lang::types::ParameterContract {
            passing_type: i64_ty,
            permits_vacancy_on_error: false,
        }],
        i64_ty,
        BodyKind::Function,
    );
    let mut callee_bb = pb.body_builder(callee_signature, BodyKind::Function);
    let callee_id = callee_bb.body_id();
    let callee_scope = callee_bb.root_scope();
    let _parameter = callee_bb.parameter(i64_ty, callee_scope);
    let _callee_ret = callee_bb.return_local(i64_ty, callee_scope);
    callee_bb.block();
    callee_bb.return_();
    let callee_body = callee_bb.finish();
    pb.add_body(callee_body);

    let caller_signature = pb.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut caller_bb = pb.body_builder(caller_signature, BodyKind::Function);
    let caller_id = caller_bb.body_id();
    let caller_scope = caller_bb.root_scope();
    let x = caller_bb.binding(i64_ty, caller_scope);
    let y = caller_bb.binding(i64_ty, caller_scope);
    let dest = caller_bb.binding(i64_ty, caller_scope);
    let dest_place = caller_bb.direct_place(dest);
    let _ret = caller_bb.return_local(i64_ty, caller_scope);
    let entry = caller_bb.block();
    let continuation = caller_bb.block();
    caller_bb.set_current(entry);
    caller_bb.call(
        CallSiteId::from_u32(0),
        CallTarget::Direct(callee_id),
        vec![CallArgument::value(Operand::local(x))],
        dest_place,
        continuation,
    );
    caller_bb.set_current(continuation);
    caller_bb.return_();
    let caller_body = caller_bb.finish();
    pb.add_body(caller_body);

    let program = pb.finish();
    let mut allocator = RoleAllocator::with_stride(32);
    let callee = prepare(
        program.body(callee_id).expect("callee"),
        &program.types,
        &mut allocator,
    );
    let caller = prepare(
        program.body(caller_id).expect("caller"),
        &program.types,
        &mut allocator,
    );
    let caller_body = program.body(caller_id).expect("caller body");
    let x_slot = caller.shape.direct_local_slot(x).expect("x slot");
    let y_slot = caller.shape.direct_local_slot(y).expect("y slot");
    let dest_slot = caller.shape.direct_local_slot(dest).expect("dest slot");
    let storage = StorageRoleId::from_u32(999);
    // The outer link sorts before the inner link. It becomes reachable
    // only on a later pass through the facts.
    let middle = StorageRoleId::from_u32(998);
    let outer = StorageRoleId::from_u32(997);
    let state = state_with(
        [
            MayFact::depends(x_slot, some_lang::analysis::DependencyTarget::Cell(storage)),
            MayFact::may_alias(outer, middle),
            MayFact::may_alias(middle, storage),
            MayFact::cardinality(y_slot, some_lang::analysis::CardinalityClass::One),
        ],
        [
            MustFact::full(x_slot),
            MustFact::owns(x_slot),
            MustFact::can_read(x_slot),
            MustFact::valid_storage(storage),
            MustFact::valid_storage(outer),
            MustFact::full(y_slot),
        ],
    );

    let call_point = point(entry, 0);
    let (entry_state, mapping) = enter_call(
        &state,
        &caller.shape,
        &callee,
        caller_body,
        call_point,
        &[CallArgument::value(Operand::local(x))],
        &[],
    )
    .expect("enter call");
    let parameter = callee.parameter_slots[0];
    assert_eq!(mapping.parameter_pairs, vec![(x_slot, parameter)]);
    assert_eq!(mapping.caller_destination_slot, dest_slot);
    assert!(mapping.shared_storage.contains(&outer));
    assert!(must_has(&entry_state, MustFact::valid_storage(outer)));
    assert!(may_has(&entry_state, MayFact::may_alias(outer, middle)));
    assert!(must_has(&entry_state, MustFact::full(parameter)));
    assert!(must_has(&entry_state, MustFact::owns(parameter)));
    assert!(may_has(
        &entry_state,
        MayFact::depends(
            parameter,
            some_lang::analysis::DependencyTarget::Cell(storage)
        )
    ));
    assert!(!may_has(
        &entry_state,
        MayFact::cardinality(y_slot, some_lang::analysis::CardinalityClass::One)
    ));
    assert!(!must_has(&entry_state, MustFact::full(y_slot)));
}

#[test]
fn reference_argument_imports_target_storage_and_loan_facts() {
    let mut pb = ProgramBuilder::new();
    let i64_ty = pb.integer_type(some_lang::types::IntType::I64);
    let reference_ty = pb.reference_type(RefMode::Shared, i64_ty);
    let callee_signature = pb.register_signature(
        vec![some_lang::types::ParameterContract {
            passing_type: reference_ty,
            permits_vacancy_on_error: false,
        }],
        i64_ty,
        BodyKind::Function,
    );
    let mut callee_bb = pb.body_builder(callee_signature, BodyKind::Function);
    let callee_id = callee_bb.body_id();
    let callee_scope = callee_bb.root_scope();
    let _parameter = callee_bb.parameter(reference_ty, callee_scope);
    let _ret = callee_bb.return_local(i64_ty, callee_scope);
    callee_bb.block();
    callee_bb.return_();
    let callee_body = callee_bb.finish();
    pb.add_body(callee_body);

    let caller_signature = pb.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut caller_bb = pb.body_builder(caller_signature, BodyKind::Function);
    let caller_id = caller_bb.body_id();
    let caller_scope = caller_bb.root_scope();
    let x = caller_bb.binding(i64_ty, caller_scope);
    let x_place = caller_bb.direct_place(x);
    let r = caller_bb.binding(reference_ty, caller_scope);
    let r_place = caller_bb.direct_place(r);
    let dest = caller_bb.binding(i64_ty, caller_scope);
    let dest_place = caller_bb.direct_place(dest);
    let _ret = caller_bb.return_local(i64_ty, caller_scope);
    let entry = caller_bb.block();
    caller_bb.set_current(entry);
    caller_bb.emit_borrow(x_place, RefMode::Shared, r_place);
    let continuation = caller_bb.block();
    caller_bb.set_current(entry);
    caller_bb.call(
        CallSiteId::from_u32(0),
        CallTarget::Direct(callee_id),
        vec![CallArgument::reference(Operand::local(r), RefMode::Shared)],
        dest_place,
        continuation,
    );
    caller_bb.set_current(continuation);
    caller_bb.return_();
    let caller_body = caller_bb.finish();
    pb.add_body(caller_body);

    let program = pb.finish();
    let mut allocator = RoleAllocator::with_stride(32);
    let callee = prepare(
        program.body(callee_id).expect("callee"),
        &program.types,
        &mut allocator,
    );
    let caller = prepare(
        program.body(caller_id).expect("caller"),
        &program.types,
        &mut allocator,
    );
    let caller_body = program.body(caller_id).expect("caller body");
    let x_slot = caller.shape.direct_local_slot(x).expect("x slot");
    let r_slot = caller.shape.direct_local_slot(r).expect("r slot");
    let borrow_point = point(entry, 0);
    let roles = caller
        .shape
        .borrow_roles(borrow_point)
        .expect("borrow roles");
    let storage = roles.storage[0];
    let allocation = roles.allocation;
    let loan = roles.loan;
    let state = state_with(
        [
            MayFact::live_loan(loan),
            MayFact::held_by(loan, r_slot),
            MayFact::targets(loan, x_slot),
            MayFact::needs_address(loan, storage),
            MayFact::needs_lifetime(loan, allocation),
        ],
        [
            MustFact::full(r_slot),
            MustFact::owns(r_slot),
            MustFact::can_read(r_slot),
            MustFact::full(x_slot),
            MustFact::valid_storage(storage),
            MustFact::can_read(x_slot),
        ],
    );
    let call_point = point(entry, 1);
    let (entry_state, mapping) = enter_call(
        &state,
        &caller.shape,
        &callee,
        caller_body,
        call_point,
        &[CallArgument::reference(Operand::local(r), RefMode::Shared)],
        &[],
    )
    .expect("enter call");
    let parameter = callee.parameter_slots[0];
    assert_eq!(mapping.parameter_pairs, vec![(r_slot, parameter)]);
    assert!(mapping.shared_loans.contains(&loan));
    assert!(mapping.shared_storage.contains(&storage));
    assert!(mapping.shared_targets.contains(&x_slot));
    assert!(must_has(&entry_state, MustFact::full(x_slot)));
    assert!(must_has(&entry_state, MustFact::can_read(x_slot)));
    assert!(must_has(&entry_state, MustFact::valid_storage(storage)));
    assert!(may_has(&entry_state, MayFact::live_loan(loan)));
    assert!(may_has(&entry_state, MayFact::held_by(loan, parameter)));
    assert!(may_has(&entry_state, MayFact::targets(loan, x_slot)));
}

#[test]
fn aliasing_reference_arguments_share_target_roles() {
    let mut pb = ProgramBuilder::new();
    let i64_ty = pb.integer_type(some_lang::types::IntType::I64);
    let reference_ty = pb.reference_type(RefMode::Shared, i64_ty);
    let contract = some_lang::types::ParameterContract {
        passing_type: reference_ty,
        permits_vacancy_on_error: false,
    };
    let callee_signature =
        pb.register_signature(vec![contract, contract], i64_ty, BodyKind::Function);
    let mut callee_bb = pb.body_builder(callee_signature, BodyKind::Function);
    let callee_id = callee_bb.body_id();
    let callee_scope = callee_bb.root_scope();
    let _p0 = callee_bb.parameter(reference_ty, callee_scope);
    let _p1 = callee_bb.parameter(reference_ty, callee_scope);
    let _ret = callee_bb.return_local(i64_ty, callee_scope);
    callee_bb.block();
    callee_bb.return_();
    let callee_body = callee_bb.finish();
    pb.add_body(callee_body);

    let caller_signature = pb.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut caller_bb = pb.body_builder(caller_signature, BodyKind::Function);
    let caller_id = caller_bb.body_id();
    let caller_scope = caller_bb.root_scope();
    let x = caller_bb.binding(i64_ty, caller_scope);
    let _x_place = caller_bb.direct_place(x);
    let r = caller_bb.binding(reference_ty, caller_scope);
    let _r_place = caller_bb.direct_place(r);
    let dest = caller_bb.binding(i64_ty, caller_scope);
    let dest_place = caller_bb.direct_place(dest);
    let _ret = caller_bb.return_local(i64_ty, caller_scope);
    let entry = caller_bb.block();
    let continuation = caller_bb.block();
    caller_bb.set_current(entry);
    caller_bb.call(
        CallSiteId::from_u32(0),
        CallTarget::Direct(callee_id),
        vec![
            CallArgument::reference(Operand::local(r), RefMode::Shared),
            CallArgument::reference(Operand::local(r), RefMode::Shared),
        ],
        dest_place,
        continuation,
    );
    caller_bb.set_current(continuation);
    caller_bb.return_();
    let caller_body = caller_bb.finish();
    pb.add_body(caller_body);

    let program = pb.finish();
    let mut allocator = RoleAllocator::with_stride(32);
    let callee = prepare(
        program.body(callee_id).expect("callee"),
        &program.types,
        &mut allocator,
    );
    let caller = prepare(
        program.body(caller_id).expect("caller"),
        &program.types,
        &mut allocator,
    );
    let caller_body = program.body(caller_id).expect("caller body");
    let x_slot = caller.shape.direct_local_slot(x).expect("x slot");
    let r_slot = caller.shape.direct_local_slot(r).expect("r slot");
    let storage = StorageRoleId::from_u32(77);
    let allocation = AllocationRoleId::from_u32(78);
    let loan = LoanRoleId::from_u32(79);
    let state = state_with(
        [
            MayFact::live_loan(loan),
            MayFact::held_by(loan, r_slot),
            MayFact::targets(loan, x_slot),
            MayFact::needs_address(loan, storage),
            MayFact::needs_lifetime(loan, allocation),
        ],
        [
            MustFact::full(r_slot),
            MustFact::owns(r_slot),
            MustFact::can_read(r_slot),
            MustFact::full(x_slot),
            MustFact::valid_storage(storage),
            MustFact::can_read(x_slot),
        ],
    );
    let (entry_state, mapping) = enter_call(
        &state,
        &caller.shape,
        &callee,
        caller_body,
        point(entry, 0),
        &[
            CallArgument::reference(Operand::local(r), RefMode::Shared),
            CallArgument::reference(Operand::local(r), RefMode::Shared),
        ],
        &[],
    )
    .expect("enter call");
    assert_eq!(mapping.parameter_pairs.len(), 2);
    assert_eq!(mapping.parameter_pairs[0].0, r_slot);
    assert_eq!(mapping.parameter_pairs[1].0, r_slot);
    for parameter in &callee.parameter_slots {
        assert!(may_has(&entry_state, MayFact::held_by(loan, *parameter)));
        assert!(may_has(&entry_state, MayFact::targets(loan, x_slot)));
    }
}

#[test]
fn missing_full_argument_is_structured_error() {
    let mut pb = ProgramBuilder::new();
    let i64_ty = pb.integer_type(some_lang::types::IntType::I64);
    let callee_signature = pb.register_signature(
        vec![some_lang::types::ParameterContract {
            passing_type: i64_ty,
            permits_vacancy_on_error: false,
        }],
        i64_ty,
        BodyKind::Function,
    );
    let mut callee_bb = pb.body_builder(callee_signature, BodyKind::Function);
    let callee_id = callee_bb.body_id();
    let callee_scope = callee_bb.root_scope();
    let _p = callee_bb.parameter(i64_ty, callee_scope);
    let _ret = callee_bb.return_local(i64_ty, callee_scope);
    callee_bb.block();
    callee_bb.return_();
    let callee_body = callee_bb.finish();
    pb.add_body(callee_body);

    let caller_signature = pb.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut caller_bb = pb.body_builder(caller_signature, BodyKind::Function);
    let caller_id = caller_bb.body_id();
    let caller_scope = caller_bb.root_scope();
    let x = caller_bb.binding(i64_ty, caller_scope);
    let dest = caller_bb.binding(i64_ty, caller_scope);
    let dest_place = caller_bb.direct_place(dest);
    let _ret = caller_bb.return_local(i64_ty, caller_scope);
    let entry = caller_bb.block();
    let continuation = caller_bb.block();
    caller_bb.set_current(entry);
    caller_bb.call(
        CallSiteId::from_u32(0),
        CallTarget::Direct(callee_id),
        vec![CallArgument::value(Operand::local(x))],
        dest_place,
        continuation,
    );
    caller_bb.set_current(continuation);
    caller_bb.return_();
    let caller_body = caller_bb.finish();
    pb.add_body(caller_body);

    let program = pb.finish();
    let mut allocator = RoleAllocator::with_stride(32);
    let callee = prepare(
        program.body(callee_id).expect("callee"),
        &program.types,
        &mut allocator,
    );
    let caller = prepare(
        program.body(caller_id).expect("caller"),
        &program.types,
        &mut allocator,
    );
    let caller_body = program.body(caller_id).expect("caller body");
    let x_slot = caller.shape.direct_local_slot(x).expect("x slot");
    let state = state_with([], [MustFact::owns(x_slot)]);
    let error = enter_call(
        &state,
        &caller.shape,
        &callee,
        caller_body,
        point(entry, 0),
        &[CallArgument::value(Operand::local(x))],
        &[],
    )
    .expect_err("missing full");
    assert!(matches!(
        error.feature,
        CallBoundaryFeature::MissingFull { slot } if slot == x_slot
    ));
}

#[test]
fn exit_maps_return_replaces_destination_and_preserves_unrelated_facts() {
    let mut pb = ProgramBuilder::new();
    let i64_ty = pb.integer_type(some_lang::types::IntType::I64);
    let signature = pb.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = pb.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let _ret = bb.return_local(i64_ty, scope);
    bb.block();
    bb.return_();
    let body = bb.finish();
    pb.add_body(body);
    let program = pb.finish();
    let mut allocator = RoleAllocator::new();
    let callee = prepare(
        program.body(body_id).expect("body"),
        &program.types,
        &mut allocator,
    );
    let destination = slot(500);
    let unrelated = slot(501);
    let mapping = callee_mapping(&callee, destination);
    let storage = StorageRoleId::from_u32(900);
    let caller_suspended = state_with(
        [
            MayFact::cardinality(destination, some_lang::analysis::CardinalityClass::Zero),
            MayFact::depends(
                destination,
                some_lang::analysis::DependencyTarget::Cell(storage),
            ),
            MayFact::cardinality(unrelated, some_lang::analysis::CardinalityClass::One),
        ],
        [
            MustFact::full(destination),
            MustFact::owns(destination),
            MustFact::controls_package(destination),
            MustFact::full(unrelated),
        ],
    );
    let callee_exit = state_with(
        [],
        [
            MustFact::full(callee.return_slot),
            MustFact::owns(callee.return_slot),
            MustFact::can_read(callee.return_slot),
        ],
    );
    let caller_shape = ContextShape::builder().build();
    let result = apply_exit(
        &callee_exit,
        &callee,
        &mapping,
        &caller_suspended,
        &caller_shape,
    );
    assert!(must_has(&result, MustFact::full(destination)));
    assert!(must_has(&result, MustFact::owns(destination)));
    assert!(!must_has(&result, MustFact::controls_package(destination)));
    assert!(!may_has(
        &result,
        MayFact::cardinality(destination, some_lang::analysis::CardinalityClass::Zero)
    ));
    assert!(!may_has(
        &result,
        MayFact::depends(
            destination,
            some_lang::analysis::DependencyTarget::Cell(storage)
        )
    ));
    assert!(must_has(&result, MustFact::full(unrelated)));
    assert!(may_has(
        &result,
        MayFact::cardinality(unrelated, some_lang::analysis::CardinalityClass::One)
    ));
    assert_eq!(
        result,
        apply_exit(
            &callee_exit,
            &callee,
            &mapping,
            &caller_suspended,
            &caller_shape
        )
    );
}

#[test]
fn ended_incoming_exclusive_loan_restores_target_access() {
    let caller_shape = ContextShape::builder()
        .borrow(
            point(BlockId::from_u32(0), 0),
            BorrowRoles::new(
                LoanRoleId::from_u32(3),
                AllocationRoleId::from_u32(4),
                vec![StorageRoleId::from_u32(5)],
            ),
            RefMode::Exclusive,
        )
        .build();
    let callee_shape = ContextShape::builder().build();
    let callee = PreparedBodyShape {
        body: BodyId::from_u32(0),
        shape: callee_shape,
        parameter_slots: Vec::new(),
        parameter_modes: Vec::new(),
        return_slot: slot(10),
        generic_params: Vec::new(),
        local_types: BTreeMap::from([(slot(10), TypeId::from_u32(0))]),
    };
    let target = slot(20);
    let loan = LoanRoleId::from_u32(3);
    let mapping = CallMapping {
        parameter_pairs: Vec::new(),
        shared_storage: BTreeSet::new(),
        shared_loans: BTreeSet::from([loan]),
        argument_slots: Vec::new(),
        callee_return_slot: callee.return_slot,
        caller_destination_slot: slot(30),
        callee_local_roles: BTreeSet::from([callee.return_slot]),
        callee_local_storage: BTreeSet::new(),
        callee_local_loans: BTreeSet::new(),
        callee_local_allocations: BTreeSet::new(),
        shared_targets: BTreeSet::from([target]),
        vacant_targets: BTreeSet::new(),
        ordinary_targets: BTreeSet::from([target]),
        ..CallMapping::default()
    };
    let caller_suspended = state_with(
        [
            MayFact::live_loan(loan),
            MayFact::held_by(loan, target),
            MayFact::targets(loan, target),
        ],
        [MustFact::full(target), MustFact::can_read(target)],
    );
    let callee_exit = state_with(
        [],
        [
            MustFact::full(callee.return_slot),
            MustFact::owns(callee.return_slot),
            MustFact::can_read(callee.return_slot),
        ],
    );
    let result = apply_exit(
        &callee_exit,
        &callee,
        &mapping,
        &caller_suspended,
        &caller_shape,
    );
    assert!(!may_has(&result, MayFact::live_loan(loan)));
    assert!(!may_has(&result, MayFact::targets(loan, target)));
    assert!(must_has(&result, MustFact::can_read(target)));
    assert!(must_has(&result, MustFact::can_write(target)));
    assert!(must_has(&result, MustFact::full(target)));
}

#[test]
fn returned_incoming_loan_is_retained_and_shared_target_replaces_caller_fact() {
    let caller_shape = ContextShape::builder().build();
    let callee = PreparedBodyShape {
        body: BodyId::from_u32(0),
        shape: ContextShape::builder().build(),
        parameter_slots: Vec::new(),
        parameter_modes: Vec::new(),
        return_slot: slot(10),
        generic_params: Vec::new(),
        local_types: BTreeMap::from([(slot(10), TypeId::from_u32(0))]),
    };
    let target = slot(20);
    let loan = LoanRoleId::from_u32(3);
    let mapping = CallMapping {
        parameter_pairs: Vec::new(),
        shared_storage: BTreeSet::new(),
        shared_loans: BTreeSet::from([loan]),
        argument_slots: Vec::new(),
        callee_return_slot: callee.return_slot,
        caller_destination_slot: slot(30),
        callee_local_roles: BTreeSet::from([callee.return_slot]),
        callee_local_storage: BTreeSet::new(),
        callee_local_loans: BTreeSet::new(),
        callee_local_allocations: BTreeSet::new(),
        shared_targets: BTreeSet::from([target]),
        vacant_targets: BTreeSet::new(),
        ordinary_targets: BTreeSet::from([target]),
        ..CallMapping::default()
    };
    let caller_suspended = state_with([], [MustFact::full(target), MustFact::can_read(target)]);
    let callee_exit = state_with(
        [
            MayFact::live_loan(loan),
            MayFact::held_by(loan, callee.return_slot),
            MayFact::targets(loan, target),
        ],
        [
            MustFact::full(callee.return_slot),
            MustFact::owns(callee.return_slot),
            MustFact::can_read(callee.return_slot),
            MustFact::full(target),
        ],
    );
    let result = apply_exit(
        &callee_exit,
        &callee,
        &mapping,
        &caller_suspended,
        &caller_shape,
    );
    assert!(may_has(&result, MayFact::live_loan(loan)));
    assert!(may_has(&result, MayFact::held_by(loan, slot(30))));
    assert!(may_has(&result, MayFact::targets(loan, target)));
    assert!(must_has(&result, MustFact::full(target)));
}

#[test]
fn context_keys_and_waiters_are_deterministic() {
    let mut contexts = ContextTable::new();
    let mut may = BTreeSet::new();
    may.insert(MayFact::live_loan(LoanRoleId::from_u32(1)));
    let entry = AbstractState::single(
        PartitionKey::empty(),
        BaseState::reachable(may, BTreeSet::new()),
    );
    let key = ContextKey::new(BodyId::from_u32(0), Vec::new(), entry.clone());
    let (first, first_new) = contexts.intern(key.clone()).expect("intern");
    let (second, second_new) = contexts.intern(key).expect("intern again");
    assert_eq!(first, second);
    assert!(first_new);
    assert!(!second_new);
    let (other, _) = contexts
        .intern(ContextKey::new(
            BodyId::from_u32(0),
            vec![TypeId::from_u32(1)],
            entry,
        ))
        .expect("different args");
    assert_ne!(first, other);
    let original_key = contexts.get(first).expect("context").key().clone();
    contexts.get_mut(first).expect("context").nodes.insert(
        ProgramPoint::new(BlockId::from_u32(0), 0),
        AbstractState::reachable(PartitionKey::empty()),
    );
    assert_eq!(contexts.get(first).expect("context").key(), &original_key);
    assert_eq!(contexts.counts().contexts, 2);
    assert_eq!(contexts.counts().facts, 2);

    let mut waiters = WaiterTable::new();
    let mapping = callee_mapping(
        &PreparedBodyShape {
            body: BodyId::from_u32(0),
            shape: ContextShape::builder().build(),
            parameter_slots: Vec::new(),
            parameter_modes: Vec::new(),
            return_slot: slot(10),
            generic_params: Vec::new(),
            local_types: BTreeMap::from([(slot(10), TypeId::from_u32(0))]),
        },
        slot(20),
    );
    let waiter = Waiter {
        caller: first,
        call_site: CallSiteId::from_u32(0),
        call_point: ProgramPoint::new(BlockId::from_u32(0), 0),
        callee: first,
        continuation: BlockId::from_u32(1),
        destination: PlaceId::from_u32(1),
        callable_slot: None,
        mapping: mapping.clone(),
        suspended_caller: AbstractState::reachable(PartitionKey::empty()),
    };
    let (waiter_id, new) = waiters.insert_dedup(waiter.clone()).expect("waiter");
    let mut stronger = waiter;
    stronger.suspended_caller = state_with(
        [MayFact::cardinality(
            slot(40),
            some_lang::analysis::CardinalityClass::One,
        )],
        [],
    );
    let (same_id, new_again) = waiters.insert_dedup(stronger).expect("waiter");
    assert_eq!(waiter_id, same_id);
    assert!(new);
    assert!(!new_again);
    assert_eq!(waiters.get(waiter_id).expect("waiter").mapping, mapping);
    assert!(
        waiters.get(waiter_id).expect("waiter").suspended_caller
            != AbstractState::reachable(PartitionKey::empty())
    );
    assert_eq!(waiters.counts().waiters, 1);
    let iter: Vec<_> = waiters.iter().map(|(id, _)| id).collect();
    let again: Vec<_> = waiters.iter().map(|(id, _)| id).collect();
    assert_eq!(iter, again);
}

#[test]
fn suspended_caller_runs_survive_joins_mutation_and_repeated_inspection() {
    use some_lang::analysis::ObservationLabel;
    use some_lang::ids::ContextId;

    let mut waiters = WaiterTable::new();
    let state = |n: u32| {
        let mut caller = state_with(
            [],
            (0..n).map(|i| MustFact::valid_storage(StorageRoleId::from_u32(i))),
        );
        caller.insert(
            PartitionKey::new(vec![ObservationLabel::Closure(BodyId::from_u32(7))]),
            BaseState::reachable(
                BTreeSet::from([MayFact::live_loan(LoanRoleId::from_u32(n))]),
                (0..n).map(|i| MustFact::full(slot(i))).collect(),
            ),
        );
        caller
    };
    let mut waiter = Waiter {
        caller: ContextId::from_u32(0),
        call_site: CallSiteId::from_u32(0),
        call_point: point(BlockId::from_u32(0), 0),
        callee: ContextId::from_u32(1),
        continuation: BlockId::from_u32(1),
        destination: PlaceId::from_u32(0),
        callable_slot: None,
        mapping: CallMapping::default(),
        suspended_caller: state(32),
    };
    let (id, created) = waiters.insert_dedup(waiter.clone()).unwrap();
    assert!(created);
    assert_eq!(waiters.fact_count(), 3);
    assert_eq!(waiters.get(id), Some(&waiter));
    assert_eq!(waiters.iter().next(), Some((id, &waiter)));
    assert_eq!(waiters.fact_count(), 3);

    let joined = waiter.suspended_caller.join(&state(16));
    waiter.suspended_caller = state(16);
    assert_eq!(waiters.insert_dedup(waiter.clone()).unwrap(), (id, false));
    assert_eq!(waiters.get(id).unwrap().suspended_caller, joined);
    assert_eq!(waiters.fact_count(), 4);
    assert_eq!(waiters.insert_dedup(waiter.clone()).unwrap(), (id, false));
    assert_eq!(waiters.get(id).unwrap().suspended_caller, joined);
    assert_eq!(waiters.fact_count(), 4);

    waiters.get_mut(id).unwrap().suspended_caller = state(8);
    assert_eq!(waiters.get(id).unwrap().suspended_caller, state(8));
    assert_eq!(waiters.fact_count(), 17);
    let joined = state(8).join(&state(16));
    assert_eq!(waiters.insert_dedup(waiter).unwrap(), (id, false));
    assert_eq!(waiters.get(id).unwrap().suspended_caller, joined);
    assert_eq!(waiters.fact_count(), 4);
    assert_eq!(waiters.len(), 1);
}
