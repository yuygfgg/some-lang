mod support;

use std::collections::BTreeSet;

use some_lang::analysis::{
    analyze_body, definitely_full, definitely_vacant, has_access, AbstractState, AccessKind,
    AnalysisFailure, AnalysisLimits, BaseState, BorrowRoles, ContextShape, LimitKind, MayFact,
    MustFact, PartitionKey, UnsupportedFeature,
};
use some_lang::ids::{
    AllocationRoleId, BlockId, BodyId, CallSiteId, CleanupSetId, FieldId, LoanRoleId, ProgramPoint,
    SlotId, StorageRoleId,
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

fn base(state: &AbstractState) -> &BaseState {
    state.get(&PartitionKey::empty()).expect("empty partition")
}

fn must_has(state: &AbstractState, fact: MustFact) -> bool {
    base(state).must().is_some_and(|must| must.contains(&fact))
}

fn may_has(state: &AbstractState, fact: MayFact) -> bool {
    base(state).may().is_some_and(|may| may.contains(&fact))
}

fn live_loans(state: &AbstractState) -> BTreeSet<LoanRoleId> {
    state
        .iter()
        .filter_map(|(_, base)| base.may())
        .flat_map(|may| may.iter())
        .filter_map(|fact| match fact {
            MayFact::LiveLoan(role) => Some(*role),
            _ => None,
        })
        .collect()
}

fn linear_move_fixture() -> (TypedBody, BlockId, ContextShape) {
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
        .build();
    let body = builder.finish().body(body_id).expect("linear body").clone();
    (body, block, shape)
}

#[test]
fn linear_move_reaches_return_with_the_source_vacant() {
    let (body, block, shape) = linear_move_fixture();
    let analysis = analyze_body(&body, &shape, &AnalysisLimits::default()).expect("analysis");

    assert!(!analysis.bad);
    assert!(!analysis.may_abort);
    assert_eq!(analysis.return_states.len(), 1);

    let terminator = point(block, 4);
    let end = analysis
        .node_states
        .get(&terminator)
        .expect("terminator state");
    assert!(definitely_vacant(end, slot(0)).is_guaranteed());
    assert!(definitely_full(end, slot(1)).is_guaranteed());
    assert!(definitely_vacant(&analysis.return_states[0], slot(0)).is_guaranteed());
}

#[test]
fn partial_record_field_move_then_drop_cleans_only_present_components() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let record_ty = builder.nominal_type(some_lang::ids::TypeDefId::from_u32(10), Vec::new());
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let ret_place = bb.direct_place(ret);
    let record = bb.binding(record_ty, scope);
    let record_place = bb.direct_place(record);
    let field = bb.place(record, vec![Projection::Field(FieldId::from_u32(0))]);
    let moved = bb.binding(i64_ty, scope);
    let moved_place = bb.direct_place(moved);
    bb.block();
    bb.emit_move(field, moved_place);
    bb.emit_drop(record_place, CleanupReason::ExplicitDrop);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);

    let shape = ContextShape::builder()
        .place(record_place, slot(0))
        .place(field, slot(1))
        .place(moved_place, slot(2))
        .place(ret_place, slot(3))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(1)])
        .slot_footprint(slot(2), [storage(2)])
        .slot_footprint(slot(3), [storage(3)])
        .value_parameter(slot(1))
        .build();
    let body = builder.finish().body(body_id).expect("record body").clone();
    let analysis = analyze_body(&body, &shape, &AnalysisLimits::default()).expect("analysis");

    assert!(!analysis.bad);
    assert!(!analysis.may_abort);
    assert_eq!(analysis.return_states.len(), 1);
    let end = &analysis.return_states[0];
    assert!(definitely_vacant(end, slot(0)).is_guaranteed());
    assert!(definitely_vacant(end, slot(1)).is_guaranteed());
    assert!(definitely_full(end, slot(2)).is_guaranteed());
    assert!(must_has(end, MustFact::owns(slot(2))));
    assert!(!must_has(end, MustFact::owns(slot(0))));
    assert!(!must_has(end, MustFact::owns(slot(1))));
}

fn branch_join_fixture() -> (TypedBody, BlockId, BlockId, ContextShape) {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let bool_ty = builder.bool_type();
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let ret_place = bb.direct_place(ret);
    let x = bb.parameter(i64_ty, scope);
    let x_place = bb.direct_place(x);
    let condition = bb.binding(bool_ty, scope);
    let reference = bb.binding(i64_ty, scope);
    let reference_place = bb.direct_place(reference);

    let entry = bb.block();
    let then_block = bb.block();
    let else_block = bb.block();
    let merge = bb.block();

    bb.set_current(entry);
    bb.emit_storage_live(x);
    bb.branch(Operand::local(condition), then_block, else_block);
    bb.set_current(then_block);
    bb.emit_borrow(x_place, RefMode::Exclusive, reference_place);
    bb.goto(merge);
    bb.set_current(else_block);
    bb.goto(merge);
    bb.set_current(merge);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);

    let shape = ContextShape::builder()
        .place(x_place, slot(0))
        .place(reference_place, slot(1))
        .place(ret_place, slot(2))
        .direct_local(x, slot(0))
        .direct_local(reference, slot(1))
        .direct_local(ret, slot(2))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(1)])
        .slot_footprint(slot(2), [storage(2)])
        .exclusive_parameter(slot(0))
        .borrow(
            point(then_block, 0),
            BorrowRoles::new(loan(0), allocation(0), vec![storage(0)]),
            RefMode::Exclusive,
        )
        .build();
    let body = builder.finish().body(body_id).expect("branch body").clone();
    (body, merge, entry, shape)
}

#[test]
fn branch_join_intersects_must_facts() {
    let (body, merge, _entry, shape) = branch_join_fixture();
    let analysis = analyze_body(&body, &shape, &AnalysisLimits::default()).expect("analysis");

    assert!(!analysis.bad);
    assert_eq!(analysis.return_states.len(), 1);
    let merged = analysis
        .node_states
        .get(&point(merge, 0))
        .expect("merge state");

    assert!(!has_access(merged, slot(0), AccessKind::Read).is_guaranteed());
    assert!(!has_access(merged, slot(0), AccessKind::Write).is_guaranteed());
    assert!(!has_access(merged, slot(1), AccessKind::Write).is_guaranteed());
    assert!(has_access(merged, slot(0), AccessKind::Own).is_guaranteed());
}

#[test]
fn loop_borrow_then_end_converges_without_new_roles() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let bool_ty = builder.bool_type();
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let ret_place = bb.direct_place(ret);
    let x = bb.parameter(i64_ty, scope);
    let x_place = bb.direct_place(x);
    let condition = bb.binding(bool_ty, scope);
    let reference = bb.binding(i64_ty, scope);
    let reference_place = bb.direct_place(reference);

    let preheader = bb.block();
    let header = bb.block();
    let latch = bb.block();
    let exit = bb.block();

    bb.set_current(preheader);
    bb.emit_storage_live(x);
    bb.goto(header);
    bb.set_current(header);
    bb.emit_borrow(x_place, RefMode::Shared, reference_place);
    bb.goto(latch);
    bb.set_current(latch);
    bb.emit_drop(reference_place, CleanupReason::ExplicitDrop);
    bb.branch(Operand::local(condition), header, exit);
    bb.set_current(exit);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);

    let shape = ContextShape::builder()
        .place(x_place, slot(0))
        .place(reference_place, slot(1))
        .place(ret_place, slot(2))
        .direct_local(x, slot(0))
        .direct_local(reference, slot(1))
        .direct_local(ret, slot(2))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(1)])
        .slot_footprint(slot(2), [storage(2)])
        .value_parameter(slot(0))
        .borrow(
            point(header, 0),
            BorrowRoles::new(loan(0), allocation(0), vec![storage(0)]),
            RefMode::Shared,
        )
        .build();
    let body = builder.finish().body(body_id).expect("loop body").clone();

    let first = analyze_body(&body, &shape, &AnalysisLimits::default()).expect("analysis");
    let second = analyze_body(&body, &shape, &AnalysisLimits::default()).expect("second analysis");

    assert!(!first.bad);
    assert!(!first.may_abort);
    assert_eq!(first.return_states.len(), 1);
    assert!(first.processed_items <= 16);
    assert_eq!(first.node_states, second.node_states);
    assert_eq!(first.processed_items, second.processed_items);
    assert_eq!(
        first.node_states.get(&point(header, 0)),
        second.node_states.get(&point(header, 0))
    );

    let all_loans: BTreeSet<LoanRoleId> = first
        .node_states
        .values()
        .flat_map(live_loans)
        .chain(first.return_states.iter().flat_map(live_loans))
        .collect();
    assert!(all_loans.iter().all(|role| *role == loan(0)));
    assert!(live_loans(&first.return_states[0]).is_empty());
}

fn borrow_move_fixture(drop_reference: bool) -> (TypedBody, ContextShape) {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let ret_place = bb.direct_place(ret);
    let x = bb.parameter(i64_ty, scope);
    let x_place = bb.direct_place(x);
    let reference = bb.binding(i64_ty, scope);
    let reference_place = bb.direct_place(reference);
    let y = bb.binding(i64_ty, scope);
    let y_place = bb.direct_place(y);
    let block = bb.block();
    bb.emit_storage_live(x);
    bb.emit_borrow(x_place, RefMode::Shared, reference_place);
    if drop_reference {
        bb.emit_drop(reference_place, CleanupReason::ExplicitDrop);
    }
    bb.emit_move(x_place, y_place);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);

    let shape = ContextShape::builder()
        .place(x_place, slot(0))
        .place(reference_place, slot(1))
        .place(y_place, slot(2))
        .place(ret_place, slot(3))
        .direct_local(x, slot(0))
        .direct_local(reference, slot(1))
        .direct_local(y, slot(2))
        .direct_local(ret, slot(3))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(1)])
        .slot_footprint(slot(2), [storage(2)])
        .slot_footprint(slot(3), [storage(3)])
        .value_parameter(slot(0))
        .borrow(
            point(block, 1),
            BorrowRoles::new(loan(0), allocation(0), vec![storage(0)]),
            RefMode::Shared,
        )
        .build();
    let body = builder
        .finish()
        .body(body_id)
        .expect("borrow move body")
        .clone();
    (body, shape)
}

#[test]
fn moving_a_borrowed_value_is_bad_and_never_returns() {
    let (body, shape) = borrow_move_fixture(false);
    let analysis = analyze_body(&body, &shape, &AnalysisLimits::default()).expect("analysis");

    assert!(analysis.bad);
    assert!(analysis.return_states.is_empty());
}

#[test]
fn ending_the_reference_allows_the_move_and_return() {
    let (body, shape) = borrow_move_fixture(true);
    let analysis = analyze_body(&body, &shape, &AnalysisLimits::default()).expect("analysis");

    assert!(!analysis.bad);
    assert!(!analysis.may_abort);
    assert_eq!(analysis.return_states.len(), 1);
    let end = &analysis.return_states[0];
    assert!(definitely_vacant(end, slot(0)).is_guaranteed());
    assert!(definitely_full(end, slot(2)).is_guaranteed());
    assert!(live_loans(end).is_empty());
}

#[test]
fn abort_has_no_return_and_keeps_prior_bad() {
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
    let body = builder.finish().body(body_id).expect("abort body").clone();

    let analysis = analyze_body(&body, &shape, &AnalysisLimits::default()).expect("analysis");
    assert!(!analysis.bad);
    assert!(analysis.may_abort);
    assert!(analysis.return_states.is_empty());
    assert_eq!(analysis.node_states.len(), 1);
    assert!(analysis.node_states.contains_key(&point(block, 0)));

    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let bool_ty = builder.bool_type();
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let _ret = bb.return_local(i64_ty, scope);
    let condition = bb.binding(bool_ty, scope);
    let x = bb.binding(i64_ty, scope);
    let x_place = bb.direct_place(x);
    let y = bb.binding(i64_ty, scope);
    let y_place = bb.direct_place(y);
    let entry = bb.block();
    let bad_block = bb.block();
    let abort_block = bb.block();
    bb.set_current(entry);
    bb.branch(Operand::local(condition), bad_block, abort_block);
    bb.set_current(bad_block);
    bb.emit_move(x_place, y_place);
    bb.return_();
    bb.set_current(abort_block);
    bb.abort();
    let finished = bb.finish();
    builder.add_body(finished);
    let shape = ContextShape::builder().build();
    let body = builder
        .finish()
        .body(body_id)
        .expect("branch abort body")
        .clone();

    let analysis = analyze_body(&body, &shape, &AnalysisLimits::default()).expect("analysis");
    assert!(analysis.bad);
    assert!(analysis.may_abort);
    assert!(analysis.return_states.is_empty());
}

#[test]
fn unsupported_calls_and_cleanup_are_structured_failures() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let ret_place = bb.direct_place(ret);
    let call_block = bb.block();
    let continuation = bb.block();
    bb.set_current(call_block);
    bb.call(
        CallSiteId::from_u32(0),
        CallTarget::Direct(BodyId::from_u32(99)),
        Vec::new(),
        ret_place,
        continuation,
    );
    bb.set_current(continuation);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);
    let shape = ContextShape::builder().build();
    let body = builder.finish().body(body_id).expect("call body").clone();

    match analyze_body(&body, &shape, &AnalysisLimits::default()) {
        Err(AnalysisFailure::Unsupported(error)) => {
            assert_eq!(error.feature, UnsupportedFeature::Call);
            assert_eq!(error.point, point(call_block, 0));
        }
        other => panic!("expected unsupported call, got {other:?}"),
    }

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
    let body = builder
        .finish()
        .body(body_id)
        .expect("cleanup body")
        .clone();

    match analyze_body(&body, &shape, &AnalysisLimits::default()) {
        Err(AnalysisFailure::Unsupported(error)) => {
            assert_eq!(error.feature, UnsupportedFeature::Cleanup);
            assert_eq!(error.point, point(block, 0));
        }
        other => panic!("expected unsupported cleanup, got {other:?}"),
    }
}

fn expect_incomplete(
    result: Result<some_lang::analysis::BodyAnalysis, AnalysisFailure>,
    kind: LimitKind,
    body: BodyId,
    point: ProgramPoint,
) {
    match result {
        Err(AnalysisFailure::Incomplete(error)) => {
            assert_eq!(error.kind, kind);
            assert_eq!(error.body, Some(body));
            assert_eq!(error.point, Some(point));
        }
        other => panic!("expected incomplete {kind:?}, got {other:?}"),
    }
}

#[test]
fn limits_return_structured_incompleteness_without_partial_results() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let _ret = bb.return_local(i64_ty, scope);
    let x = bb.binding(i64_ty, scope);
    let y = bb.binding(i64_ty, scope);
    let block = bb.block();
    bb.emit_storage_live(x);
    bb.emit_storage_live(y);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);
    let shape = ContextShape::builder().build();
    let body = builder.finish().body(body_id).expect("work body").clone();
    let limits = AnalysisLimits::new(1_000_000, 1_000_000, 1);
    expect_incomplete(
        analyze_body(&body, &shape, &limits),
        LimitKind::WorkItems,
        body.id,
        point(block, 1),
    );

    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let _ret = bb.return_local(i64_ty, scope);
    let block = bb.block();
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);
    let shape = ContextShape::builder().value_parameter(slot(0)).build();
    let body = builder.finish().body(body_id).expect("facts body").clone();
    let limits = AnalysisLimits::new(1, 1_000_000, 1_000_000);
    expect_incomplete(
        analyze_body(&body, &shape, &limits),
        LimitKind::Facts,
        body.id,
        point(block, 0),
    );

    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let _ret = bb.return_local(i64_ty, scope);
    let x = bb.binding(i64_ty, scope);
    let block = bb.block();
    bb.emit_storage_live(x);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);
    let shape = ContextShape::builder().build();
    let body = builder
        .finish()
        .body(body_id)
        .expect("entries body")
        .clone();
    // The budget bounds entries in one abstract state, not the running total
    // across points. A zero budget therefore trips on the first reached state.
    let limits = AnalysisLimits::new(1_000_000, 0, 1_000_000);
    expect_incomplete(
        analyze_body(&body, &shape, &limits),
        LimitKind::PartitionEntries,
        body.id,
        point(block, 0),
    );
}

#[test]
fn repeated_analysis_is_deterministic_and_entry_first() {
    let (body, _merge, entry, shape) = branch_join_fixture();
    let first = analyze_body(&body, &shape, &AnalysisLimits::default()).expect("analysis");
    let second = analyze_body(&body, &shape, &AnalysisLimits::default()).expect("analysis");

    assert_eq!(first.node_states, second.node_states);
    assert_eq!(first.return_states, second.return_states);
    assert_eq!(first.processed_items, second.processed_items);
    assert_eq!(first.bad, second.bad);
    assert_eq!(first.may_abort, second.may_abort);

    let keys: Vec<ProgramPoint> = first.node_states.keys().copied().collect();
    let mut sorted = keys.clone();
    sorted.sort();
    assert_eq!(keys, sorted);
    assert_eq!(keys.first().copied(), Some(point(entry, 0)));
}

#[test]
fn reachable_state_without_dependencies_is_not_unreachable() {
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
    let block = bb.block();
    let value = bb.int_constant(i64_ty, 7);
    bb.emit_constant(value, x_place);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);

    let shape = ContextShape::builder()
        .place(x_place, slot(0))
        .place(ret_place, slot(1))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(1)])
        .build();
    let body = builder.finish().body(body_id).expect("dep body").clone();
    let analysis = analyze_body(&body, &shape, &AnalysisLimits::default()).expect("analysis");

    let end_point = point(block, 1);
    let end = analysis.node_states.get(&end_point).expect("end state");
    assert!(!end.is_unreachable());
    assert!(definitely_full(end, slot(0)).is_guaranteed());
    assert_eq!(analysis.return_states.len(), 1);
    let has_dependency = end.iter().any(|(_, base)| {
        base.may()
            .is_some_and(|may| may.iter().any(|fact| matches!(fact, MayFact::Depends(..))))
    });
    assert!(!has_dependency);
    assert!(!may_has(end, MayFact::live_loan(loan(0))));
}

fn storage_live_fixture(parameter: bool) -> (TypedBody, BlockId, ContextShape) {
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
    let block = bb.block();
    bb.emit_storage_live(x);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);

    let mut shape = ContextShape::builder()
        .place(x_place, slot(0))
        .place(ret_place, slot(1))
        .direct_local(x, slot(0))
        .direct_local(ret, slot(1))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(1)]);
    if parameter {
        shape = shape.value_parameter(slot(0));
    }
    let body = builder.finish().body(body_id).expect("live body").clone();
    (body, block, shape.build())
}

#[test]
fn monotone_seed_join_stays_below_the_looser_result() {
    let (body, block, strict_shape) = storage_live_fixture(true);
    let (_, _, loose_shape) = storage_live_fixture(false);
    assert!(strict_shape.entry_state().leq(loose_shape.entry_state()));

    let strict = analyze_body(&body, &strict_shape, &AnalysisLimits::default()).expect("analysis");
    let loose = analyze_body(&body, &loose_shape, &AnalysisLimits::default()).expect("analysis");
    let end = point(block, 1);
    assert!(strict.node_states[&end].leq(&loose.node_states[&end]));
    assert!(strict.return_states[0].leq(&loose.return_states[0]));
}
