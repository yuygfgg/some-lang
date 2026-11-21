//! Bounded variant and carrier-correlation regression coverage.
//!
//! These tests drive the abstract transfer directly with prepared observation
//! positions. They pin the whole-environment rule: a carrier label is part of
//! the partition key, while every partition still carries the current receiver
//! state. A later match therefore selects the current tag and cannot restore an
//! older snapshot.

mod support;

use some_lang::analysis::{
    transfer_operation, transfer_terminator, AbstractState, BaseState, ContextShape,
    ObservationLabel, PartitionKey,
};
use some_lang::analysis::{AnalysisLimits, LimitKind, MayFact, MustFact};
use some_lang::driver::{check_main, compile_mir_test_source, execute_checked, CompiledProgram};
use some_lang::ids::{
    BlockId, BodyId, LoanRoleId, LocalId, ProgramPoint, SlotId, StorageRoleId, VariantId,
};
use some_lang::mir::{AggregateKind, BodyKind, Operand, TypedBody};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};
use some_lang::types::IntType;
use support::mir_builder::{ProgramBuilder, TestProgram};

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

fn labels(variants: &[u32]) -> Vec<ObservationLabel> {
    let mut labels = vec![ObservationLabel::Inactive];
    labels.extend(
        variants
            .iter()
            .map(|raw| ObservationLabel::Tag(VariantId::from_u32(*raw))),
    );
    labels
}

fn tag(raw: u32) -> ObservationLabel {
    ObservationLabel::Tag(VariantId::from_u32(raw))
}

fn inactive() -> ObservationLabel {
    ObservationLabel::Inactive
}

fn base(
    may: impl IntoIterator<Item = MayFact>,
    must: impl IntoIterator<Item = MustFact>,
) -> BaseState {
    BaseState::reachable(may.into_iter().collect(), must.into_iter().collect())
}

fn state(
    shape: &ContextShape,
    entries: impl IntoIterator<Item = (PartitionKey, BaseState)>,
) -> AbstractState {
    AbstractState::from_entries(
        entries
            .into_iter()
            .map(|(key, base)| (shape.canonical_partition_key(&key), base)),
    )
}

fn key_with(shape: &ContextShape, updates: &[(usize, ObservationLabel)]) -> PartitionKey {
    let mut key = shape.entry_partition_key();
    for (position, label) in updates {
        key = key.with_label_at(*position, *label);
    }
    key
}

fn step_ok(step: some_lang::analysis::CheckedStep) -> AbstractState {
    assert!(!step.bad, "unexpected Bad step: {step}");
    step.successor.expect("expected a continuing successor")
}

fn only_entry<'a>(state: &'a AbstractState, key: &PartitionKey) -> &'a BaseState {
    let base = state.get(key).expect("expected the named partition");
    assert_eq!(state.entry_count(), 1, "expected exactly one partition");
    base
}

fn edge_state(edges: &some_lang::analysis::CheckedEdges, target: BlockId) -> &AbstractState {
    edges
        .edges
        .iter()
        .find(|(block, _)| *block == target)
        .map(|(_, state)| state)
        .expect("expected an edge to the target block")
}

fn has_may(base: &BaseState, fact: MayFact) -> bool {
    base.may().is_some_and(|may| may.contains(&fact))
}

fn has_must(base: &BaseState, fact: MustFact) -> bool {
    base.must().is_some_and(|must| must.contains(&fact))
}

fn body(program: &TestProgram, id: BodyId) -> &TypedBody {
    program.body(id).expect("test body")
}

fn compile(name: &str, text: &str) -> CompiledProgram {
    compile_mir_test_source(name, text)
        .unwrap_or_else(|diagnostics| panic!("expected a compiled program, got {diagnostics:?}"))
}

#[test]
fn result_match_selects_the_current_tag() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let carrier = bb.binding(i64_ty, scope);
    let ret_place = bb.direct_place(ret);
    let carrier_place = bb.direct_place(carrier);
    let entry = bb.block();
    let matched = bb.block();
    let rejected = bb.block();
    bb.set_current(entry);

    bb.emit_construct(
        AggregateKind::Variant(VariantId::from_u32(2), 0),
        Vec::new(),
        carrier_place,
    );
    bb.switch_tag(
        carrier_place,
        vec![
            (VariantId::from_u32(2), matched),
            (VariantId::from_u32(3), rejected),
        ],
    );
    bb.set_current(matched);
    let one = bb.int_constant(i64_ty, 1);
    bb.emit_constant(one, ret_place);
    bb.return_();
    bb.set_current(rejected);
    let zero = bb.int_constant(i64_ty, 0);
    bb.emit_constant(zero, ret_place);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);
    let program = builder.finish();

    let shape = ContextShape::builder()
        .place(ret_place, slot(0))
        .place(carrier_place, slot(1))
        .direct_local(ret, slot(0))
        .direct_local(carrier, slot(1))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(1)])
        .variant_observation(carrier, slot(1), labels(&[2, 3]))
        .build();

    let constructed = step_ok(transfer_operation(
        &shape,
        body(&program, body_id),
        point(entry, 0),
        shape.entry_state(),
    ));
    let ok_key = key_with(&shape, &[(0, tag(2))]);
    assert!(constructed.get(&ok_key).is_some());

    let edges = transfer_terminator(
        &shape,
        body(&program, body_id),
        point(entry, 1),
        &constructed,
    );
    let matched_state = edge_state(&edges, matched);
    assert!(matched_state.get(&ok_key).is_some());
    assert!(
        edges.edges.iter().all(|(block, _)| *block == matched),
        "a known Ok tag must not reach the Err target: {edges}"
    );
}

#[test]
fn receiver_mutation_after_match_is_visible_on_rematch() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let carrier = bb.binding(i64_ty, scope);
    let receiver = bb.binding(i64_ty, scope);
    let ret_place = bb.direct_place(ret);
    let carrier_place = bb.direct_place(carrier);
    let receiver_place = bb.direct_place(receiver);
    let entry = bb.block();
    let matched = bb.block();
    let rejected = bb.block();
    bb.set_current(entry);

    bb.emit_drop(receiver_place, some_lang::mir::CleanupReason::ExplicitDrop);
    bb.switch_tag(
        carrier_place,
        vec![
            (VariantId::from_u32(2), matched),
            (VariantId::from_u32(3), rejected),
        ],
    );
    bb.set_current(matched);
    bb.return_();
    bb.set_current(rejected);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);
    let program = builder.finish();

    let shape = ContextShape::builder()
        .place(ret_place, slot(0))
        .place(carrier_place, slot(1))
        .place(receiver_place, slot(2))
        .direct_local(ret, slot(0))
        .direct_local(carrier, slot(1))
        .direct_local(receiver, slot(2))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(1)])
        .slot_footprint(slot(2), [storage(2)])
        .variant_observation(carrier, slot(1), labels(&[2, 3]))
        .build();

    let entry_state = state(
        &shape,
        [
            (
                key_with(&shape, &[(0, tag(2))]),
                base(
                    [],
                    [
                        MustFact::full(slot(1)),
                        MustFact::owns(slot(1)),
                        MustFact::full(slot(2)),
                        MustFact::owns(slot(2)),
                        MustFact::can_read(slot(2)),
                    ],
                ),
            ),
            (
                key_with(&shape, &[(0, tag(3))]),
                base(
                    [],
                    [
                        MustFact::full(slot(1)),
                        MustFact::owns(slot(1)),
                        MustFact::full(slot(2)),
                        MustFact::owns(slot(2)),
                        MustFact::can_read(slot(2)),
                    ],
                ),
            ),
        ],
    );

    let dropped = step_ok(transfer_operation(
        &shape,
        body(&program, body_id),
        point(entry, 0),
        &entry_state,
    ));
    let ok_key = key_with(&shape, &[(0, tag(2))]);
    let err_key = key_with(&shape, &[(0, tag(3))]);
    for key in [&ok_key, &err_key] {
        let entry = dropped.get(key).expect("both tags survive the mutation");
        assert!(has_must(entry, MustFact::vacant(slot(2))));
        assert!(!has_must(entry, MustFact::full(slot(2))));
    }

    let edges = transfer_terminator(&shape, body(&program, body_id), point(entry, 1), &dropped);
    let matched_state = edge_state(&edges, matched);
    let entry = only_entry(matched_state, &ok_key);
    assert!(
        has_must(entry, MustFact::vacant(slot(2))),
        "a rematch must see the mutated receiver state, not the pre-mutation snapshot"
    );
}

#[test]
fn overwrite_joins_away_the_old_destination_tag() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let destination = bb.binding(i64_ty, scope);
    let incoming = bb.binding(i64_ty, scope);
    let ret_place = bb.direct_place(ret);
    let destination_place = bb.direct_place(destination);
    let incoming_place = bb.direct_place(incoming);
    let entry = bb.block();
    bb.set_current(entry);
    bb.emit_storage_live(destination);
    bb.emit_storage_live(incoming);

    bb.emit_construct(
        AggregateKind::Variant(VariantId::from_u32(2), 0),
        Vec::new(),
        destination_place,
    );
    bb.emit_construct(
        AggregateKind::Variant(VariantId::from_u32(3), 0),
        Vec::new(),
        incoming_place,
    );
    bb.emit_store(destination, Operand::Local(incoming));
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);
    let program = builder.finish();

    let shape = ContextShape::builder()
        .place(ret_place, slot(0))
        .place(destination_place, slot(1))
        .place(incoming_place, slot(2))
        .direct_local(ret, slot(0))
        .direct_local(destination, slot(1))
        .direct_local(incoming, slot(2))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(1)])
        .slot_footprint(slot(2), [storage(2)])
        .writable(slot(1))
        .variant_observation(destination, slot(1), labels(&[2, 3]))
        .variant_observation(incoming, slot(2), labels(&[2, 3]))
        .build();

    let live = step_ok(transfer_operation(
        &shape,
        body(&program, body_id),
        point(entry, 0),
        shape.entry_state(),
    ));
    let live = step_ok(transfer_operation(
        &shape,
        body(&program, body_id),
        point(entry, 1),
        &live,
    ));
    let constructed = step_ok(transfer_operation(
        &shape,
        body(&program, body_id),
        point(entry, 2),
        &live,
    ));
    let old_key = key_with(&shape, &[(0, tag(2))]);
    assert!(constructed.get(&old_key).is_some());

    let incoming_state = step_ok(transfer_operation(
        &shape,
        body(&program, body_id),
        point(entry, 3),
        &constructed,
    ));
    let new_key = key_with(&shape, &[(0, tag(2)), (1, tag(3))]);
    assert!(incoming_state.get(&new_key).is_some());

    let overwritten = step_ok(transfer_operation(
        &shape,
        body(&program, body_id),
        point(entry, 4),
        &incoming_state,
    ));
    let expected = key_with(&shape, &[(0, tag(3)), (1, inactive())]);
    let entry = only_entry(&overwritten, &expected);
    assert!(has_must(entry, MustFact::full(slot(1))));
    assert!(
        overwritten.iter().all(|(key, _)| key.label_at(0) != tag(2)),
        "the old destination tag must be forgotten: {overwritten}"
    );
}

#[test]
fn move_copy_and_drop_transport_or_forget_carrier_labels() {
    // Move transports the tag from source to destination and clears the source.
    {
        let mut builder = ProgramBuilder::new();
        let i64_ty = builder.integer_type(IntType::I64);
        let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
        let mut bb = builder.body_builder(signature, BodyKind::Function);
        let body_id = bb.body_id();
        let scope = bb.root_scope();
        let ret = bb.return_local(i64_ty, scope);
        let source = bb.binding(i64_ty, scope);
        let destination = bb.binding(i64_ty, scope);
        let ret_place = bb.direct_place(ret);
        let source_place = bb.direct_place(source);
        let destination_place = bb.direct_place(destination);
        let entry = bb.block();
        bb.emit_move(source_place, destination_place);
        bb.return_();
        let finished = bb.finish();
        builder.add_body(finished);
        let program = builder.finish();

        let shape = ContextShape::builder()
            .place(ret_place, slot(0))
            .place(source_place, slot(1))
            .place(destination_place, slot(2))
            .direct_local(ret, slot(0))
            .direct_local(source, slot(1))
            .direct_local(destination, slot(2))
            .slot_footprint(slot(0), [storage(0)])
            .slot_footprint(slot(1), [storage(1)])
            .slot_footprint(slot(2), [storage(2)])
            .variant_observation(source, slot(1), labels(&[2, 3]))
            .variant_observation(destination, slot(2), labels(&[2, 3]))
            .build();

        let input = state(
            &shape,
            [(
                key_with(&shape, &[(0, tag(2))]),
                base(
                    [],
                    [
                        MustFact::full(slot(1)),
                        MustFact::owns(slot(1)),
                        MustFact::can_read(slot(1)),
                    ],
                ),
            )],
        );
        let moved = step_ok(transfer_operation(
            &shape,
            body(&program, body_id),
            point(entry, 0),
            &input,
        ));
        let expected = key_with(&shape, &[(0, inactive()), (1, tag(2))]);
        only_entry(&moved, &expected);
    }

    // Copy keeps the source label and installs the same label on the destination.
    {
        let mut builder = ProgramBuilder::new();
        let i64_ty = builder.integer_type(IntType::I64);
        let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
        let mut bb = builder.body_builder(signature, BodyKind::Function);
        let body_id = bb.body_id();
        let scope = bb.root_scope();
        let ret = bb.return_local(i64_ty, scope);
        let source = bb.binding(i64_ty, scope);
        let destination = bb.binding(i64_ty, scope);
        let ret_place = bb.direct_place(ret);
        let source_place = bb.direct_place(source);
        let destination_place = bb.direct_place(destination);
        let entry = bb.block();
        bb.emit_copy(source_place, destination_place);
        bb.return_();
        let finished = bb.finish();
        builder.add_body(finished);
        let program = builder.finish();

        let shape = ContextShape::builder()
            .place(ret_place, slot(0))
            .place(source_place, slot(1))
            .place(destination_place, slot(2))
            .direct_local(ret, slot(0))
            .direct_local(source, slot(1))
            .direct_local(destination, slot(2))
            .slot_footprint(slot(0), [storage(0)])
            .slot_footprint(slot(1), [storage(1)])
            .slot_footprint(slot(2), [storage(2)])
            .copyable(slot(1), true)
            .copyable(slot(2), true)
            .variant_observation(source, slot(1), labels(&[2, 3]))
            .variant_observation(destination, slot(2), labels(&[2, 3]))
            .build();

        let input = state(
            &shape,
            [(
                key_with(&shape, &[(0, tag(3))]),
                base(
                    [],
                    [
                        MustFact::full(slot(1)),
                        MustFact::owns(slot(1)),
                        MustFact::can_read(slot(1)),
                    ],
                ),
            )],
        );
        let copied = step_ok(transfer_operation(
            &shape,
            body(&program, body_id),
            point(entry, 0),
            &input,
        ));
        let expected = key_with(&shape, &[(0, tag(3)), (1, tag(3))]);
        only_entry(&copied, &expected);
    }

    // Drop forgets the carrier association.
    {
        let mut builder = ProgramBuilder::new();
        let i64_ty = builder.integer_type(IntType::I64);
        let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
        let mut bb = builder.body_builder(signature, BodyKind::Function);
        let body_id = bb.body_id();
        let scope = bb.root_scope();
        let ret = bb.return_local(i64_ty, scope);
        let carrier = bb.binding(i64_ty, scope);
        let ret_place = bb.direct_place(ret);
        let carrier_place = bb.direct_place(carrier);
        let entry = bb.block();
        bb.emit_drop(carrier_place, some_lang::mir::CleanupReason::ExplicitDrop);
        bb.return_();
        let finished = bb.finish();
        builder.add_body(finished);
        let program = builder.finish();

        let shape = ContextShape::builder()
            .place(ret_place, slot(0))
            .place(carrier_place, slot(1))
            .direct_local(ret, slot(0))
            .direct_local(carrier, slot(1))
            .slot_footprint(slot(0), [storage(0)])
            .slot_footprint(slot(1), [storage(1)])
            .variant_observation(carrier, slot(1), labels(&[2, 3]))
            .build();

        let input = state(
            &shape,
            [(
                key_with(&shape, &[(0, tag(2))]),
                base(
                    [],
                    [
                        MustFact::full(slot(1)),
                        MustFact::owns(slot(1)),
                        MustFact::can_read(slot(1)),
                    ],
                ),
            )],
        );
        let dropped = step_ok(transfer_operation(
            &shape,
            body(&program, body_id),
            point(entry, 0),
            &input,
        ));
        let expected = key_with(&shape, &[(0, inactive())]);
        only_entry(&dropped, &expected);
    }
}

#[test]
fn switch_tag_filters_known_tags_and_duplicates_unknown_entries() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut bb = builder.body_builder(signature, BodyKind::Function);
    let body_id = bb.body_id();
    let scope = bb.root_scope();
    let ret = bb.return_local(i64_ty, scope);
    let carrier = bb.binding(i64_ty, scope);
    let ret_place = bb.direct_place(ret);
    let carrier_place = bb.direct_place(carrier);
    let entry = bb.block();
    let matched = bb.block();
    let rejected = bb.block();
    bb.set_current(entry);
    bb.switch_tag(
        carrier_place,
        vec![
            (VariantId::from_u32(2), matched),
            (VariantId::from_u32(3), rejected),
        ],
    );
    bb.set_current(matched);
    bb.return_();
    bb.set_current(rejected);
    bb.return_();
    let finished = bb.finish();
    builder.add_body(finished);
    let program = builder.finish();

    let shape = ContextShape::builder()
        .place(ret_place, slot(0))
        .place(carrier_place, slot(1))
        .direct_local(ret, slot(0))
        .direct_local(carrier, slot(1))
        .slot_footprint(slot(0), [storage(0)])
        .slot_footprint(slot(1), [storage(1)])
        .variant_observation(carrier, slot(1), labels(&[2, 3]))
        .build();

    let ok_key = key_with(&shape, &[(0, tag(2))]);
    let err_key = key_with(&shape, &[(0, tag(3))]);
    let unknown_key = key_with(&shape, &[(0, inactive())]);
    let input = state(
        &shape,
        [
            (
                ok_key.clone(),
                base([MayFact::live_loan(loan(1))], [MustFact::full(slot(1))]),
            ),
            (
                err_key.clone(),
                base([MayFact::live_loan(loan(2))], [MustFact::full(slot(1))]),
            ),
            (
                unknown_key,
                base([MayFact::live_loan(loan(3))], [MustFact::full(slot(1))]),
            ),
        ],
    );

    let edges = transfer_terminator(&shape, body(&program, body_id), point(entry, 0), &input);
    let matched_state = edge_state(&edges, matched);
    let ok = only_entry(matched_state, &ok_key);
    assert!(has_may(ok, MayFact::live_loan(loan(1))));
    assert!(has_may(ok, MayFact::live_loan(loan(3))));
    assert!(!has_may(ok, MayFact::live_loan(loan(2))));

    let rejected_state = edge_state(&edges, rejected);
    let err = only_entry(rejected_state, &err_key);
    assert!(has_may(err, MayFact::live_loan(loan(2))));
    assert!(has_may(err, MayFact::live_loan(loan(3))));
    assert!(!has_may(err, MayFact::live_loan(loan(1))));

    let known_only = state(
        &shape,
        [(ok_key.clone(), base([], [MustFact::full(slot(1))]))],
    );
    let edges = transfer_terminator(
        &shape,
        body(&program, body_id),
        point(entry, 0),
        &known_only,
    );
    assert_eq!(edges.edges.len(), 1);
    assert_eq!(edges.edges[0].0, matched);
}

#[test]
fn positions_and_keys_are_deterministic_and_stay_within_limits() {
    let first = ContextShape::builder()
        .direct_local(LocalId::from_u32(1), slot(1))
        .direct_local(LocalId::from_u32(2), slot(2))
        .variant_observation(LocalId::from_u32(1), slot(1), labels(&[2, 3]))
        .variant_observation(LocalId::from_u32(2), slot(2), labels(&[7]))
        .build();
    let second = ContextShape::builder()
        .direct_local(LocalId::from_u32(1), slot(1))
        .direct_local(LocalId::from_u32(2), slot(2))
        .variant_observation(LocalId::from_u32(1), slot(1), labels(&[2, 3]))
        .variant_observation(LocalId::from_u32(2), slot(2), labels(&[7]))
        .build();

    assert_eq!(first.variant_observations(), second.variant_observations());
    assert_eq!(
        first.variant_position_for_local(LocalId::from_u32(1)),
        Some(0)
    );
    assert_eq!(first.variant_position_for_slot(slot(2)), Some(1));
    assert_eq!(first.variant_labels(0), labels(&[2, 3]).as_slice());
    assert_eq!(first.variant_position_count(), 2);

    let key = first.entry_partition_key();
    assert_eq!(key.len(), 2);
    assert_eq!(key.label_at(0), inactive());
    assert_eq!(key.label_at(1), inactive());
    assert_eq!(first.canonical_partition_key(&PartitionKey::empty()), key);
    assert_ne!(key, key.with_label_at(1, tag(7)));

    let limits = AnalysisLimits::new(100, 1, 100);
    let error = limits
        .check_partition_entries(2, Some(BodyId::from_u32(0)), None)
        .expect_err("two entries exceed a one-entry partition budget");
    assert_eq!(error.kind, LimitKind::PartitionEntries);
}

#[test]
fn row_pipeline_check_and_run_are_unchanged() {
    let source = include_str!("../examples/row_pipeline.lang");
    let program = compile("examples/row_pipeline.lang", source);
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("row_pipeline must check: {diagnostics:?}"));
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    let output = match outcome {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected row_pipeline to return normally, got {other:?}"),
    };
    assert_eq!(
        output,
        include_bytes!("../examples/row_pipeline.stdout").as_slice()
    );
}
