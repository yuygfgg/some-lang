//! Residual analysis audit regressions.
//!
//! These cover generator state partitioning across ordinary calls, stale loan
//! facts after drops, whole-region cleanup dependencies, source-instance
//! witnesses, and the absence of ordinal intrinsic and environment dispatch in
//! the analysis layer.

mod support;

use std::collections::BTreeSet;

use some_lang::analysis::{
    analyze_body, root_region, transfer_operation, validate_cleanup_set, AbstractState,
    AnalysisLimits, BaseState, CardinalityClass, CleanupSetError, ContextShape, DependencyTarget,
    FieldStep, FrameValueSchema, InitAlternative, MayFact, MustFact, ObservationLabel,
    PartitionKey, RestorationContractId,
};
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{
    check_main, compile_mir_test_source, execute_checked, CheckedProgram, CompiledProgram,
};
use some_lang::ids::{
    AllocationRoleId, BlockId, BodyId, CleanupSetId, FieldId, FrameStateId, IntrinsicId,
    LoanRoleId, LocalId, ProgramPoint, SlotId, StorageRoleId,
};
use some_lang::mir::{BodyKind, CleanupReason, CleanupSet, CleanupSetTable};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};
use some_lang::types::prelude::IntrinsicKind;
use some_lang::types::IntType;

use support::mir_builder::ProgramBuilder;

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_mir_test_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"))
}

fn checked(name: &str, source: &str) -> CheckedProgram {
    let program = compile(name, source);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"))
}

fn accepts_and_runs(name: &str, source: &str) -> Vec<u8> {
    let checked = checked(name, source);
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected `{name}` to return normally, got {other:?}"),
    }
}

fn rejects(name: &str, source: &str) -> Vec<Diagnostic> {
    let program = match compile_mir_test_source(name, source) {
        Ok(program) => program,
        Err(diagnostics) => {
            assert_c001(name, &diagnostics);
            return diagnostics;
        }
    };
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err(&format!("expected `{name}` to be rejected"));
    assert_c001(name, &diagnostics);
    diagnostics
}

fn assert_c001(name: &str, diagnostics: &[Diagnostic]) {
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Capability(CapabilityCode::MissingPermission)
        )),
        "expected `{name}` to fail with C001, got {diagnostics:?}"
    );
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

#[test]
fn generator_frame_state_survives_an_ordinary_call() {
    // Before the fix the caller suspension partitions were collapsed to the
    // entry key on a normal call. The later resume then saw an Inactive frame
    // state, silently dropped the continuation, and accepted a double move
    // that the runtime rejects with exit 4.
    let collapsed = "gen counter(start: i64, count: usize) -> i64 {\n\
        let @index: usize = 0;\n\
        while (index < count) {\n\
            yield start;\n\
            index += 1;\n\
        }\n\
    }\n\
    fn touch(@x: i64) -> i64 { x }\n\
    fn main() -> void {\n\
        let @g = counter(1, 2);\n\
        let a0 = next(&mut g);\n\
        drop a0;\n\
        let z = touch(7);\n\
        drop z;\n\
        let a1 = next(&mut g);\n\
        drop a1;\n\
        let @h = move g;\n\
        let @i = move g;\n\
        drop h;\n\
        drop i;\n\
    }\n";
    rejects("audit_residual_generator_call_collapse.lang", collapsed);

    // A normal call between yields must still leave the frame resumable and
    // movable when the suspension itself is not self-borrowing.
    let valid = "gen counter(start: i64, count: usize) -> i64 {\n\
        let @index: usize = 0;\n\
        while (index < count) {\n\
            yield start;\n\
            index += 1;\n\
        }\n\
    }\n\
    fn touch(@x: i64) -> i64 { x }\n\
    fn main() -> void {\n\
        let @g = counter(9, 1);\n\
        let a0 = next(&mut g);\n\
        drop a0;\n\
        let z = touch(7);\n\
        print_i64(z);\n\
        let a1 = next(&mut g);\n\
        drop a1;\n\
        drop g;\n\
    }\n";
    assert_eq!(
        accepts_and_runs("audit_residual_generator_call_valid.lang", valid),
        b"7"
    );
}

#[test]
fn drops_remove_stale_loan_and_dependency_facts() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let _return_local = body.return_local(i64_ty, scope);
    let target = body.binding(i64_ty, scope);
    let target_place = body.direct_place(target);
    let holder = body.binding(i64_ty, scope);
    let holder_place = body.direct_place(holder);
    let block = body.block();
    body.emit_drop(holder_place, CleanupReason::ExplicitDrop);
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    let program = builder.finish();
    let body = program.body(body_id).expect("body");

    let target_slot = slot(0);
    let holder_slot = slot(1);
    let orphan = LoanRoleId::from_u32(9);
    let shape = ContextShape::builder()
        .place(target_place, target_slot)
        .place(holder_place, holder_slot)
        .direct_local(target, target_slot)
        .direct_local(holder, holder_slot)
        .slot_footprint(target_slot, [storage(0)])
        .slot_footprint(holder_slot, [storage(1)])
        .storage_allocation(storage(0), AllocationRoleId::from_u32(0))
        .storage_allocation(storage(1), AllocationRoleId::from_u32(1))
        .build();

    let seed = AbstractState::single(
        PartitionKey::empty(),
        BaseState::reachable(
            [
                MayFact::live_loan(loan(0)),
                MayFact::held_by(loan(0), holder_slot),
                MayFact::targets(loan(0), target_slot),
                MayFact::needs_address(loan(0), storage(0)),
                MayFact::needs_lifetime(loan(0), AllocationRoleId::from_u32(0)),
                MayFact::parent(loan(0), loan(1)),
                MayFact::restore_on_end(loan(0), RestorationContractId::new(3)),
                MayFact::live_loan(loan(1)),
                MayFact::held_by(loan(1), holder_slot),
                MayFact::targets(loan(1), target_slot),
                MayFact::needs_address(loan(1), storage(0)),
                // An orphan live marker with no holder and no target instance.
                MayFact::live_loan(orphan),
                MayFact::needs_address(orphan, storage(1)),
                MayFact::depends(target_slot, DependencyTarget::Loan(loan(0))),
                MayFact::depends(holder_slot, DependencyTarget::Cell(storage(1))),
            ]
            .into_iter()
            .collect(),
            [
                MustFact::full(target_slot),
                MustFact::owns(target_slot),
                MustFact::can_read(target_slot),
                MustFact::full(holder_slot),
                MustFact::owns(holder_slot),
                MustFact::can_read(holder_slot),
            ]
            .into_iter()
            .collect(),
        ),
    );

    let step = transfer_operation(&shape, body, ProgramPoint::new(block, 0), &seed);
    assert!(!step.bad, "dropping the holder must succeed: {step:?}");
    let after = step.successor.expect("continuing state");
    let base = after.get(&PartitionKey::empty()).expect("partition");
    let may = base.may().expect("reachable may set");
    let removed = BTreeSet::from([loan(0), loan(1), orphan]);
    assert!(
        !may.iter().any(|fact| match fact {
            MayFact::LiveLoan(candidate)
            | MayFact::HeldBy(candidate, _)
            | MayFact::Targets(candidate, _)
            | MayFact::NeedsAddress(candidate, _)
            | MayFact::NeedsLifetime(candidate, _)
            | MayFact::RestoreOnEnd(candidate, _) => removed.contains(candidate),
            MayFact::Parent(child, parent) => {
                removed.contains(child) || removed.contains(parent)
            }
            _ => false,
        }),
        "stale loan facts survived the drop: {may:?}"
    );
    assert!(
        !may.contains(&MayFact::depends(
            target_slot,
            DependencyTarget::Loan(loan(0))
        )),
        "stale loan dependency survived: {may:?}"
    );
    assert!(
        !may.contains(&MayFact::depends(
            holder_slot,
            DependencyTarget::Cell(storage(1))
        )),
        "destroyed holder dependency survived: {may:?}"
    );
    // Unrelated initialization/cardinality facts are still tracked.
    assert!(
        may.iter().any(|fact| matches!(
            fact,
            MayFact::Initialization(_, _) | MayFact::Cardinality(_, _)
        )) || may.is_empty()
    );
    let _ = InitAlternative::Full;
    let _ = CardinalityClass::One;
}

#[test]
fn cleanup_root_region_reaches_nested_element_environment_and_frame_children() {
    let root = slot(0);
    let field = slot(1);
    let nested = slot(2);
    let env = slot(3);
    let element = slot(4);
    let frame_child = slot(5);
    let frame_field = slot(6);
    let mut shape = ContextShape::builder()
        .field(
            root,
            vec![FieldStep::Field(FieldId::from_u32(0))],
            field,
            None,
        )
        .field(
            field,
            vec![FieldStep::Field(FieldId::from_u32(1))],
            nested,
            None,
        )
        .env_field_slots(field, [env])
        .element_slot(nested, 0, element)
        .field(
            frame_child,
            vec![FieldStep::Field(FieldId::from_u32(2))],
            frame_field,
            None,
        )
        .build();
    shape.add_frame_value(
        LocalId::from_u32(0),
        root,
        FrameValueSchema::new(
            BodyId::from_u32(0),
            FrameStateId::from_u32(0),
            FrameStateId::from_u32(2),
            vec![FrameStateId::from_u32(1)],
            vec![
                ObservationLabel::Inactive,
                ObservationLabel::FrameState(FrameStateId::from_u32(0)),
                ObservationLabel::FrameState(FrameStateId::from_u32(1)),
                ObservationLabel::FrameState(FrameStateId::from_u32(2)),
            ],
            loan(0),
            vec![frame_child],
            vec![storage(5)],
        ),
    );
    let region = root_region(&shape, root);
    for expected in [root, field, nested, env, element, frame_child, frame_field] {
        assert!(
            region.contains(&expected),
            "root region omitted slot {expected}: {region:?}"
        );
    }
}

#[test]
fn cleanup_survivor_inside_an_element_or_frame_region_is_rejected() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let _return_local = body.return_local(i64_ty, scope);
    let owner = body.binding(i64_ty, scope);
    let owner_place = body.direct_place(owner);
    let survivor = body.binding(i64_ty, scope);
    let survivor_place = body.direct_place(survivor);
    let _block = body.block();
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    let program = builder.finish();
    let body = program.body(body_id).expect("body");

    let mut table = CleanupSetTable::new();
    table.insert(
        CleanupSet::new(CleanupSetId::from_u32(0), body_id)
            .with_roots(vec![owner_place])
            .with_survivors(vec![survivor_place]),
    );
    let root = slot(0);
    let survivor_slot = slot(1);
    let element = slot(2);
    let shape = ContextShape::builder()
        .place(owner_place, root)
        .place(survivor_place, survivor_slot)
        .element_slot(root, 0, element)
        .place(survivor_place, element)
        .cleanup_sets(table)
        .build();
    assert_eq!(
        validate_cleanup_set(&shape, body, CleanupSetId::from_u32(0)),
        Err(CleanupSetError::SurvivorInsideRoot {
            set: CleanupSetId::from_u32(0),
            survivor: survivor_place,
            root: owner_place,
        })
    );
}

#[test]
fn nested_aggregate_array_box_and_frame_cleanup_is_accepted() {
    let source = "struct Inner { xs: Array<i64>; }\n\
        struct Outer { inner: Inner; boxed: Box<i64>; }\n\
        gen g() -> i64 {\n\
            let @x: i64 = 1;\n\
            yield x;\n\
        }\n\
        fn main() -> void {\n\
            let @outer = Outer { inner: Inner { xs: [1, 2] }, boxed: boxed(3) };\n\
            let @it = g();\n\
            let v = next(&mut it);\n\
            drop v;\n\
            drop it;\n\
            drop outer;\n\
            print_i64(4);\n\
        }\n";
    assert_eq!(
        accepts_and_runs("audit_residual_nested_cleanup.lang", source),
        b"4"
    );
}

#[test]
fn whole_region_cleanup_rejects_external_survivors() {
    rejects(
        "audit_residual_array_external_survivor.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let r = &mut a[0];\n\
             drop a;\n\
             drop r;\n\
         }\n",
    );
    rejects(
        "audit_residual_box_external_survivor.lang",
        "fn main() -> void {\n\
             let b = boxed(7);\n\
             let r = &*b;\n\
             drop b;\n\
             drop r;\n\
         }\n",
    );
}

#[test]
fn two_source_recombination_ambiguity_is_rejected() {
    rejects(
        "audit_residual_two_sources_helper.lang",
        "fn make(value: i64) -> Matrix<i64> { matrix_from_values(1, 1, [value]) }\n\
         fn view(m: &mut Matrix<i64>) -> RowView<i64> { matrix_rows(m) }\n\
         fn main() -> void {\n\
             let @left = make(1);\n\
             let @right = make(2);\n\
             let a: RowView<i64> = view(&mut left);\n\
             let b: RowView<i64> = view(&mut right);\n\
             let @whole = recombine_rows(move a, move b);\n\
             drop whole;\n\
         }\n",
    );
    rejects(
        "audit_residual_two_sources_direct.lang",
        "fn main() -> void {\n\
             let @left: Matrix<i64> = matrix_from_values(1, 1, [1]);\n\
             let @right: Matrix<i64> = matrix_from_values(1, 1, [2]);\n\
             let a: RowView<i64> = matrix_rows(&mut left);\n\
             let b: RowView<i64> = matrix_rows(&mut right);\n\
             let @whole = recombine_rows(move a, move b);\n\
             drop whole;\n\
         }\n",
    );
}

#[test]
fn row_pipeline_stays_checked_and_byte_identical() {
    let source = include_str!("../examples/row_pipeline.lang");
    let program = compile("examples/row_pipeline.lang", source);
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("row_pipeline must check: {diagnostics:?}"));
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => {
            assert_eq!(output, include_bytes!("../examples/row_pipeline.stdout"));
        }
        other => panic!("row_pipeline must return normally, got {other:?}"),
    }
}

#[test]
fn prepared_intrinsic_kind_takes_precedence_over_the_numeric_id() {
    let mut builder = ProgramBuilder::new();
    let void_ty = builder.void_type();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let scope = body.root_scope();
    let _return_local = body.return_local(void_ty, scope);
    let destination = body.temporary(i64_ty, scope);
    let destination_place = body.direct_place(destination);
    let call_block = body.block();
    let continuation = body.block();
    body.set_current(call_block);
    body.call(
        some_lang::ids::CallSiteId::from_u32(0),
        some_lang::mir::CallTarget::Intrinsic(IntrinsicId::from_u32(17)),
        Vec::new(),
        destination_place,
        continuation,
    );
    body.set_current(continuation);
    body.return_();
    let finished = body.finish();
    let body_id = finished.id;
    builder.add_body(finished);
    let program = builder.finish();
    let body = program.body(body_id).expect("single body");
    let point = ProgramPoint::new(BlockId::from_u32(0), 0);
    let shape = ContextShape::builder()
        .intrinsic_kind(point, IntrinsicKind::Abort)
        .build();
    let analysis = analyze_body(body, &shape, &AnalysisLimits::default())
        .expect("analysis with prepared abort kind");
    assert!(
        analysis.may_abort,
        "the prepared Abort kind must override the numeric id's Print kind"
    );
    assert!(analysis.return_states.is_empty());
}

#[test]
fn analysis_sources_do_not_use_environment_or_ordinal_registry_fallbacks() {
    for (name, source) in [
        ("prepare", include_str!("../src/analysis/prepare.rs")),
        ("solver", include_str!("../src/analysis/solver.rs")),
        ("transfer", include_str!("../src/analysis/transfer.rs")),
        ("cleanup", include_str!("../src/analysis/cleanup.rs")),
    ] {
        assert!(
            !source.contains("from_registry_id"),
            "{name}.rs still uses the ordinal intrinsic fallback"
        );
        assert!(
            !source.contains("SOME_DEBUG_COPY"),
            "{name}.rs still contains environment-dependent debug logging"
        );
    }
}
