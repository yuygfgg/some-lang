//! Abstract-analysis regressions for generator construction, resume, and
//! `for`-over-`&mut generator`.
//!
//! The analysis is deliberately coarse for generator bodies: their internal
//! capability states are not tabulated. Constructor and resume operations are
//! modeled with reserved prepared loans, and the concrete interpreter remains
//! authoritative for frame state. These tests pin the caller-visible contracts:
//!
//! - constructor installs a persistent internal self-loan on the frame;
//! - resume produces both `Some` and `None` caller continuations and tracks the
//!   yielded child loan;
//! - inline movement of a suspended frame is blocked while a Box handle move is
//!   allowed;
//! - a surviving yielded item blocks re-entry; dropping it permits resume;
//! - `for (pattern in &mut generator)` lowers to a reborrow/resume loop whose
//!   iteration cleanup ends each yielded loan;
//! - limits and repeated runs remain deterministic and structured.

mod support;

use std::collections::BTreeMap;

use some_lang::analysis::{
    analyze_program, prepare_body_shape, transfer_operation, AbstractState, AnalysisFailure,
    AnalysisLimits, BaseState, ContextShape, MayFact, MustFact, PartitionKey,
    PreparedBodyShapeTable, RoleAllocator,
};
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{
    analyze_main, check_main, compile_source, execute_checked, AnalysisReport, CheckedProgram,
    CompiledProgram,
};
use some_lang::ids::{BodyId, LoanRoleId, ProgramPoint, SignatureId, SlotId, StorageRoleId};
use some_lang::mir::{BodyKind, CallTarget, TerminatorKind, TypedBody};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};
use some_lang::types::definitions::Definitions;
use some_lang::types::IntType;
use support::mir_builder::ProgramBuilder;

fn compile(name: &str, text: &str) -> CompiledProgram {
    compile_source(name, text)
        .unwrap_or_else(|diagnostics| panic!("expected compiled source, got {diagnostics:?}"))
}

fn checked(name: &str, text: &str) -> CheckedProgram {
    let program = compile(name, text);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected checked program, got {diagnostics:?}"))
}

fn run(name: &str, text: &str) -> Vec<u8> {
    let program = checked(name, text);
    match execute_checked(&program, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected normal return, got {other:?}"),
    }
}

fn reject(name: &str, text: &str) -> Vec<Diagnostic> {
    let program = compile(name, text);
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
                .expect("prepare body"),
        );
    }
    prepared
}

fn body_id(program: &CompiledProgram, name: &str) -> BodyId {
    let definition = program
        .definitions
        .value(name)
        .unwrap_or_else(|| panic!("missing value {name}"));
    *program
        .body_of
        .get(&definition.def_id)
        .unwrap_or_else(|| panic!("missing body for {name}"))
}

const COUNTER: &str = "gen counter(n: i64) -> i64 {\n\
    let @i: i64 = 0;\n\
    while (i < n) { yield i; i += 1; }\n\
}\n";

fn counter_explicit() -> String {
    format!(
        "{COUNTER}\
         fn main() -> void {{\n\
             let @g = counter(3);\n\
             let a0 = resume(&mut g);\n\
             match (move a0) {{ Option::Some(v) => {{ print_i64(v); }}, Option::None => {{ print_i64(-1); }} }}\n\
             let a1 = resume(&mut g);\n\
             match (move a1) {{ Option::Some(v) => {{ print_i64(v); }}, Option::None => {{ print_i64(-1); }} }}\n\
             let a2 = resume(&mut g);\n\
             match (move a2) {{ Option::Some(v) => {{ print_i64(v); }}, Option::None => {{ print_i64(-1); }} }}\n\
             let a3 = resume(&mut g);\n\
             match (move a3) {{ Option::Some(v) => {{ print_i64(v); }}, Option::None => {{ print_i64(-1); }} }}\n\
         }}\n"
    )
}

#[test]
fn explicit_match_resume_accepts_some_and_none_paths() {
    let text = counter_explicit();
    assert_eq!(run("generator_explicit.lang", &text), b"012-1");
}

#[test]
fn for_over_mutable_generator_sums_and_cleans_each_item() {
    let text = format!(
        "{COUNTER}\
         fn main() -> void {{\n\
             let @g = counter(3);\n\
             let @sum: i64 = 0;\n\
             for (value in &mut g) {{ sum += value; }}\n\
             print_i64(sum);\n\
             drop g;\n\
         }}\n"
    );
    assert_eq!(run("generator_for_sum.lang", &text), b"3");
}

#[test]
fn early_break_ends_the_yielded_loan_without_completing() {
    let text = format!(
        "{COUNTER}\
         fn main() -> void {{\n\
             let @g = counter(3);\n\
             for (value in &mut g) {{\n\
                 if (value == 1) {{ break; }}\n\
                 print_i64(value);\n\
             }}\n\
             let r = resume(&mut g);\n\
             match (move r) {{ Option::Some(v) => {{ print_i64(v); }}, Option::None => {{ print_i64(-1); }} }}\n\
             drop g;\n\
         }}\n"
    );
    assert_eq!(run("generator_for_break.lang", &text), b"02");
}

#[test]
fn continue_ends_each_yielded_loan_and_keeps_iterating() {
    let text = format!(
        "{COUNTER}\
         fn main() -> void {{\n\
             let @g = counter(3);\n\
             for (value in &mut g) {{\n\
                 if (value == 1) {{ continue; }}\n\
                 print_i64(value);\n\
             }}\n\
             drop g;\n\
         }}\n"
    );
    assert_eq!(run("generator_for_continue.lang", &text), b"02");
}

#[test]
fn second_loop_after_completion_resumes_to_none() {
    let text = format!(
        "{COUNTER}\
         fn main() -> void {{\n\
             let @g = counter(2);\n\
             for (value in &mut g) {{ print_i64(value); }}\n\
             let r = resume(&mut g);\n\
             match (move r) {{ Option::Some(v) => {{ print_i64(v); }}, Option::None => {{ print_i64(-1); }} }}\n\
             for (value in &mut g) {{ print_i64(value + 10); }}\n\
             drop g;\n\
         }}\n"
    );
    assert_eq!(run("generator_second_loop.lang", &text), b"01-1");
}

#[test]
fn tuple_yield_loop_binds_a_pair_pattern() {
    let text = "gen pairs() -> (i64, i64) {\n\
        yield (1, 2);\n\
        yield (3, 4);\n\
    }\n\
    fn main() -> void {\n\
        let @g = pairs();\n\
        let @sum: i64 = 0;\n\
        for ((x, y) in &mut g) {\n\
            sum += x;\n\
            sum += y;\n\
        }\n\
        print_i64(sum);\n\
        drop g;\n\
    }\n";
    assert_eq!(run("generator_tuple_values.lang", text), b"10");
}

#[test]
fn tuple_yield_pair_refs_destructure_from_separate_sources() {
    let text = "gen pair(left: &mut i64, right: &mut i64) -> (&mut i64, &mut i64) {\n\
        yield (move left, move right);\n\
    }\n\
    fn main() -> void {\n\
        let @a: i64 = 1;\n\
        let @b: i64 = 2;\n\
        let @g = pair(&mut a, &mut b);\n\
        for ((x, y) in &mut g) {\n\
            let _ = move x;\n\
            let _ = move y;\n\
        }\n\
        drop g;\n\
    }\n";
    checked("generator_tuple_refs.lang", text);
}

#[test]
fn moving_a_suspended_self_borrowing_frame_inline_is_rejected() {
    let text = "gen scratch_mut() -> &mut i64 {\n\
        let @scratch: [i64; 1] = [0];\n\
        let saved = &mut scratch;\n\
        yield &mut (*saved)[0];\n\
    }\n\
    fn main() -> void {\n\
        let @g = scratch_mut();\n\
        let a = resume(&mut g);\n\
        drop a;\n\
        let @h = move g;\n\
        drop h;\n\
    }\n";
    reject("generator_inline_move.lang", text);
}

#[test]
fn moving_a_box_handle_is_accepted() {
    let text = format!(
        "{COUNTER}\
         fn main() -> void {{\n\
             let @g = counter(2);\n\
             let b = boxed(move g);\n\
             let @c = move b;\n\
             drop c;\n\
         }}\n"
    );
    checked("generator_box_handle.lang", &text);
}

#[test]
fn suspended_box_handle_move_does_not_require_the_payload_address() {
    // A Box handle carries the allocation, not the frame's inline storage. The
    // persistent internal loan targets the payload slot, so moving the handle
    // slot has a disjoint footprint and must succeed.
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body_builder = builder.body_builder(signature, BodyKind::Function);
    let body_id = body_builder.body_id();
    let scope = body_builder.root_scope();
    let _return = body_builder.return_local(i64_ty, scope);
    let frame = body_builder.temporary(i64_ty, scope);
    let handle = body_builder.temporary(i64_ty, scope);
    let destination = body_builder.temporary(i64_ty, scope);
    let frame_place = body_builder.direct_place(frame);
    let handle_place = body_builder.direct_place(handle);
    let destination_place = body_builder.direct_place(destination);
    let block = body_builder.block();
    body_builder.emit_move(handle_place, destination_place);
    body_builder.return_();
    let finished = body_builder.finish();
    builder.add_body(finished);
    let program = builder.finish();
    let body = program.body(body_id).expect("handle body").clone();

    let frame_slot = SlotId::from_u32(0);
    let handle_slot = SlotId::from_u32(1);
    let destination_slot = SlotId::from_u32(2);
    let frame_storage = StorageRoleId::from_u32(0);
    let handle_storage = StorageRoleId::from_u32(1);
    let destination_storage = StorageRoleId::from_u32(2);
    let internal = LoanRoleId::from_u32(9);
    let shape = ContextShape::builder()
        .place(frame_place, frame_slot)
        .place(handle_place, handle_slot)
        .place(destination_place, destination_slot)
        .direct_local(frame, frame_slot)
        .direct_local(handle, handle_slot)
        .direct_local(destination, destination_slot)
        .slot_footprint(frame_slot, [frame_storage])
        .slot_footprint(handle_slot, [handle_storage])
        .slot_footprint(destination_slot, [destination_storage])
        .build();
    let state = AbstractState::single(
        PartitionKey::empty(),
        BaseState::reachable(
            [
                MayFact::live_loan(internal),
                MayFact::held_by(internal, handle_slot),
                MayFact::targets(internal, frame_slot),
                MayFact::needs_address(internal, frame_storage),
            ]
            .into_iter()
            .collect(),
            [
                MustFact::valid_storage(handle_storage),
                MustFact::valid_storage(destination_storage),
                MustFact::full(handle_slot),
                MustFact::owns(handle_slot),
                MustFact::can_read(handle_slot),
            ]
            .into_iter()
            .collect(),
        ),
    );
    let step = transfer_operation(&shape, &body, ProgramPoint::new(block, 0), &state);
    assert!(
        !step.bad,
        "suspended box-handle move must be accepted: {step}"
    );
    assert!(step.successor.is_some());
}

#[test]
fn resuming_while_a_yielded_item_survives_is_rejected() {
    let text = "gen scratch_mut() -> &mut i64 {\n\
        let @scratch: [i64; 1] = [0];\n\
        let saved = &mut scratch;\n\
        yield &mut (*saved)[0];\n\
    }\n\
    fn main() -> void {\n\
        let @g = scratch_mut();\n\
        let a = resume(&mut g);\n\
        let b = resume(&mut g);\n\
        drop b;\n\
        drop a;\n\
    }\n";
    reject("generator_yield_survives.lang", text);
}

#[test]
fn resuming_after_the_yielded_item_is_dropped_is_accepted() {
    let text = "gen scratch_mut() -> &mut i64 {\n\
        let @scratch: [i64; 1] = [0];\n\
        let saved = &mut scratch;\n\
        yield &mut (*saved)[0];\n\
    }\n\
    fn main() -> void {\n\
        let @g = scratch_mut();\n\
        let a = resume(&mut g);\n\
        drop a;\n\
        let b = resume(&mut g);\n\
        drop b;\n\
        drop g;\n\
    }\n";
    checked("generator_resume_after_drop.lang", text);
}

#[test]
fn prepared_generator_roles_are_exposed_for_constructor_and_resume() {
    let program = compile("generator_roles.lang", &counter_explicit());
    let prepared = prepare_all(&program);
    let generator = body_id(&program, "counter");
    let main = body_id(&program, "main");

    assert!(
        prepared.generator_internal_loan(generator).is_some(),
        "every generator body reserves one internal self-loan"
    );
    let main_shape = prepared.get(main).expect("main prepared shape");
    let main_body = program
        .bodies
        .iter()
        .find(|body| body.id == main)
        .expect("main body");
    let mut resume_sites = Vec::new();
    for (block, basic_block) in main_body.iter_blocks() {
        if let TerminatorKind::Call {
            target: CallTarget::GeneratorResume { .. },
            ..
        } = &basic_block.terminator.kind
        {
            resume_sites.push(ProgramPoint::new(
                block,
                u32::try_from(basic_block.operations.len()).unwrap_or(u32::MAX),
            ));
        }
    }
    assert_eq!(resume_sites.len(), 4);
    for point in resume_sites {
        assert!(main_shape.shape.resume_loan(point).is_some());
        assert_eq!(main_shape.shape.resume_generator(point), Some(generator));
    }
    let frame_slot = main_shape
        .shape
        .direct_locals()
        .values()
        .copied()
        .find(|slot| !main_shape.shape.frame_storage_roles(*slot).is_empty())
        .expect("a prepared local has frame storage");
    assert_eq!(
        main_shape.shape.frame_storage_roles(frame_slot),
        main_shape.shape.footprint(frame_slot)
    );
}

#[test]
fn generator_analysis_respects_configured_limits() {
    let text = counter_explicit();
    let program = compile("generator_limits.lang", &text);
    let limits = AnalysisLimits {
        max_work_items: 0,
        ..AnalysisLimits::default()
    };
    let diagnostics = analyze_main(&program, &limits)
        .expect_err("a zero work-item budget must report incompleteness");
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::ResourceLimit(_))),
        "{diagnostics:?}"
    );
}

#[test]
fn repeated_generator_analysis_is_deterministic() {
    let program = compile("generator_deterministic.lang", &counter_explicit());
    let first = analyze_main(&program, &AnalysisLimits::default()).expect("first analysis");
    let second = analyze_main(&program, &AnalysisLimits::default()).expect("second analysis");
    assert_eq!(first.root, second.root);
    assert_eq!(first.analysis.roots, second.analysis.roots);
    assert_eq!(
        first.analysis.processed_items,
        second.analysis.processed_items
    );
    assert_eq!(
        format!("{:?}", first.analysis.contexts),
        format!("{:?}", second.analysis.contexts)
    );
}

#[test]
fn deferred_generator_body_analysis_is_explicit_not_silently_trusted() {
    // The caller-visible resume states are conservative. Preparing a generator
    // body does not tabulate its internal capability states; this test records
    // that boundary so a future integration cannot assume authored summaries.
    let program = compile("generator_deferred.lang", &counter_explicit());
    let prepared = prepare_all(&program);
    let generator = body_id(&program, "counter");
    let generator_shape = prepared.get(generator).expect("generator prepared shape");
    assert_eq!(generator_shape.body, generator);
    assert!(
        generator_shape.generator_internal_roles().is_some(),
        "the reserved internal roles are the only body summary used today"
    );
}

#[allow(dead_code)]
fn analyze_with_failure(
    program: &mut CompiledProgram,
    root: BodyId,
    limits: &AnalysisLimits,
) -> Result<AnalysisReport, AnalysisFailure> {
    let prepared = prepare_all(program);
    let bodies: BTreeMap<BodyId, TypedBody> = program
        .bodies
        .iter()
        .map(|body| (body.id, body.clone()))
        .collect();
    let definitions: Definitions = program.definitions.clone();
    analyze_program(
        root,
        &bodies,
        &prepared,
        &mut program.types,
        &definitions,
        limits,
    )
    .map(|analysis| AnalysisReport {
        root: *analysis
            .roots
            .first()
            .expect("analysis has a requested root"),
        analysis,
        bodies_prepared: prepared,
    })
}
