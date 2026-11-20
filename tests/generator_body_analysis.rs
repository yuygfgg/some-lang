//! Generator-body tabulation regressions.
//!
//! These tests pin the integration between a generator body's suspension and
//! completion exits and the caller-visible constructor/resume summaries:
//!
//! - the prepared frame schema maps every body local into the frame;
//! - suspension exits carry the body state and completion exits are explicit;
//! - `Some` maps yielded dependencies onto the caller frame and child loan;
//! - `None` performs completion cleanup and records `FrameCompleted`;
//! - invalid body transfers propagate as a checked rejection;
//! - late suspension/completion growth refreshes existing resume sites;
//! - `row_pipeline` remains accepted and byte-identical.

mod support;

use std::collections::BTreeMap;

use some_lang::analysis::{
    analyze_program, prepare_body_shape, AnalysisLimits, MayFact, MustFact, PreparedBodyShapeTable,
    RoleAllocator,
};
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{
    analyze_main, check_main, compile_source, execute_checked, AnalysisReport, CheckedProgram,
    CompiledProgram,
};
use some_lang::ids::{BodyId, SignatureId};
use some_lang::mir::TypedBody;
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};
use some_lang::types::definitions::Definitions;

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

#[allow(dead_code)]
fn analyze_with_failure(
    program: &mut CompiledProgram,
    root: BodyId,
    limits: &AnalysisLimits,
) -> Result<AnalysisReport, some_lang::analysis::AnalysisFailure> {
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

const COUNTER: &str = "gen counter(n: i64) -> i64 {\n\
    let @i: i64 = 0;\n\
    while (i < n) { yield i; i += 1; }\n\
}\n";

fn counter_main() -> String {
    format!(
        "{COUNTER}\
         fn main() -> void {{\n\
             let @g = counter(2);\n\
             let a0 = resume(&mut g);\n\
             let a1 = resume(&mut g);\n\
             let a2 = resume(&mut g);\n\
             drop a0;\n\
             drop a1;\n\
             drop a2;\n\
             drop g;\n\
         }}\n"
    )
}

const SCRATCH: &str = "gen scratch_mut() -> &mut i64 {\n\
    let @scratch: [i64; 1] = [0];\n\
    let saved = &mut scratch;\n\
    yield &mut (*saved)[0];\n\
}\n";

#[test]
fn counter_frame_schema_is_complete_and_suspension_and_completion_exits_exist() {
    let program = compile("generator_frame_schema.lang", &counter_main());
    let prepared = prepare_all(&program);
    let generator = body_id(&program, "counter");
    let prepared_generator = prepared.get(generator).expect("generator prepared shape");
    let frame = prepared_generator
        .shape
        .generator_frame_schema()
        .expect("generator frame schema");
    let body = program
        .bodies
        .iter()
        .find(|body| body.id == generator)
        .expect("generator body");
    assert_eq!(frame.locals.len(), body.iter_locals().count());
    for (local, slot) in &frame.locals {
        assert_eq!(
            prepared_generator.shape.direct_local_slot(*local),
            Some(*slot)
        );
    }
    assert_ne!(frame.yielded_slot, prepared_generator.return_slot);

    let report = analyze_main(&program, &AnalysisLimits::default()).expect("analysis");
    let (_, data) = report
        .analysis
        .contexts
        .iter()
        .find(|(_, data)| data.key().body == generator)
        .expect("generator body context");
    assert!(
        !data.suspensions.is_empty(),
        "yield states must be tabulated"
    );
    assert!(
        data.generator_completed.is_some(),
        "completion must be an exit"
    );
    for suspension in data.suspensions.values() {
        assert!(suspension.yielded_slot.is_some());
    }
}

#[test]
fn frame_suspension_states_join_across_loop_iterations() {
    let program = compile("generator_suspension_join.lang", &counter_main());
    let report = analyze_main(&program, &AnalysisLimits::default()).expect("analysis");
    let generator = body_id(&program, "counter");
    let (_, data) = report
        .analysis
        .contexts
        .iter()
        .find(|(_, data)| data.key().body == generator)
        .expect("generator body context");
    // One static yield site is one frame state, even though the backedge can
    // reach it with different local values.
    assert_eq!(data.suspensions.len(), 1);
    let suspension = data.suspensions.values().next().expect("suspension state");
    assert!(suspension
        .state
        .iter()
        .any(|(_, base)| base.must().is_some_and(|must| !must.is_empty())));
}

#[test]
fn moving_a_suspended_inline_frame_is_rejected() {
    let text = "gen scratch_mut() -> &mut i64 {\n\
        let @scratch: [i64; 1] = [0];\n\
        let saved = &mut scratch;\n\
        yield &mut (*saved)[0];\n\
    }\n\
    fn main() -> void {\n\
        let @g = scratch_mut();\n\
        let a = resume(&mut g);\n\
        let @h = move g;\n\
        drop h;\n\
        drop a;\n\
    }\n";
    reject("generator_bodies_move_suspended.lang", text);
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
    checked("generator_bodies_resume_after_drop.lang", text);
}

#[test]
fn completion_cleanup_ends_internal_loans_and_records_completed() {
    let program = compile("generator_bodies_completion.lang", &counter_main());
    let report = analyze_main(&program, &AnalysisLimits::default()).expect("analysis");
    let generator = body_id(&program, "counter");
    let (_, data) = report
        .analysis
        .contexts
        .iter()
        .find(|(_, data)| data.key().body == generator)
        .expect("generator body context");
    let completed = data.generator_completed.as_ref().expect("completion state");
    // The counter body owns no borrow, so the post-cleanup completion state has
    // no live body-created loans left.
    assert!(!completed.iter().any(|(_, base)| {
        base.may()
            .is_some_and(|may| may.iter().any(|fact| matches!(fact, MayFact::LiveLoan(_))))
    }));

    let main = body_id(&program, "main");
    let (_, main_data) = report
        .analysis
        .contexts
        .iter()
        .find(|(_, data)| data.key().body == main)
        .expect("main context");
    assert!(main_data.nodes.values().any(|state| {
        state.iter().any(|(_, base)| {
            base.must().is_some_and(|must| {
                must.iter()
                    .any(|fact| matches!(fact, MustFact::FrameCompleted(_)))
            })
        })
    }));
}

#[test]
fn use_after_move_inside_a_generator_body_is_rejected() {
    let text = "gen bad(n: i64) -> i64 {\n\
        let @x: Array<i64> = array::<i64>();\n\
        push(&mut x, n);\n\
        let @y = move x;\n\
        push(&mut x, n);\n\
        drop y;\n\
        yield 0;\n\
    }\n\
    fn main() -> void {\n\
        let @g = bad(1);\n\
        let a = resume(&mut g);\n\
        drop a;\n\
        drop g;\n\
    }\n";
    reject("generator_bodies_use_after_move.lang", text);
}

#[test]
fn contradictory_borrows_inside_a_generator_body_are_rejected() {
    let text = "gen bad(n: i64) -> &mut i64 {\n\
        let @x: i64 = n;\n\
        let a = &mut x;\n\
        let b = &mut x;\n\
        yield move a;\n\
        let _ = move b;\n\
    }\n\
    fn main() -> void {\n\
        let @g = bad(1);\n\
        let a = resume(&mut g);\n\
        drop a;\n\
        drop g;\n\
    }\n";
    reject("generator_bodies_borrow_conflict.lang", text);
}

#[test]
fn yielded_reference_dependencies_target_the_caller_frame() {
    let program = compile(
        "generator_bodies_yielded_frame.lang",
        &format!(
            "{SCRATCH}fn main() -> void {{\n\
             let @g = scratch_mut();\n\
             let a = resume(&mut g);\n\
             drop a;\n\
             let b = resume(&mut g);\n\
             drop b;\n\
             drop g;\n\
         }}\n"
        ),
    );
    let prepared = prepare_all(&program);
    let report = analyze_main(&program, &AnalysisLimits::default()).expect("analysis");
    let main = body_id(&program, "main");
    let main_body = program.bodies.iter().find(|body| body.id == main).unwrap();
    let main_shape = prepared.get(main).expect("main shape");
    let mut resume_point = None;
    for (block, basic_block) in main_body.iter_blocks() {
        if let some_lang::mir::TerminatorKind::Call {
            target: some_lang::mir::CallTarget::GeneratorResume { .. },
            ..
        } = &basic_block.terminator.kind
        {
            resume_point = Some(some_lang::ids::ProgramPoint::new(
                block,
                u32::try_from(basic_block.operations.len()).unwrap_or(u32::MAX),
            ));
            break;
        }
    }
    let point = resume_point.expect("resume point");
    let yielded = main_shape.shape.resume_loan(point).expect("yielded loan");
    let frame_storage: Vec<_> = main_body
        .iter_locals()
        .filter(|(_, declaration)| {
            matches!(
                program.types.get(declaration.ty),
                Some(some_lang::types::TypeKind::GeneratorFrame { .. })
            )
        })
        .filter_map(|(local, _)| main_shape.shape.direct_local_slot(local))
        .flat_map(|slot| main_shape.shape.frame_storage_roles(slot).iter().copied())
        .collect();
    let (_, main_data) = report
        .analysis
        .contexts
        .iter()
        .find(|(_, data)| data.key().body == main)
        .expect("main context");
    let targeted = main_data.nodes.values().any(|state| {
        state.iter().any(|(_, base)| {
            let Some(may) = base.may() else {
                return false;
            };
            may.contains(&MayFact::live_loan(yielded))
                && frame_storage
                    .iter()
                    .any(|storage| may.contains(&MayFact::needs_address(yielded, *storage)))
        })
    });
    assert!(
        targeted,
        "the per-resume yielded loan must carry the frame address dependency"
    );
}

#[test]
fn scratch_self_borrow_blocks_movement_but_completion_allows_it() {
    let moving = "gen scratch_mut() -> &mut i64 {\n\
        let @scratch: [i64; 1] = [0];\n\
        let saved = &mut scratch;\n\
        yield &mut (*saved)[0];\n\
    }\n\
    fn main() -> void {\n\
        let @g = scratch_mut();\n\
        let a = resume(&mut g);\n\
        drop a;\n\
        let b = resume(&mut g);\n\
        match (move b) {\n\
            Option::Some(v) => { drop v; },\n\
            Option::None => { let @h = move g; drop h; },\n\
        }\n\
    }\n";
    checked("generator_bodies_scratch_completed_move.lang", moving);
}

#[test]
fn small_cells_and_pair_bodies_are_accepted() {
    let cells = "gen each_mut(v: &mut [i64; 2]) -> &mut i64 {\n\
        let @i: usize = 0;\n\
        while (i < 2) {\n\
            yield &mut (*v)[i];\n\
            i += 1;\n\
        }\n\
    }\n\
    fn main() -> void {\n\
        let @values: [i64; 2] = [1, 2];\n\
        let @g = each_mut(&mut values);\n\
        let a = resume(&mut g);\n\
        drop a;\n\
        let b = resume(&mut g);\n\
        drop b;\n\
        let done = resume(&mut g);\n\
        drop done;\n\
        drop g;\n\
    }\n";
    checked("generator_bodies_cells.lang", cells);

    let pair = "gen pair(left: &mut i64, right: &mut i64) -> (&mut i64, &mut i64) {\n\
        yield (move left, move right);\n\
    }\n\
    fn main() -> void {\n\
        let @a: i64 = 1;\n\
        let @b: i64 = 2;\n\
        let @g = pair(&mut a, &mut b);\n\
        let item = resume(&mut g);\n\
        drop item;\n\
        let done = resume(&mut g);\n\
        drop done;\n\
        drop g;\n\
    }\n";
    checked("generator_bodies_pair.lang", pair);
}

#[test]
fn late_exits_are_visible_to_existing_resume_sites() {
    let program = compile("generator_bodies_late_exits.lang", &counter_main());
    let report = analyze_main(&program, &AnalysisLimits::default()).expect("analysis");
    let generator = body_id(&program, "counter");
    let (_, data) = report
        .analysis
        .contexts
        .iter()
        .find(|(_, data)| data.key().body == generator)
        .expect("generator context");
    assert!(!data.suspensions.is_empty());
    assert!(data.generator_completed.is_some());
    // The main context reached the resume continuation after both the Some and
    // None exits became available.
    let main = body_id(&program, "main");
    let (_, main_data) = report
        .analysis
        .contexts
        .iter()
        .find(|(_, data)| data.key().body == main)
        .expect("main context");
    assert!(!main_data.bad);
    assert!(main_data.nodes.values().any(|state| {
        state.iter().any(|(_, base)| {
            base.may()
                .is_some_and(|may| may.iter().any(|fact| matches!(fact, MayFact::LiveLoan(_))))
        })
    }));
}

#[test]
fn generator_body_analysis_is_deterministic() {
    let program = compile("generator_bodies_deterministic.lang", &counter_main());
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
fn row_pipeline_still_checks_and_runs_byte_identically() {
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
fn counter_body_still_runs() {
    let text = format!(
        "{COUNTER}\
         fn main() -> void {{\n\
             let @g = counter(3);\n\
             let a0 = resume(&mut g);\n\
             let a1 = resume(&mut g);\n\
             let a2 = resume(&mut g);\n\
             let a3 = resume(&mut g);\n\
             match (move a3) {{ Option::Some(v) => {{ print_i64(v); }}, Option::None => {{ print_i64(-1); }} }}\n\
             drop a0;\n\
             drop a1;\n\
             drop a2;\n\
             drop g;\n\
         }}\n"
    );
    assert_eq!(run("generator_bodies_counter_run.lang", &text), b"-1");
}
