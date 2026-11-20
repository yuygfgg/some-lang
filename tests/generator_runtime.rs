//! Concrete generator frame execution regressions.
//!
//! Source programs are compiled with `compile_source`, assembled with
//! driver-produced frame layouts, and executed directly. Generator analysis
//! remains deliberately unsupported, so these tests bypass `check_main`.

mod support;

use std::collections::BTreeMap;

use some_lang::driver::{build_runtime_program, compile_source, CompiledProgram};
use some_lang::ids::{
    BlockId, BodyId, CallSiteId, CleanupSetId, FrameStateId, IntrinsicId, ScopeId, TypeId,
    VariantId,
};
use some_lang::mir::{AggregateKind, BodyKind, CallTarget, FrameState, Operand, Projection};
use some_lang::runtime::{
    ExecutionLimit, ExecutionLimits, ExecutionOutcome, Machine, ObservedValue, OptionLayout,
    ResourceErrorKind, RuntimeLayouts, RuntimePrelude, RuntimeProgram, TraceEventKind,
    UnsupportedFeature,
};
use some_lang::types::prelude::IntrinsicKind;
use some_lang::types::{IntType, RefMode};

use support::mir_builder::{frame_layout, value_argument, ProgramBuilder};

fn compile(text: &str) -> CompiledProgram {
    compile_source("generators_runtime.lang", text)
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
    output: Vec<u8>,
    trace: some_lang::runtime::TraceSink,
    loans: usize,
    instructions: u64,
}

fn run_body(text: &str, name: &str) -> RunResult {
    let program = compile(text);
    let runtime = build_runtime_program(&program);
    let entry = body_id(&program, name);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(entry);
    RunResult {
        outcome,
        output: machine.output().to_vec(),
        trace: machine.trace().clone(),
        loans: machine.loans().len(),
        instructions: machine.instruction_count(),
    }
}

fn run_main(text: &str) -> RunResult {
    run_body(text, "main")
}

fn returned(outcome: &ExecutionOutcome) -> &ObservedValue {
    match outcome {
        ExecutionOutcome::Returned { value, .. } => value,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

const COUNTER: &str = "gen counter(n: i64) -> i64 {\n\
    let @i: i64 = 0;\n\
    while (i < n) {\n\
        yield i;\n\
        i += 1;\n\
    }\n\
}\n\
fn main() -> void {\n\
    let @g = counter(3);\n\
    let a0 = resume(&mut g);\n\
    match (move a0) { Option::Some(v) => { print_i64(v); }, Option::None => { print_i64(-1); } }\n\
    let a1 = resume(&mut g);\n\
    match (move a1) { Option::Some(v) => { print_i64(v); }, Option::None => { print_i64(-1); } }\n\
    let a2 = resume(&mut g);\n\
    match (move a2) { Option::Some(v) => { print_i64(v); }, Option::None => { print_i64(-1); } }\n\
    let a3 = resume(&mut g);\n\
    match (move a3) { Option::Some(v) => { print_i64(v); }, Option::None => { print_i64(-1); } }\n\
    let a4 = resume(&mut g);\n\
    match (move a4) { Option::Some(v) => { print_i64(v); }, Option::None => { print_i64(-1); } }\n\
}\n";

#[test]
fn counter_yields_zero_one_two_then_none_twice() {
    let program = compile(COUNTER);
    let runtime = build_runtime_program(&program);
    let main = body_id(&program, "main");
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(main);
    assert_eq!(returned(&outcome), &ObservedValue::Unit);
    assert_eq!(machine.output(), b"012-1-1");
    assert_eq!(machine.activations().len(), 1);
}

const SCRATCH_MUT: &str = "gen scratch_mut() -> &mut i64 {\n\
    let @scratch: [i64; 2] = [0, 0];\n\
    let saved = &mut scratch;\n\
    yield &mut (*saved)[0];\n\
    yield &mut (*saved)[1];\n\
}\n\
fn main() -> void {\n\
    let @g = scratch_mut();\n\
    match (resume(&mut g)) {\n\
        Option::Some(item) => { *item = 5; print_i64(*item); },\n\
        Option::None => { print_i64(-1); },\n\
    }\n\
    match (resume(&mut g)) {\n\
        Option::Some(item) => { *item = 9; print_i64(*item); },\n\
        Option::None => { print_i64(-1); },\n\
    }\n\
    match (resume(&mut g)) {\n\
        Option::Some(item) => { print_i64(*item); },\n\
        Option::None => { print_i64(-1); },\n\
    }\n\
}\n";

#[test]
fn ending_a_yielded_loan_restores_internal_access_and_allows_resume() {
    let run = run_main(SCRATCH_MUT);
    assert_eq!(returned(&run.outcome), &ObservedValue::Unit);
    assert_eq!(run.output, b"59-1");
    assert_eq!(run.loans, 0);
}

const SURVIVING_YIELD_LOAN: &str = "gen scratch_mut() -> &mut i64 {\n\
    let @scratch: [i64; 2] = [0, 0];\n\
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

#[test]
fn resuming_with_a_surviving_yielded_loan_is_a_resource_violation() {
    let run = run_main(SURVIVING_YIELD_LOAN);
    match run.outcome {
        ExecutionOutcome::ResourceViolation { violation, .. } => {
            assert_eq!(violation.kind, ResourceErrorKind::ExternalSurvivor);
        }
        other => panic!("expected an external-survivor violation, got {other:?}"),
    }
}

#[test]
fn dropping_a_frame_with_a_surviving_yielded_loan_is_a_resource_violation() {
    let text = "gen scratch_mut() -> &mut i64 {\n\
        let @scratch: [i64; 1] = [0];\n\
        let saved = &mut scratch;\n\
        yield &mut (*saved)[0];\n\
    }\n\
    fn main() -> void {\n\
        let @g = scratch_mut();\n\
        let a = resume(&mut g);\n\
        drop g;\n\
        drop a;\n\
    }\n";
    let run = run_main(text);
    match run.outcome {
        ExecutionOutcome::ResourceViolation { violation, .. } => {
            assert_eq!(violation.kind, ResourceErrorKind::ExternalSurvivor);
        }
        other => panic!("expected an external-survivor violation, got {other:?}"),
    }
}

#[test]
fn dropping_a_suspended_frame_cleans_active_locals_once() {
    let text = "gen counter(n: i64) -> i64 {\n\
        let @i: i64 = 0;\n\
        while (i < n) { yield i; i += 1; }\n\
    }\n\
    fn main() -> void {\n\
        let @g = counter(4);\n\
        let a = resume(&mut g);\n\
        drop a;\n\
        drop g;\n\
    }\n";
    let run = run_main(text);
    assert_eq!(returned(&run.outcome), &ObservedValue::Unit);
    assert_eq!(run.trace.count(TraceEventKind::Suspension), 1);
    assert!(
        run.trace.count(TraceEventKind::Cleanup) > 0,
        "dropping a suspended frame must clean initialized locals"
    );
}

#[test]
fn moving_a_suspended_frame_without_address_requirements_is_allowed() {
    let text = "gen counter(n: i64) -> i64 {\n\
        let @i: i64 = 0;\n\
        while (i < n) { yield i; i += 1; }\n\
    }\n\
    fn main() -> void {\n\
        let @g = counter(3);\n\
        let a = resume(&mut g);\n\
        drop a;\n\
        let @h = move g;\n\
        match (resume(&mut h)) {\n\
            Option::Some(v) => { print_i64(v); },\n\
            Option::None => { print_i64(-1); },\n\
        }\n\
    }\n";
    let run = run_main(text);
    assert_eq!(returned(&run.outcome), &ObservedValue::Unit);
    assert_eq!(run.output, b"1");
}

#[test]
fn moving_a_suspended_frame_with_an_internal_self_borrow_is_rejected() {
    let text = "gen scratch_mut() -> &mut i64 {\n\
        let @scratch: [i64; 1] = [0];\n\
        let saved = &mut scratch;\n\
        while (true) { yield &mut (*saved)[0]; }\n\
    }\n\
    fn main() -> void {\n\
        let @g = scratch_mut();\n\
        match (resume(&mut g)) {\n\
            Option::Some(item) => { *item = 1; },\n\
            Option::None => {}\n\
        }\n\
        let @h = move g;\n\
        drop h;\n\
    }\n";
    let run = run_main(text);
    match run.outcome {
        ExecutionOutcome::ResourceViolation { violation, .. } => {
            assert_eq!(violation.kind, ResourceErrorKind::MoveBlockedByLoan);
        }
        other => panic!("expected a relocation violation, got {other:?}"),
    }
}

fn typed_array_generator(grow: bool) -> (RuntimeProgram, BodyId) {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let void_ty = builder.void_type();
    let ref_ty = builder.reference_type(RefMode::Exclusive, i64_ty);
    let (generator_id, generator_scope, after_suspend) =
        self_borrow_generator(&mut builder, i64_ty, void_ty, ref_ty);
    let frame_ty = builder
        .types_mut()
        .generator_frame(generator_id, Vec::new());
    let push_id = IntrinsicId::from_u32(3);
    let array_ref_ty = builder.reference_type(RefMode::Exclusive, frame_ty);
    let main_signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    let mut main = builder.body_builder(main_signature, BodyKind::Function);
    let main_id = main.body_id();
    let scope = main.root_scope();
    let _return_local = main.return_local(void_ty, scope);
    let frame = main.binding(frame_ty, scope);
    let array = main.binding(frame_ty, scope);
    let index = main.temporary(i64_ty, scope);
    let option = main.binding(frame_ty, scope);
    let option2 = main.binding(frame_ty, scope);
    let relocated = main.binding(frame_ty, scope);
    let reference = main.binding(array_ref_ty, scope);
    let entry = main.block();
    for local in [frame, array, index, option, option2, relocated, reference] {
        main.emit_storage_live(local);
    }
    let frame_place = main.direct_place(frame);
    let array_place = main.direct_place(array);
    let index_place = main.direct_place(index);
    let option_place = main.direct_place(option);
    let option2_place = main.direct_place(option2);
    let relocated_place = main.direct_place(relocated);
    let reference_place = main.direct_place(reference);
    let zero = main.int_constant(i64_ty, 0);
    main.emit_constant(zero, index_place);
    let construct_array = main.block();
    let after_resume = main.block();
    let after_grow = main.block();
    let after_move = main.block();
    main.set_current(entry);
    main.call(
        CallSiteId::from_u32(0),
        CallTarget::GeneratorConstructor(generator_id),
        Vec::new(),
        frame_place,
        construct_array,
    );
    main.set_current(construct_array);
    main.emit_construct(
        AggregateKind::Array { element: frame_ty },
        vec![Operand::local(frame)],
        array_place,
    );
    let element_place = main.place(array, vec![Projection::Index(index)]);
    main.call(
        CallSiteId::from_u32(1),
        CallTarget::GeneratorResume {
            frame: element_place,
        },
        Vec::new(),
        option_place,
        after_resume,
    );
    main.set_current(after_resume);
    if grow {
        main.emit_borrow(array_place, RefMode::Exclusive, reference_place);
        main.call(
            CallSiteId::from_u32(2),
            CallTarget::Intrinsic(push_id),
            vec![
                value_argument(Operand::local(reference)),
                value_argument(Operand::constant(zero)),
            ],
            option_place,
            after_grow,
        );
        main.set_current(after_grow);
        main.return_();
    } else {
        main.emit_move(array_place, relocated_place);
        let moved_element = main.place(relocated, vec![Projection::Index(index)]);
        main.call(
            CallSiteId::from_u32(2),
            CallTarget::GeneratorResume {
                frame: moved_element,
            },
            Vec::new(),
            option2_place,
            after_move,
        );
        main.set_current(after_move);
        main.return_();
    }
    let main_body = main.finish();
    builder.add_body(main_body);

    let test = builder.finish();
    let layout = frame_layout_for(generator_id, generator_scope, after_suspend);
    let runtime = RuntimeProgram::new(
        test.signatures,
        test.constants,
        test.types,
        RuntimeLayouts::new(),
        test.bodies,
    )
    .with_frame_layouts(BTreeMap::from([(generator_id, layout)]))
    .with_intrinsics(BTreeMap::from([(push_id, IntrinsicKind::Push)]))
    .with_prelude(option_prelude());
    (runtime, main_id)
}

#[test]
fn moving_an_array_handle_preserves_a_suspended_frame_payload() {
    let (runtime, main) = typed_array_generator(false);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(main);
    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "expected a normal return, got {outcome:?}"
    );
    assert_eq!(machine.trace().count(TraceEventKind::Suspension), 1);
}

#[test]
fn array_growth_that_relocates_a_frame_with_an_internal_loan_is_rejected() {
    let (runtime, main) = typed_array_generator(true);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(main);
    match outcome {
        ExecutionOutcome::ResourceViolation { violation, .. } => {
            assert_eq!(violation.kind, ResourceErrorKind::MoveBlockedByLoan);
        }
        other => panic!("expected a blocked array-growth relocation, got {other:?}"),
    }
}

#[test]
fn instruction_limit_during_resume_is_incomplete_without_cleanup() {
    let program = compile(COUNTER);
    let runtime = build_runtime_program(&program);
    let entry = body_id(&program, "main");
    let limits = ExecutionLimits {
        max_instructions: Some(60),
        ..ExecutionLimits::unlimited()
    };
    let mut machine = Machine::new(&runtime, limits);
    let outcome = machine.execute(entry);
    assert!(matches!(
        outcome,
        ExecutionOutcome::Incomplete {
            limit: ExecutionLimit::Instructions,
            ..
        }
    ));
    assert_eq!(machine.trace().count(TraceEventKind::Cleanup), 0);
}

#[test]
fn generator_execution_trace_is_deterministic() {
    let first = run_main(COUNTER);
    let second = run_main(COUNTER);
    assert_eq!(first.output, second.output);
    assert_eq!(first.instructions, second.instructions);
    assert_eq!(first.trace.events(), second.trace.events());
    assert_eq!(first.trace.counts(), second.trace.counts());
}

fn self_borrow_generator(
    builder: &mut ProgramBuilder,
    i64_ty: TypeId,
    void_ty: TypeId,
    ref_ty: TypeId,
) -> (BodyId, ScopeId, BlockId) {
    let generator_signature = builder.register_generator_signature(Vec::new(), void_ty, i64_ty);
    let mut generator = builder.body_builder(generator_signature, BodyKind::Generator);
    let generator_id = generator.body_id();
    let generator_scope = generator.root_scope();
    let _return_local = generator.return_local(void_ty, generator_scope);
    let scratch = generator.binding(i64_ty, generator_scope);
    let saved = generator.binding(ref_ty, generator_scope);
    let yielded = generator.temporary(i64_ty, generator_scope);
    let scratch_place = generator.direct_place(scratch);
    let saved_place = generator.direct_place(saved);
    let yielded_place = generator.direct_place(yielded);
    let entry = generator.block();
    let after_suspend = generator.block();
    generator.set_current(entry);
    generator.emit_storage_live(scratch);
    let zero = generator.int_constant(i64_ty, 0);
    generator.emit_constant(zero, scratch_place);
    generator.emit_storage_live(saved);
    generator.emit_borrow(scratch_place, RefMode::Exclusive, saved_place);
    generator.emit_storage_live(yielded);
    generator.emit_constant(zero, yielded_place);
    generator.suspend(
        Operand::local(yielded),
        FrameStateId::from_u32(1),
        after_suspend,
    );
    generator.set_current(after_suspend);
    generator.complete_generator();
    let generator_body = generator.finish();
    builder.add_body(generator_body);
    (generator_id, generator_scope, after_suspend)
}

fn frame_layout_for(
    generator_id: BodyId,
    generator_scope: ScopeId,
    after_suspend: BlockId,
) -> some_lang::mir::FrameLayout {
    frame_layout(
        generator_id,
        FrameStateId::from_u32(0),
        FrameStateId::from_u32(2),
        vec![
            FrameState::new(None, vec![generator_scope], CleanupSetId::from_u32(0)),
            FrameState::new(
                Some(after_suspend),
                vec![generator_scope],
                CleanupSetId::from_u32(1),
            ),
            FrameState::new(None, Vec::new(), CleanupSetId::from_u32(2)),
        ],
    )
}

fn option_prelude() -> RuntimePrelude {
    RuntimePrelude {
        option: Some(OptionLayout {
            some_variant: VariantId::from_u32(0),
            none_variant: VariantId::from_u32(1),
        }),
        ..RuntimePrelude::default()
    }
}

fn typed_boxed_generator(resume_to_completion: bool) -> (RuntimeProgram, BodyId) {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let void_ty = builder.void_type();
    let ref_ty = builder.reference_type(RefMode::Exclusive, i64_ty);
    let (generator_id, generator_scope, after_suspend) =
        self_borrow_generator(&mut builder, i64_ty, void_ty, ref_ty);

    let frame_ty = builder
        .types_mut()
        .generator_frame(generator_id, Vec::new());
    let main_signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    let mut main = builder.body_builder(main_signature, BodyKind::Function);
    let main_id = main.body_id();
    let scope = main.root_scope();
    let _return_local = main.return_local(void_ty, scope);
    let frame = main.binding(frame_ty, scope);
    let boxed = main.binding(frame_ty, scope);
    let relocated = main.binding(frame_ty, scope);
    let first_option = main.binding(frame_ty, scope);
    let second_option = main.binding(frame_ty, scope);
    let unboxed = main.binding(frame_ty, scope);
    let entry = main.block();
    for local in [
        frame,
        boxed,
        relocated,
        first_option,
        second_option,
        unboxed,
    ] {
        main.emit_storage_live(local);
    }
    let frame_place = main.direct_place(frame);
    let boxed_place = main.direct_place(boxed);
    let relocated_place = main.direct_place(relocated);
    let first_option_place = main.direct_place(first_option);
    let second_option_place = main.direct_place(second_option);
    let unboxed_place = main.direct_place(unboxed);
    let boxed_deref = main.place(boxed, vec![Projection::Dereference]);

    let construct_box = main.block();
    let after_first_resume = main.block();
    let after_second_resume = main.block();
    let after_unbox = main.block();
    main.set_current(entry);
    main.call(
        CallSiteId::from_u32(0),
        CallTarget::GeneratorConstructor(generator_id),
        Vec::new(),
        frame_place,
        construct_box,
    );
    main.set_current(construct_box);
    main.emit_construct(
        AggregateKind::Box(frame_ty),
        vec![Operand::local(frame)],
        boxed_place,
    );
    main.call(
        CallSiteId::from_u32(1),
        CallTarget::GeneratorResume { frame: boxed_deref },
        Vec::new(),
        first_option_place,
        after_first_resume,
    );
    main.set_current(after_first_resume);
    if resume_to_completion {
        main.call(
            CallSiteId::from_u32(2),
            CallTarget::GeneratorResume { frame: boxed_deref },
            Vec::new(),
            second_option_place,
            after_second_resume,
        );
        main.set_current(after_second_resume);
    }
    main.emit_move(boxed_place, relocated_place);
    let unbox_id = IntrinsicId::from_u32(6);
    main.call(
        CallSiteId::from_u32(3),
        CallTarget::Intrinsic(unbox_id),
        vec![value_argument(Operand::local(relocated))],
        unboxed_place,
        after_unbox,
    );
    main.set_current(after_unbox);
    main.emit_move(unboxed_place, relocated_place);
    main.set_current(after_unbox);
    main.return_();
    let main_body = main.finish();
    builder.add_body(main_body);

    let test = builder.finish();
    let layout = frame_layout_for(generator_id, generator_scope, after_suspend);
    let runtime = RuntimeProgram::new(
        test.signatures,
        test.constants,
        test.types,
        RuntimeLayouts::new(),
        test.bodies,
    )
    .with_frame_layouts(BTreeMap::from([(generator_id, layout)]))
    .with_intrinsics(BTreeMap::from([(unbox_id, IntrinsicKind::Unbox)]))
    .with_prelude(option_prelude());
    (runtime, main_id)
}

#[test]
fn boxed_frame_handle_move_is_allowed_but_unboxing_while_suspended_is_rejected() {
    let (runtime, main) = typed_boxed_generator(false);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(main);
    match outcome {
        ExecutionOutcome::ResourceViolation { violation, .. } => {
            assert_eq!(violation.kind, ResourceErrorKind::MoveBlockedByLoan);
        }
        other => panic!("expected a blocked unbox relocation, got {other:?}"),
    }
}

#[test]
fn boxed_frame_unboxing_succeeds_after_completion_and_cleans_once() {
    let (runtime, main) = typed_boxed_generator(true);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(main);
    assert!(matches!(
        returned(&outcome),
        ObservedValue::Unit | ObservedValue::Vacant
    ));
    let mut cleaned = BTreeMap::new();
    for event in machine.trace().events() {
        if let some_lang::runtime::TraceEvent::Cleanup { cell, .. } = event {
            *cleaned.entry(*cell).or_insert(0_u64) += 1;
        }
    }
    assert!(
        cleaned.values().all(|count| *count <= 1),
        "no frame local may be cleaned twice: {cleaned:?}"
    );
}

#[test]
fn missing_option_metadata_is_a_structured_unsupported_outcome() {
    let program = compile(COUNTER);
    let mut runtime = build_runtime_program(&program);
    runtime.set_prelude(RuntimePrelude::default());
    let main = body_id(&program, "main");
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(main);
    match outcome {
        ExecutionOutcome::Unsupported { feature, .. } => {
            assert_eq!(feature, UnsupportedFeature::GeneratorOption);
        }
        other => panic!("expected structured unsupported Option metadata, got {other:?}"),
    }
}
