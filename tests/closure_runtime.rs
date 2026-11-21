//! Concrete runtime closure execution regression tests.
//!
//! These tests bypass the capability check (which remains unsupported for
//! callable values) and execute finalized closure MIR directly with the
//! concrete machine. They cover environment construction, capture persistence,
//! capture consumption, nested dispatch, and structured failures.

mod support;

use some_lang::driver::{compile_mir_test_source, CompiledProgram};
use some_lang::ids::{BodyId, CallSiteId};
use some_lang::mir::{
    AggregateKind, ArgumentConvention, BindingMutability, BodyKind, CallArgument, CallTarget,
    CleanupReason, LocalRole, Operand,
};
use some_lang::runtime::{
    ExecutionLimits, ExecutionOutcome, Machine, ObservedValue, RuntimeLayouts, RuntimeProgram,
    TraceEvent,
};
use some_lang::types::{IntType, InternalType, ParameterContract};
use support::mir_builder::ProgramBuilder;

fn compile(text: &str) -> CompiledProgram {
    compile_mir_test_source("closures_runtime.lang", text).unwrap_or_else(|diagnostics| {
        panic!("expected a compiled closure program, got {diagnostics:?}");
    })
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

fn runtime(program: CompiledProgram) -> RuntimeProgram {
    RuntimeProgram::new(
        program.signatures,
        program.constants,
        program.types,
        RuntimeLayouts::new(),
        program.bodies,
    )
}

fn execute(text: &str, name: &str) -> (ExecutionOutcome, Vec<TraceEvent>, u64) {
    let program = compile(text);
    let body = body_id(&program, name);
    let runtime = runtime(program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(body);
    let events = machine.trace().events().to_vec();
    let instructions = machine.instruction_count();
    (outcome, events, instructions)
}

fn returned(outcome: ExecutionOutcome) -> ObservedValue {
    match outcome {
        ExecutionOutcome::Returned { value, .. } => value,
        other => panic!("expected a normal return, got {other:?}"),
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

fn returned_i64(text: &str, name: &str) -> u64 {
    let (outcome, _, _) = execute(text, name);
    match returned(outcome) {
        ObservedValue::Integer {
            ty: IntType::I64,
            bits,
        } => bits,
        other => panic!("expected an i64 return, got {other:?}"),
    }
}

fn resource_kind(outcome: ExecutionOutcome) -> some_lang::runtime::ResourceErrorKind {
    match outcome {
        ExecutionOutcome::ResourceViolation { violation, .. } => violation.kind,
        other => panic!("expected a resource violation, got {other:?}"),
    }
}

#[test]
fn source_closure_program_compiles_and_main_executes_directly() {
    let text = "fn main() -> void {\n\
                    let offset: i64 = 10;\n\
                    let f = |v: i64| v + offset;\n\
                    let a: i64 = f(2);\n\
                    let b: i64 = f(3);\n\
                }\n";
    let (outcome, _, _) = execute(text, "main");
    assert!(matches!(returned(outcome), ObservedValue::Unit));
}

#[test]
fn captured_offset_produces_twelve_and_thirteen() {
    let text = "fn plus_two() -> i64 {\n\
                    let offset: i64 = 10;\n\
                    let f = |v: i64| v + offset;\n\
                    f(2)\n\
                }\n\
                fn plus_three() -> i64 {\n\
                    let offset: i64 = 10;\n\
                    let f = |v: i64| v + offset;\n\
                    f(3)\n\
                }\n";
    assert_eq!(returned_i64(text, "plus_two"), 12);
    assert_eq!(returned_i64(text, "plus_three"), 13);
}

#[test]
fn mutable_capture_persists_across_calls() {
    let text = "fn first_count() -> i64 {\n\
                    let @next = || with (count = 0) {\n\
                        count += 1;\n\
                        count\n\
                    };\n\
                    let first: i64 = next();\n\
                    let _second: i64 = next();\n\
                    first\n\
                }\n\
                fn second_count() -> i64 {\n\
                    let @next = || with (count = 0) {\n\
                        count += 1;\n\
                        count\n\
                    };\n\
                    let _first: i64 = next();\n\
                    let second: i64 = next();\n\
                    second\n\
                }\n";
    assert_eq!(returned_i64(text, "first_count"), 1);
    assert_eq!(returned_i64(text, "second_count"), 2);
}

#[test]
fn empty_capture_closure_executes() {
    let text = "fn empty() -> i64 {\n\
                    let f = || 7;\n\
                    f() + f()\n\
                }\n";
    assert_eq!(returned_i64(text, "empty"), 14);
}

#[test]
fn capture_borrow_reads_through_the_environment() {
    let text = "fn borrowed_capture() -> i64 {\n\
                    let x: i64 = 4;\n\
                    let f = || with (v = x) {\n\
                        let r = &v;\n\
                        *r\n\
                    };\n\
                    f()\n\
                }\n";
    assert_eq!(returned_i64(text, "borrowed_capture"), 4);
}

#[test]
fn explicit_capture_fields_keep_written_order() {
    let text = "fn ordered() -> i64 {\n\
                    let a: i64 = 1;\n\
                    let b: i64 = 2;\n\
                    let f = |x: i64| with (first = b, second = a) {\n\
                        first * 10 + second + x\n\
                    };\n\
                    f(0)\n\
                }\n";
    assert_eq!(returned_i64(text, "ordered"), 21);
}

#[test]
fn unused_capture_is_dropped_with_its_closure() {
    let text = "fn use_closure() -> i64 {\n\
                    let n: i64 = 5;\n\
                    let f = || with (unused = n) { 1 };\n\
                    f()\n\
                }\n";
    let (outcome, events, _) = execute(text, "use_closure");
    assert!(integer_i64(&returned(outcome), 1));
    let cleanups: Vec<_> = events
        .iter()
        .filter_map(|event| match event {
            TraceEvent::Cleanup {
                cell,
                reason: CleanupReason::ScopeExit | CleanupReason::Return,
            } => Some(*cell),
            _ => None,
        })
        .collect();
    assert!(
        !cleanups.is_empty(),
        "the unused capture environment is cleaned at scope exit"
    );
}

#[test]
fn nested_closures_reach_enclosing_captures() {
    let text = "fn nested() -> i64 {\n\
                    let offset: i64 = 10;\n\
                    let outer = |x: i64| with (step: i64 = 1) {\n\
                        let inner = |y: i64| y + step + offset + x;\n\
                        inner(2)\n\
                    };\n\
                    outer(3)\n\
                }\n";
    assert_eq!(returned_i64(text, "nested"), 16);
}

#[test]
fn closure_moves_into_a_function_parameter_and_calls() {
    let text = "fn apply(@f: fn(i64) -> i64, x: i64) -> i64 { f(x) }\n\
                fn moved() -> i64 {\n\
                    let offset: i64 = 5;\n\
                    let f = |v: i64| v + offset;\n\
                    apply(move f, 7)\n\
                }\n";
    assert_eq!(returned_i64(text, "moved"), 12);
}

#[test]
fn consumed_capture_second_call_is_a_resource_violation() {
    let text = "fn consume_twice() -> i64 {\n\
                    let h: i64 = 1;\n\
                    let f = || with (h = move h) { move h };\n\
                    let _first: i64 = f();\n\
                    f()\n\
                }\n";
    let (outcome, _, _) = execute(text, "consume_twice");
    let kind = resource_kind(outcome);
    assert!(
        matches!(
            kind,
            some_lang::runtime::ResourceErrorKind::UseAfterMove
                | some_lang::runtime::ResourceErrorKind::UninitializedUse
        ),
        "expected a structured consumed-capture violation, got {kind:?}"
    );
}

#[test]
fn nested_calls_are_deterministic_and_do_not_use_host_recursion() {
    let text = "fn apply(@f: fn(i64) -> i64, x: i64) -> i64 { f(x) }\n\
                fn nested() -> i64 {\n\
                    let offset: i64 = 10;\n\
                    let outer = |x: i64| with (step: i64 = 1) {\n\
                        let inner = |y: i64| y + step + offset + x;\n\
                        apply(move inner, 2)\n\
                    };\n\
                    apply(move outer, 3)\n\
                }\n";
    let first = execute(text, "nested");
    let second = execute(text, "nested");
    assert!(integer_i64(&returned(first.0.clone()), 16));
    assert_eq!(first.0, second.0);
    assert_eq!(first.1, second.1);
    assert_eq!(first.2, second.2);
}

#[test]
fn dropping_a_closure_cleans_present_fields_then_vacates() {
    let mut builder = ProgramBuilder::new();
    let void_ty = builder.void_type();
    let i64_ty = builder.integer_type(IntType::I64);
    let environment_ty = builder
        .types_mut()
        .internal(InternalType::CallableEnvironment);

    let closure_signature = builder.register_signature(
        vec![ParameterContract {
            passing_type: environment_ty,
            permits_vacancy_on_error: false,
        }],
        void_ty,
        BodyKind::Closure,
    );
    let mut closure = builder.body_builder(closure_signature, BodyKind::Closure);
    let closure_id = closure.body_id();
    let closure_scope = closure.root_scope();
    let environment_local = closure.local(
        environment_ty,
        closure_scope,
        LocalRole::Environment,
        BindingMutability::Immutable,
    );
    let closure_return = closure.return_local(void_ty, closure_scope);
    closure.block();
    closure.emit_storage_live(environment_local);
    closure.emit_storage_live(closure_return);
    closure.return_();
    let closure_body = closure.finish();
    builder.add_body(closure_body);

    let caller_signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    let mut caller = builder.body_builder(caller_signature, BodyKind::Function);
    let caller_id = caller.body_id();
    let caller_scope = caller.root_scope();
    let caller_return = caller.return_local(void_ty, caller_scope);
    let closure_local = caller.binding(void_ty, caller_scope);
    let closure_place = caller.direct_place(closure_local);
    let capture_local = caller.binding(i64_ty, caller_scope);
    let capture_place = caller.direct_place(capture_local);
    let seven = caller.int_constant(i64_ty, 7);
    caller.block();
    caller.emit_storage_live(closure_local);
    caller.emit_storage_live(capture_local);
    caller.emit_storage_live(caller_return);
    caller.emit_constant(seven, capture_place);
    caller.emit_construct(
        AggregateKind::ClosureEnvironment { body: closure_id },
        vec![Operand::Local(capture_local)],
        closure_place,
    );
    caller.emit_drop(closure_place, CleanupReason::ExplicitDrop);
    caller.return_();
    let caller_body = caller.finish();
    builder.add_body(caller_body);
    let program = builder.finish();
    let runtime = RuntimeProgram::new(
        program.signatures,
        program.constants,
        program.types,
        RuntimeLayouts::new(),
        program.bodies,
    );
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(caller_id);
    assert!(matches!(
        returned(outcome),
        ObservedValue::Unit | ObservedValue::Vacant
    ));

    let closure_cell = machine.activations()[0].locals[closure_local.index()];
    assert!(
        machine.storage().is_live(closure_cell),
        "the destination slot is vacated, not storage-dead"
    );
    assert!(
        !machine
            .storage()
            .cell(closure_cell)
            .map(|cell| cell.is_present())
            .unwrap_or(true),
        "the closure value itself was destroyed"
    );
    let cleaned_cells: Vec<_> = machine
        .trace()
        .events()
        .iter()
        .filter_map(|event| match event {
            TraceEvent::Cleanup {
                cell,
                reason: CleanupReason::ExplicitDrop,
            } => Some(*cell),
            _ => None,
        })
        .collect();
    assert!(
        cleaned_cells.len() >= 2,
        "the closure and its capture field are both cleaned: {cleaned_cells:?}"
    );
    assert!(
        cleaned_cells
            .iter()
            .any(|cell| *cell != closure_cell && machine.storage().is_dead(*cell)),
        "the captured field cell is destroyed"
    );
}

#[test]
fn wrong_environment_convention_is_a_structured_error() {
    let mut builder = ProgramBuilder::new();
    let void_ty = builder.void_type();
    let environment_ty = builder
        .types_mut()
        .internal(InternalType::CallableEnvironment);

    let closure_signature = builder.register_signature(
        vec![ParameterContract {
            passing_type: environment_ty,
            permits_vacancy_on_error: false,
        }],
        void_ty,
        BodyKind::Closure,
    );
    let mut closure = builder.body_builder(closure_signature, BodyKind::Closure);
    let closure_id = closure.body_id();
    let closure_scope = closure.root_scope();
    let environment_local = closure.local(
        environment_ty,
        closure_scope,
        LocalRole::Environment,
        BindingMutability::Immutable,
    );
    let closure_return = closure.return_local(void_ty, closure_scope);
    closure.block();
    closure.emit_storage_live(environment_local);
    closure.emit_storage_live(closure_return);
    closure.return_();
    let closure_body = closure.finish();
    builder.add_body(closure_body);

    let caller_signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    let mut caller = builder.body_builder(caller_signature, BodyKind::Function);
    let caller_id = caller.body_id();
    let caller_scope = caller.root_scope();
    let caller_return = caller.return_local(void_ty, caller_scope);
    let closure_local = caller.binding(void_ty, caller_scope);
    let closure_place = caller.direct_place(closure_local);
    let missing_argument = caller.temporary(void_ty, caller_scope);
    let destination = caller.direct_place(caller_return);
    let working = caller.block();
    let continuation = caller.block();
    caller.set_current(working);
    caller.emit_storage_live(closure_local);
    caller.emit_storage_live(caller_return);
    caller.emit_storage_live(missing_argument);
    caller.emit_construct(
        AggregateKind::ClosureEnvironment { body: closure_id },
        Vec::new(),
        closure_place,
    );
    caller.call(
        CallSiteId::from_u32(0),
        CallTarget::Callable(closure_place),
        vec![CallArgument {
            operand: Operand::Local(missing_argument),
            convention: ArgumentConvention::Value,
        }],
        destination,
        continuation,
    );
    caller.set_current(continuation);
    caller.return_();
    let caller_body = caller.finish();
    builder.add_body(caller_body);
    let program = builder.finish();
    let runtime = RuntimeProgram::new(
        program.signatures,
        program.constants,
        program.types,
        RuntimeLayouts::new(),
        program.bodies,
    );
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(caller_id);
    match outcome {
        ExecutionOutcome::RuntimeError { error, .. } => {
            assert!(
                error.message.contains("environment convention"),
                "{error:?}"
            );
        }
        other => panic!("expected a structured runtime error, got {other:?}"),
    }
}

#[test]
fn empty_closure_copy_succeeds() {
    let mut builder = ProgramBuilder::new();
    let void_ty = builder.void_type();
    let environment_ty = builder
        .types_mut()
        .internal(InternalType::CallableEnvironment);

    let closure_signature = builder.register_signature(
        vec![ParameterContract {
            passing_type: environment_ty,
            permits_vacancy_on_error: false,
        }],
        void_ty,
        BodyKind::Closure,
    );
    let mut closure = builder.body_builder(closure_signature, BodyKind::Closure);
    let closure_id = closure.body_id();
    let closure_scope = closure.root_scope();
    let environment_local = closure.local(
        environment_ty,
        closure_scope,
        LocalRole::Environment,
        BindingMutability::Immutable,
    );
    let closure_return = closure.return_local(void_ty, closure_scope);
    closure.block();
    closure.emit_storage_live(environment_local);
    closure.emit_storage_live(closure_return);
    closure.return_();
    let closure_body = closure.finish();
    builder.add_body(closure_body);

    let caller_signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    let mut caller = builder.body_builder(caller_signature, BodyKind::Function);
    let caller_id = caller.body_id();
    let caller_scope = caller.root_scope();
    let caller_return = caller.return_local(void_ty, caller_scope);
    let closure_local = caller.binding(void_ty, caller_scope);
    let closure_place = caller.direct_place(closure_local);
    let copy_local = caller.binding(void_ty, caller_scope);
    let copy_place = caller.direct_place(copy_local);
    caller.block();
    caller.emit_storage_live(closure_local);
    caller.emit_storage_live(copy_local);
    caller.emit_storage_live(caller_return);
    caller.emit_construct(
        AggregateKind::ClosureEnvironment { body: closure_id },
        Vec::new(),
        closure_place,
    );
    caller.emit_copy(closure_place, copy_place);
    caller.return_();
    let caller_body = caller.finish();
    builder.add_body(caller_body);
    let program = builder.finish();
    let runtime = RuntimeProgram::new(
        program.signatures,
        program.constants,
        program.types,
        RuntimeLayouts::new(),
        program.bodies,
    );
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(caller_id);
    assert!(matches!(
        returned(outcome),
        ObservedValue::Unit | ObservedValue::Vacant
    ));
}
