//! Abstract analysis coverage for single-implementation closures.
//!
//! The runtime already executes closure environments. These tests exercise the
//! finite environment-field capability model: construction, capture movement,
//! callable dispatch, environment persistence across calls, and structured
//! rejection when the callable value or a consumed capture is unavailable.

mod support;

use std::collections::BTreeMap;

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::analysis::{
    analyze_program, prepare_body_shape, PreparedBodyShapeTable, RoleAllocator,
};
use some_lang::diagnostic::{CapabilityCode, DiagnosticCode, InternalCode};
use some_lang::driver::{
    check_main, compile_mir_test_source, execute_checked, CheckedProgram, CompiledProgram,
};
use some_lang::ids::{BodyId, CallSiteId};
use some_lang::mir::{
    AggregateKind, ArgumentConvention, BindingMutability, BodyKind, CallArgument, CallTarget,
    LocalRole, Operand,
};
use some_lang::types::definitions::Definitions;
use some_lang::types::{InternalType, ParameterContract};
use support::mir_builder::ProgramBuilder;

fn compile(text: &str) -> CompiledProgram {
    compile_mir_test_source("regression_closures_analysis.lang", text).unwrap_or_else(
        |diagnostics| {
            panic!("expected a compiled closure program, got {diagnostics:?}");
        },
    )
}

fn checked(text: &str) -> CheckedProgram {
    let program = compile(text);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected checked closures, got {diagnostics:?}"))
}

fn reject(text: &str) -> Vec<some_lang::diagnostic::Diagnostic> {
    let program = compile(text);
    check_main(program, &AnalysisLimits::default())
        .expect_err("expected the capability analysis to reject the program")
}

fn output_of(text: &str) -> Vec<u8> {
    match execute_checked(
        &checked(text),
        some_lang::runtime::ExecutionLimits::unlimited(),
    ) {
        some_lang::runtime::ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

fn capability_rejection(diagnostics: &[some_lang::diagnostic::Diagnostic]) -> bool {
    diagnostics.iter().any(|diagnostic| {
        matches!(
            diagnostic.code,
            DiagnosticCode::Capability(CapabilityCode::MissingPermission)
        ) || matches!(
            diagnostic.code,
            DiagnosticCode::Internal(InternalCode::NotImplemented)
        )
    })
}

#[test]
fn simple_closure_calls_are_accepted_and_execute() {
    let source = "fn main() -> void {\n\
                      let offset: i64 = 10;\n\
                      let f = |v: i64| v + offset;\n\
                      print_i64(f(2));\n\
                      print_i64(f(3));\n\
                  }\n";
    checked(source);
    assert_eq!(output_of(source), b"1213");
}

#[test]
fn mutable_capture_count_increments_across_calls() {
    let source = "fn main() -> void {\n\
                      let @next = || with (count = 0) {\n\
                          count += 1;\n\
                          count\n\
                      };\n\
                      print_i64(next());\n\
                      print_i64(next());\n\
                  }\n";
    checked(source);
    assert_eq!(output_of(source), b"12");
}

#[test]
fn consumed_capture_second_call_is_rejected() {
    let source = "fn main() -> void {\n\
                      let h: i64 = 1;\n\
                      let f = || with (h = move h) { move h };\n\
                      let first: i64 = f();\n\
                      let second: i64 = f();\n\
                  }\n";
    let diagnostics = reject(source);
    assert!(capability_rejection(&diagnostics), "{diagnostics:?}");
}

#[test]
fn moved_callable_use_is_rejected() {
    let source = "fn main() -> void {\n\
                      let offset: i64 = 1;\n\
                      let f = |v: i64| v + offset;\n\
                      let g = move f;\n\
                      let first: i64 = g(1);\n\
                      let second: i64 = f(2);\n\
                  }\n";
    let diagnostics = reject(source);
    assert!(capability_rejection(&diagnostics), "{diagnostics:?}");
}

#[test]
fn closure_passed_to_a_non_generic_function_is_accepted() {
    let source = "fn apply(@f: fn(i64) -> i64, x: i64) -> i64 { f(x) }\n\
                  fn main() -> void {\n\
                      let offset: i64 = 5;\n\
                      let f = |v: i64| v + offset;\n\
                      print_i64(apply(move f, 7));\n\
                  }\n";
    checked(source);
    assert_eq!(output_of(source), b"12");
}

#[test]
fn unused_explicit_capture_is_accepted() {
    let source = "fn main() -> void {\n\
                      let n: i64 = 5;\n\
                      let f = || with (unused = n) { 1 };\n\
                      print_i64(f());\n\
                  }\n";
    checked(source);
    assert_eq!(output_of(source), b"1");
}

#[test]
fn environment_fields_are_independent() {
    let source = "fn main() -> void {\n\
                      let left: i64 = 3;\n\
                      let right: i64 = 4;\n\
                      let f = || with (left = move left, right = right) {\n\
                          let taken: i64 = move left;\n\
                          right + taken\n\
                      };\n\
                      print_i64(f());\n\
                  }\n";
    checked(source);
    assert_eq!(output_of(source), b"7");
}

#[test]
fn capture_loans_are_tracked_across_calls() {
    let source = "fn main() -> void {\n\
                      let f = || with (v = 5) {\n\
                          let r = &v;\n\
                          *r\n\
                      };\n\
                      print_i64(f());\n\
                      print_i64(f());\n\
                  }\n";
    checked(source);
    assert_eq!(output_of(source), b"55");
}

#[test]
fn generic_closure_dispatch_uses_construction_type_arguments() {
    let source = "fn identity<T>(@x: T) -> T {\n\
                      let f = |v: T| move v;\n\
                      f(move x)\n\
                  }\n\
                  fn main() -> void {\n\
                      let y: i64 = identity(3);\n\
                  }\n";
    checked(source);
}

#[test]
fn closure_contexts_are_deterministic() {
    let source = "fn main() -> void {\n\
                      let offset: i64 = 1;\n\
                      let f = |v: i64| v + offset;\n\
                      let a: i64 = f(1);\n\
                      let b: i64 = f(2);\n\
                  }\n";
    let first = checked(source);
    let second = checked(source);
    assert_eq!(
        first.report.analysis.processed_items,
        second.report.analysis.processed_items
    );
    assert_eq!(
        first.report.analysis.contexts.len(),
        second.report.analysis.contexts.len()
    );
    assert_eq!(first.report.analysis.bad, second.report.analysis.bad);
    assert_eq!(
        first.report.analysis.may_abort,
        second.report.analysis.may_abort
    );
}

#[test]
fn branch_selected_callable_implementations_dispatch_each_alternative() {
    let mut builder = ProgramBuilder::new();
    let void_ty = builder.void_type();
    let bool_ty = builder.bool_type();
    let environment_ty = builder
        .types_mut()
        .internal(InternalType::CallableEnvironment);
    let callable = builder
        .types_mut()
        .intern_function_signature(Vec::new(), void_ty);
    let function_ty = builder.types_mut().function(callable);

    let mut closure_bodies = Vec::new();
    for _ in 0..2 {
        let signature = builder.register_signature(
            vec![ParameterContract {
                passing_type: environment_ty,
                permits_vacancy_on_error: false,
            }],
            void_ty,
            BodyKind::Closure,
        );
        let body = {
            let mut closure = builder.body_builder(signature, BodyKind::Closure);
            let body_id = closure.body_id();
            let scope = closure.root_scope();
            let environment = closure.local(
                environment_ty,
                scope,
                LocalRole::Environment,
                BindingMutability::Immutable,
            );
            let return_local = closure.return_local(void_ty, scope);
            closure.block();
            closure.emit_storage_live(environment);
            closure.emit_storage_live(return_local);
            closure.return_();
            closure_bodies.push(body_id);
            closure.finish()
        };
        builder.add_body(body);
    }

    let main_signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    let mut main = builder.body_builder(main_signature, BodyKind::Function);
    let main_id = main.body_id();
    let scope = main.root_scope();
    let return_local = main.return_local(void_ty, scope);
    let callable_local = main.binding(function_ty, scope);
    let callable_place = main.direct_place(callable_local);
    let condition_local = main.binding(bool_ty, scope);
    let condition_place = main.direct_place(condition_local);
    let environment_local = main.temporary(environment_ty, scope);
    let environment_place = main.direct_place(environment_local);
    let result_local = main.temporary(void_ty, scope);
    let result_place = main.direct_place(result_local);

    let entry = main.block();
    let then_block = main.block();
    let else_block = main.block();
    let join_block = main.block();
    let continuation = main.block();
    main.set_current(entry);
    for local in [
        return_local,
        callable_local,
        condition_local,
        environment_local,
        result_local,
    ] {
        main.emit_storage_live(local);
    }
    let truth = main.bool_constant(true);
    main.emit_constant(truth, condition_place);
    main.branch(Operand::Local(condition_local), then_block, else_block);

    main.set_current(then_block);
    main.emit_construct(
        AggregateKind::ClosureEnvironment {
            body: closure_bodies[0],
        },
        Vec::new(),
        callable_place,
    );
    main.goto(join_block);

    main.set_current(else_block);
    main.emit_construct(
        AggregateKind::ClosureEnvironment {
            body: closure_bodies[1],
        },
        Vec::new(),
        callable_place,
    );
    main.goto(join_block);

    main.set_current(join_block);
    main.emit_borrow(
        callable_place,
        some_lang::types::RefMode::Exclusive,
        environment_place,
    );
    main.call(
        CallSiteId::from_u32(0),
        CallTarget::Callable(callable_place),
        vec![CallArgument {
            operand: Operand::Local(environment_local),
            convention: ArgumentConvention::CallableEnvironment,
        }],
        result_place,
        continuation,
    );

    main.set_current(continuation);
    main.return_();
    let main_body = main.finish();
    builder.add_body(main_body);

    let program = builder.finish();
    let mut allocator = RoleAllocator::new();
    let mut prepared = PreparedBodyShapeTable::new();
    for body in &program.bodies {
        prepared.insert(
            prepare_body_shape(body, &program.types, &Definitions::new(), &mut allocator)
                .expect("prepare closure analysis body"),
        );
    }
    let bodies: BTreeMap<BodyId, some_lang::mir::TypedBody> = program
        .bodies
        .iter()
        .map(|body| (body.id, body.clone()))
        .collect();
    let mut types = program.types;
    let analysis = analyze_program(
        main_id,
        &bodies,
        &prepared,
        &mut types,
        &Definitions::new(),
        &AnalysisLimits::default(),
    )
    .expect("two possible implementations dispatch as alternatives");
    assert!(!analysis.bad, "both empty-capture alternatives are safe");
    let callable_contexts = analysis
        .contexts
        .iter()
        .filter(|(_, data)| !data.key().implementations.is_empty())
        .count();
    assert_eq!(
        callable_contexts, 2,
        "each implementation is analyzed in its own context"
    );
}
