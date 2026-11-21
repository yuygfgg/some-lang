//! Heterogeneous callable families.
//!
//! These regressions cover implementation-fact transport through aggregates,
//! constant and dynamic element selection, multi-implementation dispatch, and
//! per-element capture consumption.

mod support;

use std::collections::BTreeMap;

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::analysis::prepare::prepare_body_shape_with_constants;
use some_lang::analysis::{
    analyze_program, AnalysisFailure, PreparedBodyShapeTable, ProgramAnalysis, RoleAllocator,
};
use some_lang::driver::{check_main, compile_mir_test_source, CheckedProgram};
use some_lang::ids::{BodyId, CallSiteId};
use some_lang::mir::{
    AggregateKind, ArgumentConvention, BindingMutability, BodyKind, CallArgument, CallTarget,
    LocalRole, Operand, Projection,
};
use some_lang::types::definitions::Definitions;
use some_lang::types::{InternalType, ParameterContract};
use support::mir_builder::{BodyBuilder, ProgramBuilder, TestProgram};

fn checked_source(name: &str, text: &str) -> CheckedProgram {
    let program = compile_mir_test_source(name, text)
        .unwrap_or_else(|diagnostics| panic!("expected source to compile, got {diagnostics:?}"));
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected source to check, got {diagnostics:?}"))
}

fn analyze(program: TestProgram, entry: BodyId) -> Result<ProgramAnalysis, AnalysisFailure> {
    let definitions = Definitions::new();
    let mut allocator = RoleAllocator::new();
    let mut prepared = PreparedBodyShapeTable::new();
    for body in &program.bodies {
        prepared.insert(
            prepare_body_shape_with_constants(
                body,
                &program.types,
                &definitions,
                Some(&program.constants),
                &mut allocator,
            )
            .expect("prepare callable-family body"),
        );
    }
    let bodies: BTreeMap<BodyId, some_lang::mir::TypedBody> = program
        .bodies
        .iter()
        .map(|body| (body.id, body.clone()))
        .collect();
    let mut types = program.types;
    analyze_program(
        entry,
        &bodies,
        &prepared,
        &mut types,
        &definitions,
        &AnalysisLimits::default(),
    )
}

fn callable_signature(
    builder: &mut ProgramBuilder,
    void_ty: some_lang::ids::TypeId,
) -> some_lang::ids::TypeId {
    let callable = builder
        .types_mut()
        .intern_function_signature(Vec::new(), void_ty);
    builder.types_mut().function(callable)
}

/// Build a zero-argument closure body. `access` selects one capture field,
/// `consume` moves it (otherwise it is copied).
fn closure_body(
    builder: &mut ProgramBuilder,
    environment_ty: some_lang::ids::TypeId,
    i64_ty: some_lang::ids::TypeId,
    access: Option<u32>,
    consume: bool,
) -> BodyId {
    let void_ty = builder.void_type();
    let signature = builder.register_signature(
        vec![ParameterContract {
            passing_type: environment_ty,
            permits_vacancy_on_error: false,
        }],
        void_ty,
        BodyKind::Closure,
    );
    builder.build_body(signature, BodyKind::Closure, |body| {
        let scope = body.root_scope();
        let environment = body.local(
            environment_ty,
            scope,
            LocalRole::Environment,
            BindingMutability::Immutable,
        );
        let return_local = body.return_local(void_ty, scope);
        let temp = body.temporary(i64_ty, scope);
        let temp_place = body.direct_place(temp);
        body.block();
        body.emit_storage_live(environment);
        body.emit_storage_live(return_local);
        body.emit_storage_live(temp);
        if let Some(index) = access {
            let capture = body.place(
                environment,
                vec![Projection::Dereference, Projection::TupleField(index)],
            );
            if consume {
                body.emit_move(capture, temp_place);
            } else {
                body.emit_copy(capture, temp_place);
            }
        }
        body.return_();
    })
}

#[derive(Copy, Clone)]
enum Selection {
    Constant(u64),
    Dynamic,
}

fn emit_callable_call(
    body: &mut BodyBuilder<'_>,
    callable_place: some_lang::ids::PlaceId,
    environment_ty: some_lang::ids::TypeId,
    void_ty: some_lang::ids::TypeId,
    scope: some_lang::ids::ScopeId,
    site: u32,
    continuation: some_lang::ids::BlockId,
) -> some_lang::ids::PlaceId {
    let environment = body.temporary(environment_ty, scope);
    let environment_place = body.direct_place(environment);
    let result = body.temporary(void_ty, scope);
    let result_place = body.direct_place(result);
    body.emit_storage_live(environment);
    body.emit_storage_live(result);
    body.emit_borrow(
        callable_place,
        some_lang::types::RefMode::Exclusive,
        environment_place,
    );
    body.call(
        CallSiteId::from_u32(site),
        CallTarget::Callable(callable_place),
        vec![CallArgument {
            operand: Operand::Local(environment),
            convention: ArgumentConvention::CallableEnvironment,
        }],
        result_place,
        continuation,
    );
    result_place
}

/// An inline array of two heterogeneous closures selected by the given kinds.
fn array_family_program(selections: &[Selection], consume: bool) -> (TestProgram, BodyId) {
    let mut builder = ProgramBuilder::new();
    let void_ty = builder.void_type();
    let i64_ty = builder.integer_type(some_lang::types::IntType::I64);
    let environment_ty = builder
        .types_mut()
        .internal(InternalType::CallableEnvironment);
    let callable_ty = callable_signature(&mut builder, void_ty);
    let array_ty = builder.inline_array_type(callable_ty, 2);

    let first = closure_body(&mut builder, environment_ty, i64_ty, Some(0), consume);
    let second = closure_body(&mut builder, environment_ty, i64_ty, Some(1), consume);

    let main_signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    let mut main = builder.body_builder(main_signature, BodyKind::Function);
    let main_id = main.body_id();
    let scope = main.root_scope();
    let return_local = main.return_local(void_ty, scope);
    let first_local = main.binding(callable_ty, scope);
    let first_place = main.direct_place(first_local);
    let second_local = main.binding(callable_ty, scope);
    let second_place = main.direct_place(second_local);
    let array_local = main.binding(array_ty, scope);
    let array_place = main.direct_place(array_local);

    let zero = main.int_constant(i64_ty, 1);
    let one = main.int_constant(i64_ty, 2);
    let two = main.int_constant(i64_ty, 3);

    let entry = main.block();
    for local in [return_local, first_local, second_local, array_local] {
        main.emit_storage_live(local);
    }
    main.emit_construct(
        AggregateKind::ClosureEnvironment { body: first },
        vec![Operand::constant(zero)],
        first_place,
    );
    main.emit_construct(
        AggregateKind::ClosureEnvironment { body: second },
        vec![Operand::constant(one), Operand::constant(two)],
        second_place,
    );
    main.emit_construct(
        AggregateKind::InlineArray {
            element: callable_ty,
            length: 2,
        },
        vec![Operand::Local(first_local), Operand::Local(second_local)],
        array_place,
    );

    let mut continuations = Vec::new();
    for _ in selections {
        continuations.push(main.block());
    }
    let final_block = main.block();
    main.set_current(entry);

    for (index, selection) in selections.iter().enumerate() {
        let element = match *selection {
            Selection::Constant(value) => {
                let index_local = main.temporary(i64_ty, scope);
                let index_place = main.direct_place(index_local);
                main.emit_storage_live(index_local);
                let constant = main.int_constant(i64_ty, value.into());
                main.emit_constant(constant, index_place);
                main.place(array_local, vec![Projection::Index(index_local)])
            }
            Selection::Dynamic => {
                let index_local = main.temporary(i64_ty, scope);
                main.emit_storage_live(index_local);
                main.place(array_local, vec![Projection::Index(index_local)])
            }
        };
        let continuation = continuations.get(index + 1).copied().unwrap_or(final_block);
        emit_callable_call(
            &mut main,
            element,
            environment_ty,
            void_ty,
            scope,
            index as u32,
            continuation,
        );
        main.set_current(continuation);
    }
    main.return_();
    let main_body = main.finish();
    builder.add_body(main_body);
    (builder.finish(), main_id)
}

#[test]
fn constant_index_selects_only_the_selected_implementation() {
    let (program, entry) =
        array_family_program(&[Selection::Constant(0), Selection::Constant(1)], false);
    let analysis = analyze(program, entry).expect("heterogeneous constant-index family dispatches");
    assert!(!analysis.bad, "constant-index selections are safe");
    let callable_contexts = analysis
        .contexts
        .iter()
        .filter(|(_, data)| !data.key().implementations.is_empty())
        .count();
    assert_eq!(callable_contexts, 2, "each element dispatches its own body");
}

#[test]
fn dynamic_index_joins_all_family_implementations() {
    let (program, entry) = array_family_program(&[Selection::Dynamic], false);
    let analysis =
        analyze(program, entry).expect("dynamic family selection dispatches alternatives");
    assert!(!analysis.bad);
    let callable_contexts = analysis
        .contexts
        .iter()
        .filter(|(_, data)| !data.key().implementations.is_empty())
        .count();
    assert_eq!(
        callable_contexts, 2,
        "a dynamic selection analyzes every possible member"
    );
}

#[test]
fn dynamic_index_result_is_deterministic() {
    let (first_program, first_entry) =
        array_family_program(&[Selection::Dynamic, Selection::Constant(0)], false);
    let second = array_family_program(&[Selection::Dynamic, Selection::Constant(0)], false);
    let first = analyze(first_program, first_entry).expect("first dynamic analysis");
    let second = analyze(second.0, second.1).expect("second dynamic analysis");
    assert_eq!(first.processed_items, second.processed_items);
    assert_eq!(first.contexts.len(), second.contexts.len());
    assert_eq!(first.bad, second.bad);
    assert_eq!(first.may_abort, second.may_abort);
}

#[test]
fn consumed_capture_does_not_vacate_a_sibling_element() {
    // Element 0 consumes capture field 0; element 1 uses a distinct field 1.
    let (program, entry) =
        array_family_program(&[Selection::Constant(0), Selection::Constant(1)], true);
    let analysis = analyze(program, entry).expect("distinct captures transport independently");
    assert!(
        !analysis.bad,
        "consuming one element capture must not reject a sibling element"
    );
}

#[test]
fn consumed_capture_rejects_a_second_call_to_the_same_element() {
    let (program, entry) =
        array_family_program(&[Selection::Constant(0), Selection::Constant(0)], true);
    let analysis = analyze(program, entry).expect("analysis completes with a Bad caller");
    assert!(
        analysis.bad,
        "the second call through element 0 must be rejected"
    );
}

#[test]
fn record_field_callable_survives_record_moves() {
    let source = "struct Wrap {\n\
                      f: fn(i64) -> i64;\n\
                  }\n\
                  fn take(@w: Wrap) -> i64 { w.f(3) }\n\
                  fn main() -> void {\n\
                      let a: i64 = 1;\n\
                      let f: fn(i64) -> i64 = |x: i64| x + a;\n\
                      let w: Wrap = Wrap { f: move f };\n\
                      let v: Wrap = move w;\n\
                      let x: i64 = v.f(2);\n\
                      let y: i64 = take(move v);\n\
                  }\n";
    checked_source("callable_family_record.lang", source);
}

#[test]
fn callable_parameter_uses_separate_contexts_per_implementation() {
    let source = "fn apply(@f: fn(i64) -> i64, x: i64) -> i64 { f(x) }\n\
                  fn main() -> void {\n\
                      let a: i64 = 1;\n\
                      let f: fn(i64) -> i64 = |x: i64| x + a;\n\
                      let first: i64 = apply(move f, 3);\n\
                      let b: i64 = 2;\n\
                      let g: fn(i64) -> i64 = |x: i64| x + b;\n\
                      let second: i64 = apply(move g, 4);\n\
                  }\n";
    let checked = checked_source("callable_family_parameter.lang", source);
    let callable_contexts = checked
        .report
        .analysis
        .contexts
        .iter()
        .filter(|(_, data)| !data.key().implementations.is_empty())
        .count();
    assert_eq!(
        callable_contexts, 2,
        "different callable implementations use distinct context keys"
    );
}

#[test]
fn unknown_callable_is_structured_unsupported_not_bad() {
    let mut builder = ProgramBuilder::new();
    let void_ty = builder.void_type();
    let environment_ty = builder
        .types_mut()
        .internal(InternalType::CallableEnvironment);
    let callable_ty = callable_signature(&mut builder, void_ty);
    let signature = builder.register_signature(
        vec![ParameterContract {
            passing_type: callable_ty,
            permits_vacancy_on_error: false,
        }],
        void_ty,
        BodyKind::Function,
    );
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let main_id = body.body_id();
    let scope = body.root_scope();
    let parameter = body.local(
        callable_ty,
        scope,
        LocalRole::Parameter,
        BindingMutability::Mutable,
    );
    let parameter_place = body.direct_place(parameter);
    let return_local = body.return_local(void_ty, scope);
    let environment = body.temporary(environment_ty, scope);
    let environment_place = body.direct_place(environment);
    let result = body.temporary(void_ty, scope);
    let result_place = body.direct_place(result);
    let entry = body.block();
    let continuation = body.block();
    body.set_current(entry);
    for local in [parameter, return_local, environment, result] {
        body.emit_storage_live(local);
    }
    body.emit_borrow(
        parameter_place,
        some_lang::types::RefMode::Exclusive,
        environment_place,
    );
    body.call(
        CallSiteId::from_u32(0),
        CallTarget::Callable(parameter_place),
        vec![CallArgument {
            operand: Operand::Local(environment),
            convention: ArgumentConvention::CallableEnvironment,
        }],
        result_place,
        continuation,
    );
    body.set_current(continuation);
    body.return_();
    let main_body = body.finish();
    builder.add_body(main_body);

    let failure = analyze(builder.finish(), main_id)
        .expect_err("a callable value with no implementation is genuinely unknown");
    assert!(
        matches!(failure, AnalysisFailure::Unsupported(_)),
        "{failure:?}"
    );
}
