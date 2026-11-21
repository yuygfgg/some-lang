//! Audit coverage for runtime/prelude registry and identity fixes.
//!
//! The tests deliberately resolve every prelude identity by name through
//! `tests/support/prelude.rs`; no ordinal or literal prelude identity is used
//! as a semantic dispatch input.

mod support;

use std::collections::BTreeMap;

use some_lang::driver::{build_runtime_program, compile_mir_test_source, CompiledProgram};
use some_lang::ids::{BodyId, CallSiteId, TypeId};
use some_lang::mir::{BodyKind, CallTarget};
use some_lang::runtime::{
    AggregateShape, ExecutionLimits, ExecutionOutcome, IntrinsicKind, LayoutError, Machine,
    RowLayoutValue, RuntimeErrorKind, RuntimeLayouts, RuntimePrelude, RuntimeProgram,
};
use some_lang::types::prelude::Prelude;
use some_lang::types::{IntType, TypeInterner, TypeKind};

use support::mir_builder::ProgramBuilder;
use support::prelude::{
    intrinsic_id, intrinsic_registry, prelude_field_id, prelude_type_id, prelude_variant_id,
};

fn compile(name: &str, text: &str) -> CompiledProgram {
    compile_mir_test_source(name, text).unwrap_or_else(|diagnostics| {
        panic!("expected a compiled program, got {diagnostics:?}");
    })
}

fn main_body(program: &CompiledProgram) -> BodyId {
    let definition = program.definitions.value("main").expect("main").def_id;
    *program.body_of.get(&definition).expect("main body")
}

fn empty_program() -> CompiledProgram {
    compile("audit_registry_fixes_empty.lang", "fn main() -> void {}\n")
}

#[test]
fn interface_declarations_are_private_to_the_compiler() {
    use some_lang::frontend::parse_source;
    use some_lang::ids::FileId;

    for source in ["struct Foreign<T>;", "fn foreign<T>(value: T) -> T;"] {
        let parsed = parse_source(FileId::from_u32(0), source);
        assert!(
            parsed.has_errors(),
            "accepted a bodyless source declaration: {source}"
        );
    }
}

#[test]
fn an_empty_runtime_registry_has_no_ordinal_fallback() {
    let print = |program: &CompiledProgram| intrinsic_id(&program.definitions, "test_emit");

    let first = empty_program();
    let second = empty_program();
    assert_eq!(print(&first), print(&second));

    let print = print(&first);
    let array = intrinsic_id(&first.definitions, "array");
    let mut runtime = build_runtime_program(&first);
    runtime.set_intrinsics(BTreeMap::new());
    assert_eq!(runtime.intrinsic_kind(print), None);
    assert_eq!(runtime.intrinsic_kind(array), None);
    assert!(runtime.intrinsics().is_empty());
}

#[test]
fn missing_intrinsic_definitions_are_not_classified_by_allocation_order() {
    let mut types = TypeInterner::new();
    let mut prelude = Prelude::for_mir_tests(&mut types);
    let removed = ["push", "remove", "clear", "unbox"]
        .iter()
        .map(|name| {
            prelude
                .intrinsic_by_name(name)
                .unwrap_or_else(|| panic!("missing intrinsic `{name}`"))
                .id
        })
        .collect::<Vec<_>>();
    prelude
        .intrinsics
        .retain(|intrinsic| !removed.contains(&intrinsic.id));

    for id in removed {
        let kind = IntrinsicKind::from_definitions(&prelude.intrinsics, id);
        assert_eq!(
            kind,
            IntrinsicKind::Other,
            "a missing definition must not inherit a kind from allocation order"
        );
        assert!(
            !kind.invalidates_saved_destination(),
            "a missing definition must not trigger Push/Remove/Clear/Unbox behavior"
        );
    }
}

#[test]
fn name_to_id_helpers_build_the_explicit_registry() {
    let program = empty_program();
    let print = intrinsic_id(&program.definitions, "test_emit");
    let print_i64 = intrinsic_id(&program.definitions, "abort");

    let registry = intrinsic_registry(&program.definitions, &["test_emit", "abort"]);
    assert_eq!(registry.len(), 2);
    assert_eq!(registry.get(&print), Some(&IntrinsicKind::TestEmit));
    assert_eq!(registry.get(&print_i64), Some(&IntrinsicKind::Abort));

    let runtime = build_runtime_program(&program);
    assert_eq!(runtime.intrinsic_kind(print), Some(IntrinsicKind::TestEmit));
    assert_eq!(
        runtime.intrinsic_kind(print_i64),
        Some(IntrinsicKind::Abort)
    );
}

#[test]
fn prelude_identities_come_from_collected_definitions() {
    let program = empty_program();
    let ids = program
        .definitions
        .prelude_type_ids()
        .expect("collected prelude identities");
    let runtime = build_runtime_program(&program);
    let prelude = runtime.prelude();

    assert_eq!(prelude.option_definition, Some(ids.option));
    assert_eq!(prelude.result_definition, Some(ids.result));
    assert_eq!(prelude_type_id(&program.definitions, "Option"), ids.option);
    assert_eq!(prelude_type_id(&program.definitions, "Result"), ids.result);

    let row_layout = prelude.row_layout.expect("exact RowLayout identity");
    assert_eq!(row_layout.definition, ids.row_layout);
    assert_eq!(
        row_layout.first,
        prelude_field_id(&program.definitions, "RowLayout", "first")
    );
    assert_eq!(
        row_layout.count,
        prelude_field_id(&program.definitions, "RowLayout", "count")
    );
    assert_eq!(
        row_layout.step,
        prelude_field_id(&program.definitions, "RowLayout", "step")
    );

    let option = prelude.option.expect("exact Option variants");
    assert_eq!(
        Some(option.some_variant),
        Some(prelude_variant_id(&program.definitions, "Option", "Some"))
    );
    assert_eq!(
        Some(option.none_variant),
        Some(prelude_variant_id(&program.definitions, "Option", "None"))
    );

    let result = prelude.result.expect("exact Result variants");
    assert_eq!(
        Some(result.ok_variant),
        Some(prelude_variant_id(&program.definitions, "Result", "Ok"))
    );
    assert_eq!(
        Some(result.err_variant),
        Some(prelude_variant_id(&program.definitions, "Result", "Err"))
    );

    let u8 = prelude.u8_type.expect("exact u8 identity");
    assert!(matches!(
        runtime.types.get(u8),
        Some(TypeKind::Integer(IntType::U8))
    ));
}

#[test]
fn a_missing_u8_identity_is_not_recovered_by_scanning() {
    let program = compile(
        "audit_registry_fixes_missing_u8.lang",
        "fn main() -> void { print(\"x\"); }\n",
    );
    let main = main_body(&program);
    let mut runtime = build_runtime_program(&program);
    let mut prelude = runtime.prelude();
    prelude.u8_type = None;
    runtime.set_prelude(prelude);

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    match machine.execute(main) {
        ExecutionOutcome::RuntimeError { error, .. } => {
            assert_eq!(error.kind, RuntimeErrorKind::InvalidLayout);
        }
        other => panic!("expected a structured missing-u8 error, got {other:?}"),
    }
}

#[test]
fn a_mismatched_u8_identity_is_rejected_before_use() {
    let program = compile(
        "audit_registry_fixes_bad_u8.lang",
        "fn main() -> void { print(\"x\"); }\n",
    );
    let main = main_body(&program);
    let mut runtime = build_runtime_program(&program);
    let mut prelude = runtime.prelude();
    prelude.u8_type = Some(TypeId::from_u32(0));
    runtime.set_prelude(prelude);

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    match machine.execute(main) {
        ExecutionOutcome::RuntimeError { error, .. } => {
            assert_eq!(error.kind, RuntimeErrorKind::InvalidLayout);
        }
        other => panic!("expected a structured u8 layout error, got {other:?}"),
    }
}

#[test]
fn prelude_identity_errors_are_not_debug_only() {
    let program = compile(
        "audit_registry_fixes_release_stable.lang",
        "fn main() -> void { print(\"x\"); }\n",
    );
    let main = main_body(&program);
    for _ in 0..2 {
        let mut runtime = build_runtime_program(&program);
        let mut prelude = runtime.prelude();
        prelude.u8_type = None;
        runtime.set_prelude(prelude);
        let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
        match machine.execute(main) {
            ExecutionOutcome::RuntimeError { error, .. } => {
                assert_eq!(error.kind, RuntimeErrorKind::InvalidLayout);
            }
            other => panic!("expected a stable structured error, got {other:?}"),
        }
    }
}

#[test]
fn matrix_from_values_requires_all_three_arguments() {
    let empty = empty_program();
    let matrix = intrinsic_id(&empty.definitions, "matrix_from_values");
    let mut builder = ProgramBuilder::new();
    let void_ty = builder.void_type();
    let signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    let body_id = {
        let mut body = builder.body_builder(signature, BodyKind::Function);
        let scope = body.root_scope();
        let _return_local = body.return_local(void_ty, scope);
        let destination = body.temporary(void_ty, scope);
        let destination = body.direct_place(destination);
        let call_block = body.block();
        let continuation = body.block();
        body.set_current(call_block);
        body.call(
            CallSiteId::from_u32(0),
            CallTarget::Intrinsic(matrix),
            Vec::new(),
            destination,
            continuation,
        );
        body.set_current(continuation);
        body.return_();
        let finished = body.finish();
        let id = finished.id;
        builder.add_body(finished);
        id
    };
    let program = builder.finish();
    let runtime = RuntimeProgram::new(
        program.signatures,
        program.constants,
        program.types,
        RuntimeLayouts::new(),
        program.bodies,
    )
    .with_intrinsics(intrinsic_registry(
        &empty.definitions,
        &["matrix_from_values"],
    ));
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    match machine.execute(body_id) {
        ExecutionOutcome::RuntimeError { error, .. } => {
            assert_eq!(error.kind, RuntimeErrorKind::TypeMismatch);
        }
        other => panic!("expected a malformed-call error, got {other:?}"),
    }
}

#[test]
fn matrix_domains_use_allocated_origins_not_a_fabricated_zero() {
    let program = compile(
        "audit_registry_fixes_domains.lang",
        "fn main() -> void {\n\
             let a: Matrix<i64> = matrix_from_values(1, 1, [1]);\n\
             drop a;\n\
             let b: Matrix<i64> = matrix_from_values(1, 1, [2]);\n\
             drop b;\n\
         }\n",
    );
    let main = main_body(&program);
    let runtime = build_runtime_program(&program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let mut origins = std::collections::BTreeSet::new();
    let outcome = machine.execute_with_boundary(main, |machine| {
        origins.extend(machine.domains().iter().map(|(_, domain)| domain.origin));
    });
    assert!(matches!(outcome, ExecutionOutcome::Returned { .. }));
    assert_eq!(origins.len(), 2, "each matrix needs its own origin");
    assert!(machine.domains().iter().next().is_none());
}

#[test]
fn capacity_overflow_is_reported_not_truncated() {
    assert_eq!(
        AggregateShape::InlineArray {
            element: TypeId::from_u32(1),
            length: u64::MAX,
        }
        .component_types(),
        Err(LayoutError::Overflow)
    );

    let layout = RowLayoutValue::Stride {
        first: 0,
        count: u64::MAX,
        step: u64::MAX,
    };
    assert_eq!(layout.indices(), Err(LayoutError::Overflow));

    let tuple = AggregateShape::Tuple {
        element_types: vec![TypeId::from_u32(1), TypeId::from_u32(2)],
    };
    assert_eq!(
        tuple.component_types(),
        Ok(vec![TypeId::from_u32(1), TypeId::from_u32(2)])
    );
}

#[test]
fn missing_result_metadata_is_a_structured_unsupported_outcome() {
    let program = compile(
        "audit_registry_fixes_missing_result.lang",
        "fn main() -> void { let _ = parse_i64(\"1\"); }\n",
    );
    let main = main_body(&program);
    let mut runtime = build_runtime_program(&program);
    let existing = runtime.prelude();
    runtime.set_prelude(RuntimePrelude {
        parse_i64: existing.parse_i64,
        u8_type: existing.u8_type,
        ..RuntimePrelude::default()
    });
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    match machine.execute(main) {
        ExecutionOutcome::Unsupported { .. } => {}
        other => panic!("expected structured missing Result metadata, got {other:?}"),
    }
}
