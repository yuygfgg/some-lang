//! Audit coverage for runtime/prelude/driver special-case fixes.
//!
//! These tests intentionally use name-to-identity helpers from
//! `tests/support/prelude.rs`; no prelude ordinal or literal `TypeDefId` is a
//! semantic dispatch input.

mod support;

use std::collections::BTreeMap;

use some_lang::analysis::context::ContextTable;
use some_lang::analysis::context::WaiterTable;
use some_lang::analysis::prepare::PreparedBodyShapeTable;
use some_lang::analysis::solver::ProgramAnalysis;
use some_lang::diagnostic::{DiagnosticCode, InternalCode};
use some_lang::driver::{
    analyze_main, build_runtime_program, compile_mir_test_source, execute_checked, run_cli, AnalysisReport,
    CheckedProgram, CompiledProgram, EXIT_SOURCE_REJECTED,
};
use some_lang::ids::{BodyId, CallSiteId, ContextId, TypeId};
use some_lang::mir::{BodyKind, CallTarget};
use some_lang::runtime::{
    AggregateShape, ExecutionLimits, ExecutionOutcome, IntrinsicKind, LayoutError, Machine,
    RuntimeErrorKind, RuntimeLayouts, RuntimeProgram,
};
use some_lang::types::{IntType, TypeKind};

use support::mir_builder::ProgramBuilder;
use support::prelude::{intrinsic_id, intrinsic_registry, prelude_field_id, prelude_type_id};

fn compile(name: &str, text: &str) -> CompiledProgram {
    compile_mir_test_source(name, text).unwrap_or_else(|diagnostics| {
        panic!("expected a compiled program, got {diagnostics:?}");
    })
}

fn main_body(program: &CompiledProgram) -> BodyId {
    let definition = program.definitions.value("main").expect("main").def_id;
    *program.body_of.get(&definition).expect("main body")
}

fn empty_definitions() -> CompiledProgram {
    compile("audit_runtime_fixes_empty.lang", "fn main() -> void {}\n")
}

#[test]
fn an_empty_runtime_registry_never_falls_back_to_prelude_ordinals() {
    let program = compile(
        "audit_registry_strict.lang",
        "fn main() -> void { print(\"must not print\"); }\n",
    );
    let main = main_body(&program);
    let mut runtime = build_runtime_program(&program);
    assert!(!runtime.intrinsics().is_empty());
    runtime.set_intrinsics(BTreeMap::new());
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    match machine.execute(main) {
        ExecutionOutcome::Unsupported {
            feature: some_lang::runtime::UnsupportedFeature::Intrinsic,
            output,
            ..
        } => assert!(output.is_empty()),
        other => panic!("expected strict registry Unsupported, got {other:?}"),
    }
}

#[test]
fn driver_prelude_carries_exact_collected_type_and_field_identities() {
    let program = empty_definitions();
    let ids = program
        .definitions
        .prelude_type_ids()
        .expect("prelude identities");
    let runtime = build_runtime_program(&program);
    let prelude = runtime.prelude();

    assert_eq!(prelude.option_definition, Some(ids.option));
    assert_eq!(prelude.result_definition, Some(ids.result));

    let row_layout = prelude.row_layout.expect("RowLayout metadata");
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

    assert_eq!(prelude_type_id(&program.definitions, "Option"), ids.option);
    assert_eq!(prelude_type_id(&program.definitions, "Result"), ids.result);

    let u8 = prelude.u8_type.expect("u8 identity");
    assert!(matches!(
        runtime.types.get(u8),
        Some(TypeKind::Integer(IntType::U8))
    ));
}

#[test]
fn an_invalid_prelude_u8_identity_is_a_structured_layout_error() {
    let program = compile(
        "audit_u8_validation.lang",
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
fn matrix_from_values_with_no_arguments_is_not_an_unsupported_feature() {
    let empty = empty_definitions();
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
        other => panic!("expected a malformed-call runtime error, got {other:?}"),
    }
}

#[test]
fn component_types_reports_inline_array_length_overflow() {
    let shape = AggregateShape::InlineArray {
        element: TypeId::from_u32(6),
        length: u64::MAX,
    };
    assert_eq!(shape.component_types(), Err(LayoutError::Overflow));

    let tuple = AggregateShape::Tuple {
        element_types: vec![TypeId::from_u32(6), TypeId::from_u32(7)],
    };
    assert_eq!(
        tuple.component_types(),
        Ok(vec![TypeId::from_u32(6), TypeId::from_u32(7)])
    );
}

#[test]
fn a_missing_checked_root_is_a_structured_runtime_error() {
    let program = empty_definitions();
    let analysis = ProgramAnalysis {
        contexts: ContextTable::new(),
        waiters: WaiterTable::new(),
        roots: Vec::new(),
        processed_items: 0,
        bad: false,
        may_abort: false,
    };
    let checked = CheckedProgram {
        program,
        report: AnalysisReport {
            root: ContextId::from_u32(0),
            analysis,
            bodies_prepared: PreparedBodyShapeTable::new(),
        },
    };
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::RuntimeError { error, .. } => {
            assert_eq!(error.kind, RuntimeErrorKind::InvalidIdentity);
        }
        other => panic!("expected a structured missing-root error, got {other:?}"),
    }
}

#[test]
fn source_recovery_does_not_hide_a_structured_unsupported_diagnostic() {
    let diagnostics = compile_mir_test_source(
        "audit_recovery.lang",
        "fn main() -> void {\n\
             let x: i64 = 1;\n\
             let closure = |x: i64| with (x = 2) x;\n\
         }\n",
    )
    .expect_err("the capture/parameter collision must be rejected");
    assert!(diagnostics
        .iter()
        .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::Type(_))));
    assert!(diagnostics.iter().any(|diagnostic| matches!(
        diagnostic.code,
        DiagnosticCode::Internal(InternalCode::NotImplemented)
    )));
}

#[test]
fn dump_analysis_compile_failures_are_labelled() {
    let path =
        std::env::temp_dir().join(format!("some-lang-audit-dump-{}.lang", std::process::id()));
    std::fs::write(&path, "fn main() -> void { let x = ; }\n").expect("write source");
    let mut sources = some_lang::source::SourceMap::new();
    let outcome = run_cli(
        [
            "dump".to_owned(),
            "analysis".to_owned(),
            path.to_string_lossy().into_owned(),
        ]
        .into_iter(),
        &mut sources,
    );
    let _ = std::fs::remove_file(&path);
    assert_eq!(outcome.code, EXIT_SOURCE_REJECTED);
    assert_eq!(outcome.output, b"analysis rejected\n");
    assert!(!String::from_utf8_lossy(&outcome.output).contains("some-lang dump analysis"));
}

#[test]
fn analysis_rejects_matrix_relation_failures_before_execution() {
    let program = compile(
        "audit_relation_rejection.lang",
        "fn main() -> void {\n\
             let @left: Matrix<i64> = matrix_from_values(1, 1, [1]);\n\
             let @right: Matrix<i64> = matrix_from_values(1, 1, [2]);\n\
             let @a: RowView<i64> = matrix_rows(&mut left);\n\
             let b: RowView<i64> = matrix_rows(&mut right);\n\
             append_rows(&mut a, move b);\n\
         }\n",
    );
    let diagnostics = analyze_main(&program, &Default::default())
        .expect_err("append_rows across source instances must be rejected");
    assert!(diagnostics.iter().any(|diagnostic| matches!(
        diagnostic.code,
        DiagnosticCode::Capability(some_lang::diagnostic::CapabilityCode::MissingPermission)
    )));
}

#[test]
fn registered_intrinsic_helpers_are_name_based_and_deterministic() {
    let first = empty_definitions();
    let second = empty_definitions();
    assert_eq!(
        intrinsic_id(&first.definitions, "test_emit"),
        intrinsic_id(&second.definitions, "test_emit")
    );
    assert_eq!(
        intrinsic_id(&first.definitions, "test_emit"),
        intrinsic_id(&first.definitions, "test_emit")
    );
    let registry = intrinsic_registry(&first.definitions, &["test_emit", "abort"]);
    assert_eq!(registry.len(), 2);
    assert!(registry.values().any(|kind| *kind == IntrinsicKind::TestEmit));
    assert!(registry
        .values()
        .any(|kind| *kind == IntrinsicKind::Abort));
}
