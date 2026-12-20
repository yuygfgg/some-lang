//! Regressions for the second MIR correctness pass.
//!
//! Covers structural Store compatibility (nested `never`, callable variance),
//! reference indexing/slicing without an explicit dereference, signed-zero
//! literal patterns, and the verifier's defense against cascaded source errors.

#[path = "support/program.rs"]
pub mod program;
mod support;

use program::checked as accepts;
use some_lang::diagnostic::Diagnostic;
use some_lang::driver::compile_source;
use some_lang::mir::{BinaryOp, BodyKind, NumericType, Operand, Projection, UnaryOp};
use some_lang::types::{FloatType, IntType, ParameterContract, RefMode};
use support::mir_builder::ProgramBuilder;

fn rejects_without_internal(name: &str, source: &str) -> Vec<Diagnostic> {
    let diagnostics = compile_source(name, source).expect_err("expected a source rejection");
    assert!(
        diagnostics.iter().all(|diagnostic| !matches!(
            diagnostic.code,
            some_lang::diagnostic::DiagnosticCode::Internal(_)
        )),
        "{name}: {diagnostics:?}"
    );
    diagnostics
}

fn has_unreachable(diagnostics: &[Diagnostic]) -> bool {
    diagnostics
        .iter()
        .any(|diagnostic| diagnostic.message.contains("unreachable match arm"))
}

fn function_type(
    builder: &mut ProgramBuilder,
    parameters: Vec<some_lang::ids::TypeId>,
    result: some_lang::ids::TypeId,
) -> some_lang::ids::TypeId {
    let contracts = parameters
        .into_iter()
        .map(|passing_type| ParameterContract {
            passing_type,
            permits_vacancy_on_error: false,
        })
        .collect();
    builder.types_mut().intern_function_shape(contracts, result)
}

fn store_diagnostics(
    build_types: impl FnOnce(&mut ProgramBuilder) -> (some_lang::ids::TypeId, some_lang::ids::TypeId),
) -> Vec<Diagnostic> {
    let mut builder = ProgramBuilder::new();
    let void_ty = builder.void_type();
    let (destination_ty, incoming_ty) = build_types(&mut builder);
    let signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    builder.build_body(signature, BodyKind::Function, |body| {
        let scope = body.root_scope();
        body.return_local(void_ty, scope);
        body.block();
        let destination = body.binding(destination_ty, scope);
        let incoming = body.binding(incoming_ty, scope);
        body.emit_store(destination, Operand::Local(incoming));
        body.return_();
    });
    builder.finish().verify()
}

#[test]
fn nested_never_satisfies_nested_expected_components() {
    let diagnostics = store_diagnostics(|builder| {
        let void = builder.void_type();
        let i64_ty = builder.integer_type(IntType::I64);
        let never = builder.types_mut().never();
        let expected = builder.tuple_type(vec![i64_ty, i64_ty]);
        let actual = builder.tuple_type(vec![never, i64_ty]);
        let _ = void;
        (expected, actual)
    });
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn nested_never_is_accepted_through_nominal_and_reference_components() {
    let diagnostics = store_diagnostics(|builder| {
        let i64_ty = builder.integer_type(IntType::I64);
        let never = builder.types_mut().never();
        let expected = builder.nominal_type(some_lang::ids::TypeDefId::from_u32(7), vec![i64_ty]);
        let actual = builder.nominal_type(some_lang::ids::TypeDefId::from_u32(7), vec![never]);
        (expected, actual)
    });
    assert!(diagnostics.is_empty(), "{diagnostics:?}");

    let diagnostics = store_diagnostics(|builder| {
        let i64_ty = builder.integer_type(IntType::I64);
        let never = builder.types_mut().never();
        let expected = builder.reference_type(RefMode::Shared, i64_ty);
        let actual = builder.reference_type(RefMode::Shared, never);
        (expected, actual)
    });
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn store_callable_parameters_are_contravariant_and_results_covariant() {
    // A callable accepting `i64` may stand in for one whose caller only ever
    // supplies `never`; a callable accepting only `never` may not stand in for
    // one that will be handed an `i64`.
    let diagnostics = store_diagnostics(|builder| {
        let i64_ty = builder.integer_type(IntType::I64);
        let never = builder.types_mut().never();
        let expected = function_type(builder, vec![never], i64_ty);
        let actual = function_type(builder, vec![i64_ty], i64_ty);
        (expected, actual)
    });
    assert!(diagnostics.is_empty(), "{diagnostics:?}");

    let diagnostics = store_diagnostics(|builder| {
        let i64_ty = builder.integer_type(IntType::I64);
        let never = builder.types_mut().never();
        let expected = function_type(builder, vec![i64_ty], i64_ty);
        let actual = function_type(builder, vec![never], i64_ty);
        (expected, actual)
    });
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("Store operand type")),
        "{diagnostics:?}"
    );

    let diagnostics = store_diagnostics(|builder| {
        let i64_ty = builder.integer_type(IntType::I64);
        let never = builder.types_mut().never();
        let expected = function_type(builder, Vec::new(), i64_ty);
        let actual = function_type(builder, Vec::new(), never);
        (expected, actual)
    });
    assert!(diagnostics.is_empty(), "{diagnostics:?}");

    let diagnostics = store_diagnostics(|builder| {
        let i64_ty = builder.integer_type(IntType::I64);
        let never = builder.types_mut().never();
        let expected = function_type(builder, Vec::new(), never);
        let actual = function_type(builder, Vec::new(), i64_ty);
        (expected, actual)
    });
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("Store operand type")),
        "{diagnostics:?}"
    );
}

#[test]
fn nested_never_and_callable_container_stores_verify() {
    accepts(
        "fix2_never_option_widen.lang",
        "import /fmt/raw as out;\n\
         fn make() -> Option<never> { Option::None }\n\
         fn main() -> void {\n\
             let x: Option<i64> = make();\n\
             match (move x) {\n\
                 Option::None => { out::write_i64(0); },\n\
                 Option::Some(v) => { out::write_i64(v); },\n\
             }\n\
             out::write_bytes(\"\\n\");\n\
         }\n",
    );
    accepts(
        "fix2_never_tuple_widen.lang",
        "import /fmt/raw as out;\n\
         fn make() -> (never, i64) { abort() }\n\
         fn main() -> void { let x: (i64, i64) = make(); out::write_i64(x.1); out::write_bytes(\"\\n\"); }\n",
    );
    accepts(
        "fix2_wrap_closure_to_fn.lang",
        "struct Wrap<F> { f: F; }\n\
         fn plain(x: i64) -> i64 { x }\n\
         fn main() -> void {\n\
             let h = Wrap { f: plain };\n\
             let k: Wrap<fn(i64) -> i64> = h;\n\
             drop k;\n\
         }\n",
    );
    accepts(
        "fix2_option_closure_to_fn.lang",
        "fn plain(x: i64) -> i64 { x }\n\
         fn main() -> void {\n\
             let o = Option::Some(plain);\n\
             let p: Option<fn(i64) -> i64> = o;\n\
             drop p;\n\
         }\n",
    );
}

#[test]
fn invalid_store_is_still_rejected() {
    let diagnostics = store_diagnostics(|builder| {
        let i64_ty = builder.integer_type(IntType::I64);
        let bool_ty = builder.bool_type();
        (i64_ty, bool_ty)
    });
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("Store operand type")),
        "{diagnostics:?}"
    );
}

#[test]
fn binary_operations_check_noninteger_constants() {
    let mut builder = ProgramBuilder::new();
    let void = builder.void_type();
    let int = builder.integer_type(IntType::I64);
    let byte = builder.integer_type(IntType::U8);
    let slice = builder.slice_type(byte);
    builder.reference_type(RefMode::Shared, slice);
    let boolean = builder.bool_type();
    let bytes = builder.byte_string_constant(b"text");
    let signature = builder.register_signature(Vec::new(), void, BodyKind::Function);
    builder.build_body(signature, BodyKind::Function, |body| {
        let scope = body.root_scope();
        body.return_local(void, scope);
        body.block();
        let left = body.binding(int, scope);
        let result = body.binding(boolean, scope);
        let destination = body.direct_place(result);
        body.emit_binary(
            BinaryOp::Eq,
            Operand::Local(left),
            Operand::Constant(bytes),
            destination,
        );
        body.return_();
    });
    let issues = builder.finish().verify();
    assert!(
        issues
            .iter()
            .any(|issue| issue.message.contains("comparison operands are not scalar")),
        "{issues:?}"
    );
}

#[test]
fn scalar_operations_require_exact_operand_and_result_types() {
    let mut builder = ProgramBuilder::new();
    let void = builder.void_type();
    let byte = builder.integer_type(IntType::U8);
    let signed = builder.integer_type(IntType::I8);
    let wide = builder.integer_type(IntType::U64);
    let single = builder.float_type(FloatType::F32);
    let double = builder.float_type(FloatType::F64);
    let boolean = builder.bool_type();
    let signature = builder.register_signature(Vec::new(), void, BodyKind::Function);
    builder.build_body(signature, BodyKind::Function, |body| {
        let scope = body.root_scope();
        body.return_local(void, scope);
        let x = Operand::local(body.binding(byte, scope));
        let y = Operand::local(body.binding(signed, scope));
        let z = Operand::local(body.binding(wide, scope));
        let f = Operand::local(body.binding(single, scope));
        let d = Operand::local(body.binding(double, scope));
        let b = Operand::local(body.binding(boolean, scope));
        let result = body.temporary(byte, scope);
        let int_dst = body.direct_place(result);
        let test = body.temporary(boolean, scope);
        let bool_dst = body.direct_place(test);

        let entry = body.block();
        body.emit_binary(BinaryOp::Add, x, y, int_dst);
        body.emit_binary(BinaryOp::Eq, x, z, bool_dst);
        body.emit_binary(BinaryOp::Lt, f, d, bool_dst);
        body.emit_binary(BinaryOp::Eq, x, x, int_dst);
        body.emit_binary(BinaryOp::Sub, x, x, bool_dst);
        body.emit_unary(UnaryOp::Not, x, bool_dst);
        body.emit_unary(UnaryOp::Neg, x, int_dst);
        body.emit_unary(UnaryOp::Plus, x, bool_dst);
        body.emit_convert(b, NumericType::Integer(IntType::U8), int_dst);
        body.emit_convert(y, NumericType::Integer(IntType::I8), int_dst);
        let exit = body.block();
        body.return_();
        body.set_current(entry);
        body.branch(x, exit, exit);
    });
    let program = builder.finish();
    let issues = program.verify();
    let entry = program.bodies[0].block(program.bodies[0].entry).unwrap();
    for op in &entry.operations {
        assert!(
            issues
                .iter()
                .any(|issue| issue.primary == op.source.primary),
            "missing diagnostic for {:?}",
            op.kind
        );
    }
    assert!(issues
        .iter()
        .any(|issue| issue.primary == entry.terminator.source.primary));
}

#[test]
fn raw_index_and_subslice_on_a_reference_are_rejected() {
    let mut builder = ProgramBuilder::new();
    let void_ty = builder.void_type();
    let i64_ty = builder.integer_type(IntType::I64);
    let array_ty = builder.inline_array_type(i64_ty, 3);
    let reference_ty = builder.reference_type(RefMode::Exclusive, array_ty);
    let signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    builder.build_body(signature, BodyKind::Function, |body| {
        let scope = body.root_scope();
        body.return_local(void_ty, scope);
        body.block();
        let base = body.binding(reference_ty, scope);
        let index = body.binding(i64_ty, scope);
        body.place(base, vec![Projection::Index(index)]);
        body.return_();
    });
    let diagnostics = builder.finish().verify();
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("index projection")),
        "{diagnostics:?}"
    );

    let mut builder = ProgramBuilder::new();
    let void_ty = builder.void_type();
    let i64_ty = builder.integer_type(IntType::I64);
    let array_ty = builder.inline_array_type(i64_ty, 3);
    let reference_ty = builder.reference_type(RefMode::Shared, array_ty);
    let signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    builder.build_body(signature, BodyKind::Function, |body| {
        let scope = body.root_scope();
        body.return_local(void_ty, scope);
        body.block();
        let base = body.binding(reference_ty, scope);
        let bound = body.binding(i64_ty, scope);
        body.place(
            base,
            vec![Projection::Subslice {
                start: Some(bound),
                end: None,
            }],
        );
        body.return_();
    });
    let diagnostics = builder.finish().verify();
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("subslice projection")),
        "{diagnostics:?}"
    );
}

#[test]
fn direct_index_and_subslice_on_arrays_still_verify() {
    let mut builder = ProgramBuilder::new();
    let void_ty = builder.void_type();
    let i64_ty = builder.integer_type(IntType::I64);
    let array_ty = builder.inline_array_type(i64_ty, 3);
    let signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    builder.build_body(signature, BodyKind::Function, |body| {
        let scope = body.root_scope();
        body.return_local(void_ty, scope);
        body.block();
        let indexed = body.binding(array_ty, scope);
        let index = body.binding(i64_ty, scope);
        body.place(indexed, vec![Projection::Index(index)]);
        let sliced = body.binding(array_ty, scope);
        let bound = body.binding(i64_ty, scope);
        body.place(
            sliced,
            vec![Projection::Subslice {
                start: Some(bound),
                end: None,
            }],
        );
        body.return_();
    });
    let diagnostics = builder.finish().verify();
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn signed_zero_literal_patterns_are_duplicate_arms() {
    let diagnostics = rejects_without_internal(
        "fix2_signed_zero_float.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let x: f64 = 0.0;\n\
             let n = match (x) { 0.0 => 1, -0.0 => 2, _ => 3 };\n\
             out::write_i64(n);\n\
         }\n",
    );
    assert!(has_unreachable(&diagnostics), "{diagnostics:?}");

    let diagnostics = rejects_without_internal(
        "fix2_signed_zero_int.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let x: i64 = 0;\n\
             let n = match (x) { 0 => 1, -0 => 2, _ => 3 };\n\
             out::write_i64(n);\n\
         }\n",
    );
    assert!(has_unreachable(&diagnostics), "{diagnostics:?}");
}

#[test]
fn value_equivalent_literal_patterns_remain_duplicate_arms() {
    let diagnostics = rejects_without_internal(
        "fix2_hex_decimal_duplicate.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let x: i64 = 255;\n\
             let n = match (x) { 0xff => 1, 255 => 2, _ => 3 };\n\
             out::write_i64(n);\n\
         }\n",
    );
    assert!(has_unreachable(&diagnostics), "{diagnostics:?}");

    let diagnostics = rejects_without_internal(
        "fix2_float_spelling_duplicate.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let x: f64 = 1.0;\n\
             let n = match (x) { 1.0 => 1, 1.00 => 2, _ => 3 };\n\
             out::write_i64(n);\n\
         }\n",
    );
    assert!(has_unreachable(&diagnostics), "{diagnostics:?}");
}

#[test]
fn never_index_lowers_without_invalid_mir() {
    // Lowering turns a diverging index operand into a diverging block, so the
    // verifier never sees a non-integer index. A boolean index is still a
    // source type error.
    compile_source(
        "fix2_never_index.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let a: [i64; 2] = [1, 2];\n\
             out::write_i64(a[abort()]);\n\
         }\n",
    )
    .expect("a never index should be lowered as a diverging path");
    let diagnostics = compile_source(
        "fix2_bool_index.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let a: [i64; 2] = [1, 2];\n\
             out::write_i64(a[true]);\n\
         }\n",
    )
    .expect_err("a boolean index must stay rejected");
    assert!(!diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn source_type_error_does_not_cascade_into_an_internal_defect() {
    let diagnostics = rejects_without_internal(
        "fix2_generic_callable_internal.lang",
        "fn some<T>(x: T) -> Option<T> { Option::Some(x) }\n\
         fn main() -> void {\n\
             let o: Option<fn(i64) -> i64> = some(|x: i64| x + 1);\n\
         }\n",
    );
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("move required")),
        "{diagnostics:?}"
    );
}
