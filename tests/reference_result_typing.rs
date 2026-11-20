//! Regression coverage for reference finalization, `?` typing, vacancy
//! metadata, and generic inference.

use some_lang::diagnostic::{Diagnostic, DiagnosticCode, TypeCode};
use some_lang::driver::{compile_source, CompiledProgram};

fn compile(text: &str) -> Result<CompiledProgram, Vec<Diagnostic>> {
    compile_source("regression_types.lang", text)
}

fn type_diagnostics(diagnostics: &[Diagnostic]) -> Vec<&Diagnostic> {
    diagnostics
        .iter()
        .filter(|diagnostic| matches!(diagnostic.code, DiagnosticCode::Type(_)))
        .collect()
}

fn span_text<'a>(text: &'a str, diagnostic: &Diagnostic) -> &'a str {
    &text[diagnostic.primary.start as usize..diagnostic.primary.end as usize]
}

fn assert_no_unresolved(diagnostics: &[Diagnostic]) {
    assert!(
        !diagnostics.iter().any(|diagnostic| {
            diagnostic.message.contains("unresolved")
                || diagnostic.message.contains("cannot infer")
                || diagnostic.message.contains("finalization")
        }),
        "{diagnostics:?}"
    );
}

const SET_AND_MOVE: &str = "fn set(p: &mut i64, v: i64) -> void { *p = v; }\n\
fn main() -> void {\n\
    let @x: i64 = 1;\n\
    let r = &mut x;\n\
    set(move r, 5);\n\
}\n";

const SET_WITHOUT_MOVE: &str = "fn set(p: &mut i64, v: i64) -> void { *p = v; }\n\
fn main() -> void {\n\
    let @x: i64 = 1;\n\
    let r = &mut x;\n\
    set(r, 5);\n\
}\n";

#[test]
fn exclusive_reference_local_initializer_finalizes_from_its_binding() {
    let program = compile(SET_AND_MOVE).unwrap_or_else(|diagnostics| {
        panic!("expected a finalized exclusive reference program: {diagnostics:?}")
    });
    let main = program
        .definitions
        .values()
        .find(|value| program.definitions.symbol_name(value.name) == Some("main"))
        .expect("main value");
    let body_id = *program.body_of.get(&main.def_id).expect("main body");
    let body = program
        .bodies
        .iter()
        .find(|body| body.id == body_id)
        .expect("typed main body");
    let exclusive_reference = body.iter_locals().any(|(_, declaration)| {
        declaration.role == some_lang::mir::LocalRole::Binding
            && matches!(
                program.types.get(declaration.ty),
                Some(some_lang::types::TypeKind::Reference {
                    mode: some_lang::types::RefMode::Exclusive,
                    ..
                })
            )
    });
    assert!(exclusive_reference, "the let binding must be &mut i64");
}

#[test]
fn missing_move_is_the_only_primary_reference_diagnostic() {
    let diagnostics = compile(SET_WITHOUT_MOVE).expect_err("an implicit exclusive-read must fail");
    assert_no_unresolved(&diagnostics);
    let types = type_diagnostics(&diagnostics);
    assert_eq!(types.len(), 1, "{diagnostics:?}");
    let diagnostic = types[0];
    assert_eq!(diagnostic.message, "move required for noncopyable place");
    assert!(matches!(
        diagnostic.code,
        DiagnosticCode::Type(TypeCode::Mismatch)
    ));
    assert_eq!(span_text(SET_WITHOUT_MOVE, diagnostic), "r");
}

#[test]
fn shared_and_exclusive_reference_forms_and_reference_patterns_type_check() {
    let text = "fn read(r: &i64) -> i64 { *r }\n\
fn set(p: &mut i64, v: i64) -> void { *p = v; }\n\
fn main() -> void {\n\
    let @x: i64 = 1;\n\
    let r = &x;\n\
    let v = read(r);\n\
    let s = r;\n\
    let a = *r;\n\
    let b = *s;\n\
    let @y: i64 = 2;\n\
    let p = &mut y;\n\
    *p = v;\n\
    let q = &mut *p;\n\
    *q = a + b;\n\
    let c = *p;\n\
    set(move p, c);\n\
    let matched = match (&x) { bound => *bound };\n\
}\n";
    compile(text).unwrap_or_else(|diagnostics| {
        panic!("expected reference forms to type check: {diagnostics:?}")
    });
}

#[test]
fn question_mark_accepts_result_operands_and_independent_ok_payloads() {
    let text = "enum E { Bad }\n\
fn get(ok: bool) -> Result<i64, E> {\n\
    if (ok) { Result::Ok(7) } else { Result::Err(E::Bad) }\n\
}\n\
fn use_it(ok: bool) -> Result<bool, E> {\n\
    let value: i64 = get(ok)?;\n\
    Result::Ok(value == 7)\n\
}\n\
fn main() -> void {}\n";
    compile(text).unwrap_or_else(|diagnostics| {
        panic!("expected Result propagation to type check: {diagnostics:?}")
    });
}

#[test]
fn question_mark_on_option_is_a_single_clear_rejection() {
    let text = "fn maybe() -> Option<i64> { Option::Some(1) }\n\
fn use_it() -> Result<i64, i64> {\n\
    let value = maybe()?;\n\
    Result::Ok(value)\n\
}\n\
fn main() -> void {}\n";
    let diagnostics = compile(text).expect_err("Option propagation must be rejected");
    assert_no_unresolved(&diagnostics);
    let types = type_diagnostics(&diagnostics);
    assert_eq!(types.len(), 1, "{diagnostics:?}");
    assert_eq!(types[0].message, "`?` requires a Result operand");
    assert_eq!(span_text(text, types[0]), "maybe()?");
}

#[test]
fn question_mark_outside_a_result_function_is_a_clear_rejection() {
    let text = "fn get(ok: bool) -> Result<i64, i64> {\n\
    if (ok) { Result::Ok(7) } else { Result::Err(3) }\n\
}\n\
fn use_it() -> i64 {\n\
    let value = get(true)?;\n\
    value\n\
}\n\
fn main() -> void {}\n";
    let diagnostics = compile(text).expect_err("`?` outside Result must be rejected");
    assert_no_unresolved(&diagnostics);
    let types = type_diagnostics(&diagnostics);
    assert_eq!(types.len(), 1, "{diagnostics:?}");
    assert_eq!(
        types[0].message,
        "`?` requires the enclosing function to return Result"
    );
    assert_eq!(span_text(text, types[0]), "get(true)?");
}

#[test]
fn question_mark_in_a_generator_is_a_clear_rejection() {
    let text = "gen values() -> i64 {\n\
    let value = Option::Some(1)?;\n\
    yield value;\n\
}\n\
fn main() -> void {}\n";
    let diagnostics = compile(text).expect_err("`?` in a generator must be rejected");
    assert_no_unresolved(&diagnostics);
    let types = type_diagnostics(&diagnostics);
    let diagnostic = types
        .iter()
        .find(|diagnostic| diagnostic.message == "`?` cannot be used in a generator body")
        .unwrap_or_else(|| panic!("missing generator `?` diagnostic: {diagnostics:?}"));
    assert_eq!(span_text(text, diagnostic), "Option::Some(1)?");
}

#[test]
fn mismatched_error_types_report_the_primary_mismatch_without_unresolved_cascades() {
    let text = "fn get(ok: bool) -> Result<i64, i64> {\n\
    if (ok) { Result::Ok(7) } else { Result::Err(3) }\n\
}\n\
fn use_it() -> Result<i64, bool> {\n\
    let value = get(true)?;\n\
    Result::Ok(value)\n\
}\n\
fn main() -> void {}\n";
    let diagnostics = compile(text).expect_err("the propagated error types must agree");
    assert_no_unresolved(&diagnostics);
    let types = type_diagnostics(&diagnostics);
    assert_eq!(types.len(), 1, "{diagnostics:?}");
    assert!(types[0].message.contains("type mismatch"));
    assert_eq!(span_text(text, types[0]), "get(true)?");
}

#[test]
fn question_mark_requires_identical_error_payloads_including_never() {
    for (source, target) in [("i64", "never"), ("never", "i64")] {
        let text = format!("fn get() -> Result<i64, {source}> {{ Result::Ok(1) }} fn f() -> Result<i64, {target}> {{ Result::Ok(get()?) }} fn main() -> void {{}}");
        let errors = compile(&text).unwrap_err();
        assert_eq!(type_diagnostics(&errors).len(), 1, "{errors:?}");
        assert!(errors[0].message.contains("type mismatch"));
    }
}

#[test]
fn vacant_call_metadata_does_not_leave_inference_variables() {
    let text = "fn update(vacant slot: &mut i64) -> Result<void, i64> {\n\
    *slot = 2;\n\
    Result::Ok(())\n\
}\n\
fn main() -> void {\n\
    let @x: i64 = 1;\n\
    let r = &mut x;\n\
    let result = update(vacant move r);\n\
}\n";
    compile(text).unwrap_or_else(|diagnostics| {
        assert_no_unresolved(&diagnostics);
        panic!("expected explicit vacancy forwarding to type check: {diagnostics:?}");
    });
}

#[test]
fn generic_calls_explicit_and_inferred_keep_identity_types() {
    let text = "fn identity<T>(value: T) -> T { move value }\n\
fn main() -> void {\n\
    let x: i64 = 9;\n\
    let explicit: i64 = identity::<i64>(x);\n\
    let inferred: i64 = identity(explicit);\n\
}\n";
    compile(text).unwrap_or_else(|diagnostics| {
        panic!("expected generic identity calls to type check: {diagnostics:?}")
    });
}

#[test]
fn rigid_generic_implicit_copy_is_rejected_at_the_read() {
    let text = "fn duplicate<T>(value: T) -> T {\n\
    let other = value;\n\
    move value\n\
}\n\
fn main() -> void {}\n";
    let diagnostics = compile(text).expect_err("an unconstrained T cannot be copied implicitly");
    assert_no_unresolved(&diagnostics);
    let types = type_diagnostics(&diagnostics);
    assert_eq!(types.len(), 1, "{diagnostics:?}");
    assert!(types[0].message.contains("move required"));
    assert_eq!(span_text(text, types[0]), "value");
}

#[test]
fn conversion_operands_are_independent_of_the_target_type() {
    let text = "fn convert() -> i64 {\n\
    let value: i32 = 42;\n\
    let widened: i64 = value as i64;\n\
    widened\n\
}\n\
fn main() -> void {}\n";
    compile(text).unwrap_or_else(|diagnostics| {
        panic!("expected a widening conversion to type check: {diagnostics:?}")
    });

    let invalid = "fn main() -> void {\n\
    let flag: bool = true;\n\
    let value: i64 = flag as i64;\n\
}\n";
    let diagnostics = compile(invalid).expect_err("a boolean conversion operand must fail");
    let types = type_diagnostics(&diagnostics);
    assert_eq!(types.len(), 1, "{diagnostics:?}");
    assert_eq!(
        types[0].code,
        DiagnosticCode::Type(TypeCode::InvalidConversion)
    );
    assert_eq!(span_text(invalid, types[0]), "flag as i64");
}

#[test]
fn numeric_literal_constraints_still_use_the_contextual_type() {
    compile("fn main() -> void { let x: i8 = 127; }\n")
        .unwrap_or_else(|diagnostics| panic!("127 fits i8: {diagnostics:?}"));

    let text = "fn main() -> void { let x: i8 = 128; }\n";
    let diagnostics = compile(text).expect_err("128 does not fit i8");
    let types = type_diagnostics(&diagnostics);
    assert_eq!(types.len(), 1, "{diagnostics:?}");
    assert!(types[0].message.contains("does not fit"));
    assert_eq!(span_text(text, types[0]), "128");
}
