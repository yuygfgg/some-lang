//! Per-field precision for direct aggregate values.
//!
//! A direct record, tuple, or enum value has deterministic child slots for its
//! declared fields. Moving one field vacates only that field; the parent stays
//! usable for its siblings, but loses its whole-aggregate `Full` guarantee.

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{check_main, compile_mir_test_source, CompiledProgram};

fn compile(name: &str, text: &str) -> CompiledProgram {
    compile_mir_test_source(name, text)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"))
}

fn accepted(name: &str, text: &str) {
    let program = compile(name, text);
    if let Err(diagnostics) = check_main(program, &AnalysisLimits::default()) {
        panic!("expected `{name}` to check, got {diagnostics:?}");
    }
}

fn rejected(name: &str, text: &str) -> Vec<Diagnostic> {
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

const RECORD: &str = "struct R { a: i64; b: i64; }\n";

#[test]
fn conditional_field_move_then_second_move_is_rejected() {
    let text = format!(
        "{RECORD}\
         fn main() -> void {{\n\
             let @r = R {{ a: 1, b: 2 }};\n\
             let c: bool = true;\n\
             if (c) {{ let a = move r.a; drop a; }}\n\
             let b = move r.b;\n\
             let a2 = move r.a;\n\
         }}\n"
    );
    let diagnostics = rejected("field_precision_conditional.lang", &text);
    let first_move = text.find("move r.a").expect("first move");
    let second_move = text.rfind("move r.a").expect("second move");
    assert!(second_move > first_move);
    assert!(
        diagnostics.iter().any(|diagnostic| {
            let position = diagnostic.primary.start as usize;
            position >= second_move && position <= second_move + "move r.a".len() + 4
        }),
        "expected the rejection to point at the second move, got {diagnostics:?}"
    );
}

#[test]
fn definite_field_double_move_is_rejected() {
    let text = format!(
        "{RECORD}\
         fn main() -> void {{\n\
             let @r = R {{ a: 1, b: 2 }};\n\
             let a = move r.a;\n\
             let a2 = move r.a;\n\
         }}\n"
    );
    rejected("field_precision_double.lang", &text);
}

#[test]
fn distinct_sibling_fields_move_independently() {
    accepted(
        "field_precision_siblings.lang",
        &format!(
            "{RECORD}\
             fn main() -> void {{\n\
                 let @r = R {{ a: 1, b: 2 }};\n\
                 let a = move r.a;\n\
                 let b = move r.b;\n\
             }}\n"
        ),
    );
}

#[test]
fn nested_fields_move_independently() {
    accepted(
        "field_precision_nested.lang",
        "struct Inner { a: i64; b: i64; }\n\
         struct Outer { inner: Inner; }\n\
         fn main() -> void {\n\
             let @r = Outer { inner: Inner { a: 1, b: 2 } };\n\
             let a = move r.inner.a;\n\
             let b = move r.inner.b;\n\
         }\n",
    );
}

#[test]
fn conditional_whole_move_then_field_use_is_rejected() {
    rejected(
        "field_precision_partial_whole.lang",
        &format!(
            "{RECORD}\
             fn main() -> void {{\n\
                 let @r = R {{ a: 1, b: 2 }};\n\
                 let c: bool = true;\n\
                 if (c) {{ let moved = move r; drop moved; }}\n\
                 let a = move r.a;\n\
             }}\n"
        ),
    );
}

#[test]
fn whole_copy_and_move_preserve_every_field() {
    accepted(
        "field_precision_copy.lang",
        &format!(
            "{RECORD}\
             fn main() -> void {{\n\
                 let @r = R {{ a: 1, b: 2 }};\n\
                 let copy = r;\n\
                 let a = move copy.a;\n\
                 let b = move copy.b;\n\
             }}\n"
        ),
    );
    accepted(
        "field_precision_move.lang",
        &format!(
            "{RECORD}\
             fn main() -> void {{\n\
                 let @r = R {{ a: 1, b: 2 }};\n\
                 let moved = move r;\n\
                 let a = move moved.a;\n\
                 let b = move moved.b;\n\
             }}\n"
        ),
    );
}

#[test]
fn field_overwrite_restores_the_field() {
    accepted(
        "field_precision_overwrite.lang",
        &format!(
            "{RECORD}\
             fn main() -> void {{\n\
                 let @r = R {{ a: 1, b: 2 }};\n\
                 let a = move r.a;\n\
                 r.a = 3;\n\
                 let a2 = move r.a;\n\
             }}\n"
        ),
    );
}

#[test]
fn partial_drop_keeps_the_sibling_move() {
    accepted(
        "field_precision_partial_drop.lang",
        &format!(
            "{RECORD}\
             fn main() -> void {{\n\
                 let @r = R {{ a: 1, b: 2 }};\n\
                 drop r.a;\n\
                 let b = move r.b;\n\
             }}\n"
        ),
    );
}

#[test]
fn tuple_fields_move_independently() {
    accepted(
        "field_precision_tuple.lang",
        "fn main() -> void {\n\
             let @pair = (1, 2);\n\
             let a = move pair.0;\n\
             let b = move pair.1;\n\
         }\n",
    );
    rejected(
        "field_precision_tuple_double.lang",
        "fn main() -> void {\n\
             let @pair = (1, 2);\n\
             let a = move pair.0;\n\
             let b = move pair.0;\n\
         }\n",
    );
}

#[test]
fn enum_variant_payload_fields_move_with_match() {
    accepted(
        "field_precision_enum.lang",
        "enum E { Pair(i64, i64), None }\n\
         fn main() -> void {\n\
             let @e = E::Pair(1, 2);\n\
             match (move e) {\n\
                 E::Pair(a, b) => { let x = move a; let y = move b; },\n\
                 E::None => { },\n\
             }\n\
         }\n",
    );
}

#[test]
fn boundary_restore_preserves_returned_fields() {
    accepted(
        "field_precision_boundary.lang",
        "struct R { a: i64; b: i64; }\n\
         fn restore(r: R) -> R {\n\
             let a = move r.a;\n\
             R { a: 7, b: move r.b }\n\
         }\n\
         fn main() -> void {\n\
             let @r = R { a: 1, b: 2 };\n\
             let restored = restore(move r);\n\
             let a = move restored.a;\n\
             let b = move restored.b;\n\
         }\n",
    );
}

#[test]
fn generic_whole_parameter_keeps_the_whole_package() {
    accepted(
        "field_precision_generic.lang",
        "struct R { a: i64; b: i64; }\n\
         fn identity<T>(value: T) -> T { move value }\n\
         fn main() -> void {\n\
             let @r = R { a: 1, b: 2 };\n\
             let moved = identity(move r);\n\
             let a = move moved.a;\n\
             let b = move moved.b;\n\
         }\n",
    );
}
