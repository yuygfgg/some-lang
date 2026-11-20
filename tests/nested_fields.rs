//! Nested field projection typing and lowering.
//!
//! A projection chain must constrain every step against the previous field's
//! type, including when an intermediate type is still being inferred. The
//! lowered MIR must keep one base place with projections in source order.

use some_lang::diagnostic::{Diagnostic, DiagnosticCode, TypeCode};
use some_lang::driver::{compile_source, CompiledProgram};
use some_lang::ids::FieldId;
use some_lang::mir::body::{LocalRole, OperationKind, TypedBody};
use some_lang::mir::place::Projection;

fn compile(text: &str) -> Result<CompiledProgram, Vec<Diagnostic>> {
    compile_source("nested_fields.lang", text)
}

fn compile_ok(text: &str) -> CompiledProgram {
    compile(text).unwrap_or_else(|diagnostics| {
        panic!("expected nested field program to compile: {diagnostics:?}")
    })
}

fn span_text<'a>(text: &'a str, diagnostic: &Diagnostic) -> &'a str {
    &text[diagnostic.primary.start as usize..diagnostic.primary.end as usize]
}

fn main_body(program: &CompiledProgram) -> &TypedBody {
    let main = program.definitions.value("main").expect("main value");
    let body_id = *program
        .body_of
        .get(&main.def_id)
        .expect("main body identity");
    program
        .bodies
        .iter()
        .find(|body| body.id == body_id)
        .expect("typed main body")
}

fn field_id(program: &CompiledProgram, type_name: &str, field_name: &str) -> FieldId {
    let definition = program
        .definitions
        .type_by_name(type_name)
        .unwrap_or_else(|| panic!("missing type {type_name}"));
    definition
        .fields()
        .expect("record fields")
        .iter()
        .find(|field| program.definitions.symbol_name(field.name) == Some(field_name))
        .unwrap_or_else(|| panic!("missing field {type_name}.{field_name}"))
        .id
}

#[test]
fn repro_nested_projection_adopts_usize_comparison_literal() {
    let text = "struct Audit { routed: usize; }\n\
                struct Report { audit: Audit; }\n\
                fn expect(condition: bool) -> void { }\n\
                fn main() -> void {\n\
                    let r = Report { audit: Audit { routed: 3 } };\n\
                    expect(r.audit.routed == 5);\n\
                }\n";
    compile_ok(text);
}

#[test]
fn three_level_nesting_through_unannotated_let() {
    let text = "struct Leaf { value: usize; }\n\
                struct Mid { leaf: Leaf; }\n\
                struct Root { mid: Mid; }\n\
                fn main() -> void {\n\
                    let r = Root { mid: Mid { leaf: Leaf { value: 7 } } };\n\
                    let x = r.mid.leaf.value;\n\
                    let ok = x == 7;\n\
                }\n";
    compile_ok(text);
}

#[test]
fn conditional_initializer_leaves_the_whole_chain_deferred() {
    let text = "struct Audit { routed: usize; }\n\
                struct Report { audit: Audit; }\n\
                fn main() -> void {\n\
                    let r = if (true) {\n\
                        Report { audit: Audit { routed: 3 } }\n\
                    } else {\n\
                        Report { audit: Audit { routed: 4 } }\n\
                    };\n\
                    let x = r.audit.routed;\n\
                }\n";
    compile_ok(text);
}

#[test]
fn generic_pair_of_nested_fields_substitutes_field_types() {
    let text = "struct Nested<T> { value: T; }\n\
                struct Pair<T> { left: T; right: T; }\n\
                fn first<T>(p: Pair<Nested<T>>) -> T { move p.left.value }\n\
                fn main() -> void {\n\
                    let p: Pair<Nested<i64>> = Pair {\n\
                        left: Nested { value: 9 },\n\
                        right: Nested { value: 2 },\n\
                    };\n\
                    let x: i64 = p.left.value;\n\
                    let q: Pair<Nested<bool>> = Pair {\n\
                        left: Nested { value: true },\n\
                        right: Nested { value: false },\n\
                    };\n\
                    let flag: bool = q.left.value;\n\
                    let z: i64 = first(Pair {\n\
                        left: Nested { value: 4 },\n\
                        right: Nested { value: 5 },\n\
                    });\n\
                }\n";
    compile_ok(text);
}

#[test]
fn tuple_and_named_projection_steps_compose_in_both_orders() {
    let text = "struct Node { value: usize; point: (usize, usize); }\n\
                fn main() -> void {\n\
                    let n = Node { value: 1, point: (2, 3) };\n\
                    let named_then_tuple = n.point.0;\n\
                    let t = (Node { value: 4, point: (5, 6) }, 7);\n\
                    let tuple_then_named = t.0.value;\n\
                    let tuple_named_tuple = t.0.point.1;\n\
                }\n";
    compile_ok(text);
}

#[test]
fn nested_record_literal_and_parameter_chains_check() {
    let text = "struct Audit { routed: usize; }\n\
                struct Report { audit: Audit; }\n\
                fn routed(report: Report) -> usize { report.audit.routed }\n\
                fn main() -> void {\n\
                    let r = Report { audit: Audit { routed: 3 } };\n\
                    let direct = r.audit.routed;\n\
                    let via_parameter = routed(Report { audit: Audit { routed: 4 } });\n\
                }\n";
    compile_ok(text);
}

#[test]
fn dereference_and_reference_bindings_combine_with_nested_fields() {
    let text = "struct Audit { routed: usize; }\n\
                struct Report { audit: Audit; }\n\
                fn routed(report: &Report) -> usize { (*report).audit.routed }\n\
                fn main() -> void {\n\
                    let r = Report { audit: Audit { routed: 3 } };\n\
                    let p = &r;\n\
                    let through_ref = (*p).audit.routed;\n\
                    let through_parameter = routed(&r);\n\
                }\n";
    compile_ok(text);
}

#[test]
fn wrong_nested_field_name_is_reported_at_the_field() {
    let text = "struct Audit { routed: usize; }\n\
                struct Report { audit: Audit; }\n\
                fn main() -> void {\n\
                    let r = Report { audit: Audit { routed: 3 } };\n\
                    let x = r.audit.missing;\n\
                }\n";
    let diagnostics = compile(text).expect_err("a missing nested field must be rejected");
    assert!(
        diagnostics
            .iter()
            .all(|diagnostic| !matches!(diagnostic.code, DiagnosticCode::Internal(_))),
        "{diagnostics:?}"
    );
    let field = diagnostics
        .iter()
        .find(|diagnostic| diagnostic.message.contains("missing"))
        .unwrap_or_else(|| panic!("missing field diagnostic: {diagnostics:?}"));
    assert_eq!(span_text(text, field), "missing");
}

#[test]
fn field_name_known_elsewhere_is_rejected_on_the_intermediate_type() {
    let text = "struct Other { nope: usize; }\n\
                struct Audit { routed: usize; }\n\
                struct Report { audit: Audit; }\n\
                fn main() -> void {\n\
                    let r = Report { audit: Audit { routed: 3 } };\n\
                    let x = r.audit.nope;\n\
                }\n";
    let diagnostics = compile(text).expect_err("the field belongs to another record");
    assert!(
        diagnostics
            .iter()
            .all(|diagnostic| !matches!(diagnostic.code, DiagnosticCode::Internal(_))),
        "{diagnostics:?}"
    );
    let field = diagnostics
        .iter()
        .find(|diagnostic| diagnostic.message.contains("has no field named `nope`"))
        .unwrap_or_else(|| panic!("missing field diagnostic: {diagnostics:?}"));
    assert_eq!(span_text(text, field), "nope");
}

#[test]
fn wrong_nested_field_type_is_still_a_precise_type_error() {
    let text = "struct Audit { routed: usize; }\n\
                struct Report { audit: Audit; }\n\
                fn main() -> void {\n\
                    let r = Report { audit: Audit { routed: 3 } };\n\
                    let x: bool = r.audit.routed;\n\
                }\n";
    let diagnostics = compile(text).expect_err("the nested field type must not be bool");
    let mismatches: Vec<_> = diagnostics
        .iter()
        .filter(|diagnostic| matches!(diagnostic.code, DiagnosticCode::Type(TypeCode::Mismatch)))
        .collect();
    assert_eq!(mismatches.len(), 1, "{diagnostics:?}");
    assert!(
        mismatches[0].message.contains("type mismatch"),
        "{diagnostics:?}"
    );
    let span = span_text(text, mismatches[0]);
    assert!(
        span == "r.audit.routed" || span == "bool",
        "unexpected mismatch span {span:?}: {diagnostics:?}"
    );
}

#[test]
fn mir_reads_one_ordered_projection_chain_from_one_base_place() {
    let text = "struct Audit { routed: usize; }\n\
                struct Report { audit: Audit; }\n\
                fn main() -> void {\n\
                    let r = Report { audit: Audit { routed: 3 } };\n\
                    let x = r.audit.routed;\n\
                }\n";
    let program = compile_ok(text);
    let body = main_body(&program);
    let audit = field_id(&program, "Report", "audit");
    let routed = field_id(&program, "Audit", "routed");
    let expected = vec![Projection::Field(audit), Projection::Field(routed)];

    let chains: Vec<_> = body
        .iter_places()
        .filter(|(_, place)| place.projections == expected)
        .collect();
    assert_eq!(
        chains.len(),
        1,
        "one place must carry the full ordered chain"
    );
    let (chain_id, chain) = chains[0];

    let binding = body
        .iter_locals()
        .find(|(_, declaration)| declaration.role == LocalRole::Binding)
        .map(|(local, _)| local)
        .expect("the nested chain base is a let binding");
    assert_eq!(chain.base, binding, "the chain must stay on one base local");

    let reads: Vec<_> = body
        .iter_blocks()
        .flat_map(|(_, block)| block.operations.iter())
        .filter(|operation| match &operation.kind {
            OperationKind::Copy { source, .. } | OperationKind::Move { source, .. } => {
                *source == chain_id
            }
            _ => false,
        })
        .collect();
    assert_eq!(reads.len(), 1, "the chain must be read exactly once");

    let direct_base_reads = body
        .iter_blocks()
        .flat_map(|(_, block)| block.operations.iter())
        .filter(|operation| match &operation.kind {
            OperationKind::Copy { source, .. } | OperationKind::Move { source, .. } => body
                .place(*source)
                .is_some_and(|place| place.base == binding && place.projections.is_empty()),
            _ => false,
        })
        .count();
    assert_eq!(
        direct_base_reads, 0,
        "the base must not be read separately before projecting"
    );
}
