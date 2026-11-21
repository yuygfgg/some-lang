//! Regression coverage for the second adversarial frontend audit.
//!
//! Every case is a concrete stack-safety, grammar, binding-permission,
//! diagnostic-classification, or error-recovery defect from the audit. The
//! cases use moderate nesting depths so the suite stays fast while still
//! crossing the frontend budget.

use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{Diagnostic, DiagnosticCode, ResourceLimitCode, TypeCode};
use some_lang::driver::{
    check_main, classify_diagnostics, compile_mir_test_source, run_cli, CliOutcome, EXIT_SOURCE_REJECTED,
    EXIT_SUCCESS, EXIT_USAGE_IO_RESOURCE_LIMIT,
};
use some_lang::source::SourceMap;

struct TempSource {
    path: PathBuf,
}

impl TempSource {
    fn new(contents: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let ordinal = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "some-lang-audit2-frontend-{}-{ordinal}.lang",
            std::process::id()
        ));
        std::fs::write(&path, contents).expect("write temporary source");
        Self { path }
    }

    fn display(&self) -> String {
        self.path.to_string_lossy().into_owned()
    }
}

impl Drop for TempSource {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

fn check_cli(contents: &str) -> (CliOutcome, SourceMap) {
    let source = TempSource::new(contents);
    let path = source.display();
    let mut sources = SourceMap::new();
    let outcome = run_cli(["check".to_owned(), path].into_iter(), &mut sources);
    (outcome, sources)
}

fn diagnostics(name: &str, source: &str) -> Vec<Diagnostic> {
    match compile_mir_test_source(name, source) {
        Err(diagnostics) => diagnostics,
        Ok(program) => match check_main(program, &AnalysisLimits::default()) {
            Ok(_) => panic!("expected `{name}` to be rejected"),
            Err(diagnostics) => diagnostics,
        },
    }
}

fn accepts(name: &str, source: &str) {
    let program = compile_mir_test_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"));
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"));
}

fn rejects(name: &str, source: &str) -> Vec<Diagnostic> {
    let diagnostics = diagnostics(name, source);
    assert!(
        diagnostics
            .iter()
            .all(|diagnostic| !matches!(diagnostic.code, DiagnosticCode::Internal(_))),
        "source rejection leaked an internal diagnostic: {diagnostics:?}"
    );
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Type(_) | DiagnosticCode::Syntax(_)
        )),
        "expected a source diagnostic for `{name}`, got {diagnostics:?}"
    );
    diagnostics
}

fn assert_resource_limit(name: &str, source: &str) {
    let diagnostics = diagnostics(name, source);
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation)
        )),
        "expected `{name}` to report R001, got {diagnostics:?}"
    );
    assert!(
        diagnostics
            .iter()
            .all(|diagnostic| !matches!(diagnostic.code, DiagnosticCode::Internal(_))),
        "resource limitation leaked an internal diagnostic: {diagnostics:?}"
    );
    assert_eq!(
        classify_diagnostics(&diagnostics),
        EXIT_USAGE_IO_RESOURCE_LIMIT
    );
}

fn chain(prefix: &str, unit: &str, count: usize, suffix: &str) -> String {
    let mut source = String::from(prefix);
    for _ in 0..count {
        source.push_str(unit);
    }
    source.push_str(suffix);
    source
}

#[test]
fn deep_else_if_and_flat_chains_report_r001_without_stack_overflow() {
    let mut else_if = String::from("fn main() -> void { if (false) { ");
    for _ in 0..700 {
        else_if.push_str("} else if (false) { ");
    }
    else_if.push_str("} }");
    assert_resource_limit("deep_else_if.lang", &else_if);

    for (name, unit) in [("deep_sum.lang", " + 0"), ("deep_and.lang", " && true")] {
        let source = chain("fn main() -> void { let x = 0", unit, 700, "; }");
        assert_resource_limit(name, &source);
    }

    let source = chain("fn main() -> void { let x = 0", "[0]", 700, "; }");
    assert_resource_limit("deep_index.lang", &source);
}

#[test]
fn flat_chains_accept_the_operator_limit_and_reject_the_next_operator() {
    for operator in [" as i64", " + 1"] {
        let source = |n| chain("fn main() -> void { let x = 0", operator, n, "; }");
        accepts("chain_at_limit.lang", &source(256));
        assert_resource_limit("chain_over_limit.lang", &source(257));
    }
}

#[test]
fn tuple_index_syntax_and_overflow_have_distinct_diagnostics() {
    for (index, diagnostic) in [
        ("4294967296", "maximum of 4294967295"),
        ("0xff", "decimal integer"),
    ] {
        let source = format!("fn main() -> void {{ let p = (1, 2); let x = p.{index}; }}");
        let errors = rejects("tuple_index.lang", &source);
        assert!(
            errors
                .iter()
                .any(|error| error.message.contains(diagnostic)),
            "{errors:?}"
        );
    }
}

#[test]
fn sixty_four_nested_parentheses_are_safely_accepted() {
    let depth = 64;
    let source = format!(
        "fn main() -> void {{ let x: i64 = {}1{}; print_i64(x); }}\n",
        "(".repeat(depth),
        ")".repeat(depth)
    );
    let (outcome, sources) = check_cli(&source);
    assert_eq!(outcome.code, EXIT_SUCCESS, "{}", outcome.render(&sources));
}

#[test]
fn deeply_nested_parser_inputs_exit_two_without_aborting() {
    let source = format!(
        "fn main() -> void {{ let x: i64 = {}1{}; }}\n",
        "(".repeat(300),
        ")".repeat(300)
    );
    let (outcome, sources) = check_cli(&source);
    assert_eq!(outcome.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
    assert!(outcome.diagnostics.iter().any(|diagnostic| matches!(
        diagnostic.code,
        DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation)
    )));
    assert!(!outcome.render(&sources).contains("overflowed its stack"));
}

#[test]
fn closure_trailing_comma_and_bare_block_semicolon_are_accepted() {
    accepts(
        "closure_trailing_comma.lang",
        "fn main() -> void { let f = |a: i64,| a + 1; print_i64(f(1)); }",
    );
    accepts(
        "bare_block_semicolon.lang",
        "fn main() -> void { { print(\"a\"); }; print(\"b\"); }",
    );
    accepts(
        "control_flow_semicolon.lang",
        "fn main() -> void { if (true) { } ; while (false) { } ; }",
    );
}

#[test]
fn wildcard_declarations_are_conservative_and_at_underscore_is_not_a_binding() {
    accepts("wildcard_init.lang", "fn main() -> void { let _ = 1; }");
    accepts("at_wildcard_init.lang", "fn main() -> void { let @_ = 1; }");
    rejects("wildcard_vacant.lang", "fn main() -> void { let _; }");
    rejects(
        "wildcard_typed_vacant.lang",
        "fn main() -> void { let _: i64; }",
    );
    let diagnostics = rejects(
        "at_wildcard_read.lang",
        "fn main() -> void { let @_ = 1; let y = _; }",
    );
    assert!(diagnostics.iter().any(|diagnostic| {
        matches!(diagnostic.code, DiagnosticCode::Type(TypeCode::UnknownName))
    }));
}

#[test]
fn move_and_drop_of_non_places_are_source_type_errors() {
    for (name, source, message) in [
        (
            "move_nonplace.lang",
            "fn main() -> void { move 1; }",
            "move requires a place",
        ),
        (
            "drop_nonplace.lang",
            "fn main() -> void { drop 1; }",
            "drop requires a place",
        ),
        (
            "drop_call.lang",
            "fn value() -> i64 { 1 } fn main() -> void { drop value(); }",
            "drop requires a place",
        ),
    ] {
        let diagnostics = rejects(name, source);
        assert!(diagnostics.iter().any(|diagnostic| {
            matches!(diagnostic.code, DiagnosticCode::Type(TypeCode::Mismatch))
                && diagnostic.message.contains(message)
        }));
        assert_eq!(classify_diagnostics(&diagnostics), EXIT_SOURCE_REJECTED);
    }
}

#[test]
fn immutable_owned_bindings_reject_projected_writes_borrows_and_push() {
    let cases = [
        (
            "field_write.lang",
            "struct P { a: i64; } fn main() -> void { let p = P { a: 1 }; p.a = 2; }",
        ),
        (
            "index_write.lang",
            "fn main() -> void { let a: [i64; 2] = [1, 2]; a[0] = 3; }",
        ),
        (
            "box_write.lang",
            "fn main() -> void { let b: Box<i64> = boxed(1); *b = 2; }",
        ),
        (
            "exclusive_field_borrow.lang",
            "struct P { a: i64; } fn main() -> void { let p = P { a: 1 }; let r = &mut p.a; *r = 2; }",
        ),
        (
            "array_push.lang",
            "fn main() -> void { let a: Array<i64> = [1]; push(&mut a, 2); }",
        ),
        (
            "match_mut.lang",
            "fn main() -> void { let o = Option::Some(1); match (&mut o) { Option::Some(x) => { *x = 2; }, Option::None => {}, } }",
        ),
        (
            "match_tuple_mut.lang",
            "fn main() -> void { let t = (1, 2); match (&mut t) { (a, b) => { *a = 3; } } }",
        ),
        (
            "mutating_closure.lang",
            "fn main() -> void { let f = || with (count = 0) { count += 1; count }; print_i64(f()); }",
        ),
    ];
    for (name, source) in cases {
        let diagnostics = rejects(name, source);
        assert!(diagnostics
            .iter()
            .any(|diagnostic| { diagnostic.message.contains("immutable binding") }));
    }
}

#[test]
fn immutable_annotated_uninitialized_bindings_are_rejected() {
    rejects(
        "immutable_vacant.lang",
        "fn main() -> void { let x: i64; x = 3; }",
    );
    rejects(
        "immutable_vacant_struct.lang",
        "struct P { a: i64; } fn main() -> void { let p: P; p = P { a: 1 }; }",
    );
    accepts(
        "mutable_vacant.lang",
        "fn main() -> void { let @x: i64; x = 3; print_i64(x); }",
    );
}

#[test]
fn unknown_constructor_and_record_types_are_source_unknown_names() {
    for (name, source) in [
        (
            "unknown_constructor.lang",
            "fn main() -> void { let value = Nope::Some(1); }",
        ),
        (
            "unknown_record.lang",
            "fn main() -> void { let value = Nope { a: 1 }; }",
        ),
    ] {
        let diagnostics = rejects(name, source);
        assert!(diagnostics.iter().any(|diagnostic| {
            matches!(diagnostic.code, DiagnosticCode::Type(TypeCode::UnknownName))
        }));
        assert_eq!(classify_diagnostics(&diagnostics), EXIT_SOURCE_REJECTED);
    }
}

#[test]
fn unknown_globals_and_qualified_paths_do_not_emit_internal_cascades() {
    for (name, source) in [
        ("drop_missing.lang", "fn main() -> void { drop missing; }"),
        (
            "drop_projection_missing.lang",
            "fn main() -> void { let x = missing; drop x.field; }",
        ),
        (
            "qualified_missing.lang",
            "fn main() -> void { let x = missing::value; }",
        ),
        (
            "unknown_field_base.lang",
            "fn main() -> void { let x = missing; x[0] = 1; }",
        ),
    ] {
        let diagnostics = diagnostics(name, source);
        assert!(diagnostics
            .iter()
            .any(|diagnostic| { matches!(diagnostic.code, DiagnosticCode::Type(_)) }));
        assert!(
            diagnostics
                .iter()
                .all(|diagnostic| !matches!(diagnostic.code, DiagnosticCode::Internal(_))),
            "`{name}` emitted an internal cascade: {diagnostics:?}"
        );
    }
}

#[test]
fn user_diagnostics_do_not_expose_internal_type_identifiers() {
    let diagnostics = diagnostics(
        "diagnostic_ids.lang",
        "fn main() -> void { let x: i8 = 1; let y: i16 = 2; let z = x + y; }",
    );
    let rendered = format!("{diagnostics:?}");
    assert!(!rendered.contains("TypeId("), "{rendered}");
    assert!(!rendered.contains("TypeVarId("), "{rendered}");
    assert!(
        rendered.contains("i8") && rendered.contains("i16"),
        "{rendered}"
    );
}

#[test]
fn wildcard_parameters_consume_arguments_without_declaring_names() {
    accepts("wildcard_parameters.lang", "fn f(_: i64, _: i64) -> i64 { 3 } fn main() -> void { let g = |_: i64, _: i64| 4; print_i64(f(1, 2) + g(1, 2)); }");
    let errors = rejects(
        "wildcard_parameter_read.lang",
        "fn f(_: i64) -> i64 { _ } fn main() -> void {}",
    );
    assert!(errors
        .iter()
        .any(|d| d.code == DiagnosticCode::Type(TypeCode::UnknownName)));
    for source in [
        "fn _() -> void {} fn main() -> void {}",
        "struct S { _: i64; } fn main() -> void {}",
        "fn f<_>() -> void {} fn main() -> void {}",
    ] {
        rejects("wildcard_name.lang", source);
    }
}

#[test]
fn chained_numeric_tuple_fields_parse_without_spaces() {
    accepts(
        "tuple_fields.lang",
        "fn main() -> void { let p = ((1, 2), (3, 4)); print_i64(p.0.1); }",
    );
}

#[test]
fn block_results_resolve_shadowed_reference_bindings_in_the_inner_scope() {
    for value in [
        "{ let p = &x; p }",
        "if (true) { let p = &x; p } else { &x }",
        "match (true) { true => { let p = &x; p }, false => &x, }",
    ] {
        accepts(
            "shadowed_reference.lang",
            &format!(
                "fn main() -> void {{ let x = 7; let p = 0; let q = {value}; print_i64(*q); }}"
            ),
        );
    }
}

#[test]
fn inferred_string_literal_bindings_support_shared_reborrows() {
    accepts(
        "reborrow_text.lang",
        r#"fn main() -> void { let a = "abc"; print(&*a); }"#,
    );
}

#[test]
fn specializing_a_local_closure_value_reports_an_arity_error() {
    let errors = rejects(
        "closure_type_arguments.lang",
        "fn main() -> void { let f = |x: i64| x; let g = f::<i64>; }",
    );
    assert!(errors
        .iter()
        .any(|d| d.code == DiagnosticCode::Type(TypeCode::ArityMismatch)));
}

#[test]
fn unit_variants_omit_parentheses_in_declarations_constructors_and_patterns() {
    for source in [
        "enum E { A() } fn main() -> void {}",
        "enum E { A } fn main() -> void { let x = E::A(); }",
        "enum E { A } fn main() -> void { match (E::A) { E::A() => {}, } }",
    ] {
        rejects("parenthesized_unit_variant.lang", source);
    }
}

#[test]
fn record_names_require_a_type_and_variant_values_cannot_be_places() {
    for (source, code) in [
        (
            "fn main() -> void { let Missing = 1; let x = Missing { f: 1 }; }",
            TypeCode::UnknownName,
        ),
        (
            "enum E { A } fn main() -> void { drop E::A; }",
            TypeCode::Mismatch,
        ),
        (
            "enum E { A } fn main() -> void { drop E::Missing; }",
            TypeCode::UnknownName,
        ),
    ] {
        let errors = rejects("constructor_path.lang", source);
        assert!(
            errors.iter().any(|d| d.code == DiagnosticCode::Type(code)),
            "{errors:?}"
        );
    }
}

#[test]
fn signed_literal_diagnostics_span_the_sign_and_digits_without_trailing_trivia() {
    for literal in ["128", "-129"] {
        let source = format!("fn main() -> void {{ let x: i8 = {literal} /* comment */ ; }}");
        let errors = rejects("literal_span.lang", &source);
        let error = errors
            .iter()
            .find(|d| d.message.contains("does not fit"))
            .unwrap();
        assert_eq!(
            &source[error.primary.start as usize..error.primary.end as usize],
            literal
        );
    }
}

#[test]
fn generic_lists_require_arguments_and_local_callables_reject_type_arguments() {
    for source in [
        "fn f<>() -> void {} fn main() -> void {}",
        "fn f<T>(x: T) -> T { move x } fn main() -> void { let x = f::<>(1); }",
        "fn main() -> void { let f = |x: i64| x; let y = f::<i64>(1); }",
    ] {
        rejects("generic_arguments.lang", source);
    }
}
