#[path = "support/program.rs"]
pub mod program;

use program::{compile, run as accepts};
use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{Diagnostic, DiagnosticCode};
use some_lang::driver::{check_main, compile_source, execute_checked};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

fn aborts(name: &str, source: &str) {
    let program = compile(name, source);
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"));
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Aborted { .. } => {}
        other => panic!("expected `{name}` to abort, got {other:?}"),
    }
}

fn runs(name: &str, source: &str, expected: &[u8]) {
    let program = compile(name, source);
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"));
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => assert_eq!(output, expected),
        other => panic!("expected `{name}` to return, got {other:?}"),
    }
}

fn diagnostics(name: &str, source: &str) -> Vec<Diagnostic> {
    match compile_source(name, source) {
        Err(diagnostics) => diagnostics,
        Ok(program) => match check_main(program, &AnalysisLimits::default()) {
            Ok(_) => panic!("expected `{name}` to be rejected"),
            Err(diagnostics) => diagnostics,
        },
    }
}

fn rejects(name: &str, source: &str) {
    let diagnostics = diagnostics(name, source);
    assert!(
        diagnostics
            .iter()
            .all(|diagnostic| !matches!(diagnostic.code, DiagnosticCode::Internal(_))),
        "source rejection leaked an internal diagnostic: {diagnostics:?}"
    );
}

#[test]
fn immutable_bindings_reject_owned_mutation_and_exclusive_borrows() {
    let cases = [
        "fn main() -> void { struct P { a: i64; } let p = P { a: 1 }; p.a = 2; }",
        "fn main() -> void { let a: [i64; 2] = [1, 2]; a[0] = 3; }",
        "fn main() -> void { let b: Box<i64> = boxed(1); *b = 2; }",
        "fn main() -> void { struct P { a: i64; } let p = P { a: 1 }; let r = &mut p.a; *r = 2; }",
        "fn main() -> void { struct P { a: i64; } let p = P { a: 1 }; p = P { a: 2 }; }",
        "fn main() -> void { let a: Array<i64> = [1]; push(&mut a, 2); }",
        "fn main() -> void { let o = Option::Some(1); match (&mut o) { Option::Some(x) => { *x = 2; }, Option::None => {}, } }",
        "fn main() -> void { let t = (1, 2); match (&mut t) { (a, b) => { *a = 3; } } }",
        "import /fmt/raw as out; fn main() -> void { let next = || with (count = 0) { count += 1; count }; out::write_i64(next()); }",
        "fn f(p: P) -> void { p.a = 2; } struct P { a: i64; } fn main() -> void { }",
    ];
    for (index, source) in cases.iter().enumerate() {
        rejects(&format!("immutable_{index}.lang"), source);
    }
}

#[test]
fn immutable_bindings_still_allow_reference_writes() {
    accepts(
        "reference_write.lang",
        "import /fmt/raw as out; fn main() -> void { let @x: i64 = 1; let r: &mut i64 = &mut x; *r = 2; drop r; out::write_i64(x); }",
    );
}

#[test]
fn immutable_uninitialized_bindings_are_rejected() {
    rejects(
        "immutable_vacant.lang",
        "fn main() -> void { let x: i64; x = 3; }",
    );
    rejects(
        "immutable_vacant_ref.lang",
        "fn main() -> void { let r: &i64; }",
    );
    accepts(
        "mutable_vacant.lang",
        "import /fmt/raw as out; fn main() -> void { let @x: i64; x = 3; out::write_i64(x); }",
    );
    rejects("wildcard_vacant.lang", "fn main() -> void { let _; }");
    rejects(
        "wildcard_typed_vacant.lang",
        "fn main() -> void { let _: i64; }",
    );
    accepts("at_wildcard.lang", "fn main() -> void { let @_ = 1; }");
}

#[test]
fn move_and_drop_require_places() {
    let move_diagnostics = diagnostics("move_nonplace.lang", "fn main() -> void { move 1; }");
    assert!(move_diagnostics
        .iter()
        .any(|diagnostic| diagnostic.message.contains("move requires a place")));
    let drop_diagnostics = diagnostics("drop_nonplace.lang", "fn main() -> void { drop 1; }");
    assert!(drop_diagnostics
        .iter()
        .any(|diagnostic| diagnostic.message.contains("drop requires a place")));
    for diagnostics in [move_diagnostics, drop_diagnostics] {
        assert!(diagnostics
            .iter()
            .all(|diagnostic| !matches!(diagnostic.code, DiagnosticCode::Internal(_))));
    }
}

#[test]
fn unknown_constructors_are_source_errors() {
    let diagnostics = diagnostics(
        "unknown_ctor.lang",
        "fn main() -> void { let value = Nope::Some(1); }",
    );
    assert!(diagnostics.iter().any(|diagnostic| {
        matches!(
            diagnostic.code,
            DiagnosticCode::Type(some_lang::diagnostic::TypeCode::UnknownName)
        )
    }));
    assert!(diagnostics
        .iter()
        .all(|diagnostic| !matches!(diagnostic.code, DiagnosticCode::Internal(_))));
}

#[test]
fn user_diagnostics_do_not_expose_internal_type_ids() {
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
    let frame = compile_source(
        "frame.lang",
        "gen g() -> i64 { yield 1; } fn main() -> void { let x: i64 = g(); }",
    )
    .unwrap_err();
    let message = &frame[0].message;
    assert!(
        message.contains("generator") && message.contains("i64"),
        "{message}"
    );
    assert!(!message.contains("Id("), "{message}");
}

#[test]
fn sequence_ranges_only_support_borrowing() {
    for operation in ["drop (a[..]);", "move a[0..0];", "a[..1] = a[..];"] {
        let source = format!("fn main() -> void {{ let @a: [i64; 1] = [2]; {operation} }}");
        let errors = compile_source("slice_place.lang", &source).unwrap_err();
        assert!(
            errors
                .iter()
                .all(|d| matches!(d.code, DiagnosticCode::Type(_))),
            "{errors:?}"
        );
    }
    for operation in ["drop *view;", "move *view;", "*view = *view;"] {
        let source = format!(
            "fn main() -> void {{ let @a: [i64; 1] = [2]; let view = &mut a[..]; {operation} }}"
        );
        let errors = compile_source("slice_reference.lang", &source).unwrap_err();
        assert!(
            errors.iter().any(|d| d.message.contains("slice place")),
            "{errors:?}"
        );
    }
}

#[test]
fn owned_capture_projections_require_a_mutable_callable() {
    for (setup, update) in [
        ("let a: [i64; 1] = [1];", "a[0] += 1;"),
        ("let a = R { x: 1 };", "a.x = 3;"),
    ] {
        let source = format!("struct R {{ x: i64; }} fn main() -> void {{ {setup} let f = || {{ {update} }}; f(); }}");
        assert!(diagnostics("capture.lang", &source)
            .iter()
            .any(|d| d.message.contains("mutating closure")));
        accepts("mutable.lang", &source.replace("let f", "let @f"));
    }
}

#[test]
fn nested_block_tails_preserve_box_and_reference_types() {
    runs("nested.lang", "import /fmt/raw as out; fn main() -> void { let x = 4; let r = { { &x } }; let b = { { boxed(7) } }; out::write_i64(*r + *b); }", b"11");
}

#[test]
fn match_passes_callable_context_to_each_arm() {
    runs("match_callable.lang", "import /fmt/raw as out; fn main() -> void { let f: fn(i64) -> i64 = match (true) { true => |x| x + 1, false => abort() }; out::write_i64(f(3)); }", b"4");
}

#[test]
fn parenthesized_signed_minimum_fits_at_each_width() {
    runs("minimum.lang", "import /fmt/raw as out; fn main() -> void { let a: i8 = -((128)); let b: i64 = -(9223372036854775808); out::write_i64(a as i64); out::write_i64(b); }", b"-128-9223372036854775808");
}

#[test]
fn diverging_destructuring_still_declares_its_components() {
    aborts(
        "divergent_let.lang",
        "import /fmt/raw as out; fn main() -> void { let (a, b): (i64, i64) = (1, abort()); out::write_i64(a + b); }",
    );
}

#[test]
fn unresolved_place_roots_report_one_name_error() {
    for stmt in [
        "drop missing;",
        "missing = 1;",
        "*missing = 1;",
        "let r = &mut missing;",
    ] {
        let errors = diagnostics("name.lang", &format!("fn main() -> void {{ {stmt} }}"));
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert!(errors[0].message.contains("unresolved name"));
    }
    for expr in ["R::A::B", "R::A::B()"] {
        let errors = diagnostics(
            "path.lang",
            &format!("struct R {{ x: i64; }} fn main() -> void {{ let x = {expr}; }}"),
        );
        assert!(errors
            .iter()
            .all(|d| matches!(d.code, DiagnosticCode::Type(_))));
    }
}

#[test]
fn never_is_bottom_at_value_sinks() {
    aborts(
        "never_option.lang",
        "fn main() -> void { let value: Option<i64> = Option::Some(abort()); }",
    );
    aborts(
        "never_if.lang",
        "import /fmt/raw as out; fn main() -> void { if (abort()) { out::write_bytes(\"x\"); } }",
    );
    accepts(
        "never_yield.lang",
        "gen values() -> i64 { yield abort(); } fn main() -> void { }",
    );
    accepts(
        "never_closure.lang",
        "fn main() -> void { let f: fn() -> i64 = || abort(); }",
    );
    aborts(
        "never_last_call.lang",
        "fn take(a: i64, b: i64) -> void { } fn main() -> void { take(1, abort()); }",
    );
    aborts(
        "never_last_array.lang",
        "fn main() -> void { let values: Array<i64> = [1, abort()]; }",
    );
    aborts(
        "never_last_record.lang",
        "struct S { a: i64; b: i64; } fn main() -> void { let s = S { a: 1, b: abort() }; }",
    );
    accepts(
        "never_function_value.lang",
        "fn stop() -> never { abort() } fn main() -> void { let f: fn() -> i64 = stop; }",
    );
}

#[test]
fn dereferences_of_reference_rvalues_are_accepted() {
    accepts(
        "deref_borrow_rvalue.lang",
        "import /fmt/raw as out; fn main() -> void { let x = 1; out::write_i64(*(&x)); }",
    );
    accepts(
        "deref_box_rvalue.lang",
        "import /fmt/raw as out; fn main() -> void { out::write_i64(*boxed(3)); }",
    );
    runs(
        "deref_call_rvalue.lang",
        "import /fmt/raw as out; fn idr(r: &i64) -> &i64 { r } fn main() -> void { let x = 7; out::write_i64(*idr(&x)); }",
        b"7",
    );
}

#[test]
fn unit_variants_work_inside_aggregates() {
    runs(
        "unit_variant_array.lang",
        "import /fmt/raw as out; import /unwrap; fn main() -> void { let values: Array<Option<i64>> = [Option::None, Option::Some(1)]; out::write_i64(values[1].unwrap_or(0)); }",
        b"1",
    );
    runs(
        "unit_variant_struct.lang",
        "import /fmt/raw as out; import /unwrap; struct S { value: Option<i64>; } fn main() -> void { let s = S { value: Option::None }; out::write_i64(s.value.unwrap_or(9)); }",
        b"9",
    );
    runs(
        "unit_variant_tuple.lang",
        "import /fmt/raw as out; enum E { A, B(i64) } fn main() -> void { let pair = (E::A, E::B(3)); match (pair.0) { E::A => { out::write_i64(1); }, E::B(x) => { out::write_i64(x); }, } }",
        b"1",
    );
}

#[test]
fn string_literal_index_slice_and_iteration_have_loans() {
    runs(
        "string_index.lang",
        "import /fmt/raw as out; fn main() -> void { let s: &[u8] = \"abc\"; out::write_i64(s[0] as i64); }",
        b"97",
    );
    runs(
        "string_slice.lang",
        "import /fmt/raw as out; fn main() -> void { let s: &[u8] = \"abcd\"; let v = &s[1..3]; out::write_i64(v[0] as i64); }",
        b"98",
    );
    runs(
        "string_for.lang",
        "import /fmt/raw as out; fn main() -> void { for (b in \"abc\") { out::write_i64(*b as i64); } }",
        b"979899",
    );
    runs(
        "string_return.lang",
        "import /fmt/raw as out; fn text() -> &[u8] { \"abc\" } fn main() -> void { out::write_bytes(text()); }",
        b"abc",
    );
}

#[test]
fn derived_reference_returns_carry_parameter_loans() {
    runs(
        "field_reference_return.lang",
        "import /fmt/raw as out; struct P { a: i64; } fn get(p: &P) -> &i64 { &(*p).a } fn main() -> void { let p = P { a: 5 }; let r = get(&p); out::write_i64(*r); }",
        b"5",
    );
}

#[test]
fn mutable_match_binds_disjoint_components() {
    runs(
        "mut_match_tuple.lang",
        "import /fmt/raw as out; fn main() -> void { let @t = (1, 2); match (&mut t) { (a, b) => { out::write_i64(*a); out::write_i64(*b); } } }",
        b"12",
    );
    runs(
        "mut_match_record.lang",
        "import /fmt/raw as out; struct R { a: i64; b: i64; } fn main() -> void { let @r = R { a: 1, b: 2 }; match (&mut r) { R { a, b } => { *a = 5; *b = 6; } } out::write_i64(r.a + r.b); }",
        b"11",
    );
}

#[test]
fn overlapping_tuple_match_arms_are_accepted() {
    runs(
        "overlap_tuple.lang",
        "import /fmt/raw as out; fn f(x: (bool, bool)) -> i64 { match (x) { (false, false) => 0, (_, false) => 1, (false, _) => 2, (true, true) => 3 } } fn main() -> void { out::write_i64(f((true, false))); }",
        b"1",
    );
}

#[test]
fn callable_payload_expected_types_flow_into_closures() {
    runs(
        "option_closure.lang",
        "import /fmt/raw as out; fn main() -> void { let value: Option<fn(i64) -> i64> = Option::Some(|x: i64| x + 1); match (value) { Option::Some(f) => { out::write_i64(f(1)); }, Option::None => {}, } }",
        b"2",
    );
    runs(
        "generic_result_closure.lang",
        "import /fmt/raw as out; import /unwrap; enum E { Bad } fn take<T, E>(x: T, f: fn(T) -> Result<T, E>) -> Result<T, E> { f(move x) } fn main() -> void { out::write_i64(take(1, |x: i64| Result::Err(E::Bad)).unwrap_or(0)); }",
        b"0",
    );
}

#[test]
fn generic_function_values_support_explicit_and_expected_specialization() {
    runs(
        "generic_function_value.lang",
        "import /fmt/raw as out; fn id<T>(x: T) -> T { move x } fn main() -> void { let f: fn(i64) -> i64 = id::<i64>; out::write_i64(f(7)); }",
        b"7",
    );
    runs(
        "generic_function_expected.lang",
        "import /fmt/raw as out; fn id<T>(@x: T) -> T { move x } fn main() -> void { let f: fn(i64) -> i64 = id; out::write_i64(f(4)); }",
        b"4",
    );
}

#[test]
fn vacant_callable_types_parse_and_mismatches_are_rejected() {
    accepts(
        "vacant_callable_type.lang",
        "fn f(vacant x: &mut i64) -> Result<void, void> { Result::Ok(()) } fn main() -> void { let g: fn(vacant &mut i64) -> Result<void, void> = f; }",
    );
    rejects(
        "vacant_callable_mismatch.lang",
        "fn ordinary(p: &mut i64) -> Result<void, void> { Result::Ok(()) } fn main() -> void { let f: fn(vacant &mut i64) -> Result<void, void> = ordinary; }",
    );
}

#[test]
fn closure_parameters_allow_trailing_comma_and_bare_block_statements() {
    accepts(
        "closure_trailing_comma.lang",
        "import /fmt/raw as out; fn main() -> void { let f = |a: i64,| a + 1; out::write_i64(f(1)); }",
    );
    accepts(
        "block_semicolon.lang",
        "import /fmt/raw as out; fn main() -> void { { out::write_bytes(\"a\"); }; out::write_bytes(\"b\"); }",
    );
}

#[test]
fn closure_parameters_carry_vacancy_contracts() {
    runs(
        "closure_vacant_marker.lang",
        "import /fmt/raw as out; enum E { Bad } fn main() -> void { let f: fn(vacant &mut i64) -> Result<void, E> = |vacant p: &mut i64| { *p += 1; Result::Ok(()) }; let @x: i64 = 1; match (f(vacant &mut x)) { Result::Ok(()) => { out::write_i64(x); }, Result::Err(e) => { drop e; }, } }",
        b"2",
    );
    rejects(
        "closure_vacant_missing_marker.lang",
        "enum E { Bad } fn main() -> void { let f: fn(vacant &mut i64) -> Result<void, E> = |vacant p: &mut i64| { *p += 1; Result::Ok(()) }; let @x: i64 = 1; let _ = f(&mut x); }",
    );
    rejects(
        "closure_vacant_contract_mismatch.lang",
        "enum E { Bad } fn main() -> void { let f: fn(&mut i64) -> Result<void, E> = |vacant p: &mut i64| { *p += 1; Result::Ok(()) }; drop f; }",
    );
    rejects(
        "closure_vacant_non_result.lang",
        "fn main() -> void { let f = |vacant p: &mut i64| { *p += 1; }; drop f; }",
    );
}

#[test]
fn deep_parser_inputs_are_rejected_without_host_stack_overflow() {
    let mut else_if = String::from("fn main() -> void { if (false) { ");
    for _ in 0..700 {
        else_if.push_str("} else if (false) { ");
    }
    else_if.push_str("} }");
    let else_if_diagnostics = diagnostics("deep_else_if.lang", &else_if);
    assert!(else_if_diagnostics
        .iter()
        .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::ResourceLimit(_))));

    let mut chain = String::from("fn main() -> void { let x = 0");
    for _ in 0..700 {
        chain.push_str(" + 0");
    }
    chain.push_str("; }");
    let chain_diagnostics = diagnostics("deep_chain.lang", &chain);
    assert!(chain_diagnostics
        .iter()
        .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::ResourceLimit(_))));
}

#[test]
fn auto_deref_applies_to_pattern_field_tuple_and_return_references() {
    runs(
        "struct_reference_index.lang",
        "import /fmt/raw as out; struct S { r: &mut [i64]; } fn main() -> void { let @a: Array<i64> = [1, 2, 3]; let s = S { r: &mut a[..] }; out::write_i64(s.r[0]); }",
        b"1",
    );
    runs(
        "tuple_reference_index.lang",
        "import /fmt/raw as out; fn main() -> void { let @a: Array<i64> = [1, 2, 3]; let pair = split_at(&mut a[..], 2); out::write_i64(pair.0[1]); }",
        b"2",
    );
    runs(
        "pattern_reference_index.lang",
        "import /fmt/raw as out; fn main() -> void { let @a: Array<i64> = [1, 2, 3]; let (l, r) = split_at(&mut a[..], 2); match (Option::Some(move l)) { Option::Some(x) => { out::write_i64(x[0]); }, Option::None => {}, } }",
        b"1",
    );
    runs(
        "return_reference_index.lang",
        "import /fmt/raw as out; fn cut(x: &mut [i64]) -> (&mut [i64], &mut [i64]) { split_at(move x, 1) } fn main() -> void { let @a: Array<i64> = [1, 2, 3]; let (l, r) = cut(&mut a[..]); out::write_i64(l[0]); }",
        b"1",
    );
}

#[test]
fn missing_arguments_are_diagnosed_before_interface_selection() {
    let source = r#"
        interface<A> fn valid(x: A) -> bool;
        impl valid(x: i64) { x > 0 }
        fn check<A: valid>(x: A) -> bool { valid(move x) }
        fn main() -> void { let y = check(missing); }
    "#;
    for call in ["check(missing)", "valid(missing)"] {
        let input = source.replace("check(missing)", call);
        let errors = compile_source("argument.lang", &input).unwrap_err();
        let error = &errors[0];
        assert_eq!(
            error.code,
            DiagnosticCode::Type(some_lang::diagnostic::TypeCode::UnknownName)
        );
        assert_eq!(
            &input[error.primary.start as usize..error.primary.end as usize],
            "missing"
        );
    }
}
