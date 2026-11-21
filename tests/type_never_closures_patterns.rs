//! Adversarial type/pattern regressions from the strict audit.
//!
//! These cases exercise the type layer, pattern lowering, and the final source
//! pipeline. Cases that intentionally diverge are checked without executing;
//! value cases are checked and run to confirm the accepted typing is real.

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{Diagnostic, DiagnosticCode, TypeCode};
use some_lang::driver::{check_main, compile_mir_test_source, execute_checked, CompiledProgram};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_mir_test_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"))
}

fn checks(name: &str, source: &str) {
    let program = compile(name, source);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"));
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
    match compile_mir_test_source(name, source) {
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
    let rendered = format!("{diagnostics:?}");
    assert!(!rendered.contains("TypeId("), "{rendered}");
    assert!(!rendered.contains("TypeVarId("), "{rendered}");
}

#[test]
fn never_is_bottom_across_value_lists_and_control_contexts() {
    checks(
        "never_variant_payload.lang",
        "fn main() -> void { let value: Option<i64> = Option::Some(abort()); }",
    );
    checks(
        "never_condition.lang",
        "fn main() -> void { if (abort()) { print_i64(1); } }",
    );
    checks(
        "never_yield.lang",
        "gen values() -> i64 { yield abort(); } fn main() -> void { }",
    );
    checks(
        "never_later_call.lang",
        "fn take(a: i64, b: i64) -> void { } fn main() -> void { take(1, abort()); }",
    );
    checks(
        "never_later_array.lang",
        "fn main() -> void { let values: Array<i64> = [1, abort()]; }",
    );
    checks(
        "never_later_struct.lang",
        "struct S { a: i64; b: i64; } fn main() -> void { let s = S { a: 1, b: abort() }; }",
    );
    checks(
        "never_later_tuple.lang",
        "fn main() -> void { let pair: (i64, i64) = (1, abort()); }",
    );
    checks(
        "never_match_arm.lang",
        "fn main() -> void { let x: i64 = match (true) { true => 1, false => abort() }; print_i64(x); }",
    );
    checks(
        "never_branch.lang",
        "fn main() -> void { let x: i64 = if (true) { 1 } else { abort() }; print_i64(x); }",
    );
    checks(
        "never_return.lang",
        "fn f() -> i64 { return abort(); } fn main() -> void { }",
    );
    checks(
        "never_call_result.lang",
        "fn stop() -> never { abort() } fn f() -> i64 { stop() } fn main() -> void { }",
    );
    // A bottom value satisfies an ordinary sink without forcing the sink to
    // become `never`.
    checks(
        "never_does_not_force_sink.lang",
        "fn f() -> i64 { let x: i64 = abort(); x } fn main() -> void { }",
    );
}

#[test]
fn closures_use_expected_callable_results_and_payloads() {
    checks(
        "closure_never_result.lang",
        "fn main() -> void { let f: fn() -> i64 = || abort(); }",
    );
    checks(
        "closure_void_never_result.lang",
        "fn main() -> void { let f: fn() -> void = || abort(); }",
    );
    runs(
        "closure_return_only.lang",
        "fn main() -> void { let f: fn() -> i64 = || { return 1; }; print_i64(f()); }",
        b"1",
    );
    runs(
        "option_callable_payload.lang",
        "fn main() -> void { let o: Option<fn(f64) -> f64> = Option::Some(|x: f64| x + 1.5); match (move o) { Option::Some(f) => { print_i64(f(2.5) as i64); }, Option::None => { print_i64(0); }, } }",
        b"4",
    );
    runs(
        "result_callable_payload.lang",
        "enum E { Bad } fn main() -> void { let r: Result<fn(i64) -> i64, E> = Result::Ok(|x: i64| x * 2); match (move r) { Result::Ok(f) => { print_i64(f(3)); }, Result::Err(e) => { drop e; print_i64(0); }, } }",
        b"6",
    );
}

#[test]
fn callable_joins_preserve_covariant_results_in_both_orders() {
    let functions = "fn stop() -> never { abort() } fn one() -> i64 { 1 }";
    for (first, second, cond, index) in [("stop", "one", "false", 1), ("one", "stop", "true", 0)] {
        let source = format!(
            "{functions}
            fn main() -> void {{
                let f = if ({cond}) {{ {first} }} else {{ {second} }};
                let g = match ({cond}) {{ true => {first}, false => {second} }};
                let a = [{first}, {second}];
                print_i64(f()); print_i64(g()); print_i64(a[{index}]());
            }}"
        );
        runs("callable_joins.lang", &source, b"111");
    }
}

#[test]
fn closure_result_includes_only_reachable_tail_and_explicit_returns() {
    for body in [
        "return 3;",
        "while (true) { return 3; }",
        "if (true) { return 3; } abort()",
    ] {
        runs(
            "return_in_closure.lang",
            &format!("fn main() -> void {{ let f = || {{ {body} }}; print_i64(f()); }}"),
            b"3",
        );
    }
    rejects(
        "reachable_void_tail.lang",
        "fn main() -> void { let f = |b: bool| { while (true) { if (b) { break; } return 3; } }; }",
    );
}

#[test]
fn match_borrows_components_of_reference_values() {
    runs(
        "reference_match.lang",
        "
        fn view(x: &(i64, i64)) -> &(i64, i64) { x }
        fn main() -> void {
            let p = (2, 3);
            let r = &p;
            match (r) { (x, _) => print_i64(*x) };
            match (view(r)) { (_, y) => print_i64(*y) };
        }",
        b"23",
    );
}

#[test]
fn invalid_match_patterns_do_not_lower_bodies_with_missing_bindings() {
    for (pattern, error) in [
        ("P { x: (_, _), x: (_, b) }", "duplicate field"),
        ("P { x: (_, _), other: b }", "unknown field"),
    ] {
        let source = format!(
            "struct P {{ x: (i64, i64); }}
            fn main() -> void {{
                let p = P {{ x: (1, 2) }};
                match (p) {{ {pattern} => print_i64(b) }}
            }}"
        );
        let diagnostics = diagnostics("bad_pattern.lang", &source);
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
        assert!(diagnostics[0].message.contains(error), "{diagnostics:?}");
    }
}

#[test]
fn incompatible_numeric_patterns_point_to_the_pattern() {
    for (value, pattern) in [("1", "1.0"), ("1.0", "1")] {
        let source = format!(
            "fn main() -> void {{ let x = {value}; match (x) {{ {pattern} => (), _ => () }} }}"
        );
        let errors = diagnostics("pattern_span.lang", &source);
        let start = source.find(&format!("{pattern} =>")).unwrap();
        for error in errors {
            assert_eq!(error.primary.start as usize, start, "{error:?}");
        }
    }
}

#[test]
fn generic_closures_and_function_values_infer_their_error_and_type_arguments() {
    runs(
        "generic_error_closure.lang",
        "enum E { Bad } fn take<T, E>(x: T, f: fn(T) -> Result<T, E>) -> Result<T, E> { f(move x) } fn main() -> void { match (take(1, |x: i64| Result::Err(E::Bad))) { Result::Ok(v) => { print_i64(v); }, Result::Err(e) => { drop e; print_i64(0); }, } }",
        b"0",
    );
    runs(
        "generic_function_value_explicit.lang",
        "fn id<T>(@x: T) -> T { move x } fn main() -> void { let f: fn(i64) -> i64 = id::<i64>; print_i64(f(4)); }",
        b"4",
    );
    runs(
        "generic_function_value_expected.lang",
        "fn id<T>(@x: T) -> T { move x } fn main() -> void { let f: fn(i64) -> i64 = id; print_i64(f(5)); }",
        b"5",
    );
}

#[test]
fn callable_never_variance_is_sound_in_both_directions() {
    // A never-returning callable can satisfy an ordinary result shape.
    checks(
        "callable_covariant_result.lang",
        "fn stop() -> never { abort() } fn main() -> void { let f: fn() -> i64 = stop; }",
    );
    // A real result cannot be passed off as a never-returning callable.
    rejects(
        "callable_unsound_result.lang",
        "fn value() -> i64 { 1 } fn main() -> void { let f: fn() -> never = value; }",
    );
    // Parameters are contravariant: accepting an ordinary value works where a
    // never argument is expected, but the reverse is unsound.
    checks(
        "callable_contravariant_parameter.lang",
        "fn value(x: i64) -> i64 { x } fn main() -> void { let f: fn(never) -> i64 = value; }",
    );
    rejects(
        "callable_unsound_parameter.lang",
        "fn stop(x: never) -> i64 { abort() } fn main() -> void { let f: fn(i64) -> i64 = stop; }",
    );
}

#[test]
fn unit_variants_are_ordinary_aggregate_values() {
    checks(
        "unit_variant_array.lang",
        "fn main() -> void { let values: Array<Option<i64>> = [Option::None, Option::Some(1)]; drop values; }",
    );
    runs(
        "unit_variant_struct.lang",
        "struct S { value: Option<i64>; } fn main() -> void { let s = S { value: Option::None }; match (s.value) { Option::Some(x) => { print_i64(x); }, Option::None => { print_i64(9); }, } }",
        b"9",
    );
    runs(
        "unit_variant_tuple.lang",
        "enum E { A, B(i64) } fn main() -> void { let pair = (E::A, E::B(3)); match (pair.0) { E::A => { print_i64(1); }, E::B(x) => { print_i64(x); }, } }",
        b"1",
    );
    runs(
        "unit_variant_custom_array.lang",
        "enum E { A, B(i64) } fn main() -> void { let values: [E; 2] = [E::A, E::B(2)]; match (values[0]) { E::A => { print_i64(1); }, E::B(x) => { print_i64(x); }, } }",
        b"1",
    );
}

#[test]
fn dereferences_of_rvalues_use_the_pointee_type() {
    runs(
        "deref_borrow_rvalue.lang",
        "fn main() -> void { let x = 1; print_i64(*(&x)); }",
        b"1",
    );
    runs(
        "deref_box_rvalue.lang",
        "fn main() -> void { print_i64(*boxed(3)); }",
        b"3",
    );
    runs(
        "deref_call_rvalue.lang",
        "fn idr(r: &i64) -> &i64 { r } fn main() -> void { let x = 7; print_i64(*idr(&x)); }",
        b"7",
    );
    runs(
        "string_index.lang",
        "fn main() -> void { let s: &[u8] = \"abc\"; print_i64(s[0] as i64); }",
        b"97",
    );
    runs(
        "string_slice.lang",
        "fn main() -> void { let s: &[u8] = \"abcd\"; let v = &s[1..3]; print_i64(v[0] as i64); }",
        b"98",
    );
    runs(
        "string_for.lang",
        "fn main() -> void { for (b in \"abc\") { print_i64(*b as i64); } }",
        b"979899",
    );
    runs(
        "field_reference_return.lang",
        "struct P { a: i64; } fn get(p: &P) -> &i64 { &(*p).a } fn main() -> void { let p = P { a: 5 }; let r = get(&p); print_i64(*r); }",
        b"5",
    );
}

#[test]
fn borrowed_matches_bind_disjoint_components_and_tuple_coverage_is_recursive() {
    runs(
        "mut_match_tuple.lang",
        "fn main() -> void { let @t = (1, 2); match (&mut t) { (a, b) => { print_i64(*a); print_i64(*b); } } }",
        b"12",
    );
    runs(
        "mut_match_record.lang",
        "struct R { a: i64; b: i64; } fn main() -> void { let @r = R { a: 1, b: 2 }; match (&mut r) { R { a, b } => { *a = 5; *b = 6; } } print_i64(r.a + r.b); }",
        b"11",
    );
    runs(
        "tuple_discard_component.lang",
        "fn f(x: (bool, bool)) -> i64 { match (x) { (false, false) => 0, (_, false) => 1, (false, _) => 2, (true, true) => 3 } } fn main() -> void { print_i64(f((true, false))); }",
        b"1",
    );
}

#[test]
fn recursive_box_layouts_are_admitted_for_declarations_and_type_checks() {
    checks(
        "recursive_box_struct.lang",
        "struct Node { value: i64; next: Option<Box<Node>>; } fn main() -> void { }",
    );
    checks(
        "recursive_box_enum.lang",
        "enum Expr { Num(i64), Add(Box<Expr>, Box<Expr>) } fn main() -> void { }",
    );
    // Source typing and lowering admit recursive construction. The abstract
    // capability pass is exercised separately by the analysis suite.
    compile(
        "recursive_box_struct_construct.lang",
        "struct Node { value: i64; next: Option<Box<Node>>; } fn main() -> void { let leaf = Node { value: 1, next: Option::None }; let parent = Node { value: 2, next: Option::Some(boxed(move leaf)) }; drop parent; }",
    );
    compile(
        "recursive_box_enum_construct.lang",
        "enum Expr { Num(i64), Add(Box<Expr>, Box<Expr>) } fn main() -> void { let a = Expr::Num(1); let b = Expr::Num(2); let e = Expr::Add(boxed(move a), boxed(move b)); drop e; }",
    );
}

#[test]
fn user_diagnostics_use_source_type_names_and_source_classification() {
    let mismatch = diagnostics(
        "diagnostic_source_names.lang",
        "fn main() -> void { let a: i8 = 1; let b: i16 = 2; let c = a + b; }",
    );
    let rendered = format!("{mismatch:?}");
    assert!(!rendered.contains("TypeId("), "{rendered}");
    assert!(!rendered.contains("TypeVarId("), "{rendered}");
    assert!(
        rendered.contains("i8") && rendered.contains("i16"),
        "{rendered}"
    );

    let unknown = diagnostics(
        "unknown_constructor.lang",
        "fn main() -> void { let value = Nope::Some(1); }",
    );
    assert!(unknown.iter().any(|diagnostic| {
        matches!(diagnostic.code, DiagnosticCode::Type(TypeCode::UnknownName))
    }));
    assert!(unknown
        .iter()
        .all(|diagnostic| !matches!(diagnostic.code, DiagnosticCode::Internal(_))));

    let inferred = diagnostics(
        "missing_closure_type.lang",
        "fn main() -> void { let f = |x| x; }",
    );
    let rendered = format!("{inferred:?}");
    assert!(!rendered.contains("TypeVarId("), "{rendered}");
}

#[test]
fn vacant_callable_types_keep_the_result_contract() {
    checks(
        "vacant_callable_ok.lang",
        "fn f(vacant x: &mut i64) -> Result<void, void> { Result::Ok(()) } fn main() -> void { let g: fn(vacant &mut i64) -> Result<void, void> = f; }",
    );
    rejects(
        "vacant_callable_bad_result.lang",
        "fn main() -> void { let f: fn(vacant &mut i64) -> i64 = |vacant p: &mut i64| { *p += 1; *p }; }",
    );
    rejects(
        "vacant_callable_mismatch.lang",
        "fn ordinary(p: &mut i64) -> Result<void, void> { *p += 1; Result::Ok(()) } fn main() -> void { let f: fn(vacant &mut i64) -> Result<void, void> = ordinary; }",
    );
}
