//! Final frontend/type/lowering regressions for the second audit.
//!
//! The cases here pin the remaining behavior after the audit fixes: immutable
//! owned bindings are rejected, value-construction and `?` operands require an
//! explicit `move`, and the accepted extensions (value statements, rvalue
//! dereference, parameter reborrow, string views, callable values, and
//! recursive `Box` data) keep working.

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{Diagnostic, DiagnosticCode, ResourceLimitCode, TypeCode};
use some_lang::driver::{check_main, compile_mir_test_source, execute_checked, CompiledProgram};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_mir_test_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"))
}

fn accepts(name: &str, source: &str) {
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

fn aborts(name: &str, source: &str) {
    let program = compile(name, source);
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"));
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Aborted { .. } => {}
        other => panic!("expected `{name}` to abort, got {other:?}"),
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

fn rejects(name: &str, source: &str) -> Vec<Diagnostic> {
    let diagnostics = diagnostics(name, source);
    assert!(
        diagnostics
            .iter()
            .all(|diagnostic| !matches!(diagnostic.code, DiagnosticCode::Internal(_))),
        "source rejection leaked an internal diagnostic: {diagnostics:?}"
    );
    diagnostics
}

fn rejects_message(name: &str, source: &str, needle: &str) {
    let diagnostics = rejects(name, source);
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains(needle)),
        "expected `{name}` to mention `{needle}`, got {diagnostics:?}"
    );
}

#[test]
fn immutable_owned_bindings_reject_projected_writes_borrows_and_push() {
    let cases = [
        "struct P { a: i64; } fn main() -> void { let p = P { a: 1 }; p.a = 2; }",
        "fn main() -> void { let t = (1, 2); t.0 = 3; }",
        "fn main() -> void { let a: [i64; 2] = [1, 2]; a[0] = 3; }",
        "fn main() -> void { let b: Box<i64> = boxed(1); *b = 2; }",
        "struct P { a: i64; } fn main() -> void { let p = P { a: 1 }; let r = &mut p.a; *r = 2; }",
        "fn main() -> void { let a: Array<i64> = [1]; push(&mut a, 2); }",
        "fn main() -> void { let o = Option::Some(1); match (&mut o) { Option::Some(x) => { *x = 2; }, Option::None => {}, } }",
        "fn main() -> void { let f = || with (count = 0) { count += 1; count }; print_i64(f()); }",
        "fn f(p: P) -> void { p.a = 2; } struct P { a: i64; } fn main() -> void { }",
    ];
    for (index, source) in cases.iter().enumerate() {
        let diagnostics = rejects(&format!("immutable_{index}.lang"), source);
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.message.contains("immutable binding")),
            "expected an immutable-binding diagnostic for case {index}: {diagnostics:?}"
        );
    }
}

#[test]
fn immutable_annotated_uninitialized_bindings_are_rejected() {
    rejects_message(
        "immutable_vacant.lang",
        "fn main() -> void { let x: i64; x = 3; }",
        "immutable binding",
    );
    rejects(
        "immutable_vacant_ref.lang",
        "fn main() -> void { let r: &i64; }",
    );
    accepts(
        "mutable_vacant.lang",
        "fn main() -> void { let @x: i64; x = 3; print_i64(x); }",
    );
}

#[test]
fn exclusive_reference_locals_can_write_through_their_referent() {
    runs(
        "immutable_reference_local.lang",
        "fn main() -> void { let @x: i64 = 1; let r = &mut x; let q = &mut *r; *q = 2; drop q; print_i64(*r); }",
        b"2",
    );
    runs(
        "immutable_reference_local_field.lang",
        "struct P { a: i64; } fn main() -> void { let @p = P { a: 1 }; let r = &mut p; (*r).a = 2; drop r; print_i64(p.a); }",
        b"2",
    );
}

#[test]
fn value_expression_statements_remain_a_sound_extension() {
    runs(
        "value_statement.lang",
        "fn make() -> Array<i64> { [1, 2] } fn main() -> void { 1; make(); let x = 3; x + 1; print_i64(7); }",
        b"7",
    );
}

#[test]
fn implicit_moves_into_aggregates_and_try_are_rejected() {
    for (name, source) in [
        (
            "implicit_struct.lang",
            "struct S { a: Array<i64>; } fn main() -> void { let a: Array<i64> = [1]; let s = S { a: a }; }",
        ),
        (
            "implicit_tuple.lang",
            "fn main() -> void { let a: Array<i64> = [1]; let t = (a, 2); }",
        ),
        (
            "implicit_array.lang",
            "fn main() -> void { let a: Array<i64> = [1]; let t: [Array<i64>;1] = [a]; }",
        ),
        (
            "implicit_variant.lang",
            "fn main() -> void { let a: Array<i64> = [1]; let o: Option<Array<i64>> = Option::Some(a); }",
        ),
        (
            "implicit_try.lang",
            "fn g() -> Result<Array<i64>,void> { Result::Ok([1]) } fn f() -> Result<Array<i64>,void> { let r = g(); let v = r?; Result::Ok(move v) } fn main() -> void {}",
        ),
    ] {
        rejects_message(name, source, "move required");
    }
}

#[test]
fn explicit_moves_into_aggregates_and_try_still_work() {
    runs(
        "explicit_struct.lang",
        "struct S { a: Array<i64>; } fn main() -> void { let a: Array<i64> = [1]; let s = S { a: move a }; print_i64(len(&s.a[..]) as i64); }",
        b"1",
    );
    runs(
        "explicit_tuple.lang",
        "fn main() -> void { let a: Array<i64> = [1]; let t = (move a, 2); print_i64(len(&t.0[..]) as i64 + t.1); }",
        b"3",
    );
    runs(
        "explicit_array.lang",
        "fn main() -> void { let a: Array<i64> = [1]; let t: [Array<i64>;1] = [move a]; print_i64(len(&t[0][..]) as i64); }",
        b"1",
    );
    runs(
        "explicit_variant.lang",
        "fn main() -> void { let a: Array<i64> = [1]; let o: Option<Array<i64>> = Option::Some(move a); match (move o) { Option::Some(v) => { print_i64(len(&v[..]) as i64); }, Option::None => {}, } }",
        b"1",
    );
    runs(
        "explicit_try.lang",
        "fn g() -> Result<Array<i64>,void> { Result::Ok([1, 2]) } fn f() -> Result<i64,void> { let r = g(); let v = (move r)?; Result::Ok(len(&v[..]) as i64) } fn main() -> void { match (f()) { Result::Ok(v) => { print_i64(v); }, Result::Err(e) => { drop e; print_i64(0); }, } }",
        b"2",
    );
}

#[test]
fn unit_variants_are_ordinary_aggregate_values() {
    runs(
        "unit_variant_array.lang",
        "fn main() -> void { let values: Array<Option<i64>> = [Option::None, Option::Some(1)]; match (values[1]) { Option::Some(v) => { print_i64(v); }, Option::None => { print_i64(0); }, } }",
        b"1",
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
}

#[test]
fn never_is_bottom_in_later_positions_and_other_sinks() {
    for (name, source) in [
        (
            "never_later_call.lang",
            "fn take(a: i64, b: i64) -> void { } fn main() -> void { take(1, abort()); }",
        ),
        (
            "never_later_array.lang",
            "fn main() -> void { let values: Array<i64> = [1, abort()]; }",
        ),
        (
            "never_later_struct.lang",
            "struct S { a: i64; b: i64; } fn main() -> void { let s = S { a: 1, b: abort() }; }",
        ),
        (
            "never_later_tuple.lang",
            "fn main() -> void { let pair: (i64, i64) = (1, abort()); }",
        ),
        (
            "never_variant.lang",
            "fn main() -> void { let value: Option<i64> = Option::Some(abort()); }",
        ),
        (
            "never_condition.lang",
            "fn main() -> void { if (abort()) { print_i64(1); } }",
        ),
    ] {
        aborts(name, source);
    }
    accepts(
        "never_yield.lang",
        "gen values() -> i64 { yield abort(); } fn main() -> void { }",
    );
    accepts(
        "never_closure.lang",
        "fn main() -> void { let f: fn() -> i64 = || abort(); }",
    );
    accepts(
        "never_function_value.lang",
        "fn stop() -> never { abort() } fn main() -> void { let f: fn() -> i64 = stop; }",
    );
}

#[test]
fn rvalue_dereferences_reference_returns_and_string_views_keep_loans() {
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
        "field_reference_return.lang",
        "struct P { a: i64; } fn get(p: &P) -> &i64 { &(*p).a } fn main() -> void { let p = P { a: 5 }; let r = get(&p); print_i64(*r); }",
        b"5",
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
        "string_return.lang",
        "fn text() -> &[u8] { \"abc\" } fn main() -> void { print(text()); }",
        b"abc",
    );
}

#[test]
fn multi_component_mutable_matches_and_exhaustive_tuples_work() {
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
        "exhaustive_tuple.lang",
        "fn f(x: (bool, bool)) -> i64 { match (x) { (false, false) => 0, (_, false) => 1, (false, _) => 2, (true, true) => 3 } } fn main() -> void { print_i64(f((true, false))); }",
        b"1",
    );
}

#[test]
fn callable_payloads_generic_function_values_and_vacant_callable_types_work() {
    runs(
        "option_closure.lang",
        "fn main() -> void { let value: Option<fn(i64) -> i64> = Option::Some(|x: i64| x + 1); match (value) { Option::Some(f) => { print_i64(f(1)); }, Option::None => {}, } }",
        b"2",
    );
    runs(
        "generic_result_closure.lang",
        "enum E { Bad } fn take<T, E>(x: T, f: fn(T) -> Result<T, E>) -> Result<T, E> { f(move x) } fn main() -> void { match (take(1, |x: i64| Result::Err(E::Bad))) { Result::Ok(v) => { print_i64(v); }, Result::Err(e) => { drop e; print_i64(0); }, } }",
        b"0",
    );
    runs(
        "generic_function_value.lang",
        "fn id<T>(x: T) -> T { move x } fn main() -> void { let f: fn(i64) -> i64 = id::<i64>; print_i64(f(7)); }",
        b"7",
    );
    runs(
        "generic_function_expected.lang",
        "fn id<T>(@x: T) -> T { move x } fn main() -> void { let f: fn(i64) -> i64 = id; print_i64(f(4)); }",
        b"4",
    );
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
fn recursive_box_data_constructs_and_drops() {
    runs(
        "recursive_box_struct.lang",
        "struct Node { value: i64; next: Option<Box<Node>>; } fn main() -> void { let leaf = Node { value: 1, next: Option::None }; let parent = Node { value: 2, next: Option::Some(boxed(move leaf)) }; drop parent; }",
        b"",
    );
    runs(
        "recursive_box_enum.lang",
        "enum Expr { Num(i64), Add(Box<Expr>, Box<Expr>) } fn main() -> void { let a = Expr::Num(1); let b = Expr::Num(2); let e = Expr::Add(boxed(move a), boxed(move b)); drop e; }",
        b"",
    );
}

#[test]
fn closure_results_and_vacancy_contracts_are_inferred_from_context() {
    accepts(
        "closure_never_result.lang",
        "fn main() -> void { let f: fn() -> i64 = || abort(); }",
    );
    runs(
        "closure_return_only.lang",
        "fn main() -> void { let f: fn() -> i64 = || { return 1; }; print_i64(f()); }",
        b"1",
    );
    runs(
        "closure_vacant_marker.lang",
        "enum E { Bad } fn main() -> void { let f: fn(vacant &mut i64) -> Result<void, E> = |vacant p: &mut i64| { *p += 1; Result::Ok(()) }; let @x: i64 = 1; match (f(vacant &mut x)) { Result::Ok(()) => { print_i64(x); }, Result::Err(e) => { drop e; }, } }",
        b"2",
    );
    rejects(
        "closure_vacant_missing_marker.lang",
        "enum E { Bad } fn main() -> void { let f: fn(vacant &mut i64) -> Result<void, E> = |vacant p: &mut i64| { *p += 1; Result::Ok(()) }; let @x: i64 = 1; f(&mut x); }",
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
fn nested_callable_calls_sequence_environment_borrows() {
    runs(
        "nested_callable_local.lang",
        "fn main() -> void { let f = |x: i64| x + 1; print_i64(f(f(1))); }",
        b"3",
    );
    runs(
        "nested_callable_param.lang",
        "fn add(x: i64) -> i64 { x + 1 } fn twice(f: fn(i64) -> i64, x: i64) -> i64 { f(f(x)) } fn main() -> void { print_i64(twice(add, 7)); }",
        b"9",
    );
    runs(
        "nested_mutable_callable.lang",
        "fn main() -> void { let @f = |x: i64| with (c = 0) { c += 1; x + c }; print_i64(f(f(0))); }",
        b"3",
    );
}

#[test]
fn closure_captures_follow_the_captured_reference_mode() {
    runs(
        "closure_exclusive_capture.lang",
        "fn main() -> void { let @c: i64 = 0; let f = |x: i64| with (state = &mut c) { *state += x; *state }; print_i64(f(2)); }",
        b"2",
    );
    rejects(
        "closure_shared_capture_write.lang",
        "fn main() -> void { let @x: i64 = 1; let r = &x; let f = || with (r = r) { *r += 1; *r }; print_i64(f()); }",
    );
    rejects_message(
        "closure_owned_capture_write.lang",
        "fn main() -> void { let a = array::<i64>(); let f = || with (a = move a) { push(&mut a, 1); len(&a[..]) as i64 }; print_i64(f()); }",
        "immutable binding",
    );
}

#[test]
fn callable_arrays_records_and_function_items_dispatch() {
    runs(
        "callable_array.lang",
        "fn main() -> void { let k: i64 = 3; let fs = [|v: i64| v + k, |v: i64| v - k]; print_i64(fs[0](4)); }",
        b"7",
    );
    runs(
        "callable_record.lang",
        "struct H { f: fn(i64) -> i64; g: fn(i64) -> i64; } fn main() -> void { let h = H { f: |x: i64| x + 1, g: |x: i64| x * 2 }; print_i64(h.f(2)); print_i64(h.g(2)); }",
        b"34",
    );
    runs(
        "function_item_value.lang",
        "fn add(x: i64) -> i64 { x + 1 } fn main() -> void { let f: fn(i64) -> i64 = add; print_i64(f(4)); }",
        b"5",
    );
}

#[test]
fn capture_abort_diverges_before_constructing_the_environment() {
    aborts(
        "capture_abort.lang",
        "fn main() -> void { let g = || with (x = abort()) 1; }",
    );
}

#[test]
fn move_and_drop_non_places_are_source_errors() {
    rejects_message(
        "move_nonplace.lang",
        "fn main() -> void { move 1; }",
        "move requires a place",
    );
    rejects_message(
        "drop_nonplace.lang",
        "fn main() -> void { drop 1; }",
        "drop requires a place",
    );
    rejects_message(
        "drop_call.lang",
        "fn value() -> i64 { 1 } fn main() -> void { drop value(); }",
        "drop requires a place",
    );
}

#[test]
fn wildcards_parser_guards_and_statement_punctuation_are_stable() {
    accepts("wildcard_init.lang", "fn main() -> void { let _ = 1; }");
    accepts("at_wildcard_init.lang", "fn main() -> void { let @_ = 1; }");
    rejects("wildcard_vacant.lang", "fn main() -> void { let _; }");
    rejects(
        "wildcard_typed_vacant.lang",
        "fn main() -> void { let _: i64; }",
    );
    accepts(
        "closure_trailing_comma.lang",
        "fn main() -> void { let f = |a: i64,| a + 1; print_i64(f(1)); }",
    );
    accepts(
        "block_semicolon.lang",
        "fn main() -> void { { print(\"a\"); }; print(\"b\"); }",
    );
    let deep = format!(
        "fn main() -> void {{ let x: i64 = {}1{}; }}",
        "(".repeat(300),
        ")".repeat(300)
    );
    let diagnostics = diagnostics("deep_parens.lang", &deep);
    assert!(diagnostics.iter().any(|diagnostic| matches!(
        diagnostic.code,
        DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation)
    )));
}

#[test]
fn unknown_constructors_and_type_diagnostics_use_source_classification() {
    let unknown = rejects(
        "unknown_ctor.lang",
        "fn main() -> void { let value = Nope::Some(1); }",
    );
    assert!(unknown
        .iter()
        .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::Type(TypeCode::UnknownName))));

    let mismatch = diagnostics(
        "diagnostic_ids.lang",
        "fn main() -> void { let x: i8 = 1; let y: i16 = 2; let z = x + y; }",
    );
    let rendered = format!("{mismatch:?}");
    assert!(!rendered.contains("TypeId("), "{rendered}");
    assert!(!rendered.contains("TypeVarId("), "{rendered}");
    assert!(
        rendered.contains("i8") && rendered.contains("i16"),
        "{rendered}"
    );
}
