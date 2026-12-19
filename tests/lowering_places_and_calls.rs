//! Lowering-finalization regressions from the strict audit.
//!
//! The cases here cover place/write/borrow lowering, implicit dereference for
//! projected indexing, loop temporary reuse, source diagnostics for non-place
//! `move`/`drop`, and the lowering-owned parts of function values, vacant
//! callables, closure sinks, unit variants, and recursive `Box` construction.

#[path = "support/program.rs"]
pub mod program;

use program::{checked as accepts, compile};
use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{Diagnostic, DiagnosticCode};
use some_lang::driver::{check_main, compile_source, execute_checked};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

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
fn immutable_bindings_reject_projected_writes_and_borrows() {
    let cases = [
        (
            "direct_local.lang",
            "fn main() -> void { let x: i64 = 1; x = 2; }",
        ),
        (
            "record_field.lang",
            "struct P { a: i64; } fn main() -> void { let p = P { a: 1 }; p.a = 2; }",
        ),
        (
            "tuple_field.lang",
            "fn main() -> void { let t = (1, 2); t.0 = 3; }",
        ),
        (
            "inline_index.lang",
            "fn main() -> void { let a: [i64; 2] = [1, 2]; a[0] = 3; }",
        ),
        (
            "box_payload.lang",
            "fn main() -> void { let b: Box<i64> = boxed(1); *b = 2; }",
        ),
        (
            "nested_field.lang",
            "struct I { a: i64; } struct O { inner: I; }\n\
             fn main() -> void { let o = O { inner: I { a: 1 } }; o.inner.a = 2; }",
        ),
        (
            "nested_index.lang",
            "fn main() -> void { let a: [[i64; 2]; 2] = [[1, 2], [3, 4]]; a[0][1] = 9; }",
        ),
        (
            "exclusive_field_borrow.lang",
            "struct P { a: i64; } fn main() -> void { let p = P { a: 1 }; let r = &mut p.a; *r = 2; }",
        ),
        (
            "push_mutable_borrow.lang",
            "fn main() -> void { let a: Array<i64> = [1]; push(&mut a, 2); }",
        ),
        (
            "nested_push_mutable_borrow.lang",
            "struct S { a: Array<i64>; }\n\
             fn main() -> void { let s = S { a: [1] }; push(&mut s.a, 2); }",
        ),
        (
            "match_exclusive_borrow.lang",
            "fn main() -> void { let o = Option::Some(1);\n\
             match (&mut o) { Option::Some(v) => { *v += 1; }, Option::None => {}, } }",
        ),
        (
            "tuple_match_exclusive_borrow.lang",
            "fn main() -> void { let t = (1, 2);\n\
             match (&mut t) { (a, b) => { *a = 3; } } }",
        ),
        (
            "closure_environment_call.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void { let f = || with (count = 0) { count += 1; count };\n\
             out::write_i64(f()); }",
        ),
        (
            "immutable_parameter_field.lang",
            "struct P { a: i64; }\n\
             fn f(p: P) -> void { p.a = 2; }\n\
             fn main() -> void { }",
        ),
    ];
    for (name, source) in cases {
        rejects(name, source);
    }
}

#[test]
fn mutable_bindings_still_allow_projected_mutation() {
    runs(
        "mutable_projected_places.lang",
        "import /fmt/raw as out;\n\
         struct I { a: i64; } struct O { inner: I; }\n\
         fn main() -> void {\n\
             let @t = (1, 2); t.0 = 3;\n\
             let @o = O { inner: I { a: 4 } }; o.inner.a = 5;\n\
             let @b = boxed(6); *b = *b + 1;\n\
             let @a: [i64; 2] = [1, 2]; a[0] = 7;\n\
             let @arr: Array<i64> = [8]; push(&mut arr, 9);\n\
             out::write_i64(t.0 + o.inner.a + *b + a[0] + arr[1]);\n\
         }",
        b"31",
    );
    runs(
        "mutable_closure_environment.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @count = || with (c = 0) { c += 1; c };\n\
             out::write_i64(count());\n\
         }",
        b"1",
    );
    runs(
        "mutable_match_exclusive_borrow.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @o = Option::Some(1);\n\
             match (&mut o) { Option::Some(v) => { *v += 1; }, Option::None => {}, }\n\
             match (o) { Option::Some(v) => out::write_i64(v), Option::None => {}, }\n\
         }",
        b"2",
    );
}

#[test]
fn projected_indexing_lowers_implicit_dereference() {
    runs(
        "splitmid_plain.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let (l, r) = split_at(&mut a[..], 2);\n\
             out::write_i64(l[1]); out::write_i64(r[0]);\n\
         }",
        b"23",
    );
    runs(
        "tuple_ref_index.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let pair = split_at(&mut a[..], 2);\n\
             out::write_i64(pair.0[1]);\n\
         }",
        b"2",
    );
    runs(
        "struct_ref_index.lang",
        "import /fmt/raw as out;\n\
         struct S { r: &mut [i64]; }\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let s = S { r: &mut a[..] };\n\
             out::write_i64(s.r[0]);\n\
         }",
        b"1",
    );
    runs(
        "match_ref_index.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let (l, r) = split_at(&mut a[..], 2);\n\
             match (Option::Some(move l)) {\n\
                 Option::Some(x) => { out::write_i64(x[0]); },\n\
                 Option::None => {},\n\
             }\n\
         }",
        b"1",
    );
    runs(
        "fn_ret_ref_index.lang",
        "import /fmt/raw as out;\n\
         fn cut(x: &mut [i64]) -> (&mut [i64], &mut [i64]) { split_at(move x, 1) }\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let (l, r) = cut(&mut a[..]);\n\
             out::write_i64(l[0]);\n\
         }",
        b"1",
    );
    runs(
        "recombine_ref_index.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3, 4];\n\
             let (l, r) = split_at(&mut a[..], 2);\n\
             match (recombine_slices(move l, move r)) {\n\
                 Result::Ok(w) => { out::write_i64(len(&*w) as i64); out::write_i64(w[3]); },\n\
                 Result::Err(e) => { drop e; out::write_i64(-1); },\n\
             }\n\
         }",
        b"44",
    );
}

#[test]
fn loop_call_temporaries_are_reset_without_overwriting_user_destinations() {
    runs(
        "while_condition_call.lang",
        "import /fmt/raw as out;\n\
         fn less(x: i64) -> bool { x < 3 }\n\
         fn main() -> void {\n\
             let @i: i64 = 0;\n\
             let @sum: i64 = 0;\n\
             while (less(i)) { sum += 1; i += 1; }\n\
             out::write_i64(sum);\n\
         }",
        b"3",
    );
    runs(
        "for_compound_call.lang",
        "import /fmt/raw as out;\n\
         fn id(x: i64) -> i64 { x }\n\
         fn main() -> void {\n\
             let @sum: i64 = 0;\n\
             for (i in 0..2) { sum += id(i); }\n\
             out::write_i64(sum);\n\
         }",
        b"1",
    );
    runs(
        "while_user_destination_call.lang",
        "import /fmt/raw as out;\n\
         fn make(x: i64) -> Box<i64> { boxed(x) }\n\
         fn main() -> void {\n\
             let @out = make(0);\n\
             let @i: i64 = 0;\n\
             while (i < 3) { out = make(i); i += 1; }\n\
             out::write_i64(unbox(move out));\n\
         }",
        b"2",
    );
}

#[test]
fn move_drop_and_unknown_constructors_are_source_errors() {
    let move_diagnostics = diagnostics("move_nonplace.lang", "fn main() -> void { move 1; }");
    assert!(move_diagnostics
        .iter()
        .any(|diagnostic| diagnostic.message.contains("move requires a place")));
    let drop_diagnostics = diagnostics("drop_nonplace.lang", "fn main() -> void { drop 1; }");
    assert!(drop_diagnostics
        .iter()
        .any(|diagnostic| diagnostic.message.contains("drop requires a place")));
    let unknown = diagnostics(
        "unknown_constructor.lang",
        "fn main() -> void { let value = Nope::Some(1); }",
    );
    assert!(unknown.iter().any(|diagnostic| {
        matches!(diagnostic.code, DiagnosticCode::Type(_))
            && diagnostic.message.contains("unknown type `Nope`")
    }));
    for diagnostics in [move_diagnostics, drop_diagnostics, unknown] {
        assert!(diagnostics
            .iter()
            .all(|diagnostic| !matches!(diagnostic.code, DiagnosticCode::Internal(_))));
    }
}

#[test]
fn function_values_vacant_callables_and_closure_sinks_lower() {
    runs(
        "generic_function_value.lang",
        "import /fmt/raw as out;\n\
         fn identity<T>(@x: T) -> T { move x }\n\
         fn main() -> void {\n\
             let f: fn(i64) -> i64 = identity::<i64>;\n\
             out::write_i64(f(7));\n\
         }",
        b"7",
    );
    accepts(
        "vacant_callable_type.lang",
        "fn f(vacant x: &mut i64) -> Result<void, void> { Result::Ok(()) }\n\
         fn main() -> void {\n\
             let g: fn(vacant &mut i64) -> Result<void, void> = f;\n\
             drop g;\n\
         }",
    );
    accepts(
        "closure_never_sink.lang",
        "fn main() -> void { let f: fn() -> void = || abort(); f(); }",
    );
    runs(
        "closure_return_only_sink.lang",
        "import /fmt/raw as out; fn main() -> void { let f: fn() -> i64 = || { return 1; }; out::write_i64(f()); }",
        b"1",
    );
}

#[test]
fn unit_variants_and_recursive_box_construction_lower() {
    runs(
        "unit_variant_array.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let values: Array<Option<i64>> = [Option::None, Option::Some(1)];\n\
             match (values[0]) {\n\
                 Option::Some(v) => { out::write_i64(v); },\n\
                 Option::None => { out::write_i64(9); },\n\
             }\n\
         }",
        b"9",
    );
    runs(
        "unit_variant_struct.lang",
        "import /fmt/raw as out;\n\
         struct S { value: Option<i64>; }\n\
         fn main() -> void {\n\
             let s = S { value: Option::None };\n\
             match (s.value) {\n\
                 Option::Some(x) => { out::write_i64(x); },\n\
                 Option::None => { out::write_i64(8); },\n\
             }\n\
         }",
        b"8",
    );
    runs(
        "recursive_box_enum.lang",
        "import /fmt/raw as out;\n\
         enum L { N, C(Box<L>) }\n\
         fn main() -> void {\n\
             let x: L = L::C(boxed::<L>(L::N));\n\
             drop x;\n\
             out::write_i64(0);\n\
         }",
        b"0",
    );
}

#[test]
fn documented_implementation_extensions_stay_sound() {
    runs(
        "index_auto_deref.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2];\n\
             let view = &a[..];\n\
             out::write_i64(view[1]);\n\
         }",
        b"2",
    );
    runs(
        "parameter_reborrow.lang",
        "import /fmt/raw as out;\n\
         fn take(r: &mut i64) -> i64 { *r }\n\
         fn wrap(@r: &mut i64) -> i64 { take(r) + take(r) }\n\
         fn main() -> void { let @x: i64 = 3; out::write_i64(wrap(&mut x)); }",
        b"6",
    );
    runs(
        "non_void_statement_discard.lang",
        "import /fmt/raw as out;\n\
         fn value() -> i64 { 7 }\n\
         fn main() -> void { let _ = value(); out::write_i64(1); }",
        b"1",
    );
}
