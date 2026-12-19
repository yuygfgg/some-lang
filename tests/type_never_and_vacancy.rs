//! Regressions for confirmed type-checking defects.

#[path = "support/program.rs"]
pub mod program;

use program::checked as accepts;
use some_lang::diagnostic::DiagnosticCode;
use some_lang::driver::compile_source;

fn rejects(name: &str, source: &str) {
    let diagnostics = compile_source(name, source).expect_err("expected a source rejection");
    assert!(
        diagnostics
            .iter()
            .all(|diagnostic| !matches!(diagnostic.code, DiagnosticCode::Internal(_))),
        "{diagnostics:?}"
    );
}

#[test]
fn zero_length_inline_array_can_have_never_elements() {
    accepts(
        "empty_never.lang",
        "fn main() -> void { let a: [never; 0] = []; let b = a; }",
    );
}

#[test]
fn never_expected_rejects_concrete_actual_values() {
    rejects(
        "fix_never_result_bool.lang",
        "import /fmt/raw as out;\n\
         fn make() -> (i64,) { (7,) }\n\
         fn main() -> void {\n\
             let x: (never,) = make();\n\
             let b: bool = x.0;\n\
             if (b) { out::write_bytes(\"yes\\n\"); } else { out::write_bytes(\"no\\n\"); }\n\
         }\n",
    );
    rejects(
        "fix_never_generic.lang",
        "fn main() -> void { let x: Option<never> = Option::Some(1); }\n",
    );
    rejects(
        "fix_never_array.lang",
        "fn main() -> void { let x: Array<never> = [1]; }\n",
    );
    rejects(
        "fix_never_body_literal.lang",
        "fn f() -> never { 1 } fn main() -> void { }\n",
    );
}

#[test]
fn never_actual_still_satisfies_expected_value_types() {
    accepts(
        "fix_never_sink.lang",
        "fn main() -> void { let x: i64 = abort(); let y: (i64, i64) = (1, abort()); }\n",
    );
    accepts(
        "fix_never_call_result.lang",
        "fn stop() -> never { abort() } fn f() -> i64 { stop() } fn main() -> void { }\n",
    );
}

#[test]
fn occurs_check_follows_bound_variables() {
    rejects(
        "fix_occurs_cycle.lang",
        "import /fmt/raw as out;\n\
         fn make<T>() -> T { abort() }\n\
         fn h<T>(p: T, q: T) -> void { }\n\
         fn main() -> void {\n\
             let a = make();\n\
             let b = make();\n\
             h(b, (a,));\n\
             h(a, (b,));\n\
             out::write_i64(1);\n\
         }\n",
    );
}

#[test]
fn function_type_parameters_and_results_reject_standalone_slices() {
    rejects(
        "fix_fn_slice_ret.lang",
        "import /fmt/raw as out; fn make() -> fn() -> [i64] { abort() }\nfn main() -> void { out::write_i64(1); }\n",
    );
    rejects(
        "fix_fn_slice_param.lang",
        "import /fmt/raw as out;\n\
         fn apply(f: fn([i64]) -> void, x: i64) -> void { out::write_i64(x); }\n\
         fn main() -> void { out::write_i64(1); }\n",
    );
}

#[test]
fn vacant_requires_an_exclusive_reference() {
    rejects(
        "fix_vacant_shared_decl.lang",
        "import /fmt/raw as out;\n\
         fn f(vacant x: &i64) -> Result<void, void> { Result::Ok(()) }\n\
         fn main() -> void { out::write_bytes(\"ok\\n\"); }\n",
    );
    rejects(
        "fix_vacant_shared_type.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @f: fn(vacant &i64) -> Result<void, void>;\n\
             out::write_i64(1);\n\
         }\n",
    );
}

#[test]
fn out_of_range_float_literals_are_rejected() {
    rejects(
        "fix_float_f32_finite.lang",
        "fn main() -> void { let x: f32 = 1e39; }\n",
    );
    rejects(
        "fix_float_f64_infinite.lang",
        "import /fmt/raw as out; fn main() -> void { let x: f64 = 1e999999999; out::write_i64(1); }\n",
    );
}

#[test]
fn unary_minus_rejects_unsigned_operands() {
    rejects(
        "fix_neg_unsigned.lang",
        "fn main() -> void { let x: u8 = 5; let y: u8 = -x; }\n",
    );
    rejects(
        "fix_neg_unsigned_param.lang",
        "fn g(x: u8) -> void { let y: u8 = -x; } fn main() -> void { }\n",
    );
    rejects(
        "fix_neg_unsigned_return.lang",
        "fn f() -> u8 { 5 } fn main() -> void { let y: u8 = -f(); }\n",
    );
    rejects(
        "fix_neg_unsigned_cast.lang",
        "fn main() -> void { let y: i64 = -(1 as u8) as i64; }\n",
    );
    accepts(
        "fix_neg_signed.lang",
        "fn main() -> void { let x: i64 = 5; let y: i64 = -x; let z: f64 = -1.5; }\n",
    );
}

#[test]
fn box_is_not_indexable() {
    rejects(
        "fix_box_index.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let b = boxed([1, 2]);\n\
             let a = move b[0];\n\
             let x: Array<i64> = move a;\n\
             out::write_i64(len(&x[..]) as i64);\n\
             out::write_bytes(\"\\n\");\n\
         }\n",
    );
}

#[test]
fn generic_callable_values_preserve_vacancy_contracts() {
    rejects(
        "fix_vacancy_holder_direct.lang",
        "struct Holder<F> { f: F; }\n\
         enum E { Bad }\n\
         fn vac(vacant p: &mut i64) -> Result<void, E> { Result::Err(E::Bad) }\n\
         fn main() -> void {\n\
             let h: Holder<fn(&mut i64) -> Result<void, E>> = Holder { f: vac };\n\
             drop h;\n\
         }\n",
    );
    accepts(
        "fix_vacancy_holder_vacant.lang",
        "struct Holder<F> { f: F; }\n\
         enum E { Bad }\n\
         fn vac(vacant p: &mut i64) -> Result<void, E> { Result::Err(E::Bad) }\n\
         fn main() -> void {\n\
             let h: Holder<fn(vacant &mut i64) -> Result<void, E>> = Holder { f: vac };\n\
             drop h;\n\
         }\n",
    );
    accepts(
        "fix_vacancy_holder_plain.lang",
        "struct Holder<F> { f: F; }\n\
         fn plain(p: &mut i64) -> i64 { *p }\n\
         fn main() -> void {\n\
             let h: Holder<fn(&mut i64) -> i64> = Holder { f: plain };\n\
             drop h;\n\
         }\n",
    );
}
