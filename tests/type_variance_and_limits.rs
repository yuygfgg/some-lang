//! Regressions for the second confirmed type-checking defect batch.

#[path = "support/program.rs"]
pub mod program;

use program::checked as accepts;
use some_lang::diagnostic::DiagnosticCode;
use some_lang::driver::{classify_diagnostics, compile_source, EXIT_USAGE_IO_RESOURCE_LIMIT};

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
fn diverging_branches_infer_never_and_concrete_values_cannot_initialize_never() {
    for expression in [
        "if (true) { abort() } else { abort() }",
        "match (true) { true => abort(), false => abort(), }",
    ] {
        accepts(
            "diverging_branches.lang",
            &format!("fn main() -> void {{ let x = {expression}; }}"),
        );
    }
    for source in [
        "fn f() -> never { return; } fn main() -> void {}",
        "fn main() -> void { let n: i64 = 1; let a: [never; 1] = [n]; }",
        "struct P { x: never; } fn main() -> void { let n: i64 = 1; let p = P { x: n }; }",
    ] {
        rejects("concrete_never.lang", source);
    }
}

#[test]
fn owned_arrays_and_exclusive_references_preserve_element_types_at_calls() {
    rejects("writable_array.lang", "fn put(r: &mut Array<i64>) -> void { push(r, 1); } fn main() -> void { let @a = array::<never>(); put(&mut a); }");
    rejects(
        "fixed_closure_element.lang",
        "fn main() -> void { let f = || array::<never>(); let a: Array<i64> = f(); }",
    );
    accepts(
        "inferred_closure_element.lang",
        "fn main() -> void { let f = || array(); let a: Array<i64> = f(); }",
    );
    rejects(
        "standalone_slice_argument.lang",
        "fn main() -> void { let a = array::<[u8]>(); }",
    );
}

#[test]
fn array_siblings_and_branches_constrain_elements_before_numeric_defaulting() {
    for expression in [
        "[[1], [x]]",
        "[[x], [1]]",
        "if (true) { [x] } else { [1] }",
        "match (true) { true => [1], false => [x], }",
    ] {
        accepts(
            "array_elements.lang",
            &format!("fn main() -> void {{ let x: u8 = 3; let a = {expression}; }}"),
        );
    }
}

#[test]
fn inferred_generic_arguments_reject_standalone_slices() {
    rejects("inferred_slice_argument.lang", "fn make<T>(s: &T) -> Array<T> { array::<T>() } fn main() -> void { let a: [u8; 1] = [1]; let values = make(&a[..]); }");
}

#[test]
fn named_function_values_apply_variance_at_each_nested_parameter() {
    accepts("nested_parameter.lang", "fn f(g: fn(never) -> i64) -> i64 { 1 } fn main() -> void { let h: fn(fn(i64) -> i64) -> i64 = f; drop h; }");
    rejects("nested_parameter_reverse.lang", "fn f(g: fn(i64) -> i64) -> i64 { 1 } fn main() -> void { let h: fn(fn(never) -> i64) -> i64 = f; drop h; }");
}

#[test]
fn decimal_f32_literals_may_round_to_the_maximum_finite_value() {
    accepts(
        "finite_f32.lang",
        "fn main() -> void { let x: f32 = 3.4028235e38; }",
    );
    rejects(
        "infinite_f32.lang",
        "fn main() -> void { let x: f32 = 3.402824e38; }",
    );
    // The overflow midpoint is 2^128 - 2^103. Both inputs round to it in f64.
    accepts(
        "below_f32_overflow.lang",
        "fn main() -> void { let x: f32 = 340282356779733661637539395458142568447.0; }",
    );
    rejects(
        "at_f32_overflow.lang",
        "fn main() -> void { let x: f32 = 340282356779733661637539395458142568448.0; }",
    );
}

#[test]
fn callable_parameters_preserve_the_element_type_of_a_wrapped_array() {
    rejects(
        "wrapped_array_parameter.lang",
        r#"
struct Bag<T> { items: Array<T>; }
fn fill(@b: Bag<i64>) -> void { push(&mut b.items, 1); }
fn main() -> void {
    let f: fn(Bag<never>) -> void = fill;
    drop f;
}"#,
    );
}

#[test]
fn nested_never_parameter_is_contravariant() {
    // An expected bottom parameter is safe to pass to a callable accepting a
    // wider parameter, even when the bottom is nested in a larger shape.
    accepts(
        "fix2_nested_never_tuple.lang",
        "fn f(x: (bool, i64)) -> i64 { 1 }\n\
         fn main() -> void {\n\
             let g: fn((never, i64)) -> i64 = f;\n\
             drop g;\n\
         }\n",
    );
    accepts(
        "fix2_nested_never_option.lang",
        "fn f(x: Option<bool>) -> i64 { 1 }\n\
         fn main() -> void {\n\
             let g: fn(Option<never>) -> i64 = f;\n\
             drop g;\n\
         }\n",
    );
    accepts(
        "fix2_nested_never_ref.lang",
        "fn f(x: &bool) -> i64 { 1 }\n\
         fn main() -> void {\n\
             let g: fn(&never) -> i64 = f;\n\
             drop g;\n\
         }\n",
    );
}

#[test]
fn nested_never_parameter_reverse_is_rejected() {
    // A callable that only accepts bottom cannot be used where a caller may
    // supply a real value, even when the bottom is nested.
    rejects(
        "fix2_nested_never_reverse_tuple.lang",
        "fn stop(x: (never, i64)) -> i64 { 1 }\n\
         fn main() -> void {\n\
             let g: fn((bool, i64)) -> i64 = stop;\n\
             drop g;\n\
         }\n",
    );
    rejects(
        "fix2_nested_never_reverse_option.lang",
        "fn stop(x: Option<never>) -> i64 { 1 }\n\
         fn main() -> void {\n\
             let g: fn(Option<bool>) -> i64 = stop;\n\
             drop g;\n\
         }\n",
    );
    rejects(
        "fix2_nested_never_reverse_ref.lang",
        "fn stop(x: &never) -> i64 { 1 }\n\
         fn main() -> void {\n\
             let g: fn(&bool) -> i64 = stop;\n\
             drop g;\n\
         }\n",
    );
}

#[test]
fn top_level_never_parameter_controls_are_unchanged() {
    accepts(
        "fix2_top_level_never_accept.lang",
        "fn value(x: i64) -> i64 { x }\n\
         fn main() -> void { let f: fn(never) -> i64 = value; drop f; }\n",
    );
    rejects(
        "fix2_top_level_never_reject.lang",
        "fn stop(x: never) -> i64 { abort() }\n\
         fn main() -> void { let f: fn(i64) -> i64 = stop; drop f; }\n",
    );
}

#[test]
fn inference_constraint_limit_is_a_resource_limit() {
    let elements = vec!["1"; 50_000].join(", ");
    let source = format!("fn main() -> void {{ let a: Array<i64> = [{elements}]; drop a; }}");
    let diagnostics =
        compile_source("fix2_constraint_limit.lang", &source).expect_err("expected incomplete");
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::ResourceLimit(_))),
        "{diagnostics:?}"
    );
    assert!(
        diagnostics
            .iter()
            .all(|diagnostic| !matches!(diagnostic.code, DiagnosticCode::Type(_))),
        "{diagnostics:?}"
    );
    assert_eq!(
        classify_diagnostics(&diagnostics),
        EXIT_USAGE_IO_RESOURCE_LIMIT
    );
}

#[test]
fn owned_array_elements_are_invariant_inside_callable_parameters() {
    rejects(
        "owned_array_elements_are_invariant_inside_callable_parameters.lang",
        r#"import /fmt/raw as out;
fn fill(o: Option<Array<i64>>) -> i64 {
    let @inner: Array<i64> = match (move o) {
        Option::Some(a) => move a,
        Option::None => array::<i64>(),
    };
    push(&mut inner, 5);
    len(&inner[..]) as i64
}
fn call(g: fn(Option<Array<never>>) -> i64, arg: Option<Array<never>>) -> i64 { g(move arg) }
fn main() -> void {
    let arg: Option<Array<never>> = Option::Some(array::<never>());
    out::write_i64(call(fill, move arg));
    out::write_bytes("\n");
}"#,
    );
}
