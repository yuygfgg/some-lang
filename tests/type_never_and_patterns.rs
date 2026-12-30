//! Adversarial type-system and lowering regressions.
//!
//! These tests drive the source pipeline directly. Cases that only exercise
//! inference/lowering/finalization use `compile_source`; executable cases also
//! run the checked MIR. A few callable cases are lowered correctly but remain
//! blocked by the abstract capability pass, so they intentionally assert only
//! the type/lowering portion.

#[path = "support/program.rs"]
pub mod program;

use program::{compile, run};
use some_lang::diagnostic::{DiagnosticCode, TypeCode};
use some_lang::driver::compile_source;

fn assert_type_rejection(name: &str, source: &str, needle: &str) {
    let diagnostics = compile_source(name, source).expect_err("expected a type rejection");
    assert!(
        diagnostics.iter().any(|diagnostic| {
            matches!(diagnostic.code, DiagnosticCode::Type(TypeCode::Mismatch))
                && diagnostic.message.contains(needle)
        }),
        "{diagnostics:?}"
    );
}

#[test]
fn float_match_patterns_compare_at_scrutinee_precision() {
    let source = "import /fmt/raw as out; fn main() -> void { let x: f32 = 16777216.0; match (x) { 16777216.0 => out::write_i64(1), 16777217.0 => out::write_i64(2), _ => {}, } }";
    assert_type_rejection("rounded_f32_patterns.lang", source, "unreachable match arm");
    assert_eq!(
        run("distinct_f64_patterns.lang", &source.replace("f32", "f64")),
        b"1"
    );
}

#[test]
fn distinct_f32_patterns_can_round_to_the_same_f64() {
    let source = r#"
        fn main() -> void {
            let x: f32 = 1.00000011920928955078125;
            match (x) {
                1.000000059604644775390625 => abort(),
                1.000000059604644775390626 => {},
                _ => abort(),
            }
        }
    "#;
    run("distinct_f32_patterns.lang", source);
    assert_type_rejection(
        "rounded_f64_patterns.lang",
        &source.replace("f32", "f64"),
        "unreachable match arm",
    );
}

#[test]
fn never_is_bottom_at_value_sinks() {
    compile(
        "never_sinks.lang",
        "import /fmt/raw as out;\n\
         fn stop() -> never { abort() }\n\
         fn take(x: i64) -> i64 { x }\n\
         struct P { x: i64; y: i64; }\n\
         fn f(c: bool) -> i64 { let x: i64 = if (c) { 1 } else { return 2; }; x }\n\
         fn g() -> i64 { stop() }\n\
         fn main() -> void {\n\
             let p = P { x: stop(), y: 1 };\n\
             let a: [i64; 2] = [stop(), 2];\n\
             let c: i64 = take(stop());\n\
             let x: i64 = stop();\n\
             let m: i64 = match (true) { true => abort(), false => 1 };\n\
             out::write_i64(f(true));\n\
         }\n",
    );
}

#[test]
fn never_branches_execute_the_continuing_arm() {
    assert_eq!(
        run(
            "never_branch.lang",
            "import /fmt/raw as out;\n\
             fn f(c: bool) -> i64 {\n\
                 let x: i64 = if (c) { 1 } else { return 2; };\n\
                 x\n\
             }\n\
             fn main() -> void { out::write_i64(f(true)); out::write_i64(f(false)); }\n",
        ),
        b"12"
    );
}

#[test]
fn numeric_operator_constraints_use_the_concrete_operand_type() {
    assert_eq!(
        run(
            "numeric_unify.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let a: i8 = 10;\n\
                 if (a < 20) { out::write_i64(1); } else { out::write_i64(0); }\n\
                 let b = a + 2;\n\
                 out::write_i64(b as i64);\n\
                 let f: f32 = 1.5;\n\
                 if (f < 2.0) { out::write_i64(2); } else { out::write_i64(0); }\n\
                 let arr: [u8; 2] = [10, 20];\n\
                 let c = arr[0] + 2;\n\
                 out::write_i64(c as i64);\n\
             }\n",
        ),
        b"112212"
    );
}

#[test]
fn numeric_mixed_widths_have_no_implicit_conversion() {
    assert_type_rejection(
        "mixed_arith.lang",
        "fn main() -> void { let a: i8 = 1; let b: i16 = 2; let c = a + b; }\n",
        "type mismatch",
    );
    assert_type_rejection(
        "mixed_compare.lang",
        "fn main() -> void { let a: i8 = 1; let b: i16 = 2; let c = a < b; }\n",
        "type mismatch",
    );
}

#[test]
fn boolean_equality_type_checks_and_runs_but_ordering_is_rejected() {
    assert_eq!(
        run(
            "bool_eq.lang",
            "import /fmt/raw as out;\n\
             fn eq(a: bool, b: bool) -> bool { a == b }\n\
             fn main() -> void {\n\
                 if (true == false) { out::write_i64(9); } else { out::write_i64(0); }\n\
                 if (true != false) { out::write_i64(1); } else { out::write_i64(9); }\n\
                 if (eq(true, true)) { out::write_i64(2); } else { out::write_i64(9); }\n\
             }\n",
        ),
        b"012"
    );
    assert_type_rejection(
        "bool_lt.lang",
        "import /fmt/raw as out; fn main() -> void { if (true < false) { out::write_i64(1); } }\n",
        "not numeric",
    );
}

#[test]
fn nested_and_product_pattern_coverage_is_recursive() {
    assert_eq!(
        run(
            "tuple_exhaustive.lang",
            "import /fmt/raw as out;\n\
             fn f(t: (bool, bool)) -> i64 {\n\
                 match (t) {\n\
                     (true, true) => 1, (true, false) => 2,\n\
                     (false, true) => 3, (false, false) => 4,\n\
                 }\n\
             }\n\
             fn main() -> void { out::write_i64(f((false, false))); }\n",
        ),
        b"4"
    );
    assert_type_rejection(
        "option_bool_missing.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let o: Option<bool> = Option::Some(false);\n\
             let x = match (o) { Option::Some(true) => 1, Option::None => 0 };\n\
             out::write_i64(x);\n\
         }\n",
        "non-exhaustive match",
    );
    assert_type_rejection(
        "custom_bool_missing.lang",
        "import /fmt/raw as out;\n\
         enum E { A(bool), B }\n\
         fn main() -> void {\n\
             let e = E::A(false);\n\
             let x = match (move e) { E::A(true) => 1, E::B => 0 };\n\
             out::write_i64(x);\n\
         }\n",
        "non-exhaustive match",
    );
    compile(
        "option_bool_full.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let o: Option<bool> = Option::Some(false);\n\
             let x = match (o) {\n\
                 Option::Some(true) => 1,\n\
                 Option::Some(false) => 2,\n\
                 Option::None => 0,\n\
             };\n\
             out::write_i64(x);\n\
         }\n",
    );
}

#[test]
fn fully_covered_wildcard_and_nested_arms_are_unreachable() {
    assert_type_rejection(
        "wildcard_after_bool.lang",
        "import /fmt/raw as out;\n\
         fn f(b: bool) -> i64 { match (b) { true => 1, false => 0, _ => 3 } }\n\
         fn main() -> void { out::write_i64(f(true)); }\n",
        "unreachable match arm",
    );
    assert_type_rejection(
        "nested_unreachable.lang",
        "import /fmt/raw as out;\n\
         enum O { Some((i64, i64)), None }\n\
         fn f(o: O) -> i64 {\n\
             match (move o) {\n\
                 O::Some((0, _)) => 1,\n\
                 O::Some((_, _)) => 2,\n\
                 O::None => 0,\n\
                 O::Some((0, 3)) => 5,\n\
             }\n\
         }\n\
         fn main() -> void { out::write_i64(f(O::None)); }\n",
        "unreachable match arm",
    );
}

#[test]
fn literal_patterns_must_match_the_scrutinee_type() {
    assert_type_rejection(
        "bool_pattern_on_int.lang",
        "fn main() -> void { let x: i64 = 0; let y = match (x) { true => 1, _ => 2 }; }\n",
        "Boolean literal pattern",
    );
    assert_type_rejection(
        "string_pattern_on_slice.lang",
        "fn main() -> void { let s: &[u8] = \"a\"; let x = match (s) { \"a\" => 1, _ => 0 }; }\n",
        "string and byte literal patterns",
    );
}

#[test]
fn closure_values_satisfy_expected_function_shapes_during_lowering() {
    compile(
        "closure_coercion.lang",
        "import /fmt/raw as out;\n\
         struct Holder { f: fn(i64) -> i64; }\n\
         fn apply(f: fn(i64) -> i64, v: i64) -> i64 { f(v) }\n\
         fn pick(flag: bool) -> fn(i64) -> i64 {\n\
             if (flag) { |x: i64| x + 1 } else { |x: i64| x * 2 }\n\
         }\n\
         fn main() -> void {\n\
             let a: fn(i64) -> i64 = |v: i64| v + 1;\n\
             let h = Holder { f: |v: i64| v + 1 };\n\
             let fs: [fn(i64) -> i64; 2] = [move a, move h.f];\n\
             let y = apply(|v| v + 1, 2);\n\
             out::write_i64(fs[0](4));\n\
         }\n",
    );
}

#[test]
fn callable_arrays_branches_and_record_fields_run() {
    assert_eq!(
        run(
            "callable_array.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let a: fn(i64) -> i64 = |v: i64| v + 1;\n\
                 let b: fn(i64) -> i64 = |v: i64| v - 1;\n\
                 let fs: [fn(i64) -> i64; 2] = [move a, move b];\n\
                 out::write_i64(fs[0](4));\n\
             }\n",
        ),
        b"5"
    );
    assert_eq!(
        run(
            "callable_branch.lang",
            "import /fmt/raw as out;\n\
             fn pick(flag: bool) -> fn(i64) -> i64 {\n\
                 if (flag) { |x: i64| x + 1 } else { |x: i64| x * 2 }\n\
             }\n\
             fn main() -> void { out::write_i64(pick(true)(5)); }\n",
        ),
        b"6"
    );
}

#[test]
fn closure_copyability_follows_environment_fields() {
    assert_eq!(
        run(
            "closure_copy.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let f = |v: i64| v + 1;\n\
                 let g = f;\n\
                 out::write_i64(f(2));\n\
                 out::write_i64(g(2));\n\
             }\n",
        ),
        b"33"
    );
    // A scalar capture is type-copyable; the concrete runtime still refuses to
    // copy a non-empty closure environment, so this stage checks lowering.
    compile(
        "closure_scalar_copy.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let offset: i64 = 10;\n\
             let f = |v: i64| v + offset;\n\
             let g = f;\n\
             out::write_i64(g(2));\n\
         }\n",
    );
    assert_type_rejection(
        "closure_move_capture.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let a: Array<i64> = [1];\n\
             let f = || with (x = move a) { len(&x[..]) };\n\
             let g = f;\n\
             out::write_i64(g() as i64);\n\
         }\n",
        "move required",
    );
}

#[test]
fn generic_turbofish_accepts_rigid_parameters() {
    assert_eq!(
        run(
            "turbofish.lang",
            "import /fmt/raw as out;\n\
             fn identity<T>(@x: T) -> T { move x }\n\
             fn wrap<T>(@x: T) -> T { identity::<T>(move x) }\n\
             fn main() -> void { let y = wrap(5); out::write_i64(y); }\n",
        ),
        b"5"
    );
}

#[test]
fn named_function_items_are_callable_values() {
    assert_eq!(
        run(
            "function_item_join.lang",
            "import /fmt/raw as out;
             fn inc(x: i64) -> i64 { x + 1 }
             fn main() -> void { let f = if (true) { inc } else { inc }; out::write_i64(f(4)); }",
        ),
        b"5",
    );
    assert_eq!(
        run(
            "function_item.lang",
            "import /fmt/raw as out;\n\
             fn inc(v: i64) -> i64 { v + 1 }\n\
             fn main() -> void { let f = inc; out::write_i64(f(2)); }\n",
        ),
        b"3"
    );
    assert_eq!(
        run(
            "function_item_param.lang",
            "import /fmt/raw as out;\n\
             fn inc(v: i64) -> i64 { v + 1 }\n\
             fn apply(f: fn(i64) -> i64, v: i64) -> i64 { f(v) }\n\
             fn main() -> void { out::write_i64(apply(inc, 2)); }\n",
        ),
        b"3"
    );
    // Named function values must keep their signature through copies and when
    // returned from a function, exactly like the synthetic empty-environment
    // closure that represents them during lowering.
    assert_eq!(
        run(
            "function_item_copy_return.lang",
            "import /fmt/raw as out;\n\
             fn inc(v: i64) -> i64 { v + 1 }\n\
             fn pick() -> fn(i64) -> i64 { inc }\n\
             fn apply(f: fn(i64) -> i64, v: i64) -> i64 { f(v) }\n\
             fn main() -> void {\n\
                 let g = inc;\n\
                 let h = g;\n\
                 let a = g(1);\n\
                 let b = h(2);\n\
                 out::write_i64(a);\n\
                 out::write_i64(b);\n\
                 let p = pick();\n\
                 out::write_i64(p(4));\n\
                 out::write_i64(apply(h, 5));\n\
             }\n",
        ),
        b"2356"
    );
}

#[test]
fn projected_temporaries_release_their_remaining_values() {
    assert_eq!(
        run(
            "borrow_temporary_owner.lang",
            "import /fmt/raw as out;
             struct Pair { x: i64; other: Box<i64>; }
             fn pair() -> Pair { Pair { x: 4, other: boxed(3) } }
             fn use_ref(r: &i64) -> void { out::write_i64(*r); }
             fn main() -> void {
                 let r = &pair().x;
                 use_ref(r); drop r;
                 let s = &*boxed(6); use_ref(s); drop s;
             }",
        ),
        b"46",
    );
    assert_eq!(
        run(
            "projected_temporaries.lang",
            "import /fmt/raw as out;
             struct Pair { r: &mut i64; x: i64; }
             fn pair(r: &mut i64) -> Pair { Pair { r: move r, x: 4 } }
             fn view(a: &mut Array<i64>) -> &mut [i64] { &mut a[..] }
             fn first(a: &mut Array<i64>) -> &mut i64 { &mut a[0] }
             fn main() -> void {
                 let @n: i64 = 1;
                 out::write_i64(pair(&mut n).x);
                 n = 5;
                 let @a: Array<i64> = [0];
                 *first(&mut a) = n;
                 view(&mut a)[0] += 2;
                 let r = &view(&mut a)[0];
                 out::write_i64(*r);
                 drop r;
                 out::write_i64(a[0]);
             }",
        ),
        b"477",
    );
}

#[test]
fn closure_can_return_a_copy_of_a_captured_shared_reference() {
    assert_eq!(
        run(
            "copy_captured_reference.lang",
            "import /fmt/raw as out;
            fn main() -> void {
                let a: i64 = 5;
                let f = || with (r = &a) { r };
                let r = f();
                out::write_i64(*r);
                drop r;
                out::write_i64(*f());
            }",
        ),
        b"55",
    );
    assert_eq!(
        run(
            "detached_callable_result.lang",
            "import /fmt/raw as out;
             fn pick(r: &i64) -> &i64 { r }
             fn main() -> void {
                let a = 5;
                let f = || with (r = &a) { r };
                let s = f(); drop f; out::write_i64(*s); drop s;
                let p = if (true) { pick } else { pick };
                let t = p(&a); drop p; out::write_i64(*t);
             }",
        ),
        b"55",
    );
}

#[test]
fn variant_patterns_accept_inferred_generic_payloads_and_multiple_fields() {
    assert_eq!(
        run(
            "variant_inferred_record.lang",
            "import /fmt/raw as out;\n\
             struct R { v: i64; }\n\
             enum E<T> { A(T), B }\n\
             fn main() -> void {\n\
                 let e = E::A(R { v: 5 });\n\
                 let x = match (e) { E::A(R { v }) => v, E::B => 0 };\n\
                 out::write_i64(x);\n\
             }\n",
        ),
        b"5"
    );
    assert_eq!(
        run(
            "variant_multi_field.lang",
            "import /fmt/raw as out;\n\
             struct P { a: i64; b: i64; }\n\
             enum E<T> { A(T, T), B }\n\
             fn f(e: E<P>) -> i64 {\n\
                 match (move e) {\n\
                     E::A(P { a, b: _ }, P { a: c, b: _ }) => a + c,\n\
                     E::B => 0,\n\
                 }\n\
             }\n\
             fn main() -> void {\n\
                 out::write_i64(f(E::A(P { a: 1, b: 2 }, P { a: 3, b: 4 })));\n\
             }\n",
        ),
        b"4"
    );
    // A generic payload instantiated to `Result` still carries the concrete
    // variant shape during pattern checking. The capability pass is outside
    // this regression's scope, so only type/lowering acceptance is asserted.
    compile(
        "variant_generic_result.lang",
        "enum E<T> { A(T), B }\n\
         fn f(e: E<Result<i64, i64>>) -> i64 {\n\
             match (move e) {\n\
                 E::A(Result::Ok(v)) => v,\n\
                 E::A(Result::Err(_)) => 1,\n\
                 E::B => 0,\n\
             }\n\
         }\n\
         fn main() -> void { }\n",
    );
}

#[test]
fn unbox_preserves_the_generator_frame_for_resume() {
    assert_eq!(
        run(
            "unbox_frame.lang",
            "import /fmt/raw as out;\n\
             gen counter(n: i64) -> i64 {\n\
                 let @i: i64 = 0;\n\
                 while (i < n) { yield i; i += 1; }\n\
             }\n\
             fn main() -> void {\n\
                 let @b = boxed(counter(3));\n\
                 match (next(&mut *b)) {\n\
                     Option::Some(v) => { out::write_i64(v); },\n\
                     Option::None => { return; },\n\
                 }\n\
                 let @f = unbox(move b);\n\
                 match (next(&mut f)) {\n\
                     Option::Some(v) => { out::write_i64(v); },\n\
                     Option::None => { },\n\
                 }\n\
             }\n",
        ),
        b"01"
    );
}

#[test]
fn partial_closure_capture_initialization_cleans_up() {
    assert_eq!(
        run(
            "partial_capture.lang",
            "import /fmt/raw as out;\n\
             enum E { Bad }\n\
             fn bad() -> Result<i64, E> { Result::Err(E::Bad) }\n\
             fn f() -> Result<void, E> {\n\
                 let @x: i64 = 1;\n\
                 let c = |v: i64| with (a = &mut x, b = bad()?) { let _ = v; };\n\
                 drop c;\n\
                 Result::Ok(())\n\
             }\n\
             fn main() -> void {\n\
                 match (f()) {\n\
                     Result::Ok(()) => { out::write_i64(1); },\n\
                     Result::Err(E::Bad) => { out::write_i64(2); },\n\
                 }\n\
             }\n",
        ),
        b"2"
    );
}

#[test]
fn box_deref_places_lower_with_the_pointee_type() {
    // Analysis currently rejects some boxed-place capability transitions; the
    // source types and lowered place projections are still checked here.
    compile(
        "box_places.lang",
        "import /fmt/raw as out;\n\
         fn read() -> i64 { let b = boxed(5); *b }\n\
         fn write() -> void { let @b = boxed(5); *b = 7; out::write_i64(*b); }\n\
         fn moving() -> void { let b = boxed([1, 2]); let a = move *b; out::write_i64(len(&a[..]) as i64); }\n\
         fn borrowing() -> void { let b = boxed([1, 2]); out::write_i64(len(&(*b)[..]) as i64); }\n\
         fn main() -> void { out::write_i64(read()); }\n",
    );
}
