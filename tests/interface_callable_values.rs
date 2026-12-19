use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{check_main, compile_source, execute_checked};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

fn run(source: &str, expected: &[u8]) {
    let compiled = compile_source("callable.lang", source).unwrap();
    let checked = check_main(compiled, &AnalysisLimits::default()).unwrap();
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => assert_eq!(output, expected),
        other => panic!("expected normal return, got {other:?}"),
    }
}

#[test]
fn function_items_select_the_implementation_from_the_expected_signature() {
    run(
        r#"
        import /fmt/raw as out;
        interface<T> fn count(x: &T) -> i64;
        impl count(x: &i64) { *x + 1 }
        impl count(x: &bool) { if (*x) { 10 } else { 0 } }
        fn counted<T: count>(x: &T) -> i64 { count(x) }
        fn invoke(f: fn(&i64) -> i64, x: &i64) -> i64 { f(x) }
        fn main() -> void {
            let a: fn(&bool) -> i64 = count;
            let b = counted::<i64>;
            let n = 4;
            let flag = true;
            out::write_i64(a(&flag)); out::write_i64(b(&n));
            out::write_i64(invoke(count, &n)); out::write_i64(invoke(counted, &n));
        }
    "#,
        b"10555",
    );
}

#[test]
fn a_callback_checks_its_type_bounds_even_when_never_called() {
    for binding in [
        "let cb = counted::<bool>;",
        "let cb: fn(&bool) -> i64 = counted;",
        "keep(counted);",
    ] {
        let source = format!(
            r#"
            interface<T> fn count(x: &T) -> i64;
            impl count(x: &i64) {{ *x }}
            fn counted<T: count>(x:&T) -> i64 {{ count(x) }}
            fn keep(f: fn(&bool)->i64) -> void {{}}
            fn main() -> void {{ {binding} }}
        "#
        );
        let errors = compile_source("bad_callback.lang", &source).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|e| e.message.contains("no matching impl")),
            "{errors:?}"
        );
    }
}

#[test]
fn inferred_function_items_respect_a_hidden_functional_dependency() {
    run(
        r#"
        import /fmt/raw as out;
        interface<I -> O> fn project(i: &I) -> O;
        impl project<i64>(i: &bool) { if (*i) { 17 } else { 0 } }
        fn project_item<I:project<Item = _>>(x:&I) -> Item { project(x) }
        fn make<I:project<Item = _>>() -> fn(&I) -> Item { project_item::<I> }
        fn main() -> void {
            let flag = true;
            let first: fn(&bool) -> i64 = project::<i64>;
            let second = make::<bool>();
            out::write_i64(first(&flag)); out::write_i64(second(&flag));
        }
    "#,
        b"1717",
    );
}

#[test]
fn callable_parameters_infer_their_type_from_a_later_argument() {
    run(
        r#"
        import /fmt/raw as out;
        interface<T> fn same(x:T)->T;
        impl same(x:i64) { x + 1 }
        impl same(x:bool) { !x }
        fn bounded<T:same>(x:T)->T { same(move x) }
        fn first<T>(f:fn(T)->T, x:T)->T { f(move x) }
        fn main()->void {
            let n=first(bounded, 7);
            out::write_i64(n);
        }
    "#,
        b"8",
    );
}

#[test]
fn dynamic_function_items_invoke_the_original_receivers() {
    run(
        r#"
        import /fmt/raw as out;
        interface<T> fn count(x: &T) -> i64;
        interface Counter = count;
        impl count(x: &i64) { *x }
        interface<T> fn advance(x: &mut T, n:i64) -> void;
        interface Mutable = advance;
        impl advance(x:&mut i64, n:i64) { *x = *x + n; }
        fn main() -> void {
            let cb: fn(&dyn Counter)->i64 = count;
            let bump: fn(&mut dyn Mutable,i64)->void = advance;
            let @x = 7;
            bump(&mut x,3);
            out::write_i64(cb(&x));
        }
    "#,
        b"10",
    );
}

#[test]
fn unconstrained_outer_generics_can_call_a_bounded_generic_with_a_blanket_impl() {
    run(
        r#"
        import /fmt/raw as out;
        interface<T> fn flag(x: &T) -> i64;
        impl<T> flag(x: &T) { 12 }
        fn checked<T:flag>(x:&T)->i64 { flag(x) }
        fn relay<X>(x:&X)->i64 { checked(x) }
        fn main()->void { let v=true; out::write_i64(relay(&v)); }
    "#,
        b"12",
    );
}

#[test]
fn unused_signatures_must_resolve_their_parameter_and_result_types() {
    for operation in [
        "interface<T> fn hidden(x:&T, n:Missing)->void;",
        "interface<T> fn hidden(x:&T)->Missing;",
    ] {
        let source = format!("{operation} fn main()->void {{}}");
        let errors = compile_source("unused_interface.lang", &source).unwrap_err();
        assert!(
            errors.iter().any(|e| e.message.contains("Missing")),
            "{errors:?}"
        );
    }
}

#[test]
fn the_operation_signature_can_return_a_type_hidden_in_its_receiver_bound() {
    let declarations = r#"
        interface<I -> O> fn project(x:&I)->O;
        interface<I:project<Output = _>> fn doubled(x:&I)->Output;
        impl project<i64>(x:&bool) { 3 }
    "#;
    for result in ["", "->i64"] {
        run(
            &format!(
                r#"import /fmt/raw as out;
            {declarations}
            impl doubled(x:&bool) {result} {{ 6 }}
            fn main()->void {{
                let flag=true;
                let f:fn(&bool)->i64=doubled;
                out::write_i64(f(&flag)); out::write_i64(doubled(&flag));
            }}"#
            ),
            b"66",
        );
    }
    let bad = format!("{declarations} impl doubled(x:&bool)->bool {{ true }} fn main()->void {{}}");
    assert!(compile_source("conflicting_hidden.lang", &bad).is_err());
}

#[test]
fn type_arguments_used_only_in_bounds_still_undergo_name_and_arity_checks() {
    for (item, message) in [
        ("fn unused<T:cast<Missing>>(x:&T)->void {}", "Missing"),
        (
            "interface MyCast = cast<Array<bool,i64>>;",
            "generic argument",
        ),
        ("impl cast<Missing>(x:&i64) {}", "Missing"),
        (
            "interface MyCast<X:cast<bool>> = cast<X>;",
            "alias parameters cannot have bounds",
        ),
    ] {
        let source = format!("interface<T,O> fn cast(x:&T)->void; {item} fn main()->void {{}}");
        let err = compile_source("type_only_bound.lang", &source).unwrap_err();
        assert!(err.iter().any(|e| e.message.contains(message)), "{err:?}");
    }
}
