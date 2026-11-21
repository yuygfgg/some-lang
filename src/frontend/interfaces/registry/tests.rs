use super::*;
use crate::frontend::{parse_source, token::PrimitiveType};
use crate::ids::FileId;

fn parsed(s: &str) -> File {
    let p = parse_source(FileId::from_u32(0), s);
    assert!(p.diagnostics.is_empty(), "{:?}", p.diagnostics);
    p.file
}
fn setup(s: &str) -> Registry {
    Registry::collect(&parsed(s)).unwrap()
}
fn i64_ty() -> Type {
    Type {
        kind: TypeKind::Primitive(PrimitiveType::I64),
        span: Span::synthetic(),
        vacant: false,
    }
}
fn params(file: &File, name: &str) -> Vec<GenericParam> {
    file.items
        .iter()
        .find_map(|i| match &i.kind {
            ItemKind::Fn(f) if f.name == name => Some(f.generics.clone()),
            _ => None,
        })
        .unwrap()
}
fn reject(s: &str, needle: &str) {
    let err = Registry::collect(&parsed(s))
        .err()
        .expect("declaration must be rejected");
    assert!(err.iter().any(|e| e.message.contains(needle)), "{err:?}");
}

#[test]
fn hidden_outputs_follow_aliases_and_preserve_public_arity() {
    let program = parsed(
        r#"
        interface<I -> Item> fn next(i:&mut I) -> Option<Item>;
        interface Iterator<A> = next<A>;
        impl next<i64>(i:&mut Counter) { Option::None }
        fn consume<I:Iterator<Yield = _>>(i:&mut I) -> Option<Yield> { next(i) }
    "#,
    );
    let r = Registry::collect(&program).unwrap();
    let mut env = Bindings::from([("I".into(), named("Counter", Span::synthetic()))]);
    r.check_bounds(&params(&program, "consume"), &mut env, Span::synthetic())
        .unwrap();
    assert!(same_type(&env["Yield"], &i64_ty()));
    let generic = params(&program, "consume");
    let (_, solved) = r
        .select_in(
            "next",
            &[Some(named("I", Span::synthetic())), None],
            &generic,
            Span::synthetic(),
        )
        .unwrap();
    assert_eq!(types::bare_name(&solved[1]), Some("Yield"));
}

#[test]
fn unconstrained_or_conflicting_functional_dependencies_fail_at_declaration() {
    reject(
        "interface<T -> V> fn make(t:T)->V; impl<T,U> make<U>(t:T)->U { abort() }",
        "not fixed",
    );
    reject("interface<T -> V> fn make(t:T)->V; impl make<u8>(t:i64)->u8 {0} impl make<bool>(t:i64)->bool {true}","conflicting determined");
    reject(
        "interface<T,U> fn make(t:T)->U; fn f<T:make<V = _>>(x:T)->void {}",
        "not fixed",
    );
    reject(
        "interface<T> fn f(t:T)->void; impl f(t:i64) {} impl f(x:i64) {}",
        "duplicate impl",
    );
}

#[test]
fn negative_evidence_is_distinct_from_masking_or_ambiguity() {
    let file = parsed(
        r#"
        interface<T> fn read(x:&T)->void;
        interface<T> fn seek(x:&T)->void;
        interface Both = read + seek;
        interface ReadOnly = Both - seek;
        impl read(x:&i64){}
        impl seek(x:&i64){}
        fn masked<T:ReadOnly>(x:T)->void {}
        fn absent<T:read + !seek>(x:T)->void {}
    "#,
    );
    let r = Registry::collect(&file).unwrap();
    let mut env = Bindings::from([("T".into(), i64_ty())]);
    r.check_bounds(&params(&file, "masked"), &mut env, file.span)
        .unwrap();
    assert!(r
        .check_bounds(&params(&file, "absent"), &mut env, file.span)
        .unwrap_err()
        .message
        .contains("negative bound"));
    let file = parsed(
        r#"
        interface<T> fn a(x:T)->void;
        interface<T> fn b(x:T)->void;
        interface<T> fn tagged(x:T)->void;
        impl a(x:i64){}
        impl b(x:i64){}
        impl<T:a> tagged(x:T){}
        impl<T:b> tagged(x:T){}
        fn f<T:!tagged>(x:T)->void {}
    "#,
    );
    let r = Registry::collect(&file).unwrap();
    assert!(r
        .check_bounds(&params(&file, "f"), &mut env, file.span)
        .unwrap_err()
        .message
        .contains("ambiguous"));
}

#[test]
fn a_negative_obligation_on_a_type_parameter_needs_a_declared_bound() {
    let file = parsed(
        r#"
        interface<T> fn tag(value: &T) -> void;
        impl tag(value: &i64) {}
        fn require_absent<T: !tag>(value: &T) -> void {}
        fn unknown<X>(value: &X) -> void {}
        fn guaranteed<X: !tag>(value: &X) -> void {}
        "#,
    );
    let registry = Registry::collect(&file).unwrap();
    let required = params(&file, "require_absent");
    let check = |ty, caller: &str| {
        let mut env = Bindings::from([("T".into(), ty)]);
        registry.check_bounds_in(&required, &mut env, &params(&file, caller), file.span)
    };
    assert!(check(named("X", file.span), "unknown").is_err());
    check(named("X", file.span), "guaranteed").unwrap();
    let boolean = Type {
        kind: TypeKind::Primitive(PrimitiveType::Bool),
        ..i64_ty()
    };
    check(boolean, "unknown").unwrap();
    assert!(check(i64_ty(), "guaranteed")
        .unwrap_err()
        .message
        .contains("negative bound"));
}

#[test]
fn recursive_bounds_terminate_with_a_diagnostic() {
    let r = setup("interface<T> fn mark(x:T)->void; impl<T:mark> mark(x:T) {}");
    let err = r
        .select("mark", &[Some(i64_ty())], Span::synthetic())
        .err()
        .unwrap();
    assert!(err.message.contains("cyclic"), "{err:?}");
    reject("interface A = B; interface B = A;", "cyclic");
}

#[test]
fn trusted_impls_and_operation_bounds_are_checked_even_without_calls() {
    reject(
        "unsafe interface<T> fn tag(t:T)->void; impl tag(t:i64){}",
        "requires an unsafe impl",
    );
    reject(
        "interface<T> fn tag(t:T)->void; unsafe impl tag(t:i64){}",
        "requires an unsafe interface",
    );
    reject("interface<T> fn tag(t:T)->void; interface<T:tag> fn use_tag(t:T)->void; impl use_tag(t:i64){}", "no matching impl");
    setup("interface<T> fn tag(t:T)->void; interface<T:tag> fn use_tag(t:T)->void; impl use_tag(t:i64){} impl tag(t:i64){}");
}

#[test]
fn a_generic_impl_can_take_its_output_from_another_functional_dependency() {
    let r = setup(
        r#"
        interface<I -> T> fn read(i:&I)->T;
        interface<I -> T> fn peek(i:&I)->T;
        impl read<i64>(i:&Counter)->i64 { 1 }
        impl<I:read<Out = _>> peek<Out>(i:&I)->Out { read(i) }
    "#,
    );
    let out = r
        .select(
            "peek",
            &[Some(named("Counter", Span::synthetic())), None],
            Span::synthetic(),
        )
        .unwrap();
    assert!(same_type(&out.arguments[1], &i64_ty()));
}

#[test]
fn receiver_and_an_additional_input_jointly_determine_the_result() {
    let r=setup("interface<F, In -> Out> fn apply(f:F, x:In)->Out; impl apply<bool,i64>(f:i64,x:bool)->i64 {0} impl apply<i64,bool>(f:i64,x:i64)->bool {true}");
    let selection = r
        .select(
            "apply",
            &[Some(i64_ty()), Some(i64_ty()), None],
            Span::synthetic(),
        )
        .unwrap();
    assert!(matches!(
        selection.arguments[2].kind,
        TypeKind::Primitive(PrimitiveType::Bool)
    ));
}
