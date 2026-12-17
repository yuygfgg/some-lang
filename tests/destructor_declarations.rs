use some_lang::driver::{compile_file, compile_source};
use some_lang::source::SourceMap;
use some_lang::types::{is_copyable_shape, type_requires_cleanup, TypeKind};

#[test]
fn forward_generic_destructor_resolves_to_a_normal_body() {
    let program = compile_source(
        "generic.lang",
        "
        drop<B, A>(p: &mut Pair<A, B>) { observe(&(*p).head); }
        struct Pair<X, Y> { head: X; tail: Y; }
        fn observe<T>(p: &T) -> void {}
        fn main() -> void {}
    ",
    )
    .unwrap();
    let definitions = &program.definitions;
    let pair = definitions.type_def_id("Pair").unwrap();
    let destructor = definitions.destructor(pair).unwrap();
    assert!(program.body_of.contains_key(&destructor));
    let value = definitions
        .values()
        .find(|v| v.def_id == destructor)
        .unwrap();
    let names: Vec<_> = value
        .generics
        .iter()
        .map(|g| definitions.symbol_name(g.name).unwrap())
        .collect();
    assert_eq!(names, ["A", "B"]);
    let TypeKind::Reference { target, .. } = program.types.get(value.params[0].ty).unwrap() else {
        panic!()
    };
    assert!(!is_copyable_shape(definitions, &program.types, *target));
    assert!(type_requires_cleanup(definitions, &program.types, *target));
}

#[test]
fn owned_wrappers_inherit_the_destructor_copy_and_cleanup_rules() {
    let mut program = compile_source(
        "nested.lang",
        "
        enum Token { End }
        drop(t: &mut Token) {}
        struct Envelope { token: Token; }
        fn main() -> void {}
    ",
    )
    .unwrap();
    for name in ["Token", "Envelope"] {
        let nominal = program.definitions.type_def_id(name).unwrap();
        let ty = program.types.nominal(nominal, Vec::new());
        assert!(!is_copyable_shape(&program.definitions, &program.types, ty));
        assert!(type_requires_cleanup(
            &program.definitions,
            &program.types,
            ty
        ));
    }
}

#[test]
fn malformed_destructor_declarations_are_rejected() {
    let base = "struct Pair<X, Y> { first: X; second: Y; } fn main() -> void {}";
    for (declaration, expected) in [
        ("drop() {}", "exactly one parameter"),
        ("drop(x: i64, y: i64) {}", "exactly one parameter"),
        ("drop(p: Pair<i64, i64>) {}", "borrow its type"),
        ("drop(p: &Pair<i64, i64>) {}", "borrow its type"),
        ("drop<T>(p: &mut T) {}", "declared in this module"),
        ("drop(p: &mut i64) {}", "declared in this module"),
        ("drop<T>(p: &mut Array<T>) {}", "declared in this module"),
        ("drop<T>(p: &mut Option<T>) {}", "declared in this module"),
        (
            "drop<A, B>(vacant p: &mut Pair<A, B>) {}",
            "cannot be vacant",
        ),
        ("drop<A, B>(p: &mut Pair<A, A>) {}", "cover every instance"),
        ("drop<A>(p: &mut Pair<A, i64>) {}", "cover every instance"),
        ("drop<A,B,C>(p: &mut Pair<A,B>) {}", "cover every instance"),
        (
            "export drop<A,B>(p: &mut Pair<A,B>) {}",
            "cannot be exported",
        ),
        (
            "drop<A,B>(p: &mut Pair<A,B>) {} drop<X,Y>(q: &mut Pair<X,Y>) {}",
            "already has a destructor",
        ),
    ] {
        let errors = compile_source("bad.lang", &format!("{base} {declaration}")).unwrap_err();
        assert!(
            errors.iter().any(|e| e.message.contains(expected)),
            "{declaration}: {errors:#?}"
        );
    }
}

#[test]
fn exporting_a_type_carries_its_destructor_and_prevents_foreign_registrations() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.lang");
    std::fs::write(
        dir.path().join("owner.lang"),
        "export struct Token {} drop(t: &mut Token) {}",
    )
    .unwrap();
    std::fs::write(
        &entry,
        "import ./owner as api; fn main() -> void { let t = api::Token {}; }",
    )
    .unwrap();
    let program = compile_file(&mut SourceMap::new(), &entry, None).unwrap();
    assert_eq!(program.definitions.destructors().count(), 1);

    std::fs::write(
        &entry,
        "import ./owner as api; drop(t: &mut api::Token) {} fn main() -> void {}",
    )
    .unwrap();
    let errors = compile_file(&mut SourceMap::new(), &entry, None).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.message.contains("declared in this module")),
        "{errors:#?}"
    );
}
