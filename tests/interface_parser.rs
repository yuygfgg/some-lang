use some_lang::frontend::ast::{
    ConstraintArg, ConstraintKind, ExprKind, ItemKind, StmtKind, TypeKind,
};
use some_lang::frontend::parse_source;
use some_lang::ids::FileId;

#[test]
fn parses_interface_declarations_and_keeps_receiver_and_dependency_roles_separate() {
    let output = parse_source(
        FileId::from_u32(0),
        r#"
        unsafe interface<F, A -> B> fn apply(arg: A, f: &F) -> B = f.run;
        interface Map<A, B> = apply<A, B> + cloneable - hidden + !local;
        unsafe impl<T: Map<i64, Result = _: copyable>> lib::apply<i64, T>(arg: i64, f: &Runner<T>) { abort() }
        fn pass(v: &dyn lib::Map<i64, i32>) -> i32 { v.lib::run(1) }
    "#,
    );
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
    let items = &output.file.items;
    let ItemKind::Interface(i) = &items[0].kind else {
        panic!()
    };
    assert!(i.unsafe_);
    assert_eq!(i.determined_from, Some(2));
    assert_eq!(i.function.selector.as_ref().unwrap().parameter, 1);
    let ItemKind::InterfaceAlias(alias) = &items[1].kind else {
        panic!()
    };
    let kinds: Vec<_> = alias.terms.iter().map(|t| t.kind).collect();
    assert_eq!(
        kinds,
        [
            ConstraintKind::Require,
            ConstraintKind::Require,
            ConstraintKind::Remove,
            ConstraintKind::Exclude
        ]
    );
    let ItemKind::Impl(i) = &items[2].kind else {
        panic!()
    };
    assert!(i.unsafe_);
    assert_eq!(i.interface.segments[1].name, "apply");
    let ConstraintArg::Hidden(hidden) = &i.function.generics[0].bounds[0].args[1] else {
        panic!()
    };
    assert_eq!(hidden.name, "Result");
    assert_eq!(hidden.bounds[0].path.segments[0].name, "copyable");
    let ItemKind::Fn(f) = &items[3].kind else {
        panic!()
    };
    let TypeKind::Reference { target, .. } = &f.params[0].ty.kind else {
        panic!()
    };
    assert!(matches!(target.kind, TypeKind::Dyn(_)));
    let StmtKind::Expr { expr, .. } = &f.body.stmts[0].kind else {
        panic!()
    };
    let ExprKind::Call(call) = &expr.kind else {
        panic!()
    };
    let ExprKind::Field(field) = &call.callee.kind else {
        panic!()
    };
    assert_eq!(field.qualifier[0].name, "lib");
}

#[test]
fn rejects_malformed_dependencies_hidden_arguments_and_receiver_selectors() {
    for (source, message) in [
        (
            "interface<F -> A -> B> fn bad(f: F) -> B;",
            "dependency arrow",
        ),
        ("fn bad<F -> A>(f: F) -> A { abort() }", "dependency arrow"),
        ("interface Bad = run<T = _>;", "hidden parameters"),
        (
            "fn bad<F: !run<T = _>>(f: F) -> void {}",
            "hidden parameters",
        ),
        ("interface<T> fn bad() -> T = .empty;", "receiver parameter"),
        (
            "fn bad(f: i64) -> i64 = other.bad { f }",
            "unknown receiver",
        ),
        ("export impl get(f: i64) { 1 }", "cannot be exported"),
        (
            "fn bad(x: i64) -> void { let f = x.lib::get::<i64>; }",
            "qualified selector call",
        ),
    ] {
        let output = parse_source(FileId::from_u32(0), source);
        assert!(
            output
                .diagnostics
                .iter()
                .any(|d| d.message.contains(message)),
            "{source}: {:?}",
            output.diagnostics
        );
    }
}
