use super::*;

fn parsed(text: &str) -> File {
    let result = parse_source(FileId::from_u32(0), text);
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
    result.file
}

fn spelling(source: &str, span: Span) -> &str {
    &source[span.start as usize..span.end as usize]
}

#[test]
fn source_and_exported_laws_use_the_same_parameter_shapes() {
    let args = "T: Ord, less: fn(&T, &T) -> bool";
    let source = format!(
        "export import law ./Proof/Order as ord;
         export law Sorted({args}) = ord::Ordered(T) + ord::Ascending(T, less);
         prove ord::Ascending(u8, m::asc);"
    );
    let file = parsed(&source);
    assert!(file.items.is_empty() && file.imports.is_empty());
    let import = &file.proofs.law_imports[0];
    assert!(import.exported);
    assert_eq!(import.path, "./Proof/Order");
    assert_eq!(import.alias.as_deref(), Some("ord"));
    let law = &file.proofs.laws[0];
    assert!(law.exported);
    assert_eq!(law.name.name, "Sorted");
    for params in [&law.params, &parse_law_params(args).unwrap()] {
        assert_eq!(params.len(), 2);
        assert!(matches!(&params[0].kind, LawParamKind::Type(bs) if bs.len() == 1));
        assert!(matches!(&params[1].kind, LawParamKind::Callable(_)));
    }
    assert_eq!(law.members[1].law.name, "ord::Ascending");
    assert_eq!(law.members[1].args[1].name, "less");
    let ProofDeclKind::Law(call) = &file.proofs.proofs[0].kind else {
        panic!("expected a law goal")
    };
    assert_eq!(call.args[0].name, "u8");
    assert_eq!(call.args[1].name, "m::asc");
    assert_eq!(spelling(&source, call.span), "ord::Ascending(u8, m::asc)");
}

#[test]
fn proof_words_are_contextual_and_imports_keep_their_namespace() {
    let file = parsed(
        "import law; import law/order as normal;
         import law /algorithm/Order; import law util/Order;
         fn prove(law: bool) -> bool { let given = law; given }
         fn assert(holds: bool) -> bool { let reach = holds; prove(reach) }",
    );
    assert_eq!(file.items.len(), 2);
    assert_eq!(file.imports[0].path, "law");
    assert_eq!(file.imports[1].path, "law/order");
    assert_eq!(file.proofs.law_imports[0].path, "/algorithm/Order");
    assert_eq!(file.proofs.law_imports[1].path, "util/Order");
}

#[test]
fn marker_and_runtime_start_share_a_span_and_proofs_are_separate() {
    let source = "
        fn check<T>(x: T) -> void { #ok assert { true }; #done; }
        fn main() -> void { #ok assert true; }
        prove check[T = u8] { given Small(T); reach #ok; holds #ok; }
        prove { reach main#ok; holds check#ok; }
    ";
    let file = parsed(source);
    let ItemKind::Fn(check) = &file.items[0].kind else {
        panic!()
    };
    for (i, (text, kind)) in [
        ("#ok assert { true }", ProofKind::Assert),
        ("#done", ProofKind::Marker),
    ]
    .into_iter()
    .enumerate()
    {
        let marker = &file.proofs.markers[i];
        let StmtKind::Expr {
            expr,
            semicolon: true,
        } = &check.body.stmts[i].kind
        else {
            panic!("expected a runtime statement")
        };
        assert_eq!(expr.span, marker.span);
        assert_eq!(spelling(source, marker.span), text);
        assert!(matches!(expr.kind, ExprKind::Proof(k, _) if k == kind));
    }
    let ProofDeclKind::Block(root) = &file.proofs.proofs[0].kind else {
        panic!()
    };
    assert_eq!(root.root.as_ref().unwrap().name, "check");
    assert_eq!(root.bindings[0].parameter.name, "T");
    assert_eq!(root.bindings[0].value.name, "u8");
    assert_eq!(root.given[0].law.name, "Small");
    assert!(root.goals[0].reach && !root.goals[1].reach);
    let ProofDeclKind::Block(program) = &file.proofs.proofs[1].kind else {
        panic!()
    };
    assert!(program.root.is_none());
    assert_eq!(program.goals[1].function.as_ref().unwrap().name, "check");
}

#[test]
fn transformation_input_cannot_leak_proof_declarations_or_markers() {
    let source = r###"
        @(erase) export import law ./Proof/Old;
        @(erase) law Erased(T) = Ordered(T);
        @(erase) fn f() -> void { #unused; }
        @(erase) prove f { reach #unused; }
        fn g() -> void { let text = r#"#unused;"#; #kept; }
    "###;
    let (file, sites) = parse_skeleton(FileId::from_u32(1), source).unwrap();
    assert_eq!(sites.len(), 4);
    assert!(file.proofs.proofs.is_empty());
    assert!(file.proofs.law_imports.is_empty());
    assert!(file.proofs.laws.is_empty());
    assert_eq!(file.proofs.markers.len(), 1);
    assert_eq!(file.proofs.markers[0].name, "kept");
}

#[test]
fn proof_declarations_reject_ambiguous_or_incomplete_claims() {
    for input in [
        "prove {}",
        "prove { given Good(T); reach main#ok; }",
        "prove f { holds #ok; given Good(T); }",
        "prove f { holds ok; }",
        "prove f[T = u8, T = u16] { reach #ok; }",
        "prove fn f { reach #ok; }",
        "prove Good(f());",
        "law A(T);",
        "law A<T>(f: fn(T) -> bool) = B(T, f);",
        "law A(T, T: Ord) = B(T);",
        "fn f() -> void { #dup; if (true) { #dup; } }",
        "fn f() -> void { #name assert; }",
    ] {
        assert!(
            parse_source(FileId::from_u32(0), input).has_errors(),
            "{input}"
        );
    }
    assert!(parse_law_params("T: type, T: type").is_err());
    assert!(parse_law_params("T) appended").is_err());
}
