use some_lang::diagnostic::DiagnosticCode;
use some_lang::frontend::parser::{parse_fragment, parse_skeleton, Category, FragmentSyntax};
use some_lang::frontend::token::TokenKind;
use some_lang::frontend::{ast, lex, parse_source};
use some_lang::ids::{FileId, Span};

const FILE: FileId = FileId::from_u32(3);

fn slice(text: &str, span: Span) -> &str {
    assert_eq!(span.file, FILE);
    &text[span.start as usize..span.end as usize]
}

#[test]
fn raw_strings_preserve_utf8_and_do_not_decode_escapes() {
    let content = "🦀\\n\n\"#} /* #";
    let literal = format!("r##\"{content}\"##");
    let tokens = lex(FILE, &literal);
    assert!(tokens.diagnostics.is_empty());
    let TokenKind::Str(value) = &tokens.tokens[0].kind else {
        panic!("missing raw string");
    };
    assert_eq!(value.spelling, literal);
    assert_eq!(value.value, content.as_bytes());
    assert!(!parse_source(FILE, &format!("fn f() -> &[u8] {{ {literal} }}")).has_errors());
    assert!(!lex(FILE, "r##\"no close\"#").diagnostics.is_empty());
}

#[test]
fn arbitrary_capture_balances_only_braces_outside_comments_and_strings() {
    let braced = r###"
        SELECT $1, ':?' FROM ☺ WHERE n = 0x___;
        { "}\q\"}" /* } */ // }
          r##" " # } "## }
        ( [ ) ] ) "###;
    // One unmatched closing brace is permitted only in the raw capture.
    let input = format!("{braced}}}");
    let text = format!(
        r####"fn f() -> void {{
            let a = @ /* comment */ (sql::configured(1)) /* gap */ {{{braced}}};
            let b = @(dsl) r###"{input}"###;
        }}"####
    );
    let (_, sites) = parse_skeleton(FILE, &text).unwrap();
    assert_eq!(sites.len(), 2);
    let header = sites[0].headers[0];
    assert_eq!(
        slice(&text, header.span),
        "@ /* comment */ (sql::configured(1))"
    );
    assert_eq!(slice(&text, header.expression), "sql::configured(1)");
    assert_eq!(header.name, None);
    assert_eq!(slice(&text, sites[0].input), braced);
    assert_eq!(slice(&text, sites[1].input), input);
}

#[test]
fn a_stack_hides_inner_sites_and_attached_imports_in_this_round() {
    let text = r#"
        import ./exposed;
        @(first) @({ let f = @(nested) { ) $ }; f })
        export struct User { id: @(ty) { i64 }; }
        @(hide) export import ./hidden;
        @(op) interface<T> fn call(v: &[T; 3]) -> void;
        @(body) fn main() -> void { let @x = @(sub) { 0 }; }
    "#;
    let (file, sites) = parse_skeleton(FILE, text).unwrap();
    assert_eq!(file.imports.len(), 1);
    assert_eq!(file.imports[0].path, "./exposed");
    assert_eq!(sites.len(), 4);
    assert!(sites.iter().all(|s| s.category == Category::Item));
    let headers = &sites[0].headers;
    assert_eq!(headers.len(), 2);
    assert_eq!(slice(text, headers[0].expression), "first");
    assert_eq!(slice(text, headers[0].name.unwrap()), "first");
    assert_eq!(
        slice(text, headers[1].expression),
        "{ let f = @(nested) { ) $ }; f }"
    );
    assert_eq!(
        slice(text, sites[0].input),
        "export struct User { id: @(ty) { i64 }; }"
    );
    assert_eq!(slice(text, sites[1].input), "export import ./hidden;");
    assert_eq!(
        slice(text, sites[2].input),
        "interface<T> fn call(v: &[T; 3]) -> void;"
    );
    assert_eq!(
        slice(text, sites[3].input),
        "fn main() -> void { let @x = @(sub) { 0 }; }"
    );
}

#[test]
fn sites_use_their_grammar_position_and_do_not_conflict_with_mutable_bindings() {
    let text = r#"
        @(make) { $ }
        fn main() -> void {
            let (@x, @(p){_}): (i64, Array<@(t){u8}>) = @(e){...};
            let y = 2 * @(e){1+2}.value + x as @(t){i64};
            match (y) { @(p){0} => {}, _ => {} }
        }
    "#;
    let (_, sites) = parse_skeleton(FILE, text).unwrap();
    use Category::*;
    assert_eq!(
        sites.iter().map(|s| s.category).collect::<Vec<_>>(),
        [Item, Pattern, Type, Expr, Expr, Type, Pattern]
    );
    assert_eq!(slice(text, sites[4].span), "@(e){1+2}");
}

#[test]
fn fragment_entry_points_enforce_the_whole_category_without_running_expansions() {
    use Category::*;
    for (category, text) in [
        (Expr, "1 + 2; 3"),
        (Pattern, "a, b"),
        (Type, "i64 >"),
        (Item, "let x = 1;"),
        (Expr, ""),
        (Type, ""),
        (Pattern, ""),
    ] {
        assert!(parse_fragment(FILE, text, category).is_err(), "{text}");
    }
    for (category, text) in [
        (Expr, "a + @(b) { & }"),
        (Pattern, "(@(p) { ! }, @x)"),
        (Type, "Array<@(t) { $ }>"),
        (Item, ""),
        (Item, "struct X {} import ./foo;"),
    ] {
        parse_fragment(FILE, text, category).unwrap();
    }
    let text = "export struct X {} @(generate) { $ }";
    let FragmentSyntax::Item(file) = parse_fragment(FILE, text, Item).unwrap() else {
        unreachable!()
    };
    assert_eq!(slice(text, file.items[0].span), "export struct X {}");
    assert!(matches!(file.items[1].kind, ast::ItemKind::Invalid));
    assert_eq!(slice(text, file.items[1].span), "@(generate) { $ }");
}

#[test]
fn malformed_and_deep_headers_fail_with_diagnostics() {
    for bad in [
        "@() {}",
        "@(x; y) {}",
        "@(x)",
        "@(x) { { }",
        "@(x) r#\"}",
        "@(x) { /* }",
        "fn f() -> void { let x = @(y) 3; }",
    ] {
        assert!(parse_skeleton(FILE, bad).is_err(), "{bad}");
    }
    let text = format!("{}x{}", "@(".repeat(1000), "){}".repeat(1000));
    let diagnostics = parse_skeleton(FILE, &text).unwrap_err();
    assert!(diagnostics
        .iter()
        .any(|d| matches!(d.code, DiagnosticCode::ResourceLimit(_))));
}

#[test]
fn tree_depth_combines_nested_infix_and_postfix_chains() {
    // Each chain alone fits the iterative limit. The combined tree used to
    // reach 30,000 nodes in depth and overflow the stack even when dropped.
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let nested = format!(
                "{}1{}",
                "(".repeat(120),
                format!("){}", "+1".repeat(255)).repeat(120)
            );
            let mixed = format!(
                "(x{}){}{}",
                ".f".repeat(90),
                "()".repeat(90),
                "+1".repeat(90)
            );
            let rhs = format!("x + (x{}){}", ".f".repeat(150), "+1".repeat(150));
            for expr in [nested, mixed, rhs] {
                let source = format!("fn main() -> void {{ let x = {expr}; }}");
                for errors in [
                    parse_fragment(FILE, &expr, Category::Expr).unwrap_err(),
                    parse_skeleton(FILE, &source).unwrap_err(),
                    parse_source(FILE, &source).diagnostics,
                ] {
                    assert!(errors
                        .iter()
                        .any(|d| matches!(d.code, DiagnosticCode::ResourceLimit(_))));
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn tree_depth_counts_siblings_independently_and_bounds_types_and_patterns() {
    let argument = format!("x{},", ".f".repeat(96));
    let wide = format!("f({})", argument.repeat(50));
    parse_fragment(FILE, &wide, Category::Expr).unwrap();
    let separate = format!("@(f{}) {{ x }}{}", ".f".repeat(160), ".g".repeat(160));
    parse_fragment(FILE, &separate, Category::Expr).unwrap();
    for (category, left, leaf, right) in [
        (Category::Type, "Array<", "u8", ">"),
        (Category::Pattern, "Some(", "x", ")"),
    ] {
        let text = format!("{}{leaf}{}", left.repeat(150), right.repeat(150));
        let errors = parse_fragment(FILE, &text, category).unwrap_err();
        assert!(errors
            .iter()
            .any(|d| matches!(d.code, DiagnosticCode::ResourceLimit(_))));
    }
}
