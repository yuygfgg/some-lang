//! Editing a declaration must not erase the following declarations.

use some_lang::diagnostic::{Diagnostic, DiagnosticCode};
use some_lang::frontend::ast::{File, ItemKind, StmtKind};
use some_lang::frontend::parse_source;
use some_lang::ids::{FileId, Span};
use some_lang::{compile_file, compile_source, source::SourceMap};

const FILE: FileId = FileId::from_u32(0);

fn functions(file: &File) -> Vec<(&str, bool)> {
    file.items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Fn(f) => Some((f.name.as_str(), f.body.invalid)),
            ItemKind::Gen(g) => Some((g.name.as_str(), g.body.invalid)),
            _ => None,
        })
        .collect()
}

fn errors(source: &str) -> Vec<Diagnostic> {
    let diagnostics = compile_source("recovery.lang", source).unwrap_err();
    assert!(
        diagnostics
            .iter()
            .all(|d| matches!(d.code, DiagnosticCode::Syntax(_) | DiagnosticCode::Type(_))),
        "{diagnostics:#?}"
    );
    diagnostics
}

fn codes(diagnostics: &[Diagnostic]) -> Vec<&'static str> {
    diagnostics.iter().map(|d| d.code.code()).collect()
}

#[test]
fn a_missing_brace_preserves_every_following_callable_in_row_pipeline() {
    let text = include_str!("../examples/row_pipeline.lang");
    let original = parse_source(FILE, text);
    assert!(!original.has_errors());
    let names = functions(&original.file);
    let bodies: Vec<_> = original
        .file
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Fn(f) => Some(f.body.span),
            ItemKind::Gen(g) => Some(g.body.span),
            _ => None,
        })
        .collect();
    assert!(bodies.len() > 1);
    for (index, body) in bodies.iter().enumerate() {
        let mut edited = text.to_owned();
        assert_eq!(edited.remove(body.end as usize - 1), '}');
        let parsed = parse_source(FILE, &edited);
        let mut expected = names.clone();
        expected[index].1 = true;
        assert_eq!(
            functions(&parsed.file),
            expected,
            "after editing {}",
            names[index].0
        );
        assert_eq!(
            codes(&parsed.diagnostics),
            ["S001"],
            "{:#?}",
            parsed.diagnostics
        );
        let error = &parsed.diagnostics[0];
        assert!(error.message.contains('}'));
        assert!(error.primary.is_empty());
        assert_eq!(
            error.related[0].span,
            Span::new(FILE, body.start, body.start + 1)
        );
    }
}

#[test]
fn nested_blocks_and_braced_lists_stop_at_declarations() {
    for prefix in [
        "fn bad() -> void { if (true) {",
        "fn bad() -> i64 { 5",
        "fn bad() -> void { let x = ",
        "fn bad() -> void { let x = P { a: 1,",
        "fn bad() -> void { match (true) { true => {},",
        "struct Bad { n: i64;",
        "enum Bad { One,",
        "struct Bad { n: i64",
    ] {
        let src = format!("{prefix}\nexport fn good() -> void {{}}");
        let parsed = parse_source(FILE, &src);
        assert!(parsed.has_errors(), "{src}");
        let last = parsed.file.items.last().unwrap();
        assert!(last.exported, "{src}");
        assert!(
            matches!(&last.kind, ItemKind::Fn(f) if f.name == "good" && !f.body.invalid),
            "{src}"
        );
    }
}

#[test]
fn unsafe_and_drop_have_distinct_item_and_statement_forms() {
    let parsed = parse_source(FILE, "fn ok() -> void { let x = 1; drop (x); unsafe {} }");
    assert!(!parsed.has_errors(), "{:?}", parsed.diagnostics);
    for item in [
        "unsafe impl Trait for Value;",
        "owned interface<T> fn f(x: T) -> T;",
        "drop(x: &mut S) {}",
        "drop<T>(x: &mut S<T>) {}",
    ] {
        let parsed = parse_source(FILE, &format!("fn broken() -> void {{\n{item}"));
        assert_eq!(parsed.file.items.len(), 2, "{item}");
        assert_eq!(codes(&parsed.diagnostics), ["S001"], "{item}");
    }
}

#[test]
fn a_lexical_error_only_marks_the_enclosing_blocks() {
    let parsed = parse_source(
        FILE,
        r#"fn before() -> void {}
fn bad() -> void { let x = "\q"; {} }
fn after() -> void {}"#,
    );
    assert_eq!(codes(&parsed.diagnostics), ["S003"]);
    assert_eq!(
        functions(&parsed.file),
        [("before", false), ("bad", true), ("after", false)]
    );
    let ItemKind::Fn(f) = &parsed.file.items[1].kind else {
        panic!()
    };
    assert!(matches!(&f.body.stmts[1].kind,StmtKind::Block(block) if !block.invalid));
}

#[test]
fn missing_nodes_have_empty_ranges_at_the_insertion_point() {
    let text = "fn f() -> void { let x =   ; let y:    ; let    = 1; }";
    let parsed = parse_source(FILE, text);
    let ItemKind::Fn(f) = &parsed.file.items[0].kind else {
        panic!()
    };
    let bindings: Vec<_> = f
        .body
        .stmts
        .iter()
        .map(|stmt| {
            let StmtKind::Let(binding) = &stmt.kind else {
                panic!()
            };
            binding
        })
        .collect();
    let spans = [
        bindings[0].init.as_ref().unwrap().span,
        bindings[1].ty.as_ref().unwrap().span,
        bindings[2].pattern.span,
    ];
    assert_eq!(parsed.diagnostics.len(), spans.len());
    for (span, diagnostic) in spans.into_iter().zip(parsed.diagnostics) {
        assert_eq!(span, Span::empty(FILE, diagnostic.primary.start));
    }
    let missing = parse_source(FILE, "fn f() -> void    ");
    let ItemKind::Fn(f) = &missing.file.items[0].kind else {
        panic!()
    };
    assert!(f.body.span.is_empty());
}

#[test]
fn independent_syntax_name_and_type_errors_survive_one_check() {
    let source = "fn broken() -> i64 { let x = ; }\nfn names() -> void { drop missing; }\nfn main() -> void { let n: i64 = false; let m: i64 = broken(); }";
    let d = errors(source);
    assert_eq!(codes(&d), ["S001", "T002", "T001"], "{d:#?}");
    for (d, expected) in d.iter().zip([";", "missing", "false"]) {
        assert_eq!(
            &source[d.primary.start as usize..d.primary.end as usize],
            expected
        );
    }
}

#[test]
fn broken_imported_bodies_keep_their_signatures_and_import_sites() {
    let dir = tempfile::tempdir().unwrap();
    for name in ["a", "b"] {
        std::fs::write(
            dir.path().join(format!("{name}.lang")),
            format!("export fn {name}() -> i64 {{ let x = ; }}"),
        )
        .unwrap();
    }
    let entry = dir.path().join("main.lang");
    std::fs::write(
        &entry,
        "import ./a; import ./b; fn main() -> void { let x: i64 = a() + b(); let y: i64 = true; }",
    )
    .unwrap();
    let mut sources = SourceMap::new();
    let d = compile_file(&mut sources, &entry, None).unwrap_err();
    assert_eq!(codes(&d), ["S001", "S001", "T001"], "{d:#?}");
    for (d, import) in d.iter().zip(["import ./a;", "import ./b;"]) {
        assert_eq!(sources.span_text(d.related[0].span), Some(import));
    }
}

#[test]
fn all_file_entry_points_preserve_sites_and_recovered_syntax() {
    use some_lang::frontend::{lex, parse_lexed, parse_tokens, parser::parse_skeleton};
    for tail in ["", "let bad = ;"] {
        let text = format!(
            "fn f() -> void {{ let x = @(make) {{ $ }}; {tail} }}\nfn later() -> void {{}}"
        );
        let parsed = parse_source(FILE, &text);
        assert_eq!(parsed.has_errors(), !tail.is_empty());
        assert_eq!(parsed.sites.len(), 1);
        assert_eq!(
            functions(&parsed.file),
            [("f", !tail.is_empty()), ("later", false)]
        );
        for other in [
            parse_lexed(FILE, lex(FILE, &text)),
            parse_tokens(FILE, lex(FILE, &text).tokens),
        ] {
            assert_eq!(other.sites, parsed.sites);
            assert_eq!(other.file, parsed.file);
            assert_eq!(other.diagnostics, parsed.diagnostics);
        }
        let strict = parse_skeleton(FILE, &text);
        if parsed.has_errors() {
            assert_eq!(strict.unwrap_err(), parsed.diagnostics);
        } else {
            assert_eq!(strict.unwrap(), (parsed.file, parsed.sites));
        }
    }
}

#[test]
fn a_source_check_error_does_not_hide_inference_in_other_bodies() {
    let text = "fn f() -> i64 { drop missing; 1 } fn main() -> void { let n: bool = f(); }";
    let d = errors(text);
    assert_eq!(codes(&d), ["T002", "T001"], "{d:#?}");
}

#[test]
fn recovery_never_runs_a_transformation_in_a_later_dependency() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.lang");
    std::fs::write(
        &entry,
        "import ./generated; fn main() -> void { let a = ; }",
    )
    .unwrap();
    std::fs::write(
        dir.path().join("generated.lang"),
        "fn f() -> void { let x = @(unknown) {}; }",
    )
    .unwrap();
    let mut sources = SourceMap::new();
    let d = compile_file(&mut sources, &entry, None).unwrap_err();
    assert_eq!(codes(&d), ["S001"]);
    assert!(!sources
        .iter_files()
        .any(|(_, f)| f.name().contains("<expansion-")));
}

#[test]
fn a_failed_qualified_lookup_does_not_hide_sibling_errors() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.lang");
    std::fs::write(
        dir.path().join("lib.lang"),
        "export fn value() -> i64 { 1 }",
    )
    .unwrap();
    let text = "import ./lib as lib;
        fn bad() -> i64 { lib::absent() }
        fn other() -> void { drop missing; }
        fn main() -> void { let a: bool = bad(); }";
    let d = compile_source(entry.to_str().unwrap(), text).unwrap_err();
    assert_eq!(codes(&d), ["T002", "T002", "T001"], "{d:#?}");
    assert!(d[0].message.contains("absent"));
    assert!(d[1].message.contains("missing"));
}

#[test]
fn invalid_signatures_allow_source_checks_but_block_inference() {
    let d = errors(
        "fn f(a: Missing) -> void {} fn g() -> void { drop unknown; } fn main() -> void { f(1); }",
    );
    assert_eq!(codes(&d), ["T002", "T002"], "{d:#?}");
    assert!(d[0].message.contains("Missing"));
    assert!(d[1].message.contains("unknown"));
}

#[test]
fn parse_limits_and_bad_headers_are_not_recoverable_bodies() {
    for source in [
        "fn f(a: ) -> void { let a = ; } fn g() -> void { drop missing; }".to_owned(),
        format!("fn f() -> void {{ let n = {}1; }}", "(".repeat(300)),
    ] {
        let parsed = parse_source(FILE, &source);
        assert!(!parsed.declarations_valid);
        let compiled = compile_source("bad.lang", &source).unwrap_err();
        assert_eq!(compiled, parsed.diagnostics);
    }
}

#[test]
fn unfinished_qualified_names_keep_the_receiver_and_an_insertion_point() {
    use some_lang::frontend::ast::ExprKind;
    for prefix in ["m::", "p."] {
        let text = format!("fn f() -> void {{ let a = {prefix}; }}");
        let parsed = parse_source(FILE, &text);
        assert_eq!(codes(&parsed.diagnostics), ["S001"]);
        let ItemKind::Fn(f) = &parsed.file.items[0].kind else {
            panic!()
        };
        let StmtKind::Let(binding) = &f.body.stmts[0].kind else {
            panic!()
        };
        let expr = binding.init.as_ref().unwrap();
        let missing = match &expr.kind {
            ExprKind::Path(p) => p.segments[1].name_span,
            ExprKind::Field(f) => f.field.span(),
            _ => panic!(),
        };
        assert_eq!(missing, Span::empty(FILE, text.find(';').unwrap() as u32));
        assert_eq!(
            &text[expr.span.start as usize..expr.span.end as usize],
            prefix
        );
    }
}

#[test]
fn recovery_does_not_make_a_partial_program_runnable_or_dumpable() {
    use some_lang::driver::{SomeLangDriver, EXIT_SOURCE_REJECTED};
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.lang");
    std::fs::write(
        &entry,
        "fn unused() -> void { let x = ; } fn main() -> void { abort(); }",
    )
    .unwrap();
    for command in [&["run"][..], &["dump", "expanded"], &["dump", "mir"]] {
        let mut sources = SourceMap::new();
        let args = command
            .iter()
            .copied()
            .chain([entry.to_str().unwrap()])
            .map(str::to_owned);
        let outcome = SomeLangDriver::new(&mut sources, args).run();
        assert_eq!(outcome.code, EXIT_SOURCE_REJECTED);
        assert!(outcome.output.is_empty());
        assert_eq!(codes(&outcome.diagnostics), ["S001"]);
    }
}

#[test]
fn a_missing_opening_brace_preserves_the_match_arms() {
    use some_lang::frontend::ast::ExprKind;
    let text = "fn bad() -> void {
        match (true) {
            true => let xs = [1, 2, 3]; drop xs; },
            false => {},
        }
    }
    fn good() -> void {}";
    let parsed = parse_source(FILE, text);
    assert_eq!(
        codes(&parsed.diagnostics),
        ["S001"],
        "{:#?}",
        parsed.diagnostics
    );
    assert_eq!(functions(&parsed.file), [("bad", true), ("good", false)]);
    let ItemKind::Fn(f) = &parsed.file.items[0].kind else {
        panic!()
    };
    let StmtKind::Expr { expr, .. } = &f.body.stmts[0].kind else {
        panic!()
    };
    let ExprKind::Match(m) = &expr.kind else {
        panic!()
    };
    assert_eq!(m.arms.len(), 2);
    assert!(matches!(&m.arms[0].body.kind, ExprKind::Block(b) if b.invalid && b.stmts.len() == 2));
}

#[test]
fn a_damaged_list_does_not_consume_the_next_statement() {
    let text = "fn bad() -> void { let x = 1, 2, 3, 4, 5, 6; let y = 2; }";
    let parsed = parse_source(FILE, text);
    assert_eq!(codes(&parsed.diagnostics), ["S001"]);
    let ItemKind::Fn(f) = &parsed.file.items[0].kind else {
        panic!()
    };
    assert_eq!(f.body.stmts.len(), 2);
    let next = f.body.stmts[1].span;
    assert_eq!(&text[next.start as usize..next.end as usize], "let y = 2;");
}
