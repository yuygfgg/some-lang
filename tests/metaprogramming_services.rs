//! Exercise SDK code and its binary protocol through checked expansion roots.
use some_lang::{
    compile_source,
    diagnostic::{Diagnostic, DiagnosticCode, ResourceLimitCode},
};

fn rejected(source: &str) -> Vec<Diagnostic> {
    compile_source("meta.lang", source).unwrap_err()
}

#[test]
fn in_memory_errors_resolve_eof_and_generated_names_before_dropping_the_source_map() {
    let src = "import /meta as m; fn main() -> void { let x = @(|f| m::keep()) {1 +}; }";
    let at = rejected(src)[0].primary;
    assert!(at.is_empty());
    assert_eq!(at.start as usize, src.find("};").unwrap());

    for text in ["", "1 +", "undefined_generated"] {
        let header = format!(r#"|f| m::replace(m::text("{text}"))"#);
        let src = format!("import /meta as m; fn main() -> void {{ let x = @({header}) {{}}; }}");
        let at = rejected(&src)[0].primary;
        assert_eq!(&src[at.start as usize..at.end as usize], header);
    }
}

#[test]
fn syntax_snapshot_budget_exhaustion_is_an_execution_limit() {
    // A compact declaration can exceed the reply budget once each field
    // contributes several nodes. Send a request literal to isolate that limit.
    let src = format!(
        "import /meta as m; @(|f| {{ let _ = __meta_exchange(\"\x01struct A{{{}}}\"); m::keep() }}) fn main() -> void {{}}",
        "x:i64;".repeat(12_000)
    );
    let errors = rejected(&src);
    assert!(
        errors.iter().any(|e| {
            e.code == DiagnosticCode::ResourceLimit(ResourceLimitCode::Execution)
                && e.message.contains("syntax snapshot")
        }),
        "{errors:?}"
    );
}

#[test]
fn syntax_views_are_explicit_and_leave_nested_sites_inert() {
    let program = compile_source(
        "meta.lang",
        r#"
        import /meta as m;
        @(|f| {
            let expr = m::parse_expr(f)?;
            let a = m::text("&mut [i64; 4]");
            let ty = m::parse_type(&a)?;
            let b = m::text("Option::Some(@x)");
            let pat = m::parse_pattern(&b)?;
            if (!m::is_kind(m::node(&ty, 0), "MutRef") ||
                !m::is_kind(m::node(&pat, 0), "VariantPattern") ||
                !m::is_kind(m::node(&expr, 0), "Binary") ||
                !m::is_kind(m::node(&expr, 3), "Expansion")) { abort(); }
            match (m::parse_type(f)) {
                Result::Ok(_) => abort(),
                Result::Err(_) => {},
            }
            m::replace(m::text("fn main() -> void {}"))
        }) { 1 + @(unknown::derive) { SELECT id, 'string' } }
    "#,
    )
    .unwrap();
    assert!(program.entry_main().is_some());
}

#[test]
fn item_nodes_retain_generic_bounds_and_ordered_enum_payload_types() {
    compile_source(
        "meta.lang",
        r#"
        import /meta as m;
        @(|f| {
            let tree = m::parse_item(f)?;
            let root = m::node(&tree, 0);
            let param = m::node(&tree, 2);
            let first = m::node(&tree, param.next);
            let second = m::node(&tree, first.next);
            let payload = m::node(&tree, second.index + 2);
            if (!m::is_kind(root, "Enum") || root.next != m::count(&tree) ||
                !m::is_kind(param, "Generic") || !m::is_kind(m::node(&tree, 4), "Bound") ||
                !m::is_kind(first, "Variant") || !m::is_kind(second, "Variant") ||
                payload.parent != second.index || !m::is_kind(payload, "TypePath") ||
                !m::is_kind(m::node(&tree, payload.next), "Primitive")) { abort(); }
            m::keep()
        }) export enum Things<T: Copy> { A, B(Box<T>, bool) }
        fn main() -> void {}
    "#,
    )
    .unwrap();
}

#[test]
fn syntax_views_skip_implicit_parts_of_signatures_and_keep_cast_sites() {
    compile_source(
        "meta.lang",
        r#"
        import /meta as m;
        @(|f| {
            let tree = m::parse_item(f)?;
            let @sites = 0;
            let @blocks = 0;
            let @i: usize = 0;
            while (i < m::count(&tree)) {
                let n = m::node(&tree, i);
                if (m::is_kind(n, "Expansion")) {
                    if (!m::is_kind(m::node(&tree, n.parent), "Cast")) { abort(); }
                    sites += 1;
                }
                if (m::is_kind(n, "Block")) { blocks += 1; }
                i += 1;
            }
            if (sites != 1 || blocks != 2) { abort(); }
            m::replace(m::text("fn main() -> void {}"))
        }) {
            interface<T> fn convert(v: T) -> i64;
            impl convert(v: i32) { v as @(type_name) { i64 } }
            drop(v: &mut Record) {}
        }
    "#,
    )
    .unwrap();
}

#[test]
fn slice_and_concat_preserve_diagnostic_locations_across_stacked_generators() {
    let src = r#"
        import /meta as m;
        @(|f| {
            let data = m::bytes(f);
            let tail = m::slice(f, 2, len(data));
            m::replace(m::concat([m::text("struct "), move tail]))
        })
        @(|f| {
            let tree = m::parse_item(f)?;
            let name = m::source(f, m::node(&tree, 1));
            let field = m::source(f, m::node(&tree, 3));
            m::report(&field, "bad field");
            Result::Err(m::error_at(&name, "bad record"))
        }) {πExample { private age: i64; }}
    "#;
    let errors = rejected(src);
    for (reason, spelling) in [("bad field", "age"), ("bad record", "Example")] {
        let e = errors
            .iter()
            .find(|e| e.message == reason)
            .unwrap_or_else(|| panic!("{errors:?}"));
        assert_eq!(
            &src[e.primary.start as usize..e.primary.end as usize],
            spelling
        );
    }
}

#[test]
fn syntax_errors_retain_the_invalid_token_and_utf8_boundaries_are_checked() {
    let src = r#"
        import /meta as m;
        @(|f| { let _ = m::parse_expr(f)?; m::keep() }) { x invalid }
    "#;
    let errors = rejected(src);
    let token = errors[0].primary;
    assert_eq!(&src[token.start as usize..token.end as usize], "invalid");
    for fragment in [
        "m::slice(f, 1, 2)",
        "m::from_bytes([192, 128])",
        "m::from_bytes([237, 160, 128])",
    ] {
        let src = format!("import /meta as m; @(|f| m::replace({fragment})) {{π}}");
        let errors = rejected(&src);
        assert!(
            errors
                .iter()
                .any(|e| e.message.contains("transformation aborted")),
            "{errors:?}"
        );
    }
}
