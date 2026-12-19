//! Token snapshots and the ordinary /meta quote transformation.
use some_lang::{
    analysis::AnalysisLimits,
    check_main, compile_source,
    diagnostic::{DiagnosticCode, ResourceLimitCode},
    driver::execute_checked,
    runtime::{ExecutionLimits, ExecutionOutcome},
};

#[test]
fn tokens_use_byte_spans_and_keep_nested_expansions_opaque() {
    compile_source(
        "tokens.lang",
        r##"
        import /meta as m;
        @(|f| {
            let ts = m::lex(f)?;
            if (m::token_count(&ts) != 15) { abort(); }
            let first = m::token(&ts, 0);
            if (first.span.start != 8 || first.span.end != 11) { abort(); }
            match (first.kind) { m::TokenKind::Keyword => {}, _ => abort(), }
            match (m::token(&ts, 1).kind) { m::TokenKind::Ident => {}, _ => abort(), }
            match (m::token(&ts, 3).kind) { m::TokenKind::Primitive => {}, _ => abort(), }
            match (m::token(&ts, 5).kind) { m::TokenKind::Int => {}, _ => abort(), }
            match (m::token(&ts, 6).kind) { m::TokenKind::Float => {}, _ => abort(), }
            match (m::token(&ts, 7).kind) { m::TokenKind::String => {}, _ => abort(), }
            match (m::token(&ts, 8).kind) { m::TokenKind::String => {}, _ => abort(), }
            match (m::token(&ts, 13).kind) { m::TokenKind::Fragment => {}, _ => abort(), }
            match (m::token(&ts, 14).kind) { m::TokenKind::Punct => {}, _ => abort(), }
            m::replace(m::text("fn main() -> void {}"))
        }) { /*π*/ let item = i64; 4 1.5 "x" r#"$"# @(unknown) { $$ } # }
        "##,
    )
    .unwrap();
}

#[test]
fn quote_borrows_repeated_fragments_and_leaves_literals_and_comments_alone() {
    // Deliberately use the spellings of quote's fresh import and local binding.
    let source = r##"
        import /fmt/raw as out;
        import /meta as __meta_0;
        fn main() -> void {
            let x = @(|input| {
                let __quoted_1 = __meta_0::fresh("tmp");
                let code = @(__meta_0::quote) {
                    {
                        let $__quoted_1 = ($input);
                        out::write_bytes("$ignored"); /* $ignored */
                        out::write_bytes(r#" $ignored "#); // $ignored
                        $__quoted_1 * $__quoted_1
                    }
                };
                __meta_0::replace(move code)
            }) { 6 + 1 };
            out::write_i64(x);
        }
    "##;
    let program = compile_source("quote.lang", source).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    let result = execute_checked(&checked, ExecutionLimits::default());
    assert!(
        matches!(&result, ExecutionOutcome::Returned { output, .. } if output == b"$ignored $ignored 49"),
        "{result:?}"
    );
}

#[test]
fn typed_splices_preserve_precedence_and_quote_data() {
    let source = r##"
        import /fmt/raw as out;
        import /meta as m;
        fn main() -> void {
            let answer = @(|input| {
                let x = m::expression(input)?;
                let field = m::ident("total_1")?;
                let text = m::string_literal("x = \"$x\"#\n");
                m::replace(@(m::quote) {
                    { out::write_bytes($text); let $field = 6 * $x; $field }
                })
            }) { 3 + 4 };
            out::write_i64(answer);
        }
    "##;
    let program = compile_source("quote.lang", source).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    let result = execute_checked(&checked, ExecutionLimits::default());
    assert!(
        matches!(&result, ExecutionOutcome::Returned { output, .. } if output == b"x = \"$x\"#\n42"),
        "{result:?}"
    );
}

#[test]
fn quote_diagnostics_point_to_the_bad_token_or_interpolated_source() {
    for (src, offending) in [
        (
            r#"import /meta as m; fn main() -> void { let x = @(m::quote) { $fn }; }"#,
            "$",
        ),
        (
            r#"import /meta as m; fn main() -> void { let x = @(m::quote) { "$" + $ }; }"#,
            "$",
        ),
        (
            r#"import /meta as m; fn main() -> void { let x = @(m::quote) { "\q" }; }"#,
            r"\q",
        ),
        (
            r#"import /meta as m; fn main() -> void {
              let y = @(|x| m::replace(@(m::quote) { $x })) { missing };
            }"#,
            "missing",
        ),
    ] {
        let errors = compile_source("bad.lang", src).unwrap_err();
        let at = errors[0].primary;
        assert_eq!(
            at.start as usize,
            src.rfind(offending).unwrap(),
            "{errors:?}"
        );
        assert_eq!(
            &src[at.start as usize..at.end as usize],
            offending,
            "{errors:?}"
        );
    }
}

#[test]
fn token_snapshots_obey_the_compiler_service_packet_limit() {
    let source = format!(
        "import /meta as m; @(|f| {{ let _ = __meta_exchange(\"\x09{}\"); m::keep() }}) fn main() -> void {{}}",
        ";".repeat(120_000)
    );
    let errors = compile_source("large.lang", &source).unwrap_err();
    assert!(
        errors.iter().any(|e| e.code
            == DiagnosticCode::ResourceLimit(ResourceLimitCode::Execution)
            && e.message.contains("token snapshot")),
        "{errors:?}"
    );
}
