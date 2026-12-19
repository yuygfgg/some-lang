//! Fresh bindings have distinct identities even when their printed names collide.
#[path = "support/native.rs"]
mod native;

use some_lang::{
    analysis::AnalysisLimits,
    check_main, compile_file, compile_source,
    diagnostic::{DiagnosticCode, TypeCode},
    source::SourceMap,
};

fn run(source: &str, spelling: &str, expected: &[u8]) {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.lang");
    std::fs::write(&entry, source).unwrap();
    let mut sources = SourceMap::new();
    let checked = compile_file(&mut sources, &entry, None)
        .and_then(|program| check_main(program, &AnalysisLimits::default()))
        .unwrap_or_else(|errors| {
            panic!(
                "{}",
                errors
                    .iter()
                    .map(|e| e.render_plain(&sources))
                    .collect::<String>()
            )
        });
    let expanded = sources.text(checked.program.file).unwrap();
    assert!(expanded.matches(spelling).count() >= 4, "{expanded}");
    assert!(!expanded.contains("<fresh:"), "{expanded}");
    native::expect(&checked, &[true], 0, expected);
}

#[test]
fn marked_slices_preserve_identity_and_plain_text_uses_caller_scope() {
    run(
        r#"
        import /fmt/raw as out;
        import /meta as m;
        fn main() -> void {
            let __tmp_0 = 40;
            let v = @(|f| {
                let name = m::fresh("tmp");
                let copy = m::slice(&name, 0, len(m::bytes(&name)));
                let @out = m::text("{ let ");
                m::emit(&mut out, &name);
                m::emit(&mut out, " = 2; ");
                m::emit(&mut out, f);
                m::emit(&mut out, " + ");
                m::emit(&mut out, &copy);
                m::emit(&mut out, " + ");
                m::emit(&mut out, m::bytes(&name));
                // Cutting up and spelling the name again drops its identity.
                let tail = m::slice(&name, 1, len(m::bytes(&name)));
                m::emit(&mut out, " + _");
                m::emit(&mut out, &tail);
                m::emit(&mut out, " }");
                m::replace(move out)
            })
            @(|f| m::replace(m::slice(f, 0, len(m::bytes(f))))) { __tmp_0 };
            out::write_i64(v);
        }
        "#,
        "__tmp_0",
        b"122",
    );
}

#[test]
fn a_fresh_helper_and_its_use_share_identity_through_another_round() {
    run(
        r#"
        import /fmt/raw as out;
        import /meta as m;
        fn __helper_0() -> i64 { 40 }
        fn main() -> void {
            let v = @(|f| {
                let name = m::fresh("helper");
                let @helper = m::text("fn ");
                m::emit(&mut helper, &name);
                m::emit(&mut helper, "() -> i64 { 2 }");
                let @expr = m::text("@(|inner| m::replace(m::slice(inner, 0, len(m::bytes(inner))))) { ");
                m::emit(&mut expr, &name);
                m::emit(&mut expr, "() + ");
                m::emit(&mut expr, f);
                m::emit(&mut expr, " }");
                Result::Ok(m::Expansion { primary: Option::Some(move expr), items: [move helper] })
            }) { __helper_0() };
            out::write_i64(v);
        }
        "#,
        "__helper_0",
        b"42",
    );
}

#[test]
fn then_all_keeps_a_fresh_helper_distinct_from_the_same_spelling_in_the_input() {
    run(
        r#"
        import /fmt/raw as out;
        import /meta as m;
        @(m::then_all(
            |f| {
                let name = m::fresh("helper");
                let @helper = m::text("fn ");
                m::emit(&mut helper, &name);
                m::emit(&mut helper, "() -> i64 { 2 }");
                let use_helper = m::concat([m::text("fn value() -> i64 { "), move name, m::text("() }")]);
                m::append([move helper, move use_helper])
            },
            |group| m::keep(),
        ))
        fn __helper_0() -> i64 { 40 }
        fn main() -> void { out::write_i64(__helper_0() + value()); }
        "#,
        "__helper_0",
        b"42",
    );
}

#[test]
fn fresh_identifiers_cannot_refer_to_user_bindings_by_spelling() {
    let source = r#"
        import /meta as m;
        fn main() -> void {
            let __tmp_0 = 42;
            let x = @(|f| m::replace(m::fresh("tmp"))) {};
        }
    "#;
    let errors = compile_source("main.lang", source).unwrap_err();
    assert_eq!(errors[0].code, DiagnosticCode::Type(TypeCode::UnknownName));
    let span = errors[0].primary;
    assert_eq!(
        &source[span.start as usize..span.end as usize],
        r#"|f| m::replace(m::fresh("tmp"))"#,
        "{errors:?}"
    );
}
