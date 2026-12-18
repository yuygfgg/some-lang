//! The example router expands ordinary some-lang functions before type checking.

#[path = "support/native.rs"]
mod native;

use some_lang::{check_main, compile_file, source::SourceMap};
use std::path::Path;

#[test]
fn routes_bind_arguments_and_prefer_exact_paths() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/web_routes.lang");
    let mut sources = SourceMap::new();
    let checked = compile_file(&mut sources, &path, None)
        .and_then(|program| check_main(program, &Default::default()))
        .unwrap_or_else(|errors| panic!("{errors:#?}"));
    native::expect(&checked, &[true], 0, b"ok\n");
}

#[test]
fn invalid_routes_report_the_original_annotation_or_parameter() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("main.lang");
    std::fs::write(
        dir.path().join("routes.lang"),
        include_str!("../examples/web_notes/routes.lang"),
    )
    .unwrap();
    for (routes, message, location) in [
        (
            r#"@(get("/a/<x>")) fn one(x: i64) -> void {}
               @(get("/a/<y>")) fn two(y: i64) -> void {}"#,
            "duplicate route",
            r#""/a/<y>""#,
        ),
        (
            r#"@(get("/a/<id>")) fn one(id: u32) -> void {}"#,
            "must have type i64",
            "u32",
        ),
        (
            r#"@(post("/items")) fn create(extra: i64) -> void {}"#,
            "unbound route parameter",
            "extra",
        ),
        (
            r#"@(get("/a/<id>")) fn one() -> void {}"#,
            "must take this path parameter",
            "id",
        ),
    ] {
        let source = format!(
            "import ./routes as web;\n@(web::routes) {{\n{routes}\n}}\nfn main() -> void {{}}"
        );
        std::fs::write(&path, source).unwrap();
        let mut sources = SourceMap::new();
        let errors = compile_file(&mut sources, &path, None).expect_err("invalid route");
        let diagnostic = errors
            .iter()
            .find(|d| d.message.contains(message))
            .unwrap_or_else(|| panic!("{routes}: {errors:#?}"));
        assert_eq!(sources.span_text(diagnostic.primary), Some(location));
    }
}
