//! Table derivation emits ordinary SQL projections and cursor operations.
#[path = "support/native.rs"]
mod native;

use some_lang::{check_main, compile_file, driver::compile_source, source::SourceMap};
use std::path::Path;

#[test]
fn table_and_column_visibility_survive_a_module_boundary() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/sql_derive/main.lang");
    let mut sources = SourceMap::new();
    let checked = compile_file(&mut sources, &path, None)
        .and_then(|program| check_main(program, &Default::default()))
        .unwrap_or_else(|diagnostics| {
            for diagnostic in diagnostics {
                eprintln!("{}", diagnostic.render_plain(&sources));
            }
            panic!("cannot check the SQL table fixture");
        });
    native::expect(&checked, &[false], 0, b"ok\n");
}

#[test]
fn generated_table_functions_and_columns_follow_the_original_visibility() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let path = root.join("main.lang");
    for (visibility, field, message) in
        [("export", "secret", "field"), ("", "id", "does not export")]
    {
        std::fs::write(
            root.join("model.lang"),
            format!("import /sql; @(table) {visibility} struct Account {{ id: i64; private secret: i64; }}"),
        )
        .unwrap();
        let access = format!("model::accounts(db::SQLite {{}}).select(|a| a.{field})");
        std::fs::write(
            &path,
            format!(
                "import /sql; import /sqlite as db; import ./model as model;
                     fn main() -> void {{ let _ = {access}; }}"
            ),
        )
        .unwrap();
        let mut sources = SourceMap::new();
        let errors = compile_file(&mut sources, &path, None).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|e| e.message.contains(message) && e.render_plain(&sources).contains(&access)),
            "{errors:?}"
        );
    }
}

#[test]
fn invalid_table_declarations_and_names_fail_during_expansion() {
    for (declaration, message) in [
        ("@(table) enum Kind { A }", "expected a struct"),
        ("@(table) struct Empty {}", "at least one field"),
        ("@(table) struct Param<T> { value: T; }", "type parameters"),
        (
            r#"@(|f| table_as(f, "not valid")) struct Record { id: i64; }"#,
            "SQL table function name",
        ),
        (
            r#"@(|f| table_named(f, "bad\0name", "records")) struct Record { id: i64; }"#,
            "NUL in SQL table name",
        ),
    ] {
        let source = format!("import /sql; {declaration} fn main() -> void {{}}");
        let errors = compile_source("invalid.lang", &source).unwrap_err();
        assert!(
            errors.iter().any(|e| e.message.contains(message)),
            "{declaration}: {errors:?}"
        );
    }
}
