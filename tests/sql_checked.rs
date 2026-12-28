//! Checked SQL uses the SQLite parser on the build host. The application
//! opens its own database and supplies the parameter values at run time.
#![cfg(unix)]

#[path = "support/native.rs"]
mod native;

use some_lang::{check_main, compile_file, source::SourceMap};
use std::path::Path;

#[test]
fn sqlite_parameters_and_result_decoders_use_the_callers_values() {
    let entry = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/sql_checked.lang");
    let mut sources = SourceMap::new();
    let checked = compile_file(&mut sources, &entry, None)
        .and_then(|program| check_main(program, &Default::default()))
        .unwrap_or_else(|errors| panic!("{}", errors[0].render_plain(&sources)));
    native::expect(&checked, &[true], 0, b"42\nok\n");
}

#[test]
fn sqlite_rejects_invalid_queries_at_expansion() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("main.lang");
    for (sql, expected) in [
        ("SELECT missing FROM notes", "no such column: missing"),
        ("SELECT ? AS n", "expected a named SQLite parameter"),
        ("SELECT 1 AS id, 2 AS id", "duplicate SQLite result field"),
        (
            "SELECT 1 AS \"x: i64; y: String\"",
            "unsupported SQLite result type",
        ),
        ("SELECT 1 AS n; SELECT 2", "expected one SQLite statement"),
    ] {
        let source = format!(
            r#"import /sqlite as db;
fn main() -> void {{
    let _ = @(|f| db::query_with(f, "CREATE TABLE notes(id INTEGER)")) {{
        {sql}
    }};
}}
"#
        );
        std::fs::write(&file, source).unwrap();
        let mut sources = SourceMap::new();
        let errors = compile_file(&mut sources, &file, None).unwrap_err();
        let diagnostic = errors[0].render_plain(&sources);
        assert!(diagnostic.contains(expected), "{diagnostic}");
        if sql.contains("missing") {
            assert!(diagnostic.contains("main.lang:4:16"), "{diagnostic}");
        }
    }
}
