//! Typed SQL keeps backend selection, parameter types, and row lifetimes in
//! ordinary some-lang code. Only the integration programs need a C toolchain.
#[path = "support/native.rs"]
mod native;

use some_lang::{check_main, compile_file, source::SourceMap};
use std::path::Path;

fn fixture(file: &str, output: &[u8]) {
    let entry = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/sql")
        .join(file);
    let mut sources = SourceMap::new();
    let checked = compile_file(&mut sources, &entry, None)
        .and_then(|p| check_main(p, &Default::default()))
        .unwrap_or_else(|ds| panic!("{}", ds[0].render_plain(&sources)));
    native::expect(&checked, &[true], 0, output);
}

#[test]
fn one_generic_query_uses_two_different_dialects_and_average_types() {
    fixture(
        "portable.lang",
        br#"SELECT t."name" FROM "users" AS t WHERE (t."score" >= ?1) AND (t."score" < ?2) ORDER BY t."score" DESC NULLS LAST LIMIT 5 OFFSET 2
SELECT t.`name` FROM `users` AS t WHERE (t.`score` >= $1) AND (t.`score` < $2) ORDER BY CASE WHEN t.`score` IS NULL THEN 1 ELSE 0 END, t.`score` DESC OFFSET 2 ROWS FETCH FIRST 5 ROWS ONLY
1010010100
SELECT AVG(t."score") FROM "users" AS t
SELECT AVG(t.`score`) FROM `users` AS t
"#,
    );
}

#[test]
fn sqlite_composes_filters_joins_pages_and_aggregates() {
    fixture("queries.lang", b"3Lee12O'Reilly34Bo\n");
}

#[test]
fn table_commands_share_the_row_mapping_and_preserve_parameter_order() {
    fixture(
        "writes.lang",
        br#"CREATE TABLE IF NOT EXISTS "archived ""items""" ("id" INTEGER NOT NULL, "order" TEXT NOT NULL, "rating" INTEGER, PRIMARY KEY ("id"))
INSERT INTO "archived ""items""" ("order") VALUES (?1)
DELETE FROM "archived ""items""" AS t WHERE (t."id" <= ?1) AND (t."order" <> ?2)
CREATE TABLE IF NOT EXISTS "samples" ("group_id" INTEGER NOT NULL, "active" INTEGER NOT NULL, "amount" REAL NOT NULL, "data" BLOB, PRIMARY KEY ("group_id", "active"))
INSERT INTO `samples` (`group_id`) VALUES ($1)
DELETE FROM `samples` AS t WHERE t.`group_id` = $1
"#,
    );
}

#[test]
fn sqlite_distinguishes_null_types_errors_and_exhaustion() {
    fixture("results.lang", b"ok\n");
}

#[test]
fn mismatched_columns_dialects_and_live_cursor_loans_are_rejected() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("main.lang");
    std::fs::write(
        dir.path().join("preview.lang"),
        include_str!("fixtures/sql/preview.lang"),
    )
    .unwrap();
    let prefix = r#"
        import /sql/core;
        import /sqlite as db;
        import ./preview as p;
        import /string as str;
        fn scores() -> Query<db::SQLite, Column<db::SQLite, i64>> {
            scan(db::SQLite {}, "users", column::<db::SQLite, i64>("score"))
        }
        fn names() -> Query<p::Preview, Column<p::Preview, str::String>> {
            scan(p::Preview {}, "users", column::<p::Preview, str::String>("name"))
        }
        fn target() -> Table<db::SQLite, i64, Column<db::SQLite, i64>> {
            Table::<db::SQLite, i64, Column<db::SQLite, i64>> {
                db: db::SQLite {}, name: "users", columns: column::<db::SQLite, i64>("score"),
            }
        }
        fn run() -> Result<void, db::SqliteError> {
            let conn = db::open_memory()?;
    "#;
    for (invalid, message) in [
        (r#"let _ = scores().where(|s| s.ge("low"));"#, "operand"),
        ("let _ = scores().where(|s| s.is_null());", "is_null"),
        ("let _ = scores().where(|s| true);", "Predicate"),
        ("let _ = scores().select(|s| 3);", "project"),
        (r#"let _ = target().insert(|s| s, "high");"#, "bind_insert"),
        (
            "let _ = target().insert(|s| s, Option::Some(7));",
            "bind_insert",
        ),
        (
            "let _ = target().insert(|s| (s, s), (1, true));",
            "bind_insert",
        ),
        ("let _ = target().delete_where(|s| true);", "Predicate"),
        (
            "let _ = scores().take(1).delete_where(|s| s.eq(1));",
            "delete_where",
        ),
        (r#"let _ = names().where(|s| s.db::glob("*"));"#, "glob"),
        (
            r#"let _ = scores().where(|s| s.eq(column::<p::Preview, i64>("id")));"#,
            "operand",
        ),
        ("let _ = names().fetch_all(&conn);", "open_rows"),
        (
            "let @rows = scores().fetch(&conn)?; db::close(move conn)?; let _ = rows.next();",
            "conflicting borrow",
        ),
    ] {
        let src =
            format!("{prefix}{invalid}\n Result::Ok(()) }} fn main() -> void {{ let _ = run(); }}");
        std::fs::write(&file, src).unwrap();
        let mut sources = SourceMap::new();
        let errors = compile_file(&mut sources, &file, None)
            .and_then(|p| check_main(p, &Default::default()))
            .err()
            .unwrap_or_else(|| panic!("expected rejection of {invalid}"));
        let text = errors[0].render_plain(&sources);
        assert!(text.contains(message) && text.contains(invalid), "{text}");
    }
}
