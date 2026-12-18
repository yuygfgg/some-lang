//! Navigation in source that a transformation can retain as declarations.

use super::*;
use some_lang::driver::editor::{self, MetaMode};
use std::path::Path;

fn sdk() -> &'static Path {
    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std"))
}

fn syntax(source: &str) -> Snapshot {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().canonicalize().unwrap().join("app.lang");
    let buffers = BTreeMap::from([(entry.clone(), source.into())]);
    Snapshot::new(
        editor::transformation_syntax(&entry, &buffers, sdk()).unwrap(),
        BTreeMap::new(),
    )
}

#[test]
fn route_handlers_are_usable_before_execution_and_with_execution_disabled() {
    let entry = sdk()
        .parent()
        .unwrap()
        .join("examples/web_notes/app.lang")
        .canonicalize()
        .unwrap();
    let text = std::fs::read_to_string(&entry).unwrap();
    let buffers = BTreeMap::from([(entry.clone(), text)]);
    for report in [
        editor::transformation_syntax(&entry, &buffers, sdk()).unwrap(),
        editor::check_with_meta(&entry, &buffers, sdk(), MetaMode::Off),
    ] {
        let s = Snapshot::new(report, BTreeMap::new());
        let tokens = token_kinds(&s);
        for name in ["health", "list", "show", "create", "erase"] {
            let signature = format!("fn {name}(");
            assert!(hover(&s, &format!("fn {name}")).starts_with(&signature));
            assert!(s.outline().iter().any(|d| d.name == name));
            assert!(tokens
                .iter()
                .any(|(text, kind, flags)| { text == name && kind == "function" && *flags == 1 }));
        }
        assert_eq!(hover(&s, "json.tit"), "title: String");
        assert_eq!(hover(&s, "fn create(jso"), "json: NewNote");
        assert_eq!(hover(&s, "byte_len(&jso"), "json: NewNote");
        assert!(labels(&s, "byte_len(&json.").contains(&"title".to_owned()));
        assert_eq!(
            s.definition(after(&s, "json.tit")).unwrap().range.start,
            after(&s, "struct NewNote { ")
        );
        for (name, file) in [
            ("web::Rep", "reply.lang"),
            ("@(tabl", "derive.lang"),
            ("order_by_des", "query.lang"),
            ("@(quer", "syntax.lang"),
            ("db::tabl", "driver.lang"),
            ("db::last_insert_ro", "database.lang"),
            (".inser", "table.lang"),
            (".delete_whe", "query.lang"),
            ("conn = datab", "app.lang"),
        ] {
            let location = s.definition(after(&s, name)).unwrap();
            assert!(location.uri.path().ends_with(file), "{name}: {location:?}");
        }
        assert_eq!(
            s.definition(after(&s, ".execute(&con"))
                .unwrap()
                .range
                .start,
            positions::position(
                s.file(),
                s.file().text().rfind("conn = database").unwrap() as u32
            )
            .unwrap()
        );
        assert!(s.definition(after(&s, "from note in not")).is_none());
        assert!(labels(&s, "where note.id").is_empty());
        assert!(!tokens.iter().any(|(text, ..)| text.contains("where note")));
        assert!(tokens
            .iter()
            .any(|(text, ty, _)| text == "\"ok\"" && ty == "string"));
    }
}

#[test]
fn query_predicates_keep_the_range_variable_inside_generated_parentheses() {
    let s = check(
        r#"import /sql;
import /sqlite as db;
@(table)
struct Item { id: i64; }
fn main() -> void {
    let wanted = 1;
    let q = @(query) {
        from item in items(db::SQLite {})
        where item.id == wanted
        select item
    };
}"#,
        &[],
    );
    assert!(s.diagnostics.is_empty(), "{:?}", s.diagnostics);
    for use_site in ["where ite", "select ite"] {
        assert_eq!(
            s.definition(after(&s, use_site)).unwrap().range.start,
            after(&s, "from ")
        );
    }
    assert_eq!(
        s.definition(after(&s, "where item.i")).unwrap().range.start,
        after(&s, "struct Item { ")
    );
    assert_eq!(
        s.definition(after(&s, "== want")).unwrap().range.start,
        Position::new(5, 8)
    );
    assert!(!labels(&s, "};").contains(&"item".into()));
}

#[test]
fn a_failed_inner_transformation_keeps_the_last_completed_round() {
    let snapshot = check(
        r#"import /meta as m;
@(|f| m::append([m::text("fn generated() -> i64 { 2 }")])) {
    fn kept(n: i64) -> i64 {
        let x = @(|f| Result::Err(m::error("stop"))) { domain text };
        n + generated()
    }
}"#,
        &[],
    );
    assert!(!snapshot.diagnostics.is_empty());
    assert_eq!(hover(&snapshot, "fn kep"), "fn kept(n: i64) -> i64");
    assert_eq!(hover(&snapshot, "        n"), "n: i64");
    assert_eq!(hover(&snapshot, "+ gener"), "fn generated() -> i64");
    assert!(snapshot
        .expansion(Some(after(&snapshot, "m::app")))
        .is_some());
    assert!(snapshot.expansion(None).is_none());
    assert!(snapshot.definition(after(&snapshot, "domain")).is_none());
}

#[test]
fn previews_from_an_unfinished_round_do_not_turn_its_dsl_into_code() {
    let s = check(
        r#"import /meta as m;
fn ignored() -> i64 { 1 }
@(|f| m::keep()) {
    fn read() -> i64 {
        let first = @(|f| m::replace(m::text("1"))) { SELECT ignored() };
        @(|f| Result::Err(m::error("stop"))) { SELECT another }
    }
}"#,
        &[],
    );
    let preview = s.expansion(Some(after(&s, "m::rep"))).unwrap();
    assert_eq!(preview.text, "1");
    assert!(s.expansion(None).is_none());
    assert!(s.definition(after(&s, "SELECT igno")).is_none());
    assert!(!token_kinds(&s)
        .iter()
        .any(|(text, ..)| text.contains("SELECT")));
    assert_eq!(hover(&s, "fn rea"), "fn read() -> i64");
}

#[test]
fn generated_rows_resolve_fields_without_exposing_their_private_names() {
    let source = r#"import /meta as m;
struct __Row_0 { value: bool; }
@(|f| m::keep()) {
    fn read() -> i64 {
        let row = @(|f| {
            let name = m::fresh("Row");
            let strings = m::fresh("strings");
            let @item = m::text("import /string as ");
            m::emit(&mut item, &strings);
            m::emit(&mut item, "; struct ");
            m::emit(&mut item, &name);
            m::emit(&mut item, " { value: i64; title: ");
            m::emit(&mut item, &strings);
            m::emit(&mut item, "::String; }");
            let expr = m::concat([
                move name, m::text(" { value: 1, title: "), move strings, m::text("::new() }"),
            ]);
            Result::Ok(m::Expansion { primary: Option::Some(move expr), items: [move item] })
        }) { column };
        let view = &row;
        let text = &(*view).title;
        row.value
    }
}"#;
    let checked = check(source, &[]);
    assert!(checked.diagnostics.is_empty(), "{:?}", checked.diagnostics);
    assert_eq!(hover(&checked, "row.val"), "value: i64");
    assert_eq!(hover(&checked, "(*view).tit"), "title: String");
    let field = checked.definition(after(&checked, "row.val")).unwrap();
    assert_eq!(field.range.start, after(&checked, "let row = @("));
    assert_eq!(
        checked.definition(after(&checked, "(*view).tit")).unwrap(),
        field
    );
    assert!(labels(&checked, "row.").contains(&"value".into()));
    assert_eq!(hover(&checked, "let row"), "let row: __Row_0");
    assert_eq!(
        checked
            .outline()
            .iter()
            .filter(|item| item.name.starts_with("__Row"))
            .count(),
        1
    );
    // While expansion is pending, another struct can have the same field.
    let draft = syntax(source);
    assert!(draft.definition(after(&draft, "row.val")).is_none());
}

#[test]
fn a_complete_rewrite_retires_the_provisional_declarations() {
    let source = r#"import /meta as m;
fn value() -> i64 { 1 }
@(|f| m::replace(m::text("fn generated() -> i64 { 2 }"))) {
    fn discarded() -> i64 { value() }
}"#;
    let draft = syntax(source);
    assert_eq!(hover(&draft, "fn disc"), "fn discarded() -> i64");
    assert!(draft.definition(after(&draft, "{ val")).is_some());

    let checked = check(source, &[]);
    assert!(checked.diagnostics.is_empty(), "{:?}", checked.diagnostics);
    assert!(checked.outline().iter().any(|s| s.name == "generated"));
    assert!(!checked.outline().iter().any(|s| s.name == "discarded"));
    assert!(checked.definition(after(&checked, "{ val")).is_none());
    assert!(!token_kinds(&checked)
        .iter()
        .any(|(text, ..)| text.contains("discarded")));
}

#[test]
fn a_later_round_preserves_copies_on_both_sides_of_a_nested_site() {
    let s = check(
        r#"import /meta as m;
@(|f| m::keep()) {
    fn before(x: i64) -> i64 { x }
    @(|f| m::keep()) {
        fn nested(x: i64) -> i64 { let local = before(x); local }
    }
    fn after(x: i64) -> i64 { nested(x) }
}"#,
        &[],
    );
    assert!(s.diagnostics.is_empty(), "{:?}", s.diagnostics);
    for name in ["before", "nested", "after"] {
        assert_eq!(
            hover(&s, &format!("fn {name}")),
            format!("fn {name}(x: i64) -> i64")
        );
    }
    assert_eq!(hover(&s, "; loc"), "let local: i64");
    assert_eq!(
        s.definition(after(&s, "= bef")).unwrap().range.start,
        Position::new(2, 7)
    );
    assert_eq!(
        s.definition(after(&s, "{ nest")).unwrap().range.start,
        Position::new(4, 11)
    );
}

#[test]
fn incomplete_handlers_keep_their_scopes_and_leave_opaque_text_alone() {
    let s = syntax(concat!(
        "fn data() -> i64 { 0 }\r\n",
        "@(make) r#\"fn hidden() -> i64 { data() }\"#\r\n",
        "@(group) {\r\n",
        "    @(method(\"/one\")) fn one(id: i64) -> i64 { id }\r\n",
        "    @(method(\"/two\")) fn two(id: bool) -> void {\r\n",
        "        let value = @(opaque) { data() };\r\n",
        "        if (/* note */ id) { data(); }\r\n",
        "        let unfinished = ",
    ));
    assert_eq!(hover(&s, "{ id"), "id: i64");
    assert_eq!(hover(&s, "note */ id"), "id: bool");
    assert_eq!(hover(&s, "id) { dat"), "fn data() -> i64");
    assert!(s.definition(after(&s, "opaque) { dat")).is_none());
    assert!(!s.outline().iter().any(|d| d.name == "hidden"));
    assert!(labels(&s, "let unfinished = ").contains(&"value".to_owned()));
    assert!(!labels(&s, "note").contains(&"value".to_owned()));
    assert!(token_kinds(&s)
        .iter()
        .any(|(v, t, _)| v == "/* note */" && t == "comment"));
}
