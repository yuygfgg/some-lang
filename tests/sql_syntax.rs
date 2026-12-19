//! Exercise query expansion independently of a database or a C toolchain.
#[path = "support/program.rs"]
pub mod program;

use some_lang::compile_source;

const DIALECT: &str = r#"
import /fmt/raw as out;
import /sql as sql;

struct Test {}
impl sql::placeholder<i64>(db: &Test, out: &mut Array<u8>, position: usize) { push(out, 63); }
impl sql::identifier(db: &Test, out: &mut Array<u8>, name: &[u8]) { sql::append_sql(out, name); }
impl sql::ordering(db: &Test, out: &mut Array<u8>, key: sql::Field, desc: bool) { sql::standard_order(db, out, key, desc); }
impl sql::pagination(db: &Test, out: &mut Array<u8>, limit: Option<usize>, offset: usize) {}
impl sql::parameter<Test, i64>(n: i64) { n }

fn users() -> sql::Query<Test, sql::Column<Test, i64>> {
    sql::scan(Test {}, "users", sql::column::<Test, i64>("age"))
}

fn sample(x: i64) -> i64 { out::write_i64(x); out::write_bytes("\n"); x }
struct Limits { where: i64; }
fn nested(x: i64, y: i64) -> i64 { x + y }
"#;

fn source(expression: &str) -> String {
    format!(
        r#"{DIALECT}
fn main() -> void {{
    let lo = 17;
    let limits = Limits {{ where: lo }};
    let orderby = 2;
    let q = {expression};
    let cmd = sql::compile(move q);
    out::write_bytes(&cmd.text[..]);
    for (v in &cmd.params[..]) {{ out::write_bytes(" "); out::write_i64(*v); }}
}}
"#
    )
}

fn clauses(body: &str) -> String {
    source(&format!("@(sql::query) {{ {body} }}"))
}

fn rejected_at(src: &str, expected: &str) {
    let errors = compile_source("query.lang", src).unwrap_err();
    let at = errors[0].primary;
    assert_eq!(
        src.get(at.start as usize..at.end as usize),
        Some(expected),
        "{errors:?}"
    );
}

#[test]
fn predicate_methods_and_operators_build_the_same_query() {
    let methods = r#"
        users().sql::where(|u| u.sql::ge(sample(lo + 1)).sql::and(u.sql::le(21).sql::or(u.sql::ne(70)).sql::not()))
               .sql::or_where(|u| { let n = if (lo > 9 && lo < 50) { 90 } else { 0 }; u.sql::lt(n) })
               .sql::join(users().sql::where(|v| v.sql::gt(3)), |u, v| u.sql::eq(v))
               .sql::select(|pair| pair.0)
"#;
    let operators = r#"
        users().sql::where(|u| u >= sample(lo + 1) && !(u <= 21 || u != 70))
               .sql::or_where(|u| { let n = if (lo > 9 && lo < 50) { 90 } else { 0 }; u < n })
               .sql::join(users().sql::where(|v| v > 3), |u, v| u == v)
               .sql::select(|pair| pair.0)
"#;
    let output = program::run("operators.lang", &source(operators));
    assert_eq!(output, program::run("methods.lang", &source(methods)));
    let output = String::from_utf8(output).unwrap();
    assert!(output.starts_with("18\nSELECT "), "{output}");
    assert!(
        output.contains("((t.age >= ?) AND (NOT ((t.age <= ?) OR (t.age <> ?)))) OR (t.age < ?)"),
        "{output}"
    );
    assert!(output.contains("WHERE t.age > ?"), "{output}");
    assert!(output.ends_with("ON l.c0 = r.c0 18 21 70 90 3"), "{output}");
}

#[test]
fn the_dialect_parameter_mapping_selects_the_literal_width() {
    let query = r#"
        sql::scan(Test {}, "users", sql::column::<Test, u8>("age"))
            .sql::where(|age| age >= 18)
    "#;
    let program = source(query) + "impl sql::parameter<Test, u8>(n: u8) { n as i64 }";
    assert_eq!(
        program::run("byte.lang", &program),
        b"SELECT t.age FROM users AS t WHERE t.age >= ? 18"
    );
    rejected_at(&program.replace(">= 18", ">= 256"), "256");
}

#[test]
fn ordering_columns_conflicts_only_when_the_backend_implements_dialect() {
    let declarations = |backend: &str| {
        format!(
            r#"import /ops as ops;
            {DIALECT}
            struct Local {{}}
            impl ops::partial_cmp(a: &sql::Column<{backend}, i64>, b: &sql::Column<{backend}, i64>) {{
                Option::Some(ops::Ordering::Equal)
            }}
            "#
        )
    };
    let distinct = declarations("Local")
        + r#"fn main() -> void {
            let field = sql::column::<Local, i64>("local");
            if (field < field || field != field) { abort(); }
            let age = sql::column::<Test, i64>("age");
            let p: sql::Predicate<Test> = age < age;
        }"#;
    program::run("distinct.lang", &distinct);

    // A conflicting result must fail even when the program never compares columns.
    let conflict = declarations("Test") + "fn main() -> void {}";
    let errors = compile_source("conflict.lang", &conflict).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("conflicting determined parameters")),
        "{errors:?}"
    );
}

#[test]
fn where_clause_keeps_precedence_and_evaluates_host_values_once() {
    let query = r#"
        from u in users()
        where u >= sample(lo + 1) && !(u <= sample(21) || u != sample(70))
        select u
"#;
    assert_eq!(
        program::run("query.lang", &clauses(query)),
        b"18\n21\n70\nSELECT t.age FROM users AS t WHERE (t.age >= ?) AND (NOT ((t.age <= ?) OR (t.age <> ?))) 18 21 70"
    );
}

#[test]
fn ordinary_calls_in_the_source_and_where_block_keep_boolean_operators() {
    let query = r#"
        from u in lo.where(|x| x > 9 && x < 50)
        where { if (lo > 9 || sample(10) > 0) { u < 90 } else { u == 0 } }
        select u
"#;
    let program = format!(
        r#"{}
fn check(x: i64, @test: fn(i64) -> bool) -> sql::Query<Test, sql::Column<Test, i64>> = .where {{
    if (!test(x)) {{ abort(); }}
    users()
}}"#,
        clauses(query)
    );
    assert_eq!(
        program::run("query.lang", &program),
        b"SELECT t.age FROM users AS t WHERE t.age < ? 90"
    );
}

#[test]
fn clause_keywords_can_name_fields_variables_and_the_range_binding() {
    let query = r#"
        from select in users().sql::where(|n| n.sql::gt(3))
        where select >= nested(limits.where, orderby)
        orderby select descending
        select select
"#;
    assert_eq!(
        program::run("query.lang", &clauses(query)),
        b"SELECT t.age FROM users AS t WHERE (t.age > ?) AND (t.age >= ?) ORDER BY t.age DESC NULLS LAST 3 19"
    );
}

#[test]
fn query_rejects_ordinary_calls_even_when_the_predicate_is_already_typed() {
    for expression in [
        "users().sql::where(|u| u > 3)",
        "users().sql::where(|u| u.sql::gt(3))",
        "users().sql::take(1)",
    ] {
        let src = clauses(expression);
        let errors = compile_source("query.lang", &src).unwrap_err();
        let error = &errors[0];
        assert!(error.message.contains("expected 'from'"), "{error:?}");
        assert!(error.message.contains("without @(query)"), "{error:?}");
        let at = error.primary;
        assert_eq!(&src[at.start as usize..at.end as usize], "users");
    }
}

#[test]
fn predicate_operators_reject_incompatible_inputs_and_boolean_contexts() {
    for (expr, site) in [
        ("u == true", "=="),
        ("u != Option::None::<i64>", "!="),
        (r#"u < sql::column::<Test, bool>("flag")"#, "<"),
        ("u > 1 && true", "&&"),
        ("if (u > 1) { u == 0 } else { u == 2 }", "u > 1"),
    ] {
        rejected_at(&source(&format!("users().sql::where(|u| {expr})")), site);
    }
}

#[test]
fn query_diagnostics_highlight_original_operators_and_captured_names() {
    for (expr, site) in [
        ("from u in users() where u + 1 select u", "+"),
        ("from u in users() where u > min_age select u", "min_age"),
        ("from u in users() select u.missing", "missing"),
        ("from u in users() select", "select"),
        ("from u in users() orderby u where u < 5 select u", "where"),
    ] {
        rejected_at(&clauses(expr), site);
    }
}
