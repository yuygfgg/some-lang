//! Exercise query expansion independently of a database or a C toolchain.
#[path = "support/program.rs"]
pub mod program;

use some_lang::compile_source;

const DIALECT: &str = r#"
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

fn sample(x: i64) -> i64 { print_i64(x); print("\n"); x }
struct Limits { where: i64; }
fn nested(x: i64, y: i64) -> i64 { x + y }
"#;

fn source(query: &str) -> String {
    format!(
        r#"{DIALECT}
fn main() -> void {{
    let lo = 17;
    let limits = Limits {{ where: lo }};
    let orderby = 2;
    let q = @(sql::query) {{ {query} }};
    let cmd = sql::compile(move q);
    print(&cmd.text[..]);
    for (v in &cmd.params[..]) {{ print(" "); print_i64(*v); }}
}}
"#
    )
}

#[test]
fn qualified_predicates_keep_precedence_and_evaluate_host_values_once() {
    let query = r#"
        users().sql::where(|u| u >= sample(lo + 1) && !(u <= 21 || u != 70))
               .sql::or_where(|u| { let n = if (lo > 9 && lo < 50) { 90 } else { 0 }; u < n })
               .sql::join(users().sql::where(|v| v > 3), |u, v| u == v)
               .sql::select(|pair| pair.0)
"#;
    let output = String::from_utf8(program::run("query.lang", &source(query))).unwrap();
    assert!(output.starts_with("18\nSELECT "), "{output}");
    assert!(
        output.contains("((t.age >= ?) AND (NOT ((t.age <= ?) OR (t.age <> ?)))) OR (t.age < ?)"),
        "{output}"
    );
    assert!(output.contains("WHERE t.age > ?"), "{output}");
    assert!(output.ends_with("ON l.c0 = r.c0 18 21 70 90 3"), "{output}");
}

#[test]
fn clause_keywords_can_name_fields_variables_and_the_range_binding() {
    let query = r#"
        from select in users().sql::where(|n| n > 3)
        where select >= nested(limits.where, orderby)
        orderby select descending
        select select
"#;
    assert_eq!(
        program::run("query.lang", &source(query)),
        b"SELECT t.age FROM users AS t WHERE (t.age > ?) AND (t.age >= ?) ORDER BY t.age DESC NULLS LAST 3 19"
    );
}

#[test]
fn query_diagnostics_highlight_original_operators_and_captured_names() {
    for (expr, site) in [
        ("users().sql::where(|u| u + 1)", "+"),
        ("users().sql::where(|u| u > min_age)", "min_age"),
        ("users().sql::select(|u| u.missing)", "missing"),
        ("from u in users() select", "select"),
        ("from u in users() orderby u where u < 5 select u", "where"),
    ] {
        let src = source(expr);
        let errors = compile_source("query.lang", &src).unwrap_err();
        let at = errors[0].primary;
        assert_eq!(&src[at.start as usize..at.end as usize], site, "{errors:?}");
    }
}
