//! Variant exclusions must describe every possible member, including values
//! that pass through generic functions and arrays with erased indices.

#[path = "support/program.rs"]
pub mod program;

use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};

#[test]
fn empty_field_and_absent_optional_input_do_not_introduce_a_borrowed_variant() {
    let source = r#"
import /fmt/raw as out;
enum Token { Number(&i64), Name(&[u8]), Nil }
struct List { items: Array<Token>; }
struct Query { extra: Option<List>; }
fn empty() -> List { List { items: [] } }
fn query() -> Query { Query { extra: Option::None } }
fn append<T>(out: &mut Array<T>, input: Array<T>) -> void {
    for (item in move input) { push(out, move item); }
}
fn build(q: Query, n: &i64) -> Array<Token> {
    let @out = empty();
    push(&mut out.items, Token::Number(n));
    push(&mut out.items, Token::Nil);
    match (move q.extra) {
        Option::Some(xs) => append(&mut out.items, move xs.items),
        Option::None => {},
    }
    move out.items
}
fn main() -> void {
    let n: i64 = 42;
    for (item in build(query(), &n)) {
        match (move item) {
            Token::Number(x) => out::write_i64(*x),
            Token::Name(name) => { for (byte in name) { out::write_i64(*byte as i64); } },
            Token::Nil => {},
        }
    }
}
"#;
    assert_eq!(program::run("optional.lang", source), b"42");
}

const DYNAMIC: &str = r#"
    let @xs = array::<Token<&i64>>();
    push(&mut xs, Token::Text(&n));
    append(&mut xs, [Token::Nil, Token::Order(Field { label: Label::Position(1) })]);
"#;
const LITERAL: &str = "let @xs: Array<Token<&i64>> = [Token::Text(&n)];";

fn nested_members(initial: &str, change: &str) -> String {
    let source = r#"
import /fmt/raw as out;
enum Label<T> { Name(T), Position(usize) }
struct Field<T> { label: Label<T>; }
enum Token<T> { Text(T), Order(Field<T>), Nil }

fn append<T>(out: &mut Array<T>, items: Array<T>) -> void {
    for (item in move items) { push(out, move item); }
}
fn through<T>(xs: Array<T>) -> Array<T> { move xs }
fn replace<T>(slot: &mut T, item: T) -> void { *slot = move item; }
fn inspect(items: Array<Token<&i64>>) -> i64 {
    let @count: i64 = 0;
    let guard = &count;
    for (item in move items) {
        match (move item) {
            Token::Order(f) => {
                match (move f.label) {
                    Label::Name(value) => { count = *value; },
                    Label::Position(_) => {},
                }
            },
            Token::Text(_) => {},
            Token::Nil => {},
        }
    }
    *guard
}
fn main() -> void {
    let n: i64 = 42;
    INITIAL
    CHANGE
    out::write_i64(inspect(through(move xs)));
}
"#;
    source.replace("INITIAL", initial).replace("CHANGE", change)
}

fn reject_conflict(source: &str) {
    let errors = program::capability_rejection("active.lang", source);
    assert!(
        errors.iter().any(
            |error| error.code == DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow)
        ),
        "{errors:?}"
    );
}

#[test]
fn an_inactive_inner_tag_does_not_exclude_its_enclosing_payload() {
    let source = nested_members(DYNAMIC, "");
    assert_eq!(program::run("inactive.lang", &source), b"0");
    reject_conflict(&source.replace("Token::Order(f) => {", "Token::Order(f) => { count = 1;"));
}

#[test]
fn both_sides_of_a_join_can_exclude_a_payload_for_different_reasons() {
    let source = nested_members(
        DYNAMIC,
        "if (n == 0) { xs = through([Token::Text(&n), Token::Nil]); }",
    );
    assert_eq!(program::run("merge.lang", &source), b"0");
}

#[test]
fn writes_through_an_erased_index_update_the_possible_tags() {
    for change in [
        "push(&mut xs, ITEM);",
        "append(&mut xs, [Token::Nil, ITEM]);",
        "if (n > 0) { push(&mut xs, ITEM); }",
        "xs[0] = ITEM;",
        "let p = &mut xs[0]; *p = ITEM; drop p;",
        "replace(&mut xs[0], ITEM);",
        "for (p in &mut xs[..]) { *p = ITEM; }",
        "clear(&mut xs); push(&mut xs, ITEM);",
        "xs = [ITEM];",
    ] {
        for initial in [LITERAL, DYNAMIC] {
            let source = nested_members(initial, change);
            let valid = source.replace("ITEM", "Token::Order(Field { label: Label::Position(0) })");
            assert_eq!(program::run("inactive.lang", &valid), b"0", "{change}");
            let invalid = source.replace("ITEM", "Token::Order(Field { label: Label::Name(&n) })");
            reject_conflict(&invalid);
        }
    }
}

#[test]
fn a_borrowed_member_field_keeps_the_new_variant_across_generic_replacement() {
    let source = r#"
import /fmt/raw as out;
enum Token { Text(&i64), Number(&i64), Nil }
struct Row { item: Token; }
fn replace<T>(slot: &mut T, value: T) -> void { *slot = move value; }
fn main() -> void {
    let n: i64 = 42;
    INITIAL
    CHANGE
    let @count: i64 = 0;
    let guard = &count;
    for (row in move rows) {
        match (move row.item) {
            Token::Number(x) => { count = *x; },
            Token::Text(_) => {},
            Token::Nil => {},
        }
    }
    out::write_i64(*guard);
}
"#;
    for initial in [
        "let @rows = [Row { item: Token::Text(&n) }];",
        "let @rows = array::<Row>(); push(&mut rows, Row { item: Token::Text(&n) });",
    ] {
        for change in [
            "rows[0].item = VALUE;",
            "replace(&mut rows[0].item, VALUE);",
            "for (r in &mut rows[..]) { (*r).item = VALUE; }",
            "for (r in &mut rows[..]) { replace(&mut (*r).item, VALUE); }",
        ] {
            let source = source.replace("INITIAL", initial).replace("CHANGE", change);
            let valid = source.replace("VALUE", "Token::Nil");
            assert_eq!(program::run("row.lang", &valid), b"0", "{change}");
            reject_conflict(&source.replace("VALUE", "Token::Number(&n)"));
        }
    }
}
