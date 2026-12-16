use super::*;
use some_lang::{compile_source, frontend::parse_source, source::SourceMap};

fn parsed(text: &str) -> Vec<Symbol> {
    let mut sources = SourceMap::new();
    let id = sources.add_file("main.lang", text).unwrap();
    let parsed = parse_source(id, text);
    collect(&parsed.file, sources.file(id).unwrap(), None).0
}

fn named<'a>(symbols: &'a [Symbol], name: &str) -> &'a Symbol {
    symbols.iter().find(|s| s.name == name).unwrap()
}

fn slice(text: &str, span: Span) -> &str {
    &text[span.start as usize..span.end as usize]
}

#[test]
fn names_and_signatures_follow_source_visibility() {
    let text = r#"
        export struct Gauge<T> { value: T; private secret: i64; }
        export enum State { Idle, Ready(Gauge<i64>), }
        export fn sample(n: i64, g: &Gauge<i64>) -> i64 = g.read { (*g).value + n }
        gen count() -> i64 { yield 1; }
        interface<X> fn reset(x: &mut X) -> void;
    "#;
    let symbols = parsed(text);
    for symbol in &symbols {
        assert_eq!(slice(text, symbol.name_span), symbol.name);
    }
    assert_eq!(named(&symbols, "Gauge").detail, "struct Gauge<T>");
    assert_eq!(named(&symbols, "value").owner.as_deref(), Some("Gauge"));
    assert!(named(&symbols, "value").exported);
    assert!(!named(&symbols, "secret").exported);
    assert_eq!(named(&symbols, "Ready").detail, "State::Ready(Gauge<i64>)");
    assert_eq!(named(&symbols, "count").detail, "gen count() -> i64");
    assert_eq!(named(&symbols, "reset").kind, Kind::Interface);
    let method = named(&symbols, "read");
    assert_eq!(method.kind, Kind::Method);
    assert!(method.exported);
    assert_eq!(method.owner.as_deref(), Some("Gauge"));
    assert_eq!(method.parameters, ["n: i64"]);
    assert_eq!(
        named(&symbols, "sample").parameters,
        ["n: i64", "g: &Gauge<i64>"]
    );
    assert_eq!(
        method.detail,
        "fn sample(n: i64, g: &Gauge<i64>) -> i64 = g.read"
    );
}

#[test]
fn scopes_exclude_initializers_and_unrelated_branches() {
    let text = r#"
        fn visit<T>(arg: T) -> void {
            let (left, right) = (arg, 7);
            for (i in 0..right) { print_i64(i); }
            let f = |x| with (bias = right) x + bias;
            match (left) { Option::Some(v) => f(v), Option::None => 0, };
        }
    "#;
    let symbols = parsed(text);
    let scope = |name| slice(text, named(&symbols, name).scope.unwrap());
    assert!(scope("T").starts_with("fn visit"));
    assert!(scope("arg").starts_with('{'));
    assert!(scope("left").trim_start().starts_with("for"));
    assert_eq!(scope("i"), "{ print_i64(i); }");
    assert_eq!(scope("x"), "x + bias");
    assert_eq!(scope("bias"), scope("x"));
    assert_eq!(scope("v"), "f(v)");
    assert_eq!(named(&symbols, "x").kind, Kind::Parameter);
}

#[test]
fn typed_mir_resolves_locals_by_declaration_span() {
    let text = r#"
        struct Point { x: i64; }
        fn make() -> Point { Point { x: 3 } }
        fn main() -> void {
            let p = make();
            let (n, valid) = (p.x, true);
            let @sample = [n, 1];
            { let n = &sample[..]; }
        }
    "#;
    let program = compile_source("main.lang", text).unwrap();
    let parsed = parse_source(program.file, text);
    let (symbols, _) = collect(
        &parsed.file,
        program.sources.file(program.file).unwrap(),
        Some(&program),
    );
    assert_eq!(named(&symbols, "p").detail, "let p: Point");
    assert_eq!(named(&symbols, "valid").detail, "let valid: bool");
    assert_eq!(named(&symbols, "sample").detail, "let @sample: Array<i64>");
    let names: Vec<_> = symbols
        .iter()
        .filter(|s| s.name == "n")
        .map(|s| s.detail.as_str())
        .collect();
    assert_eq!(names, ["let n: i64", "let n: &[i64]"]);
}

#[test]
fn incomplete_member_access_keeps_record_type_and_scope() {
    assert!(parsed("").is_empty());
    for tail in ["p. }", "p.", "\n  "] {
        let text = format!("fn main() -> void {{ let p = Point {{ x: 1 }}; {tail}");
        let symbols = parsed(&text);
        let p = named(&symbols, "p");
        assert_eq!(p.ty.as_deref(), Some("Point"));
        let cursor = text.find("p.").map_or(text.len(), |dot| dot + 2);
        let scope = p.scope.unwrap();
        assert!((scope.start..scope.end).contains(&(cursor as u32)));
    }
    assert!(parsed("fn () -> void { let _ = 1; }").is_empty());
    let symbols = parsed("fn f() -> void { let p = model::Point:: <i64> { x: 1 }; p.");
    assert_eq!(
        named(&symbols, "p").ty.as_deref(),
        Some("model::Point<i64>")
    );
}

#[test]
fn imported_headers_hide_private_fields_and_local_bindings() {
    let text = r#"
        export struct Data<T> { private key: T; index: usize; }
        fn hidden() -> void {}
        export fn first(d: &Data<i64>) -> usize = .get { let x = (*d).index; x }
    "#;
    let mut sources = SourceMap::new();
    let id = sources.add_file("lib.lang", text).unwrap();
    let file = parse_source(id, text).file;
    let mut symbols = exports(&file, sources.file(id).unwrap());
    symbols.sort_by(|a, b| a.name.cmp(&b.name));
    let names: Vec<_> = symbols.iter().map(|s| s.name.as_str()).collect();
    assert_eq!(names, ["Data", "first", "get", "index"]);
}

#[test]
fn multiple_specializations_do_not_pick_a_concrete_local_type() {
    let text = r#"
        fn copy<T: Copy>(item: T) -> T {
            let copied = item;
            copied
        }
        fn main() -> void {
            let value = copy(42);
            let flag = copy(false);
        }
    "#;
    let program = compile_source("main.lang", text).unwrap();
    let file = parse_source(program.file, text).file;
    let (symbols, _) = collect(
        &file,
        program.sources.file(program.file).unwrap(),
        Some(&program),
    );
    assert_eq!(named(&symbols, "value").ty.as_deref(), Some("i64"));
    assert_eq!(named(&symbols, "flag").ty.as_deref(), Some("bool"));
    let copied = named(&symbols, "copied");
    assert!(
        !matches!(copied.ty.as_deref(), Some("i64" | "bool")),
        "{copied:?}"
    );
}

#[test]
fn inferred_types_use_declared_generic_names() {
    let text = r#"
        struct Sample<T> { value: T; }
        fn inspect<Value>(sample: &Sample<Value>) -> void {
            let field = &(*sample).value;
        }
    "#;
    let program = compile_source("sample.lang", text).unwrap();
    let file = parse_source(program.file, text).file;
    let (symbols, _) = collect(
        &file,
        program.sources.file(program.file).unwrap(),
        Some(&program),
    );
    assert_eq!(named(&symbols, "field").detail, "let field: &Value");
}

#[test]
fn selector_owners_distinguish_type_parameters_from_nominal_types() {
    let symbols = parsed(
        r#"
        interface<T> fn clone(value: &T) -> T = .duplicate;
        fn size<T>(values: &Array<T>) -> usize = .length { len(values) }
        gen repeat<I: Iterator<Item = _>>(iter: I, item: Item) -> Item = item.again { yield item; }
    "#,
    );
    assert!(named(&symbols, "duplicate").owner.is_none());
    assert_eq!(named(&symbols, "length").owner.as_deref(), Some("Array"));
    let method = named(&symbols, "again");
    assert!(method.owner.is_none());
    assert_eq!(method.parameters, ["iter: I"]);
    assert_eq!(named(&symbols, "Item").kind, Kind::TypeParameter);
}

#[test]
fn call_sites_include_nested_expressions_and_closure_bodies() {
    let text = "fn run() -> void { let f = |x| outer(inner(x), 2); f(0); }";
    let mut sources = SourceMap::new();
    let id = sources.add_file("calls.lang", text).unwrap();
    let file = parse_source(id, text).file;
    let (_, references) = collect(&file, sources.file(id).unwrap(), None);
    assert_eq!(references.calls.len(), 3);
}
