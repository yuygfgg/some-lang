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

const EXCLUSIVE: &str = r#"
    enum Entry { Item(&mut i64), Empty }
    fn bump(e: &mut Entry) -> void {
        match (move *e) {
            Entry::Item(x) => { *x += 1; *e = Entry::Item(move x); },
            Entry::Empty => { *e = Entry::Empty; },
        }
    }
    fn reset(e: &mut Entry) -> void { *e = Entry::Empty; }
    fn replace(e: &mut Entry, x: &mut i64) -> void { *e = Entry::Item(move x); }
"#;

#[test]
fn exclusive_payloads_survive_indexed_calls_and_slice_offsets() {
    let source = format!(
        r#"{EXCLUSIVE}
        fn first(xs: &mut [Entry]) -> void {{
            match (&mut xs[0]) {{
                Entry::Item(x) => {{ **x += 2; }},
                _ => {{}},
            }}
        }}
        fn sweep(xs: &mut [Entry]) -> void {{
            for (i in 0..len(&*xs)) {{ bump(&mut xs[i]); }}
        }}
        fn main() -> void {{
            let @a = 1;
            let @b = 2;
            {{
                let @items = [Entry::Item(&mut a), Entry::Item(&mut b)];
                bump(&mut items[0]);
                first(&mut items[1..]);
                sweep(&mut items[..]);
                reset(&mut items[0]);
                a += 1;
            }}
            if (a != 4 || b != 5) {{ abort(); }}
        }}"#
    );
    program::run("indexed.lang", &source);
}

#[test]
fn indexed_mutation_preserves_other_lenders_and_rejects_conflicting_grants() {
    for change in [
        "reset(&mut items[0]); b = 7;",
        "bump(&mut items[0]); a = 7;",
        "replace(&mut items[0], &mut c); c = 7;",
        "pair(&mut items[0], &mut items[0]);",
        "replace(&mut items[choice()], &mut c); c = 7;",
    ] {
        let source = format!(
            r#"{EXCLUSIVE}
            fn pair(x: &mut Entry, y: &mut Entry) -> void {{ bump(x); bump(y); }}
            fn choice() -> usize {{ 0 }}
            fn main() -> void {{
                let @a = 1;
                let @b = 2;
                let @c = 3;
                let @items = [Entry::Item(&mut a), Entry::Item(&mut b)];
                {change}
                drop items;
            }}"#
        );
        reject_conflict(&source);
    }
}

#[test]
fn a_selected_reference_keeps_its_exclusive_lender_live() {
    let header = r#"
        enum Entry { Item(&mut i64) }
        fn take(e: &mut Entry) -> &mut i64 {
            match (move e) { Entry::Item(x) => &mut **x }
        }
    "#;
    let conflict = format!(
        r#"{header}
        fn bad(items: &mut [Entry], index: usize) -> void {{
            let first = take(&mut items[index]);
            let second = take(&mut items[index]);
            *first += 1;
            *second += 1;
        }}
        fn main() -> void {{
            let @a = 1;
            let @b = 2;
            let @items = [Entry::Item(&mut a), Entry::Item(&mut b)];
            bad(&mut items[..], 0);
        }}"#
    );
    reject_conflict(&conflict);
    let escape = format!(
        r#"{header}
        fn leak(index: usize) -> &mut i64 {{
            let @a = 0;
            let @b = 1;
            let @items = [Entry::Item(&mut a), Entry::Item(&mut b)];
            take(&mut items[index])
        }}
        fn main() -> void {{ let r = leak(1); *r += 1; }}"#
    );
    let errors = program::capability_rejection("escape.lang", &escape);
    assert!(
        errors
            .iter()
            .any(|d| d.code == DiagnosticCode::Capability(CapabilityCode::SurvivingDependency)),
        "{errors:?}"
    );
}

#[test]
fn unequal_array_lengths_preserve_only_common_payload_exclusions() {
    let source = r#"
        enum Source { Skip, Timer(fn() -> i64), Reader(fn() -> Option<i64>) }
        fn choose(flag: bool) -> Array<Source> {
            if (flag) { return [Source::Timer(|| 42), Source::Skip]; }
            [Source::Skip]
        }
        fn visit(items: Array<Source>) -> i64 {
            let @sum = 0;
            let @count = 0;
            let guard = &count;
            for (item in move items) {
                match (move item) {
                    Source::Skip => {},
                    Source::Timer(@tick) => { sum += tick(); },
                    Source::Reader(@read) => { let _ = read(); count += 1; },
                }
            }
            sum + *guard
        }
        fn main() -> void {
            if (visit(choose(true)) != 42 || visit(choose(false)) != 0) { abort(); }
        }
    "#;
    program::run("timers.lang", source);
    // The second branch can also be empty. Either position in the longer
    // branch can carry a reader, even when every other item excludes it.
    program::run("empty.lang", &source.replace("[Source::Skip]", "[]"));
    for items in [
        "[Source::Reader(|| Option::None), Source::Skip]",
        "[Source::Skip, Source::Reader(|| Option::None)]",
    ] {
        reject_conflict(&source.replace("[Source::Timer(|| 42), Source::Skip]", items));
    }
}

#[test]
fn erasing_indices_keeps_a_consumed_capture_unavailable() {
    let source = r#"
        struct Entry { action: fn() -> Box<i64>; }
        fn main() -> void {
            let @source = [Entry { action: || with (value = boxed(42)) move value }];
            let first = source[0].action();
            let items = if (true) { move source } else { [] };
            for (item in move items) {
                let @entry = move item;
                let second = entry.action();
            }
        }
    "#;
    let errors = program::capability_rejection("consumed.lang", source);
    assert!(
        errors.iter().any(|error| {
            error.code == DiagnosticCode::Capability(CapabilityCode::ConsumedCapture)
        }),
        "{errors:?}"
    );
}

#[test]
fn an_erased_array_still_requires_each_present_task_to_be_joined() {
    let source = r#"
        enum Entry { Skip, Work(Task<i64>) }
        fn main() -> void {
            let @sum = 0;
            let items = if (true) { [Entry::Work(spawn(|| 42)), Entry::Skip] } else { [Entry::Skip] };
            for (item in move items) {
                match (move item) {
                    Entry::Work(task) => { sum += join(move task); },
                    _ => {},
                }
            }
            if (sum != 42) { abort(); }
        }
    "#;
    program::run("tasks.lang", source);
    let dropped = source.replace("sum += join(move task);", "drop task;");
    let errors = program::capability_rejection("unjoined.lang", &dropped);
    assert!(
        errors.iter().any(|error| {
            error.code == DiagnosticCode::Capability(CapabilityCode::UnjoinedTask)
        }),
        "{errors:?}"
    );
}

#[test]
fn nested_arrays_keep_variant_exclusions_until_their_fields_are_moved() {
    let source = r#"
        enum Entry { Empty, Read(fn() -> i64) }
        fn choose(flag: bool) -> Option<Array<Entry>> {
            if (flag) { Option::Some([Entry::Empty, Entry::Empty]) }
            else { Option::Some([Entry::Empty]) }
        }
        fn main() -> void {
            let items = match (choose(true)) {
                Option::Some(items) => move items,
                _ => { return; },
            };
            let @n = 0;
            let guard = &n;
            for (item in move items) {
                match (move item) {
                    Entry::Read(@read) => { n = read(); },
                    _ => {},
                }
            }
            if (*guard != 0) { abort(); }
        }
    "#;
    program::run("nested.lang", source);
    reject_conflict(&source.replace(
        "Entry::Empty, Entry::Empty",
        "Entry::Empty, Entry::Read(|| 7)",
    ));
}

#[test]
fn replacing_an_array_rechecks_its_length_and_preserves_sibling_indices() {
    let source = r#"
        enum Entry { Empty, Read(fn() -> i64) }
        struct Batch { sources: Array<Entry>; jobs: Array<Task<i64>>; }
        fn main() -> void {
            let @batch = Batch { sources: [Entry::Empty], jobs: [spawn(|| 40), spawn(|| 2)] };
            TARGET = [Entry::Empty, Entry::Empty];
            let total = join(move batch.jobs[0]) + join(move batch.jobs[1]);
            let items = move batch.sources;
            let @n = 0;
            let guard = &n;
            for (item in move items) {
                match (move item) {
                    Entry::Read(@read) => { n = read(); },
                    _ => {},
                }
            }
            if (total != 42 || *guard != 0) { abort(); }
        }
    "#;
    for target in [
        "batch.sources",
        "let p = &mut batch.sources; *p",
        "let p = &mut batch; (*p).sources",
        "let p = &mut batch; let q = &mut (*p).sources; *q",
        "let p = &mut batch.sources; let q = &mut *p; *q",
    ] {
        let source = source.replace("TARGET", target);
        program::run("replace.lang", &source);
        reject_conflict(&source.replace(
            "Entry::Empty, Entry::Empty",
            "Entry::Empty, Entry::Read(|| 7)",
        ));
    }
}

#[test]
fn an_alias_can_replace_a_whole_array_with_a_longer_value() {
    let source = r#"
        enum Entry { Empty, Read(fn() -> i64) }
        fn main() -> void {
            let @items = [Entry::Empty];
            let p = &mut items;
            *p = [Entry::Empty, Entry::Empty];
            let @n = 0;
            let guard = &n;
            for (item in move items) {
                match (move item) {
                    Entry::Read(@read) => { n = read(); },
                    _ => {},
                }
            }
            if (*guard != 0) { abort(); }
        }
    "#;
    program::run("handle.lang", source);
    reject_conflict(&source.replace(
        "Entry::Empty, Entry::Empty",
        "Entry::Empty, Entry::Read(|| 7)",
    ));
}
