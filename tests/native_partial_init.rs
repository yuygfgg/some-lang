//! A custom destructor runs only when every field has been initialized.
//! Partially constructed values still release their initialized children.

use some_lang::driver::{check_main, compile_source};
#[path = "support/native.rs"]
mod native;

fn expect(source: &str, expected: &[u8]) {
    let program = compile_source("partial_init.lang", source).unwrap();
    let checked = check_main(program, &Default::default()).unwrap();
    native::expect(&checked, &[false, true], 0, expected);
}

#[test]
fn nested_hooks_run_once_after_field_by_field_construction() {
    expect(
        r#"
        import /fmt/raw as out;
        struct Inner { n: i64; }
        drop(i: &mut Inner) { out::write_i64((*i).n); }
        struct Outer { first: Inner; second: Inner; }
        drop(o: &mut Outer) { out::write_bytes("whole"); }
        fn main() -> void {
            { let @o: Outer; o.first = Inner { n: 4 }; }
            out::write_bytes("|");
            { let @o: Outer; o.first = Inner { n: 5 }; o.second = Inner { n: 6 }; }
            out::write_bytes("|");
            { let @o: Outer; o.first.n = 7; o.second.n = 8; }
        }
        "#,
        b"4|whole56|whole78",
    );
}

#[test]
fn plain_fields_do_not_hide_hooks_and_borrowed_fields_in_the_same_buffer() {
    expect(
        r#"
        import /fmt/raw as out;
        struct Point { x: i64; y: i64; }
        struct Token { id: i64; }
        drop(t: &mut Token) { out::write_i64((*t).id); }
        struct Row { bounds: [Point; 2]; name: &[u8]; guard: Option<Token>; }
        fn make(name: &[u8], id: i64) -> Row {
            let origin = Point { x: 0, y: 0 };
            Row { bounds: [origin, origin], name: name, guard: Option::Some(Token { id: id }) }
        }
        fn main() -> void {
            let name: Array<u8> = [65];
            let @rows = [make(&name[..], 0), make(&name[..], 7)];
            let last = remove(&mut rows, 1);
            out::write_bytes(last.name);
            drop rows;
            drop last;
        }
        "#,
        b"A07",
    );
}

#[test]
fn a_partial_array_drops_only_its_initialized_items() {
    expect(
        r#"
        import /fmt/raw as out;
        struct Item { id: i64; }
        drop(i: &mut Item) { out::write_i64((*i).id); }
        struct Batch { items: [Item; 2]; }
        drop(b: &mut Batch) { out::write_bytes("batch"); }
        fn main() -> void {
            for (i in 0..3) {
                let @b: Batch;
                b.items[1] = Item { id: i };
                if (i == 1) { b.items[0] = Item { id: 4 }; }
            }
        }
        "#,
        b"0batch412",
    );
}

#[test]
fn nested_plain_record_tracks_each_leaf_even_when_zero() {
    expect(
        r#"
        import /fmt/raw as out;
        struct Inner { a: i64; b: i64; }
        struct Outer { n: Inner; }
        drop(o: &mut Outer) { out::write_bytes("whole"); out::write_i64((*o).n.a); out::write_i64((*o).n.b); }
        fn main() -> void {
            { let @o: Outer; o.n.a = 1; }
            out::write_bytes("|");
            { let @o: Outer; o.n.a = 0; o.n.b = 3; }
            out::write_bytes("|");
            { let @o: Outer; o.n = Inner { a: 0, b: 0 }; }
        }
        "#,
        b"|whole03|whole00",
    );
}

#[test]
fn inline_elements_have_independent_initialization_flags() {
    expect(
        r#"
        import /fmt/raw as out;
        struct Outer { n: [i64; 2]; }
        drop(o: &mut Outer) { out::write_bytes("whole"); out::write_i64((*o).n[0]); out::write_i64((*o).n[1]); }
        fn main() -> void {
            { let @o: Outer; o.n[0] = 1; }
            out::write_bytes("|");
            { let @o: Outer; o.n[1] = 3; o.n[0] = 2; }
        }
        "#,
        b"|whole23",
    );
}

#[test]
fn whole_and_projected_writes_cover_distinct_flag_ranges() {
    expect(
        r#"
        import /fmt/raw as out;
        struct Outer { rows: [(i64, i64); 2]; empty: [u8; 0]; done: bool; }
        drop(o: &mut Outer) { out::write_bytes("whole"); out::write_i64((*o).rows[1].1); }
        fn main() -> void {
            {
                let @o: Outer;
                o.empty = [];
                o.done = false;
                o.rows[0] = (1, 2);
                o.rows[1].0 = 3;
            }
            out::write_bytes("|");
            {
                let @o: Outer;
                o.empty = [];
                o.done = false;
                o.rows[0] = (1, 2);
                o.rows[1].1 = 4;
                o.rows[1].0 = 3;
            }
            out::write_bytes("|");
            let a = Outer { rows: [(1, 2), (3, 5)], empty: [], done: false };
        }
        "#,
        b"|whole4|whole5",
    );
}

#[test]
fn enum_destructor_sees_only_the_active_variant() {
    expect(
        r#"
        import /fmt/raw as out;
        struct Elem { value: i64; }
        drop(e: &mut Elem) { out::write_i64((*e).value); }
        enum Case { Empty, Number(i64), Holder(Elem) }
        drop(o: &mut Case) { out::write_bytes("case"); }
        fn main() -> void {
            let @c = Case::Empty;
            c = Case::Number(7);
            c = Case::Holder(Elem { value: 4 });
            drop c;
        }
        "#,
        b"casecasecase4",
    );
}

#[test]
fn an_early_exit_releases_pending_arguments_and_aggregate_fields() {
    expect(
        r#"
        import /fmt/raw as out;
        struct Guard { id: i64; }
        drop(g: &mut Guard) { out::write_i64((*g).id); }
        struct Pair { first: &mut i64; second: i64; }
        enum Value { Pair(&mut i64, Pair) }

        fn get(ok: bool) -> Result<i64, bool> {
            if (ok) { Result::Ok(9) } else { Result::Err(false) }
        }
        fn apply(a: &mut i64, g: Guard, n: i64) -> void { *a += n; }
        fn direct(ok: bool) -> Result<void, bool> {
            let @a = 0;
            apply(&mut a, Guard { id: 1 }, get(ok)?);
            out::write_i64(a);
            Result::Ok(())
        }
        fn indirect(ok: bool) -> Result<void, bool> {
            let @a = 0;
            let @f = |x: &mut i64, n: i64| { *x += n; };
            f(&mut a, get(ok)?);
            out::write_i64(a);
            Result::Ok(())
        }
        fn immediate(ok: bool) -> Result<void, bool> {
            let @a = 0;
            (|x: i64| with (p = &mut a) { *p += x; })(get(ok)?);
            out::write_i64(a);
            Result::Ok(())
        }
        fn nested(ok: bool) -> Result<void, bool> {
            let @a = 0;
            let @b = 0;
            let pair = (Guard { id: 2 },
                        Value::Pair(&mut a, Pair { first: &mut b, second: get(ok)? }));
            drop pair;
            let entries = [Guard { id: 3 }, Guard { id: get(false)? }];
            drop entries;
            Result::Ok(())
        }
        fn run(ok: bool) -> void {
            let _ = direct(ok);
            let _ = indirect(ok);
            let _ = immediate(ok);
            let _ = nested(ok);
        }
        fn main() -> void {
            run(false);
            out::write_bytes("|");
            run(true);
            out::write_bytes("|");
            let @items = array::<i64>();
            for (i in 0..2) {
                push(&mut items, { if (i == 0) { continue; } break; });
            }
            out::write_i64(len(&items[..]) as i64);
        }
        "#,
        b"12|199923|0",
    );
}
