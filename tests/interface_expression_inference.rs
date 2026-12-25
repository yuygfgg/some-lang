use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{check_main, compile_source, execute_checked};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

fn run(source: &str, expected: &[u8]) {
    let compiled = compile_source("expressions.lang", source).unwrap();
    let checked = check_main(compiled, &AnalysisLimits::default()).unwrap();
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => assert_eq!(output, expected),
        other => panic!("expected a normal return, got {other:?}"),
    }
}

#[test]
fn unit_variants_infer_selector_receivers_without_a_binding_annotation() {
    run(
        r#"
        import /fmt/raw as out;
        interface<T> fn variants(x: &T) -> usize = .variants;
        enum Flag { Only }
        enum Choice<T> { Empty, Item(T) }
        impl variants(x: &Flag) -> usize { 1 }
        impl variants(x: &Choice<i64>) -> usize { 2 }
        fn main() -> void {
            let f = Flag::Only;
            let empty = Choice::Empty::<i64>;
            let item = Choice::Item(3);
            out::write_i64(f.variants() as i64);
            out::write_i64(empty.variants() as i64);
            out::write_i64(item.variants() as i64);
        }
        "#,
        b"122",
    );
}

#[test]
fn receiver_selectors_can_infer_enum_arguments_from_the_rest_of_the_call() {
    run(
        r#"
        import /fmt/raw as out;
        enum Choice<T> { Empty, Item(T) }
        fn choose<T>(x: Choice<T>, fallback: T) -> T = .or_value {
            match (move x) {
                Choice::Empty => move fallback,
                Choice::Item(value) => move value,
            }
        }
        fn main() -> void {
            out::write_i64(Choice::Empty.or_value(7));
            out::write_i64(Choice::Item(8).or_value(3));
        }
        "#,
        b"78",
    );
}

#[test]
fn record_selectors_can_leave_type_arguments_open_for_the_enclosing_call() {
    run(
        r#"
        import /fmt/raw as out;
        struct Item<T> { value: Option<T>; n: i64; }
        fn empty<T>() -> Item<T> { Item { value: Option::None, n: 0 } }
        fn first<T>(@xs: Array<Item<T>>) -> Item<T> { remove(&mut xs, 0) }
        fn add<T>(@x: Item<T>, n: i64) -> Item<T> = .add { x.n += n; move x }
        fn build() -> Item<bool> { first([first([empty()]).add(3)]).add(4) }
        fn main() -> void {
            out::write_i64(build().n);
            let item: Item<bool> = Item { value: Option::None, n: 1 }.add(2);
            out::write_i64(item.n);
        }
        "#,
        b"73",
    );
}

#[test]
fn callable_fields_take_priority_before_record_arguments_are_known() {
    run(
        r#"
        import /fmt/raw as out;
        struct Handler<T> { action: fn(T) -> i64; }
        fn make<T>() -> Handler<T> { Handler { action: |n| 42 } }
        fn fallback<T>(h: Handler<T>, t: T) -> i64 = .action { 0 }
        fn main() -> void { out::write_i64(make().action(1)); }
        "#,
        b"42",
    );
}

#[test]
fn ordinary_record_literals_keep_contextual_type_inference() {
    run(
        r#"
        import /fmt/raw as out;
        interface<T> fn measure(x: &T) -> i64;
        struct Pair<T> { x: T; }
        fn main() -> void {
            let pair = Pair { x: 1 };
            let byte: u8 = pair.x;
            out::write_i64(byte as i64);
        }
        "#,
        b"1",
    );
}

#[test]
fn try_uses_the_expected_payload_and_enclosing_error_for_interface_selection() {
    run(
        r#"
        import /fmt/raw as out;
        struct Cursor {}
        struct Row { n: i64; present: bool; }
        interface<C, T, E> fn read(c: &C) -> Result<T, E> = .read;
        impl read<i64, bool>(c: &Cursor) { Result::Ok(40) }
        impl read<bool, bool>(c: &Cursor) { Result::Ok(true) }
        impl read<i64, i64>(c: &Cursor) { Result::Ok(2) }
        interface<T> fn checked(v: T) -> Result<T, bool>;
        impl checked(v: u8) { Result::Ok(v) }
        fn record(c: &Cursor) -> Result<Row, bool> {
            let n: i64 = c.read()?;
            let byte: u8 = checked(0)?;
            let add: fn(&Cursor) -> Result<i64, i64> = |inner| Result::Ok(read(inner)?);
            let extra = match (add(c)) { Result::Ok(v) => v, _ => abort(), };
            Result::Ok(Row { n: n + extra + byte as i64, present: read(c)? })
        }
        fn main() -> void {
            let cursor = Cursor {};
            match (record(&cursor)) {
                Result::Ok(row) => { if (row.present) { out::write_i64(row.n); } },
                _ => abort(),
            }
        }
        "#,
        b"42",
    );
}

#[test]
fn try_keeps_the_error_constraint_when_the_payload_is_unknown_or_bottom() {
    run(
        r#"
        import /fmt/raw as out;
        interface<C, T, E> fn read(c: &C) -> Result<T, E>;
        impl read<i64, bool>(c: &i64) { Result::Ok(*c) }
        impl read<never, i64>(c: &i64) { Result::Err(*c) }
        interface<T> fn copy_or_fail(x: &T) -> Result<T, i64>;
        impl copy_or_fail(x: &never) { Result::Err(1) }
        fn known_input(x: &never) -> Result<i64, i64> {
            let value: i64 = copy_or_fail(x)?;
            Result::Ok(value)
        }
        fn inferred(c: &i64) -> Result<i64, bool> {
            let value = (if (*c > 0) { read(c) } else { abort() })?;
            Result::Ok(value)
        }
        fn never_ok(c: &i64) -> Result<i64, i64> {
            let value: i64 = { read(c) }?;
            Result::Ok(value)
        }
        fn main() -> void {
            let n = 7;
            match (inferred(&n)) { Result::Ok(v) => out::write_i64(v), _ => abort(), }
            match (never_ok(&n)) { Result::Err(e) => out::write_i64(e), _ => abort(), }
            let f = || { let value: i64 = read(&n)?; Result::Ok(value) };
            match (f()) { Result::Ok(v) => out::write_i64(v), _ => abort(), }
        }
        "#,
        b"777",
    );
}

#[test]
fn try_does_not_choose_an_interface_impl_with_a_different_error() {
    let errors = compile_source(
        "error.lang",
        r#"
        interface<C, T, E> fn read(c: &C) -> Result<T, E>;
        impl read<i64, i64>(c: &i64) { Result::Ok(*c) }
        impl read<bool, bool>(c: &i64) { Result::Ok(true) }
        fn invalid(c: &i64) -> Result<i64, f64> {
            let value: i64 = read(c)?;
            Result::Ok(value)
        }
        fn main() -> void {}
        "#,
    )
    .unwrap_err();
    assert!(errors[0].message.contains("no matching impl"), "{errors:?}");
}

#[test]
fn loop_items_preserve_sequence_borrows_and_owned_values() {
    run(
        r#"
        import /fmt/raw as out;
        interface<T> fn measure(x: &T) -> i64;
        impl measure(x: &i64) { *x }
        interface<T> fn bump(x: &mut T) -> void;
        impl bump(x: &mut i64) { *x += 1; }
        interface<T> fn consume(x: T) -> i64;
        impl consume(x: i64) { x }
        fn main() -> void {
            let @ns: [i64; 2] = [2, 4];
            for (x in &mut ns[..]) { bump(move x); }
            for (x in &ns[..]) { out::write_i64(measure(x)); }
            for (x in move ns) { out::write_i64(consume(x)); }
        }
        "#,
        b"3535",
    );
}

#[test]
fn diverging_branches_do_not_determine_interface_receivers() {
    run(
        r#"
        import /fmt/raw as out;
        interface<T> fn measure(x: &T) -> i64;
        impl measure(x: &i64) { *x }
        fn main() -> void {
            let n = 7;
            let a = if (false) { abort() } else { &n };
            let b = if (true) { &n } else { abort() };
            let c = match (false) { true => abort(), false => &n };
            let d = match (true) { true => &n, false => abort() };
            out::write_i64(measure(a));
            out::write_i64(measure(b));
            out::write_i64(measure(c));
            out::write_i64(measure(d));
        }
        "#,
        b"7777",
    );
}

#[test]
fn branch_blocks_handle_return_and_discarded_diverging_expressions() {
    run(
        r#"
        import /fmt/raw as out;
        interface<T> fn measure(x: &T) -> i64;
        impl measure(x: &i64) { *x }
        interface<T> fn tag(x: T) -> i64;
        impl tag(x: void) { 8 }
        impl tag(x: never) { 9 }
        fn either_returns(flag: bool) -> i64 {
            let x = if (flag) { return 3; } else { abort(); };
            tag(x)
        }
        fn main() -> void {
            let n = 7;
            let a = if (false) { abort(); } else { &n };
            let b = match (true) { true => { &n }, false => { return; } };
            let c = if (false) { return; } else { { &n } };
            let d = if (false) { abort() };
            out::write_i64(measure(a));
            out::write_i64(measure(b));
            out::write_i64(measure(c));
            out::write_i64(tag(d));
            out::write_i64(either_returns(true));
        }
        "#,
        b"77783",
    );
}

#[test]
fn selector_arguments_and_results_constrain_specialized_receivers() {
    run(
        r#"
        import /fmt/raw as out;
        interface<T> fn count(x: &T) -> i64;
        impl count(x: &bool) -> i64 { 1 }
        struct B<M> { f: Option<M>; }
        fn make<M>(x: bool) -> B<M> {
            let n = count(&x);
            let _ = n;
            B { f: Option::None }
        }
        fn attach<M>(@b: B<M>, m: M) -> B<M> = .attach {
            b.f = Option::Some(move m);
            move b
        }
        fn main() -> void {
            let a: B<i64> = make(true).attach(7);
            let b = make(false).attach(8);
            out::write_i64(match (move a.f) { Option::Some(n) => n, Option::None => 0 });
            out::write_i64(match (move b.f) { Option::Some(n) => n, Option::None => 0 });
        }
        "#,
        b"78",
    );
}

#[test]
fn selector_result_constrains_interface_selection_on_an_empty_array() {
    run(
        r#"
        import /fmt/raw as out;
        struct Boxed<M> { tag: Option<M>; }
        struct Wrap<M> { tag: Option<M>; }
        interface<C, M> fn pack(items: C) -> Boxed<M>;
        impl<M> pack(items: Array<M>) -> Boxed<M> {
            let _ = move items;
            Boxed { tag: Option::None }
        }
        fn to_wrap<M>(b: Boxed<M>) -> Wrap<M> = .into_view {
            Wrap { tag: move b.tag }
        }
        fn f() -> Wrap<i64> { pack([]).into_view() }
        fn main() -> void {
            let w = f();
            out::write_i64(match (move w.tag) { Option::Some(n) => n, Option::None => 42 });
        }
        "#,
        b"42",
    );
}

#[test]
fn selector_overloads_can_share_the_function_name() {
    run(
        r#"
        import /fmt/raw as out;
        struct A { n: i64; }
        struct B { n: i64; }
        fn get(a: A) -> i64 = .get { a.n }
        fn get(b: B) -> i64 = .get { b.n }
        fn main() -> void {
            let a = A { n: 1 };
            let b = B { n: 2 };
            out::write_i64(a.get() + b.get());
        }
        "#,
        b"3",
    );
}

#[test]
fn nested_selectors_pass_callback_types_to_a_constructor_that_clones() {
    run(
        r#"
        import /fmt/raw as out;
        struct Input<M> { value: i64; event: Option<M>; }
        fn input<M>(value: &i64) -> Input<M> {
            Input { value: clone(value), event: Option::None }
        }
        fn reset<M>(i: Input<M>) -> Input<M> = .reset { move i }
        fn listen<M>(@i: Input<M>, cb: fn(i64) -> M) -> Input<M> = .on_input {
            i.event = Option::Some(cb(i.value));
            move i
        }
        fn edited(value: i64) -> i64 { value + 1 }
        fn main() -> void {
            let value = 4;
            let x = input(&value).reset().on_input(edited);
            out::write_i64(match (move x.event) { Option::Some(n) => n, Option::None => 0 });
        }
        "#,
        b"5",
    );
}
