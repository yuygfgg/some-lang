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

#[test]
fn an_open_selector_result_disambiguates_interface_receivers() {
    run(
        r#"
        import /fmt/raw as out;
        struct Image {}
        struct View<M> { value: Option<M>; }
        struct Button<M> { id: i64; value: Option<M>; }
        fn image() -> Image { Image {} }
        fn view<M>(x: Image) -> View<M> = .into_view {
            View { value: Option::None }
        }
        interface<C, M> fn button(c: C) -> Button<M>;
        impl<M> button(c: &[u8]) -> Button<M> {
            Button { id: 1, value: Option::None }
        }
        impl<M> button(c: View<M>) -> Button<M> {
            Button { id: 2, value: move c.value }
        }
        fn bind<M>(@b: Button<M>, m: M) -> Button<M> = .on_press {
            b.value = Option::Some(move m);
            move b
        }
        fn main() -> void {
            let b = button(image().into_view()).on_press(boxed(7));
            out::write_i64(b.id);
            out::write_i64(button("Open").on_press(9).id);
        }
        "#,
        b"21",
    );
}

#[test]
fn an_open_receiver_does_not_choose_between_same_head_specializations() {
    let source = r#"
        struct Image {}
        struct View<T> { value: Option<T>; }
        fn view<T>(i: Image) -> View<T> = .into_view { View { value: Option::None } }
        interface<C> fn pick(c: C) -> i64;
        impl pick(c: View<i64>) -> i64 { 1 }
        impl pick(c: View<bool>) -> i64 { 2 }
        fn main() -> void { let _ = pick(Image {}.into_view()); }
    "#;
    let errors = compile_source("ambiguous.lang", source).unwrap_err();
    assert!(errors.iter().any(|e| e.message.contains("ambiguous impl")));
}

#[test]
fn modifiers_preserving_a_bounded_receiver_forward_its_open_head() {
    run(
        r#"
        import /fmt/raw as out;
        struct Builder<M> { width: i64; message: Option<M>; }
        interface<C, M> fn make(content: C) -> Builder<M>;
        impl<M> make(content: &[u8]) -> Builder<M> {
            Builder { width: 0, message: Option::None }
        }
        interface<W> fn size(w: &mut W) -> &mut i64;
        impl<M> size(w: &mut Builder<M>) { &mut (*w).width }
        fn width<W: size>(@w: W, n: i64) -> W = .width { *size(&mut w) = n; move w }
        fn bind<M>(@b: Builder<M>, m: M) -> Builder<M> = .bind {
            b.message = Option::Some(move m);
            move b
        }
        fn main() -> void {
            let b = make("open").width(7).width(9).bind(boxed(1));
            out::write_i64(b.width);
        }
        "#,
        b"9",
    );
}

#[test]
fn callback_results_constrain_open_modifiers_without_reordering_evaluation() {
    run(
        r#"
        import /fmt/raw as out;
        enum Msg { Edit(i64, i64) }
        struct Field<M> { n: i64; event: Option<M>; }
        struct View<M> { event: Option<M>; }
        fn field<M>() -> Field<M> { Field { n: 0, event: Option::None } }
        interface<W> fn slot(w: &mut W) -> &mut i64;
        impl<M> slot(w: &mut Field<M>) { &mut (*w).n }
        fn set<W: slot>(@w: W, n: i64) -> W = .set { *slot(&mut w) = n; move w }
        fn listen<M>(@w: Field<M>, f: fn(i64) -> M) -> Field<M> = .on_input {
            w.event = Option::Some(f(w.n));
            move w
        }
        fn finish<M>(w: Field<M>) -> View<M> = .into_view { View { event: move w.event } }
        fn empty_message<M>(n: i64) -> Option<M> { Option::None }
        fn trace(n: i64) -> i64 { out::write_i64(n); n }
        fn show(v: View<Msg>) -> void {
            match (move v.event) {
                Option::Some(Msg::Edit(id, n)) => { out::write_i64(id); out::write_i64(n); },
                Option::None => abort(),
            }
        }
        fn main() -> void {
            let a = field().set(trace(4)).set(trace(6))
                .on_input(|n| with (id = trace(8)) Msg::Edit(id, n)).into_view();
            let b = field().set(3).on_input((|n| Msg::Edit(1, n))).set(9).into_view();
            let c = listen(set(field(), 2), |n| Msg::Edit(7, n)).into_view();
            let d = field().set(4).on_input(empty_message::<Msg>).into_view();
            let e = listen(set(field(), 5), empty_message::<Msg>);
            drop d;
            drop e;
            show(move a);
            show(move b);
            show(move c);
        }
        "#,
        b"468861372",
    );
}

#[test]
fn ordinary_arguments_can_supply_callback_inputs_before_the_receiver_is_complete() {
    run(
        r#"
        import /fmt/raw as out;
        struct Item<M> { event: Option<M>; }
        interface<W> fn touch(w: &W) -> void;
        impl<M> touch(w: &Item<M>) {}
        fn item<M>() -> Item<M> { Item { event: Option::None } }
        fn mark<W: touch>(w: W) -> W = .mark { touch(&w); move w }
        fn attach<M, T>(@w: Item<M>, value: T, f: fn(T) -> M) -> Item<M> = .attach {
            w.event = Option::Some(f(move value));
            move w
        }
        fn map<M>(w: Item<M>, f: fn(M) -> M) -> Item<M> = .map {
            match (move w.event) {
                Option::Some(x) => Item { event: Option::Some(f(move x)) },
                Option::None => item(),
            }
        }
        fn main() -> void {
            let a = item().mark().attach(4, |n| n + 1);
            out::write_i64(match (move a.event) { Option::Some(n) => n, _ => abort() });
            let b = item().mark().map(|n: i64| n + 1);
            let _: Item<i64> = move b;
        }
        "#,
        b"5",
    );
}

#[test]
fn known_callback_inputs_specialize_function_items_in_either_order() {
    let source = r#"
        import /fmt/raw as out;
        struct Item<M> { event: Option<M>; }
        interface<W> fn touch(w: &W) -> void;
        impl<M> touch(w: &Item<M>) {}
        fn item<M>() -> Item<M> { Item { event: Option::None } }
        fn mark<W: touch>(w: W) -> W = .mark { touch(&w); move w }
        fn listen<M>(@w: Item<M>, f: fn(i64) -> M) -> Item<M> = .listen {
            w.event = Option::Some(f(7));
            move w
        }
        fn ident<T>(x: T) -> T { move x }
        interface<C -> M> fn read(c: &C) -> M;
        impl read<bool>(c: &i64) { *c == 7 }
        fn derived<C: read<M>, M>(x: C) -> M { read(&x) }
        fn main() -> void {
            let a = item().mark().listen(ident);
            let b = item().listen(ident).mark();
            let c = item().mark().listen(derived);
            out::write_i64(match (move a.event) { Option::Some(n) => n, _ => abort() });
            out::write_i64(match (move b.event) { Option::Some(n) => n, _ => abort() });
            match (move c.event) { Option::Some(true) => {}, _ => abort() }
        }
    "#;
    run(source, b"77");
    let invalid = source.replace("ident<T>", "ident<T: read<i64>>");
    let errors = compile_source("invalid_callback.lang", &invalid).unwrap_err();
    assert!(errors
        .iter()
        .any(|error| error.message.contains("no matching impl")));
}

#[test]
fn a_concrete_receiver_still_constrains_a_callback_result() {
    run(
        r#"
        struct Item<M> { value: M; }
        interface<W> fn touch(w: &W) -> void;
        impl<M> touch(w: &Item<M>) {}
        fn item<M>(value: M) -> Item<M> { Item { value: move value } }
        fn mark<W: touch>(w: W) -> W = .mark { touch(&w); move w }
        fn listen<M>(w: Item<M>, f: fn(i64) -> M) -> Item<M> = .listen { move w }
        fn missing<M: Clone>() -> M { abort() }
        interface<C, M> fn build_item(c: &C) -> Item<M>;
        impl build_item<u8>(c: &i64) { item(3 as u8) }
        interface<C -> M> fn read_item(c: &C) -> M;
        impl read_item<u8>(c: &i64) { 4 }
        fn derived<C: read_item<M>, M>(c: &C) -> Item<M> { item(read_item(c)) }
        fn main() -> void {
            let a = item(4 as u8).mark().listen(|n| 7);
            let b = item(5 as u8).listen(|n| missing());
            let seed = 0;
            let c = build_item(&seed).mark().listen(|n| 8);
            let d = derived(&seed).mark().listen(|n| 9);
            let _: Item<u8> = move a;
            let _: Item<u8> = move b;
            let _: Item<u8> = move c;
            let _: Item<u8> = move d;
        }
        "#,
        b"",
    );
}

fn run_control(source: &str, expected: &[u8]) {
    let control = r#"
    import /fmt/raw as out;
    interface<S -> E> fn event(s: &S) -> E;
    struct Control<S: event<E = _>, M> { state: S; action: Option<fn(E) -> M>; }
    fn custom<S: event<E = _>, M>(s: S) -> Control<S, M> {
        Control { state: move s, action: Option::None }
    }
    fn mark<T>(t: T) -> T = .mark { move t }
    fn listen<S: event<E = _>, M>(@c: Control<S, M>, f: fn(E) -> M) -> Control<S, M> = .on {
        c.action = Option::Some(move f); move c
    }
    fn build<S: event<E = _>, M>(c: Control<S, M>) -> Option<M> = .build {
        match (move c.action) {
            Option::Some(@f) => Option::Some(f(event(&c.state))),
            _ => Option::None,
        }
    }
    fn number(b: bool) -> i64 { if (b) { 7 } else { 8 } }
    fn show(value: Option<i64>) -> void {
        match (value) { Option::Some(n) => out::write_i64(n), _ => out::write_i64(0), }
    }
    "#;
    run(&format!("{control}{source}"), expected);
}

#[test]
fn selector_chains_combine_partial_record_types_and_associated_callback_inputs() {
    run_control(
        r#"
        struct Check { checked: bool; }
        impl event<bool>(s: &Check) { (*s).checked }
        fn check<M>() -> Control<Check, M> { custom(Check { checked: true }) }
        fn main() -> void {
            let a = check().mark().on(|x| number(x)).build();
            let b: Option<i64> = custom(Check { checked: false }).mark().on(number).build();
            let c: Option<i64> = custom(Check { checked: false }).mark().build();
            let d = custom(Check { checked: true }).mark().on(|x| number(x)).build();
            let state = Check { checked: false };
            let e = custom(move state).on(|x| number(x)).build();
            let f = custom(Check { checked: true }).mark().on(number).build();
            let g: Option<i64> = build(mark(custom(Check { checked: false })));
            let h = build(listen(custom(Check { checked: true }), |x| number(x)));
            for (value in [a, b, c, d, e, f, g, h]) { show(value); }
        }
        "#,
        b"78078707",
    );
}

#[test]
fn callback_inputs_follow_enum_constructors_and_borrowed_states() {
    run_control(
        r#"
        enum Switch { Off, On(bool) }
        impl event<bool>(s: &Switch) {
            match (*s) { Switch::Off => false, Switch::On(b) => b, }
        }
        fn borrowed<S: event<E = _> + Copy, M>(s: &S) -> Control<S, M> { custom(*s) }
        fn main() -> void {
            let a = custom(Switch::Off).on(|x| number(x)).build();
            let b = custom(Switch::On(true)).on(|x| number(x)).build();
            let c = custom(mark::<Switch>(Switch::Off)).on(|x| number(x)).build();
            let on = Switch::On(true);
            let d = borrowed(&on).mark().on(|x| number(x)).build();
            for (value in [a, b, c, d]) { show(value); }
        }
        "#,
        b"8787",
    );
}

#[test]
fn a_nested_state_constructor_runs_once_before_the_listener_capture() {
    run_control(
        r#"
        struct Cell<T> { value: T; }
        impl event<bool>(s: &Cell<Box<bool>>) { *(*s).value }
        fn trace(n: i64) -> bool { out::write_i64(n); true }
        fn main() -> void {
            let value = custom(Cell { value: boxed(trace(1)) }).mark()
                .on(|x| with (enabled = trace(2)) number(x && enabled)).build();
            show(value);
        }
        "#,
        b"127",
    );
}

#[test]
fn an_annotated_callback_selects_the_box_erasure_before_the_constructor() {
    run(
        r#"
        import /fmt/raw as out;
        interface<T> fn read(x: &T) -> i64;
        impl read(x: &i64) { *x }
        struct Holder<T, M> { value: T; f: Option<fn(T) -> M>; }
        fn hold<T, M>(value: T) -> Holder<T, M> {
            Holder { value: move value, f: Option::None }
        }
        fn listen<T, M>(@c: Holder<T, M>, f: fn(T) -> M) -> Holder<T, M> = .on {
            c.f = Option::Some(move f);
            move c
        }
        fn main() -> void {
            let h = hold(boxed(7)).on(|x: Box<dyn read>| read(&*x));
            match (move h.f) {
                Option::Some(@f) => out::write_i64(f(move h.value)),
                _ => abort(),
            }
        }
        "#,
        b"7",
    );
}
