use super::{check_main, compile_source, expect_output, AnalysisLimits};
use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};

#[test]
fn generic_box_projections_preserve_hidden_arguments_and_drop_the_receiver_once() {
    expect_output(
        r#"
        import /fmt/raw as out;
        interface<S -> P> fn read(s: &S) -> P;
        interface<T> fn update(target: &mut T) -> void;
        struct Slot<S: read<P = _>> { state: S; cached: P; }
        struct Dial { position: i64; }
        struct List { size: i64; }
        impl read<i64>(s: &Dial) { (*s).position }
        impl read<i64>(s: &List) { (*s).size }
        impl<S: read<P = _>> update(target: &mut Slot<S>) {
            (*target).cached = read(&(*target).state);
        }
        drop(s: &mut Dial) { out::write_i64((*s).position); }
        fn erase<S: read<P = _>>(s: S) -> Box<dyn update> {
            let p = read(&s);
            boxed(Slot { state: move s, cached: move p })
        }
        fn matches<S: read<P = _>>(owner: &Box<dyn update>) -> bool {
            match (dyn_ref::<Slot<S>>(&**owner)) { Option::Some(_) => true, _ => false, }
        }
        fn access<T>(owner: &mut Box<dyn update>) -> Option<&mut T> {
            dyn_mut::<T>(&mut **owner)
        }
        fn main() -> void {
            let @widgets: Array<Box<dyn update>> = [
                erase(Dial { position: 3 }), erase(List { size: 8 }),
            ];
            for (i in 0..len(&widgets[..])) {
                if (matches::<Dial>(&widgets[i]) != (i == 0)) { abort(); }
                match (access::<Slot<Dial>>(&mut widgets[i])) {
                    Option::Some(s) => { (*s).state.position += 1; },
                    _ => {},
                }
                update(&mut *widgets[i]);
                match (dyn_ref::<Slot<Dial>>(&*widgets[i])) {
                    Option::Some(s) => out::write_i64((*s).cached),
                    _ => {},
                }
            }
            drop widgets;
        }"#,
        b"44",
    );
}

#[test]
fn projection_compares_the_complete_generic_type_for_each_interface_instance() {
    expect_output(
        r#"
        interface<T, A> fn set(x: &mut T, a: A) -> void;
        struct Cell<A> { value: A; }
        impl<A> set<A>(x: &mut Cell<A>, a: A) { (*x).value = move a; }
        fn same<A, B>(v: &Box<dyn set<A>>) -> bool {
            match (dyn_ref::<Cell<B>>(&**v)) { Option::Some(_) => true, _ => false, }
        }
        fn main() -> void {
            let a: Box<dyn set<i64>> = boxed(Cell { value: 7 });
            let b: Box<dyn set<bool>> = boxed(Cell { value: false });
            if (!same::<i64, i64>(&a) || same::<i64, bool>(&a)) { abort(); }
            if (!same::<bool, bool>(&b) || same::<bool, i64>(&b)) { abort(); }
        }"#,
        b"",
    );
}

#[test]
fn a_mismatch_evaluates_the_owner_once_and_returns_no_loan() {
    expect_output(
        r#"
        interface<T> fn advance(x: &mut T) -> i64;
        struct Clock { n: i64; }
        struct Timer { n: i64; }
        impl advance(x: &mut Clock) { (*x).n += 1; (*x).n }
        impl advance(x: &mut Timer) { (*x).n += 2; (*x).n }
        fn visit(x: &mut Box<dyn advance>, calls: &mut i64) -> &mut Box<dyn advance> {
            *calls += 1;
            move x
        }
        fn main() -> void {
            let @calls = 0;
            let @x: Box<dyn advance> = boxed(Clock { n: 1 });
            let y: Box<dyn advance> = boxed(Timer { n: 1 });
            let result = dyn_mut::<Timer>(&mut **visit(&mut x, &mut calls));
            if (calls != 1 || advance(&mut *x) != 2) { abort(); }
            match (move result) { Option::Some(_) => abort(), Option::None => {}, }
        }"#,
        b"",
    );
}

#[test]
fn projections_reborrow_existing_views_and_accept_absent_types() {
    expect_output(
        &format!(
            r#"import /fmt/raw as out;
            {}
            fn change(v: &mut dyn Counter) -> void {{
                match (dyn_mut::<i64>(v)) {{
                    Option::Some(x) => {{ *x += 3; }}, _ => abort(),
                }}
                match (dyn_ref::<i64>(&*v)) {{
                    Option::Some(x) => out::write_i64(*x), _ => abort(),
                }}
                match (dyn_mut::<i64>(&mut *v)) {{
                    Option::Some(x) => {{ *x += 1; }}, _ => abort(),
                }}
                bump(v);
                let narrow: &dyn read = &*v;
                match (dyn_ref::<i64>(narrow)) {{
                    Option::Some(x) => out::write_i64(*x), _ => abort(),
                }}
                match (dyn_ref::<bool>(narrow)) {{ Option::Some(_) => abort(), _ => {{}}, }}
            }}
            fn main() -> void {{
                let @n = 2;
                change(&mut n);
                out::write_i64(n);
            }}"#,
            super::MUTABLE_VIEW
        ),
        b"577",
    );
}

fn expect_capability(source: &str, code: CapabilityCode) {
    let program = compile_source("projection.lang", source).unwrap();
    let errors = check_main(program, &AnalysisLimits::default()).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.code == DiagnosticCode::Capability(code)),
        "{source}: {errors:?}",
    );
}

#[test]
fn remove_can_use_an_erased_receivers_exclusive_array_grant() {
    let source = r#"
        import /fmt/raw as out;
        interface<T> fn pop(s: &mut T) -> i64;
        struct Queue { items: Array<i64>; }
        impl pop(s: &mut Queue) { remove(&mut (*s).items, 0) }
        impl pop(s: &mut i64) { *s }
        fn drain(q: &mut [Box<dyn pop>]) -> void {
            for (i in 0..len(&*q)) {
                out::write_i64(pop(&mut *q[i]));
                match (dyn_mut::<Queue>(&mut *q[i])) {
                    Option::Some(p) => {
                        while (len(&(*p).items[..]) > 0) {
                            out::write_i64(remove(&mut (*p).items, 0));
                        }
                    },
                    _ => {},
                }
            }
        }
        fn main() -> void {
            let @q: Array<Box<dyn pop>> = [boxed(Queue { items: [1, 2, 3] }), boxed(4)];
            drain(&mut q[..]);
        }
    "#;
    expect_output(source, b"1234");
    expect_capability(
        &source.replace(
            "remove(&mut (*s).items, 0)",
            "let r = &(*s).items[0]; let n = remove(&mut (*s).items, 0); n + *r",
        ),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn a_dynamic_payload_read_releases_its_array_handle() {
    expect_output(
        r#"
        interface<T> fn read(s: &T) -> i64;
        impl read(s: &i64) { *s }
        impl read(s: &bool) { if (*s) { 1 } else { 0 } }
        fn main() -> void {
            let @q: Array<Box<dyn read>> = [boxed(7), boxed(false)];
            if (read(&*q[0]) != 7) { abort(); }
            clear(&mut q);
        }
        "#,
        b"",
    );
}

#[test]
fn writing_a_projected_field_updates_the_box_loans() {
    let source = r#"
        interface<T> fn touch(x: &T) -> void;
        struct Item { x: &i64; }
        impl touch(x: &Item) {}
        fn main() -> void {
            let @x = 1;
            let @y = 2;
            let @obj: Box<dyn touch> = boxed(Item { x: &x });
            match (dyn_mut::<Item>(&mut *obj)) {
                Option::Some(p) => { (*p).x = &y; }, _ => abort(),
            }
            x += 1;
            match (dyn_ref::<Item>(&*obj)) {
                Option::Some(p) => { if (*(*p).x != 2) { abort(); } }, _ => abort(),
            }
        }"#;
    expect_output(source, b"");
    expect_capability(
        &source.replace("x += 1", "y += 1"),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn projections_cannot_outlive_the_lender_or_duplicate_its_exclusive_access() {
    for (body, code) in [
        (
            "let x: Box<dyn Counter> = boxed(7); let p = dyn_ref::<i64>(&*x); drop x; drop p;",
            CapabilityCode::SurvivingDependency,
        ),
        (
            "let @x: Box<dyn Counter> = boxed(7); let p = dyn_mut::<i64>(&mut *x);
             bump(&mut *x); drop p;",
            CapabilityCode::ConflictingBorrow,
        ),
        (
            "let @x = 1; let v: &mut dyn Counter = &mut x;
             let p = dyn_mut::<i64>(v); bump(v); drop p;",
            CapabilityCode::ConflictingBorrow,
        ),
        (
            "let p = { let @x: Box<dyn read> = boxed(1); dyn_mut::<i64>(&mut *x) }; drop p;",
            CapabilityCode::SurvivingDependency,
        ),
    ] {
        let source = format!("{} fn main() -> void {{ {body} }}", super::MUTABLE_VIEW);
        expect_capability(&source, code);
    }
}

#[test]
fn projections_require_direct_calls_and_reject_user_implementations() {
    for source in [
        "fn main() -> void { let p = dyn_ref; }",
        "fn main() -> void { let p = dyn_mut::<i64>; }",
        "fn main() -> void { let p: fn(&i64) -> Option<&i64> = dyn_ref::<i64>; }",
    ] {
        let errors = compile_source("projection.lang", source).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|e| e.message.contains("require a direct call")),
            "{source}: {errors:?}"
        );
    }
    for declaration in [
        "impl dyn_ref<i64>(x: &i64) { Option::Some(x) }",
        "impl dyn_mut<i64>(x: &mut i64) { Option::Some(move x) }",
        "impl dyn_ref for i64;",
    ] {
        let source = format!("{declaration} fn main() -> void {{}}");
        let errors = compile_source("projection.lang", &source).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|e| e.message.contains("does not accept user implementations")),
            "{source}: {errors:?}"
        );
    }
}

#[test]
fn projection_requires_one_explicit_type_and_a_dynamic_borrow_with_matching_access() {
    for (body, reason) in [
        ("dyn_ref(&*owner)", "one concrete receiver type"),
        ("dyn_ref::<i64, u32>(&*owner)", "one concrete receiver type"),
        ("dyn_ref::<i64>(&*owner, &*owner)", "one dynamic borrow"),
        ("dyn_ref::<i64>(owner)", "dynamic reference"),
        ("dyn_ref::<i64>(&n)", "dynamic reference"),
        ("dyn_mut::<i64>(shared)", "shared reference"),
        ("dyn_mut::<i64>(&mut *owner)", "immutable binding"),
        ("dyn_ref::<Unknown>(&*owner)", "unknown type"),
    ] {
        let source = format!(
            r#"{}
            fn main() -> void {{
                let n = 0;
                let owner: Box<dyn read> = boxed(1);
                let shared: &dyn read = &n;
                let p = {body};
            }}"#,
            super::MUTABLE_VIEW
        );
        let errors = compile_source("projection.lang", &source).unwrap_err();
        assert!(
            errors.iter().any(|e| e.message.contains(reason)),
            "{body}: {errors:?}",
        );
    }
}

const SWAP: &str = r#"
    import /mem as mem;
    import /unwrap;
    import /fmt/raw as out;
    struct Item<S> { state: S; callback: Option<fn() -> i64>; }
    struct Control { item: Box<dyn Ops>; }
    interface<T> fn transfer(to: &mut T, from: &mut Control) -> void;
    interface<T> fn total(t: &T) -> i64;
    interface Ops = transfer + total;
    impl<S> transfer(to: &mut Item<S>, from: &mut Control) {
        let old = dyn_mut::<Item<S>>(&mut *(*from).item).unwrap();
        let state = mem::replace(&mut (*old).state, move (*to).state);
        (*to).state = move state;
    }
    impl total(t: &Item<State>) { *(*t).state.count }
    fn swap(to: &mut Control, from: &mut Control) -> void {
        transfer(&mut *(*to).item, move from);
    }
"#;

#[test]
fn indexed_projections_exchange_owned_state_without_moving_callback_loans() {
    let source = SWAP.to_owned()
        + r#"
        struct State { count: Box<i64>; log: Shared<Array<i64>>; }
        drop(s: &mut State) {
            let @owner = try_claim(&(*s).log).unwrap();
            push(claim_mut(&mut owner), *(*s).count);
            publish(move owner);
        }
        struct Tree { widgets: Array<Control>; }
        fn make(n: i64, log: &Shared<Array<i64>>, p: &i64) -> Control {
            let state = State { count: boxed(n), log: retain(log) };
            Control { item: boxed(Item { state: move state, callback: Option::Some(|| *p) }) }
        }
        fn main() -> void {
            let @a = 1;
            let b = 2;
            let log = shared(array::<i64>());
            let @old = Tree { widgets: [make(1, &log, &a), make(2, &log, &a)] };
            let @new = array::<Control>();
            for (i in 0..len(&old.widgets[..])) {
                push(&mut new, make(3, &log, &b));
                swap(&mut new[i], &mut old.widgets[1 - i]);
                out::write_i64(total(&mut *new[i].item));
            }
            drop old;
            a = 7;
            drop new;
            let @owner = try_claim(&log).unwrap();
            let ids = claim_mut(&mut owner);
            for (i in 0..len(&(*ids)[..])) { out::write_i64((*ids)[i]); }
            publish(move owner);
        }
    "#;
    expect_output(&source, b"213321");
    expect_capability(
        &source.replace("drop old;", "a = 7; drop old;"),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn projected_state_transfers_its_borrow_to_the_new_owner() {
    let source = SWAP.to_owned()
        + r#"
        struct State { count: &mut i64; }
        drop(s: &mut State) { *(*s).count += 3; }
        fn make(n: &mut i64) -> Control {
            Control { item: boxed(Item { state: State { count: move n }, callback: Option::None }) }
        }
        fn main() -> void {
            let @a = 1;
            let @b = 2;
            let @old = make(&mut a);
            let @new = make(&mut b);
            swap(&mut new, &mut old);
            drop old;
            out::write_i64(b);
            out::write_i64(total(&mut *new.item));
            drop new;
            out::write_i64(a);
        }
    "#;
    expect_output(&source, b"514");
    expect_capability(
        &source.replace("out::write_i64(b);", "a = 7;"),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn indexed_state_transfers_its_loan_without_transferring_the_callback() {
    let source = SWAP.to_owned()
        + r#"
        struct State { count: &mut i64; }
        fn make(n: &mut i64, label: &i64) -> Control {
            Control { item: boxed(Item {
                state: State { count: move n }, callback: Option::Some(|| *label),
            }) }
        }
        fn pick() -> usize { 1 }
        fn main() -> void {
            let @a = 1;
            let @b = 2;
            let @c = 3;
            let @d = 4;
            let @previous = 5;
            let @current = 6;
            let @old = array::<Control>();
            let @new = array::<Control>();
            push(&mut old, make(&mut a, &previous));
            push(&mut old, make(&mut b, &previous));
            push(&mut new, make(&mut c, &current));
            push(&mut new, make(&mut d, &current));
            let i = pick();
            swap(&mut new[1 - i], &mut old[i]);
            CHECK
        }
    "#;
    let valid = source.replace(
        "CHECK",
        r#"
        drop old;
        previous = 7;
        out::write_i64(total(&mut *new[0].item));
        drop new;
        b = 8;
    "#,
    );
    let program = compile_source("indexed_state.lang", &valid).unwrap();
    check_main(program, &AnalysisLimits::default()).unwrap();
    for write in [
        "drop old; b = 8; drop new;",
        "drop old; d = 8; drop new;",
        "drop old; current = 8; drop new;",
        "drop new; c = 8; drop old;",
    ] {
        expect_capability(
            &source.replace("CHECK", write),
            CapabilityCode::ConflictingBorrow,
        );
    }
}

#[test]
fn indexed_state_keeps_the_lender_inside_a_box() {
    let source = SWAP.replace("*(*t).state.count", "*(*(*t).state.link).value")
        + r#"
        struct Link { value: &i64; }
        struct State { link: Box<Link>; }
        fn make(n: &i64, label: &i64) -> Control {
            Control { item: boxed(Item {
                state: State { link: boxed(Link { value: n }) },
                callback: Option::Some(|| *label),
            }) }
        }
        fn pick() -> usize { 1 }
        fn main() -> void {
            let @a = 1;
            let @b = 2;
            let @previous = 3;
            let current = 4;
            ROWS
            let i = pick();
            swap(&mut new[1 - i], &mut old[i]);
            drop old;
            previous = 5;
            out::write_i64(total(&mut *new[0].item));
            drop new;
            b = 6;
        }
    "#;
    for rows in [
        r#"let @old = array::<Control>();
            push(&mut old, make(&a, &previous));
            push(&mut old, make(&b, &previous));
            let @new = array::<Control>();
            push(&mut new, make(&a, &current));"#,
        "let @old = [make(&a, &previous), make(&b, &previous)];
         let @new = [make(&a, &current)];",
    ] {
        let case = source.replace("ROWS", rows);
        expect_output(&case, b"2");
        expect_capability(
            &case.replace("drop old;", "drop old; b = 7;"),
            CapabilityCode::ConflictingBorrow,
        );
    }
}

#[test]
fn indexed_state_transfers_the_selected_function_and_its_environment() {
    let source = SWAP
        .replace("total(t: &", "total(t: &mut ")
        .replace("*(*t).state.count", "(*t).state.apply(3)")
        + r#"
        struct State { apply: fn(i64) -> i64; }
        fn inc(x: i64) -> i64 { x + 1 }
        fn twice(x: i64) -> i64 { x * 2 }
        fn make(f: fn(i64) -> i64) -> Control {
            Control { item: boxed(Item {
                state: State { apply: move f }, callback: Option::None,
            }) }
        }
        fn pick() -> usize { 1 }
        fn main() -> void {
            let @n = 2;
            ROWS
            let i = pick();
            swap(&mut new[1 - i], &mut old[i]);
            out::write_i64(total(&mut *old[1].item));
            drop old;
            out::write_i64(total(&mut *new[0].item));
        }
    "#;
    for rows in [
        r#"let @old = array::<Control>();
            let @new = array::<Control>();
            push(&mut old, make(inc));
            push(&mut old, make(twice));
            push(&mut new, make(inc));"#,
        "let @old = [make(inc), make(twice)]; let @new = [make(inc)];",
    ] {
        let case = source.replace("ROWS", rows);
        expect_output(&case, b"46");
        let captured = case.replace("make(twice)", "make(|x| with (p = &n) x * *p)");
        expect_output(&captured, b"46");
        expect_capability(
            &captured.replace("drop old;", "drop old; n = 7;"),
            CapabilityCode::ConflictingBorrow,
        );
    }
}
