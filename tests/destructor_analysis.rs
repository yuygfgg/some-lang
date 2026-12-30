use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{check_main, compile_source};

fn checked(text: &str) -> Result<(), Vec<Diagnostic>> {
    let program = compile_source("drop_checks.lang", text)?;
    check_main(program, &AnalysisLimits::default()).map(|_| ())
}

fn rejected(text: &str, message: &str) {
    let errors = checked(text).expect_err("expected a rejected destructor access");
    assert!(
        errors.iter().any(|error| matches!(
            error.code,
            DiagnosticCode::Capability(CapabilityCode::DestructorRestriction)
        ) && (error.message.contains(message)
            || error.notes.iter().any(|note| note.contains(message)))),
        "{errors:?}"
    );
}

#[test]
fn moving_or_dropping_an_owned_field_would_leave_a_partial_receiver() {
    for stmt in ["let v = move g.payload;", "drop g.payload;"] {
        rejected(
            &format!(
                "struct G {{ payload: Box<i64>; }} drop(g: &mut G) {{}}
             fn main() -> void {{ let g = G {{ payload: boxed(11) }}; {stmt} }}"
            ),
            "field of a value with a destructor",
        );
    }
}

#[test]
fn completing_a_record_field_by_field_checks_its_hook_before_storage_erases_the_fields() {
    for cleanup in [
        "drop r;",
        "let owner = boxed(move r); drop owner;",
        "let owner = shared(move r); release(move owner);",
        "let @items = array::<R>(); push(&mut items, move r); clear(&mut items);",
    ] {
        rejected(
            &format!(
                "import /fmt/raw as out;
                 struct R {{ n: i64; }}
                 drop(r: &mut R) {{ let n = move (*r).n; out::write_i64((*r).n); }}
                 fn main() -> void {{ let @r: R; r.n = 42; {cleanup} }}"
            ),
            "field of a value with a destructor",
        );
    }
}

#[test]
fn completing_a_nested_record_checks_its_hook_before_the_outer_record_is_complete() {
    rejected(
        "import /fmt/raw as out;
         struct Inner { n: i64; }
         drop(r: &mut Inner) { let n = move (*r).n; out::write_i64((*r).n); }
         struct Outer { inner: Inner; missing: i64; }
         fn main() -> void { let @o: Outer; o.inner.n = 42; }",
        "field of a value with a destructor",
    );
}

#[test]
fn generic_callee_cannot_vacate_a_borrowed_destructor_field_even_if_it_repairs_it() {
    rejected(
        "struct G { payload: Box<i64>; } drop(g: &mut G) {}
        fn repair<T>(slot: &mut T) -> void { let v = move *slot; *slot = move v; }
        fn main() -> void {
            let @g = G { payload: boxed(7) }; repair(&mut g.payload);
        }",
        "field of a value with a destructor",
    );
}

#[test]
fn field_replacement_and_access_to_an_external_referent_are_allowed() {
    checked(
        "struct G { payload: Box<i64>; external: &mut i64; }
        drop(g: &mut G) { (*g).payload = boxed(4); *(*g).external = 5; }
        fn main() -> void {
            let @n: i64 = 0;
            let @g = G { payload: boxed(7), external: &mut n };
            g.payload = boxed(12);
            drop g;
        }",
    )
    .unwrap();
}

#[test]
fn receiver_cannot_be_replaced_through_a_helper_but_another_value_can() {
    let head = "struct G { n: i64; }
        fn overwrite(g: &mut G) -> void { *g = G { n: 2 }; }";
    rejected(
        &format!(
            "{head} drop(g: &mut G) {{ overwrite(g); }}
        fn main() -> void {{ let g = G {{ n: 1 }}; }}"
        ),
        "active destructor receiver",
    );
    checked(&format!(
        "{head} drop(g: &mut G) {{ (*g).n = 3; }}
        fn main() -> void {{ let @g = G {{ n: 1 }}; overwrite(&mut g); }}"
    ))
    .unwrap();
}

#[test]
fn indirect_calls_cannot_destroy_the_receiver() {
    rejected(
        "struct G { n: i64; }
        fn replace(g: &mut G) -> void { *g = G { n: 9 }; }
        drop(g: &mut G) { let f: fn(&mut G) -> void = replace; f(&mut *g); }
        fn main() -> void { let g = G { n: 1 }; }",
        "active destructor receiver",
    );
}

#[test]
fn receiver_can_be_forwarded_to_a_helper_that_only_mutates_a_field() {
    checked(
        "struct G { n: i64; }
        fn update(g: &mut G) -> void { (*g).n = 7; }
        drop(g: &mut G) { update(g); }
        fn main() -> void { let g = G { n: 1 }; }",
    )
    .unwrap();
}

#[test]
fn vacancy_marker_cannot_authorize_a_partial_move_out_of_a_destructor_type() {
    rejected(
        "struct G { payload: Box<i64>; } drop(g: &mut G) {}
        fn take(vacant slot: &mut Box<i64>) -> Result<void, void> {
            let lost = move *slot; Result::Err(())
        }
        fn main() -> void { let @g = G { payload: boxed(5) }; let _ = take(vacant &mut g.payload); }",
        "field of a value with a destructor",
    );
}

#[test]
fn destructor_can_move_and_restore_a_referent_owned_elsewhere() {
    checked(
        "struct G { external: &mut Box<i64>; }
        drop(g: &mut G) {
            let x = move *(*g).external;
            *(*g).external = move x;
        }
        fn main() -> void { let @n = boxed(12); let g = G { external: &mut n }; }",
    )
    .unwrap();
}

#[test]
fn moving_a_constructed_field_out_before_its_parent_is_complete_is_allowed() {
    checked(
        "struct G { a: Box<i64>; b: Box<i64>; } drop(g: &mut G) {}
        fn main() -> void {
            let @g: G; g.a = boxed(7); let a = move g.a; drop a;
        }",
    )
    .unwrap();
}

#[test]
fn clearing_and_releasing_containers_follow_destructor_writes_to_an_external_flag() {
    for setup in [
        "let @a: Array<G> = [move g]; clear(&mut a);",
        "let a = shared(move g); release(move a);",
        "let a = boxed(move g); drop a;",
    ] {
        let source = format!(
            "struct G {{ flag: &mut bool; }}
            drop(g: &mut G) {{ *(*g).flag = true; }}
            fn main() -> void {{
                let @flag = false; let g = G {{ flag: &mut flag }};
                {setup}
                let x = boxed(0); drop x;
                if (flag) {{ drop x; }}
            }}"
        );
        let errors = checked(&source).expect_err(&source);
        assert!(
            errors.iter().any(|err| matches!(
                err.code,
                DiagnosticCode::Capability(CapabilityCode::UseAfterDrop)
            ) && err.primary.start as usize
                >= source.find("if (flag)").unwrap()),
            "{source}\n{errors:?}"
        );
    }
}

#[test]
fn unknown_element_destructor_effects_cannot_keep_stale_callable_alternatives() {
    let errors = checked(
        "struct G { target: &mut fn() -> void; }
        fn first() -> void {} fn second() -> void {}
        drop(g: &mut G) { *(*g).target = second; }
        fn main() -> void {
            let @f: fn() -> void = first;
            let @a = array::<G>(); push(&mut a, G { target: &mut f });
            clear(&mut a);
            f();
        }",
    )
    .expect_err("summary must account for the replacement callable");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("destructor effects")),
        "{errors:?}"
    );
}

#[test]
fn erasing_a_callback_does_not_give_it_unrelated_destructor_effects() {
    checked(
        "struct Counter { n: i64; }
         drop(c: &mut Counter) { (*c).n = 0; }
         fn apply(@f: fn() -> void) -> void { f(); }
         fn count<T>(item: T, c: &mut Counter) -> void {
             apply(|| with (value = move item, stats = move c) { (*stats).n += 1; });
         }
         fn main() -> void {
             let @counter = Counter { n: 0 };
             count(7, &mut counter);
         }",
    )
    .expect("the callback owns an integer and only borrows the counter");
}

#[test]
fn owning_a_native_event_does_not_give_its_cleanup_access_to_another_capture() {
    checked(
        r#"
        import /wait as wait;
        fn ignore(f: fn() -> void) -> void {}
        fn main() -> void {
            let @rows = array::<i64>();
            ignore(|| with (event = wait::event(), log = &mut rows) {
                wait::signal(&event);
                push(&mut *log, 1);
            });
            push(&mut rows, 2);
        }
        "#,
    )
    .expect("the event destructor can only release its own handle");
}

#[test]
fn a_hook_with_its_own_borrow_still_invalidates_a_captured_array() {
    let errors = checked(
        r#"
        struct Guard { data: &mut Array<i64>; }
        drop(g: &mut Guard) { push(&mut *(*g).data, 1); }
        fn ignore(f: fn() -> void) -> void {}
        fn main() -> void {
            let @rows = array::<i64>();
            ignore(|| with (g = Guard { data: &mut rows }) {});
        }
        "#,
    )
    .expect_err("the guard can change the array through its own exclusive borrow");
    assert!(errors
        .iter()
        .any(|e| e.message.contains("destructor effects")));
}

#[test]
fn erasing_a_callback_preserves_possible_writes_by_a_generic_capture() {
    let errors = checked(
        "struct Guard { flag: &mut bool; }
         drop(g: &mut Guard) { *(*g).flag = true; }
         fn apply(@f: fn() -> void) -> void { f(); }
         fn finish<T>(item: T) -> void { apply(|| with (guard = move item) {}); }
         fn main() -> void {
             let @flag = false;
             finish(Guard { flag: &mut flag });
             let x = boxed(2);
             drop x;
             if (flag) { drop x; }
         }",
    )
    .expect_err("dropping the callback can change the flag");
    assert!(
        errors.iter().any(|e| matches!(
            e.code,
            DiagnosticCode::Capability(CapabilityCode::UseAfterDrop)
        )),
        "{errors:?}"
    );
}

#[test]
fn suspended_cleanup_distinguishes_a_borrowed_input_from_a_guard_field() {
    let source = r#"
        struct Guard<T> { value: T; }
        drop<T>(g: &mut Guard<T>) {}
        gen lend<T>(xs: &mut Array<i64>, value: T) -> &mut i64 {
            let guard = Guard { value: move value };
            yield &mut xs[0];
            drop guard;
        }
        fn main() -> void {
            let @xs = [1];
            let @other = [2];
            let @g = lend(&mut xs, boxed(3));
            let _ = g.next();
            drop g;
        }
    "#;
    checked(source).expect("the guard owns only a box");
    let borrowed = source.replace("boxed(3)", "&mut other");
    let errors = checked(&borrowed).expect_err("the guard can access an external array");
    assert!(
        errors
            .iter()
            .any(|e| e.message.contains("destructor effects")
                && e.primary.start as usize == borrowed.find("drop g;").unwrap() + "drop ".len()),
        "{errors:?}"
    );
}

#[test]
fn dropping_a_suspended_callback_checks_its_own_captures() {
    let source = r#"
        struct Guard { log: &mut Array<i64>; }
        drop(g: &mut Guard) { push(&mut *(*g).log, 1); }
        gen repeat(@run: fn() -> void) -> i64 {
            while (true) { run(); yield 1; }
        }
        fn main() -> void {
            let @log = array::<i64>();
            let @g = repeat(|| with (items = &mut log) { push(&mut *items, 1); });
            let _ = g.next();
            let @other = repeat(|| {});
            let _ = other.next();
            drop g;
            if (log[0] != 1) { abort(); }
        }
    "#;
    checked(source).expect("the callback only borrows the log");
    let guarded = source.replace(
        "with (items = &mut log) { push(&mut *items, 1); }",
        "with (g = Guard { log: &mut log }) {}",
    );
    let errors = checked(&guarded).expect_err("the first callback owns a guard");
    let dropped = guarded.find("drop g;").unwrap() + "drop ".len();
    assert!(
        errors.iter().any(
            |e| e.message.contains("destructor effects") && e.primary.start as usize == dropped
        ),
        "{errors:?}"
    );
}

#[test]
fn a_callback_owning_a_guard_still_has_opaque_aggregate_effects() {
    let errors = checked(
        "struct Counter { n: i64; }
         struct Guard { counter: &mut Counter; }
         drop(g: &mut Guard) { (*(*g).counter).n += 1; }
         fn apply(@f: fn() -> void) -> void { f(); }
         fn main() -> void {
             let @counter = Counter { n: 0 };
             let g = Guard { counter: &mut counter };
             apply(|| with (guard = move g) {});
         }",
    )
    .expect_err("the callback owns the guard that writes to the counter");
    assert!(
        errors
            .iter()
            .any(|e| e.message.contains("destructor effects")),
        "{errors:?}"
    );
}
