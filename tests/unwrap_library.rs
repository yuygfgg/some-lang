#[path = "support/native.rs"]
mod native;
#[path = "support/program.rs"]
pub mod program;

#[test]
fn defaults_can_supply_the_missing_success_type() {
    let checked = program::checked(
        "inferred.lang",
        r#"
        import /fmt/raw as out;
        import /unwrap;
        fn main() -> void {
            out::write_i64(Option::None.unwrap_or(7));
            out::write_i64(Option::None.unwrap_or_else(|| 9));
            out::write_i64(Result::Err(1).unwrap_or(2));
            out::write_i64(Result::Err(1).unwrap_or_else(|e| e + 4));
            out::write_i64(result_unwrap(parse_i64("6")));
        }
        "#,
    );
    native::expect(&checked, &[false, true], 0, b"79256");
}

#[test]
fn fallbacks_are_eager_for_values_and_lazy_for_callbacks() {
    let checked = program::checked(
        "fallbacks.lang",
        r#"
        import /fmt/raw as out;
        import /unwrap;

        fn fallback() -> i64 { out::write_bytes("fallback\n"); 9 }

        fn main() -> void {
            let some = Option::Some(1);
            let none: Option<i64> = Option::None;
            if (some.unwrap_or(fallback()) != 1) { abort(); }
            if (some.unwrap_or_else(|| abort()) != 1) { abort(); }
            if (none.unwrap_or_else(|| 9) != 9) { abort(); }
            if (none.unwrap_or(2) != 2) { abort(); }

            let ok: Result<i64, i64> = Result::Ok(4);
            let err: Result<i64, i64> = Result::Err(8);
            if (ok.unwrap_or(fallback()) != 4) { abort(); }
            let @calls = 0;
            let kept = ok.unwrap_or_else(|code| with (n = &mut calls) { *n += 1; code + 2 });
            let value = err.unwrap_or_else(|code| with (n = &mut calls) { *n += 1; code + 2 });
            if (kept != 4 || value != 10 || calls != 1) { abort(); }
        }
        "#,
    );
    native::expect(&checked, &[false, true], 0, b"fallback\nfallback\n");
}

#[test]
fn consuming_receivers_transfer_payloads_and_clean_up_unused_values() {
    let checked = program::checked(
        "owners.lang",
        r#"
        import /fmt/raw as out;
        import /unwrap;
        struct Guard { id: i64; }
        drop(g: &mut Guard) { out::write_i64((*g).id); }
        fn make(id: i64) -> Guard { Guard { id: id } }
        fn success() -> Result<void, Guard> { Result::Ok(()) }

        fn main() -> void {
            let some = Option::Some(make(2));
            let chosen = (move some).unwrap_or(make(1));
            drop chosen;
            let missing: Option<Guard> = Option::None;
            let made = (move missing).unwrap_or_else(|| make(3));
            drop made;
            let ok: Result<Guard, Guard> = Result::Ok(make(4));
            let kept = (move ok).unwrap();
            drop kept;
            let err: Result<Guard, Guard> = Result::Err(make(5));
            let fallback = (move err).unwrap_or(make(6));
            drop fallback;
            let failure: Result<Guard, Guard> = Result::Err(make(7));
            let recovered = (move failure).unwrap_or_else(|e| move e);
            drop recovered;
            let bad: Result<Guard, Guard> = Result::Err(make(8));
            let error = (move bad).unwrap_err();
            drop error;
            success().unwrap();
        }
        "#,
    );
    native::expect(&checked, &[false, true], 0, b"12345678");
}

#[test]
fn qualified_methods_preserve_borrows() {
    let checked = program::checked(
        "borrow.lang",
        r#"
        import /fmt/raw as out;
        import /unwrap as u;
        fn first(xs: &[i64]) -> Option<&i64> {
            if (len(xs) == 0) { Option::None } else { Option::Some(&xs[0]) }
        }
        fn main() -> void {
            let values = [42];
            let n = first(&values[..]).u::unwrap();
            out::write_i64(*n);
        }
        "#,
    );
    native::expect(&checked, &[false, true], 0, b"42");
}

#[test]
fn extracting_the_wrong_variant_aborts() {
    for expr in [
        "Option::None::<i64>.unwrap()",
        r#"parse_i64("bad").unwrap()"#,
        r#"parse_i64("42").unwrap_err()"#,
    ] {
        let source = format!("import /unwrap; fn main() -> void {{ let _ = {expr}; }}");
        let checked = program::checked("abort.lang", &source);
        native::expect(
            &checked,
            &[false, true],
            some_lang::driver::EXIT_SOURCE_ABORT,
            b"",
        );
    }
}
