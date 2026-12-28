use some_lang::driver::{check_main, compile_file, compile_source, execute_checked};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};
use some_lang::source::SourceMap;
use std::path::Path;

#[cfg(feature = "native")]
#[path = "support/native.rs"]
mod native;

fn run(source: &str) {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("main.lang");
    std::fs::write(&path, source).unwrap();
    let mut sources = SourceMap::new();
    let program = compile_file(
        &mut sources,
        &path,
        Some(Path::new(env!("CARGO_MANIFEST_DIR")).join("std").as_path()),
    )
    .and_then(|p| check_main(p, &Default::default()))
    .unwrap_or_else(|ds| {
        panic!(
            "{}",
            ds.iter()
                .map(|d| d.render_plain(&sources))
                .collect::<Vec<_>>()
                .join("\n")
        )
    });
    let outcome = execute_checked(&program, ExecutionLimits::unlimited());
    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "{outcome:?}"
    );
    #[cfg(feature = "native")]
    for optimize in [false, true] {
        let output = native::run(&program, optimize).unwrap();
        assert!(output.status.success(), "{output:?}");
    }
}

#[test]
fn lazy_adapters_over_frames_and_custom_cursors() {
    run(r#"
        import /iter;
        struct Cursor { pos: i64; }
        impl next<i64>(it: &mut Cursor) {
            if ((*it).pos == 4) { return Option::None; }
            (*it).pos += 1;
            Option::Some((*it).pos)
        }
        gen numbers() -> i64 { yield 2; yield 3; abort(); }
        fn main() -> void {
            let result = numbers().map(|n| n * 2).take(2).fold(0, |sum, n| sum + n);
            if (result != 10) { abort(); }
            let empty = take(numbers(), 0);
            if (fold(move empty, 7, |sum, n| sum + n) != 7) { abort(); }
            if (fold(Cursor { pos: 0 }, 0, |sum, n| sum + n) != 10) { abort(); }
            let @cursor = Cursor { pos: 0 };
            let @sum = 0;
            for (x in &mut cursor) {
                if (x == 1) { continue; }
                sum += x;
                if (x == 3) { break; }
            }
            if (sum != 5) { abort(); }
            match (cursor.next()) { Option::Some(4) => {}, _ => { abort(); }, }
        }
    "#);
}

#[test]
fn adapters_release_a_borrowed_source_on_completion_and_early_drop() {
    run(r#"
        import /iter;
        gen valid(xs: &[i64]) -> i64 {
            for (x in xs) {
                if (*x >= 0) { yield *x; }
            }
        }
        gen reborrow(xs: &mut [i64]) -> i64 {
            for (x in &xs[..]) { yield *x; }
        }
        fn main() -> void {
            let @xs = [12, -2, 7, 0, 9];
            let bias = 1;
            let total = valid(&xs[..]).take(2).map(|x| x + bias)
                .fold(0, |sum, x| sum + x);
            if (total != 21) { abort(); }
            push(&mut xs, 13);
            let @early = reborrow(&mut xs[..]).take(3);
            match (early.next()) { Option::Some(12) => {}, _ => abort(), }
            drop early;
            push(&mut xs, 27);
        }
    "#);
}

#[test]
fn nested_adapters_distinguish_saved_borrows_from_live_items() {
    use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};

    let source = r#"
        import /iter;
        gen values() -> &mut i64 { let @n = 3; yield &mut n; }
        fn main() -> void {
            let @it = values().filter(|n| **n > 2).skip(0).take(1).take(1);
            let item = it.next();
            drop item; drop it;
        }
    "#;
    run(source);
    let invalid = source.replace("drop item; drop it;", "drop it; drop item;");
    let program = compile_source("nested_lender.lang", &invalid).unwrap();
    let diagnostics = check_main(program, &Default::default())
        .expect_err("a yielded item must keep the nested frame alive");
    assert!(diagnostics
        .iter()
        .any(|d| d.code == DiagnosticCode::Capability(CapabilityCode::GeneratorBorrow)));
}

#[test]
fn dropping_one_frame_releases_only_its_own_lender() {
    use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};

    let source = r#"
        import /iter;
        gen first(xs: &[i64]) -> i64 { yield xs[0]; }
        fn main() -> void {
            let x = [1]; let y = [2];
            let a = first(&x[..]).take(1);
            let @b = first(&y[..]).take(1);
            match (b.next()) { Option::Some(2) => {}, _ => abort(), }
            drop a; drop x; drop b; drop y;
        }
    "#;
    for valid in [source.to_owned(), source.replace(".take(1)", "")] {
        run(&valid);
        let invalid = valid.replace("drop x; drop b; drop y;", "drop y; drop b; drop x;");
        let compiled = compile_source("live_frame.lang", &invalid).unwrap();
        let diagnostics = check_main(compiled, &Default::default())
            .expect_err("the second frame still borrows y");
        assert!(
            diagnostics
                .iter()
                .any(|d| d.code == DiagnosticCode::Capability(CapabilityCode::GeneratorBorrow)),
            "{diagnostics:?}"
        );
    }
}

#[test]
fn named_frames_and_dynamic_receivers_share_next() {
    run(r#"
        import /unwrap;
        gen once<T>(x: T) -> T { yield move x; }
        fn expect(item: Option<i64>, n: i64) -> void {
            if (item.unwrap_or(0) != n) { abort(); }
        }
        fn erased(@it: &mut dyn Iterator<i64>) -> void {
            expect(it.next(), 5);
            expect(it.next(), 0);
        }
        fn sum_erased(it: &mut dyn Iterator<i64>) -> i64 {
            let @sum = 0;
            for (x in move it) { sum += x; }
            sum
        }
        fn sum_static<I: Iterator<i64>>(@it: I) -> i64 {
            let @sum = 0;
            for (x in &mut it) { sum += x; }
            sum
        }
        fn main() -> void {
            let @it: Frame<once<i64>> = once(5);
            erased(&mut it);
            let @step: fn(&mut Frame<once<i64>>) -> Option<i64> = next;
            expect(step(&mut it), 0);
            expect(it.next(), 0);
            let @other = once(7);
            if (sum_erased(&mut other) != 7 || sum_static(once(8)) != 8) { abort(); }
        }
    "#);
}

#[test]
fn frame_identity_and_source_declarations_are_checked() {
    for (src, message) in [
        ("gen a()->i64 { yield 1; } gen b()->i64 { yield 1; } fn main()->void { let f:Frame<a> = b(); }", "mismatch"),
        ("fn main()->void { let f: Frame<i64>; }", "generator"),
        ("fn next()->void {} fn main()->void {}", "reserved"),
        ("interface Iterator = next<i64>; fn main()->void {}", "reserved"),
        ("gen one()->i64 { yield 1; } impl next<i64>(it:&mut Frame<one>) { Option::None } fn main()->void {}", "prelude"),
    ] {
        let ds = compile_source("rejected.lang", src).expect_err(src);
        assert!(ds.iter().any(|d| d.message.contains(message)), "{ds:?}");
    }
}

#[test]
fn named_frames_cross_modules_and_preserve_generic_arguments() {
    run(r#"
        import /iter as lib;
        gen once<T>(x: T) -> T { yield move x; }
        struct Slot<T> { it: Frame<once<T>>; }
        fn step<T>(it: &mut Frame<once<T>>) -> Option<T> { next(&mut *it) }
        fn main() -> void {
            let @slot: Slot<i64> = Slot { it: once(8) };
            match (step(&mut slot.it)) { Option::Some(8) => {}, _ => { abort(); }, }
            let @short: Frame<lib::take<Frame<once<i64>>>> = lib::take(once(3), 2);
            match (short.next()) { Option::Some(3) => {}, _ => { abort(); }, }
        }
    "#);
}

#[test]
fn lending_adapter_keeps_the_outer_frame_borrowed() {
    let src = r#"
        gen inner() -> &mut i64 { let @n = 0; yield &mut n; }
        gen outer() -> &mut i64 {
            let @child = inner();
            for (n in &mut child) { yield move n; }
        }
        fn main() -> void {
            let @it = outer(); let live = it.next();
            let again = it.next(); drop again; drop live;
        }
    "#;
    let compiled = compile_source("borrow.lang", src).unwrap();
    let diagnostics = check_main(compiled, &Default::default())
        .expect_err("a live yielded reference must block re-entry");
    assert!(
        diagnostics
            .iter()
            .any(|d| matches!(d.code, some_lang::diagnostic::DiagnosticCode::Capability(_))),
        "{diagnostics:?}"
    );
    run(&src.replace(
        "let again = it.next(); drop again; drop live;",
        "drop live; let again = it.next(); drop again;",
    ));
}
