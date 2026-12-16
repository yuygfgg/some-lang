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
        interface<T> fn variants(x: &T) -> usize = .variants;
        enum Flag { Only }
        enum Choice<T> { Empty, Item(T) }
        impl variants(x: &Flag) -> usize { 1 }
        impl variants(x: &Choice<i64>) -> usize { 2 }
        fn main() -> void {
            let f = Flag::Only;
            let empty = Choice::Empty::<i64>;
            let item = Choice::Item(3);
            print_i64(f.variants() as i64);
            print_i64(empty.variants() as i64);
            print_i64(item.variants() as i64);
        }
        "#,
        b"122",
    );
}

#[test]
fn receiver_selectors_can_infer_enum_arguments_from_the_rest_of_the_call() {
    run(
        r#"
        enum Choice<T> { Empty, Item(T) }
        fn choose<T>(x: Choice<T>, fallback: T) -> T = .or_value {
            match (move x) {
                Choice::Empty => move fallback,
                Choice::Item(value) => move value,
            }
        }
        fn main() -> void {
            print_i64(Choice::Empty.or_value(7));
            print_i64(Choice::Item(8).or_value(3));
        }
        "#,
        b"78",
    );
}

#[test]
fn ordinary_record_literals_keep_contextual_type_inference() {
    run(
        r#"
        interface<T> fn measure(x: &T) -> i64;
        struct Pair<T> { x: T; }
        fn main() -> void {
            let pair = Pair { x: 1 };
            let byte: u8 = pair.x;
            print_i64(byte as i64);
        }
        "#,
        b"1",
    );
}

#[test]
fn loop_items_preserve_sequence_borrows_and_owned_values() {
    run(
        r#"
        interface<T> fn measure(x: &T) -> i64;
        impl measure(x: &i64) { *x }
        interface<T> fn bump(x: &mut T) -> void;
        impl bump(x: &mut i64) { *x += 1; }
        interface<T> fn consume(x: T) -> i64;
        impl consume(x: i64) { x }
        fn main() -> void {
            let @ns: [i64; 2] = [2, 4];
            for (x in &mut ns[..]) { bump(move x); }
            for (x in &ns[..]) { print_i64(measure(x)); }
            for (x in move ns) { print_i64(consume(x)); }
        }
        "#,
        b"3535",
    );
}

#[test]
fn diverging_branches_do_not_determine_interface_receivers() {
    run(
        r#"
        interface<T> fn measure(x: &T) -> i64;
        impl measure(x: &i64) { *x }
        fn main() -> void {
            let n = 7;
            let a = if (false) { abort() } else { &n };
            let b = if (true) { &n } else { abort() };
            let c = match (false) { true => abort(), false => &n };
            let d = match (true) { true => &n, false => abort() };
            print_i64(measure(a));
            print_i64(measure(b));
            print_i64(measure(c));
            print_i64(measure(d));
        }
        "#,
        b"7777",
    );
}

#[test]
fn branch_blocks_handle_return_and_discarded_diverging_expressions() {
    run(
        r#"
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
            print_i64(measure(a));
            print_i64(measure(b));
            print_i64(measure(c));
            print_i64(tag(d));
            print_i64(either_returns(true));
        }
        "#,
        b"77783",
    );
}
