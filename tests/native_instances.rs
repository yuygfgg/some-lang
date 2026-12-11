use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{check_main, compile_source};
#[path = "support/native.rs"]
mod native;

#[test]
fn generic_callbacks_across_two_yields_preserve_frame_drop_order() {
    let source = include_str!("support/higher_order_generator.lang");
    let program = some_lang::driver::compile_source("higher_order_generator.lang", source).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    let expected = b"12|a34|a5b6|a17b29c..";
    native::expect(&checked, &[false, true], 0, expected);
}

#[test]
fn callable_values_with_different_signatures_retain_their_implementations() {
    let source = r#"
        fn relay<T>(x: T) -> T { move x }
        fn constant() -> i64 { 5 }
        fn twice(x: i64) -> i64 { x * 2 }
        fn main() -> void {
            let a: fn() -> i64 = constant;
            let b: fn(i64) -> i64 = twice;
            let get = relay(move a);
            let map = relay(move b);
            print_i64(map(get()));
        }
    "#;
    let program = compile_source("callable_shapes.lang", source).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    native::expect(&checked, &[true], 0, b"10");
}

#[test]
fn recursive_boxing_reuses_code_and_drops_the_actual_payload() {
    let source = r#"
        struct Token { n: i64; }
        drop(t: &mut Token) { print_i64((*t).n); }
        fn descend<T>(x: T, n: usize) -> void {
            if (n == 0) { drop x; }
            else { descend(boxed(move x), n - 1); }
        }
        fn main() -> void {
            descend(Token { n: 37 }, 3);
            descend(boxed(Token { n: 52 }), 5);
        }
    "#;
    native::for_each_command(source, &[false], |_, mut command| {
        let output = native::run_command(&mut command).unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"3752");
    });
}

#[test]
fn negative_narrow_indices_and_slice_bounds_abort() {
    for access in [
        "print_i64(items[index]);",
        "print_i64(len(&items[..index]) as i64);",
    ] {
        let source = format!(
            "fn main() -> void {{
                let @items = array::<i64>();
                for (i in 0..256) {{ push(&mut items, 19); }}
                let index: i8 = -1;
                {access}
            }}"
        );
        let program = compile_source("negative_index.lang", &source).unwrap();
        let checked = check_main(program, &AnalysisLimits::default()).unwrap();
        native::expect(&checked, &[true], 3, b"");
    }
}

#[test]
fn closures_and_generator_frames_keep_the_construction_type_arguments() {
    let source = r#"
        struct Token { n: i64; }
        drop(t: &mut Token) { print_i64((*t).n); }
        struct Packet<T> { value: T; }
        drop<T>(p: &mut Packet<T>) { print("P"); }

        gen once<T>(x: T) -> T { yield move x; }
        fn relay<T>(x: T) -> T {
            let pass = |v: T| move v;
            let @g = once(pass(move x));
            match (next(&mut g)) {
                Option::Some(item) => move item,
                Option::None => abort(),
            }
        }
        fn main() -> void {
            let n: i64 = relay(7);
            print_i64(n);
            let packet = relay(Packet { value: Token { n: 9 } });
            drop packet;
        }
    "#;
    let program = compile_source("native_instances.lang", source).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    native::expect(&checked, &[true], 0, b"7P9");
}
