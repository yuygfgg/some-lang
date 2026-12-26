use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};
use some_lang::driver::{check_main, compile_source};
#[path = "support/native.rs"]
mod native;

fn check_yielded_callable(source: &str) {
    let program = compile_source("yielded_callable.lang", source).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    native::expect(&checked, &[false, true], 0, b"");
}

#[test]
fn yielding_a_closure_expression_uses_the_declared_signature() {
    check_yielded_callable(include_str!(
        "fixtures/generator_callables/direct_yield.lang"
    ));
}

#[test]
fn next_preserves_the_yielded_callable() {
    check_yielded_callable(include_str!("fixtures/generator_callables/next_call.lang"));
}

#[test]
fn collected_trees_preserve_their_leaf_actions() {
    check_yielded_callable(include_str!("fixtures/generator_callables/tree.lang"));
}

#[test]
fn collected_trees_preserve_their_leaf_captures() {
    let source = include_str!("fixtures/generator_callables/tree.lang").replace(
        "yield Tree::Leaf(|| 42);",
        "let value = 42; yield Tree::Leaf(|| value);",
    );
    check_yielded_callable(&source);
    check_yielded_callable(
        &source.replace("trees().collect()", "[Tree::Leaf(|| with (n = 42) n)]"),
    );
}

#[test]
fn recursive_arrays_preserve_each_action_across_empty_branches() {
    check_yielded_callable(include_str!("fixtures/generator_callables/recursive.lang"));
}

#[test]
fn mapped_views_dispatch_move_only_actions_through_a_slice() {
    check_yielded_callable(include_str!(
        "fixtures/generator_callables/mapped_views.lang"
    ));
}

#[test]
fn generic_yield_preserves_the_concrete_callback_environment() {
    check_yielded_callable(
        r#"
        gen relay<T>(item: T) -> T { yield move item; }
        fn main() -> void {
            let n = 42;
            let action: fn() -> i64 = || n;
            let @g = relay(move action);
            match (g.next()) {
                Option::Some(f) => { if (f() != 42) { abort(); } },
                Option::None => abort(),
            }
        }
        "#,
    );
}

#[test]
fn yielded_tuple_keeps_each_callback_with_its_captures() {
    check_yielded_callable(
        r#"
        gen actions() -> (fn() -> i64, fn(i64) -> i64) {
            let start = 40;
            let delta = 2;
            yield (|| start, |x| x + delta);
            let pair = (|| start, |x| x + delta);
            yield move pair;
        }
        fn main() -> void {
            let @g = actions();
            for (i in 0..2) {
                match (g.next()) {
                    Option::Some((get, add)) => {
                        if (add(get()) != 42) { abort(); }
                    },
                    Option::None => abort(),
                }
            }
        }
        "#,
    );
}

#[test]
fn generic_callbacks_across_two_yields_preserve_frame_drop_order() {
    let source = include_str!("support/higher_order_generator.lang");
    let program = some_lang::driver::compile_source("higher_order_generator.lang", source).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    let expected = b"12|a34|a5b6|a17b29c..";
    native::expect(&checked, &[false, true], 0, expected);
}

const NESTED_GENERATORS: &str = r#"
    gen values<T>(items: Array<T>) -> T {
        for (item in move items) { yield move item; }
    }
    gen relay<T>(items: Array<T>) -> T {
        let @source = values(move items);
        for (item in &mut source) { yield move item; }
    }
"#;

#[test]
fn nested_generator_resumes_keep_the_yield_and_completion_paths_reachable() {
    let source = [
        NESTED_GENERATORS,
        r#"
        import /fmt/raw as out;
        gen wrapped<T>(item: T) -> Box<T> {
            let @source = values([boxed(move item)]);
            for (owner in &mut source) { yield move owner; }
        }
        fn main() -> void {
            let @numbers = relay([3, 7]);
            for (n in &mut numbers) { out::write_i64(n); }
            let @owners = relay([boxed(4), boxed(8)]);
            for (owner in &mut owners) { out::write_i64(unbox(move owner)); }
            let @boxes = wrapped(6);
            for (owner in &mut boxes) { out::write_i64(unbox(move owner)); }
            let @empty = relay(array::<i64>());
            for (item in &mut empty) { abort(); }
            out::write_bytes("!");
        }
        "#,
    ]
    .concat();
    let program = compile_source("nested_generators.lang", &source).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    native::expect(&checked, &[false, true], 0, b"37486!");
}

#[test]
fn nested_generator_resumes_check_both_sides_of_loop_exit() {
    for tail in [
        "for (n in &mut it) { out::write_i64(*dead); }",
        "for (n in &mut it) {} out::write_i64(*dead);",
    ] {
        let source = format!(
            "import /fmt/raw as out;
             {NESTED_GENERATORS}
             fn main() -> void {{
                 let @it = relay([1]);
                 let dead = boxed(3);
                 drop dead;
                 {tail}
             }}"
        );
        let program = compile_source("resume_after_drop.lang", &source).unwrap();
        let errors = check_main(program, &AnalysisLimits::default())
            .expect_err("the loop body and continuation are both reachable");
        assert!(
            errors.iter().any(|error| error.code
                == DiagnosticCode::Capability(CapabilityCode::UseAfterDrop)),
            "{errors:?}"
        );
    }
}

#[test]
fn callable_values_with_different_signatures_retain_their_implementations() {
    let source = r#"
        import /fmt/raw as out;
        fn relay<T>(x: T) -> T { move x }
        fn constant() -> i64 { 5 }
        fn twice(x: i64) -> i64 { x * 2 }
        fn main() -> void {
            let a: fn() -> i64 = constant;
            let b: fn(i64) -> i64 = twice;
            let get = relay(move a);
            let map = relay(move b);
            out::write_i64(map(get()));
        }
    "#;
    let program = compile_source("callable_shapes.lang", source).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    native::expect(&checked, &[true], 0, b"10");
}

#[test]
fn recursive_boxing_reuses_code_and_drops_the_actual_payload() {
    let source = r#"
        import /fmt/raw as out;
        struct Token { n: i64; }
        drop(t: &mut Token) { out::write_i64((*t).n); }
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
        "out::write_i64(items[index]);",
        "out::write_i64(len(&items[..index]) as i64);",
    ] {
        let source = format!(
            "import /fmt/raw as out;
            fn main() -> void {{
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
        import /fmt/raw as out;
        import /unwrap;
        struct Token { n: i64; }
        drop(t: &mut Token) { out::write_i64((*t).n); }
        struct Packet<T> { value: T; }
        drop<T>(p: &mut Packet<T>) { out::write_bytes("P"); }

        gen once<T>(x: T) -> T { yield move x; }
        fn relay<T>(x: T) -> T {
            let pass = |v: T| move v;
            let @g = once(pass(move x));
            next(&mut g).unwrap()
        }
        fn main() -> void {
            let n: i64 = relay(7);
            out::write_i64(n);
            let packet = relay(Packet { value: Token { n: 9 } });
            drop packet;
        }
    "#;
    let program = compile_source("native_instances.lang", source).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    native::expect(&checked, &[true], 0, b"7P9");
}

#[test]
fn generators_borrow_fields_from_a_specialized_caller() {
    check_yielded_callable(include_str!(
        "fixtures/generator_callables/borrowed_rows.lang"
    ));
}

#[test]
fn nested_maps_dispatch_each_reordered_action_once_per_build() {
    check_yielded_callable(include_str!(
        "fixtures/generator_callables/nested_maps.lang"
    ));
}

#[test]
fn optional_groups_preserve_nested_member_captures() {
    check_yielded_callable(include_str!(
        "fixtures/generator_callables/optional_group.lang"
    ));
}
