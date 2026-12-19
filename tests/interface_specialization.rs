use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{check_main, compile_source, execute_checked};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

#[cfg(feature = "native")]
#[path = "support/native.rs"]
mod native;

#[test]
fn implicit_cleanup_uses_the_interface_implementation_for_each_owner() {
    let source = r#"
        import /fmt/raw as out;
        interface<T> fn bye(value: &T) -> void;
        impl bye(value: &i64) { out::write_i64(*value); }
        impl bye(value: &bool) { if (*value) { out::write_bytes("y"); } }
        struct Guard<T> { value: T; }
        drop<T:bye>(g: &mut Guard<T>) { bye(&(*g).value); }
        struct Owner<T> { guard: Guard<T>; }
        fn wrap<T>(value: T) -> Owner<T> {
            Owner { guard: Guard { value: move value } }
        }
        fn scoped<T>(value: T) -> void { let guard = Guard { value: move value }; }
        fn main() -> void {
            { let owner = wrap(4); }
            scoped(true);
            let @guard: Guard<i64>;
            guard.value = 7;
            drop guard;
        }
    "#;
    let program = compile_source("specialized_drop.lang", source).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => assert_eq!(output, b"4y7"),
        outcome => panic!("{outcome:?}"),
    }
    #[cfg(feature = "native")]
    for optimize in [false, true] {
        let output = native::run(&checked, optimize).unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"4y7");
    }
}

#[test]
fn cleanup_checks_bounds_even_when_the_body_does_not_use_them() {
    let source = r#"
        interface<T> fn marker(x:&T)->void;
        struct Guard<T> { value:T; }
        drop<T:marker>(g:&mut Guard<T>) {}
        fn main()->void { let guard = Guard { value: true }; }
    "#;
    let errors = compile_source("invalid_drop.lang", source).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.message.contains("no matching impl")),
        "{errors:?}"
    );
}

#[test]
fn a_blanket_next_cannot_override_the_frame_item_type() {
    let source = r#"
        impl<T> next<bool>(v: &mut T) { Option::Some(true) }
        gen numbers() -> i64 { yield 1; }
        fn main() -> void {
            let @frame = numbers();
            let result = next::<bool>(&mut frame);
        }
    "#;
    let errors = compile_source("overlapping_frame.lang", source).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains("prelude")),
        "{errors:?}"
    );
}

#[test]
fn erased_explicit_arguments_are_resolved_in_the_callers_scope() {
    for (arg, diagnostic) in [("Typo", "Typo"), ("Box<i64,i64>", "generic argument")] {
        for call in ["f::<ARG>()", "f::<ARG>"] {
            let source = format!(
                "interface<T> fn marker(x:&T)->void;
                 fn f<T:!marker>()->i64 {{ 1 }}
                 fn main()->void {{ let result = {}; }}",
                call.replace("ARG", arg),
            );
            let errors = compile_source("erased_type.lang", &source).unwrap_err();
            assert!(
                errors.iter().any(|e| e.message.contains(diagnostic)),
                "{errors:?}"
            );
        }
    }
}
