use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::DiagnosticCode;
use some_lang::driver::{check_main, compile_source};

#[test]
fn destructor_instantiation_must_be_finite() {
    let program = compile_source(
        "grow.lang",
        "
        struct G<T> {}
        drop<T>(g: &mut G<T>) { let nested = G::<Array<T>> {}; }
        fn main() -> void { let first = G::<i64> {}; }
    ",
    )
    .unwrap();
    let errors = check_main(program, &AnalysisLimits::default()).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("specialization")),
        "{errors:?}"
    );
}

#[test]
fn cleanup_follows_erased_callbacks_inside_wrappers() {
    let source = r#"
        struct Guard { slot: &mut Array<i64>; }
        drop(g: &mut Guard) { push(&mut *(*g).slot, 1); }
        fn wrap(f: fn() -> void) -> fn() -> void { || with (inner = move f) inner() }
        fn main() -> void {
            let @xs = array::<i64>();
            let callback = wrap(|| with (p = &mut xs) push(&mut *p, 2));
            drop callback;
        }
    "#;
    let program = compile_source("wrapper.lang", source).unwrap();
    check_main(program, &AnalysisLimits::default()).expect("no capture has a drop hook");
    let effect = source.replace(
        "p = &mut xs) push(&mut *p, 2)",
        "g = Guard { slot: &mut xs }) {}",
    );
    let program = compile_source("wrapper.lang", &effect).unwrap();
    let errors = check_main(program, &AnalysisLimits::default()).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.message.contains("destructor effects")),
        "{errors:?}"
    );
}

#[test]
fn a_destructor_write_can_enable_a_branch_with_a_loan_conflict() {
    let source = "
        import /fmt/raw as out;
        struct Guard { flag: &mut bool; }
        drop(g: &mut Guard) { *(*g).flag = true; }
        fn main() -> void {
            let @flag = false;
            let g = Guard { flag: &mut flag };
            drop g;
            if (flag) {
                let @x: i64 = 1;
                let p = &mut x;
                x = 3;
                out::write_i64(*p);
            }
        }";
    let program = compile_source("effect.lang", source).unwrap();
    let errors =
        check_main(program, &AnalysisLimits::default()).expect_err("reachable loan conflict");
    assert!(
        errors
            .iter()
            .any(|error| matches!(error.code, DiagnosticCode::Capability(_))),
        "{errors:?}"
    );
}

#[test]
fn a_helper_write_through_a_reference_field_updates_the_callers_boolean() {
    let source = "
        import /fmt/raw as out;
        struct Guard { flag: &mut bool; }
        fn change(g: &mut Guard) -> void { *(*g).flag = true; }
        fn main() -> void {
            let @flag = false;
            let @g = Guard { flag: &mut flag };
            change(&mut g);
            drop g;
            if (flag) {
                let @x: i64 = 1;
                let p = &mut x;
                x = 3;
                out::write_i64(*p);
            }
        }";
    let program = compile_source("helper.lang", source).unwrap();
    let errors =
        check_main(program, &AnalysisLimits::default()).expect_err("reachable loan conflict");
    assert!(
        errors
            .iter()
            .any(|error| matches!(error.code, DiagnosticCode::Capability(_))),
        "{errors:?}"
    );
    let dead_branch = source.replace("if (flag)", "if (!flag)");
    let program = compile_source("helper.lang", &dead_branch).unwrap();
    check_main(program, &AnalysisLimits::default()).expect("the helper set the flag to true");
}
