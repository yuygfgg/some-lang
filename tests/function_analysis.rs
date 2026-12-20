//! A proof root starts with arbitrary initialized arguments. Neither reachability
//! from an executable nor one particular caller supplies its precondition.

use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{analyze_function, analyze_main, compile_project, compile_source};
use some_lang::source::SourceMap;

#[test]
fn independent_entry_checks_its_callees_without_main() {
    let program = compile_source(
        "function.lang",
        r#"
        fn inc(x: i64) -> i64 { x + 1 }
        fn twice(x: i64) -> i64 { inc(inc(x)) }
        "#,
    )
    .unwrap();
    let root = program.entry_value("twice").unwrap().def_id;
    let callee = program.entry_value("inc").unwrap().def_id;
    let report = analyze_function(&program, root, &AnalysisLimits::default()).unwrap();
    let contexts = &report.analysis.contexts;
    assert_eq!(
        contexts.get(report.root).unwrap().key().body,
        program.body_of[&root]
    );
    assert!(contexts
        .iter()
        .any(|(_, c)| c.key().body == program.body_of[&callee]));
    assert!(analyze_main(&program, &AnalysisLimits::default()).is_err());
}

#[test]
fn caller_facts_do_not_leak_into_a_proof_root() {
    let program = compile_source(
        "independent.lang",
        r#"
        fn read(flag: bool) -> i64 {
            let @x: i64;
            if (flag) { x = 7; }
            x
        }
        fn main() -> void { let _ = read(true); }
        "#,
    )
    .unwrap();
    let limits = AnalysisLimits::default();
    analyze_main(&program, &limits).unwrap();
    let entry = program.entry_value("read").unwrap().def_id;
    let errors = analyze_function(&program, entry, &limits).unwrap_err();
    assert!(errors.iter().any(|e| e.code.code() == "C004"), "{errors:?}");
}

#[test]
fn shared_parameters_can_be_read_and_reborrowed_without_a_caller() {
    let program = compile_source(
        "views.lang",
        r#"
        struct Sample { values: [i64; 2]; }
        fn read(x: &i64) -> i64 { *x }
        fn at(xs: &[i64], i: usize) -> i64 { read(&xs[i]) }
        fn count(xs: &[i64]) -> usize { len(&xs[..]) }
        fn second(p: &Sample) -> i64 { read(&(*p).values[1]) }
        fn recurse(p: &Sample, flag: bool) -> i64 {
            if (flag) { recurse(p, false) } else { second(p) }
        }
        "#,
    )
    .unwrap();
    let check = |name| {
        let def = program.entry_value(name).unwrap().def_id;
        analyze_function(&program, def, &AnalysisLimits::default())
    };
    for name in ["read", "at", "count", "second", "recurse"] {
        if let Err(errors) = check(name) {
            panic!("{name}: {errors:?}");
        }
    }
}

#[test]
fn root_reference_obligations_survive_moves_and_calls() {
    let program = compile_source(
        "restore.lang",
        r#"
        fn set(x: &mut i64, value: i64) -> void { *x = value; }
        fn forward(x: &mut i64) -> void { set(move x, 1); }
        fn exchange(x: &mut i64, y: &mut i64) -> void {
            let old = move *x;
            *x = *y;
            *y = old;
        }
        fn increment(xs: &mut [i64], i: usize) -> void { xs[i] += 1; }
        fn take(x: &mut i64) -> i64 { move *x }
        fn via_local(x: &mut i64) -> i64 {
            let local = move x;
            move *local
        }
        "#,
    )
    .unwrap();
    let check = |name| {
        let def = program.entry_value(name).unwrap().def_id;
        analyze_function(&program, def, &AnalysisLimits::default())
    };
    for name in ["set", "forward", "exchange", "increment"] {
        if let Err(errors) = check(name) {
            panic!("{name}: {errors:?}");
        }
    }
    for name in ["take", "via_local"] {
        let errors = check(name).expect_err("the caller must get an initialized value back");
        assert!(
            errors.iter().any(|e| e.code.code() == "C010"),
            "{name}: {errors:?}"
        );
    }
}

#[test]
fn a_vacant_error_can_return_a_field_and_leave_its_sibling_initialized() {
    let source = r#"
        struct Pair { x: i64; y: i64; }
        fn take(vacant item: &mut Pair) -> Result<void, i64> {
            let old = move (*item).x;
            Result::Err(old)
        }
        fn main() -> void {
            let @pair = Pair { x: 1, y: 2 };
            match (take(vacant &mut pair)) {
                Result::Ok(()) => { abort(); },
                Result::Err(n) => { pair.x = n + 1; },
            }
            if (pair.x != pair.y) { abort(); }
        }
    "#;
    let limits = AnalysisLimits::default();
    let check = |source: &str| {
        let program = compile_source("repair.lang", source).unwrap();
        let def = program.entry_value("take").unwrap().def_id;
        analyze_function(&program, def, &limits)?;
        analyze_main(&program, &limits)
    };
    check(source).unwrap();
    let success = source.replace("Result::Err(old)", "Result::Ok(())");
    let ordinary = source.replace("vacant ", "");
    let unmarked = source.replace("vacant &mut pair", "&mut pair");
    for code in [success, ordinary, unmarked] {
        let errors = check(&code).unwrap_err();
        assert!(errors.iter().any(|e| e.code.code() == "C010"), "{errors:?}");
    }
    let unrestored = source.replace("pair.x = n + 1;", "");
    assert!(check(&unrestored).is_err());
}

#[test]
fn project_selection_uses_the_chosen_entry_and_dependencies() {
    let folder = tempfile::tempdir().unwrap();
    let dir = folder.path();
    let manifest = dir.join("some.toml");
    std::fs::write(
        &manifest,
        r#"
manifest_version = 1
[package]
name = "demo"
kind = "project"
[project]
default = "first"
[project.entries]
first = "first.lang"
second = "second.lang"
"#,
    )
    .unwrap();
    std::fs::write(dir.join("first.lang"), "fn first() -> void {}").unwrap();
    std::fs::write(
        dir.join("second.lang"),
        "import ./add; fn main() -> void { let _ = inc(1); }",
    )
    .unwrap();
    std::fs::write(
        dir.join("add.lang"),
        "export fn inc(x: i64) -> i64 { x + 1 }",
    )
    .unwrap();
    let load = |name| compile_project(&mut SourceMap::new(), &manifest, name, None);
    assert!(load(None).unwrap().entry_value("first").is_some());
    let second = load(Some("second")).unwrap();
    analyze_main(&second, &AnalysisLimits::default()).unwrap();
    assert!(load(Some("missing")).is_err());
}
