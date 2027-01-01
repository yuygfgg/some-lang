//! A rejection must explain which operation failed and where its cause arose.

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CheckEvidence, CheckOutcome, Diagnostic, Requirement};
use some_lang::driver::{analyze_main, compile_source, run_cli, EXIT_SOURCE_REJECTED};
use some_lang::ids::Span;
use some_lang::source::SourceMap;

fn rejected(code: &str, text: &str) -> (SourceMap, Diagnostic) {
    let program = compile_source("ownership.lang", text).expect("valid typed source");
    let errors =
        analyze_main(&program, &AnalysisLimits::default()).expect_err("expected rejection");
    assert_eq!(errors.len(), 1, "{errors:?}");
    let error = errors.into_iter().next().unwrap();
    assert_eq!(error.code.code(), code, "{error:?}");
    assert!(!error.primary.is_synthetic());
    (program.sources, error)
}

fn evidence(code: &str, text: &str, problem: &str, primary: &str, origin: &str) -> Diagnostic {
    let (sources, error) = rejected(code, text);
    let rendered = error.render_plain(&sources);
    assert!(error.message.contains(problem), "{rendered}");
    assert_eq!(
        sources.span_text(error.primary),
        Some(primary),
        "{rendered}"
    );
    assert_eq!(error.related.len(), 1, "{rendered}");
    let cause = &error.related[0];
    assert_ne!(error.primary, cause.span);
    assert_eq!(sources.span_text(cause.span), Some(origin), "{rendered}");
    assert!(!cause.label.is_empty());
    error
}

fn assert_check(error: &Diagnostic, requirement: Requirement<Span>, outcome: CheckOutcome) {
    assert_eq!(
        error.evidence.as_deref(),
        Some(&CheckEvidence::new(requirement, outcome)),
        "{error:?}"
    );
    assert!(error.suggestion.is_none(), "{error:?}");
}

#[test]
fn reads_distinguish_uninitialized_moved_and_dropped_values() {
    let error = evidence(
        "C004",
        "fn main() -> void { let @n: i64; let _ = n; }",
        "uninitialized",
        "n",
        "n",
    );
    assert!(error.notes[0].contains("every path"));
    let error = evidence(
        "C005",
        "fn main() -> void { let n = 4; let m = move n; let _ = n; }",
        "already been moved",
        "n",
        "move n",
    );
    assert!(error.notes[0].contains("reinitialize"));

    let text = "fn main() -> void { let @x = 1; let y = move x; x = 2; drop x; let _ = x; }";
    let error = evidence("C006", text, "already been dropped", "x", "x");
    assert_eq!(
        error.related[0].span.start as usize,
        text.find("x; let _").unwrap()
    );
    evidence(
        "C006",
        "fn main() -> void { let x = 1; drop x; drop x; }",
        "cannot drop",
        "x",
        "x",
    );
}

#[test]
fn conditional_moves_and_loop_backedges_do_not_blame_unreached_code() {
    let prefix = r#"fn choose() -> bool {
        match (parse_i64("1")) { Result::Ok(_) => true, Result::Err(_) => false, }
    }"#;
    let text = format!(
        "{prefix} fn main() -> void {{
        let @x = 1;
        if (choose()) {{ let y = move x; }}
        if (false) {{ drop x; }}
        let _ = x;
    }}"
    );
    let error = evidence("C005", &text, "may have been moved", "x", "move x");
    assert!(error.related[0].label.contains("moved"));

    let (_, error) = rejected(
        "C005",
        &format!(
            "{prefix} fn main() -> void {{
        let x = 1;
        while (choose()) {{ let y = move x; }}
    }}"
        ),
    );
    assert!(
        error.message.contains("earlier loop iteration"),
        "{error:?}"
    );
    assert!(error.related.is_empty());
}

#[test]
fn overlapping_fields_and_array_indices_retain_the_origin() {
    let record = "struct R { a: i64; b: i64; } fn main() -> void { let @x = R { a: 1, b: 2 };";
    evidence(
        "C005",
        &format!("{record} let a = move x.a; let b = move x.b; let _ = x.a; }}"),
        "moved",
        "x.a",
        "move x.a",
    );
    evidence(
        "C007",
        &format!("{record} let a = move x.a; let r = &x; }}"),
        "fields",
        "&x",
        "move x.a",
    );
    evidence(
        "C008",
        &format!("{record} let r = &mut x.a; let s = &x.a; drop r; }}"),
        "exclusive borrow",
        "&x.a",
        "&mut x.a",
    );
    evidence(
        "C008",
        &format!("{record} let r = &x; x.a = 2; drop r; }}"),
        "writable",
        "x.a = 2;",
        "&x",
    );
    for expr in ["let _ = a[1]", "let r = &a[..]"] {
        let text = format!(
            "fn main() -> void {{
            let @a: Array<i64> = [1, 2, 3];
            let first = move a[1];
            let second = move a[2];
            {expr};
        }}"
        );
        let (sources, error) = rejected("C007", &text);
        assert!(error.message.contains("array element"), "{error:?}");
        let expected = if expr.starts_with("let _") {
            "move a[1]"
        } else {
            "move a[2]"
        };
        assert_eq!(sources.span_text(error.related[0].span), Some(expected));
    }
}

#[test]
fn reads_moves_writes_and_drops_explain_the_live_borrow() {
    for (code, loan, use_site, problem, primary) in [
        ("C008", "&mut x", "let _ = x;", "exclusively borrowed", "x"),
        ("C008", "&x", "x = 4;", "writable", "x = 4;"),
        ("C008", "&x", "let v = move x;", "cannot move", "move x"),
        ("C002", "&x", "drop x;", "cannot drop", "x"),
    ] {
        let error = evidence(
            code,
            &format!("fn main() -> void {{ let @x = 1; let r = {loan}; {use_site} drop r; }}"),
            problem,
            primary,
            loan,
        );
        assert!(error.notes[0].contains("borrow"));
    }
    evidence(
        "C008",
        "fn main() -> void { let @x = 1; let r = &mut x; let s = &mut *r; let _ = *r; drop s; }",
        "exclusively borrowed",
        "*r",
        "&mut *r",
    );
    let error = evidence(
        "C001",
        "fn main() -> void { let x = 1; let r = &x; let y = move *r; }",
        "shared reference",
        "move *r",
        "&x",
    );
    assert!(error.notes[0].contains("&mut"));
}

#[test]
fn closure_diagnostics_distinguish_the_function_from_its_captures() {
    let error = evidence(
        "C001",
        "fn apply(f: fn() -> i64) -> i64 { f() }
         fn main() -> void {
            let f = || with (count = 0) { count += 1; count };
            let _ = apply(move f);
         }",
        "mutating closure",
        "f()",
        "f",
    );
    assert!(error.notes[0].contains('@'));
    assert_check(&error, Requirement::WritePermission, CheckOutcome::Violated);
    let error = evidence(
        "C003",
        "fn main() -> void {
            let a: Array<i64> = [1];
            let f: fn() -> i64 = || with (a = move a) { len(&a[..]) as i64 };
            let copy = f;
            drop copy;
         }",
        "noncopyable closure",
        "f",
        "f",
    );
    assert_check(&error, Requirement::Copyable, CheckOutcome::Unproven);
    let error = evidence(
        "C005",
        "fn main() -> void { let f = |v: i64| v + 1; let g = move f; let _ = g(1); let _ = f(2); }",
        "cannot call",
        "f(2)",
        "move f",
    );
    assert_check(&error, Requirement::Initialized, CheckOutcome::Violated);
    let text = "fn main() -> void { let x = 1; let f = || with (x = move x) { move x }; let a = f(); let b = f(); }";
    let error = evidence("C011", text, "capture", "f()", "move x");
    assert_eq!(error.primary.start as usize, text.rfind("f()").unwrap());
    assert_check(&error, Requirement::Capture, CheckOutcome::Unproven);
}

#[test]
fn a_callee_can_create_the_borrow_or_fail_to_restore_its_parameter() {
    evidence(
        "C008",
        "fn borrow(p: &mut i64) -> &mut i64 { &mut *p }
         fn main() -> void { let @x = 1; let r = borrow(&mut x); let _ = x; drop r; }",
        "exclusively borrowed",
        "x",
        "&mut *p",
    );
    let error = evidence(
        "C010",
        "fn take(p: &mut i64) -> i64 { let old = move *p; old }
         fn main() -> void { let @x = 1; let _ = take(&mut x); }",
        "restoring the borrowed target",
        "take(&mut x)",
        "p",
    );
    assert_check(&error, Requirement::Restoration, CheckOutcome::Unproven);
    let error = evidence(
        "C004",
        "fn set(a: i64, p: &mut i64) -> void { *p = a; }
         fn f(t: &mut i64) -> void { let old = move *t; set(old, move t); }
         fn main() -> void { let @x = 1; f(&mut x); }",
        "argument 2 refers to a value",
        "set(old, move t)",
        "move t",
    );
    assert_check(&error, Requirement::Initialized, CheckOutcome::Unproven);
    let error = evidence(
        "C010",
        "enum E { Bad } fn main() -> void {
            let f: fn(vacant &mut i64) -> Result<void, E> =
                |vacant p: &mut i64| { *p += 1; Result::Ok(()) };
            let @x: i64 = 1;
            let _ = f(&mut x);
        }",
        "argument 1 must be marked `vacant`",
        "f(&mut x)",
        "&mut x",
    );
    assert_check(&error, Requirement::VacancyContract, CheckOutcome::Violated);
}

#[test]
fn scope_cleanup_and_generator_reentry_show_the_lender() {
    let (sources, error) = rejected(
        "C002",
        "fn leak() -> &i64 { let x = 1; &x } fn main() -> void { let r = leak(); }",
    );
    assert!(error.message.contains("outlive"), "{error:?}");
    assert_eq!(sources.span_text(error.related[0].span), Some("&x"));
    let text = "gen each(xs: &mut [i64; 3]) -> &mut i64 {
        let @i: usize = 0;
        while (i < 3) { yield &mut (*xs)[i]; i += 1; }
    }
    fn main() -> void {
        let @xs: [i64; 3] = [1, 2, 3];
        let @g = each(&mut xs);
        let a = next(&mut g);
        let b = next(&mut g);
        drop a;
        drop b;
    }";
    let error = evidence(
        "C012",
        text,
        "yielded value",
        "next(&mut g)",
        "next(&mut g)",
    );
    assert!(error.related[0].span.start < error.primary.start);
    assert_check(&error, Requirement::Generator, CheckOutcome::Unproven);
    let drop_generator = text
        .replace("let b = next(&mut g);", "drop g;")
        .replace("drop b;", "");
    let error = evidence(
        "C012",
        &drop_generator,
        "cannot destroy a generator",
        "g",
        "&mut (*xs)[i]",
    );
    assert_check(&error, Requirement::Generator, CheckOutcome::Unproven);
}

#[test]
fn intrinsic_rejections_name_the_failed_requirement() {
    let error = evidence(
        "C007",
        "fn main() -> void { let @a: Array<i64> = [1, 2]; let x = move a[0]; let _ = remove(&mut a, 0); }",
        "cannot remove an array element",
        "remove(&mut a, 0)",
        "move a[0]",
    );
    assert!(error.notes[0].contains("restore"));
    let error = evidence(
        "C014",
        "fn main() -> void { let @tasks = [spawn(|| 1)]; clear(&mut tasks); }",
        "join this task",
        "clear(&mut tasks)",
        "spawn(|| 1)",
    );
    assert_check(&error, Requirement::Join, CheckOutcome::Unproven);
    let (_, error) = rejected(
        "C013",
        "fn main() -> void {
            let @m = matrix_from_values(1, 1, [1]);
            let @n = matrix_from_values(1, 1, [2]);
            let a = matrix_rows(&mut m);
            let b = matrix_rows(&mut n);
            let c = recombine_rows(move a, move b);
        }",
    );
    assert!(error.message.contains("same matrix"), "{error:?}");
}

#[test]
fn publish_and_unbox_point_to_the_reference_that_prevents_the_transfer() {
    evidence(
        "C015",
        "fn main() -> void {
            let x: i64 = 0;
            let group = shared(&x);
            let other = retain(&group);
            {
                let short: i64 = 1;
                match (try_claim(&group)) {
                    Option::Some(@c) => {
                        { let p = claim_mut(&mut c); *p = &short; }
                        publish(move c);
                    },
                    Option::None => {},
                }
            }
            release(move group);
            release(move other);
        }",
        "new reference",
        "publish(move c)",
        "&short",
    );
    evidence(
        "C002",
        "fn main() -> void {
            let @b = boxed(matrix_from_values(2, 1, [1, 2]));
            let v = matrix_rows(&mut *b);
            let m = unbox(move b);
            drop v;
            drop m;
        }",
        "cannot unbox",
        "unbox(move b)",
        "matrix_rows(&mut *b)",
    );
}

#[test]
fn thread_and_destructor_restrictions_have_distinct_codes() {
    let (_, error) = rejected(
        "C016",
        "struct Local { n: i64; }
         impl !Send for Local;
         fn main() -> void {
            let x = Local { n: 42 };
            let worker = spawn(|| with (v = move x) { drop v; });
            join(move worker);
         }",
    );
    assert!(error.message.contains("Send"));
    assert_check(&error, Requirement::ThreadSafety, CheckOutcome::Unproven);
    let (_, error) = rejected(
        "C017",
        "struct G { payload: Box<i64>; } drop(g: &mut G) {}
         fn main() -> void { let g = G { payload: boxed(11) }; drop g.payload; }",
    );
    assert!(error.message.contains("destructor"));
    assert_check(&error, Requirement::Destructor, CheckOutcome::Unproven);
}

#[test]
fn an_assignment_reports_both_the_saved_target_and_the_invalidating_call() {
    let text = "fn shift(a: &mut Array<i64>) -> i64 { remove(a, 0) }
        fn main() -> void { let @a: Array<i64> = [1, 2]; a[0] = shift(&mut a); }";
    let errors = compile_source("assignment.lang", text).expect_err("invalid assignment");
    assert_eq!(errors.len(), 1);
    let error = &errors[0];
    let mut sources = SourceMap::new();
    sources.add_file("assignment.lang", text).unwrap();
    assert_eq!(error.code.code(), "C009");
    assert_eq!(sources.span_text(error.primary), Some("shift(&mut a)"));
    let related: Vec<_> = error
        .related
        .iter()
        .map(|label| sources.span_text(label.span))
        .collect();
    assert_eq!(related, [Some("a[0]"), Some("remove(a, 0)")]);
    assert!(error.notes[0].contains("separate binding"));
}

#[test]
fn cli_prints_specific_codes_once_and_keeps_the_rejection_exit_status() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("input.lang");
    std::fs::write(
        &path,
        "fn main() -> void { let x = 1; let y = move x; let _ = x; }",
    )
    .unwrap();
    let mut sources = SourceMap::new();
    let outcome = run_cli(
        ["check".to_owned(), path.display().to_string()].into_iter(),
        &mut sources,
    );
    assert_eq!(outcome.code, EXIT_SOURCE_REJECTED);
    let text = outcome.render(&sources);
    assert_eq!(text.matches("error[C005]").count(), 1, "{text}");
    assert!(text.contains("value moved here"), "{text}");
    assert!(
        text.contains("note:") && text.contains("reinitialize"),
        "{text}"
    );

    std::fs::write(
        dir.path().join("refs.lang"),
        "export fn borrow(p: &mut i64) -> &mut i64 { &mut *p }",
    )
    .unwrap();
    std::fs::write(
        &path,
        "import ./refs;
         fn main() -> void {
            let @x = 3;
            let r = borrow(&mut x);
            let _ = x;
            drop r;
         }",
    )
    .unwrap();
    let mut sources = SourceMap::new();
    let outcome = run_cli(
        ["check".to_owned(), path.display().to_string()].into_iter(),
        &mut sources,
    );
    let text = outcome.render(&sources);
    assert_eq!(outcome.code, EXIT_SOURCE_REJECTED, "{text}");
    assert_eq!(text.matches("error[C008]").count(), 1, "{text}");
    assert!(text.contains("input.lang:5:"), "{text}");
    assert!(text.contains("refs.lang:1:"), "{text}");
    assert!(text.contains("&mut *p"), "{text}");
}

#[test]
fn only_effects_on_paths_to_the_saved_write_can_invalidate_it() {
    let valid = r#"
        struct S { value: u32; }
        fn number(n: u32) -> Result<u32, bool> {
            if (n == 0) { return Result::Err(false); }
            Result::Ok(n)
        }
        fn test(n: u32) -> Result<u32, bool> {
            let @s = S { value: 0 };
            s.value = number(n)?;
            s.value += if (n == 1) { drop s; return Result::Err(true); } else { number(2)? };
            Result::Ok(s.value)
        }
        fn main() -> void {
            let _ = test(0);
            let _ = test(1);
            let _ = test(2);
        }
    "#;
    let program = compile_source("return_in_assignment.lang", valid).unwrap();
    analyze_main(&program, &AnalysisLimits::default()).unwrap();

    let invalid = r#"
        fn shift(a: &mut Array<i64>) -> Result<i64, bool> { Result::Ok(remove(a, 0)) }
        fn test() -> Result<void, bool> {
            let @a: Array<i64> = [1, 2];
            a[0] = shift(&mut a)?;
            Result::Ok(())
        }
        fn main() -> void { let _ = test(); }
    "#;
    let errors = compile_source("invalid_try_assignment.lang", invalid).unwrap_err();
    assert!(errors.iter().any(|d| d.code.code() == "C009"));
}
