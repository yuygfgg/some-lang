//! Positive and negative controls for path-sensitive ownership.

#[path = "support/program.rs"]
pub mod program;
use program::{capability_rejection, run};

fn check_both(test: &str, expected: &[u8]) {
    let source = format!(
        "import /fmt/raw as out;
         fn f(i: i64, j: i64) -> void {{ {test} }}
         fn main() -> void {{ f(-1, 0); f(0, 0); f(2, 1); }}"
    );
    assert_eq!(run("paths.lang", &source), expected);
}

#[test]
fn complementary_tests_initialize_a_binding_on_every_path() {
    check_both(
        "let @x: i64;
         if (i < j) { x = 3; }
         if (j <= i) { x = 5; }
         out::write_i64(x);",
        b"355",
    );
    check_both(
        "let @x: Box<i64>;
         if (i + 2 <= j) { x = boxed(1); }
         if (i > j - 2) { x = boxed(2); }
         out::write_i64(unbox(move x));",
        b"222",
    );
    check_both(
        "let @x: i64;
         let first = i < j;
         if (first) { x = 1; }
         if (!first) { x = 2; }
         out::write_i64(x);",
        b"122",
    );
}

#[test]
fn a_sequence_of_guards_can_cover_a_domain_only_in_combination() {
    let source = "fn classify(i: usize) -> i64 {
         let @x: i64;
         if (i == 0) { x = 1; }
         if (i == 1) { x = 2; }
         if (i == 2) { x = 3; }
         if (i == 3) { x = 4; }
         if (i >= 4) { x = 5; }
         x
     }
     fn main() -> void {
         if (classify(0) != 1 || classify(3) != 4 || classify(4) != 5) { abort(); }
     }";
    assert_eq!(run("domain.lang", source), b"");
    let hint = counterexample(&source.replace("i >= 4", "i > 4"));
    assert!(hint.contains("i = 4"), "{hint}");
}

#[test]
fn short_circuit_bounds_leave_room_for_later_joint_guards() {
    let source = "fn classify(i: usize, j: usize) -> i64 {
         if (i >= 4 || j >= 4) { return 0; }
         let @x: i64;
         if (j == 0) { x = 1; }
         if (j > 1) { x = 2; }
         if (i < j) { x = 3; }
         if (i > j) { x = 4; }
         if (i + j < 3) { x = 5; }
         x
     }
     fn main() -> void { let _ = classify(1, 1); }";
    assert_eq!(run("short_circuit_bounds.lang", source), b"");
    let hint = counterexample(&source.replace("i + j < 3", "i + j < 2"));
    assert!(hint.contains("i = 1") && hint.contains("j = 1"), "{hint}");
}

#[test]
fn all_sum_outcomes_cover_initialization_after_independent_assignments() {
    let source = "fn classify(i: usize, j: usize) -> i64 {
         if (i >= 4 || j >= 4) { return 0; }
         let @x: i64;
         if (i >= 3) { x = 1; }
         if (j > 1) { x = 2; }
         if (i + j < 3) { x = 3; }
         if (i + j > 3) { x = 4; }
         if (i + j == 3) { x = 5; }
         x
     }
     fn main() -> void { let _ = classify(2, 1); }";
    assert_eq!(run("sum_outcomes.lang", source), b"");
    let hint = counterexample(&source.replace("i + j == 3", "i + j == 4"));
    assert!(hint.contains("i = 2") && hint.contains("j = 1"), "{hint}");
}

#[test]
fn a_guard_can_depend_on_an_ordering_across_several_inputs() {
    let source = "fn f(a: i64, b: i64, c: i64, d: i64) -> i64 {
         let @x: i64;
         if (a < b) { x = 1; }
         if (b < c) { x = 2; }
         if (c < d) { x = 3; }
         if (d <= a) { x = 4; }
         x
     }
     fn main() -> void { let _ = f(2, 2, 2, 2); }";
    assert_eq!(run("ordered_domain.lang", source), b"");
    capability_rejection("missing_equality.lang", &source.replace("d <= a", "d < a"));
    capability_rejection(
        "skipped_guard.lang",
        &source.replace("if (b < c)", "if (a != b && b < c)"),
    );
}

#[test]
fn branch_outcomes_follow_calls_and_surviving_loans() {
    check_both(
        "let @x = 1;
         let @y = 2;
         let r = if (i < j) { &x } else { &y };
         out::write_i64(0);
         if (i >= j) { x += 1; } else { y += 1; }
         out::write_i64(*r);",
        b"010202",
    );
    check_both(
        "let owner = boxed(7);
         if (i <= j) { drop owner; }
         if (i > j) { out::write_i64(unbox(move owner)); }",
        b"7",
    );
}

#[test]
fn infeasible_paths_do_not_access_vacant_storage() {
    check_both(
        "let @x: i64;
         if (i < j) { if (j + 1 <= i) { out::write_i64(x); } }
         if (i != i) { out::write_i64(x); }
         out::write_i64(3);",
        b"333",
    );
    check_both(
        "let @x: i64;
         if (i >= j) { return; }
         if (i + 1 > j) { out::write_i64(x); }
         out::write_i64(1);",
        b"1",
    );
}

#[test]
fn equality_can_select_a_different_element_at_each_use() {
    let source = "
        import /fmt/raw as out;
        fn choose(@i: usize) -> void {
            let @a: Array<i64> = [3, 4];
            if (i == 0) {
                let x = move a[i];
                i += 1;
                let y = move a[i];
                out::write_i64(x + y);
            }
        }
        fn main() -> void { choose(0); choose(1); }";
    assert_eq!(run("selected_index.lang", source), b"7");
    capability_rejection("same_index.lang", &source.replace("i += 1;", "i = 0;"));
}

#[test]
fn a_callback_can_refine_an_index_after_an_unknown_foreign_input() {
    let source = r#"
        extern "C" fn visit(@callback: fn(usize) -> void) -> void model {
            callback(model_unknown::<usize>());
        }
        fn main() -> void {
            unsafe {
                visit(|i: usize| {
                    let @items: Array<i64> = [10, 20];
                    drop items[0];
                    if (i == 1) { let _ = remove(&mut items, i); }
                });
            }
        }
    "#;
    program::checked("callback_index.lang", source);
    capability_rejection("callback_hole.lang", &source.replace("i == 1", "i == 0"));
}

#[test]
fn arbitrary_and_redefined_values_never_prove_a_guard() {
    for test in [
        "if (i < j) { x = 1; } if (i > j) { x = 2; }",
        "if (i < j) { x = 1; } i = j - 1; if (i >= j) { x = 2; }",
        "if (i < j) { x = 1; } set(&mut i); if (i >= j) { x = 2; }",
        "if (i < j) { x = 1; } if (i >= j) { i = -1; } if (i >= j) { x = 2; }",
        "if (i < j) { x = 1; } if (i >= j && i != 0) { x = 2; }",
        "if (test(1)) { x = 1; } if (!test(0)) { x = 2; }",
    ] {
        let source = format!(
            "fn set(x: &mut i64) -> void {{ *x = -1; }}
             fn test(i: i64) -> bool {{ i == 0 }}
             fn f(@i: i64, j: i64) -> void {{ let @x: i64; {test} let _ = x; }}
             fn main() -> void {{ f(0, 0); }}"
        );
        capability_rejection("missing_path.lang", &source);
    }
}

#[test]
fn later_loop_iterations_do_not_inherit_previous_guards() {
    capability_rejection(
        "loop.lang",
        "fn main() -> void {
             let @i = 0;
             let x = boxed(1);
             while (i < 2) {
                 if (i == 0) { drop x; }
                 if (i != 0) { let _ = *x; }
                 i += 1;
             }
         }",
    );
}

#[test]
fn known_integer_domains_respect_signedness_and_full_width() {
    let source = "
        import /fmt/raw as out;
        fn f(n: u64, b: i8) -> void {
            let @x: i64;
            if (n < 0) { out::write_i64(x); }
            if (b < -127) { out::write_i64(3); }
            if (n >= 18446744073709551615) { out::write_i64(4); }
        }
        fn main() -> void { f(18446744073709551615, -128); }";
    assert_eq!(run("integer_domain.lang", source), b"34");
    capability_rejection("signed.lang", &source.replace("n < 0", "b < 0"));
    capability_rejection(
        "unsigned.lang",
        &source.replace("n < 0", "n > 9223372036854775807"),
    );
}

fn counterexample(source: &str) -> String {
    capability_rejection("counterexample.lang", source)
        .into_iter()
        .flat_map(|d| d.notes)
        .find(|note| note.contains("possible counterexample"))
        .unwrap_or_else(|| panic!("missing witness for {source}"))
}

#[test]
fn a_counterexample_selects_the_path_that_did_not_initialize_the_value() {
    let hint = counterexample(
        "fn f(n: i64, unused: i64) -> void {
             let @x: i64;
             if (n < 17) { x = 1; }
             if (n > 17) { x = 2; }
             let _ = x;
         }
         fn main() -> void { f(17, 5); }",
    );
    assert!(
        hint.contains("n = 17") && !hint.contains("unused"),
        "{hint}"
    );
}

#[test]
fn a_counterexample_reaches_both_the_borrow_and_the_conflict() {
    let hint = counterexample(
        "fn f(c: bool) -> void {
             let @x = 1;
             let y = 2;
             let r = if (c) { &y } else { &x };
             x += 1;
             let _ = *r;
         }
         fn main() -> void { f(false); }",
    );
    assert!(hint.contains("c = false"), "{hint}");
}

#[test]
fn a_borrow_counterexample_reaches_the_later_use_on_the_same_path() {
    let source = "fn f(i: usize, j: usize) -> void {
        let @x = 1;
        let r = &x;
        if (i == j) { x = 2; }
        if (i == 19) { let _ = *r; }
    }
    fn main() -> void { f(19, 19); }";
    for access in ["x = 2;", "drop x;"] {
        let source = source.replace("x = 2;", access);
        for (holder, use_site) in [("&x", "let _ = *r;"), ("Option::Some(&x)", "drop r;")] {
            let hint = counterexample(
                &source
                    .replace("&x", holder)
                    .replace("let _ = *r;", use_site),
            );
            assert!(hint.contains("i = 19") && hint.contains("j = 19"), "{hint}");
        }
    }
}

#[test]
fn a_counterexample_requires_the_earlier_move_or_drop() {
    for consume in ["let y = move x; drop y;", "drop x;"] {
        let hint = counterexample(&format!(
            "fn f(n: i64) -> void {{
                 let x = boxed(2);
                 if (n > 5) {{ {consume} }}
                 if (n < 7) {{ let _ = *x; }}
             }}
             fn main() -> void {{ f(6); }}"
        ));
        assert!(hint.contains("n = 6"), "{hint}");
    }
}

#[test]
fn a_counterexample_distinguishes_integer_inputs_from_known_boolean_arguments() {
    let source = "fn classify(n: i64) -> i64 {
        let @value: i64;
        if (n < 0) { value = 1; }
        if (n > 0) { value = 2; }
        value
    } fn main() -> void { let _ = classify(1); }";
    assert!(counterexample(source).contains("n = 0"));
    let known = "fn report(ready: bool) -> i64 {
        let @value: i64;
        if (ready) { value = 1; }
        value
    } fn main() -> void { let _ = report(true); }";
    program::checked("known_parameter.lang", known);
    assert!(counterexample(&known.replace("true", "false")).contains("ready = false"));
}

#[test]
fn a_counterexample_for_overlapping_indices_reports_equal_indices() {
    let hint = counterexample(
        "fn f(i: usize, j: usize) -> void {
             let @a: [i64; 4] = [1, 2, 3, 4];
             if (i >= 3 && j < 4) {
                 let x = &mut a[i];
                 let y = &mut a[j];
                 *x += *y;
             }
         }
         fn main() -> void { f(3, 3); }",
    );
    assert!(hint.contains("i = 3") && hint.contains("j = 3"), "{hint}");
    let hint = counterexample(
        "fn f(i: usize, j: usize) -> void {
             let a: [i64; 4] = [1, 2, 3, 4];
             if (i >= 3 && j < 4) { drop a[i]; let _ = a[j]; }
         }
         fn main() -> void { f(3, 3); }",
    );
    assert!(hint.contains("i = 3") && hint.contains("j = 3"), "{hint}");
}

#[test]
fn complementary_short_circuit_conditions_cover_both_operands() {
    let source = "
        import /fmt/raw as out;
        fn f(i: i64, j: i64) -> void {
            let @x: i64;
            if (i > 0 && j < 2) { x = 1; }
            if (i <= 0 || j >= 2) { x = 2; }
            out::write_i64(x);
        }
        fn main() -> void { f(1, 0); f(0, 0); f(1, 2); }";
    assert_eq!(run("short_circuit.lang", source), b"122");
    let hint = counterexample(&source.replace("j >= 2", "j > 2"));
    assert!(hint.contains("j = 2"), "{hint}");
}

#[test]
fn complementary_calls_discharge_one_task_obligation() {
    let source = "
        fn f(i: i64) -> void {
            let h = spawn(|| { 5 });
            if (i > 0) { let _ = join(move h); }
            if (i <= 0) { let _ = join(move h); }
        }
        fn main() -> void { f(2); f(0); }";
    program::checked("joined.lang", source);
    let hint = counterexample(&source.replace("i <= 0", "i < 0"));
    assert!(hint.contains("i = 0"), "{hint}");
    capability_rejection("twice.lang", &source.replace("i > 0", "i >= 0"));
}

#[test]
fn relational_integer_proofs_distinguish_safe_sums_from_overflow() {
    for (limit, abort) in [("127", false), ("128", true)] {
        let source = format!(
            "fn f(a: i8, b: i8) -> i8 {{
               if (a >= 0 && b >= 0 && (a as i64) + (b as i64) <= {limit}) {{ a + b }} else {{ 0 }}
             }}
             fn main() -> void {{ let v = f(64, 64); }}"
        );
        let checked = program::checked("sum.lang", &source);
        assert_eq!(checked.report.analysis.may_abort, abort, "{source}");
    }
}

#[test]
fn the_last_guard_does_not_merge_a_live_loan_with_a_dropped_lender() {
    let source = "
        fn test(n: i64) -> void {
            let @x = 1;
            let @r: &mut i64;
            if (n > 0) { r = &mut x; }
            if (n <= 0) { drop x; }
            drop r;
        }
        fn main() -> void { test(1); test(0); }";
    assert_eq!(run("conditional_release.lang", source), b"");
    capability_rejection("overlap.lang", &source.replace("n <= 0", "n <= 1"));
    capability_rejection(
        "invalid_restore.lang",
        &source.replace("r = &mut x;", "r = &mut x; drop *r;"),
    );
}
