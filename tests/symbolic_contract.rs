//! A scalar check depends on the values at the access. Unrelated operations
//! must not consume the ability to establish or refute the next relation.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection, checked, run};

fn rejects(source: &str, code: &str) {
    let errors = capability_rejection("conflict.lang", source);
    assert!(errors.iter().any(|d| d.code.code() == code), "{errors:?}");
}

#[test]
fn disjoint_cases_cover_the_domain_even_with_many_prior_outcomes() {
    // The 33 equalities produce 34 feasible paths. One path matches none.
    for count in [5, 33] {
        let cases: String = (0..count)
            .map(|i| format!("if (n == {i}) {{ x = {i}; }}\n"))
            .collect();
        // A borrow requires a resource history in addition to initialization.
        for result in ["x", "let r = &x; *r"] {
            let source = format!(
                "fn classify(n: usize) -> i64 {{
                     let @x: i64;
                     {cases}
                     if (n >= {count}) {{ x = {count}; }}
                     {result}
                 }}
                 fn main() -> void {{
                     if (classify(2) != 2 || classify({count}) != {count}) {{ abort(); }}
                 }}"
            );
            run("cases.lang", &source);
            rejects(&source.replace("n >=", "n >"), "C004");
        }
    }
}

#[test]
fn earlier_comparisons_do_not_pin_a_lender() {
    let prefix = "if (a == b) { let _ = a; }\n".repeat(7);
    let source = format!(
        "fn choose(a: i64, b: i64) -> void {{
             {prefix}
             let @x = 3;
             let r = &x;
             if (a < b) {{ x = 5; }}
             if (a >= b) {{ let _ = *r; }}
         }}
         fn main() -> void {{ choose(1, 2); choose(2, 2); }}"
    );
    run("last_use.lang", &source);
    rejects(&source.replace("a < b", "a <= b"), "C008");
}

#[test]
fn the_number_of_blocks_locals_or_operations_does_not_disable_analysis() {
    // Each prefix exceeds one former limit of 160 blocks, 1024 locals or
    // 4096 operations. The same comparison decides initialization in each body.
    for prefix in [
        "if (true) {}\n".repeat(81),
        "let _ = i + 0;\n".repeat(350),
        "let @t = 0;\n".to_owned() + &"drop t; t = 1;\n".repeat(840),
    ] {
        let source = format!(
            "fn choose(i: usize, j: usize) -> i64 {{
                 {prefix}
                 let @x: i64;
                 if (i < j) {{ x = 1; }}
                 if (i >= j) {{ x = 2; }}
                 x
             }}
             fn main() -> void {{ let _ = choose(0, 1); }}"
        );
        checked("large.lang", &source);
    }
}

#[test]
fn arithmetic_checks_do_not_compete_with_element_accesses() {
    for count in [127, 128] {
        let prefix = "let _ = i + 0;\n".repeat(count);
        let source = format!(
            "fn edit(a: &mut [i64], i: usize, j: usize) -> void {{
                 {prefix}
                 if (i == j) {{ return; }}
                 let x = &mut a[i];
                 let y = &mut a[j];
                 *x += *y;
             }}
             fn take(i: usize, j: usize) -> void {{
                 {prefix}
                 let a = [4, 3];
                 if (i < j) {{
                     let x = move a[i];
                     let y = move a[j];
                     if (x + y != 7) {{ abort(); }}
                 }}
             }}
             fn main() -> void {{
                 let @a = [1, 2];
                 edit(&mut a[..], 0, 1);
                 take(0, 1);
             }}"
        );
        run("elements.lang", &source);
    }
    let source = format!(
        "fn f(i: usize) -> void {{ {} }}
         fn main() -> void {{ f(0); }}",
        "let _ = i + 0;\n".repeat(129)
    );
    assert!(!checked("sums.lang", &source).report.analysis.may_abort);
}

#[test]
fn repeated_reads_keep_the_same_index_for_removal() {
    for count in [63, 64] {
        let reads = "let _ = a[k];\n".repeat(count);
        let source = format!(
            "fn take(k: usize) -> void {{
                 let @a: Array<i64> = [10, 20, 30];
                 if (k == 1) {{
                     {reads}
                     drop a[0];
                     let _ = remove(&mut a, k);
                 }}
             }}
             fn main() -> void {{ take(1); }}"
        );
        run("removal.lang", &source);
        rejects(&source.replace("k == 1", "k <= 1"), "C007");
    }
}

#[test]
fn earlier_shared_reads_cannot_hide_a_contradictory_claim() {
    for count in [31, 32] {
        let reads = "let _ = a[i];\n".repeat(count);
        let source = format!(
            "fn edit(a: &mut [i64], i: usize) -> void {{
                 let first = &a[i];
                 {reads}
                 let second = unsafe {{ assume_disjoint(first, &mut a[i]) }};
                 *second += *first;
             }}
             fn main() -> void {{ let @a = [1, 2]; edit(&mut a[..], 0); }}"
        );
        rejects(&source, "C018");
    }
}

#[test]
fn an_exclusive_borrow_only_invalidates_the_observed_value_at_that_point() {
    let source = "fn reset(n: &mut usize) -> void { *n = 1; }
        fn edit(a: &mut [i64], @i: usize, j: usize) -> void {
            if (i == j) { return; }
            let @other = i;
            reset(&mut other);
            let x = &mut a[i];
            let y = &mut a[j];
            *y += *x;
            reset(&mut i);
        }
        fn main() -> void { let @a = [1, 2]; edit(&mut a[..], 0, 1); }";
    run("later_write.lang", source);
    let changed = source.replace("reset(&mut other);", "reset(&mut i);");
    rejects(&changed, "C008");
    let saved = changed.replace("a[i]", "a[other]");
    run("saved_value.lang", &saved);
}

#[test]
fn a_call_result_has_its_own_identity_but_no_arithmetic_summary() {
    let source = "fn distinct(i: usize, j: usize) -> bool { i != j }
        fn classify(i: usize, j: usize) -> i64 {
            let b = distinct(i, j);
            let @x: i64;
            if (b) { x = 1; }
            if (!b) { x = 2; }
            x
        }
        fn main() -> void { let _ = classify(0, 1); }";
    run("same_value.lang", source);
    rejects(&source.replace("if (!b)", "if (!distinct(i, j))"), "C004");
    rejects(&source.replace("if (!b)", "if (i == j)"), "C004");
}

#[test]
fn a_stored_opaque_result_can_still_decide_both_branches() {
    for expr in [
        "i * j", "i % j", "i / j", "i << j", "i >> j", "i & j", "i ^ j", "i | j", "a[0]",
    ] {
        let source = format!(
            "fn classify(i: usize, j: usize) -> i64 {{
                let a: [usize; 1] = [i];
                let value = {expr};
                let @x: i64;
                if (value == 0) {{ x = 1; }}
                if (value != 0) {{ x = 2; }}
                x
            }}
            fn main() -> void {{ let _ = classify(3, 1); }}"
        );
        run("stored.lang", &source);
        rejects(&source.replace("if (value", &format!("if ({expr}")), "C004");
    }
}

#[test]
fn an_expression_selects_a_value_but_different_assignments_end_a_definition() {
    let source = "fn f(i: usize, j: usize) -> i64 {
        let value = if (i < j) { 1 } else { 2 };
        let @x: i64;
        if (value == 1) { x = 1; }
        if (i >= j) { x = 2; }
        x
    }
    fn main() -> void { let _ = f(1, 2); let _ = f(2, 1); }";
    run("selected.lang", source);
    let assigned = source.replace(
        "let value = if (i < j) { 1 } else { 2 };",
        "let @value = 2; if (i < j) { value = 1; }",
    );
    rejects(&assigned, "C004");
    run("joined.lang", &assigned.replace("i >= j", "value != 1"));
}

#[test]
fn a_continuing_path_obeys_each_intermediate_integer_check() {
    for expr in ["i + 1", "(i + 1) - 1", "i as i8"] {
        let source = format!(
            "fn f(i: u8) -> i64 {{
                let _ = {expr};
                let @x: i64;
                if (i < 255) {{ x = 1; }}
                x
            }}
            fn main() -> void {{ let _ = f(3); }}"
        );
        assert!(
            checked("intermediate.lang", &source)
                .report
                .analysis
                .may_abort
        );
        rejects(&source.replace("i < 255", "i < 127"), "C004");
    }
}

#[test]
fn linear_combinations_can_connect_independent_comparisons() {
    let source = "fn classify(a: i8, b: i8, c: i8, d: i8) -> i64 {
        let @x: i64;
        if (a < b) { x = 1; }
        if (c < d) { x = 2; }
        if (2 * (a as i64) + 3 * (c as i64) >= 2 * (b as i64) + 3 * (d as i64)) {
            x = 3;
        }
        x
    }
    fn main() -> void { let _ = classify(0, 0, 0, 0); }";
    run("linear.lang", source);
    rejects(&source.replace(">=", ">"), "C004");
}

#[test]
fn independent_scalar_assignments_share_one_resource_state() {
    // There are 2^24 possible combinations. Each read needs only its own
    // initialization condition, independent of the other 23 choices.
    let parameters: Vec<_> = (0..24).map(|i| format!("n{i}: usize")).collect();
    let mut body = String::new();
    for i in 0..parameters.len() {
        body.push_str(&format!(
            "let @x{i}: i64;
             if (n{i} == 0) {{ x{i} = 1; }}
             if (n{i} != 0) {{ x{i} = 2; }}
             let _ = x{i};\n"
        ));
    }
    let source = format!(
        "fn choose({}) -> void {{ {body} }}
         fn main() -> void {{ choose({}); }}",
        parameters.join(", "),
        vec!["1"; parameters.len()].join(", ")
    );
    let compiled = program::compile("independent.lang", &source);
    let limits = some_lang::analysis::AnalysisLimits {
        max_partition_entries: 1,
        ..Default::default()
    };
    some_lang::driver::analyze_main(&compiled, &limits).unwrap();
    rejects(&source.replace("n17 != 0", "n17 != 1"), "C004");
}

#[test]
fn independent_conditional_drops_do_not_exhaust_a_history_counter() {
    // Sixteen choices have 65,536 leaves and 65,535 earlier histories.
    // A caller with concrete arguments needs one partition.
    let flags: Vec<_> = (0..16).map(|i| format!("c{i}: bool")).collect();
    let mut body = String::new();
    for i in 0..flags.len() {
        body.push_str(&format!(
            "let item{i} = boxed({i}); if (c{i}) {{ drop item{i}; }}\n"
        ));
    }
    for i in 0..flags.len() {
        body.push_str(&format!("if (!c{i}) {{ drop item{i}; }}\n"));
    }
    let source = format!(
        "fn dispose({}) -> void {{ {body} }}
         fn main() -> void {{ dispose({}); }}",
        flags.join(", "),
        vec!["true"; flags.len()].join(", ")
    );
    run("histories.lang", &source);
}

#[test]
fn a_partition_limit_reports_incomplete_analysis_without_erasing_a_guard() {
    use some_lang::analysis::AnalysisLimits;
    use some_lang::diagnostic::{DiagnosticCode, ResourceLimitCode};
    use some_lang::driver::analyze_main;

    let source = "fn choose(n: usize) -> i64 {
        let @x: i64;
        if (n == 0) { x = 1; }
        if (n != 0) { x = 2; }
        let r = &x;
        *r
    }
    fn main() -> void { let _ = choose(0); }";
    let compiled = program::compile("partition.lang", source);
    let limits = AnalysisLimits {
        max_partition_entries: 1,
        ..Default::default()
    };
    let errors = analyze_main(&compiled, &limits).unwrap_err();
    assert_eq!(
        errors[0].code,
        DiagnosticCode::ResourceLimit(ResourceLimitCode::Partition)
    );
    analyze_main(&compiled, &AnalysisLimits::default()).unwrap();
}

#[test]
fn a_loop_keeps_established_initialization_but_cannot_fill_a_gap() {
    let source = "fn value(n: i64) -> i64 {
        let @x: i64;
        if (n < 0) { x = 1; }
        if (n >= 0) { x = 2; }
        let @i = 0;
        while (i < n) { let _ = x; i += 1; }
        x
    }
    fn main() -> void { let _ = value(0); let _ = value(1); }";
    run("initialized_before_loop.lang", source);
    rejects(&source.replace("n >= 0", "n > 0"), "C004");
}

#[test]
fn a_later_move_or_drop_prevents_a_stale_initialization_fact() {
    for (take, code) in [("drop x;", "C006"), ("let old = move x;", "C005")] {
        let source = format!(
            "fn f(n: i64) -> void {{
                let @x: i64;
                if (n < 0) {{ x = 1; }}
                if (n >= 0) {{ x = 2; }}
                {take}
                let _ = x;
            }}
            fn main() -> void {{ f(1); }}"
        );
        rejects(&source, code);
    }
}
