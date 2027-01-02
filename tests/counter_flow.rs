//! Finite counters can distinguish a one-time access or a final resume.

#[path = "support/program.rs"]
pub mod program;
use program::{capability_rejection, checked, run};

fn rejects(source: &str, code: &str) {
    let errors = capability_rejection("counter.lang", source);
    assert!(errors.iter().any(|d| d.code.code() == code), "{errors:?}");
}

#[test]
fn an_unrelated_inner_loop_preserves_one_time_field_and_element_accesses() {
    for (setup, access, steps, code) in [
        ("let r = R { a: 1, b: 2 };", "let _ = move r.a;", 11, "C005"),
        (
            "let @r = [0, 1]; r[0] = 5;",
            "let _ = r[0]; drop r[0];",
            10,
            "C007",
        ),
    ] {
        // The old limit rejected the field move after one extra statement
        // and the array read after two.
        for padding in 0..=2 {
            let extra = "let _ = 0; ".repeat(padding);
            let source = format!(
                "struct R {{ a: i64; b: i64; }}
                 fn main() -> void {{
                     {setup}
                     let @i: usize = 0;
                     while (i < 127) {{
                         if (i == 0) {{ {access} }}
                         let @j: usize = 0;
                         while (j < {steps}) {{ {extra}j += 1; }}
                         i += 1;
                     }}
                     drop r;
                 }}"
            );
            checked("one_time.lang", &source);
            rejects(&source.replace("i == 0", "i < 2"), code);
        }
    }
}

#[test]
fn only_reachable_visits_can_find_a_vacant_member() {
    for (setup, action, code) in [
        ("let r = R { a: 1 };", "let _ = move r.a;", "C005"),
        (
            "let @r = [1, 2]; r[0] = 5;",
            "let _ = r[0]; drop r[0];",
            "C007",
        ),
    ] {
        let source = format!(
            "struct R {{ a: i64; }}
             fn main() -> void {{
                 {setup}
                 let @i: usize = 0;
                 while (i < 6) {{
                     if (i == 3 || i == 1) {{ {action} }}
                     i += 2;
                 }}
                 drop r;
             }}"
        );
        run("even_counter.lang", &source);
        rejects(&source.replace("i += 2", "i += 1"), code);
    }
}

#[test]
fn later_literals_and_borrows_do_not_change_a_counter_comparison() {
    for tail in ["", "let _ = 3;", "let _ = &i;", "let _ = &mut i;"] {
        let source = format!(
            "struct R {{ a: i64; b: i64; }}
             fn go(n: usize) -> void {{
                 let r = R {{ a: 1, b: 2 }};
                 let @i: usize = 0;
                 while (i < n) {{
                     if (i == 2 + 1) {{ let _ = move r.a; }}
                     i += 1;
                 }}
                 {tail}
                 drop r;
             }}
             fn main() -> void {{ go(7); }}"
        );
        run("counter_scope.lang", &source);
    }
}

#[test]
fn an_exclusive_call_can_reset_the_counter_before_the_next_iteration() {
    let source = "struct R { a: i64; }
        fn reset(p: &mut usize) -> void { *p = 0; }
        fn main() -> void {
            let r = R { a: 1 };
            let @i: usize = 0;
            let @j: usize = 0;
            while (j < 2) {
                if (i == 0) { let _ = move r.a; }
                i += 1;
                reset(&mut i);
                j += 1;
            }
        }";
    rejects(source, "C005");
    run(
        "stable.lang",
        &source.replace("reset(&mut i);", "let _ = &i;"),
    );
}

#[test]
fn nested_zero_tests_need_no_bound_on_the_iteration_count() {
    let source = "struct R { a: i64; }
        fn f(n: usize) -> void {
            let r = R { a: 4 };
            let @i: usize = 0;
            while (i < n) {
                let @j: usize = 0;
                while (j < n) {
                    let @k: usize = 0;
                    while (k < n) {
                        if (i == 0 && j == 0 && k == 0) { let _ = move r.a; }
                        k += 1;
                    }
                    j += 1;
                }
                i += 1;
            }
        }
        fn main() -> void { f(2); }";
    run("once.lang", source);
    rejects(&source.replace("k == 0", "k < 2"), "C005");
}

#[test]
fn temporary_tuples_and_intact_arrays_do_not_require_counter_states() {
    run(
        "unchanged.lang",
        "fn f(n: usize) -> i64 {
            let xs = [0, 1];
            let @i: usize = 0;
            while (i < n) {
                let @j: usize = 0;
                while (j < n) {
                    let @k: usize = 0;
                    while (k < n) {
                        let (x, y) = (i, k);
                        let _ = x + y;
                        k += 1;
                    }
                    j += 1;
                }
                i += 1;
            }
            xs[1]
        }
        fn main() -> void { let _ = f(1); }",
    );
}

#[test]
fn the_resume_after_the_last_yield_releases_the_input() {
    let resume = "{ let x = next(&mut g); drop x; }";
    for (count, work) in [
        (3, "let @j: usize = 0; while (j < 70) { j += 1; }"),
        (
            3,
            "let @j: usize = 0; while (j < 70) { let _ = 0; j += 1; }",
        ),
        (32, ""),
        (33, ""),
    ] {
        let source = format!(
            "gen each(xs: &mut [i64; 3]) -> i64 {{
                 let @i: usize = 0;
                 while (i < {count}) {{
                     yield (*xs)[0];
                     {work}
                     i += 1;
                 }}
             }}
             fn main() -> void {{
                 let @xs: [i64; 3] = [1, 2, 3];
                 let @g = each(&mut xs);
                 {}
                 let _ = xs[0];
                 drop g;
             }}",
            resume.repeat(count + 1)
        );
        run("completed.lang", &source);
        rejects(&source.replacen(resume, "", 1), "C008");
    }
}
