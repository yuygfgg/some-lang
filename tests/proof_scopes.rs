//! Independent and executable goals use the same machine, with different roots.

use std::fs;

#[path = "support/proofs.rs"]
mod proofs;
use proofs::{accept, cli, reject};

#[test]
fn a_reach_proof_evaluates_the_selected_cell_before_a_move() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let source = r#"
        fn sum(i: usize, j: usize) -> i64 {
            let a = [3, 7];
            let first = move a[i];
            let second = unsafe { assume_initialized(move a[j]) };
            first + second
        }
        fn main() -> void {
            let result = sum(0, 1);
            #done;
        }
        prove { reach main#done; }
    "#;
    fs::write(dir.join("main.lang"), source).unwrap();
    accept(cli(dir, &["proof", "init", "main.lang"]));
    accept(cli(dir, &["check", "main.lang"]));
    fs::write(
        dir.join("main.lang"),
        source.replace("sum(0, 1)", "sum(0, 0)"),
    )
    .unwrap();
    reject(cli(dir, &["check", "main.lang"]), "P002", "falseAssumption");
}

#[test]
fn a_reach_proof_checks_every_named_borrow_assumption() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let source = r#"
        fn adjust(a: &mut [i64], i: usize, j: usize, k: usize) -> void {
            let x = &a[i];
            let y = &a[j];
            let z = unsafe { assume_disjoint(x, y, &mut a[k]) };
            *z += *x + *y;
        }
        fn main() -> void {
            let @a = [1, 2, 3];
            adjust(&mut a[..], 0, 0, 1);
            #done;
        }
        prove { reach main#done; }
    "#;
    fs::write(dir.join("main.lang"), source).unwrap();
    accept(cli(dir, &["proof", "init", "main.lang"]));
    accept(cli(dir, &["check", "main.lang"]));
    // Only the second named reference conflicts with the write. The same
    // generated proof must fail when the claim no longer holds.
    fs::write(dir.join("main.lang"), source.replace("0, 0, 1", "0, 1, 1")).unwrap();
    reject(cli(dir, &["check", "main.lang"]), "P002", "falseAssumption");
}

#[test]
fn expansion_preserves_the_module_that_owns_a_precondition() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    fs::write(
        dir.join("some.toml"),
        r#"manifest_version = 1
[package]
name = "expansion"
kind = "project"
[project.entries]
app = "main.lang"
[proof.entries.app]
check = true
"#,
    )
    .unwrap();
    let source = r#"import /meta as m;
fn consume(ok: bool) -> void requires(ok) {}
fn main() -> void { consume(@(|input| m::replace(m::text("false"))) {}); }"#;
    fs::write(dir.join("main.lang"), source).unwrap();
    let entry = ["check", "--entry", "app"];
    reject(cli(dir, &entry), "P001", "proof init");
    accept(cli(dir, &["proof", "init", "main.lang"]));
    let proof = fs::read_to_string(dir.join("main.lean")).unwrap();
    assert!(proof.contains("-- main.lang:2:"), "{proof}");
    assert!(proof.contains("theorem consume.requires0_proof"), "{proof}");
    reject(cli(dir, &entry), "P002", "assertionFailed");
    reject(cli(dir, &["check", "main.lang"]), "P002", "assertionFailed");
    fs::write(dir.join("main.lang"), source.replace("false", "true")).unwrap();
    accept(cli(dir, &entry));
    accept(cli(dir, &["check", "main.lang"]));
}

#[test]
fn named_goals_share_one_effectful_assertion_and_its_source_location() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    // The header accepts false and changes it to true. Both a second
    // evaluation and omitting either write would change the result.
    let source = r#"fn check_effects(@p: bool) -> void
    requires({ p = !p; p })
{
    #step assert {
        p = !p;
        !p
    };
    #done assert !p;
}

prove check_effects {
    reach #step;
    holds #step;
    holds #done;
}

fn main() -> void { check_effects(false); }
prove {
    holds check_effects#step;
    reach check_effects#done;
}"#;
    fs::write(dir.join("main.lang"), source).unwrap();
    accept(cli(dir, &["proof", "init", "main.lang"]));
    let file = fs::read_to_string(dir.join("main.lean")).unwrap();
    let step = "-- main.lang:4:5\n-- #step assert {\n--         p = !p;\n--         !p\n--     }";
    assert_eq!(file.matches(step).count(), 3, "{file}");
    for text in [
        "-- main.lang:2:5\n-- requires({ p = !p; p })",
        "-- main.lang:8:5\n-- #done assert !p",
        "Runtime.ReachHoldsAt check_effects.independent check_effects.independent.body 1 (some [0])",
        "Runtime.AssertionHoldsAt check_effects.independent check_effects.independent.body 1",
        "check_effects.independent.assertion_done_proof",
        "check_effects.program.assertion_step_proof",
        "check_effects.program.reach_done_proof",
    ] {
        assert!(file.contains(text), "{file}");
    }
    accept(cli(dir, &["run", "main.lang", "--interpreter", "rust"]));
    #[cfg(feature = "native")]
    {
        // The program proves the precondition and #step. It only reaches
        // #done, whose independent proof starts from a different entry.
        for (flags, assumptions) in [(&[][..], 2), (&["-g"][..], 0)] {
            let mut args = vec!["build", "--emit-llvm", "-O0", "main.lang"];
            args.extend_from_slice(flags);
            accept(cli(dir, &args));
            let ir = fs::read_to_string(dir.join("main.ll")).unwrap();
            assert_eq!(
                ir.matches("call void @llvm.assume(i1 ").count(),
                assumptions
            );
            assert_eq!(
                ir.matches("proof assertion failed").count(),
                3 - assumptions
            );
            assert!(ir.contains("main.lang:8:5"));
        }
        accept(cli(dir, &["build", "-O2", "main.lang"]));
        accept(
            std::process::Command::new(dir.join("main"))
                .output()
                .unwrap(),
        );
    }
}

#[test]
fn a_library_entry_filters_inputs_but_must_check_the_calls_it_makes() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let source = r#"fn consume(x: i8) -> void requires(x > 0) {}

fn check(x: i8) -> void requires(x > 0) requires(x < 10) {
    #range assert x > 0 && x < 10;
    #before_call;
    consume(x);
}
prove check { holds #range; reach #before_call; }"#;
    fs::write(dir.join("lib.lang"), source).unwrap();
    accept(cli(dir, &["proof", "init", "lib.lang"]));
    let file = fs::read_to_string(dir.join("lib.lean")).unwrap();
    for text in [
        "check.independent.requires0_proof",
        "check.independent.requires1_proof",
        "check.independent.assertion_range_proof",
        "check.independent.reach_before_call_proof",
        "check.independent.call1.requires0_proof",
        "Runtime.ReachHoldsAt check.independent check.independent.body 3 (some [0, 1])",
    ] {
        assert!(file.contains(text), "{file}");
    }
    accept(cli(dir, &["check", "lib.lean"]));
    let listing = accept(cli(dir, &["proof", "list", "lib.lang"]));
    assert!(
        listing.contains("independent  check.independent"),
        "{listing}"
    );
    // A failure after the last local site is observable through the
    // callee's separate precondition, even without a main function.
    fs::write(
        dir.join("lib.lang"),
        source.replace("consume(x);", "consume(0);"),
    )
    .unwrap();
    reject(cli(dir, &["check", "lib.lean"]), "P002", "assertionFailed");
}

#[test]
fn a_real_caller_cannot_reject_an_input_or_specialize_an_independent_goal() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let source = r#"fn f(b: bool) -> void requires(b) {
    #accepted assert b;
    #done;
}
prove f { holds #accepted; reach #done; }
fn main() -> void { f(true); #called; }
prove { reach main#called; }"#;
    fs::write(dir.join("main.lang"), source).unwrap();
    accept(cli(dir, &["proof", "init", "main.lang"]));
    let file = fs::read_to_string(dir.join("main.lean")).unwrap();
    assert!(file.contains("theorem f.requires0_proof"));
    assert!(file.contains("theorem f.independent.requires0_proof"));
    accept(cli(dir, &["check", "main.lang"]));
    fs::write(dir.join("main.lang"), source.replace("f(true)", "f(false)")).unwrap();
    reject(cli(dir, &["check", "main.lang"]), "P002", "assertionFailed");
    fs::write(
        dir.join("main.lang"),
        source.replace("requires(b)", "requires(true)"),
    )
    .unwrap();
    reject(cli(dir, &["check", "main.lang"]), "P002", "assertionFailed");
}

#[test]
fn rejection_must_be_a_boolean_result_and_reach_needs_the_initial_activation() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let source = r#"fn walk(first: bool) -> void requires(true) {
    if (first) { walk(false); return; }
    #last;
}
prove walk { reach #last; }"#;
    fs::write(dir.join("walk.lang"), source).unwrap();
    accept(cli(dir, &["proof", "init", "walk.lang"]));
    reject(cli(dir, &["check", "walk.lean"]), "P002", "earlyReturn");
    fs::write(
        dir.join("walk.lang"),
        source.replace("requires(true)", "requires(abort())"),
    )
    .unwrap();
    reject(cli(dir, &["check", "walk.lean"]), "P002", "sourceAbort");
}

#[test]
fn another_task_can_abort_before_the_worker_runs() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let source = r#"fn worker() -> void { #ready; }
prove worker { reach #ready; }
fn stop() -> void { abort(); }
fn main() -> void {
    let a = spawn(|| worker());
    let b = spawn(|| stop());
    join(move a);
    join(move b);
}"#;
    fs::write(dir.join("main.lang"), source).unwrap();
    accept(cli(dir, &["proof", "init", "main.lang"]));
    accept(cli(dir, &["check", "main.lang"]));

    let program = format!("{source}\nprove {{ reach worker#ready; }}");
    fs::write(dir.join("main.lang"), program).unwrap();
    accept(cli(dir, &["proof", "add", "main.lang"]));
    reject(cli(dir, &["check", "main.lang"]), "P002", "sourceAbort");

    // Keep the generated global theorem name and substitute its type.
    // The audit must reject this even when the Lean declaration is valid.
    let file = fs::read_to_string(dir.join("main.lean")).unwrap();
    let wrong = file.replace(
        "worker.program.reach_ready := by\n  some_auto",
        "worker.independent.reach_ready := worker.independent.reach_ready_proof",
    );
    assert_ne!(file, wrong);
    fs::write(dir.join("main.lean"), wrong).unwrap();
    reject(
        cli(dir, &["check", "main.lang"]),
        "P002",
        "worker.program.reach_ready_proof has type",
    );
}

#[test]
fn each_root_uses_its_own_external_world() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let source = r#"import /os as os;
fn processors() -> void {
    let n = os::cpu_count();
    #positive assert n > 0;
}
fn plain() -> void { #ready; }
fn main() -> void { #ok assert true; }
prove processors { holds #positive; reach #positive; }
prove plain { reach #ready; }
prove { holds main#ok; }"#;
    fs::write(dir.join("main.lang"), source).unwrap();
    accept(cli(dir, &["proof", "init", "main.lang"]));
    let file = fs::read_to_string(dir.join("main.lean")).unwrap();
    for text in [
        "Runtime.AssertionHoldsAt main.program main.program.body 0",
        "Runtime.AssertionHoldsWith processors.independent",
        "Runtime.ReachHoldsWith processors.independent",
        "Runtime.ReachHoldsAt plain.independent",
        "trusted: SomeLang.FFI.OS.cpuCount",
    ] {
        assert!(file.contains(text), "{file}");
    }
    accept(cli(dir, &["check", "main.lang"]));
}

#[test]
fn independent_entries_accept_type_parameters_but_cannot_invent_handles() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let source = "fn f<T>(x: T) -> void { #ready; } prove f { reach #ready; }";
    fs::write(dir.join("lib.lang"), source).unwrap();
    let proof = accept(cli(dir, &["proof", "show", "lib.lang"]));
    assert!(proof.contains("all compatible instances"), "{proof}");
    assert!(
        proof.contains("Each input reference has separate backing storage."),
        "{proof}"
    );
    fs::write(
        dir.join("lib.lang"),
        "fn f(t: &Task<bool>) -> void { #ready; } prove f { reach #ready; }",
    )
    .unwrap();
    reject(
        cli(dir, &["proof", "show", "lib.lang"]),
        "P002",
        "cannot construct independent input '&Task<bool>'",
    );
}
