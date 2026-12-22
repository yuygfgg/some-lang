//! Independent and executable goals use the same machine, with different roots.

use std::fs;

#[path = "support/proofs.rs"]
mod proofs;
use proofs::{accept, cli, reject};

#[test]
fn a_library_entry_filters_inputs_but_must_check_the_calls_it_makes() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let source = r#"fn consume(x: i8) -> void requires(x > 0) {}

fn check(x: i8) -> void requires(x > 0) requires(x < 10) {
    local_assert(x > 0 && x < 10);
    local_reach();
    consume(x);
}"#;
    fs::write(dir.join("lib.lang"), source).unwrap();
    accept(cli(dir, &["proof", "init", "lib.lang"]));
    let file = fs::read_to_string(dir.join("lib.lean")).unwrap();
    for text in [
        "check.independent.requires0_proof",
        "check.independent.requires1_proof",
        "check.independent.assertion2_proof",
        "check.independent.reach3_proof",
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
    local_assert(b);
    local_reach();
}
fn main() -> void { f(true); proof_reach(); }"#;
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
    local_reach();
}"#;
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
    let source = r#"fn worker() -> void { local_reach(); }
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

    let program = source.replace("local_reach();", "local_reach(); proof_reach();");
    fs::write(dir.join("main.lang"), program).unwrap();
    accept(cli(dir, &["proof", "add", "main.lang"]));
    reject(cli(dir, &["check", "main.lang"]), "P002", "sourceAbort");

    // Keep the generated global theorem name and substitute its type.
    // The audit must reject this even when the Lean declaration is valid.
    let file = fs::read_to_string(dir.join("main.lean")).unwrap();
    let wrong = file.replace(
        "worker.reach1 := by\n  some_auto",
        "worker.independent.reach0 := worker.independent.reach0_proof",
    );
    assert_ne!(file, wrong);
    fs::write(dir.join("main.lean"), wrong).unwrap();
    reject(
        cli(dir, &["check", "main.lang"]),
        "P002",
        "worker.reach1_proof has type",
    );
}

#[test]
fn each_root_uses_its_own_external_world() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let source = r#"import /os as os;
fn processors() -> void {
    let n = os::cpu_count();
    local_assert(n > 0);
    local_reach();
}
fn plain() -> void { local_reach(); }
fn main() -> void { proof_assert(true); }"#;
    fs::write(dir.join("main.lang"), source).unwrap();
    accept(cli(dir, &["proof", "init", "main.lang"]));
    let file = fs::read_to_string(dir.join("main.lean")).unwrap();
    for text in [
        "Runtime.AssertionHoldsAt main main.body 0",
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
fn independent_entries_require_concrete_constructible_inputs() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    for (source, error) in [
        (
            "fn f<T>(x: T) -> void { local_reach(); }",
            "non-generic function",
        ),
        (
            "fn f(t: &Task<bool>) -> void { local_reach(); }",
            "cannot construct independent input '&Task<bool>'",
        ),
    ] {
        fs::write(dir.join("lib.lang"), source).unwrap();
        reject(cli(dir, &["proof", "show", "lib.lang"]), "P002", error);
    }
}
