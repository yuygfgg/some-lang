//! Proof obligations must hold before either interpreter or the native backend runs.

use std::fs;
#[cfg(feature = "native")]
use std::process::Command;

#[path = "support/proofs.rs"]
mod proofs;
use proofs::{accept, cli, reject};

const SCALAR: &str = include_str!("../lean/Tests/assertions/scalar.lang");
const EFFECTS: &str = include_str!("../lean/Tests/assertions/effects.lang");
const EFFECTS_PROOF: &str = include_str!("../lean/Tests/assertions/effects.lean");

#[test]
fn every_backend_requires_a_proof_even_if_run_checks_are_off() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("main.lang"), SCALAR).unwrap();
    for args in [
        &["check", "main.lang"][..],
        &[
            "run",
            "--interpreter",
            "rust",
            "--no-run-checks",
            "main.lang",
        ],
        &[
            "run",
            "--interpreter",
            "lean",
            "--no-run-checks",
            "main.lang",
        ],
        &["build", "--emit-llvm", "-o", "rejected.ll", "main.lang"],
        &[
            "build",
            "-g",
            "--emit-llvm",
            "-o",
            "rejected.ll",
            "main.lang",
        ],
    ] {
        reject(
            cli(dir, args),
            "P001",
            "successor.program.assertion_larger_proof",
        );
    }
    assert!(!dir.join("rejected.ll").exists());
}

#[test]
fn only_a_complete_theorem_of_the_generated_proposition_is_accepted() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("main.lang"), SCALAR).unwrap();
    for (declaration, message) in [
        ("", "missing theorem successor.program.assertion_larger_proof"),
        (
            "theorem successor.program.assertion_larger_proof : True := by trivial",
            "successor.program.assertion_larger_proof has type",
        ),
        (
            "theorem successor.program.assertion_larger_proof : False → successor.program.assertion_larger := False.elim",
            "successor.program.assertion_larger_proof has type",
        ),
        (
            "axiom successor.program.assertion_larger_proof : successor.program.assertion_larger",
            "expected a theorem successor.program.assertion_larger_proof",
        ),
        (
            "theorem successor.program.assertion_larger_proof : successor.program.assertion_larger := by sorry",
            "nonstandard axioms [sorryAx]",
        ),
        (
            "axiom assumed : False\n\
             theorem successor.program.assertion_larger_proof : successor.program.assertion_larger := False.elim assumed",
            "nonstandard axioms [assumed]",
        ),
    ] {
        fs::write(
            dir.join("main.lean"),
            format!("import SomeLang\n{declaration}\n"),
        )
        .unwrap();
        reject(cli(dir, &["check", "main.lang"]), "P002", message);
    }
}

#[test]
fn an_imported_module_without_assertions_still_checks_its_proof_file() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("main.lang"),
        "import ./helper; fn main() -> void { touch(); }",
    )
    .unwrap();
    fs::write(dir.join("helper.lang"), "export fn touch() -> void {}").unwrap();
    fs::write(
        dir.join("helper.lean"),
        "import SomeLang\ntheorem unfinished : False := by sorry\n",
    )
    .unwrap();
    reject(
        cli(dir, &["check", "main.lang"]),
        "P002",
        "unfinished depends on nonstandard axioms",
    );
}

#[test]
fn only_calls_reachable_from_the_entry_contribute_visits() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("main.lean"),
        r#"import SomeLang
open SomeLang SomeLang.Proof
example : verify.program.assertion_ok = Runtime.AssertionHoldsAt verify.program verify.program.body 0 := rfl
example : verify.program.entry ≠ verify.program.body := by decide
theorem verify.program.assertion_ok_proof : verify.program.assertion_ok := by some_auto
"#,
    )
    .unwrap();

    // Acquiring a resource after the check must not change the proof entry.
    // Changing only the caller can break the proof.
    for suffix in ["", "let _ = atomic(false);"] {
        let source = format!(
            "fn verify(flag: bool) -> void {{ #ok assert flag; {suffix} }} prove {{ holds verify#ok; }}
             fn main() -> void {{ verify(true); if (false) {{ verify(false); }} }}"
        );
        fs::write(dir.join("main.lang"), &source).unwrap();
        accept(cli(dir, &["check", "main.lang"]));
        fs::write(
            dir.join("main.lang"),
            source.replace("if (false)", "if (true)"),
        )
        .unwrap();
        reject(cli(dir, &["check", "main.lang"]), "P002", "assertionFailed");
    }
}

#[test]
fn uncalled_closures_still_have_a_concrete_assertion_site() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("main.lean"),
        "import SomeLang\nopen SomeLang.Proof\n\
         theorem main.program.assertion_ok_proof : main.program.assertion_ok := by mir_assert\n",
    )
    .unwrap();
    for source in [
        "fn main() -> void { let _ = || with (x = 41) { #ok assert x == 42; }; } prove { holds main#ok; }",
        "fn main() -> void { let _ = || with (x = abort()) { #ok assert false; }; } prove { holds main#ok; }",
    ] {
        fs::write(dir.join("main.lang"), source).unwrap();
        accept(cli(dir, &["check", "main.lang"]));
    }

    // The same assertion fails as soon as the closure actually runs.
    fs::write(
        dir.join("main.lang"),
        "fn main() -> void { let f = || with (x = 41) { #ok assert x == 42; }; f(); } prove { holds main#ok; }",
    )
    .unwrap();
    reject(cli(dir, &["check", "main.lang"]), "P002", "assertionFailed");
}

#[test]
fn verified_assertions_preserve_side_effects_and_short_circuiting() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("main.lang"), EFFECTS).unwrap();
    fs::write(dir.join("main.lean"), EFFECTS_PROOF).unwrap();
    for backend in ["rust", "lean"] {
        accept(cli(
            dir,
            &[
                "run",
                "--interpreter",
                backend,
                "--no-run-checks",
                "main.lang",
            ],
        ));
    }
    #[cfg(feature = "native")]
    {
        accept(cli(dir, &["build", "--emit-llvm", "-O0", "main.lang"]));
        let ir = fs::read_to_string(dir.join("main.ll")).unwrap();
        assert_eq!(ir.matches("call void @llvm.assume(i1 ").count(), 2);
        assert!(!ir.contains("proof.fail"));
        for opt in ["-O0", "-O2"] {
            accept(cli(dir, &["build", opt, "main.lang"]));
            accept(Command::new(dir.join("main")).output().unwrap());
        }
    }

    // Changing the assertion must invalidate the existing proof.
    let changed = EFFECTS.replace("#once assert n == 1", "#once assert n == 2");
    assert_ne!(changed, EFFECTS);
    fs::write(dir.join("main.lang"), changed).unwrap();
    reject(
        cli(dir, &["check", "main.lang"]),
        "P002",
        "assertionFailed 1",
    );
}

#[test]
fn each_proof_sees_the_function_in_its_own_source_module() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("main.lang"),
        "import ./a as a; import ./b as b;
         fn twice(x: u8) -> i64 { 3 }
         fn main() -> void { if (a::twice(42) != 42 || !b::twice(true)) { abort(); } }",
    )
    .unwrap();
    for (file, ty) in [("a", "i64"), ("b", "bool")] {
        fs::write(
            dir.join(format!("{file}.lang")),
            format!("export fn twice(x: {ty}) -> {ty} {{ #ok assert x == x; x }} prove {{ holds twice#ok; }}"),
        )
        .unwrap();
    }
    let theorem = "import SomeLang\nopen SomeLang SomeLang.Proof\n\
                   theorem twice.program.assertion_ok_proof : twice.program.assertion_ok := by mir_assert\n";
    fs::write(
        dir.join("a.lean"),
        format!(
            "{theorem}\n\
            some_lang localTwice function \"twice\"\n\
            example (x : Int) (h : IntTy.i64.inRange x) :\n  \
              Returns localTwice [.int .i64 x] (.int .i64 x) := by mir_vcg\n"
        ),
    )
    .unwrap();
    fs::write(dir.join("b.lean"), theorem).unwrap();
    accept(cli(dir, &["check", "main.lang"]));

    // Both modules use the same name and site number. The selected entry
    // reaches the second module's check with true, then with false.
    fs::write(
        dir.join("b.lang"),
        "export fn twice(x: bool) -> bool { #ok assert x; x } prove { holds twice#ok; }",
    )
    .unwrap();
    accept(cli(dir, &["check", "main.lang"]));
    fs::write(
        dir.join("main.lang"),
        "import ./a as a; import ./b as b;
         fn main() -> void { let _ = a::twice(42); let _ = b::twice(false); }",
    )
    .unwrap();
    reject(cli(dir, &["check", "main.lang"]), "P002", "assertionFailed");
}

#[test]
fn a_library_checks_explicit_contracts_without_an_executable() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("lib.lang"),
        "export fn same(x: bool) -> bool { x }",
    )
    .unwrap();
    fs::write(
        dir.join("lib.lean"),
        r#"import SomeLang
open SomeLang SomeLang.Proof
some_lang same function "same"
theorem same_returns (x : Bool) : Returns same [.bool x] (.bool x) := by mir_vcg
"#,
    )
    .unwrap();
    accept(cli(dir, &["check", "lib.lean"]));
    fs::write(
        dir.join("lib.lang"),
        "export fn same(x: bool) -> bool { true }",
    )
    .unwrap();
    reject(cli(dir, &["check", "lib.lean"]), "P002", "unsolved goals");
}

#[test]
fn the_entry_checks_assertions_in_imported_libraries() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("helper.lang"),
        "export fn id(x: i64) -> i64 { #ok assert x == x; x } prove { holds id#ok; }",
    )
    .unwrap();
    fs::write(
        dir.join("lib.lang"),
        "import ./helper as helper;
         export fn id(x: i64) -> i64 { #ok assert x == x; helper::id(x) } prove { holds id#ok; }",
    )
    .unwrap();
    let proof = "import SomeLang\nopen SomeLang SomeLang.Proof\n\
                 example : id.program.assertion_ok = Runtime.AssertionHoldsAt id.program id.program.body 0 := rfl\n\
                 theorem id.program.assertion_ok_proof : id.program.assertion_ok := by mir_assert\n";
    fs::write(dir.join("helper.lean"), proof).unwrap();
    fs::write(dir.join("lib.lean"), "import SomeLang\n").unwrap();
    reject(
        cli(dir, &["check", "lib.lean"]),
        "P002",
        "whole-program proof needs an executable entry",
    );
    fs::write(
        dir.join("main.lang"),
        "import ./lib; fn main() -> void { let _ = id(0); }",
    )
    .unwrap();
    reject(
        cli(dir, &["check", "main.lang"]),
        "P002",
        "missing theorem id.program.assertion_ok_proof",
    );
    fs::write(dir.join("lib.lean"), proof).unwrap();
    accept(cli(dir, &["check", "main.lang"]));
    fs::write(
        dir.join("helper.lang"),
        "export fn id(x: i64) -> i64 { #ok assert x > 0; x } prove { holds id#ok; }",
    )
    .unwrap();
    reject(cli(dir, &["check", "main.lang"]), "P002", "assertionFailed");
}

#[test]
fn each_program_goal_needs_a_concrete_instance() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("helper.lean"),
        "import SomeLang\nopen SomeLang.Proof\n\
         theorem checked.program.assertion_ok_proof : checked.program.assertion_ok := by mir_assert\n",
    )
    .unwrap();
    fs::write(
        dir.join("main.lang"),
        "import ./helper; fn main() -> void {}",
    )
    .unwrap();
    for declaration in [
        "export fn checked(x: i64) -> i64 { #ok assert true; x } prove { holds checked#ok; }",
        "export fn checked<T>(x: T) -> T { #ok assert true; move x } prove { holds checked#ok; }",
    ] {
        fs::write(dir.join("helper.lang"), declaration).unwrap();
        reject(
            cli(dir, &["check", "helper.lean"]),
            "P002",
            "whole-program proof needs an executable entry",
        );
        reject(
            cli(dir, &["check", "main.lang"]),
            "P002",
            "no concrete call",
        );
    }
    fs::write(
        dir.join("main.lang"),
        "import ./helper; fn main() -> void { let _ = checked(42); }",
    )
    .unwrap();
    accept(cli(dir, &["check", "main.lang"]));
}

#[test]
fn interface_implementations_and_specialized_bodies_have_distinct_obligations() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("main.lang"),
        r#"
        interface<T> fn level(x: &T) -> i64 = .level;
        interface Measured = level;
        impl level(x: &i64) { #ok assert true; *x }
        impl level(x: &bool) { #ok assert true; 1 }
        prove { holds level#ok; }
        fn positive<T: Measured>(x: &T) -> i64 {
            let n = x.level();
            #ok assert n > 0;
            n
        }
        prove { holds positive#ok; }
        fn main() -> void {
            let n = 1;
            let flag = true;
            let _ = positive(&n);
            let _ = positive(&flag);
        }
        "#,
    )
    .unwrap();
    let mut proof = "import SomeLang\nopen SomeLang.Proof\n".to_owned();
    for name in [
        "level.program.instance0",
        "level.program.instance1",
        "positive.program.instance0",
    ] {
        proof.push_str(&format!(
            "theorem {name}.assertion_ok_proof : {name}.assertion_ok := by mir_assert\n"
        ));
    }
    fs::write(dir.join("main.lean"), &proof).unwrap();
    reject(
        cli(dir, &["check", "main.lang"]),
        "P002",
        "missing theorem positive.program.instance1.assertion_ok_proof",
    );
    proof.push_str(
        "theorem positive.program.instance1.assertion_ok_proof : positive.program.instance1.assertion_ok := by mir_assert\n",
    );
    fs::write(dir.join("main.lean"), proof).unwrap();
    accept(cli(dir, &["check", "main.lang"]));
    #[cfg(feature = "native")]
    {
        accept(cli(dir, &["build", "--emit-llvm", "-O0", "main.lang"]));
        let ir = fs::read_to_string(dir.join("main.ll")).unwrap();
        assert_eq!(ir.matches("call void @llvm.assume(i1 ").count(), 4);
        assert!(!ir.contains("proof.fail"));
    }
}

#[test]
fn anonymous_assertions_do_not_shadow_source_function_names() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("main.lang"),
        "fn closure0() -> void { #ok assert true; } prove { holds closure0#ok; }
         fn main() -> void { let f = || { #ok assert true; }; f(); closure0(); } prove { holds main#ok; }",
    )
    .unwrap();
    fs::write(
        dir.join("main.lean"),
        "import SomeLang\nopen SomeLang.Proof\n\
         theorem closure0.program.assertion_ok_proof : closure0.program.assertion_ok := by mir_assert\n\
         theorem main.program.assertion_ok_proof : main.program.assertion_ok := by mir_assert\n",
    )
    .unwrap();
    accept(cli(dir, &["check", "main.lang"]));
}

#[test]
fn anonymous_examples_and_definitions_cannot_hide_unfinished_proofs() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("main.lang"), "fn main() -> void {}").unwrap();
    for (claim, message) in [
        ("example : False := by sorry", "declaration uses"),
        (
            "def incomplete : False := by sorry",
            "unfinished declaration",
        ),
    ] {
        fs::write(
            dir.join("main.lean"),
            format!("import SomeLang\n{claim}\ntheorem lastStep : True := trivial\n"),
        )
        .unwrap();
        reject(cli(dir, &["check", "main.lang"]), "P002", message);
    }
}

#[test]
fn native_decisions_follow_the_host_policy_and_must_recompute() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let path = dir.join("main.lean");
    fs::write(dir.join("main.lang"), "fn main() -> void {}").unwrap();
    fs::write(
        &path,
        r#"import SomeLang
def total (n : Nat) := (List.range n).sum
theorem computed : total 5 = 10 := by native_decide
theorem again : total 3 = 3 := by decide +native
theorem dependency : total 5 = 10 := computed
#check_mir_proof dependency : total 5 = 10
"#,
    )
    .unwrap();
    let check = |policy: Option<&str>| {
        proofs::configured(dir, &["check", "main.lang"], |cmd| {
            cmd.env_remove("SOME_PROOF_NATIVE_DECIDE");
            if let Some(value) = policy {
                cmd.env("SOME_PROOF_NATIVE_DECIDE", value);
            }
        })
    };
    accept(check(None));
    accept(check(Some("1")));
    reject(check(Some("0")), "P002", "nonstandard axioms");
    reject(check(Some("invalid")), "P002", "SOME_PROOF_NATIVE_DECIDE");

    for (declaration, message) in [
        (
            "axiom fake._native.native_decide.ax_1 : False",
            "unexpected axiom",
        ),
        (
            "axiom fake._native.native_decide.ax_1 : decide (1 = 2) = true",
            "evaluated to false",
        ),
        (
            "axiom fake._native.bv_decide.ax_1 : decide (1 = 1) = true",
            "unexpected axiom",
        ),
        (
            "theorem oracle : True := Crush.crushSorry True",
            "Crush.crushSorry",
        ),
    ] {
        fs::write(&path, format!("import SomeLang\n{declaration}\n")).unwrap();
        reject(check(None), "P002", message);
    }
}

#[test]
fn strict_search_never_attempts_native_evaluation() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("main.lang"),
        "fn main() -> void { #ok assert true; } prove { holds main#ok; }",
    )
    .unwrap();
    fs::write(
        dir.join("main.lean"),
        r#"import SomeLang
some_lang assertions
set_option trace.some_auto true
set_option someLang.proof.smtBudgetMs 0
theorem main.program.assertion_ok_proof : main.program.assertion_ok := by some_auto
#print axioms main.program.assertion_ok_proof
example : True := by
  fail_if_success have : (List.range 3).sum = 0 := by some_auto
  trivial
"#,
    )
    .unwrap();
    let check = |policy: &str| {
        accept(proofs::configured(dir, &["check", "main.lean"], |cmd| {
            cmd.env("SOME_PROOF_NATIVE_DECIDE", policy);
        }))
    };
    let enabled = check("1");
    assert!(enabled.contains("_native.native_decide.ax"), "{enabled}");
    let strict = check("0");
    assert!(strict.contains("decide +kernel"), "{strict}");
    assert!(!strict.contains("native_decide"), "{strict}");
}

#[test]
fn certificates_replay_direct_and_transitive_native_premises() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("main.lang"),
        "fn main() -> void { #ok assert true; } prove { holds main#ok; }",
    )
    .unwrap();
    let source = r#"import SomeLang
some_lang assertions cached
open SomeLang
private theorem steps : (List.range 30).length = 30 := by native_decide
private theorem bound : (List.range 30).length = 30 := steps
theorem main.program.assertion_ok_proof : main.program.assertion_ok := by
  apply Runtime.AssertionHoldsAt.ofScan 30
  rw [← bound]
  native_decide
#check_mir_proof main.program.assertion_ok_proof : main.program.assertion_ok
#print axioms main.program.assertion_ok_proof
"#;
    fs::write(
        dir.join("main.lean"),
        format!("{source}\n-- {}\n", dir.display()),
    )
    .unwrap();
    let check = |policy: &str| {
        proofs::configured(dir, &["check", "main.lean"], |cmd| {
            cmd.env("SOME_PROOF_TRACE", "1")
                .env("SOME_PROOF_NATIVE_DECIDE", policy);
        })
    };
    for status in ["saved", "reused"] {
        let output = check("1");
        let log = String::from_utf8_lossy(&output.stderr).into_owned();
        let axioms = accept(output);
        assert!(log.contains(&format!("proof: {status} ")), "{log}");
        assert_eq!(
            axioms.matches("_native.native_decide.ax").count(),
            2,
            "{axioms}"
        );
    }
    reject(check("0"), "P002", "nonstandard axioms");
}

#[test]
fn a_closed_proof_reuses_its_program_but_never_hides_an_edit() {
    let first = tempfile::tempdir().unwrap();
    let second = tempfile::tempdir().unwrap();
    let source = "fn verify(n: i64) -> void { #ok assert n < 8; #positive assert n > 0; } prove { holds verify#ok; holds verify#positive; }
                  fn main() -> void { verify(7); }";
    fs::write(first.path().join("main.lang"), source).unwrap();
    accept(cli(first.path(), &["proof", "init", "main.lang"]));
    let generated = fs::read_to_string(first.path().join("main.lean")).unwrap();
    // A unique comment gives this run a cold, isolated key.
    let proof = format!("{generated}\n-- {}\n", first.path().display());
    let check_with_policy = |dir: &std::path::Path, policy: &str| {
        proofs::configured(dir, &["check", "main.lang"], |cmd| {
            cmd.env("SOME_PROOF_TRACE", "1")
                .env("SOME_PROOF_NATIVE_DECIDE", policy);
        })
    };
    let check = |dir: &std::path::Path| check_with_policy(dir, "1");
    fs::write(first.path().join("main.lean"), &proof).unwrap();
    let cold = check(first.path());
    let log = String::from_utf8_lossy(&cold.stderr).into_owned();
    accept(cold);
    assert!(log.contains("proof: saved "), "{log}");

    let dir = second.path();
    let code = dir.join("main.lang");
    let companion = dir.join("main.lean");
    fs::write(&code, format!("// New location\n{source}")).unwrap();
    fs::write(&companion, &proof).unwrap();
    let mirror = dir.join(".some-build/lean/main.olean");
    fs::create_dir_all(mirror.parent().unwrap()).unwrap();
    fs::write(&mirror, b"invalid editor data").unwrap();
    // Inspection can import a checked proof without publishing editor data.
    let listed = proofs::configured(dir, &["proof", "list", "main.lang"], |cmd| {
        cmd.env("SOME_PROOF_TRACE", "1")
            .env("SOME_PROOF_NATIVE_DECIDE", "1");
    });
    let log = String::from_utf8_lossy(&listed.stderr).into_owned();
    assert!(accept(listed).contains("declared  verify.program.assertion_ok_proof"));
    assert!(log.contains("proof: reused "), "{log}");
    assert_eq!(fs::read(&mirror).unwrap(), b"invalid editor data");

    let warm = check(dir);
    let log = String::from_utf8_lossy(&warm.stderr).into_owned();
    accept(warm);
    assert!(log.contains("proof: reused "), "{log}");
    assert_ne!(fs::read(mirror).unwrap(), b"invalid editor data");

    // A stricter policy gets its own certificate for the same text and MIR.
    let strict = check_with_policy(dir, "0");
    let log = String::from_utf8_lossy(&strict.stderr).into_owned();
    accept(strict);
    assert!(log.contains("proof: saved "), "{log}");
    assert!(!log.contains("proof: reused "), "{log}");

    // The existing label now belongs to another execution.
    fs::write(&code, source.replace("verify(7)", "verify(8)")).unwrap();
    reject(check(dir), "P002", "assertionFailed");
    fs::write(&code, source).unwrap();

    // A custom command needs its normal elaboration, even when it succeeds.
    fs::write(&companion, format!("{proof}\n#guard true\n")).unwrap();
    let custom = check(dir);
    let log = String::from_utf8_lossy(&custom.stderr).into_owned();
    accept(custom);
    assert!(
        !log.contains("proof: saved ") && !log.contains("proof: reused "),
        "{log}"
    );
    fs::write(
        &companion,
        format!("{proof}\nrun_cmd throwError \"changed proof\"\n"),
    )
    .unwrap();
    reject(check(dir), "P002", "changed proof");
    fs::write(&companion, proof.replace("some_auto", "some_auto fuel 0")).unwrap();
    reject(check(dir), "P002", "step bound");
}

#[test]
fn cached_handwritten_proofs_keep_the_rest_of_the_file_live() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let code = dir.join("main.lang");
    let companion = dir.join("main.lean");
    fs::write(
        &code,
        "fn main() -> void { #ok assert true; } prove { holds main#ok; }",
    )
    .unwrap();
    let proof = r#"import SomeLang
some_lang assertions cached
open SomeLang SomeLang.Proof

private theorem helper : True := trivial

set_option maxHeartbeats 1800000 in
theorem main.program.assertion_ok_proof : main.program.assertion_ok := by
  run_tac IO.FS.withFile "body" .append fun h => h.putStrLn "checked"
  have h := helper
  some_auto

some_lang entryBody function "main"
theorem independent : True := helper
run_cmd IO.FS.withFile "commands" .append fun h => h.putStrLn "executed"
"#;
    fs::write(&companion, format!("{proof}\n-- {}\n", dir.display())).unwrap();
    let check = || {
        proofs::configured(dir, &["check", "main.lang"], |cmd| {
            cmd.env("SOME_PROOF_TRACE", "1");
        })
    };
    for status in ["saved", "reused"] {
        let output = check();
        let log = String::from_utf8_lossy(&output.stderr).into_owned();
        accept(output);
        assert!(log.contains(&format!("proof: {status} ")), "{log}");
    }
    let listed = accept(cli(dir, &["proof", "list", "main.lang"]));
    assert!(listed.contains("declared  main.program.assertion_ok_proof"));
    accept(cli(dir, &["proof", "add", "main.lang"]));
    assert_eq!(fs::read_to_string(dir.join("body")).unwrap(), "checked\n");
    assert_eq!(
        fs::read_to_string(dir.join("commands")).unwrap(),
        "executed\n".repeat(4)
    );

    fs::write(
        &code,
        "fn main() -> void { #ok assert false; } prove { holds main#ok; }",
    )
    .unwrap();
    reject(check(), "P002", "assertionFailed");
    fs::write(
        &code,
        "fn main() -> void { #ok assert true; } prove { holds main#ok; }",
    )
    .unwrap();
    fs::write(
        &companion,
        proof.replace("  some_auto", "  fail \"edited proof\""),
    )
    .unwrap();
    reject(check(), "P002", "edited proof");
}
