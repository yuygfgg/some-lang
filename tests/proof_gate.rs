//! Proof obligations must hold before either interpreter or the native backend runs.

use std::fs;
use std::path::Path;
use std::process::{Command, Output};
use std::sync::Mutex;

const SCALAR: &str = include_str!("../lean/Tests/assertions/scalar.lang");
const EFFECTS: &str = include_str!("../lean/Tests/assertions/effects.lang");
const EFFECTS_PROOF: &str = include_str!("../lean/Tests/assertions/effects.lean");

fn cli(dir: &Path, args: &[&str]) -> Output {
    // Each process loads its own copy of the Lean modules. Limit peak memory.
    static LOCK: Mutex<()> = Mutex::new(());
    let _guard = LOCK.lock().unwrap();
    Command::new(env!("CARGO_BIN_EXE_some-lang"))
        .current_dir(dir)
        .env_remove("SOME_LANG_TARGET")
        .env("LEAN_NUM_THREADS", "1")
        .args(args)
        .output()
        .unwrap()
}

fn reject(output: Output, code: &str, message: &str) {
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{stderr}");
    assert!(stderr.contains(&format!("error[{code}]")), "{stderr}");
    assert!(stderr.contains(message), "{stderr}");
}

fn accept(output: Output) {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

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
    ] {
        reject(cli(dir, args), "P001", "successor.assertion0_proof");
    }
    assert!(!dir.join("rejected.ll").exists());
}

#[test]
fn only_a_complete_theorem_of_the_generated_proposition_is_accepted() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("main.lang"), SCALAR).unwrap();
    for (declaration, message) in [
        ("", "missing theorem successor.assertion0_proof"),
        (
            "theorem successor.assertion0_proof : True := by trivial",
            "successor.assertion0_proof has type",
        ),
        (
            "theorem successor.assertion0_proof : False → successor.assertion0 := False.elim",
            "successor.assertion0_proof has type",
        ),
        (
            "axiom successor.assertion0_proof : successor.assertion0",
            "expected a theorem successor.assertion0_proof",
        ),
        (
            "theorem successor.assertion0_proof : successor.assertion0 := by sorry",
            "nonstandard axioms [sorryAx]",
        ),
        (
            "axiom assumed : False\n\
             theorem successor.assertion0_proof : successor.assertion0 := False.elim assumed",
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
fn uncalled_closures_still_have_a_concrete_assertion_site() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("main.lean"),
        "import SomeLang\nopen SomeLang.Proof\n\
         theorem closure0.assertion0_proof : closure0.assertion0 := by mir_assert\n",
    )
    .unwrap();
    for source in [
        "fn main() -> void { let _ = || with (x = 41) { proof_assert(x == 42); }; }",
        "fn main() -> void { let _ = || with (x = abort()) { proof_assert(false); }; }",
    ] {
        fs::write(dir.join("main.lang"), source).unwrap();
        accept(cli(dir, &["check", "main.lang"]));
    }

    // The same assertion fails as soon as the closure actually runs.
    fs::write(
        dir.join("main.lang"),
        "fn main() -> void { let f = || with (x = 41) { proof_assert(x == 42); }; f(); }",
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
        accept(cli(dir, &["build", "--emit-llvm", "main.lang"]));
        assert!(dir.join("main.ll").is_file());
        accept(cli(dir, &["build", "main.lang"]));
        accept(Command::new(dir.join("main")).output().unwrap());
    }

    // Changing the assertion must invalidate the existing proof.
    let changed = EFFECTS.replace("proof_assert(n == 1)", "proof_assert(n == 2)");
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
            format!("export fn twice(x: {ty}) -> {ty} {{ proof_assert(x == x); x }}"),
        )
        .unwrap();
    }
    let theorem = "import SomeLang\nopen SomeLang SomeLang.Proof\n\
                   theorem twice.assertion0_proof : twice.assertion0 := by mir_assert\n";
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

    // The constant call in main cannot narrow a universal Boolean input.
    fs::write(
        dir.join("b.lang"),
        "export fn twice(x: bool) -> bool { proof_assert(x); x }",
    )
    .unwrap();
    reject(cli(dir, &["check", "main.lang"]), "P002", "unsolved goals");
}

#[test]
fn checking_a_library_proof_requires_its_own_and_imported_assertions() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("helper.lang"),
        "export fn id(x: i64) -> i64 { proof_assert(x == x); x }",
    )
    .unwrap();
    fs::write(
        dir.join("lib.lang"),
        "import ./helper as helper;
         export fn id(x: i64) -> i64 { proof_assert(x == x); helper::id(x) }",
    )
    .unwrap();
    let proof = "import SomeLang\nopen SomeLang.Proof\n\
                 example : id.assertion0 = AssertionHolds id.program 0 := rfl\n\
                 theorem id.assertion0_proof : id.assertion0 := by mir_assert\n";
    fs::write(dir.join("helper.lean"), proof).unwrap();
    fs::write(dir.join("lib.lean"), "import SomeLang\n").unwrap();
    reject(
        cli(dir, &["check", "lib.lean"]),
        "P002",
        "missing theorem id.assertion0_proof",
    );
    fs::write(dir.join("lib.lean"), proof).unwrap();
    accept(cli(dir, &["check", "lib.lean"]));
    fs::write(
        dir.join("helper.lang"),
        "export fn id(x: i64) -> i64 { proof_assert(x > 0); x }",
    )
    .unwrap();
    reject(cli(dir, &["check", "lib.lean"]), "P002", "unsolved goals");
}

#[test]
fn an_uninstantiated_template_needs_a_calling_program() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("helper.lang"),
        "export fn checked<T>(x: T) -> T { proof_assert(true); move x }",
    )
    .unwrap();
    fs::write(
        dir.join("helper.lean"),
        "import SomeLang\nopen SomeLang.Proof\n\
         theorem checked.assertion0_proof : checked.assertion0 := by mir_assert\n",
    )
    .unwrap();
    reject(
        cli(dir, &["check", "helper.lean"]),
        "P002",
        "needs a calling program",
    );
    fs::write(
        dir.join("main.lang"),
        "import ./helper; fn main() -> void {}",
    )
    .unwrap();
    reject(
        cli(dir, &["check", "main.lang"]),
        "P002",
        "needs a concrete call",
    );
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
        impl level(x: &i64) { proof_assert(true); *x }
        impl level(x: &bool) { proof_assert(true); 1 }
        fn positive<T: Measured>(x: &T) -> i64 {
            let n = x.level();
            proof_assert(n > 0);
            n
        }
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
    for name in ["level.instance0", "level.instance1", "positive.instance0"] {
        proof.push_str(&format!(
            "theorem {name}.assertion0_proof : {name}.assertion0 := by mir_assert\n"
        ));
    }
    fs::write(dir.join("main.lean"), &proof).unwrap();
    reject(
        cli(dir, &["check", "main.lang"]),
        "P002",
        "missing theorem positive.instance1.assertion0_proof",
    );
    proof.push_str(
        "theorem positive.instance1.assertion0_proof : positive.instance1.assertion0 := by mir_assert\n",
    );
    fs::write(dir.join("main.lean"), proof).unwrap();
    accept(cli(dir, &["check", "main.lang"]));
}

#[test]
fn anonymous_assertions_do_not_shadow_source_function_names() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("main.lang"),
        "fn closure0() -> void { proof_assert(true); }
         fn main() -> void { let f = || { proof_assert(true); }; f(); closure0(); }",
    )
    .unwrap();
    fs::write(
        dir.join("main.lean"),
        "import SomeLang\nopen SomeLang.Proof\n\
         theorem closure0.assertion0_proof : closure0.assertion0 := by mir_assert\n\
         theorem closure1.assertion0_proof : closure1.assertion0 := by mir_assert\n",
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
        (
            "theorem computed : 1 = 1 := by native_decide",
            "nonstandard axioms",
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
