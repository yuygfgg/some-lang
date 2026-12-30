//! An executable chooses its proof obligations and automatic imports separately.

use std::fs;
use std::path::Path;
use std::process::Command;

#[path = "support/proofs.rs"]
mod proofs;
use proofs::{accept, cli, reject};

fn write(dir: &Path, file: &str, text: &str) {
    let path = dir.join(file);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

const APP: &str = r#"manifest_version = 1
[package]
name = "app"
kind = "project"
[project]
default = "release"
[project.entries]
release = "main.lang"
verify = "verify.lang"
"#;

const LIB: &str = r#"manifest_version = 1
[package]
name = "device"
kind = "library"
root = "src"
[some.exports]
api = "api.lang"
[project.entries]
test = "test.lang"
[proof.entries.test]
check = true
"#;

fn project(dir: &Path, options: &str) {
    write(
        dir,
        "some.toml",
        &format!(
            r#"{APP}
[dependencies.device]
path = "lib"
[proof.entries.verify]
check = true
{options}
"#
        ),
    );
    write(dir, "lib/some.toml", LIB);
}

#[test]
fn disabled_entries_skip_lean_and_execute_the_original_assertions() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    write(
        dir,
        "some.toml",
        &format!("{APP}\n[proof.entries.verify]\ncheck = true\n"),
    );
    let source = r#"fn main() -> void {
        let @n = 0;
        #ok assert { n += 1; true };
        if (n != 1) { abort(); }
        #fails assert false;
    }
    prove { holds main#ok; holds main#fails; }"#;
    write(dir, "main.lang", source);
    write(dir, "verify.lang", source);
    write(dir, "main.lean", "import SomeLang\n#guard false\n");
    accept(cli(dir, &["check"]));
    accept(cli(
        dir,
        &["check", "main.lang", "--manifest-path", "some.toml"],
    ));
    let list = accept(cli(dir, &["proof", "list"]));
    assert!(list.contains("proof checking disabled"), "{list}");
    assert!(
        list.contains("skipped  prove { holds main#ok; holds main#fails; }"),
        "{list}"
    );
    assert!(!dir.join(".some-build").exists());
    for interpreter in ["rust", "lean"] {
        let out = cli(
            dir,
            &["run", "--interpreter", interpreter, "--no-run-checks"],
        );
        assert_eq!(out.status.code(), Some(3), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("proof assertion failed"),
            "{out:?}"
        );
    }
    #[cfg(feature = "native")]
    {
        accept(cli(dir, &["build", "-o", "program"]));
        let out = Command::new(dir.join("program")).output().unwrap();
        assert!(!out.status.success());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("proof assertion failed"),
            "{out:?}"
        );
    }
    reject(
        cli(dir, &["check", "main.lean"]),
        "P002",
        "did not evaluate",
    );
    reject(
        cli(dir, &["check", "main.lang"]),
        "P002",
        "did not evaluate",
    );
    for args in [
        &["check", "--entry", "verify"][..],
        &["check", "--manifest-path", "some.toml", "verify.lang"],
        &["run", "--entry", "verify", "--no-run-checks"],
        &[
            "build",
            "--entry",
            "verify",
            "--emit-llvm",
            "-o",
            "failed.ll",
        ],
    ] {
        reject(cli(dir, args), "P001", "main.program.assertion_ok_proof");
    }
    assert!(!dir.join("failed.ll").exists());
}

#[test]
fn a_library_can_verify_its_own_cli_without_imposing_it_on_clients() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    project(dir, "");
    let lib = dir.join("lib");
    write(
        &lib,
        "src/test.lang",
        "import api; fn main() -> void { expect(true); }",
    );
    write(&lib, "src/api.lang", "export import ./private;");
    write(
        &lib,
        "src/private.lang",
        "export fn expect(x: bool) -> void { #ok assert x; } prove { holds expect#ok; }",
    );
    for file in ["main.lang", "verify.lang"] {
        write(
            dir,
            file,
            "import api; fn main() -> void { expect(false); }",
        );
    }
    reject(
        cli(&lib, &["check"]),
        "P001",
        "expect.program.assertion_ok_proof",
    );
    accept(cli(&lib, &["proof", "init"]));
    accept(cli(&lib, &["check", "--entry", "test"]));
    let proof = lib.join("src/private.lean");
    let original = fs::read(&proof).unwrap();

    // The test CLI proved a different program. Do not require or assume its result.
    accept(cli(dir, &["check"]));
    accept(cli(dir, &["check", "--entry", "verify"]));
    let list = accept(cli(dir, &["proof", "list", "--entry", "verify"]));
    assert!(
        list.contains("skipped  prove { holds expect#ok; }"),
        "{list}"
    );
    assert_eq!(
        cli(dir, &["run", "--entry", "verify"]).status.code(),
        Some(3)
    );
    project(dir, r#"check_dependencies = ["device"]"#);
    accept(cli(dir, &["proof", "add", "--entry", "verify"]));
    assert_eq!(fs::read(&proof).unwrap(), original);
    reject(
        cli(dir, &["check", "--entry", "verify"]),
        "P002",
        "assertionFailed",
    );
    accept(cli(dir, &["check"]));
}

#[test]
fn ordinary_lean_files_follow_the_same_package_boundary() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    project(dir, "");
    write(dir, "lib/src/api.lang", "export fn number() -> i64 { 7 }");
    write(dir, "helper.lang", "export fn nop() -> void {}");
    for file in ["main.lang", "verify.lang"] {
        write(
            dir,
            file,
            "import api; import ./helper; fn main() -> void { nop(); let _ = number(); }",
        );
    }
    write(
        dir,
        "lib/src/api.lean",
        "import SomeLang\n#check unknownDependency\n",
    );
    write(dir, "helper.lean", "import SomeLang\n#check unknownLocal\n");
    accept(cli(dir, &["check"]));
    reject(
        cli(dir, &["check", "--entry", "verify"]),
        "P002",
        "unknownLocal",
    );
    write(
        dir,
        "helper.lean",
        "import SomeLang\ntheorem ok : True := trivial\n",
    );
    accept(cli(dir, &["check", "--entry", "verify"]));
    let list = accept(cli(dir, &["proof", "list", "--entry", "verify"]));
    assert!(
        list.contains("required  ") && list.contains("helper.lean"),
        "{list}"
    );
    assert!(
        list.contains("skipped  ") && list.contains("api.lean"),
        "{list}"
    );
    write(
        dir,
        "verify.lean",
        "import SomeLang\ntheorem explicitFile : True := trivial\n",
    );
    accept(cli(dir, &["check", "verify.lean"]));
    reject(
        cli(dir, &["check", "lib/src/api.lean"]),
        "P002",
        "unknownDependency",
    );
    project(dir, r#"check_dependencies = ["device"]"#);
    reject(
        cli(dir, &["check", "--entry", "verify"]),
        "P002",
        "unknownDependency",
    );
}

#[test]
fn public_providers_are_optional_and_keep_ordinary_companions_private() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    project(dir, "");
    write(
        dir,
        "lib/src/api.lang",
        "export fn number() -> i64 { 7 } export fn unused() -> i64 { 0 }",
    );
    write(
        dir,
        "lib/src/api.lean",
        "import SomeLang\n#check unrelatedFailure\n",
    );
    write(
        dir,
        "lib/src/Proof/Calls.lean",
        r#"import SomeLang
open SomeLang.Runtime.Assertion
@[some_contract "api::number"]
theorem numberSteps : Summary (replay 32) (fun _ _ => True) := replay_sound 32
"#,
    );
    write(
        dir,
        "lib/src/Proof/Auto/unused.lean",
        "import SomeLang\n#guard false\n",
    );
    let provider = "lib/src/Proof/Auto/number.lean";
    let source = r#"import SomeLang.Packages.api.Calls
open SomeLang
some_lang numberBody function "number"
#guard execute numberBody [] 100 == .stopped (.returned (.int .i64 7))
"#;
    write(dir, provider, source);
    write(
        dir,
        "verify.lang",
        "import api as lib; fn main() -> void { #ok assert lib::number() == 7; } prove { holds main#ok; }",
    );
    let list = ["proof", "list", "--entry", "verify"];
    let check = ["check", "--entry", "verify"];
    let candidate = "candidate  api::number  numberSteps";
    let output = accept(cli(dir, &list));
    assert!(output.contains(candidate), "{output}");
    accept(cli(dir, &["proof", "init", "--entry", "verify"]));
    let template = fs::read_to_string(dir.join("verify.lean")).unwrap();
    let inspect = r#"
run_cmd Lean.Elab.Command.liftCoreM do
  let .thmInfo proof ← Lean.getConstInfo ``main.program.assertion_ok_proof | throwError "no proof"
  unless proof.value.getUsedConstants.contains `numberSteps do throwError "unused summary"
"#;
    write(dir, "verify.lean", &format!("{template}{inspect}"));
    accept(cli(dir, &check));
    assert!(!dir.join("lib/src/.some-build").exists());
    let editor = Command::new(Path::new(env!("SOME_LEAN_SYSROOT")).join("bin/lean"))
        .current_dir(dir)
        .env("LEAN_PATH", env!("SOME_LEAN_MODULES"))
        .env("LEAN_NUM_THREADS", "1")
        .arg("verify.lean")
        .output()
        .unwrap();
    assert!(editor.status.success(), "{editor:?}");

    // A changed provider cannot inject an FFI assumption, even from a warm cache.
    write(
        dir,
        provider,
        &format!("{source}def seven : Int64 := 7\nsome_lang refine \"number\" using seven\n"),
    );
    reject(cli(dir, &check), "P002", "includes a foreign refinement");
    project(dir, "reuse_dependencies = false");
    write(dir, "verify.lean", &template);
    accept(cli(dir, &check));
    assert!(!accept(cli(dir, &list)).contains(candidate));
    // The automatic import policy leaves explicit proof imports available.
    write(
        dir,
        "manual.lean",
        "import SomeLang.Packages.api.Calls\n#check numberSteps\n",
    );
    accept(cli(dir, &["check", "manual.lean"]));

    project(dir, r#"reuse_dependencies = ["device"]"#);
    write(dir, provider, source);
    assert!(accept(cli(dir, &list)).contains(candidate));
    write(dir, "lib/src/api.lang", "export fn number() -> i64 { 8 }");
    reject(
        cli(dir, &check),
        "P002",
        "SomeLang.Packages.api.Auto.number",
    );
}

#[test]
fn disabling_automatic_contracts_does_not_change_foreign_assumptions() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    project(dir, "reuse_dependencies = false");
    write(
        dir,
        "lib/src/api.lang",
        r#"export extern "C" fn reading() -> u32;"#,
    );
    write(
        dir,
        "lib/src/api.ffi.lean",
        r#"import SomeLang.FFI.Refine
def deviceReading : UInt32 := 9
some_lang refine "reading" using deviceReading
"#,
    );
    write(
        dir,
        "lib/src/Proof/Auto/reading.lean",
        "import SomeLang\n#guard false\n",
    );
    let source = "import api; fn main() -> void { #ok assert unsafe { reading() } == 9; } prove { holds main#ok; }";
    write(dir, "verify.lang", source);
    write(dir, "main.lang", source);
    let list = accept(cli(dir, &["proof", "list", "--entry", "verify"]));
    assert!(
        list.contains("reading (trusted: deviceReading) [declaration]"),
        "{list}"
    );
    accept(cli(dir, &["proof", "init", "--entry", "verify"]));
    accept(cli(dir, &["check", "--entry", "verify"]));
    write(
        dir,
        "lib/src/api.ffi.lean",
        "import SomeLang\n#check brokenShadow\n",
    );
    accept(cli(dir, &["check"]));
    reject(
        cli(dir, &["check", "--entry", "verify"]),
        "P002",
        "brokenShadow",
    );
}

#[test]
fn invalid_target_or_dependency_names_do_not_silently_disable_proofs() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    write(dir, "main.lang", "fn main() -> void {}");
    for (spec, error) in [
        (
            "[proof.entries.typ0]\ncheck = true",
            "unknown project entry",
        ),
        ("[proof.entries.release]\nchek = true", "unknown field"),
        (
            "[proof.entries.release]\ncheck = true\ncheck_dependencies = [\"typo\"]",
            "unknown dependency",
        ),
        (
            "[proof.entries.release]\ncheck = true\nreuse_dependencies = [\"typo\"]",
            "unknown dependency",
        ),
        (
            "[proof.entries.release]\ncheck_dependencies = [\"std\"]",
            "requires check = true",
        ),
    ] {
        write(dir, "some.toml", &format!("{APP}\n{spec}\n"));
        let out = cli(dir, &["check"]);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(error),
            "{out:?}"
        );
    }
}

#[test]
fn targets_can_share_a_source_without_sharing_proof_requirements() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entries = APP.replace("verify.lang", "main.lang");
    write(
        dir,
        "some.toml",
        &format!("{entries}\n[proof.entries.verify]\ncheck = true\n"),
    );
    write(
        dir,
        "main.lang",
        "fn main() -> void { #ok assert true; } prove { holds main#ok; }",
    );
    accept(cli(dir, &["check", "--entry", "release"]));
    reject(
        cli(dir, &["check", "--entry", "verify"]),
        "P001",
        "main.program.assertion_ok_proof",
    );
    let ambiguous = cli(dir, &["check", "main.lang", "--manifest-path", "some.toml"]);
    assert_eq!(ambiguous.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&ambiguous.stderr).contains("--entry"));
}

#[test]
#[cfg(feature = "native")]
fn native_assumptions_belong_to_one_entry_body_and_site() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entries = APP.replace("verify.lang", "main.lang");
    write(
        dir,
        "some.toml",
        &format!("{entries}\n[proof.entries.verify]\ncheck = true\n"),
    );
    // The two bodies use the same label and the same local site number.
    write(
        dir,
        "main.lang",
        "fn first(x: i64) -> void { #ok assert x == 1; }
         fn second(x: i64) -> void { #ok assert x == 2; }
         fn main() -> void { first(1); second(1); }
         prove { holds first#ok; }",
    );
    accept(cli(dir, &["proof", "init", "--entry", "verify"]));
    for (entry, assumptions) in [("verify", 1), ("release", 0)] {
        accept(cli(
            dir,
            &[
                "build",
                "--entry",
                entry,
                "-O0",
                "--emit-llvm",
                "-o",
                "out.ll",
            ],
        ));
        let ir = fs::read_to_string(dir.join("out.ll")).unwrap();
        assert_eq!(
            ir.matches("call void @llvm.assume(i1 ").count(),
            assumptions
        );
        assert_eq!(
            ir.matches("proof assertion failed").count(),
            2 - assumptions
        );
        accept(cli(dir, &["build", "--entry", entry, "-O2", "-o", "app"]));
        let out = Command::new(dir.join("app")).output().unwrap();
        assert_eq!(out.status.code(), Some(3), "{out:?}");
        assert!(String::from_utf8_lossy(&out.stderr).contains("main.lang:2:"));
    }
}

#[test]
fn explicit_imports_can_use_an_ordinary_library_theorem() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    project(dir, "reuse_dependencies = false");
    write(dir, "lib/src/api.lang", "export fn number() -> i64 { 7 }");
    write(
        dir,
        "lib/src/api.lean",
        r#"import SomeLang
open SomeLang SomeLang.Proof
some_lang readNumber function "number"
theorem numberCorrect : Returns readNumber [] (.int .i64 7) := by mir_vcg
"#,
    );
    write(
        dir,
        "verify.lang",
        "import api; fn main() -> void { let _ = number(); }",
    );
    write(
        dir,
        "verify.lean",
        r#"import SomeLang.Packages.api
open SomeLang SomeLang.Proof
example : Returns readNumber [] (.int .i64 7) := numberCorrect
"#,
    );
    let check = ["check", "--entry", "verify"];
    accept(cli(dir, &check));
    write(dir, "lib/src/api.lang", "export fn number() -> i64 { 8 }");
    reject(cli(dir, &check), "P002", "SomeLang.Packages.api");
}

#[test]
fn the_editor_rechecks_native_decisions_in_automatic_providers() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    project(dir, "");
    write(dir, "lib/src/api.lang", "export fn number() -> i64 { 7 }");
    write(
        dir,
        "lib/src/Proof/Auto/number.lean",
        r#"import SomeLang
open SomeLang.Runtime.Assertion
def steps (n : Nat) := (List.range n).length
@[some_contract "api::number"]
theorem numberSteps : Summary (replay 32) (fun _ _ => True) := by
  have eq : steps 32 = 32 := by native_decide
  rw [← eq]
  exact replay_sound (steps 32)
"#,
    );
    write(
        dir,
        "verify.lang",
        "import api; fn main() -> void { #ok assert number() == 7; } prove { holds main#ok; }",
    );
    for args in [
        &["proof", "init", "--entry", "verify"][..],
        &["check", "--entry", "verify"],
    ] {
        accept(proofs::configured(dir, args, |cmd| {
            cmd.env("SOME_PROOF_NATIVE_DECIDE", "1");
        }));
    }
    let editor = |policy: &str| {
        Command::new(Path::new(env!("SOME_LEAN_SYSROOT")).join("bin/lean"))
            .current_dir(dir)
            .env("LEAN_PATH", env!("SOME_LEAN_MODULES"))
            .env("LEAN_NUM_THREADS", "1")
            .env("SOME_PROOF_NATIVE_DECIDE", policy)
            .arg("verify.lean")
            .output()
            .unwrap()
    };
    let enabled = editor("1");
    assert!(enabled.status.success(), "{enabled:?}");
    let strict = editor("0");
    assert!(!strict.status.success());
    assert!(String::from_utf8_lossy(&strict.stdout).contains("unexpected cached axiom"));
}

#[test]
fn strict_checks_rebuild_modules_that_used_native_decide() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    project(dir, "reuse_dependencies = false");
    write(dir, "lib/src/api.lang", "export fn number() -> i64 { 7 }");
    write(
        dir,
        "lib/src/api.lean",
        "import SomeLang\ntheorem seven : (List.range 7).length = 7 := by native_decide",
    );
    write(
        dir,
        "verify.lang",
        "import api; fn main() -> void { let _ = number(); }",
    );
    // Even an unused theorem must pass the audit of the imported module.
    write(dir, "verify.lean", "import SomeLang.Packages.api\n");
    let check = |native| {
        proofs::configured(dir, &["check", "--entry", "verify"], |cmd| {
            cmd.env("SOME_PROOF_NATIVE_DECIDE", if native { "1" } else { "0" });
        })
    };
    accept(check(true));
    reject(check(false), "P002", "nonstandard axioms");
    accept(check(true));
}
