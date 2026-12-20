//! The source compiler, the Lean frontend and its object cache must agree
//! on the selected standard library and all inputs to a concrete MIR binding.

use std::fs;
use std::path::Path;
use std::process::Command;

fn cli(root: &Path, args: &[&str], expected: Option<&str>) {
    let output = Command::new(env!("CARGO_BIN_EXE_some-lang"))
        .current_dir(root)
        .env("LEAN_NUM_THREADS", "1")
        .env_remove("SOME_LANG_TARGET")
        .args(args)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    if let Some(reason) = expected {
        assert_eq!(output.status.code(), Some(1), "{args:?}: {stderr}");
        assert!(
            stderr.contains("error[P002]") && stderr.contains(reason),
            "{args:?}: {stderr}"
        );
    } else {
        assert!(output.status.success(), "{args:?}: {stderr}");
    }
}

const FIXTURE: &str = "import /demo as demo; export fn call() -> i64 { demo::number() }";

fn library(dir: &Path, answer: u8) {
    let module = dir.join("lib/demo");
    fs::create_dir_all(module.join("Proof")).unwrap();
    fs::write(
        dir.join("some.toml"),
        r#"
manifest_version = 1
[package]
name = "std"
kind = "stdlib"
root = "lib"
[some.exports]
"/demo" = "demo/demo.lang"
"#,
    )
    .unwrap();
    fs::write(
        module.join("demo.lang"),
        "import ./value; export fn number() -> i64 { answer() }",
    )
    .unwrap();
    fs::write(
        module.join("value.lang"),
        format!("export fn answer() -> i64 {{ {answer} }}"),
    )
    .unwrap();
    fs::write(module.join("Proof/driver.lang"), FIXTURE).unwrap();
    fs::write(
        module.join("Proof/Core.lean"),
        format!(
            r#"import SomeLang
open SomeLang
some_lang api function "number"
some_lang viaFixture from "driver.lang" function "call"
#guard execute api [] 100 == .stopped (.returned (.int .i64 {answer}))
#guard execute viaFixture [] 100 == .stopped (.returned (.int .i64 {answer}))
def sdkValue : Nat := {answer}
"#
        ),
    )
    .unwrap();
    fs::write(
        module.join("Demo.lean"),
        format!(
            "import SomeLang.Std.Demo.Core\ntheorem sdkProof : sdkValue = {answer} := by rfl\n"
        ),
    )
    .unwrap();
}

#[test]
fn selected_sdk_supplies_the_program_proof_imports_and_cache_dependencies() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    library(&root.join("sdk"), 42);
    let module = root.join("sdk/lib/demo");
    fs::write(
        root.join("main.lang"),
        "import /demo as demo; fn main() -> void { if (demo::number() != 42) { abort(); } }",
    )
    .unwrap();
    cli(
        root,
        &["check", "sdk/lib/demo/Proof/Core.lean", "--std-root", "sdk"],
        None,
    );
    cli(root, &["check", "--std", "--std-root", "sdk"], None);

    // The compiler must check the imported module even without a user proof.
    fs::write(
        module.join("value.lang"),
        "export fn answer() -> i64 { 43 }",
    )
    .unwrap();
    let check = ["check", "main.lang", "--std-root", "sdk"];
    cli(root, &check, Some("SomeLang.Std.Demo.Core"));
    fs::write(
        module.join("value.lang"),
        "export fn answer() -> i64 { 42 }",
    )
    .unwrap();

    fs::write(
        root.join("main.lean"),
        "import SomeLang.Std\ntheorem useSdk : sdkValue = 42 := sdkProof\n",
    )
    .unwrap();
    cli(
        root,
        &[
            "--std-root",
            "sdk",
            "run",
            "--interpreter",
            "lean",
            "main.lang",
        ],
        None,
    );
    fs::write(
        module.join("Proof/driver.lang"),
        "export fn call() -> i64 { 44 }",
    )
    .unwrap();
    cli(
        root,
        &["check", "--std-root", "sdk", "main.lean"],
        Some("SomeLang.Std.Demo.Core"),
    );
    fs::write(module.join("Proof/driver.lang"), FIXTURE).unwrap();

    // The two SDKs use identical logical module names.
    library(&root.join("other"), 19);
    cli(
        root,
        &["check", "main.lang", "--std-root", "other"],
        Some("sdkValue"),
    );
    cli(root, &check, None);
}

#[test]
fn changing_a_reexport_invalidates_clients_of_the_unchanged_middle_module() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    library(&root.join("sdk"), 42);
    let module = root.join("sdk/lib/demo");
    fs::write(
        module.join("Proof/Core.lean"),
        "import SomeLang\ndef sdkValue : Nat := 42\n",
    )
    .unwrap();
    fs::write(
        module.join("Proof/Facade.lean"),
        "import SomeLang.Std.Demo.Core\n",
    )
    .unwrap();
    fs::write(
        module.join("Demo.lean"),
        "import SomeLang.Std.Demo.Facade\ntheorem answer : sdkValue = 42 := by rfl\n",
    )
    .unwrap();
    let check = ["check", "--std", "--std-root", "sdk"];
    cli(root, &check, None);
    fs::write(
        module.join("Proof/Core.lean"),
        "import SomeLang\ndef sdkValue : Nat := 43\n",
    )
    .unwrap();
    cli(root, &check, Some("SomeLang.Std.Demo"));
}
