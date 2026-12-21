//! The source compiler, the Lean frontend and its object cache must agree
//! on the selected standard library and all inputs to a concrete MIR binding.

use std::fs;
use std::path::Path;
use std::process::Command;

fn cli(root: &Path, args: &[&str], expected: Option<&str>) {
    check(root, args, expected, None);
}

fn check(root: &Path, args: &[&str], expected: Option<&str>, lean_path: Option<&Path>) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_some-lang"));
    if let Some(path) = lean_path {
        command.env("LEAN_PATH", path);
    }
    let output = command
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
fn example_contracts_use_the_selected_sdk_only_on_request() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::create_dir_all(root.join("sdk/lib")).unwrap();
    fs::write(
        root.join("sdk/some.toml"),
        r#"
manifest_version = 1
[package]
name = "std"
kind = "stdlib"
root = "lib"
[some.exports]
"/ascii" = "ascii.lang"
"#,
    )
    .unwrap();
    // This SDK supplies the function the program calls, but omits the rest
    // of the functions that the ASCII contract example checks.
    fs::write(
        root.join("sdk/lib/ascii.lang"),
        "export fn is_digit(b: u8) -> bool { b >= 48 && b <= 57 }",
    )
    .unwrap();
    fs::write(
        root.join("main.lang"),
        "import /ascii as ascii; fn main() -> void { let _ = ascii::is_digit(48); }",
    )
    .unwrap();
    cli(root, &["check", "--std", "--std-root", "sdk"], None);
    cli(root, &["check", "main.lang", "--std-root", "sdk"], None);

    let example = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/lean/Examples/Contracts/Ascii/Scalar.lean"
    );
    fs::write(
        root.join("main.lean"),
        "import Examples.Contracts.Ascii.Scalar\n",
    )
    .unwrap();
    for file in [example, "main.lang"] {
        cli(
            root,
            &["check", file, "--std-root", "sdk"],
            Some("while checking Examples.Contracts.Ascii.Scalar"),
        );
    }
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

#[test]
fn an_external_lean_path_import_invalidates_the_entire_shadow_import_chain() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    library(&root.join("sdk"), 42);
    fs::write(
        root.join("sdk/lib/demo/Demo.lean"),
        "import SomeLang\nimport Sample\n",
    )
    .unwrap();
    fs::write(
        root.join("device.lang"),
        "export extern \"C\" fn device_ping() -> u32;",
    )
    .unwrap();
    fs::write(
        root.join("device.ffi.lean"),
        r#"import SomeLang.Std.Demo
theorem stable_reply : sampleReply = 42 := by rfl
some_lang refine "device_ping" using sampleReply
"#,
    )
    .unwrap();

    // Only the transitive .olean changes. The SDK re-export and the shadow
    // retain identical text, signatures and paths across both checks.
    for (reply, expected) in [(42, None), (43, Some("is not definitionally equal"))] {
        fs::write(
            root.join("Sample.lean"),
            format!("def sampleReply : UInt32 := {reply}\n"),
        )
        .unwrap();
        let lean = Command::new(Path::new(env!("SOME_LEAN_SYSROOT")).join("bin/lean"))
            .current_dir(root)
            .env_remove("LEAN_PATH")
            .env("LEAN_NUM_THREADS", "1")
            .args(["-o", "Sample.olean", "Sample.lean"])
            .output()
            .unwrap();
        assert!(lean.status.success(), "{lean:?}");
        check(
            root,
            &["check", "device.ffi.lean", "--std-root", "sdk"],
            expected,
            Some(root),
        );
    }
}

#[cfg(unix)]
#[test]
fn a_linked_shadow_keeps_its_declaration_for_direct_and_sdk_checks() {
    use std::os::unix::fs::symlink;

    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let sdk = root.join("sdk");
    library(&sdk, 42);
    let module = sdk.join("lib/demo");
    fs::write(module.join("Demo.lean"), "import SomeLang\n").unwrap();
    fs::write(
        module.join("device.lang"),
        "export extern \"C\" fn sample_level() -> u32;",
    )
    .unwrap();
    let shared = root.join("shared.lean");
    symlink(&shared, module.join("device.ffi.lean")).unwrap();
    let wrong = r#"import SomeLang
def level : UInt64 := 1
some_lang refine "sample_level" using level
"#;
    fs::write(&shared, wrong).unwrap();
    let direct = ["check", "sdk/lib/demo/device.ffi.lean", "--std-root", "sdk"];
    let standard = ["check", "--std", "--std-root", "sdk"];
    for args in [direct, standard] {
        cli(root, &args, Some("for 'sample_level' has type"));
    }

    // Verify the corrected target. Ignore build artifacts and directory
    // links, even when they contain invalid files with the shadow suffix.
    fs::write(&shared, wrong.replace("UInt64", "UInt32")).unwrap();
    for ignored in ["build", ".some-build"] {
        fs::create_dir_all(sdk.join(ignored)).unwrap();
        fs::write(sdk.join(ignored).join("unused.ffi.lean"), "invalid").unwrap();
    }
    symlink(sdk.join("build"), module.join("previous")).unwrap();
    for args in [direct, standard] {
        cli(root, &args, None);
    }
}

#[test]
fn an_automatic_shadow_cannot_import_a_refinement_for_a_different_owner() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    library(&root.join("sdk"), 42);
    let module = root.join("sdk/lib/demo");
    let core = module.join("Proof/Core.lean");
    let helper = "import SomeLang\ndef libraryReply : UInt32 := 7\n";
    fs::write(&core, helper).unwrap();
    fs::write(module.join("Demo.lean"), "import SomeLang.Std.Demo.Core\n").unwrap();
    fs::write(
        root.join("device.lang"),
        "export extern \"C\" fn device_ping() -> u32;",
    )
    .unwrap();
    fs::write(
        root.join("device.ffi.lean"),
        "import SomeLang.Std.Demo\nsome_lang refine \"device_ping\" using libraryReply\n",
    )
    .unwrap();
    let shadow = ["check", "device.ffi.lean", "--std-root", "sdk"];
    cli(root, &shadow, None);

    // Only the transitive import changes. The cached shadow must be
    // rechecked before its declarations can enter the caller's proof.
    fs::write(
        &core,
        format!("{helper}some_lang refine \"noise\" using libraryReply\n"),
    )
    .unwrap();
    let issue = "unknown foreign function 'noise'";
    cli(root, &shadow, Some(issue));
    fs::write(
        root.join("main.lang"),
        r#"import ./device;
extern "C" fn noise() -> u32;
fn main() -> void {
    let _ = unsafe { device_ping() };
    proof_assert(unsafe { noise() } == 7);
}"#,
    )
    .unwrap();
    let proof = "some_lang assertions\nopen SomeLang.Proof\n\
                 theorem main.assertion0_proof : main.assertion0 := by some_auto\n";
    fs::write(root.join("main.lean"), format!("import SomeLang\n{proof}")).unwrap();
    let caller = ["check", "main.lang", "--std-root", "sdk"];
    cli(root, &caller, Some(issue));

    // Explicit proof imports may include functions absent from the program.
    fs::write(
        root.join("main.lang"),
        "fn main() -> void { proof_assert(true); }",
    )
    .unwrap();
    fs::write(
        root.join("main.lean"),
        format!("import SomeLang.Std.Demo\n{proof}"),
    )
    .unwrap();
    cli(root, &caller, None);
}
