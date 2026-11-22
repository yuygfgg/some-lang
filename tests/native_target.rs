#![cfg(all(feature = "native", target_os = "macos"))]

use std::fs;
use std::path::Path;
use std::process::Command;

const ARM: &str = "aarch64-apple-darwin";
const INTEL: &str = "x86_64-apple-darwin";

fn build(dir: &Path) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_some-lang"));
    cmd.current_dir(dir)
        .env_remove("SOME_LANG_TARGET")
        .args(["build", "main.lang"]);
    cmd
}

fn success(command: &mut Command) -> Vec<u8> {
    let output = command.output().unwrap();
    assert!(
        output.status.success(),
        "{command:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

#[test]
fn target_selection_controls_the_executable_runtime_and_c_shim() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("main.lang"),
        r#"extern "C" fn is_intel() -> i64 no_park model { model_unknown::<i64>() }
           fn main() -> void {
               let t = spawn(|| unsafe { is_intel() });
               print_i64(join(move t));
           }"#,
    )
    .unwrap();
    fs::write(
        dir.join("arch.c"),
        r#"
        int64_t is_intel(void) {
        #if defined(__x86_64__)
            return 1;
        #elif defined(__aarch64__)
            return 0;
        #else
        #error unsupported target
        #endif
        }
        "#,
    )
    .unwrap();

    let host_intel = cfg!(target_arch = "x86_64");
    let host = dir.join("host");
    success(build(dir).args(["--c-shim", "arch.c", "-o"]).arg(&host));
    let host_arch = if host_intel { "x86_64" } else { "arm64" };
    let archs = |path: &Path| {
        String::from_utf8(success(Command::new("lipo").arg("-archs").arg(path))).unwrap()
    };
    assert_eq!(archs(&host).trim(), host_arch);
    assert_eq!(
        success(&mut Command::new(&host)),
        if host_intel { b"1" } else { b"0" }
    );

    let intel = dir.join("intel");
    success(
        build(dir)
            .env("SOME_LANG_TARGET", ARM)
            .args(["--target", INTEL, "--c-shim", "arch.c", "-o"])
            .arg(&intel),
    );
    assert_eq!(archs(&intel).trim(), "x86_64");
    // Apple Silicon can execute the Intel product when Rosetta is installed.
    if host_intel
        || Command::new("arch")
            .args(["-x86_64", "/usr/bin/true"])
            .output()
            .unwrap()
            .status
            .success()
    {
        assert_eq!(success(&mut Command::new(&intel)), b"1");
    }

    let (other_target, other_arch) = if host_intel {
        (ARM, "arm64")
    } else {
        (INTEL, "x86_64")
    };
    success(
        build(dir)
            .env("SOME_LANG_TARGET", other_target)
            .arg("--emit-llvm"),
    );
    let module = fs::read_to_string(dir.join("main.ll")).unwrap();
    let triple = module
        .lines()
        .find(|line| line.starts_with("target triple"))
        .unwrap();
    assert!(
        triple.starts_with(&format!("target triple = \"{other_arch}-apple-")),
        "{triple}"
    );
}

#[test]
fn invalid_targets_report_the_input_and_preserve_the_output() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("main.lang"), "fn main() -> void {}").unwrap();
    fs::write(dir.join("main"), b"previous output").unwrap();
    for (args, env_target, diagnostic) in [
        (
            vec!["--target", "x86_64-unknown-linux-gnu"],
            ARM,
            "x86_64-unknown-linux-gnu",
        ),
        (vec![], "invalid-env-target", "invalid-env-target"),
        (vec!["--target"], INTEL, "--target requires a target triple"),
        (
            vec!["--target", ARM, "--target", INTEL],
            ARM,
            "repeated build option '--target'",
        ),
    ] {
        let output = build(dir)
            .env("SOME_LANG_TARGET", env_target)
            .args(args)
            .output()
            .unwrap();
        assert!(!output.status.success());
        let message = String::from_utf8_lossy(&output.stderr);
        assert!(message.contains(diagnostic), "{message}");
        assert_eq!(fs::read(dir.join("main")).unwrap(), b"previous output");
    }
}
