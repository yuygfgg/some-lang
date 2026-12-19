#![cfg(feature = "native")]

use std::fs;
use std::path::Path;
use std::process::Command;

const ARM: &str = "aarch64-apple-darwin";
const INTEL: &str = "x86_64-apple-darwin";
const LINUX: &str = "x86_64-unknown-linux-gnu";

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
        r#"import /fmt/raw as out;
           extern "C" fn is_intel() -> i64 no_park model { model_unknown::<i64>() }
           fn main() -> void {
               let t = spawn(|| unsafe { is_intel() });
               out::write_i64(join(move t));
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
    assert_eq!(
        success(&mut Command::new(&host)),
        if host_intel { b"1" } else { b"0" }
    );

    if cfg!(target_os = "linux") {
        let check_elf = |path: &Path| {
            let exe = fs::read(path).unwrap();
            assert_eq!(&exe[..6], b"\x7fELF\x02\x01");
            assert_eq!(u16::from_le_bytes([exe[18], exe[19]]), 62); // EM_X86_64
        };
        check_elf(&host);
        let linux = dir.join("linux");
        success(
            build(dir)
                .env("SOME_LANG_TARGET", ARM)
                .args(["--target", LINUX, "--c-shim", "arch.c", "-o"])
                .arg(&linux),
        );
        check_elf(&linux);
        assert_eq!(success(&mut Command::new(linux)), b"1");
        success(build(dir).env("SOME_LANG_TARGET", LINUX).arg("--emit-llvm"));
        let module = fs::read_to_string(dir.join("main.ll")).unwrap();
        assert!(module
            .lines()
            .any(|line| line == format!("target triple = \"{LINUX}\"")));
        return;
    }

    let host_arch = if host_intel { "x86_64" } else { "arm64" };
    let archs = |path: &Path| {
        String::from_utf8(success(Command::new("lipo").arg("-archs").arg(path))).unwrap()
    };
    assert_eq!(archs(&host).trim(), host_arch);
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
    let other_os = if cfg!(target_os = "linux") {
        INTEL
    } else {
        LINUX
    };
    for (args, env_target, diagnostic) in [
        (vec!["--target", other_os], ARM, other_os),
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

#[test]
#[cfg(target_os = "macos")]
fn optimized_intel_zero_fill_uses_a_worker_stack_gate() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let zeros = ["0"; 64].join(",");
    fs::write(
        dir.join("main.lang"),
        format!(
            "fn main() -> void {{
                let @buf: [u8; 64] = [{zeros}];
                let t = spawn(|| with (r = &mut buf[..]) {{ r[0] = 42; }});
                join(move t);
                if (buf[0] != 42) {{ abort(); }}
            }}"
        ),
    )
    .unwrap();
    // LLVM can introduce Darwin's __bzero after IR calls have been checked.
    success(build(dir).args(["--target", INTEL, "-O2"]));
}
