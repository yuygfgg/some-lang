#![cfg(all(
    feature = "native",
    any(target_os = "macos", all(target_os = "linux", target_arch = "x86_64"))
))]

#[path = "support/native.rs"]
#[allow(dead_code)]
mod native;

use std::{fs, process::Command};

fn compile(command: &mut Command) {
    let output = command.output().unwrap();
    assert!(
        output.status.success(),
        "{command:?}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn live_segments_registers_and_worker_stack_survive_suspend() {
    let target = some_lang::native::NativeTarget::from_env().unwrap();
    let arch = target.arch();
    for level in ["-O0", "-O2"] {
        let tmp = tempfile::tempdir().unwrap();
        let object = tmp.path().join("fixture.o");
        let binary = tmp.path().join("stacklet");
        let clang = env!("SOME_LANG_BITCODE_CLANG");
        compile(
            Command::new(clang)
                .args(["-target", target.triple()])
                .args([
                    level,
                    "-std=c11",
                    "-fstack-usage",
                    "-fno-stack-protector",
                    "-pthread",
                    "-Isrc/native",
                    "-c",
                    "tests/support/native/native_stacklet.c",
                    "-o",
                ])
                .arg(&object),
        );
        let usage = fs::read_to_string(object.with_extension("su")).unwrap();
        let size = |name: &str| {
            usage
                .lines()
                .find_map(|line| {
                    let (symbol, bytes) = line.split_once('\t')?;
                    (symbol.rsplit(':').next()? == name)
                        .then(|| bytes.strip_suffix("\tstatic").unwrap())
                })
                .unwrap()
        };
        let support = if target.is_darwin() {
            format!("tests/support/macos_{arch}/native_stacklet.S")
        } else {
            format!("tests/support/linux_{arch}/native_stacklet.S")
        };
        let stack = format!("src/native/{}", target.stack_source());
        let mut link = Command::new(clang);
        link.args(["-target", target.triple()])
            .arg(level)
            .arg(format!("-DWALK_BYTES={}", size("walk_impl")))
            .arg(format!("-DLARGE_BYTES={}", size("large_impl")))
            .arg(format!("-DBAD_PARK_BYTES={}", size("bad_park_impl")))
            .arg(format!("-DMIXED_BYTES={}", size("mixed_impl")))
            .arg(format!("-DINDIRECT_BYTES={}", size("indirect_impl")));
        if !target.is_darwin() {
            link.arg("-rdynamic");
        }
        compile(
            link.args(["-pthread", "-Isrc/native", "src/native/abort.c"])
                .arg(&stack)
                .arg("src/native/stacklet.c")
                .arg(&support)
                .arg(&object)
                .arg("-lm")
                .args((!target.is_darwin()).then_some("-ldl"))
                .arg("-o")
                .arg(&binary),
        );
        let run = native::run_binary(&binary).unwrap();
        assert!(run.status.success(), "{level}: {run:?}");
        let bad = native::run_command(Command::new(&binary).arg("bad-park")).unwrap();
        assert_eq!(bad.status.code(), Some(4));
        assert!(String::from_utf8_lossy(&bad.stderr).contains("park requires the running task"));
        let abort = native::run_command(Command::new(&binary).arg("abort")).unwrap();
        assert_eq!(abort.status.code(), Some(3));
        let trace = String::from_utf8(abort.stderr).unwrap();
        assert_eq!(trace.matches("  walk_impl\n").count(), 24, "{trace}");
        assert_eq!(trace.matches("  large_impl\n").count(), 1, "{trace}");
        assert!(trace.matches("  sl_stack_gate\n").count() >= 2, "{trace}");
        assert!(trace.ends_with("  sl_stack_start\n"), "{trace}");
    }
}
