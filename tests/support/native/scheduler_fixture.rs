use std::path::Path;
use std::process::Command;

pub fn compile(binary: &Path, optimize: bool) {
    let target = some_lang::native::NativeTarget::from_env().unwrap();
    let arch = target.arch();
    let os = target.os();
    let clang = std::env::var_os("SOME_LANG_CLANG").unwrap_or_else(|| "clang".into());
    let mut command = Command::new(clang);
    command
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["-target", target.triple()])
        .arg(if optimize { "-O2" } else { "-O0" })
        .args([
            "-std=c11",
            "-pthread",
            "-Isrc/native",
            "tests/support/native/native_scheduler.c",
        ])
        .arg(format!("tests/support/{os}_{arch}/scheduler_task.S"))
        .args([
            "src/native/stacklet.c",
            "src/native/abort.c",
            "src/native/events.c",
        ])
        .arg(format!("src/native/{}", target.stack_source()));
    if !target.is_darwin() {
        command.args(["-ldl", "-lm"]);
    }
    let output = command.arg("-o").arg(binary).output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
