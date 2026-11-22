use std::path::Path;
use std::process::Command;

pub fn compile(binary: &Path, optimize: bool) {
    let clang = std::env::var_os("SOME_LANG_CLANG").unwrap_or_else(|| "clang".into());
    let output = Command::new(clang)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .arg(if optimize { "-O2" } else { "-O0" })
        .args([
            "-std=c11",
            "-pthread",
            "-Isrc/native",
            "tests/support/macos_arm64/native_scheduler.c",
            "tests/support/macos_arm64/scheduler_task.S",
            "src/native/stacklet.c",
            "src/native/stack_darwin_arm64.S",
            "-o",
        ])
        .arg(binary)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
