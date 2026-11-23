use std::path::Path;
use std::process::Command;

pub fn compile(binary: &Path, optimize: bool) {
    let target = some_lang::native::DarwinTarget::from_env().unwrap();
    let arch = target.arch();
    let clang = std::env::var_os("SOME_LANG_CLANG").unwrap_or_else(|| "clang".into());
    let output = Command::new(clang)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["-target", target.triple()])
        .arg(if optimize { "-O2" } else { "-O0" })
        .args([
            "-std=c11",
            "-pthread",
            "-Isrc/native",
            "tests/support/macos/native_scheduler.c",
            &format!("tests/support/macos_{arch}/scheduler_task.S"),
            "src/native/stacklet.c",
            "src/native/abort.c",
            &format!("src/native/stack_darwin_{arch}.S"),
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
