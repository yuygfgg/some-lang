use std::path::Path;
use std::process::{Command, Output};
use std::sync::Mutex;

pub fn cli(dir: &Path, args: &[&str]) -> Output {
    configured(dir, args, |_| {})
}

pub fn configured(dir: &Path, args: &[&str], configure: impl FnOnce(&mut Command)) -> Output {
    // Each process loads its own copy of the Lean modules. Limit peak memory.
    static LOCK: Mutex<()> = Mutex::new(());
    let _guard = LOCK.lock().unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_some-lang"));
    configure(&mut command);
    command
        .current_dir(dir)
        .env_remove("SOME_LANG_TARGET")
        .env("LEAN_NUM_THREADS", "1")
        .args(args)
        .output()
        .unwrap()
}

pub fn reject(output: Output, code: &str, message: &str) {
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{stderr}");
    assert!(stderr.contains(&format!("error[{code}]")), "{stderr}");
    assert!(stderr.contains(message), "{stderr}");
}

pub fn accept(output: Output) -> String {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}
