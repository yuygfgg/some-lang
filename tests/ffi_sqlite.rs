#![cfg(feature = "native")]

use std::path::Path;
use std::process::{Command, Output};

const CLI: &str = env!("CARGO_BIN_EXE_some-lang");

fn success(output: Output) -> Vec<u8> {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

#[test]
fn sqlite_blob_round_trips_through_a_native_binding() {
    let dir = tempfile::tempdir().unwrap();
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/sqlite");
    let executable = dir.path().join("sqlite-example");
    success(
        Command::new(CLI)
            .current_dir(&example)
            .args([
                "build",
                "main.lang",
                "--c-shim",
                "shim.c",
                "-lsqlite3",
                "-O2",
                "-o",
            ])
            .arg(&executable)
            .output()
            .unwrap(),
    );
    assert_eq!(
        success(Command::new(executable).output().unwrap()),
        b"3 [A\0B]\n"
    );
}

#[test]
fn sqlite_error_empty_and_capacity_paths() {
    let dir = tempfile::tempdir().unwrap();
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/sqlite");
    std::fs::copy(example.join("sqlite.lang"), dir.path().join("sqlite.lang")).unwrap();
    std::fs::write(
        dir.path().join("main.lang"),
        r#"
        import ./sqlite as sqlite;
        fn main() -> void {
            let @dst: [u8; 1] = [33];
            print_i64(sqlite::query_blob("broken SQL", "", &mut dst[..]) as i64);
            print_i64(sqlite::query_blob("SELECT ?1", "abc", &mut dst[..]) as i64);
            print_i64(sqlite::query_blob("SELECT ?1", "", &mut dst[..]) as i64);
            print(&dst[..]);
        }
    "#,
    )
    .unwrap();
    success(
        Command::new(CLI)
            .current_dir(dir.path())
            .args(["build", "main.lang", "--c-shim"])
            .arg(example.join("shim.c"))
            .args(["-l", "sqlite3"])
            .output()
            .unwrap(),
    );
    assert_eq!(
        success(Command::new(dir.path().join("main")).output().unwrap()),
        b"-1-10!"
    );
}

#[test]
fn clang_checks_the_binding_prototype_before_replacing_the_executable() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("main.lang"),
        r#"
        extern "C" fn foreign_number() -> i32 model { model_unknown::<i32>() }
        fn main() -> void { print_i64(unsafe { foreign_number() } as i64); }
    "#,
    )
    .unwrap();
    std::fs::write(
        dir.path().join("bad.c"),
        "double foreign_number(void) { return 1.5; }",
    )
    .unwrap();
    std::fs::write(dir.path().join("main"), "prior artifact").unwrap();
    let result = Command::new(CLI)
        .current_dir(dir.path())
        .args(["build", "main.lang", "--c-shim", "bad.c"])
        .output()
        .unwrap();
    assert!(!result.status.success());
    let error = String::from_utf8_lossy(&result.stderr);
    assert!(
        error.contains("conflicting types") && error.contains("foreign_number"),
        "{error}"
    );
    assert_eq!(
        std::fs::read(dir.path().join("main")).unwrap(),
        b"prior artifact"
    );
}
