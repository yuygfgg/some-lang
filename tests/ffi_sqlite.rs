#![cfg(feature = "native")]

use std::path::Path;
use std::process::{Command, Output};

const CLI: &str = env!("CARGO_BIN_EXE_some-lang");

#[allow(dead_code)]
#[path = "support/native.rs"]
mod native;

fn success(output: Output) -> Vec<u8> {
    assert!(
        output.status.success(),
        "{}\n{}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

fn links_network(executable: &Path) -> bool {
    let symbols = success(
        Command::new("nm")
            .arg("-g")
            .arg(executable)
            .output()
            .unwrap(),
    );
    String::from_utf8(symbols).unwrap().lines().any(|line| {
        line.split_whitespace()
            .last()
            .is_some_and(|name| name.trim_start_matches('_').starts_with("some_net_"))
    })
}

#[test]
fn sqlite_project_inserts_and_reads_notes() {
    let dir = tempfile::tempdir().unwrap();
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples");
    let executable = dir.path().join("sqlite-example");
    success(
        Command::new(CLI)
            .current_dir(&example)
            .args(["build", "--entry", "sqlite-demo", "-O2", "-o"])
            .arg(&executable)
            .output()
            .unwrap(),
    );
    assert!(!links_network(&executable));
    assert_eq!(
        success(Command::new(executable).output().unwrap()),
        b"1 first note\n2 second note\n"
    );
}

#[test]
fn sqlite_returns_the_inserted_note_over_tcp() {
    let dir = tempfile::tempdir().unwrap();
    let exe = dir.path().join("tcp-notes");
    success(
        Command::new(CLI)
            .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("examples"))
            .args(["build", "--entry", "tcp-notes", "-O2", "-o"])
            .arg(&exe)
            .output()
            .unwrap(),
    );
    assert!(links_network(&exe));
    let output = native::run_command(Command::new(exe).env("SOME_WORKERS", "1")).unwrap();
    assert_eq!(success(output), b"note 1: hello over TCP\n");
}

#[test]
fn sqlite_package_supports_persistence_values_scopes_and_transactions() {
    let dir = tempfile::tempdir().unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let executable = dir.path().join("sqlite-tests");
    success(
        Command::new(CLI)
            .current_dir(dir.path())
            .arg("build")
            .arg(root.join("tests/fixtures/sqlite.lang"))
            .arg("--package-root")
            .arg(root.join("packages/sqlite"))
            .arg("-o")
            .arg(&executable)
            .output()
            .unwrap(),
    );
    assert_eq!(
        success(
            Command::new(executable)
                .current_dir(dir.path())
                .output()
                .unwrap()
        ),
        b"ok\n"
    );
    let file = std::fs::read(dir.path().join("notes.db")).unwrap();
    assert!(file.starts_with(b"SQLite format 3\0"));
}

#[test]
fn live_statement_keeps_its_connection_borrowed() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("main.lang"),
        r#"
        import sqlite as db;
        fn invalid() -> Result<void, db::SqliteError> {
            let conn = db::open_memory()?;
            let stmt = db::prepare(&conn, "SELECT 1")?;
            db::close(move conn)?;
            db::step(&stmt)?;
            Result::Ok(())
        }
        fn main() -> void { invalid(); }
        "#,
    )
    .unwrap();
    let result = Command::new(CLI)
        .current_dir(dir.path())
        .args(["check", "main.lang", "--package-root"])
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("packages/sqlite"))
        .output()
        .unwrap();
    assert!(!result.status.success());
    let error = String::from_utf8_lossy(&result.stderr);
    assert!(
        error.contains("conflicting borrow") && error.contains("move conn"),
        "{error}"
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
