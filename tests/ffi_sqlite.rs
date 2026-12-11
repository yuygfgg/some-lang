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

fn run_example(entry: &str, expected: &[u8], uses_network: bool) {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples");
    let mir = native::run_command(
        Command::new(CLI)
            .current_dir(&examples)
            .args(["run", "--entry", entry])
            .env("SOME_WORKERS", "1"),
    )
    .unwrap();
    assert_eq!(success(mir), expected);
    if cfg!(feature = "native") {
        let dir = tempfile::tempdir().unwrap();
        let executable = dir.path().join("example");
        success(
            Command::new(CLI)
                .current_dir(&examples)
                .args(["build", "--entry", entry, "-O2", "-o"])
                .arg(&executable)
                .output()
                .unwrap(),
        );
        assert_eq!(links_network(&executable), uses_network);
        let output =
            native::run_command(Command::new(executable).env("SOME_WORKERS", "1")).unwrap();
        assert_eq!(success(output), expected);
    }
}

#[test]
fn sqlite_project_inserts_and_reads_notes() {
    run_example("sqlite-demo", b"1 first note\n2 second note\n", false);
}

#[test]
fn sqlite_returns_the_inserted_note_over_tcp() {
    run_example("tcp-notes", b"note 1: hello over TCP\n", true);
}

#[test]
fn sqlite_package_supports_persistence_values_scopes_and_transactions() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for action in ["run", "build"] {
        if action == "build" && !cfg!(feature = "native") {
            continue;
        }
        let dir = tempfile::tempdir().unwrap();
        let mut command = Command::new(CLI);
        command
            .current_dir(dir.path())
            .arg(action)
            .arg(root.join("tests/fixtures/sqlite.lang"))
            .arg("--package-root")
            .arg(root.join("packages/sqlite"));
        if action == "build" {
            let executable = dir.path().join("sqlite-tests");
            success(command.arg("-o").arg(&executable).output().unwrap());
            command = Command::new(executable);
            command.current_dir(dir.path());
        }
        assert_eq!(success(native::run_command(&mut command).unwrap()), b"ok\n");
        assert!(std::fs::read(dir.path().join("notes.db"))
            .unwrap()
            .starts_with(b"SQLite format 3\0"));
    }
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

#[cfg(feature = "native")]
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
