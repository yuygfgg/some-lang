use std::fs;
use std::path::Path;
use std::process::{Command, Output};
use std::time::Duration;

#[path = "support/native.rs"]
mod native;

fn run(command: &mut Command) -> Output {
    // A debug compiler expands all route and SQL macros before it checks the
    // application, transport and client in the same program.
    let output = if cfg!(debug_assertions) {
        native::run_command_with_cli_timeout(command, Duration::from_secs(600))
    } else {
        native::run_command(command)
    }
    .unwrap();
    assert!(output.status.success(), "{command:?}: {output:?}");
    output
}

fn exercise(entry: &str) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let entry = root.join("tests/fixtures").join(entry);
    let compiler = env!("CARGO_BIN_EXE_some-lang");
    let check = |command: &mut Command| {
        // Each backend gets a fresh database and the same local test credentials.
        let work = tempfile::tempdir().unwrap();
        let fixtures = work.path().join("tests/fixtures/tls");
        fs::create_dir_all(&fixtures).unwrap();
        for name in ["ca.pem", "server.pem", "server.key"] {
            fs::copy(
                root.join("tests/fixtures/tls").join(name),
                fixtures.join(name),
            )
            .unwrap();
        }
        let output = run(command.current_dir(work.path()).env("SOME_WORKERS", "1"));
        assert_eq!(output.stdout, b"ok\n");
    };
    check(Command::new(compiler).arg("run").arg(&entry));
    if cfg!(feature = "native") {
        let build = tempfile::tempdir().unwrap();
        let binary = build.path().join("web-notes");
        run(Command::new(compiler)
            .arg("build")
            .arg(&entry)
            .args(["-O2", "-o"])
            .arg(&binary));
        check(&mut Command::new(binary));
    }
}

#[test]
fn notes_survive_initialization_and_use_typed_queries_and_writes() {
    exercise("web_notes_storage.lang");
}

#[test]
fn idle_keep_alive_connection_allows_another_client_to_create_a_note() {
    exercise("web_notes.lang");
}

#[test]
fn https_negotiates_http11_and_closes_the_tls_session() {
    exercise("web_notes_tls.lang");
}
