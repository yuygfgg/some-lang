//! Exercise the SDK with an isolated test CA and one scheduler worker.

use std::path::Path;
use std::process::Command;

#[path = "support/native.rs"]
mod native;

fn exercise(name: &str) {
    exercise_with_interpreter(name, true);
}

fn exercise_with_interpreter(name: &str, interpret: bool) {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/tls");
    let source = format!("{name}.lang");
    let run = |command: &mut Command| {
        let output =
            native::run_command(command.current_dir(&dir).env("SOME_WORKERS", "1")).unwrap();
        assert!(output.status.success(), "{name}: {output:?}");
        assert_eq!(output.stdout, b"ok\n");
    };
    let compiler = env!("CARGO_BIN_EXE_some-lang");
    if interpret {
        run(Command::new(compiler).args(["run", &source]));
    }
    if cfg!(feature = "native") {
        let work = tempfile::tempdir().unwrap();
        let binary = work.path().join(name);
        let build = native::run_command(
            Command::new(compiler)
                .current_dir(&dir)
                .args(["build", &source, "-O2", "-o"])
                .arg(&binary),
        )
        .unwrap();
        assert!(build.status.success(), "{name}: {build:?}");
        run(&mut Command::new(binary));
    }
}

#[test]
fn tls_binary_records_half_close_and_truncation() {
    exercise("transfer");
}

#[test]
fn tls_verifies_chain_and_hostname() {
    exercise("verification");
}

#[test]
fn tls_rejects_invalid_config_and_expired_certificates() {
    exercise("configuration");
}

#[test]
fn tls_handshake_deadline() {
    exercise("deadline");
}

#[test]
fn tls_read_deadline() {
    exercise("read_deadline");
}

#[test]
fn tls_alpn_validates_names_and_handles_no_agreement() {
    exercise("alpn");
}

#[test]
fn tls_session_resumes_with_server_preferred_alpn() {
    exercise("resume");
}

// Nine full or resumed handshakes exceed the interpreter instruction limit.
#[cfg(feature = "native")]
#[test]
fn tls_session_cache_isolates_connections_and_evicts_old_tickets() {
    exercise_with_interpreter("session_scope", false);
}
