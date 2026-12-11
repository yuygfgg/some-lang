//! The generator prepares the source against an in-memory schema and emits a
//! row struct named with fresh(). The target queries a different database.
#![cfg(unix)]

#[path = "support/native.rs"]
mod native;

use std::{path::Path, process::Command};

fn success(command: &mut Command) -> Vec<u8> {
    let result = native::run_command(command).unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    result.stdout
}

#[test]
fn sqlite_metadata_generates_a_query_and_typed_row_in_the_callers_scope() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let cli = |action: &str| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_some-lang"));
        cmd.arg(action)
            .arg(root.join("tests/fixtures/meta_sql/main.lang"))
            .arg("--package-root")
            .arg(root.join("packages/sqlite"));
        cmd
    };
    assert_eq!(success(&mut cli("run")), b"42");
    if cfg!(feature = "native") {
        let dir = tempfile::tempdir().unwrap();
        let binary = dir.path().join("query");
        success(cli("build").arg("-O2").arg("-o").arg(&binary));
        assert_eq!(success(&mut Command::new(binary)), b"42");
    }
}
