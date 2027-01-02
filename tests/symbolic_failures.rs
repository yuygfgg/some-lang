//! Required scalar checks must fail if the solver cannot decide a query.

#![cfg(unix)]

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::process::{Command, Output};

use some_lang::driver::{EXIT_INTERNAL_DEFECT, EXIT_SOURCE_REJECTED, EXIT_USAGE_IO_RESOURCE_LIMIT};

const LIFETIME: &str = "fn choose(a: i64, b: i64, c: i64) -> void {
    let @x = 3;
    let r = &x;
    if (a < b && b < c) { x = 5; }
    if (a >= c) { let _ = *r; }
}
fn main() -> void { choose(1, 2, 3); }";

const INDEX: &str = "fn take(i: usize) -> i64 {
    let a = [4, 7, 9];
    if (i > 0 && i < 2) { return a[i]; }
    0
}
fn main() -> void { let _ = take(1); }";

const OWNERSHIP: &str = "fn choose(a: i64, b: i64, c: i64) -> i64 {
    let @x: i64;
    if (a < b) { x = 1; }
    if (b < c) { x = 2; }
    if (c <= a) { x = 3; }
    x
}
fn main() -> void { let _ = choose(1, 2, 3); }";

/// Limit PATH to this child. Other tests can use the installed solver.
fn compile(args: &[&str], source: &str, reply: Option<&str>) -> Output {
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path();
    fs::write(root.join("input.lang"), source).unwrap();
    if let Some(reply) = reply {
        let solver = root.join("cvc5");
        let script = format!(
            "#!/bin/sh\nwhile IFS= read -r line; do
                 case \"$line\" in
                     *'(check-sat)'*) echo '{reply}' ;;
                 esac
             done\n"
        );
        fs::write(&solver, script).unwrap();
        fs::set_permissions(solver, fs::Permissions::from_mode(0o700)).unwrap();
    }
    Command::new(env!("CARGO_BIN_EXE_some-lang"))
        .args(args)
        .arg(root.join("input.lang"))
        .env("PATH", root)
        .output()
        .unwrap()
}

#[test]
fn unknown_stops_liveness_index_preparation_and_ownership() {
    for (args, source) in [
        (&["dump", "mir"][..], LIFETIME),
        (&["dump", "schema"], INDEX),
        (&["check"], OWNERSHIP),
    ] {
        let output = compile(args, source, Some("unknown"));
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            output.status.code(),
            Some(EXIT_INTERNAL_DEFECT),
            "{args:?} {err}"
        );
        assert!(err.contains("I004") && err.contains("unknown"), "{err}");
        assert!(
            err.lines().any(|line| line.ends_with("input.lang:1:1")),
            "{err}"
        );
    }
}

#[test]
fn a_recorded_boolean_already_decides_a_repeated_test() {
    let source = "fn dispose_both(a: bool, b: bool) -> void {
        let x = boxed(1);
        let y = boxed(2);
        if (a) { drop x; }
        if (b) { drop y; }
        if (!a) { drop x; }
        if (!b) { drop y; }
    }
    fn main() -> void { dispose_both(true, false); dispose_both(false, true); }";
    let output = compile(&["check"], source, None);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn invalid_solver_output_is_an_internal_error() {
    let output = compile(&["check"], OWNERSHIP, Some("invalid"));
    let err = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(EXIT_INTERNAL_DEFECT), "{err}");
    assert!(err.contains("I004") && err.contains("cvc5"), "{err}");
}

#[test]
fn missing_solver_is_a_toolchain_error() {
    let output = compile(&["check"], OWNERSHIP, None);
    let err = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
        output.status.code(),
        Some(EXIT_USAGE_IO_RESOURCE_LIMIT),
        "{err}"
    );
    assert!(err.contains("I002") && err.contains("cvc5"), "{err}");
}

#[test]
fn a_failed_counterexample_search_preserves_the_original_error() {
    let source = "fn report(b: bool) -> i64 {
        let @n: i64;
        if (b) { n = 1; }
        n
    }
    fn main() -> void { let _ = report(false); }";
    let output = compile(&["check"], source, Some("unknown"));
    let err = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(EXIT_SOURCE_REJECTED), "{err}");
    assert!(
        err.contains("C004") && !err.contains("counterexample"),
        "{err}"
    );
}
