//! A permitted change of function type must preserve the closure's code.

use std::fs;
use std::process::Command;

#[test]
fn a_moved_never_returning_closure_keeps_its_original_target() {
    let temp = tempfile::tempdir().unwrap();
    for call in [
        "let adapted: fn() -> i64 = move f; let _ = adapted();",
        "let _ = apply(move f);",
        "let source: fn(fn() -> i64) -> i64 = apply;
         let unused: fn(fn() -> never) -> i64 = |cb| 1;
         let adapted: fn(fn() -> never) -> i64 = move source;
         let _ = adapted(move f);
         drop unused;",
        "let narrow: Slot<never> = Slot { work: move f };
         let wide: Slot<i64> = move narrow;
         let _ = wide.work();",
        "let nested = || with (inner = move f) {
             let adapted: fn() -> i64 = move inner;
             adapted()
         };
         let _ = nested();",
    ] {
        // A second, returning closure exercises collisions between local tags.
        let source = format!(
            "fn stop() -> never {{ abort() }}
             struct Slot<T> {{ work: fn() -> T; }}
             fn apply(cb: fn() -> i64) -> i64 {{ cb() }}
             fn main() -> void {{
                 let f: fn() -> never = stop;
                 let other: fn() -> i64 = || 1;
                 let _ = other();
                 {call}
             }}"
        );
        fs::write(temp.path().join("main.lang"), &source).unwrap();
        for backend in ["rust", "lean"] {
            let output = Command::new(env!("CARGO_BIN_EXE_some-lang"))
                .current_dir(temp.path())
                .env("LEAN_NUM_THREADS", "1")
                .args(["run", "--interpreter", backend, "main.lang"])
                .output()
                .unwrap();
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert_eq!(
                output.status.code(),
                Some(3),
                "{backend}: {source}\n{stderr}"
            );
            assert!(
                stderr.contains("source abort") && stderr.contains("main.lang:1:"),
                "{stderr}"
            );
        }
    }
}
