#![cfg(feature = "native")]

use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{check_main, compile_source};
#[path = "support/native.rs"]
mod native;

fn expect_output(source: &str, expected: &[u8]) {
    let program = compile_source("native_calls.lang", source).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    let output = native::run(&checked, false).unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, expected);
}

#[test]
fn nested_worker_returns_a_parent_borrow_and_cancellation_is_task_local() {
    expect_output(
        r#"
        fn main() -> void {
            let n: i64 = 31;
            let t = spawn(|| with (r = &n) {
                let inner = spawn(|| r);
                join(move inner)
            });
            print_i64(*join(move t));
            let polling = spawn(|| {
                while (!cancel_requested()) {}
                27
            });
            request_cancel(&polling);
            if (cancel_requested()) { abort(); }
            print_i64(join(move polling));
        }
    "#,
        b"3127",
    );
}

#[test]
fn dropping_a_suspended_frame_runs_user_cleanup_at_its_active_state() {
    expect_output(
        r#"
        struct Token { n: i64; }
        drop(t: &mut Token) { print_i64((*t).n); }
        gen ticks() -> i64 {
            let guard = Token { n: 7 };
            yield 2;
            print("continued");
        }
        fn main() -> void {
            let @g = ticks();
            match (resume(&mut g)) {
                Option::Some(n) => { print_i64(n); },
                Option::None => { abort(); },
            }
            drop g;
        }
    "#,
        b"27",
    );
}

#[test]
fn closure_drops_independent_captures_in_field_order() {
    expect_output(
        r#"
        struct Token { n: i64; }
        drop(t: &mut Token) { print_i64((*t).n); }
        fn main() -> void {
            let one = Token { n: 1 };
            let two = Token { n: 2 };
            let f = || with (a = move one, b = move two) { print("unused"); };
            drop f;
        }
        "#,
        b"12",
    );
}

#[test]
fn retained_handles_publish_updates_between_workers() {
    expect_output(
        r#"
        fn increment(g: Shared<i64>) -> void {
            let @done = false;
            while (!done) {
                match (try_claim(&g)) {
                    Option::Some(@c) => {
                        { let p = claim_mut(&mut c); *p += 1; }
                        publish(move c);
                        done = true;
                    },
                    Option::None => {},
                }
            }
            release(move g);
        }
        fn main() -> void {
            let group = shared(40);
            let left = retain(&group);
            let right = retain(&group);
            let a = spawn(|| with (g = move left) increment(move g));
            let b = spawn(|| with (g = move right) increment(move g));
            join(move a);
            join(move b);
            match (try_claim(&group)) {
                Option::Some(@c) => {
                    { let p = claim_mut(&mut c); print_i64(*p); }
                    publish(move c);
                },
                Option::None => { abort(); },
            }
            release(move group);
        }
        "#,
        b"42",
    );
}

#[test]
fn a_join_cycle_stalls_only_after_the_last_runnable_task_finishes() {
    let dir = tempfile::tempdir().unwrap();
    let binary = dir.path().join("stalled");
    let clang = std::env::var_os("SOME_LANG_CLANG").unwrap_or_else(|| "clang".into());
    let result = std::process::Command::new(clang)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args([
            "-std=c11",
            "-pthread",
            "tests/support/native_stalled.c",
            "src/native/rt.c",
            "-o",
        ])
        .arg(&binary)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let output = native::run_binary(&binary).unwrap();
    assert_eq!(
        output.status.code(),
        Some(some_lang::driver::EXIT_USAGE_IO_RESOURCE_LIMIT)
    );
    assert_eq!(output.stdout, b"last runnable task\n");
    assert!(String::from_utf8_lossy(&output.stderr).contains("execution stalled"));
}
