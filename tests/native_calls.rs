use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{check_main, compile_source};
#[path = "support/native.rs"]
mod native;

fn expect_output(source: &str, expected: &[u8]) {
    let program = compile_source("native_calls.lang", source).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    native::expect(&checked, &[false], 0, expected);
}

#[test]
fn nested_worker_returns_a_parent_borrow_and_cancellation_is_task_local() {
    expect_output(
        r#"
        import /fmt/raw as out;
        fn main() -> void {
            let n: i64 = 31;
            let t = spawn(|| with (r = &n) {
                let inner = spawn(|| r);
                join(move inner)
            });
            out::write_i64(*join(move t));
            let polling = spawn(|| {
                while (!cancel_requested()) {}
                27
            });
            request_cancel(&polling);
            if (cancel_requested()) { abort(); }
            out::write_i64(join(move polling));
        }
    "#,
        b"3127",
    );
}

#[test]
fn dropping_a_suspended_frame_runs_user_cleanup_at_its_active_state() {
    expect_output(
        r#"
        import /fmt/raw as out;
        import /unwrap;
        struct Token { n: i64; }
        drop(t: &mut Token) { out::write_i64((*t).n); }
        gen ticks() -> i64 {
            let guard = Token { n: 7 };
            yield 2;
            out::write_bytes("continued");
        }
        fn main() -> void {
            let @g = ticks();
            out::write_i64(next(&mut g).unwrap());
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
        import /fmt/raw as out;
        struct Token { n: i64; }
        drop(t: &mut Token) { out::write_i64((*t).n); }
        fn main() -> void {
            let one = Token { n: 1 };
            let two = Token { n: 2 };
            let f = || with (a = move one, b = move two) { out::write_bytes("unused"); };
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
        import /fmt/raw as out;
        import /unwrap;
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
            let @c = try_claim(&group).unwrap();
            { let p = claim_mut(&mut c); out::write_i64(*p); }
            publish(move c);
            release(move group);
        }
        "#,
        b"42",
    );
}

#[cfg(feature = "native")]
#[path = "support/native/scheduler_fixture.rs"]
mod scheduler_fixture;

#[cfg(feature = "native")]
#[test]
fn a_join_cycle_stalls_only_after_the_last_runnable_task_finishes() {
    let dir = tempfile::tempdir().unwrap();
    let binary = dir.path().join("stalled");
    scheduler_fixture::compile(&binary, false);
    let output = native::run_command(
        std::process::Command::new(&binary)
            .arg("stalled")
            .env("SOME_WORKERS", "1"),
    )
    .unwrap();
    assert_eq!(
        output.status.code(),
        Some(some_lang::driver::EXIT_USAGE_IO_RESOURCE_LIMIT)
    );
    assert_eq!(output.stdout, b"last runnable task\n");
    assert!(String::from_utf8_lossy(&output.stderr).contains("execution stalled"));
}
