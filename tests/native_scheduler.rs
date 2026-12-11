use std::process::Command;

#[allow(dead_code)]
#[path = "support/native.rs"]
mod native;
#[cfg(feature = "native")]
#[path = "support/native/scheduler_fixture.rs"]
mod scheduler_fixture;

#[cfg(feature = "native")]
#[test]
fn early_duplicate_and_external_wakes_dispatch_once_on_the_owner() {
    let dir = tempfile::tempdir().unwrap();
    let binary = dir.path().join("scheduler");
    for optimize in [false, true] {
        scheduler_fixture::compile(&binary, optimize);
        for (workers, mode, parks) in [
            ("1", "events", 2),
            ("2", "parallel", 1),
            ("1", "select", 2),
            ("2", "race", 1),
        ] {
            let output = native::run_command(
                Command::new(&binary)
                    .arg(mode)
                    .env("SOME_WORKERS", workers)
                    .env("SOME_SCHEDULER_STATS", "1"),
            )
            .unwrap();
            let stats = String::from_utf8(output.stderr).unwrap();
            assert!(output.status.success(), "{stats}");
            assert!(
                stats.contains(&format!("parks={parks} wakes={parks} ")),
                "{stats}"
            );
        }
    }
}

#[test]
fn language_event_owners_move_between_tasks_and_select_can_be_canceled() {
    let args = [
        "tests/support/native/event_selector.lang",
        "--c-shim",
        "tests/support/native/event_extension.c",
    ];
    let interpreted = native::run_command(
        Command::new(env!("CARGO_BIN_EXE_some-lang"))
            .args(["--std-root", "std", "run"])
            .args(args)
            .env("SOME_WORKERS", "1"),
    )
    .unwrap();
    assert!(interpreted.status.success(), "{interpreted:?}");
    assert_eq!(interpreted.stdout, b"-11-1042");
    if !cfg!(feature = "native") {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let binary = dir.path().join("events");
    for level in ["-O0", "-O2"] {
        let build = Command::new(env!("CARGO_BIN_EXE_some-lang"))
            .args(["--std-root", "std", "build"])
            .args(args)
            .args([level, "-o"])
            .arg(&binary)
            .output()
            .unwrap();
        assert!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        let output = native::run_command(
            Command::new(&binary)
                .env("SOME_WORKERS", "1")
                .env("SOME_SCHEDULER_STATS", "1"),
        )
        .unwrap();
        let stats = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{stats}");
        assert_eq!(output.stdout, b"-11-1042");
        let parks: usize = stats
            .split_whitespace()
            .find_map(|field| field.strip_prefix("event_parks="))
            .unwrap()
            .parse()
            .unwrap();
        assert!(parks >= 3, "{stats}");
    }
}

#[test]
fn nested_joins_publish_every_result_on_one_two_and_four_workers() {
    let source = r#"
        fn nested(n: i64) -> i64 {
            let t = spawn(|| with (p = n) p + 1);
            join(move t)
        }
        fn main() -> void {
            let @total: i64 = 0;
            let @n: i64 = 0;
            while (n < 100) {
                let a = spawn(|| with (p = n) nested(p));
                let b = spawn(|| with (p = n) nested(p));
                total += join(move a);
                total += join(move b);
                n += 1;
            }
            print_i64(total);
        }"#;
    native::for_each_command(source, &[false, true], |backend, mut command| {
        for workers in ["1", "2", "4"] {
            let output = native::run_command(
                command
                    .env("SOME_WORKERS", workers)
                    .env("SOME_SCHEDULER_STATS", "1"),
            )
            .unwrap();
            let stats = String::from_utf8(output.stderr).unwrap();
            assert!(output.status.success(), "{stats}");
            assert_eq!(output.stdout, b"10100");
            if backend == native::Backend::Native {
                assert!(
                    stats.contains(&format!("workers={workers} created=401 completed=401 ")),
                    "{stats}"
                );
            }
        }
    });
}
