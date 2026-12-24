use std::process::Command;

#[path = "support/native.rs"]
mod native;
#[cfg(feature = "native")]
#[path = "support/native/scheduler_fixture.rs"]
mod scheduler_fixture;

#[cfg(feature = "native")]
#[test]
fn wakes_publish_saved_stacks_once_and_respect_thread_affinity() {
    let dir = tempfile::tempdir().unwrap();
    let binary = dir.path().join("scheduler");
    for optimize in [false, true] {
        scheduler_fixture::compile(&binary, optimize);
        // Pool scenarios include one park for the root joining the scenario.
        for (workers, mode, parks) in [
            ("2", "events", 2),
            ("1", "parallel", 1),
            ("2", "parallel", 1),
            ("2", "handoff", 3),
            ("2", "budget-handoff", 2),
            ("1", "group", 5),
            ("2", "steal", 3),
            ("1", "mixed", 4),
            ("1", "batch", 66),
            ("8", "burst", 2),
            ("1", "budget", 1),
            ("1", "direct", 2),
            ("1", "select", 3),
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
            let rotations = usize::from(matches!(mode, "budget" | "budget-handoff"));
            assert!(
                stats.contains(&format!(" budget_yields={rotations} ")),
                "{stats}"
            );
        }
        let output = native::run_command(
            Command::new(&binary)
                .arg("bad-direct")
                .env("SOME_WORKERS", "1"),
        )
        .unwrap();
        assert_eq!(output.status.code(), Some(4));
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("a NoPark job attempted to suspend")
        );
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
fn a_group_publishes_completion_only_after_parking_capture_cleanup() {
    // The closure itself only loads an atomic. Its retained capture needs
    // a task stack because the destructor joins a nested child.
    let source = r#"
        struct Guard { n: &Atomic<i64>; }
        drop(g: &mut Guard) {
            let child = spawn(|| 42);
            let _ = atomic_fetch_add((*g).n, join(move child));
        }
        fn main() -> void {
            let count: Atomic<i64> = atomic(0);
            let @group = task_group();
            let guard = Guard { n: &count };
            spawn_in(&mut group, || with (item = move guard) {
                let _ = atomic_load(item.n);
            });
            join_group(move group);
            if (atomic_load(&count) != 42) { abort(); }
        }"#;
    native::for_each_command(source, &[false, true], |backend, mut command| {
        for workers in ["1", "2"] {
            let result = native::run_command(
                command
                    .env("SOME_WORKERS", workers)
                    .env("SOME_SCHEDULER_STATS", "1"),
            )
            .unwrap();
            assert!(result.status.success(), "{result:?}");
            if backend == native::Backend::Native && workers == "1" {
                let stats = String::from_utf8(result.stderr).unwrap();
                // The destructor must park on the only worker. The root
                // can reach the group join before or after it finishes.
                assert!(
                    stats.contains("join_parks=1 ") || stats.contains("join_parks=2 "),
                    "{stats}"
                );
            }
        }
    });
}

#[test]
fn nested_joins_publish_every_result_on_one_two_and_four_workers() {
    let source = r#"
        import /fmt/raw as out;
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
            out::write_i64(total);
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
