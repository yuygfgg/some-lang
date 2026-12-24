//! End-to-end checks of task ownership, completion and scheduling.

#[path = "support/native.rs"]
mod native;

use native::Backend;

fn check_workers(source: &str, expected: &[u8]) {
    native::for_each_command(source, &[false, true], |backend, mut command| {
        for workers in ["1", "2", "4"] {
            let result = native::run_command(command.env("SOME_WORKERS", workers)).unwrap();
            assert!(
                result.status.success(),
                "{backend:?}, {workers} workers: {}",
                String::from_utf8_lossy(&result.stderr)
            );
            assert_eq!(result.stdout, expected, "{backend:?}, {workers} workers");
        }
    });
}

#[test]
fn join_all_preserves_order_moves_and_errors() {
    check_workers(
        r#"
        import /fmt/raw as out;
        import /task as task;

        fn work(n: i64) -> Result<Box<i64>, i64> {
            if (n == 3) { return Result::Err(n); }
            Result::Ok(boxed(n))
        }
        fn main() -> void {
            let empty = task::join_all(array::<Task<i64>>());
            if (len(&empty[..]) != 0) { abort(); }
            let @children = array::<Task<Result<Box<i64>, i64>>>();
            let first = boxed(0);
            push(&mut children, spawn(|| with (p = move first) work(unbox(move p))));
            for (i in 1..16) {
                push(&mut children, spawn(|| with (n = i as i64) work(n)));
            }
            let results = task::join_all(move children);
            let @count: i64 = 0;
            for (outcome in move results) {
                match (move outcome) {
                    Result::Ok(v) => { if (count == 3 || unbox(move v) != count) { abort(); } },
                    Result::Err(n) => { if (n != 3 || n != count) { abort(); } },
                }
                count += 1;
            }
            out::write_i64(count);
        }"#,
        b"16",
    );
}

#[test]
fn a_batch_can_return_closures_and_owed_handles() {
    check_workers(
        r#"
        import /fmt/raw as out;
        import /task as task;
        fn add(n: i64) -> fn(i64) -> i64 { |x: i64| with (d = n) x + d }
        fn multiply(n: i64) -> fn(i64) -> i64 { |x: i64| with (k = n) x * k }

        fn main() -> void {
            let @work = array::<Task<fn(i64) -> i64>>();
            push(&mut work, spawn(|| multiply(4)));
            let @outer = array::<Task<Task<i64>>>();
            for (i in 0..3) {
                push(&mut work, spawn(|| with (n = i as i64) add(n)));
                let child = spawn(|| with (n = i as i64) n);
                push(&mut outer, spawn(|| with (h = move child) move h));
            }
            let functions = task::join_all(move work);
            let values = task::join_all(task::join_all(move outer));
            let @sum: i64 = 0;
            for (@f in move functions) { sum += f(3); }
            out::write_i64(sum + values[2]);
        }
        "#,
        b"26",
    );
}

#[test]
fn a_scope_waits_for_children_after_an_early_error() {
    check_workers(
        r#"
        import /fmt/raw as out;
        import /task as task;

        fn enroll(group: &mut TaskGroup, n: &Atomic<i64>) -> Result<void, i64> {
            for (i in 0..32) {
                spawn_in(group, || with (value = n) {
                    let _ = atomic_fetch_add(value, 1);
                });
            }
            Result::Err(7)
        }

        fn main() -> void {
            let n: Atomic<i64> = atomic(0);
            let result = task::scope(|group: &mut TaskGroup| with (value = &n) {
                enroll(group, value)?;
                Result::Ok(())
            });
            match (result) {
                Result::Err(7) => {},
                _ => abort(),
            }
            out::write_i64(atomic_load(&n));
        }"#,
        b"32",
    );
}

#[test]
fn joins_and_nested_groups_share_one_worker() {
    check_workers(
        r#"
        import /fmt/raw as out;
        import /task as task;
        fn main() -> void {
            let n: Atomic<i64> = atomic(0);
            task::scope(|outer: &mut TaskGroup| with (total = &n) {
                spawn_in(outer, || with (p = total) {
                    let @inner = task_group();
                    spawn_in(&mut inner, || with (q = p) {
                        let t = spawn(|| 42);
                        atomic_store(q, join(move t));
                    });
                    join_group(move inner);
                });
            });
            out::write_i64(atomic_load(&n));
        }"#,
        b"42",
    );
}

#[test]
fn owned_capture_cleanup_can_park_before_group_or_batch_completion() {
    check_workers(
        r#"
        import /fmt/raw as out;
        import /task as task;

        struct Guard { counter: &Atomic<i64>; }
        drop(g: &mut Guard) {
            let pending = spawn(|| 1);
            let _ = atomic_fetch_add((*g).counter, join(move pending));
        }

        fn main() -> void {
            let counter: Atomic<i64> = atomic(0);
            let one = Guard { counter: &counter };
            let two = Guard { counter: &counter };
            let @group = task_group();
            spawn_in(&mut group, || with (g = move one) {});
            let @handles = array::<Task<void>>();
            push(&mut handles, spawn(|| with (g = move two) {}));
            let values = task::join_all(move handles);
            if (len(&values[..]) != 1) { abort(); }
            join_group(move group);
            out::write_i64(atomic_load(&counter));
        }"#,
        b"2",
    );
}

#[test]
fn a_single_signal_releases_all_waiters_in_a_group() {
    check_workers(
        r#"
        import /fmt/raw as out;
        import /task as task;
        import /wait as w;

        fn main() -> void {
            let remaining: Atomic<i64> = atomic(64);
            let arrived = w::event();
            let gate = w::event();
            let total: Atomic<i64> = atomic(0);
            task::scope(|group: &mut TaskGroup| with (
                left = &remaining, ready = &arrived, go = &gate, sum = &total
            ) {
                for (i in 0..64) {
                    spawn_in(group, || with (n = i as i64) {
                        if (atomic_fetch_sub(left, 1) == 1) { w::signal(ready); }
                        w::wait(go);
                        let _ = atomic_fetch_add(sum, n);
                    });
                }
                w::wait(ready);
                w::signal(go);
            });
            out::write_i64(atomic_load(&total));
        }"#,
        b"2016",
    );
}

#[test]
fn repeated_ready_waits_give_other_tasks_a_turn() {
    native::for_each_command(
        r#"
        import /wait as w;
        fn share_worker() -> void {
            let ready = w::event();
            w::signal(&ready);
            let flag: Atomic<i64> = atomic(0);
            let t = spawn(|| with (f = &flag) atomic_store(f, 1));
            for (i in 0..1024) {
                if (atomic_load(&flag) != 0) { break; }
                w::wait(&ready);
            }
            if (atomic_load(&flag) != 1) { abort(); }
            join(move t);
        }
        fn main() -> void { join(spawn(|| share_worker())); }"#,
        &[false, true],
        |backend, mut cmd| {
            let run = native::run_command(
                cmd.env("SOME_WORKERS", "1")
                    .env("SOME_SCHEDULER_STATS", "1"),
            )
            .unwrap();
            assert!(run.status.success(), "{run:?}");
            assert!(run.stdout.is_empty());
            if backend == Backend::Native {
                let stats = String::from_utf8(run.stderr).unwrap();
                assert!(
                    stats
                        .split_whitespace()
                        .any(|item| item == "budget_yields=1"),
                    "{stats}"
                );
                assert!(
                    stats.split_whitespace().any(|item| item == "event_parks=0"),
                    "{stats}"
                );
                assert!(
                    stats.split_whitespace().any(|item| item == "direct_jobs=1"),
                    "{stats}"
                );
            }
        },
    );
}

#[test]
fn the_group_reclaims_finished_children_before_close() {
    use some_lang::{
        driver::{build_runtime_program, check_main, compile_source},
        runtime::{ExecutionLimits, ExecutionOutcome, Machine},
    };
    let source = r#"
        fn main() -> void {
            let @group = task_group();
            for (i in 0..512) {
                spawn_in(&mut group, || {});
            }
            join_group(move group);
        }
    "#;
    let checked = check_main(
        compile_source("groups.lang", source).unwrap(),
        &Default::default(),
    )
    .unwrap();
    let program = build_runtime_program(&checked.program);
    let entry = checked.program.body_of[&checked.program.entry_main().unwrap().def_id];
    let mut peak = 0;
    let mut machine = Machine::new(&program, ExecutionLimits::default());
    let outcome = machine.execute_with_boundary(entry, |m| peak = peak.max(m.tasks().count()));
    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "{outcome:?}"
    );
    assert!(peak < 8, "retained {peak} tasks");
    assert_eq!(machine.tasks().count(), 1);
}
