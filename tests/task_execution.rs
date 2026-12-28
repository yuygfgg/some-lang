//! Execute typed task MIR independently of the capability checker.

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::driver::{build_runtime_program, check_main, compile_source, execute_checked};
use some_lang::ids::ActivationId;
use some_lang::runtime::machine::TaskState;
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine};

fn scheduled(
    source: &str,
    select: impl FnMut(&Machine<'_>) -> Option<ActivationId>,
) -> ExecutionOutcome {
    let compiled = compile_source("task_execution.lang", source)
        .unwrap_or_else(|errors| panic!("failed to compile fixture: {errors:#?}"));
    let main = compiled.body_of[&compiled.entry_main().unwrap().def_id];
    let runtime = build_runtime_program(&compiled);
    Machine::new(&runtime, ExecutionLimits::default()).execute_with_scheduler(main, select)
}

fn run(source: &str, newest_first: bool) -> (ExecutionOutcome, bool) {
    let mut saw_wait = false;
    let outcome = scheduled(source, |machine| {
        saw_wait |= machine
            .tasks()
            .any(|(_, state, _)| matches!(state, TaskState::Waiting(_)));
        let mut ready = machine
            .tasks()
            .filter(|(_, state, _)| *state == TaskState::Runnable)
            .map(|(id, _, _)| id);
        if newest_first {
            ready.last()
        } else {
            ready.next()
        }
    });
    (outcome, saw_wait)
}

fn assert_returns(outcome: ExecutionOutcome) {
    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "{outcome:?}"
    );
}

#[test]
fn join_blocks_only_the_current_task_and_handles_early_completion() {
    let source = r#"
        fn twice(n: i64) -> i64 { n * 2 }
        fn wait(t: Task<i64>) -> i64 { join(move t) }
        fn main() -> void {
            let n = 21;
            let t = spawn(|| twice(n));
            if (wait(move t) != 42) { abort(); }
        }
    "#;
    for newest_first in [false, true] {
        let (outcome, waited) = run(source, newest_first);
        assert_returns(outcome);
        assert_eq!(waited, !newest_first);
    }
}

#[test]
fn nested_task_and_returned_reference_preserve_the_lender() {
    let source = r#"
        fn main() -> void {
            let n = 31;
            let t = spawn(|| with (r = &n) {
                let inner = spawn(|| r);
                join(move inner)
            });
            let result = join(move t);
            if (*result != 31) { abort(); }
        }
    "#;
    for newest_first in [false, true] {
        assert_returns(run(source, newest_first).0);
    }
}

#[test]
fn cancellation_is_observed_by_the_target_task() {
    let source = r#"
        fn main() -> void {
            let t = spawn(|| {
                while (!cancel_requested()) {}
                27
            });
            request_cancel(&t);
            request_cancel(&t);
            if (cancel_requested()) { abort(); }
            if (join(move t) != 27) { abort(); }
        }
    "#;
    assert_returns(run(source, false).0);
}

#[test]
fn dropping_a_live_handle_fails_even_if_the_worker_completed() {
    let source = r#"
        fn main() -> void {
            let t = spawn(|| 1);
            drop t;
        }
    "#;
    for newest_first in [false, true] {
        assert!(matches!(
            run(source, newest_first).0,
            ExecutionOutcome::ResourceViolation { .. }
        ));
    }
}

#[test]
fn child_abort_is_process_wide() {
    let source = r#"
        fn worker() -> i64 { abort(); }
        fn main() -> void {
            let t = spawn(|| worker());
            let _ = join(move t);
        }
    "#;
    for newest_first in [false, true] {
        assert!(
            matches!(run(source, newest_first).0, ExecutionOutcome::Aborted { output, .. } if output.is_empty())
        );
    }
}

fn assert_checked_schedules(source: &str) {
    let compiled = compile_source("checked_tasks.lang", source).unwrap();
    let checked = check_main(compiled, &AnalysisLimits::default()).unwrap();
    assert_returns(execute_checked(&checked, ExecutionLimits::default()));
    for newest_first in [false, true] {
        assert_returns(run(source, newest_first).0);
    }
}

#[test]
fn a_worker_can_borrow_one_capture_and_move_another_in_the_same_call() {
    assert_checked_schedules(
        r#"
        fn add(x: &mut i64, value: Box<i64>) -> i64 {
            *x += unbox(move value);
            *x
        }
        fn main() -> void {
            let task = spawn(|| with (x = 5, value = boxed(7)) {
                add(&mut x, move value)
            });
            if (join(move task) != 12) { abort(); }
        }
    "#,
    );
}

#[test]
fn each_worker_keeps_its_slice_and_join_preserves_independent_writes() {
    let source = r#"
        fn main() -> void {
            let @a: [i64; 2] = [0, 0];
            let (left, right) = split_at(&mut a[..], 1);
            let x = spawn(|| with (w = move left) { w[0] = 31; });
            let y = spawn(|| with (w = move right) { w[0] = 32; });
            let @parent: i64 = 0;
            parent += 1;
            join(move y);
            join(move x);
            if (a[0] != 31 || a[1] != 32 || parent != 1) { abort(); }
        }
    "#;
    assert_checked_schedules(source);
    let mut first_completions = Vec::new();
    for right_first in [false, true] {
        let mut first_completed = None;
        let outcome = scheduled(source, |machine| {
            let mut tasks = machine.tasks();
            let (parent, state, _) = tasks.next().unwrap();
            for (id, state, _) in tasks {
                if matches!(state, TaskState::Completed(_)) {
                    first_completed.get_or_insert(id);
                }
            }
            if state == TaskState::Runnable {
                return Some(parent);
            }
            let mut children = machine
                .tasks()
                .filter(|(_, state, _)| *state == TaskState::Runnable);
            if right_first {
                children.last()
            } else {
                children.next()
            }
            .map(|(id, _, _)| id)
        });
        assert_returns(outcome);
        first_completions.push(first_completed.unwrap());
    }
    assert_ne!(first_completions[0], first_completions[1]);
}

#[test]
fn join_returns_the_childs_exclusive_slice_and_releases_it_at_result_drop() {
    let source = r#"
        fn main() -> void {
            let @a: [i64; 2] = [10, 11];
            let t = spawn(|| with (s = &mut a[..]) move s);
            {
                let p = join(move t);
                p[0] = 29;
                if (p[1] != 11) { abort(); }
            }
            if (a[0] != 29) { abort(); }
        }
    "#;
    assert_checked_schedules(source);
}

#[test]
fn child_loan_blocks_early_access_and_remains_live_in_the_joined_result() {
    for access in [
        "out::write_i64(a[0]); let p = join(move t); out::write_i64(p[0]);",
        "let p = join(move t); out::write_i64(a[0]); p[0] = 1;",
    ] {
        let source = format!(
            "import /fmt/raw as out;
        fn main() -> void {{
            let @a: [i64; 1] = [10];
            let t = spawn(|| with (s = &mut a[..]) move s);
            {access}
        }}"
        );
        let compiled = compile_source("conflicting_tasks.lang", &source).unwrap();
        assert!(check_main(compiled, &AnalysisLimits::default()).is_err());
        assert!(matches!(
            run(&source, false).0,
            ExecutionOutcome::ResourceViolation { .. }
        ));
    }
}

#[test]
fn returning_a_reference_to_worker_storage_fails_at_completion() {
    let source = r#"
        import /fmt/raw as out;
        fn main() -> void {
            let t = spawn(|| { let n: i64 = 31; &n });
            let p = join(move t);
            out::write_i64(*p);
        }
    "#;
    let compiled = compile_source("expired_task_result.lang", source).unwrap();
    assert!(check_main(compiled, &AnalysisLimits::default()).is_err());
    assert!(matches!(
        run(source, false).0,
        ExecutionOutcome::ResourceViolation { .. }
    ));
}

#[test]
fn join_preserves_an_error_result_and_its_payload() {
    assert_checked_schedules(
        r#"
        import /unwrap;
        fn worker() -> Result<i64, i64> { Result::Err(13) }
        fn main() -> void {
            let t = spawn(|| worker());
            if (join(move t).unwrap_err() != 13) { abort(); }
        }
    "#,
    );
}

#[test]
fn joining_the_same_handle_twice_fails_even_for_an_empty_worker() {
    let source = r#"
        fn main() -> void {
            let t = spawn(|| {});
            join(move t);
            join(move t);
        }
    "#;
    let compiled = compile_source("duplicate_join.lang", source).unwrap();
    assert!(check_main(compiled, &AnalysisLimits::default()).is_err());
    assert!(matches!(
        run(source, true).0,
        ExecutionOutcome::ResourceViolation { .. }
    ));
}
