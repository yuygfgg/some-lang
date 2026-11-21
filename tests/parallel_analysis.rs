//! Capability checks across frame completion and shared-package handoff.

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::driver::{check_main, compile_mir_test_source};

fn check(source: &str) -> Vec<String> {
    let program = compile_mir_test_source("parallel.lang", source).expect("typed MIR");
    match check_main(program, &AnalysisLimits::default()) {
        Ok(_) => Vec::new(),
        Err(errors) => errors.into_iter().map(|d| d.message).collect(),
    }
}

fn accepts(source: &str) {
    assert_eq!(check(source), Vec::<String>::new());
}

fn rejects(source: &str, reason: &str) {
    let diagnostics = check(source);
    assert!(
        diagnostics.iter().any(|d| d.contains(reason)),
        "{diagnostics:?}"
    );
}

#[test]
fn child_return_transfers_a_loan_through_a_join_helper() {
    let source = r#"
fn wait(t: Task<&mut i64>) -> &mut i64 { join(move t) }
fn main() -> void {
    let @x: i64 = 0;
    let t = spawn(|| with (p = &mut x) move p);
    { let p = wait(move t); *p = 3; }
    print_i64(x);
}"#;
    accepts(source);
    rejects(
        &source.replace("*p = 3", "print_i64(x); *p = 3"),
        "readable",
    );
}

#[test]
fn nested_worker_releases_the_grandparents_loan_at_completion() {
    accepts(
        r#"
fn main() -> void {
    let @x: i64 = 0;
    let worker = spawn(|| with (p = &mut x) {
        let nested = spawn(|| with (p = move p) { *p = 4; });
        join(move nested);
    });
    join(move worker);
    print_i64(x);
}"#,
    );
}

#[test]
fn cleanup_and_return_check_task_obligations() {
    rejects("fn main() -> void { let t = spawn(|| 1); }", "destroy");
    rejects(
        r#"
fn leak() -> Task<i64> { spawn(|| 1) }
fn main() -> void { let t = leak(); print_i64(join(move t)); }
"#,
        "join this task",
    );
}

#[test]
fn removing_an_array_member_transfers_its_join_obligation() {
    accepts("fn main() -> void { let @tasks = [spawn(|| 1)]; let t = remove(&mut tasks, 0); join(move t); }");
    rejects(
        "fn main() -> void { let @tasks = [spawn(|| 1)]; clear(&mut tasks); }",
        "Clear",
    );
}

#[test]
fn child_failure_reaches_nonreturning_parent_without_a_join() {
    rejects(
        r#"
fn main() -> void {
    let worker = spawn(|| {
        let @x: i64 = 1;
        let a = &mut x;
        let b = &mut x;
        *a = *b;
    });
    while (true) {}
}"#,
        "borrow",
    );
}

#[test]
fn retained_handle_keeps_an_external_borrow_alive() {
    accepts(
        r#"
fn main() -> void {
    let x: i64 = 9;
    let first = shared(&x);
    let second = retain(&first);
    release(move first);
    match (try_claim(&second)) {
        Option::Some(@claim) => {
            { let p = claim_mut(&mut claim); print_i64(**p); }
            publish(move claim);
        },
        Option::None => { abort(); },
    }
    release(move second);
}"#,
    );
    rejects(
        r#"
fn leak() -> Shared<&i64> {
    let x: i64 = 9;
    let group = shared(&x);
    let other = retain(&group);
    release(move group);
    move other
}
fn main() -> void { let g = leak(); release(move g); }
"#,
        "storage",
    );
}

#[test]
fn publisher_cannot_export_a_new_local_loan_to_existing_handles() {
    rejects(
        r#"
fn main() -> void {
    let x: i64 = 0;
    let group = shared(&x);
    let other = retain(&group);
    {
        let short: i64 = 1;
        match (try_claim(&group)) {
            Option::Some(@c) => {
                { let p = claim_mut(&mut c); *p = &short; }
                publish(move c);
            },
            Option::None => {},
        }
    }
    release(move group);
    release(move other);
}"#,
        "publish",
    );
}
