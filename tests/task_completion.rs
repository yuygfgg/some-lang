//! A task carries a completion boundary through moves, calls and erasure.

#[path = "support/program.rs"]
pub mod program;

use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};
use some_lang::mir::{CallTarget, TerminatorKind};

fn reject(source: &str, expected: CapabilityCode) {
    let errors = program::capability_rejection("completion.lang", source);
    assert!(
        errors
            .iter()
            .any(|e| e.code == DiagnosticCode::Capability(expected)),
        "{errors:?}"
    );
}

#[test]
fn only_spawn_dispatches_the_child_callable() {
    let source = r#"
fn wait<T>(t: Task<T>) -> T { join(move t) }
fn main() -> void {
    let x = boxed(42);
    let h = spawn(|| with (p = move x) unbox(move p));
    if (wait(move h) != 42) { abort(); }
}
"#;
    let checked = program::checked("summary.lang", source);
    let analysis = &checked.report.analysis;
    let mut spawns = 0;
    for (_, waiter) in analysis.waiters.iter() {
        let caller = analysis.contexts.get(waiter.caller).unwrap().key().body;
        let body = checked
            .program
            .bodies
            .iter()
            .find(|b| b.id == caller)
            .unwrap();
        let term = body.terminator_at(waiter.call_point).unwrap();
        let TerminatorKind::Call { target, .. } = &term.kind else {
            continue;
        };
        assert_ne!(target, &CallTarget::Join);
        if *target == CallTarget::Spawn {
            assert!(waiter.suspended_caller.is_unreachable());
            spawns += 1;
        }
    }
    assert_eq!(spawns, 1);
}

#[test]
fn recursive_sibling_slices_keep_the_callers_task_and_parent_grant() {
    let source = r#"
fn visit(xs: &mut [i64]) -> void {
    let n = len(&*xs);
    if (n < 2) { return; }
    let (a, b) = split_at(&mut *xs, n / 2);
    let child = spawn(|| with (left = move a) visit(move left));
    visit(move b);
    join(move child);
    xs[0] += 1;
}
fn main() -> void {
    let @data = [0, 0, 0, 0];
    visit(&mut data[..]);
    if (data[0] != 2 || data[2] != 1) { abort(); }
}
"#;
    program::run("recursive_split.lang", source);
    reject(
        &source.replace("join(move child);", "return;"),
        CapabilityCode::UnjoinedTask,
    );
    program::capability_rejection(
        "before_join.lang",
        &source.replace("visit(move b);", "visit(move b); xs[0] += 1;"),
    );
}

#[test]
fn separate_grants_at_one_factory_bind_to_each_join_destination() {
    let source = r#"
fn make(x: &mut i64) -> fn() -> &mut i64 { || with (p = move x) move p }
fn wait<T>(t: Task<T>) -> T { join(move t) }
fn main() -> void {
    let @x = 0;
    let @y = 1;
    let a = spawn(make(&mut x));
    let b = spawn(make(&mut y));
    { let r = wait(move b); *r = 22; }
    { let r = wait(move a); *r = 20; }
    if (x + y != 42) { abort(); }
}
"#;
    program::run("factory.lang", source);
    for (before, after) in [
        ("*r = 22;", "y = 3; *r = 22;"),
        ("*r = 22;", "x = 3; *r = 22;"),
        ("*r = 20;", "x = 3; *r = 20;"),
    ] {
        reject(
            &source.replace(before, after),
            CapabilityCode::ConflictingBorrow,
        );
    }
}

#[test]
fn generic_factories_preserve_owned_and_callable_results() {
    program::run(
        "factories.lang",
        r#"
struct Nested { child: Task<i64>; }
struct Pair { first: &i64; second: &i64; }
fn make<T>(x: T) -> fn() -> T { || with (p = move x) move p }
fn wait<T>(t: Task<T>) -> T { join(move t) }
fn main() -> void {
    let a = spawn(make(boxed(20)));
    let b = spawn(make(boxed(22)));
    let c = spawn(make(42));
    if (unbox(wait(move a)) + unbox(wait(move b)) != wait(move c)) { abort(); }
    let d = spawn(|| make(boxed(42)));
    let @f = wait(move d);
    if (unbox(f()) != 42) { abort(); }
    let inner = spawn(|| 42);
    let outer = spawn(make(Nested { child: move inner }));
    let result = join(move outer);
    if (join(move result.child) != 42) { abort(); }
    let @x = 20;
    let @y = 22;
    let t = spawn(make(Pair { first: &x, second: &y }));
    let pair = join(move t);
    if (*pair.first + *pair.second != 42) { abort(); }
    drop pair;
    x = 0;
    y = 0;
}
"#,
    );
}

#[test]
fn a_join_preserves_the_selected_result_variant_and_its_loans() {
    let source = r#"
fn submit(ok: bool) -> i64 {
    let @value = 40;
    let t = spawn(|| with (p = &mut value, x = ok) {
        if (x) { Result::Ok(move p) } else { Result::Err(2) }
    });
    match (join(move t)) {
        Result::Ok(r) => { *r += 2; },
        Result::Err(n) => { value += n; },
    }
    value
}
fn main() -> void {
    if (submit(true) != 42 || submit(false) != 42) { abort(); }
}
"#;
    program::run("variants.lang", source);
    reject(
        &source.replace("*r += 2;", "value = 0; *r += 2;"),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn a_write_through_a_capture_replaces_the_lender_at_join() {
    let source = r#"
fn wait(t: Task<void>) -> void { join(move t); }
fn main() -> void {
    let @old = 1;
    let @new = 2;
    let @r = &old;
    let t = spawn(|| with (p = &mut r, next = &new) { *p = next; });
    wait(move t);
    old = 3;
    if (*r != 2) { abort(); }
    drop r;
    new = 4;
}
"#;
    for code in [
        source.to_owned(),
        source.replace("    wait(move t);", "    join(move t);"),
    ] {
        program::run("replace.lang", &code);
        let last_read = code.replace("    drop r;\n", "");
        program::run("last_read.lang", &last_read);
        let kept = last_read
            .replace("let t = spawn", "let saved = r; let t = spawn")
            .replace("old = 3;", "old = 3; drop saved;");
        reject(&kept, CapabilityCode::ConflictingBorrow);
        reject(
            &last_read.replace("old = 3;", "new = 3;"),
            CapabilityCode::ConflictingBorrow,
        );
        reject(
            &code.replace("old = 3;", "new = 3;"),
            CapabilityCode::ConflictingBorrow,
        );
    }
}

#[test]
fn a_destructor_writes_back_a_replacement_before_completion() {
    let source = r#"
struct Guard { target: &mut &i64; next: &i64; }
drop(v: &mut Guard) { *(*v).target = (*v).next; }
fn consume<T>(v: T) -> fn() -> void { || with (guard = move v) {} }
fn wrap(v: Guard) -> fn() -> void { || with (guard = move v) {} }
fn main() -> void {
    let @old = 1;
    let @new = 2;
    let @r = &old;
    let g = Guard { target: &mut r, next: &new };
    drop g;
    old = 3;
    if (*r != 2) { abort(); }
    drop r;
    new = 4;
}
"#;
    for cleanup in [
        "drop g;",
        "let t = spawn(consume(move g)); join(move t);",
        "let t = spawn(wrap(move g)); join(move t);",
        "let t = spawn(|| with (guard = move g) {}); join(move t);",
        "let @group = task_group(); spawn_in(&mut group, || with (guard = move g) {}); join_group(move group);",
    ] {
        let code = source.replace("drop g;", cleanup);
        program::run("guard.lang", &code);
        reject(
            &code.replace("old = 3;", "new = 3;"),
            CapabilityCode::ConflictingBorrow,
        );
    }
}

#[test]
fn completion_does_not_restore_other_parent_holders() {
    program::run(
        "parent.lang",
        r#"
fn main() -> void {
    let @a = 0;
    let @b = 1;
    let @r = &a;
    let child = spawn(|| with (p = &a) *p);
    r = &b;
    let result = join(move child);
    a = 2;
    if (result != 0 || *r != 1) { abort(); }
}
"#,
    );
}

#[test]
fn repeated_shared_captures_do_not_import_sibling_tasks() {
    let source = r#"
fn main() -> void {
    let @x = 1;
    let @children = array::<Task<i64>>();
    for (i in 0..8) {
        push(&mut children, spawn(|| with (p = &x) *p));
    }
    for (t in move children) { if (join(move t) != 1) { abort(); } }
    x = 2;
}
"#;
    program::run("siblings.lang", source);
    reject(
        &source.replace("    for (t", "    x = 2; for (t"),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn groups_retain_external_loans_across_an_enrollment_helper() {
    let source = r#"
fn submit(group: &mut TaskGroup, x: &mut i64) -> void {
    spawn_in(group, || with (p = move x) { *p = 42; });
}
fn main() -> void {
    let @x = 0;
    let @group = task_group();
    submit(&mut group, &mut x);
    join_group(move group);
    if (x != 42) { abort(); }
}
"#;
    program::run("submit.lang", source);
    reject(
        &source.replace("    join_group", "    x = 2; join_group"),
        CapabilityCode::ConflictingBorrow,
    );
    reject(
        &source.replace(
            "    join_group(move group);\n    if (x != 42) { abort(); }",
            "",
        ),
        CapabilityCode::UnjoinedTask,
    );
    reject(
        "fn main() -> void { let group = task_group(); }",
        CapabilityCode::UnjoinedTask,
    );
}

#[test]
fn consuming_joined_array_grants_checks_each_possible_edit() {
    let source = r#"
import /task as task;
fn main() -> void {
    let @a = [1];
    let @b = [2];
    let jobs = [spawn(|| with (p = &mut a) move p),
                spawn(|| with (p = &mut b) move p)];
    let results = task::join_all(move jobs);
    for (p in move results) { push(move p, 3); }
    if (a[1] + b[1] != 6) { abort(); }
}
"#;
    program::run("joined_arrays.lang", source);
    for owner in ["a", "b"] {
        program::capability_rejection(
            "pending_grant.lang",
            &source.replace("for (p", &format!("push(&mut {owner}, 4); for (p")),
        );
    }
    program::capability_rejection(
        "pinned_array.lang",
        &source.replace(
            "push(move p, 3);",
            "let x = &(*p)[0]; push(move p, 3); drop x;",
        ),
    );
}

#[test]
fn a_group_drains_both_definite_children_of_one_helper_site() {
    let source = r#"
struct Set { slot: &mut &i64; value: &i64; }
drop(s: &mut Set) { *(*s).slot = (*s).value; }
fn send(g: &mut TaskGroup, s: Set) -> void { spawn_in(g, || with (guard = move s) {}); }
fn main() -> void {
    let @x = 1;
    let @y = 2;
    let @new = 5;
    let @a = &x;
    let @b = &y;
    let @g = task_group();
    send(&mut g, Set { slot: &mut a, value: &new });
    send(&mut g, Set { slot: &mut b, value: &new });
    join_group(move g);
    x = 0;
    y = 0;
    if (*a + *b != 10) { abort(); }
}
"#;
    program::run("two_children.lang", source);
    for bad in [
        source.replace("join_group", "x = 0; join_group"),
        source.replace("x = 0;", "new = 0;"),
        source.replace("    send(&mut g, Set { slot: &mut b", "    let flag = atomic(true); if (atomic_load(&flag)) { send(&mut g, Set { slot: &mut b")
            .replace("    join_group", "    } join_group"),
    ] {
        reject(&bad, CapabilityCode::ConflictingBorrow);
    }
}

#[test]
fn group_writeback_releases_only_definitely_replaced_references() {
    let source = r#"
fn submit(g: &mut TaskGroup, work: fn() -> void) -> void { spawn_in(g, move work); }
fn test(flag: bool) -> void {
    let @old = 1;
    let @new = 2;
    let @r = &old;
    let @group = task_group();
    submit(&mut group, || with (p = &mut r, next = &new) { *p = next; });
    join_group(move group);
    old = 3;
    if (*r != 2) { abort(); }
    drop r;
    new = 4;
}
fn main() -> void { test(true); test(false); }
"#;
    program::run("replace_group.lang", source);
    reject(
        &source.replace("old = 3;", "new = 3;"),
        CapabilityCode::ConflictingBorrow,
    );
    let optional = source
        .replace(
            "    submit(",
            "    let condition = atomic(flag); if (atomic_load(&condition)) { submit(",
        )
        .replace("    join_group", "    } join_group");
    reject(&optional, CapabilityCode::ConflictingBorrow);
}

#[test]
fn distinct_children_at_one_enrollment_site_are_alternatives() {
    let source = r#"
fn submit(g: &mut TaskGroup, work: fn() -> void) -> void { spawn_in(g, move work); }
fn test(flag: bool) -> void {
    let @a = 1;
    let @b = 2;
    let @c = 3;
    let @d = 4;
    let @r = &a;
    let @s = &c;
    let @group = task_group();
    let condition = atomic(flag);
    if (atomic_load(&condition)) {
        submit(&mut group, || with (p = &mut r, x = &b) { *p = x; });
    } else {
        submit(&mut group, || with (q = &mut s, y = &d) { *q = y; });
    }
    join_group(move group);
    drop r;
    drop s;
    a = 1; b = 2; c = 3; d = 4;
}
fn main() -> void { test(true); test(false); }
"#;
    program::run("alternatives.lang", source);
    for var in ["a", "b", "c", "d"] {
        reject(
            &source.replace("    drop r;", &format!("    {var} = 5; drop r;")),
            CapabilityCode::ConflictingBorrow,
        );
    }
}

#[test]
fn a_worker_owns_its_capture_cleanup() {
    for body in [
        "let t = spawn(|| with (child = move h) {}); join(move t);",
        "let @g = task_group(); spawn_in(&mut g, || with (child = move h) {}); join_group(move g);",
    ] {
        let code = format!("fn main() -> void {{ let h = spawn(|| 1); {body} }}");
        reject(&code, CapabilityCode::UnjoinedTask);
        program::run(
            "nested_join.lang",
            &code.replace("move h) {}", "move h) { let _ = join(move child); }"),
        );
    }
    program::run(
        "nested_result.lang",
        r#"
fn main() -> void {
    let inner = spawn(|| 42);
    let outer = spawn(|| with (child = move inner) move child);
    let result = join(move outer);
    if (join(move result) != 42) { abort(); }
}
"#,
    );
    reject(
        "fn main() -> void { let t = spawn(|| with (n = boxed(42)) &*n); let r = join(move t); }",
        CapabilityCode::SurvivingDependency,
    );
}

#[test]
fn borrowed_caller_storage_cannot_retain_a_callee_local() {
    for source in [
        r#"
fn submit(group: &mut TaskGroup) -> void {
    let @x = 0;
    spawn_in(group, || with (p = &mut x) { *p = 42; });
}
fn main() -> void {
    let @group = task_group();
    submit(&mut group);
    join_group(move group);
}"#,
        r#"
import /task as task;
fn main() -> void {
    task::scope(|group: &mut TaskGroup| {
        let @x = 0;
        spawn_in(group, || with (p = &mut x) { *p = 42; });
    });
}"#,
        r#"
fn store(xs: &mut Array<&i64>) -> void {
    let x = 1;
    push(xs, &x);
}
fn main() -> void {
    let @xs = array::<&i64>();
    store(&mut xs);
}"#,
    ] {
        reject(source, CapabilityCode::SurvivingDependency);
    }
}

#[test]
fn a_task_group_stays_in_its_parent_through_erasure() {
    for body in [
        "let t = spawn(|| with (p = move g) join_group(move p));",
        "let w = boxed(move g); let t = spawn(|| with (p = move w) join_group(unbox(move p)));",
        "let w = Wrap { owner: move g }; let t = spawn(|| with (p = move w) join_group(move p.owner));",
        "let @w = array::<TaskGroup>(); push(&mut w, move g); let t = spawn(|| with (p = move w) { for (v in move p) { join_group(move v); } });",
        "let f = || with (p = move g) join_group(move p); let t = spawn(|| with (run = move f) run());",
    ] {
        let code = format!("struct Wrap {{ owner: TaskGroup; }} fn main() -> void {{ let @g = task_group(); {body} join(move t); }}");
        reject(&code, CapabilityCode::ThreadSafety);
    }
    reject(
        "fn main() -> void { let @g = task_group(); let t = spawn(|| with (p = &mut g) spawn_in(&mut *p, || {})); join(move t); join_group(move g); }",
        CapabilityCode::ThreadSafety,
    );
    reject(
        r#"
struct Wrapped { group: TaskGroup; }
unsafe impl Send for Wrapped;
fn main() -> void {
    let wrap = Wrapped { group: task_group() };
    let h = spawn(|| with (w = move wrap) { join_group(move w.group); });
    join(move h);
}
"#,
        CapabilityCode::ThreadSafety,
    );
}
