//! Collection ownership across complete and partial consuming traversals.

#[path = "support/program.rs"]
pub mod program;

use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};

fn reject(source: &str, expected: CapabilityCode) {
    let errors = program::capability_rejection("consume.lang", source);
    assert!(
        errors
            .iter()
            .any(|e| e.code == DiagnosticCode::Capability(expected)),
        "{errors:?}"
    );
}

#[test]
fn an_exhausted_cursor_discharges_only_the_remaining_family() {
    let source = r#"
fn main() -> void {
    let @children = array::<Task<i64>>();
    for (i in 0..8) {
        let task = spawn(|| 1);
        push(&mut children, move task);
    }
    let @sum: i64 = 0;
    for (t in move children) {
        sum += join(move t);
        NEXT
    }
    if (sum != 8) { abort(); }
}
"#;
    program::run("complete.lang", &source.replace("NEXT", "continue;"));
    for exit in ["break;", "return;"] {
        reject(&source.replace("NEXT", exit), CapabilityCode::UnjoinedTask);
    }
    reject(
        &source
            .replace("NEXT", "")
            .replace("sum += join(move t);", ""),
        CapabilityCode::UnjoinedTask,
    );
}

#[test]
fn a_consuming_loop_may_transfer_handles_to_another_collection() {
    let source = r#"
fn main() -> void {
    let @work = array::<Task<void>>();
    for (i in 0..3) { push(&mut work, spawn(|| {})); }
    let @next = array::<Task<void>>();
    for (t in move work) { push(&mut next, move t); }
    FINISH
}
"#;
    program::run(
        "forward.lang",
        &source.replace("FINISH", "for (t in move next) { join(move t); }"),
    );
    for exit in ["", "clear(&mut next);", "join(remove(&mut next, 0));"] {
        reject(
            &source.replace("FINISH", exit),
            CapabilityCode::UnjoinedTask,
        );
    }
}

#[test]
fn propagating_a_child_error_still_owns_the_unvisited_suffix() {
    let source = r#"
fn child() -> Result<void, i64> { Result::Err(1) }
fn work() -> Result<void, i64> {
    let children = [spawn(|| child()), spawn(|| child())];
    for (t in move children) { join(move t)?; }
    Result::Ok(())
}
fn main() -> void { let _ = work(); }
"#;
    reject(source, CapabilityCode::UnjoinedTask);
}

#[test]
fn a_cursor_never_disposes_an_obligation_inside_the_selected_record() {
    let source = r#"
struct Job { task: Task<i64>; }
fn main() -> void {
    let jobs = [Job { task: spawn(|| 17) }, Job { task: spawn(|| 25) }];
    let @sum: i64 = 0;
    for (job in move jobs) { sum += join(move job.task); }
    if (sum != 42) { abort(); }
}
"#;
    program::run("records.lang", source);
    reject(
        &source.replace("sum += join(move job.task);", ""),
        CapabilityCode::UnjoinedTask,
    );
}

#[test]
fn claims_require_the_same_exhaustion_proof_as_tasks() {
    let source = r#"
import /unwrap;
fn main() -> void {
    let a = shared(1);
    let b = shared(2);
    let claims = [try_claim(&a).unwrap(), try_claim(&b).unwrap()];
    for (c in move claims) { publish(move c); NEXT }
    release(move a);
    release(move b);
}
"#;
    program::run("claims.lang", &source.replace("NEXT", ""));
    reject(
        &source.replace("NEXT", "break;"),
        CapabilityCode::InvalidClaim,
    );
}

#[test]
fn length_erasure_transfers_result_loans_across_a_generic_collection_call() {
    let source = r#"
fn collect<R>(tasks: Array<Task<R>>) -> Array<R> {
    let @results = array::<R>();
    for (t in move tasks) { push(&mut results, join(move t)); }
    move results
}
fn main() -> void {
    let @x: i64 = 17;
    let @y: i64 = 25;
    let a = spawn(|| with (p = &mut x) move p);
    let b = spawn(|| with (p = &mut y) move p);
    let values = collect([move a, move b]);
    drop values;
    if (x + y != 42) { abort(); }
}
"#;
    program::run("result_loans.lang", source);
    for name in ["x", "y"] {
        reject(
            &source.replace("drop values;", &format!("{name} = 0; drop values;")),
            CapabilityCode::ConflictingBorrow,
        );
    }
}

#[test]
fn only_the_empty_edge_discharges_the_remaining_array() {
    let source = r#"
struct Job { worker: Task<i64>; }
fn drain(@jobs: Array<Job>) -> void {
    if (len(&jobs[..]) == 0) { return; }
    while (len(&jobs[..]) != 0) {
        let last = len(&jobs[..]) - 1;
        let job = remove(&mut jobs, last);
        let _ = join(move job.worker);
    }
}
fn main() -> void {
    drain([Job { worker: spawn(|| 1) }, Job { worker: spawn(|| 2) }]);
    drain([]);
}
"#;
    program::run("drain.lang", source);
    let helpers = r#"
fn empty<T>(xs: &Array<T>) -> bool { 0 == size(&(*xs)[..]) }
fn size<T>(xs: &[T]) -> usize { len(xs) }
"#;
    let wrapped = format!("{helpers}{source}");
    for (test, loop_test) in [
        ("0 == len(&jobs[..])", "0 < len(&jobs[..])"),
        ("size(&jobs[..]) == 0", "size(&jobs[..]) != 0"),
        ("empty(&jobs)", "!empty(&jobs)"),
    ] {
        let input = wrapped
            .replace("len(&jobs[..]) == 0", test)
            .replace("len(&jobs[..]) != 0", loop_test);
        program::run("counted_drain.lang", &input);
    }
    for invalid in [
        wrapped.replace("len(&jobs[..]) == 0", "size(&jobs[..0]) == 0"),
        wrapped.replace(
            "len(&jobs[..]) == 0",
            "__strided_len(__strided(&jobs[..], 2, 2)) == 0",
        ),
        wrapped.replace(
            "if (len(&jobs[..]) == 0)",
            "let (_, rest) = __split_lane(__lanes_mut(&mut jobs[..], 1));
             if (__lane_count(&*rest) == 0)",
        ),
        wrapped
            .replace("len(&jobs[..]) == 0", "empty(&jobs)")
            .replace("0 == size(&(*xs)[..])", "0 == size(&(*xs)[..0])"),
        wrapped.replace(
            "if (len(&jobs[..]) == 0)",
            "let done = empty(&jobs); push(&mut jobs, Job { worker: spawn(|| 3) }); if (done)",
        ),
    ] {
        reject(&invalid, CapabilityCode::UnjoinedTask);
    }
    for invalid in [
        source.replace("jobs[..]) == 0", "jobs[..0]) == 0"),
        source.replace("== 0", "!= 0"),
        source.replace("let _ = join(move job.worker);", ""),
        source.replace("join(move job.worker);", "join(move job.worker); break;"),
        source.replace(
            "return;",
            "push(&mut jobs, Job { worker: spawn(|| 3) }); return;",
        ),
    ] {
        reject(&invalid, CapabilityCode::UnjoinedTask);
    }
}

#[test]
fn a_single_remove_does_not_consume_the_opaque_remainder() {
    let source = r#"
fn take(@a: Array<Task<i64>>) -> i64 {
    let result = join(remove(&mut a, 0));
    REST
    result
}
fn main() -> void {
    let a = [spawn(|| 1), spawn(|| 2)];
    let _ = take(move a);
}
"#;
    program::run(
        "remove.lang",
        &source.replace("REST", "for (t in move a) { let _ = join(move t); }"),
    );
    reject(&source.replace("REST", ""), CapabilityCode::UnjoinedTask);
    reject(
        &source.replace("REST", "clear(&mut a);"),
        CapabilityCode::UnjoinedTask,
    );
}

#[test]
fn length_erasure_retains_sibling_tasks_on_their_own_field_paths() {
    let source = r#"
struct Pair { a: Task<i64>; b: Task<i64>; }
fn drain(jobs: Array<Pair>) -> i64 {
    let @sum: i64 = 0;
    for (job in move jobs) {
        sum += join(move job.a);
        sum += join(move job.b);
    }
    sum
}
fn main() -> void {
    let @jobs = array::<Pair>();
    for (i in 0..2) {
        push(&mut jobs, Pair { a: spawn(|| 4), b: spawn(|| 17) });
    }
    if (drain(move jobs) != 42) { abort(); }
    if (drain([Pair { a: spawn(|| 1), b: spawn(|| 2) }]) != 3) { abort(); }
}
"#;
    program::run("two_jobs.lang", source);
    reject(
        &source.replace("sum += join(move job.b);", ""),
        CapabilityCode::UnjoinedTask,
    );
}

#[test]
fn a_weak_update_cannot_destroy_a_pending_task() {
    let source = r#"
fn main() -> void {
    let @tasks = array::<Task<i64>>();
    for (i in 0..2) { push(&mut tasks, spawn(|| 1)); }
    REPLACE
    for (task in move tasks) { let _ = join(move task); }
}
"#;
    for update in [
        "tasks[0] = spawn(|| 2);",
        "drop tasks[0];",
        "let r = &mut tasks[0]; *r = spawn(|| 2); drop r;",
        "let r = &mut tasks[0]; drop *r; drop r;",
    ] {
        reject(
            &source.replace("REPLACE", update),
            CapabilityCode::UnjoinedTask,
        );
    }
}

#[test]
fn removal_projects_the_selected_record_and_keeps_the_surviving_family() {
    let source = r#"
struct Job { task: Task<i64>; value: i64; }
fn first(@jobs: Array<Job>) -> i64 {
    jobs[0].value = 35;
    let x = remove(&mut jobs, 0);
    let n = join(move x.task);
    REST
    n + x.value
}
fn main() -> void {
    let jobs = [Job { task: spawn(|| 7), value: 0 }, Job { task: spawn(|| 9), value: 1 }];
    if (first(move jobs) != 42) { abort(); }
}
"#;
    program::run(
        "remove_record.lang",
        &source.replace(
            "REST",
            "for (t in move jobs) { let _ = join(move t.task); }",
        ),
    );
    reject(&source.replace("REST", ""), CapabilityCode::UnjoinedTask);
}

#[test]
fn a_selected_tag_excludes_only_the_other_variant_payloads() {
    let source = r#"
enum Job { Zero, One(Task<i64>), Two(Task<i64>, Task<i64>) }
fn consume(jobs: Array<Job>) -> i64 {
    let @sum: i64 = 0;
    for (t in move jobs) {
        match (move t) {
            Job::One(a) => { sum += join(move a); },
            Job::Two(a,b) => { sum += join(move a); sum += join(move b); },
            Job::Zero => {},
        }
    }
    sum
}
fn main() -> void {
    let jobs = [Job::Zero, Job::One(spawn(|| 10)), Job::Two(spawn(|| 30), spawn(|| 2))];
    if (consume(move jobs) != 42) { abort(); }
}
"#;
    program::run("variant.lang", source);
    reject(
        &source.replace("sum += join(move b);", ""),
        CapabilityCode::UnjoinedTask,
    );
}

#[test]
fn an_opaque_batch_keeps_the_prefix_built_before_the_loop() {
    let source = r#"
fn collect<R>(tasks: Array<Task<R>>) -> Array<R> {
    let @results = array::<R>();
    for (t in move tasks) { push(&mut results, join(move t)); }
    move results
}
fn main() -> void {
    let @children = array::<Task<i64>>();
    let first = boxed(12);
    push(&mut children, spawn(|| with (n = move first) unbox(move n)));
    for (i in 1..4) {
        push(&mut children, spawn(|| with (n = i as i64) n * n));
    }
    let values = collect(move children);
    if (values[0] != 12 || values[3] != 9) { abort(); }
}
"#;
    program::run("initial_prefix.lang", source);
}

#[test]
fn erasing_nested_arrays_preserves_the_member_field_paths_at_every_depth() {
    let source = r#"
struct Job { task: Task<i64>; }
fn consume(rows: Array<Array<Job>>) -> i64 {
    let @sum: i64 = 0;
    for (row in move rows) {
        for (t in move row) { sum += join(move t.task); }
    }
    sum
}
fn main() -> void {
    let rows = [[Job { task: spawn(|| 10) }], [Job { task: spawn(|| 30) }, Job { task: spawn(|| 2) }]];
    if (consume(move rows) != 42) { abort(); }
}
"#;
    program::run("nested.lang", source);
    reject(
        &source.replace("sum += join(move t.task);", ""),
        CapabilityCode::UnjoinedTask,
    );
}

#[test]
fn a_dynamic_selection_cannot_end_the_surviving_tasks_loans() {
    let source = r#"
fn process(index: usize) -> void {
    let @x: i64 = 10;
    let @y: i64 = 30;
    let @work = [
        spawn(|| with (p = &mut x) { *p += 1; }),
        spawn(|| with (p = &mut y) { *p += 1; }),
    ];
    join(remove(&mut work, SELECT));
    WRITE
    for (t in move work) { join(move t); }
}
fn main() -> void { process(1); }
"#;
    let dynamic = source.replace("SELECT", "index");
    let first = source.replace("SELECT", "0");
    program::run("unknown_index.lang", &dynamic.replace("WRITE", ""));
    program::run("known_index.lang", &first.replace("WRITE", "x = 0;"));
    for name in ["x", "y"] {
        reject(
            &dynamic.replace("WRITE", &format!("{name} = 0;")),
            CapabilityCode::ConflictingBorrow,
        );
    }
    reject(
        &first.replace("WRITE", "y = 0;"),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn a_field_of_an_erased_member_can_hold_several_distinct_loans() {
    let source = r#"
struct Pair { a: &i64; b: &i64; }
fn collect(xs: Array<Pair>) -> Array<&i64> {
    let @r = array::<&i64>();
    for (row in move xs) { push(&mut r, row.a); }
    move r
}
fn main() -> void {
    let @x = 1;
    let @y = 2;
    let @z = 3;
    let @xs = array::<Pair>();
    push(&mut xs, Pair { a: &x, b: &y });
    push(&mut xs, Pair { a: &z, b: &y });
    let refs = collect(move xs);
    y = 4;
    drop refs;
}
"#;
    program::run("independent_fields.lang", source);
    for name in ["x", "z"] {
        reject(
            &source.replace("y = 4;", &format!("{name} = 4;")),
            CapabilityCode::ConflictingBorrow,
        );
    }
}

#[test]
fn nested_appends_across_calls_preserve_both_the_old_and_the_new_loans() {
    let source = r#"
struct Endpoint { actions: Array<&i64>; }
fn append(xs: &mut Array<Endpoint>, n: &i64) -> void {
    for (e in &mut (*xs)[..]) { push(&mut (*e).actions, n); }
}
fn make(n: &i64) -> Array<Endpoint> {
    let @xs = array::<Endpoint>();
    for (i in 0..2) { push(&mut xs, Endpoint { actions: array::<&i64>() }); }
    append(&mut xs, n);
    move xs
}
fn flatten(xs: Array<Endpoint>) -> Array<&i64> {
    let @out = array::<&i64>();
    for (row in move xs) {
        for (n in move row.actions) { push(&mut out, n); }
    }
    move out
}
fn main() -> void {
    let @a: i64 = 10;
    let @b: i64 = 11;
    let @xs = make(&a);
    append(&mut xs, &b);
    let values = flatten(move xs);
    if (*values[0] != 10 || *values[1] != 11) { abort(); }
    drop values;
    a = 7;
    b = 9;
}
"#;
    program::run("append_then_flatten.lang", source);
    for name in ["a", "b"] {
        reject(
            &source.replace("drop values;", &format!("{name} = 0; drop values;")),
            CapabilityCode::ConflictingBorrow,
        );
    }
}

#[test]
fn member_replacement_keeps_both_the_incoming_and_unmodified_references() {
    let source = r#"
struct Pair { a: &i64; b: &i64; }
fn set(slot: &mut &i64, value: &i64) -> void { *slot = value; }
fn collect(xs: Array<Pair>) -> Array<&i64> {
    let @out = array::<&i64>();
    for (row in move xs) { push(&mut out, row.a); }
    move out
}
fn main() -> void {
    let @x = 3;
    let @y = 4;
    let @z = 5;
    let @xs = array::<Pair>();
    for (i in 0..3) { push(&mut xs, Pair { a: &x, b: &y }); }
    REPLACE
    let refs = collect(move xs);
    WRITE
    drop refs;
}
"#;
    for update in [
        "xs[1].a = &z;",
        "let row = &mut xs[1]; (*row).a = &z; drop row;",
        "let slot = &mut xs[1].a; *slot = &z; drop slot;",
        "set(&mut xs[1].a, &z);",
    ] {
        let source = source.replace("REPLACE", update);
        program::run("weak_assignment.lang", &source.replace("WRITE", ""));
        for name in ["x", "z"] {
            reject(
                &source.replace("WRITE", &format!("{name} = 0;")),
                CapabilityCode::ConflictingBorrow,
            );
        }
    }
}

#[test]
fn an_array_returned_and_extended_by_helpers_keeps_both_exclusive_grants() {
    let source = r#"
import /task as task;
fn append<R>(tasks: &mut Array<Task<R>>, t: Task<R>) -> void {
    push(tasks, move t);
}
fn start<R>(t: Task<R>) -> Array<Task<R>> {
    let @tasks = array::<Task<R>>();
    append(&mut tasks, move t);
    move tasks
}
fn main() -> void {
    let @x = 19;
    let @y = 21;
    let @tasks = start(spawn(|| with (v = &mut x) move v));
    append(&mut tasks, spawn(|| with (v = &mut y) move v));
    let results = task::join_all(move tasks);
    for (r in move results) { *r += 1; }
    if (x + y != 42) { abort(); }
}
"#;
    program::run("reborrow_results.lang", source);
    for name in ["x", "y"] {
        for marker in ["let results", "for (r in"] {
            reject(
                &source.replace(marker, &format!("{name} = 0; {marker}")),
                CapabilityCode::ConflictingBorrow,
            );
        }
    }
}
