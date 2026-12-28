use some_lang::driver::{build_runtime_program, compile_source};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine};

fn execute(source: &str) -> ExecutionOutcome {
    let program = compile_source("destructor.lang", source).expect("typed program");
    let checked = some_lang::driver::check_main(program, &Default::default()).unwrap();
    some_lang::driver::execute_checked(&checked, ExecutionLimits::unlimited())
}

fn returns(source: &str, expected: &[u8]) {
    match execute(source) {
        ExecutionOutcome::Returned { output, .. } => assert_eq!(output, expected),
        other => panic!("expected successful return, got {other:?}"),
    }
}

#[test]
fn container_cleanup_runs_outer_then_live_elements_once() {
    returns(
        r#"
import /fmt/raw as out;
struct Elem { n: i64; }
drop(e: &mut Elem) { out::write_i64((*e).n); }
struct Owner { values: Array<Elem>; }
drop(o: &mut Owner) { out::write_bytes("O"); }
fn main() -> void {
    let @a: Array<Elem> = [Elem { n: 1 }, Elem { n: 2 }];
    clear(&mut a);
    push(&mut a, Elem { n: 3 });
    let owner = Owner { values: move a };
    drop owner;
}"#,
        b"12O3",
    );
}

#[test]
fn nested_hook_can_update_a_reference_before_loan_cleanup() {
    returns(
        r#"
import /fmt/raw as out;
struct Guard { count: &mut i64; }
drop(g: &mut Guard) { *(*g).count += 1; }
fn main() -> void {
    let @n: i64 = 3;
    { let guard = boxed(Guard { count: &mut n }); }
    out::write_i64(n);
}"#,
        b"4",
    );
}

#[test]
fn active_callback_can_spawn_and_join_another_worker() {
    returns(
        r#"
import /fmt/raw as out;
struct Guard { n: i64; }
drop(g: &mut Guard) {
    let t = spawn(|| { out::write_bytes("w"); });
    join(move t);
    out::write_i64((*g).n);
}
fn main() -> void { let g = Guard { n: 2 }; drop g; }
"#,
        b"w2",
    );
}

#[test]
fn worker_releases_its_owned_capture_before_join_completes() {
    returns(
        r#"
import /fmt/raw as out;
struct Guard { n: i64; }
drop(g: &mut Guard) { out::write_i64((*g).n); }
fn main() -> void {
    let g = Guard { n: 7 };
    let worker = spawn(|| with (guard = move g) { out::write_i64(guard.n); });
    join(move worker);
    out::write_bytes("|");
}"#,
        b"77|",
    );
}

#[test]
fn a_worker_returning_a_value_drops_its_capture_once_before_join() {
    returns(
        r#"
import /fmt/raw as out;
struct Token { id: i64; }
drop(t: &mut Token) { out::write_bytes("drop"); }
fn main() -> void {
    let worker = spawn(|| with (t = Token { id: 7 }) t.id);
    out::write_i64(join(move worker));
}"#,
        b"drop7",
    );
}

#[test]
fn abort_from_outer_destructor_stops_nested_cleanup() {
    match execute(
        r#"
import /fmt/raw as out;
struct Child {}
drop(c: &mut Child) { out::write_bytes("child"); }
struct Parent { child: Child; }
drop(p: &mut Parent) { out::write_bytes("parent"); abort(); }
fn main() -> void { let p = Parent { child: Child {} }; }
"#,
    ) {
        ExecutionOutcome::Aborted { output, .. } => assert_eq!(output, b"parent"),
        other => panic!("expected abort, got {other:?}"),
    }
}

#[test]
fn assignment_evaluates_rhs_before_old_value_cleanup() {
    let definitions = r#"
import /fmt/raw as out;
struct Token { n: i64; }
drop(t: &mut Token) { out::write_i64((*t).n); }
fn make() -> Token { out::write_bytes("r"); Token { n: 2 } }
fn failing() -> Token { out::write_bytes("r"); abort(); }
"#;
    returns(
        &format!(
            "{definitions} fn main() -> void {{
        let @t = Token {{ n: 1 }}; t = make(); out::write_bytes(\"|\"); }}"
        ),
        b"r1|2",
    );
    match execute(&format!(
        "{definitions} fn main() -> void {{
        let @t = Token {{ n: 1 }}; t = failing(); }}"
    )) {
        ExecutionOutcome::Aborted { output, .. } => assert_eq!(output, b"r"),
        other => panic!("expected abort, got {other:?}"),
    }
    match execute(&format!(
        "{definitions} fn main() -> void {{
        let @a: Array<Token> = [Token {{ n: 1 }}]; a[9] = make(); }}"
    )) {
        ExecutionOutcome::Aborted { output, .. } => assert!(output.is_empty()),
        other => panic!("expected bounds abort, got {other:?}"),
    }
}

#[test]
fn assignment_through_the_same_slot_transfers_its_existing_obligation() {
    returns(
        r#"
import /fmt/raw as out;
struct T { n: i64; }
drop(t: &mut T) { out::write_i64((*t).n); }
fn main() -> void {
    let @t = T { n: 8 };
    t = move t;
    out::write_bytes("|");
}"#,
        b"|8",
    );
}

#[test]
fn partial_construction_only_drops_initialized_members() {
    returns(
        r#"
import /fmt/raw as out;
struct Inner { n: i64; }
drop(i: &mut Inner) { out::write_i64((*i).n); }
struct Outer { first: Inner; missing: Inner; }
drop(o: &mut Outer) { out::write_bytes("whole"); }
fn main() -> void {
    let @o: Outer;
    o.first = Inner { n: 4 };
}"#,
        b"4",
    );
}

#[test]
fn unchecked_execution_rejects_receiver_reentry_through_a_helper() {
    let program = compile_source(
        "reentry.lang",
        r#"
struct Guard { n: i64; }
fn replace(p: &mut Guard) -> void { *p = Guard { n: 5 }; }
drop(g: &mut Guard) { if ((*g).n != 4) { abort(); } replace(g); }
fn main() -> void { let g = Guard { n: 4 }; drop g; }
"#,
    )
    .unwrap();
    let main = program.body_of[&program.entry_main().unwrap().def_id];
    let runtime = build_runtime_program(&program);
    match Machine::new(&runtime, ExecutionLimits::unlimited()).execute(main) {
        ExecutionOutcome::ResourceViolation { violation, .. } => {
            assert!(violation.message.contains("destructor"), "{violation:?}")
        }
        other => panic!("expected a resource violation before reentry, got {other:?}"),
    }
}
