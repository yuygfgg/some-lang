//! Source-level checks for scalar atomics and package handoff.

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::driver::{build_runtime_program, check_main, compile_source, execute_checked};
use some_lang::runtime::machine::TaskState;
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine};

#[cfg(feature = "native")]
#[path = "support/native.rs"]
mod native;

fn run(text: &str) -> ExecutionOutcome {
    let program = compile_source("parallel.lang", text).expect("valid typed MIR");
    let checked = check_main(program, &AnalysisLimits::default()).expect("valid capability flow");
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    #[cfg(feature = "native")]
    {
        let output = native::run(&checked, false).unwrap();
        let (status, bytes) = match &outcome {
            ExecutionOutcome::Returned { output, .. } => (0, output),
            ExecutionOutcome::Aborted { output, .. } => (3, output),
            other => panic!("unexpected interpreter outcome: {other:?}"),
        };
        assert_eq!(
            output.status.code(),
            Some(status),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(&output.stdout, bytes);
    }
    outcome
}

fn output(text: &str) -> Vec<u8> {
    match run(text) {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected normal return, got {other:?}"),
    }
}

#[test]
fn cas_observes_old_values_on_both_paths() {
    let source = r#"
import /fmt/raw as out;
import /unwrap;
fn main() -> void {
    let x: Atomic<i64> = atomic(2);
    out::write_i64(atomic_exchange(&x, 3));
    out::write_i64(atomic_compare_exchange(&x, 3, 8).unwrap());
    out::write_i64(atomic_compare_exchange(&x, 3, 9).unwrap_err());
    out::write_i64(atomic_fetch_sub(&x, 1));
    out::write_i64(atomic_load(&x));
    let flag = atomic(false);
    atomic_store(&flag, true);
    if (!atomic_load(&flag)) { abort(); }
}"#;
    assert_eq!(output(source), b"23887");
}

#[test]
fn fetch_arithmetic_aborts_on_signed_overflow_and_unsigned_underflow() {
    for (ty, initial, op) in [("i8", 127, "add"), ("u8", 0, "sub")] {
        let source = format!("fn main() -> void {{ let n: Atomic<{ty}> = atomic({initial}); let _ = atomic_fetch_{op}(&n, 1); }}");
        assert!(matches!(run(&source), ExecutionOutcome::Aborted { .. }));
    }
}

#[test]
fn publish_makes_the_updated_payload_available_to_another_handle() {
    let src = r#"
import /fmt/raw as out;
import /unwrap;
fn main() -> void {
    let first = shared(4);
    let other = first.clone();
    let @writer = try_claim(&first).unwrap();
    match (try_claim(&other)) {
        Option::Some(bad) => { publish(move bad); abort(); },
        Option::None => {},
    }
    { let p = claim_mut(&mut writer); *p = 7; }
    publish(move writer);
    release(move first);
    let @reader = try_claim(&other).unwrap();
    { let p = claim_mut(&mut reader); out::write_i64(*p); }
    release(move other);
    publish(move reader);
}"#;
    assert_eq!(output(src), b"7");
}

#[test]
fn a_self_borrowing_frame_can_be_published_and_resumed_in_place() {
    let step = r#"
    {
        let @claim = try_claim(&group).unwrap();
        {
            let frame = claim_mut(&mut claim);
            out::write_i64(next(&mut *frame).unwrap());
        }
        publish(move claim);
    }"#;
    let source = format!(
        r#"
import /fmt/raw as out;
import /unwrap;
gen counter() -> i64 {{
    let @cell: i64 = 8;
    let saved = &mut cell;
    yield *saved;
    *saved += 1;
    yield *saved;
}}
fn main() -> void {{
    let group = shared(counter());
    {step}
    {step}
    release(move group);
}}"#
    );
    assert_eq!(output(&source), b"89");
}

#[test]
fn a_live_yielded_loan_blocks_publication() {
    let src = r#"
import /fmt/raw as out;
import /unwrap;
gen scratch() -> &mut i64 {
    let @cell: i64 = 8;
    yield &mut cell;
}
fn main() -> void {
    let group = shared(scratch());
    let @claim = try_claim(&group).unwrap();
    let item = {
        let frame = claim_mut(&mut claim);
        // Match here so the loan reaches publish directly, without a helper call.
        match (next(&mut *frame)) {
            Option::Some(r) => { move r },
            Option::None => { abort(); },
        }
    };
    publish(move claim);
    out::write_i64(*item);
}"#;
    let program = compile_source("yield.lang", src).unwrap();
    let main = program.body_of[&program.entry_main().unwrap().def_id];
    let runtime = build_runtime_program(&program);
    let diagnostics = check_main(program, &AnalysisLimits::default()).unwrap_err();
    assert!(
        diagnostics.iter().any(
            |d| src.get(d.primary.start as usize..d.primary.end as usize)
                == Some("publish(move claim)")
        ),
        "{diagnostics:?}"
    );
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    assert!(matches!(
        machine.execute(main),
        ExecutionOutcome::ResourceViolation { .. }
    ));
}

#[test]
fn parent_and_child_increment_the_same_cell() {
    let src = r#"
import /fmt/raw as out;
fn main() -> void {
    let count: Atomic<i64> = atomic(0);
    let task = spawn(|| with (p = &count) atomic_fetch_add(p, 1));
    let first = atomic_fetch_add(&count, 1);
    let second = join(move task);
    out::write_i64(first + second);
    out::write_i64(atomic_load(&count));
}"#;
    assert_eq!(output(src), b"12");

    let mut compiled = compile_source("synthetic.lang", src).unwrap();
    let synthetic = some_lang::ids::SourceRef::new(some_lang::ids::Span::synthetic());
    for body in &mut compiled.bodies {
        for (_, block) in body.blocks.iter_mut() {
            for op in &mut block.operations {
                op.source = synthetic;
            }
            block.terminator.source = synthetic;
        }
    }
    let checked = check_main(compiled, &AnalysisLimits::default()).unwrap();
    assert!(
        matches!(execute_checked(&checked, ExecutionLimits::unlimited()),
        ExecutionOutcome::Returned { output, .. } if output == b"12")
    );
}

#[test]
fn competing_frames_acquire_the_prior_publication_in_either_order() {
    let src = r#"
fn update(g: &Shared<i64>) -> i64 {
    match (try_claim(g)) {
        Option::Some(@c) => {
            let old: i64 = { let p = claim_mut(&mut c); let n = *p; *p = n + 1; n };
            publish(move c);
            old
        },
        Option::None => { -1 },
    }
}

fn main() -> void { let _ = trial(); }
fn trial() -> i64 {
    let g = shared(0);
    let t = spawn(|| with (p = &g) update(p));
    let parent = update(&g);
    let child = join(move t);
    parent * 10 + child
}"#;
    let program = compile_source("race.lang", src).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    let program = &checked.program;
    let runtime = build_runtime_program(program);
    let main = program.body_of[&program.entry_value("trial").unwrap().def_id];
    for (child_first, expected) in [(true, 10), (false, 1)] {
        let mut machine = Machine::new(&runtime, ExecutionLimits::default());
        let mut saw_claim = false;
        let outcome = machine.execute_with_scheduler(main, |m| {
            let observation =
                some_lang::validation::observe::observe(m, &checked.report.bodies_prepared);
            for group in observation.packages.values() {
                assert_eq!(group.controllers.len(), usize::from(group.claimed));
                assert!(group.payload_live);
                saw_claim |= group.claimed;
            }
            let mut ready = m
                .tasks()
                .filter(|t| t.1 == TaskState::Runnable)
                .map(|t| t.0);
            if child_first {
                ready.last()
            } else {
                ready.next()
            }
        });
        assert!(saw_claim);
        match outcome {
            ExecutionOutcome::Returned {
                value: some_lang::runtime::ObservedValue::Integer { bits, .. },
                ..
            } => assert_eq!(bits, expected),
            other => panic!("expected normal return, got {other:?}"),
        }
    }
}

#[test]
fn store_then_load_cannot_observe_two_zeroes() {
    use some_lang::mir::{CallTarget, PointRef, TerminatorKind};
    use some_lang::runtime::IntrinsicKind;
    let src = r#"
fn exchange_values(x: &Atomic<i64>, y: &Atomic<i64>) -> i64 {
    atomic_store(x, 1);
    atomic_load(y)
}
fn main() -> void { let _ = trial(); }
fn trial() -> i64 {
    let x = atomic(0);
    let y = atomic(0);
    let task = spawn(|| with (a = &x, b = &y) exchange_values(a, b));
    let other = exchange_values(&y, &x);
    join(move task) * 10 + other
}"#;
    let checked = check_main(
        compile_source("store_load.lang", src).unwrap(),
        &AnalysisLimits::default(),
    )
    .unwrap();
    let main = checked.program.body_of[&checked.program.entry_value("trial").unwrap().def_id];
    let runtime = build_runtime_program(&checked.program);
    // Each number chooses the parent (0) or child (1) for the next memory operation.
    for order in [
        [0, 0, 1, 1],
        [0, 1, 0, 1],
        [0, 1, 1, 0],
        [1, 0, 0, 1],
        [1, 0, 1, 0],
        [1, 1, 0, 0],
    ] {
        let mut step = 0;
        let mut machine = Machine::new(&runtime, ExecutionLimits::default());
        let outcome = machine.execute_with_scheduler(main, |m| {
            let mut tasks = m.tasks();
            let parent = tasks.next()?;
            let child = tasks.next()?;
            let target = match order.get(step)? {
                0 => parent,
                _ => child,
            };
            let frame = target.2.last()?;
            if let Some(PointRef::Terminator(term)) =
                runtime.body(frame.body)?.point_ref(frame.point)
            {
                if let TerminatorKind::Call {
                    target: CallTarget::Intrinsic(id),
                    ..
                } = term.kind
                {
                    if matches!(
                        runtime.intrinsic_kind(id),
                        Some(IntrinsicKind::AtomicLoad | IntrinsicKind::AtomicStore)
                    ) {
                        step += 1;
                    }
                }
            }
            Some(target.0)
        });
        assert_eq!(step, 4, "schedule {order:?}");
        let ExecutionOutcome::Returned {
            value: some_lang::runtime::ObservedValue::Integer { bits, .. },
            ..
        } = outcome
        else {
            panic!("{outcome:?}");
        };
        // The child reads y after its own store to x. Its result occupies the tens digit.
        let expected = match order {
            [1, 1, 0, 0] => 1,
            [0, 0, 1, 1] => 10,
            _ => 11,
        };
        assert_eq!(bits, expected, "schedule {order:?}");
    }
}

#[test]
fn a_generic_claim_can_lend_an_array_field_to_an_update_callback() {
    let source = r#"
import /fmt/raw as out;
import /unwrap;
struct Map<K, V> { entries: Array<(K, V)>; }

fn get_or_insert_with<V>(m: &mut Map<i64, V>, key: i64, @init: fn() -> V) -> &mut V {
    let n = len(&(*m).entries[..]);
    for (i in 0..n) {
        if ((*m).entries[i].0 == key) { return &mut (*m).entries[i].1; }
    }
    push(&mut (*m).entries, (key, init()));
    &mut (*m).entries[n].1
}

fn try_with<T, R>(s: &Shared<T>, @f: fn(&mut T) -> R) -> Option<R> {
    match (try_claim(s)) {
        Option::None => Option::None,
        Option::Some(@c) => {
            let result = f(claim_mut(&mut c));
            publish(move c);
            Option::Some(move result)
        },
    }
}

fn main() -> void {
    let group = shared(Map { entries: array::<(i64, i64)>() });
    for (i in 0..3) {
        let count = try_with(&group, |items: &mut Map<i64, i64>| {
            let v = get_or_insert_with(&mut *items, 7, || 0);
            *v += 1;
            *v
        }).unwrap();
        out::write_i64(count);
    }
}
"#;
    assert_eq!(output(source), b"123");
}
