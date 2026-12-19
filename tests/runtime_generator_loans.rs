//! Runtime regressions for generator loan-survivor guards.

#[path = "support/program.rs"]
pub mod program;

use program::{body_id, compile};
use some_lang::driver::build_runtime_program;
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine, ResourceErrorKind};

/// Compile and execute directly, bypassing the abstract analysis, so the
/// concrete runtime guard is what decides the outcome.
fn run(name: &str, text: &str) -> ExecutionOutcome {
    let program = compile(name, text);
    let runtime = build_runtime_program(&program);
    let main = body_id(&program, "main");
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    machine.execute(main)
}

const SHARED_RESUME_TWICE: &str = "\
gen one(r: &i64) -> &i64 { yield r; }
fn main() -> void {
    let x: i64 = 5;
    let r = &x;
    let @g = one(r);
    match (next(&mut g)) {
        Option::Some(v) => { if (*v != 5) { abort(); } drop v; },
        Option::None => { abort(); },
    }
    match (next(&mut g)) {
        Option::Some(v) => { drop v; abort(); },
        Option::None => {},
    }
    if (x != 5) { abort(); }
}
";

const SHARED_DROP_FRAME: &str = "\
gen one(r: &i64) -> &i64 { yield r; }
fn main() -> void {
    let x: i64 = 5;
    let r = &x;
    let @g = one(r);
    match (next(&mut g)) {
        Option::Some(v) => { drop v; },
        Option::None => { abort(); },
    }
    drop g;
    if (x != 5) { abort(); }
}
";

const EXCLUSIVE_LIVE_ITEM: &str = "\
gen scratch() -> &mut i64 {
    let @x: i64 = 5;
    yield &mut x;
}
fn main() -> void {
    let @g = scratch();
    let @item: &mut i64;
    match (next(&mut g)) {
        Option::Some(v) => { item = move v; },
        Option::None => { return; },
    }
    match (next(&mut g)) {
        Option::Some(v) => { drop v; },
        Option::None => { abort(); },
    }
    *item = 9;
    drop item;
}
";

#[test]
fn dropping_a_yielded_row_view_leaves_its_frame_sibling_internal() {
    for finish in [
        "drop frame;",
        "match (next(&mut frame)) { Option::None => {}, Option::Some(_) => { abort(); }, }",
    ] {
        let source = format!(
            r#"
            gen halves() -> RowView<i64> {{
                let @m = matrix_from_values(2, 1, [1, 2]);
                let (a, b) = split_rows(matrix_rows(&mut m), 1);
                yield move a;
                drop b;
            }}
            fn main() -> void {{
                let @frame = halves();
                match (next(&mut frame)) {{
                    Option::Some(a) => {{ drop a; }},
                    Option::None => {{ abort(); }},
                }}
                {finish}
            }}
        "#
        );
        let outcome = run("yield_row_view.lang", &source);
        assert!(
            matches!(outcome, ExecutionOutcome::Returned { .. }),
            "{outcome:?}"
        );
    }
}

#[test]
fn shared_yielded_reference_allows_resume_after_item_drop() {
    let outcome = run("shared_resume_twice.lang", SHARED_RESUME_TWICE);
    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "expected normal completion, got {outcome:?}"
    );
}

#[test]
fn shared_yielded_reference_allows_frame_drop_after_item_drop() {
    let outcome = run("shared_drop_frame.lang", SHARED_DROP_FRAME);
    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "expected normal completion, got {outcome:?}"
    );
}

#[test]
fn live_yielded_exclusive_item_still_blocks_resume() {
    let outcome = run("exclusive_live_item.lang", EXCLUSIVE_LIVE_ITEM);
    match outcome {
        ExecutionOutcome::ResourceViolation { violation, .. } => {
            assert_eq!(violation.kind, ResourceErrorKind::ExternalSurvivor);
            assert!(
                violation.message.contains("generator resume is blocked"),
                "unexpected message: {}",
                violation.message
            );
        }
        other => panic!("expected a resource violation, got {other:?}"),
    }
}

#[test]
fn a_shared_result_can_still_depend_on_frame_storage_or_exclusive_access() {
    for (definition, constructor) in [
        ("gen g() -> &i64 { let x = 9; yield &x; }", "g()"),
        (
            "gen g(xs: &mut [u8]) -> &[u8] { yield &xs[..]; xs[0] = 0; }",
            "g(&mut data[..])",
        ),
    ] {
        let source = format!(
            "{definition}
             fn main() -> void {{
                 let @data: Array<u8> = [1, 2];
                 let @it = {constructor};
                 let saved = it.next();
                 let second = it.next();
                 drop saved;
             }}"
        );
        let outcome = run("live_shared_item.lang", &source);
        match outcome {
            ExecutionOutcome::ResourceViolation { violation, .. } => {
                assert_eq!(violation.kind, ResourceErrorKind::ExternalSurvivor);
                assert!(violation.message.contains("generator resume is blocked"));
            }
            other => panic!("expected the runtime resume guard, got {other:?}"),
        }
    }
}
