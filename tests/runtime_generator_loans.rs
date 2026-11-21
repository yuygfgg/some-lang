//! Runtime regressions for generator loan-survivor guards.

use some_lang::driver::{build_runtime_program, compile_mir_test_source, CompiledProgram};
use some_lang::ids::BodyId;
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine, ResourceErrorKind};

fn compile(name: &str, text: &str) -> CompiledProgram {
    compile_mir_test_source(name, text)
        .unwrap_or_else(|diagnostics| panic!("expected compiled source, got {diagnostics:?}"))
}

fn body_id(program: &CompiledProgram, name: &str) -> BodyId {
    let definition = program
        .definitions
        .value(name)
        .unwrap_or_else(|| panic!("missing value {name}"))
        .def_id;
    *program
        .body_of
        .get(&definition)
        .unwrap_or_else(|| panic!("missing body for {name}"))
}

/// Compile and execute directly, bypassing the abstract analysis, so the
/// concrete runtime guard is what decides the outcome.
fn run(name: &str, text: &str) -> (ExecutionOutcome, Vec<u8>) {
    let program = compile(name, text);
    let runtime = build_runtime_program(&program);
    let main = body_id(&program, "main");
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(main);
    (outcome, machine.output().to_vec())
}

const SHARED_RESUME_TWICE: &str = "\
gen one(r: &i64) -> &i64 { yield r; }
fn main() -> void {
    let x: i64 = 5;
    let r = &x;
    let @g = one(r);
    match (next(&mut g)) {
        Option::Some(v) => { print_i64(*v); drop v; },
        Option::None => { abort(); },
    }
    match (next(&mut g)) {
        Option::Some(v) => { drop v; print_i64(-1); },
        Option::None => { print_i64(-1); },
    }
    print_i64(x);
    print(\"\\n\");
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
    print_i64(x);
    print(\"\\n\");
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
        Option::None => { print_i64(1); },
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
        let (outcome, _) = run("yield_row_view.lang", &source);
        assert!(
            matches!(outcome, ExecutionOutcome::Returned { .. }),
            "{outcome:?}"
        );
    }
}

#[test]
fn shared_yielded_reference_allows_resume_after_item_drop() {
    let (outcome, output) = run("shared_resume_twice.lang", SHARED_RESUME_TWICE);
    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "expected normal completion, got {outcome:?}"
    );
    assert_eq!(output, b"5-15\n");
}

#[test]
fn shared_yielded_reference_allows_frame_drop_after_item_drop() {
    let (outcome, output) = run("shared_drop_frame.lang", SHARED_DROP_FRAME);
    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "expected normal completion, got {outcome:?}"
    );
    assert_eq!(output, b"5\n");
}

#[test]
fn live_yielded_exclusive_item_still_blocks_resume() {
    let (outcome, _) = run("exclusive_live_item.lang", EXCLUSIVE_LIVE_ITEM);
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
