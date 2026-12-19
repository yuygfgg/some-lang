//! Dynamic element-family moves and sequence cursor soundness.
//!
//! Ordinary dynamic index moves are accepted only once per unproven family
//! member. A second ordinary move with the same index local, or with a second
//! dynamic local the analysis cannot prove distinct, is rejected statically.
//! Sequence `for` lowering uses a private cursor projection whose fixed role is
//! allowed to advance once per backedge while the concrete runtime remains
//! responsible for residual cleanup after an early break.

#[path = "support/program.rs"]
pub mod program;

use std::collections::BTreeSet;

use program::{body_id, capability_rejection as rejected, checked, compile};
use some_lang::analysis::{analyze_body, AnalysisLimits, MayFact};
use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};
use some_lang::driver::{build_runtime_program, execute_checked, CheckedProgram, CompiledProgram};
use some_lang::mir::Projection;
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine, ObservedValue};
use some_lang::types::IntType;

fn accepted(name: &str, text: &str) {
    checked(name, text);
}

fn runtime_for(program: CompiledProgram) -> some_lang::runtime::RuntimeProgram {
    build_runtime_program(&program)
}

fn run_compute(program: CompiledProgram) -> ObservedValue {
    let compute = body_id(&program, "compute");
    let runtime = runtime_for(program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    match machine.execute(compute) {
        ExecutionOutcome::Returned { value, .. } => value,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

fn assert_i64(value: &ObservedValue, expected: u64) {
    match value {
        ObservedValue::Integer { ty, bits } if *ty == IntType::I64 && *bits == expected => {}
        other => panic!("expected i64 {expected}, got {other:?}"),
    }
}

fn run_main(name: &str, source: &str) -> CheckedProgram {
    let checked = checked(name, source);
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { .. } => checked,
        other => panic!("expected `{name}` to return normally, got {other:?}"),
    }
}

#[test]
fn moving_slice_keys_and_borrowing_them_back_from_an_array() {
    let output = program::run(
        "slice_keys.lang",
        r#"
        import /fmt/raw as out;
        struct Entry { key: &[u8]; count: i64; }
        fn same(a: &[u8], b: &[u8]) -> bool {
            if (len(a) != len(b)) { return false; }
            for (i in 0..len(a)) {
                if (a[i] != b[i]) { return false; }
            }
            true
        }
        fn record(rows: &mut Array<Entry>, key: &[u8]) -> void {
            for (row in &mut rows[..]) {
                if (same((*row).key, key)) {
                    (*row).count += 1;
                    return;
                }
            }
            push(rows, Entry { key: key, count: 1 });
        }
        fn main() -> void {
            let @rows = array::<Entry>();
            let labels = ["red", "blue", "red"];
            for (label in move labels) { record(&mut rows, label); }
            for (row in &rows[..]) {
                out::write_bytes((*row).key);
                out::write_i64((*row).count);
            }
        }
    "#,
    );
    assert_eq!(output, b"red2blue1");
}

#[test]
fn numeric_reads_check_every_possible_slice_target() {
    let output = program::run(
        "multi_slice_read.lang",
        r#"
        import /fmt/raw as out;
        fn same(a: &[u8], b: &[u8]) -> bool {
            if (len(a) != len(b)) { return false; }
            for (i in 0..len(a)) {
                if (a[i] != b[i]) { return false; }
            }
            true
        }
        fn main() -> void {
            let a: Array<u8> = [0, 1, 2];
            let b: Array<u8> = [1, 3];
            let slices = [&a[1..], &b[..]];
            for (s in move slices) {
                if (same(s, &a[1..])) { out::write_i64(1); } else { out::write_i64(0); }
            }
        }
    "#,
    );
    assert_eq!(output, b"10");
}

#[test]
fn multi_target_reads_do_not_allow_writes_or_release_the_selected_loan() {
    for (use_slices, code) in [
        (
            "let slices = [&a[..], &b[..]];
             let s = slices[len(&a[..])];
             drop slices;
             b[0] = 5;
             out::write_i64(s[0] as i64);",
            CapabilityCode::ConflictingBorrow,
        ),
        (
            "let slices = [&mut a[..], &mut b[..]];
             for (s in move slices) { s[0] = 5; }",
            CapabilityCode::MissingPermission,
        ),
    ] {
        let diagnostics = rejected(
            "multi_slice_write.lang",
            &format!(
                r#"
                import /fmt/raw as out;
                fn main() -> void {{
                    let @a: Array<u8> = [3];
                    let @b: Array<u8> = [7];
                    {use_slices}
                }}
                "#
            ),
        );
        assert!(
            diagnostics
                .iter()
                .any(|d| d.code == DiagnosticCode::Capability(code)),
            "{use_slices}: {diagnostics:?}"
        );
    }
}

#[test]
fn references_extracted_from_a_family_still_protect_their_targets() {
    for (extract, write) in [
        ("let saved = a[index()]; drop a;", "y = 4;"),
        (
            "let @saved = &y; for (r in move a) { saved = r; break; }",
            "x = 4;",
        ),
        (
            "let @saved = &y; for (r in &a[..]) { saved = *r; break; } drop a;",
            "x = 4;",
        ),
    ] {
        let diagnostics = rejected(
            "retained_element.lang",
            &format!(
                r#"
                import /fmt/raw as out;
                fn index() -> usize {{ 1 }}
                fn main() -> void {{
                    let @x = 1;
                    let @y = 2;
                    let a = [&x, &y];
                    {extract}
                    {write}
                    out::write_i64(*saved);
                }}
                "#
            ),
        );
        assert!(
            diagnostics.iter().any(|d| {
                d.code == DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow)
            }),
            "{extract}: {diagnostics:?}"
        );
    }
}

#[test]
fn moving_a_grown_array_to_an_immutable_binding_keeps_appended_variants_reachable() {
    let diagnostics = rejected(
        "grown_array_variant.lang",
        r#"
        import /fmt/raw as out;
        enum Choice { First(i64), Other(i64) }
        fn inspect(items: &[Choice]) -> void {
            let @x = 0;
            let p = &x;
            for (item in items) {
                match (*item) {
                    Choice::First(v) => {},
                    Choice::Other(v) => { x += v; },
                }
            }
            out::write_i64(*p);
        }
        fn main() -> void {
            let @items = [Choice::First(1)];
            push(&mut items, Choice::Other(2));
            let fixed = move items;
            inspect(&fixed[..]);
        }
        "#,
    );
    assert!(
        diagnostics
            .iter()
            .any(|d| { d.code == DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow) }),
        "{diagnostics:?}"
    );
}

#[test]
fn unrelated_calls_preserve_the_length_of_a_borrowed_array() {
    accepted(
        "unrelated_call.lang",
        r#"
        import /fmt/raw as out;
        fn fill(other: &mut Array<i64>) -> void { push(other, 42); }
        fn visit(items: &mut Array<i64>, other: &mut Array<i64>) -> void {
            let @value = 0;
            let loan = &value;
            fill(other);
            for (item in &(*items)[..]) { value += *item; }
            out::write_i64(*loan);
        }
        fn main() -> void {
            let @items = array::<i64>();
            let @other = array::<i64>();
            visit(&mut items, &mut other);
        }
        "#,
    );
}

#[test]
fn writes_invalidate_an_empty_array_before_iteration() {
    for write in [
        "push(&mut a, 3);",
        "if (len(&[1]) == 1) { push(&mut a, 3); }",
        "let b: Array<i64> = [3]; a = move b;",
        "let r = &mut a; *r = [3]; drop r;",
        "let r = &mut a; let s = &mut *r; *s = [3]; drop s; drop r;",
        "let r = &mut a; fill(&mut *r); drop r;",
        "fill(&mut a);",
        "let @f = || with (r = &mut a) { push(&mut *r, 3); }; f(); drop f;",
        "let @g = add(&mut a); let _ = g.next(); drop g;",
        "let t = spawn(|| with (r = &mut a) { push(&mut *r, 3); }); join(move t);",
    ] {
        let diagnostics = rejected(
            "array_now_nonempty.lang",
            &format!(
                r#"
                import /fmt/raw as out;
                fn fill(a: &mut Array<i64>) -> void {{ push(a, 3); }}
                gen add(a: &mut Array<i64>) -> i64 {{ push(a, 3); yield 1; }}
                fn main() -> void {{
                    let @a = array::<i64>();
                    {write}
                    let @x = 1;
                    let p = &x;
                    for (i in &a[..]) {{ x += *i; }}
                    out::write_i64(*p);
                }}
                "#
            ),
        );
        assert!(
            diagnostics.iter().any(|d| {
                d.code == DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow)
            }),
            "{write}: {diagnostics:?}"
        );
    }
}

#[test]
fn repeated_same_dynamic_index_move_is_rejected() {
    rejected(
        "dynamic_index_repeated.lang",
        "fn pick(value: usize) -> usize { value }\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let i: usize = pick(0);\n\
             let x = move a[i];\n\
             let y = move a[i];\n\
         }\n",
    );
}

#[test]
fn distinct_constant_indices_move_independently() {
    accepted(
        "dynamic_index_distinct_constants.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let x = move a[0];\n\
             let y = move a[1];\n\
             let z = move a[2];\n\
         }\n",
    );
}

#[test]
fn a_written_member_becomes_available_at_the_same_dynamic_index() {
    let program = checked(
        "dynamic_repair.lang",
        r#"
        import /fmt/raw as out;
        struct Record { members: [i64; 3]; }
        fn index() -> usize { 1 }
        fn main() -> void {
            let @r = Record { members: [2, 3, 4] };
            let i = index();
            r.members[i] += 10;
            let @a: Array<i64> = [1, 2, 3];
            let old = move a[i];
            a[i] = old + r.members[i];
            out::write_i64(a[i]);
        }
    "#,
    );
    assert!(matches!(execute_checked(&program, Default::default()),
        ExecutionOutcome::Returned { output, .. } if output == b"15"));
    rejected(
        "different_dynamic_repair.lang",
        r#"
        import /fmt/raw as out;
        fn index(n: usize) -> usize { n }
        fn main() -> void {
            let @a: Array<i64> = [1, 2];
            let i = index(0);
            let j = index(1);
            let old = move a[i];
            a[j] = old;
            out::write_i64(a[i]);
        }
    "#,
    );
}

#[test]
fn moving_a_prepared_element_does_not_consume_an_appended_element() {
    let checked = checked(
        "append_then_move.lang",
        r#"
        import /fmt/raw as out;
        fn main() -> void {
            let @a: Array<i64> = [1];
            push(&mut a, 2);
            let x = move a[0];
            let y = move a[1];
            out::write_i64(x + y);
        }
    "#,
    );
    assert!(matches!(execute_checked(&checked, Default::default()),
        ExecutionOutcome::Returned { output, .. } if output == b"3"));
}

#[test]
fn conditional_dynamic_move_then_reuse_is_rejected() {
    rejected(
        "dynamic_index_conditional.lang",
        "fn pick(value: usize) -> usize { value }\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let c: bool = true;\n\
             let i: usize = pick(0);\n\
             if (c) { let x = move a[i]; drop x; }\n\
             let y = move a[i];\n\
         }\n",
    );
}

#[test]
fn borrowed_and_read_dynamic_reuse_is_accepted() {
    run_main(
        "dynamic_index_reads.lang",
        "fn pick(value: usize) -> usize { value }\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let i: usize = pick(1);\n\
             let x: i64 = a[i];\n\
             let y: i64 = a[i];\n\
             let r = &a[i];\n\
             let s = &a[i];\n\
             drop r;\n\
             drop s;\n\
             drop x;\n\
             drop y;\n\
         }\n",
    );
}

#[test]
fn owned_for_loop_over_array_is_accepted_and_runs() {
    let source = "fn main() -> void {\n\
         let values: Array<i64> = [1, 2, 3];\n\
         let @sum: i64 = 0;\n\
         for (value in move values) { sum += value; }\n\
     }\n\
     fn compute() -> i64 {\n\
         let values: Array<i64> = [1, 2, 3];\n\
         let @sum: i64 = 0;\n\
         for (value in move values) { sum += value; }\n\
         sum\n\
     }\n";
    let program = checked("dynamic_index_owned_array.lang", source);
    assert!(!program.report.analysis.bad);
    assert_i64(
        &run_compute(compile("dynamic_index_owned_array.lang", source)),
        6,
    );
}

#[test]
fn for_loop_over_borrowed_slice_is_accepted_and_runs() {
    let source = "fn main() -> void {\n\
         let values: [i64; 3] = [1, 2, 3];\n\
         let @sum: i64 = 0;\n\
         for (value in &values[..]) { sum += *value; }\n\
     }\n\
     fn compute() -> i64 {\n\
         let values: [i64; 3] = [1, 2, 3];\n\
         let @sum: i64 = 0;\n\
         for (value in &values[..]) { sum += *value; }\n\
         sum\n\
     }\n";
    let program = checked("dynamic_index_borrowed_slice.lang", source);
    assert!(!program.report.analysis.bad);
    assert_i64(
        &run_compute(compile("dynamic_index_borrowed_slice.lang", source)),
        6,
    );
}

#[test]
fn for_loop_early_break_cleans_up_residual_elements() {
    let source = "fn main() -> void {\n\
         let values: Array<(i64, i64)> = [(1, 2), (3, 4), (5, 6)];\n\
         let @sum: i64 = 0;\n\
         for (value in move values) {\n\
             sum += value.0 + value.1;\n\
             break;\n\
         }\n\
     }\n\
     fn compute() -> i64 {\n\
         let values: Array<(i64, i64)> = [(1, 2), (3, 4), (5, 6)];\n\
         let @sum: i64 = 0;\n\
         for (value in move values) {\n\
             sum += value.0 + value.1;\n\
             break;\n\
         }\n\
         sum\n\
     }\n";
    let program = checked("dynamic_index_early_break.lang", source);
    assert!(!program.report.analysis.bad);
    assert_i64(
        &run_compute(compile("dynamic_index_early_break.lang", source)),
        3,
    );
}

#[test]
fn cursor_roles_are_fixed_per_loop() {
    let source = "fn main() -> void {\n\
         let values: Array<i64> = [1, 2, 3];\n\
         let @sum: i64 = 0;\n\
         for (value in move values) { sum += value; }\n\
     }\n";
    let checked = checked("dynamic_index_cursor_roles.lang", source);
    let main = body_id(&checked.program, "main");
    let body = checked
        .program
        .bodies
        .iter()
        .find(|body| body.id == main)
        .expect("main body");
    let cursor_projections = body
        .iter_places()
        .flat_map(|(_, place)| place.iter_projections())
        .filter(|projection| matches!(projection, Projection::IndexCursor(_)))
        .count();
    assert_eq!(cursor_projections, 1, "one cursor place per loop");

    let shape = checked
        .report
        .bodies_prepared
        .get(main)
        .expect("prepared main shape")
        .shape
        .clone();
    let analysis =
        analyze_body(body, &shape, &AnalysisLimits::default()).expect("main body should analyze");
    let mut cursor_facts = BTreeSet::new();
    for state in analysis.node_states.values() {
        for (_, base) in state.iter() {
            let Some(may) = base.may() else {
                continue;
            };
            for fact in may {
                if let MayFact::CursorMemberMoved(base, cursor) = *fact {
                    cursor_facts.insert((base, cursor));
                }
            }
        }
    }
    assert_eq!(
        cursor_facts.len(),
        1,
        "the advancing cursor keeps one fixed fact across loop backedges"
    );
    let again =
        analyze_body(body, &shape, &AnalysisLimits::default()).expect("second main analysis");
    assert_eq!(analysis, again);
}

#[test]
fn copied_array_then_independent_index_moves_are_accepted() {
    let source = "fn pick(value: usize) -> usize { value }\n\
         fn main() -> void {\n\
             let @a: [i64; 3] = [1, 2, 3];\n\
             let b = a;\n\
             let i: usize = pick(0);\n\
             let x = move a[i];\n\
             let y = move b[i];\n\
         }\n\
         fn compute() -> i64 {\n\
             let @a: [i64; 3] = [1, 2, 3];\n\
             let b = a;\n\
             let i: usize = pick(0);\n\
             let x = move a[i];\n\
             let y = move b[i];\n\
             x + y\n\
         }\n";
    let program = checked("dynamic_index_copied_array.lang", source);
    assert!(!program.report.analysis.bad);
    assert_i64(
        &run_compute(compile("dynamic_index_copied_array.lang", source)),
        2,
    );
}

#[test]
fn push_and_remove_do_not_reset_the_same_unknown_index_vacancy() {
    // A dynamic index may still denote the member consumed before the layout
    // change, so a later dynamic move at the same unknown index must be
    // rejected instead of treating push/remove as a repair.
    let source = "fn pick(value: usize) -> usize { value }\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let @i: usize = pick(0);\n\
             let x = move a[i];\n\
             push(&mut a, 4);\n\
             i = pick(1);\n\
             let y = move a[i];\n\
             drop x;\n\
             drop y;\n\
             let @b: Array<i64> = [1, 2, 3];\n\
             let @j: usize = pick(0);\n\
             let p = move b[j];\n\
             let removed = remove(&mut b, 0);\n\
             j = pick(0);\n\
             let q = move b[j];\n\
             drop p;\n\
             drop q;\n\
             drop removed;\n\
         }\n";
    rejected("dynamic_index_push_remove_reset.lang", source);
}

#[test]
fn push_keeps_distinct_constant_element_access_usable() {
    let source = "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let moved = move a[1];\n\
             push(&mut a, 4);\n\
             let kept: i64 = a[0];\n\
             out::write_i64(moved + kept);\n\
         }\n";
    accepted("dynamic_index_push_distinct_constant.lang", source);
}

#[test]
fn mutating_an_array_field_makes_subsequent_element_access_reachable() {
    for write in [
        "fill(&mut bag);",
        "let b = &mut bag; (*b).data = [3]; drop b;",
        "let old = replace(&mut bag, Bag { data: [3] });",
        "let @g = add(&mut bag); let _ = g.next(); drop g;",
        "let t = spawn(|| with (b = &mut bag) fill(&mut *b)); join(move t);",
    ] {
        for read in [
            "let item = &bag.data[0]; x += *item;",
            "let item = move bag.data[0]; x += item;",
            "for (item in &bag.data[..]) { x += *item; }",
        ] {
            let errors = rejected(
                "filled_field.lang",
                &format!(
                    r#"
                    import /fmt/raw as out;
                    import /mem;
                    struct Bag {{ data: Array<i64>; }}
                    fn fill(b: &mut Bag) -> void {{ push(&mut (*b).data, 3); }}
                    gen add(b: &mut Bag) -> i64 {{ fill(b); yield 1; }}
                    fn main() -> void {{
                        let @bag = Bag {{ data: array::<i64>() }};
                        {write}
                        let @x = 1;
                        let p = &x;
                        {read}
                        out::write_i64(*p);
                    }}
                    "#,
                ),
            );
            assert!(
                errors.iter().any(|d| {
                    d.code == DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow)
                }),
                "{write} {read} {errors:?}"
            );
        }
    }
}
