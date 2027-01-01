//! Check local claims against the concrete selections. Some fixtures
//! deliberately violate the claim and run directly on typed MIR.

#[path = "support/program.rs"]
pub mod program;

use some_lang::driver::{build_runtime_program, run_cli, EXIT_SOURCE_REJECTED, EXIT_SUCCESS};
use some_lang::mir::AssumptionKind;
use some_lang::runtime::{
    AbortReasonKind, ExecutionLimits, ExecutionOutcome, Machine, ResourceErrorKind,
};
use some_lang::source::SourceMap;

fn execute(source: &str) -> ExecutionOutcome {
    let compiled = program::compile("assumption.lang", source);
    let runtime = build_runtime_program(&compiled);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(program::body_id(&compiled, "main"));
    if matches!(outcome, ExecutionOutcome::Returned { .. }) {
        assert!(machine.loans().is_empty());
    }
    outcome
}

fn rejected(source: &str, expected: AssumptionKind, call: &str) {
    let result = execute(source);
    let ExecutionOutcome::ResourceViolation { violation, .. } = result else {
        panic!("expected a false assumption, got {result:?}");
    };
    let ResourceErrorKind::FalseAssumption { kind, span } = violation.kind else {
        panic!("expected a false assumption, got {violation:?}");
    };
    assert_eq!(kind, expected);
    assert_eq!(&source[span.start as usize..span.end as usize], call);
    assert!(violation.point.is_some());
}

fn selection(first: &str, second: &str, index: usize) -> String {
    format!(
        "fn pick(@a: Array<i64>, i: usize, j: usize) -> void {{
            let first = {first};
            let second = unsafe {{ {second} }};
            drop second;
            drop first;
         }}
         fn main() -> void {{ pick([2, 4], 0, {index}); }}"
    )
}

#[test]
fn the_selected_cell_is_checked_before_the_access_and_after_the_bounds_check() {
    for (first, kind, name, accesses) in [
        (
            "move a[i]",
            AssumptionKind::Initialized,
            "assume_initialized",
            &["a[j]", "move a[j]", "&a[j]", "&mut a[j]"][..],
        ),
        (
            "&mut a[i]",
            AssumptionKind::Disjoint,
            "assume_disjoint",
            &["a[j]", "move a[j]"][..],
        ),
    ] {
        for access in accesses {
            let anchor = if kind == AssumptionKind::Disjoint {
                "first, "
            } else {
                ""
            };
            let claim = format!("{name}({anchor}{access})");
            for index in 0..=2 {
                let source = selection(first, &claim, index);
                match index {
                    0 => rejected(&source, kind, &claim),
                    1 => {
                        program::returned(execute(&source));
                    }
                    _ => {
                        let result = execute(&source);
                        assert!(
                            matches!(&result, ExecutionOutcome::Aborted { reason, .. }
                                if reason.kind == AbortReasonKind::BoundsFailure),
                            "{source}: {result:?}"
                        );
                    }
                }
                let checked = program::checked("cell.lang", &source);
                some_lang::lean::compare(&checked, 10_000).unwrap();
            }
        }
    }
}

#[test]
fn the_evaluated_cell_is_the_one_that_the_operation_consumes() {
    let source = r#"
        fn advance(n: &mut usize) -> usize {
            let old = *n;
            *n += 1;
            old
        }
        fn main() -> void {
            let @index: usize = 0;
            let data = [3, 7, 11];
            let x = move data[advance(&mut index)];
            let y = unsafe { assume_initialized(move data[advance(&mut index)]) };
            let z = unsafe { assume_initialized(data[advance(&mut index)]) };
            if (x != 3 || y != 7 || z != 11 || index != 3) { abort(); }
        }
    "#;
    program::returned(execute(source));
    some_lang::lean::compare(&program::checked("once.lang", source), 10_000).unwrap();
}

#[test]
fn a_vacancy_inside_the_selected_element_is_part_of_the_claim() {
    let source = r#"
        struct Pair { x: i64; y: i64; }
        fn pick(i: usize) -> void {
            let data = [Pair { x: 2, y: 3 }, Pair { x: 4, y: 5 }];
            let old = move data[0].y;
            let pair = unsafe { assume_initialized(move data[i]) };
            drop pair;
        }
        fn main() -> void { pick(1); }
    "#;
    program::returned(execute(source));
    let false_claim = source.replace("pick(1)", "pick(0)");
    rejected(
        &false_claim,
        AssumptionKind::Initialized,
        "assume_initialized(move data[i])",
    );
    for input in [source, &false_claim] {
        some_lang::lean::compare(&program::checked("field.lang", input), 10_000).unwrap();
    }
}

#[test]
fn a_present_box_handle_does_not_prove_its_payload_is_initialized() {
    let source = r#"
        fn pick(i: usize) -> void {
            let @a = [boxed(1), boxed(2)];
            let old = move *a[0];
            let selected = unsafe { assume_initialized(move a[i]) };
            if (*selected != 2 || old != 1) { abort(); }
        }
        fn main() -> void { pick(1); }
    "#;
    let invalid = source.replace("pick(1)", "pick(0)");
    program::returned(execute(source));
    rejected(
        &invalid,
        AssumptionKind::Initialized,
        "assume_initialized(move a[i])",
    );
    for input in [source, &invalid] {
        some_lang::lean::compare(&program::checked("box.lang", input), 10_000).unwrap();
    }
}

const PAIR: &str = r#"
fn pair(xs: &mut [i64], i: usize, j: usize) -> (&mut i64, &mut i64) {
    let x = &mut xs[i];
    let y = unsafe { assume_disjoint(x, &mut xs[j]) };
    (move x, move y)
}
fn main() -> void {
    let @a = [1, 2, 3];
    let (x, y) = pair(&mut a[1..], 0, 1);
    *x += 10;
    *y += 20;
    if (a[1] != 12 || a[2] != 23) { abort(); }
}
"#;

const COMBINED: &str = r#"
fn select(i: usize, j: usize, k: usize) -> void {
    let @a = [3, 7, 11];
    let first = &mut a[i];
    let old = unsafe { assume_disjoint(first, move a[j]) };
    let last = unsafe { assume_disjoint(first, assume_initialized(&mut a[k])) };
    *first += old + *last;
    if (*first != 21) { abort(); }
}
fn main() -> void { select(0, 1, 2); }
"#;

#[test]
fn the_two_claims_use_the_same_cell_and_keep_separate_failure_locations() {
    let reversed = COMBINED.replace(
        "assume_disjoint(first, assume_initialized(&mut a[k]))",
        "assume_initialized(assume_disjoint(first, &mut a[k]))",
    );
    for (source, overlap, vacant) in [
        (
            COMBINED,
            "assume_disjoint(first, assume_initialized(&mut a[k]))",
            "assume_initialized(&mut a[k])",
        ),
        (
            reversed.as_str(),
            "assume_disjoint(first, &mut a[k])",
            "assume_initialized(assume_disjoint(first, &mut a[k]))",
        ),
    ] {
        program::run("both.lang", source);
        for (i, kind, claim) in [
            (0, AssumptionKind::Disjoint, overlap),
            (1, AssumptionKind::Initialized, vacant),
        ] {
            let invalid = source.replace("0, 1, 2", &format!("0, 1, {i}"));
            rejected(&invalid, kind, claim);
            some_lang::lean::compare(&program::checked("both.lang", &invalid), 10_000).unwrap();
        }
    }
}

#[test]
fn disjoint_uses_the_actual_cells_of_a_reborrowed_slice() {
    program::returned(execute(PAIR));
    rejected(
        &PAIR.replace("0, 1);", "0, 0);"),
        AssumptionKind::Disjoint,
        "assume_disjoint(x, &mut xs[j])",
    );
    let outcome = execute(&PAIR.replace("0, 1);", "0, 2);"));
    assert!(
        matches!(&outcome, ExecutionOutcome::Aborted { reason, .. }
            if reason.kind == AbortReasonKind::BoundsFailure),
        "{outcome:?}"
    );
}

#[test]
fn disjoint_checks_overlapping_ranges_and_ignores_empty_descriptors() {
    let source = r#"
        fn split(a: &mut [i64], end: usize, start: usize) -> void {
            let head = &mut a[..end];
            let tail = unsafe { assume_disjoint(head, &mut a[start..]) };
            if (len(&*head) != end || len(&*tail) != 3 - start) { abort(); }
        }
        fn main() -> void {
            let @xs: [i64; 3] = [1, 2, 3];
            split(&mut xs[..], 0, 0);
            split(&mut xs[..], 3, 3);
            split(&mut xs[..], 1, 1);
        }
    "#;
    program::returned(execute(source));
    rejected(
        &source.replace("1, 1);", "2, 1);"),
        AssumptionKind::Disjoint,
        "assume_disjoint(head, &mut a[start..])",
    );
}

#[test]
fn a_shared_borrow_can_also_break_a_separation_promise() {
    let source = r#"
        fn select(a: &[i64], i: usize, j: usize) -> void {
            let first = &a[i];
            let second = unsafe { assume_disjoint(first, &a[j]) };
            let _ = *first + *second;
        }
        fn main() -> void { let a = [1, 2]; select(&a[..], 0, 0); }
    "#;
    rejected(
        source,
        AssumptionKind::Disjoint,
        "assume_disjoint(first, &a[j])",
    );
}

#[test]
fn each_named_selection_is_compared_only_with_the_new_borrow() {
    let source = r#"
        fn edit(a: &mut [i64], i: usize, j: usize, k: usize) -> void {
            let x = &a[i];
            let y = &a[j];
            let z = unsafe { assume_disjoint(x, y, &mut a[k]) };
            *z += *x + *y;
        }
        fn main() -> void {
            let @a = [1, 2, 3];
            edit(&mut a[..], 0, 0, 2);
            if (a[2] != 5) { abort(); }
        }
    "#;
    // The two shared references may read the same cell.
    program::returned(execute(source));
    let checked = program::checked("shared.lang", source);
    some_lang::lean::compare(&checked, 10_000).unwrap();
    for indices in ["0, 1, 0", "0, 1, 1"] {
        let invalid = source.replace("0, 0, 2", indices);
        rejected(
            &invalid,
            AssumptionKind::Disjoint,
            "assume_disjoint(x, y, &mut a[k])",
        );
        let checked = program::checked("overlap.lang", &invalid);
        some_lang::lean::compare(&checked, 10_000).unwrap();
    }
}

#[test]
fn disjoint_uses_the_saved_index_and_evaluates_the_next_index_once() {
    program::returned(execute(
        r#"
        fn advance(n: &mut usize) -> usize {
            let old = *n;
            *n += 1;
            old
        }
        fn main() -> void {
            let @a = [3, 7, 11];
            let @i: usize = 0;
            let x = &mut a[i];
            i = 1;
            let y = unsafe { assume_disjoint(x, &mut a[advance(&mut i)]) };
            if (*x != 3 || *y != 7 || i != 2) { abort(); }
        }
        "#,
    ));
}

#[test]
fn a_true_claim_still_checks_unrelated_loans() {
    let result = execute(
        r#"
        fn edit(a: &mut [i64], i: usize, j: usize, k: usize) -> void {
            let first = &mut a[i];
            let second = &mut a[j];
            let third = unsafe { assume_disjoint(first, &mut a[k]) };
            *third = *first + *second;
        }
        fn main() -> void { let @a = [1, 2]; edit(&mut a[..], 0, 1, 1); }
        "#,
    );
    assert!(
        matches!(&result, ExecutionOutcome::ResourceViolation { violation, .. }
            if violation.kind == ResourceErrorKind::ExclusiveConflict),
        "{result:?}"
    );
}

const SELECT: &str = r#"
fn select(i: usize) -> void {
    let @a = [3];
    let @b = [3];
    let slices = [&mut a[..], &mut b[..]];
    let s = move slices[i];
    let z = unsafe { assume_target(a, &mut s[0]) };
    *z = 7;
}
fn main() -> void { select(0); }
"#;

#[test]
fn target_checks_provenance_even_without_a_later_conflict() {
    program::returned(execute(SELECT));
    rejected(
        &SELECT.replace("select(0)", "select(1)"),
        AssumptionKind::Target,
        "assume_target(a, &mut s[0])",
    );
}

#[test]
fn target_checks_the_allocation_even_when_a_subslice_has_no_elements() {
    for range in ["0..1", "1..", "..0"] {
        let claim = format!("assume_target(a, &mut s[{range}])");
        let input = SELECT
            .replace("assume_target(a, &mut s[0])", &claim)
            .replace("*z = 7;", "drop z;");
        let wrong = input.replace("select(0)", "select(1)");
        program::returned(execute(&input));
        rejected(&wrong, AssumptionKind::Target, &claim);
        for source in [&input, &wrong] {
            some_lang::lean::compare(&program::checked("range.lang", source), 10_000).unwrap();
        }
    }
}

#[test]
fn target_follows_the_backing_allocation_when_a_handle_moves() {
    let source = r#"
        fn main() -> void {
            let @a = [3];
            let s = &mut a[..];
            let owner = move a;
            a = [3];
            let z = unsafe { assume_target(owner, &mut s[0]) };
            *z = 7;
            if (owner[0] != 7 || a[0] != 3) { abort(); }
        }
    "#;
    program::returned(execute(source));
    rejected(
        &source.replace("assume_target(owner,", "assume_target(a,"),
        AssumptionKind::Target,
        "assume_target(a, &mut s[0])",
    );
}

#[test]
fn both_machines_agree_on_each_step_and_the_stopping_point() {
    for source in [
        PAIR,
        SELECT,
        &PAIR.replace("0, 1);", "0, 2);"),
        &PAIR.replace("0, 1);", "0, 0);"),
        &SELECT.replace("select(0)", "select(1)"),
    ] {
        let checked = program::checked("claims.lang", source);
        some_lang::lean::compare(&checked, 10_000).unwrap();
    }
}

#[test]
fn checked_interpreters_preserve_the_layout_and_both_owner_choices() {
    for source in [
        include_str!("fixtures/borrow_assumptions.lang"),
        include_str!("fixtures/assumption_table.lang"),
    ] {
        let checked = program::checked("layout.lang", source);
        let outcome = some_lang::driver::execute_checked(&checked, ExecutionLimits::unlimited());
        program::returned(outcome);
        some_lang::lean::execute(&checked, 1_000_000).unwrap();
    }
}

#[test]
fn a_checked_transformation_reports_the_claim_and_its_invocation() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("main.lang");
    std::fs::write(
        dir.path().join("choose.lang"),
        r#"
        import /meta as m;
        export fn choose(input: &m::Fragment) -> Result<m::Expansion, m::Error> {
            let @a = [1];
            let @b = [2];
            let views = [&mut a[..], &mut b[..]];
            let s = move views[len(&m::bytes(input)[..])];
            let z = unsafe { assume_target(a, &mut s[0]) };
            *z = 4;
            m::replace(m::text("4"))
        }
        "#,
    )
    .unwrap();
    for (input, expected) in [("", EXIT_SUCCESS), ("x", EXIT_SOURCE_REJECTED)] {
        let source = format!(
            "import ./choose as c; fn main() -> void {{ let n = @(c::choose) {{{input}}}; }}"
        );
        std::fs::write(&path, source).unwrap();
        let mut sources = SourceMap::new();
        let outcome = run_cli(
            ["check", "--meta-checks", path.to_str().unwrap()]
                .into_iter()
                .map(str::to_owned),
            &mut sources,
        );
        assert_eq!(outcome.code, expected, "{outcome:?}");
        if expected == EXIT_SOURCE_REJECTED {
            let error = &outcome.diagnostics[0];
            assert_eq!(error.code.code(), "C018");
            assert_eq!(
                sources.span_text(error.primary),
                Some("assume_target(a, &mut s[0])")
            );
            assert!(error
                .related
                .iter()
                .any(|label| sources.span_text(label.span) == Some("c::choose")));
        }
    }
}

#[test]
fn checked_interpreters_report_the_claim_at_its_source() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("claims.lang");
    let path = path.to_str().unwrap();
    for (source, claim) in [
        (
            COMBINED.replace("0, 1, 2", "0, 1, 0"),
            "assume_disjoint(first, assume_initialized(&mut a[k]))",
        ),
        (
            COMBINED.replace("0, 1, 2", "0, 1, 1"),
            "assume_initialized(&mut a[k])",
        ),
        (
            selection("move a[i]", "assume_initialized(move a[j])", 0),
            "assume_initialized(move a[j])",
        ),
        (
            selection("&mut a[i]", "assume_disjoint(first, a[j])", 0),
            "assume_disjoint(first, a[j])",
        ),
        (
            PAIR.replace("0, 1);", "0, 0);"),
            "assume_disjoint(x, &mut xs[j])",
        ),
        (
            SELECT.replace("select(0)", "select(1)"),
            "assume_target(a, &mut s[0])",
        ),
    ] {
        std::fs::write(path, source).unwrap();
        for interpreter in ["rust", "lean"] {
            let mut sources = SourceMap::new();
            let checked = run_cli(
                ["run", "--interpreter", interpreter, path]
                    .into_iter()
                    .map(str::to_owned),
                &mut sources,
            );
            assert_eq!(checked.code, EXIT_SOURCE_REJECTED, "{checked:?}");
            assert_eq!(checked.diagnostics.len(), 1);
            let error = &checked.diagnostics[0];
            assert_eq!(error.code.code(), "C018", "{error:?}");
            assert_eq!(sources.span_text(error.primary), Some(claim));
            assert!(error.message.contains(claim.split_once('(').unwrap().0));
        }
    }

    // The final fixture selects the other array without a conflicting use.
    let mut sources = SourceMap::new();
    let unchecked = run_cli(
        ["run", "--no-run-checks", path]
            .into_iter()
            .map(str::to_owned),
        &mut sources,
    );
    assert_eq!(unchecked.code, EXIT_SUCCESS, "{unchecked:?}");
}
