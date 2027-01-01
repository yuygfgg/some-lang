//! Row-view failures keep the failed condition even when they share C013.

#[path = "support/program.rs"]
pub mod program;

use some_lang::diagnostic::{
    CapabilityCode, CheckEvidence, CheckOutcome, DiagnosticCode, Requirement,
};
use some_lang::ids::Span;

fn check_row_error(
    source: &str,
    requirement: Requirement<Span>,
    outcome: CheckOutcome,
    message: &str,
) {
    let errors = program::capability_rejection("rows.lang", source);
    assert_eq!(errors.len(), 1, "{errors:?}");
    let error = &errors[0];
    assert_eq!(
        error.code,
        DiagnosticCode::Capability(CapabilityCode::InvalidRowView)
    );
    match (&requirement, outcome) {
        (Requirement::Coverage | Requirement::RowsRetained, CheckOutcome::Unproven) => {
            assert!(error
                .notes
                .iter()
                .any(|n| n.contains("row_count(&view) == 0")));
        }
        (Requirement::SameSource, CheckOutcome::Unresolved) => {
            assert!(error.notes.iter().any(|n| n.contains("branch")));
        }
        _ => {}
    }
    assert_eq!(error.message, message);
    assert_eq!(
        error.evidence.as_deref(),
        Some(&CheckEvidence::new(requirement, outcome)),
        "{error:?}"
    );
    assert!(error.suggestion.is_none());
}

#[test]
fn two_owners_from_one_constructor_are_distinct_sources() {
    let source = r#"
        fn make(x: i64) -> Matrix<i64> { matrix_from_values(1, 1, [x]) }
        fn main() -> void {
            let @left = make(1);
            let @right = make(2);
            let @a = matrix_rows(&mut left);
            let b = matrix_rows(&mut right);
            ACTION
        }
    "#;
    check_row_error(
        &source.replace("ACTION", "append_rows(&mut a, move b); drop a;"),
        Requirement::SameSource,
        CheckOutcome::Violated,
        "`append_rows` requires both views to come from the same matrix",
    );
    check_row_error(
        &source.replace(
            "ACTION",
            "let combined = recombine_rows(move a, move b); drop combined;",
        ),
        Requirement::SameSource,
        CheckOutcome::Violated,
        "`recombine_rows` requires both views to come from the same matrix",
    );
}

#[test]
fn choosing_between_matrices_leaves_the_source_unresolved() {
    let source = r#"
        fn split(cond: bool) -> void {
            let @left = matrix_from_values(2, 1, [1, 2]);
            let @right = matrix_from_values(2, 1, [3, 4]);
            let rows = if (cond) { matrix_rows(&mut left) } else { matrix_rows(&mut right) };
            let (a, b) = split_rows(move rows, 1);
            drop a;
            drop b;
        }
        fn main() -> void { split(true); }
    "#;
    check_row_error(
        source,
        Requirement::SameSource,
        CheckOutcome::Unresolved,
        "`split_rows` requires an owned row view with no outstanding element borrows",
    );
}

#[test]
fn omitted_and_discarded_rows_require_different_evidence() {
    let source = r#"
        fn join_parts(a: RowView<i64>, b: RowView<i64>) -> RowView<i64> {
            recombine_rows(move a, move b)
        }
        fn main() -> void {
            let @m = matrix_from_values(5, 1, [1, 2, 3, 4, 5]);
            let rows = matrix_rows(&mut m);
            let (a, rest) = split_rows(move rows, 2);
            let (b, tail) = split_rows(move rest, 1);
            let whole = recombine_rows(move a, move b);
            drop whole;
            drop tail;
        }
    "#;
    check_row_error(
        source,
        Requirement::Coverage,
        CheckOutcome::Unproven,
        "`recombine_rows` requires the two views to cover every original row exactly once",
    );
    let discarded = source.replace("drop tail;", "").replace(
        "let whole = recombine_rows",
        "drop tail; let whole = join_parts",
    );
    check_row_error(
        &discarded,
        Requirement::RowsRetained,
        CheckOutcome::Unproven,
        "`recombine_rows` cannot restore rows that may have been discarded",
    );
}

#[test]
fn an_empty_split_group_can_end_before_or_after_recombination() {
    let source = r#"
        fn join_parts(a: RowView<i64>, b: RowView<i64>) -> RowView<i64> {
            recombine_rows(move a, move b)
        }
        fn main() -> void {
            let @m = matrix_from_values(3, 1, [1, 2, 3]);
            let (a, rest) = split_rows(matrix_rows(&mut m), 1);
            let (empty, b) = split_rows(move rest, 0);
            EARLY
            let @whole = JOIN(move a, move b);
            LATE
            if (row_count(&whole) != 3 || *element_mut(&mut whole, 2, 0) != 3) { abort(); }
        }
    "#;
    for join in ["recombine_rows", "join_parts"] {
        let source = source.replace("JOIN", join);
        for (early, late) in [
            ("drop empty;", ""),
            ("", "drop empty;"),
            ("let alias = move empty; drop alias;", ""),
        ] {
            let input = source.replace("EARLY", early).replace("LATE", late);
            program::run("empty_group.lang", &input);
            let missing = input.replace("move rest, 0", "move rest, 1");
            let errors = program::capability_rejection("nonempty_group.lang", &missing);
            assert_eq!(errors[0].code.code(), "C013");
        }
    }
}

#[test]
fn a_zero_count_on_one_branch_cannot_mask_a_nonempty_group() {
    let source = r#"
        fn assemble(k: usize) -> void {
            let @m = matrix_from_values(3, 1, [1, 2, 3]);
            let (a, rest) = split_rows(matrix_rows(&mut m), 1);
            let (extra, b) = if (k == 0) {
                split_rows(move rest, 0)
            } else {
                split_rows(move rest, LIMIT)
            };
            EARLY
            let whole = recombine_rows(move a, move b);
            LATE
            if (row_count(&whole) != 3) { abort(); }
        }
        fn main() -> void { assemble(0); assemble(1); }
    "#;
    for matrix in [
        "matrix_from_values(3, 1, [1, 2, 3])",
        "matrix_from_values(3, 0, array::<i64>())",
    ] {
        let source = source.replace("matrix_from_values(3, 1, [1, 2, 3])", matrix);
        for (early, late) in [("drop extra;", ""), ("", "drop extra;")] {
            let input = source.replace("EARLY", early).replace("LATE", late);
            program::run("all_empty.lang", &input.replace("LIMIT", "0"));
            for limit in ["1", "2", "k"] {
                let errors = program::capability_rejection(
                    "mixed_groups.lang",
                    &input.replace("LIMIT", limit),
                );
                assert_eq!(errors[0].code.code(), "C013");
                assert!(errors[0].suggestion.is_none());
            }
        }
    }
}

#[test]
fn a_view_extracted_from_an_enum_keeps_its_count_at_a_branch_join() {
    let source = r#"
        fn assemble(k: usize) -> void {
            let @m = matrix_from_values(3, 1, [1, 2, 3]);
            let (a, @rest) = split_rows(matrix_rows(&mut m), 1);
            let (extra, b) = if (k == 0) { split_rows(move rest, 0) } else { OTHER };
            EARLY
            let whole = recombine_rows(move a, move b);
            LATE
            drop whole;
        }
        fn main() -> void { assemble(0); assemble(1); }
    "#;
    let take = r#"
        let row = match (take_row(&mut rest)) {
            Option::Some(view) => move view,
            Option::None => abort(),
        };
        (move row, move rest)
    "#;
    let layout = r#"
        let (first, last) = split_rows(move rest, 1);
        let spec = RowLayout { first: 0, count: 1, step: 1 };
        let row = match (try_row_layout(move first, spec)) {
            Result::Ok(view) => move view,
            Result::Err((view, _)) => move view,
        };
        (move row, move last)
    "#;
    for other in [take, layout] {
        let source = source.replace("OTHER", other);
        for (early, late) in [("drop extra;", ""), ("", "drop extra;")] {
            let input = source.replace("EARLY", early).replace("LATE", late);
            let errors = program::capability_rejection("row_payload.lang", &input);
            assert_eq!(errors[0].code.code(), "C013");
        }
    }
}

#[test]
fn a_fresh_row_count_proves_emptiness_only_on_the_matching_edge() {
    let source = r#"
        fn assemble(k: usize) -> void {
            let @m = matrix_from_values(3, 0, array::<i64>());
            let (a, rest) = split_rows(matrix_rows(&mut m), 1);
            let (b, tail) = split_rows(move rest, k);
            if (row_count(&tail) != 0) { return; }
            drop tail;
            let whole = recombine_rows(move a, move b);
            if (row_count(&whole) != 3) { abort(); }
        }
        fn main() -> void { assemble(2); assemble(1); }
    "#;
    program::run("empty_tail.lang", source);
    let guard = "if (row_count(&tail) != 0) { return; }";
    for check in [
        "if (row_count(&tail) == 0) {} else { return; }",
        "if (0 != row_count(&tail)) { return; }",
        "if (1 <= row_count(&tail)) { return; }",
        "if (row_count(&tail) < 1) {} else { return; }",
        "let n = row_count(&tail); let copy = n; if (copy > 0) { return; }",
        "let view = &tail; let empty = 0 == row_count(view); if (!empty) { return; }",
        "let n = if (k == 1) { row_count(&tail) } else { row_count(&tail) }; if (n != 0) { return; }",
    ] {
        program::run("empty_tail.lang", &source.replace(guard, check));
    }
    let helpers = r#"
        fn empty<T>(unused: &RowView<T>, rows: &RowView<T>) -> bool {
            let size = count(&*rows);
            size == 0
        }
        fn count<T>(rows: &RowView<T>) -> usize { row_count(rows) }
        fn choose<T>(flag: bool, x: &RowView<T>, y: &RowView<T>) -> usize {
            if (flag) { return count(x); }
            count(y)
        }
        fn reset(n: &mut usize) -> void { *n = 0; }
    "#;
    let wrapped = format!("{helpers}{source}");
    for check in [
        "if (count(&tail) != 0) { return; }",
        "if (!empty(&b, &tail)) { return; }",
        "if (false == empty(&b, &tail)) { return; }",
    ] {
        program::run("count_wrapper.lang", &wrapped.replace(guard, check));
    }
    for check in [
        "if (!empty(&tail, &b)) { return; }",
        "if (choose(k == 1, &tail, &b) != 0) { return; }",
        "let @n = count(&tail); reset(&mut n); if (n != 0) { return; }",
        "let @n = count(&tail); n = 0; if (n != 0) { return; }",
        "let n = if (k == 1) { count(&tail) } else { count(&b) }; if (n != 0) { return; }",
        "if (count(&tail) == 1) {} else { return; }",
    ] {
        let errors =
            program::capability_rejection("wrong_origin.lang", &wrapped.replace(guard, check));
        assert_eq!(errors[0].code.code(), "C013");
    }
    for guard in [
        "row_count(&tail) == 0",
        "row_count(&b) == 0",
        "column_count(&tail) != 0",
    ] {
        let input = source.replace("row_count(&tail) != 0", guard);
        let errors = program::capability_rejection("wrong_count.lang", &input);
        assert_eq!(errors[0].code.code(), "C013");
    }
}

#[test]
fn appending_two_groups_preserves_emptiness_only_when_both_are_empty() {
    let source = r#"
        fn assemble(k: usize) -> void {
            let @m = matrix_from_values(3, 0, array::<i64>());
            let (a, rest) = split_rows(matrix_rows(&mut m), 1);
            let (@extra, suffix) = split_rows(move rest, LEFT);
            let (incoming, b) = split_rows(move suffix, RIGHT);
            append_rows(&mut extra, move incoming);
            drop extra;
            let whole = recombine_rows(move a, move b);
            if (row_count(&whole) != 3) { abort(); }
        }
        fn main() -> void { assemble(0); assemble(1); }
    "#;
    let append = |a, b| source.replace("LEFT", a).replace("RIGHT", b);
    program::run("append_empty.lang", &append("0", "0"));
    for (left, right) in [("1", "0"), ("0", "1"), ("k", "0"), ("0", "k"), ("1", "1")] {
        let errors = program::capability_rejection("append_nonempty.lang", &append(left, right));
        assert_eq!(errors[0].code.code(), "C013");
    }
}

#[test]
fn appending_rows_invalidates_an_earlier_zero_count() {
    let source = r#"
        fn main() -> void {
            let @m = matrix_from_values(3, 1, [1, 2, 3]);
            let (a, rest) = split_rows(matrix_rows(&mut m), 1);
            let (b, suffix) = split_rows(move rest, 1);
            let (@extra, moved) = split_rows(move suffix, 0);
            let count = row_count(&extra);
            append_rows(&mut extra, move moved);
            if (count != 0) { return; }
            drop extra;
            let whole = recombine_rows(move a, move b);
            drop whole;
        }
    "#;
    let guarded = source
        .replace(
            "let count = row_count(&extra);",
            "if (row_count(&extra) != 0) { return; }",
        )
        .replace("if (count != 0) { return; }", "");
    let saved_test = source
        .replace(
            "let count = row_count(&extra);",
            "let empty = row_count(&extra) == 0;",
        )
        .replace("if (count != 0)", "if (!empty)");
    for input in [source, &guarded, &saved_test] {
        let errors = program::capability_rejection("appended_rows.lang", input);
        assert_eq!(errors[0].code.code(), "C013");
    }
}

#[test]
fn missing_authority_and_missing_row_transfers_are_distinct() {
    use some_lang::analysis::transfer::{transfer_intrinsic_call, IntrinsicCall};
    use some_lang::analysis::{AbstractState, ContextShape, MustFact, PartitionKey};
    use some_lang::mir::TerminatorKind;
    use some_lang::types::prelude::IntrinsicKind;

    let checked = program::checked(
        "append.lang",
        r#"
        fn main() -> void {
            let @m = matrix_from_values(2, 1, [1, 2]);
            let rows = matrix_rows(&mut m);
            let (@a, b) = split_rows(move rows, 1);
            append_rows(&mut a, move b);
            drop a;
        }
    "#,
    );
    let id = program::body_id(&checked.program, "main");
    let body = checked
        .program
        .bodies
        .iter()
        .find(|body| body.id == id)
        .unwrap();
    let shape = &checked.report.bodies_prepared.get(id).unwrap().shape;

    // Present the same input with progressively more authority. The
    // diagnostic must follow the first missing fact, even within C013.
    for (kind, call) in [
        (IntrinsicKind::SplitRows, IntrinsicCall::SplitRows),
        (IntrinsicKind::AppendRows, IntrinsicCall::AppendRows),
    ] {
        let point = *shape
            .intrinsic_kinds()
            .iter()
            .find(|(_, intrinsic)| **intrinsic == kind)
            .unwrap()
            .0;
        let TerminatorKind::Call {
            arguments,
            destination,
            continuation,
            ..
        } = &body.terminator_at(point).unwrap().kind
        else {
            panic!("missing row call")
        };
        let failure = |layout: &ContextShape, facts: &[MustFact]| {
            let mut input = AbstractState::new();
            let state = input.entry_or_insert_reachable(&PartitionKey::empty());
            for &fact in facts {
                state.insert_must(fact);
            }
            let edges = transfer_intrinsic_call(
                layout,
                body,
                point,
                &input,
                call,
                arguments,
                *destination,
                *continuation,
            );
            assert!(edges.bad);
            let reason = edges.reason.unwrap();
            assert_eq!(reason.code, CapabilityCode::InvalidRowView);
            *reason.evidence.unwrap()
        };
        let slot = shape
            .direct_local_slot(arguments[0].operand.as_local().unwrap())
            .unwrap();
        let full = MustFact::full(slot);
        let readable = MustFact::can_read(slot);
        for (facts, missing) in [
            (&[][..], Requirement::Initialized),
            (&[full], Requirement::ReadPermission),
            (&[full, readable], Requirement::Ownership),
        ] {
            assert_eq!(
                failure(shape, facts),
                CheckEvidence::new(missing, CheckOutcome::Unproven)
            );
        }
        assert_eq!(
            failure(&ContextShape::builder().build(), &[]),
            CheckEvidence::new(Requirement::Transfer, CheckOutcome::Unsupported)
        );
    }
}
