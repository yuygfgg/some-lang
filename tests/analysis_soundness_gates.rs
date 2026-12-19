//! Soundness regressions for mutation, storage overlap, and abort tracking.

#[path = "support/program.rs"]
pub mod program;

use std::collections::BTreeSet;

use program::{checked, run as accepts_and_runs};
use some_lang::analysis::{
    may_overlap, AbstractState, AnalysisLimits, BaseState, MissingReason, MustFact, Overlap,
    PartitionKey,
};
use some_lang::diagnostic::Diagnostic;
use some_lang::driver::{
    check_main, compile_source, dump_analysis, execute_checked, CheckedProgram,
};
use some_lang::ids::{SlotId, StorageRoleId};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

fn rejects(name: &str, source: &str) -> Vec<Diagnostic> {
    let program = match compile_source(name, source) {
        Ok(program) => program,
        Err(diagnostics) => {
            program::assert_capability(name, &diagnostics);
            return diagnostics;
        }
    };
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err(&format!("expected `{name}` to be rejected"));
    program::assert_capability(name, &diagnostics);
    diagnostics
}

fn analysis_text(checked: &CheckedProgram) -> String {
    let mut text = String::new();
    dump_analysis(&checked.report, &mut text).expect("analysis dump");
    text
}

fn assert_no_accepted_resource_violation(name: &str, source: &str) -> Option<ExecutionOutcome> {
    let program = match compile_source(name, source) {
        Ok(program) => program,
        Err(diagnostics) => {
            program::assert_capability(name, &diagnostics);
            return None;
        }
    };
    let checked = match check_main(program, &AnalysisLimits::default()) {
        Ok(checked) => checked,
        Err(diagnostics) => {
            program::assert_capability(name, &diagnostics);
            return None;
        }
    };
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    assert!(
        !matches!(outcome, ExecutionOutcome::ResourceViolation { .. }),
        "accepted program `{name}` violated a concrete resource rule: {outcome:?}"
    );
    if matches!(outcome, ExecutionOutcome::Aborted { .. }) {
        assert!(
            checked.report.analysis.may_abort,
            "`{name}` aborted but analysis reported may-abort false"
        );
        assert!(
            analysis_text(&checked).contains("may-abort true"),
            "`{name}` aborted but dump analysis reported may-abort false"
        );
    }
    Some(outcome)
}

#[test]
fn a_borrowed_boolean_only_prunes_a_branch_when_all_targets_agree() {
    for (left, right, condition, may_abort) in [
        ("true", "false", "!*r", true),
        ("false", "true", "*r", true),
        ("true", "unsafe { unknown() }", "!*r", true),
        ("true", "true", "!*r", false),
        ("false", "false", "*r", false),
    ] {
        let source = format!(
            "extern \"C\" fn unknown() -> bool model {{ model_unknown() }}
             fn main() -> void {{
                 let a = {left};
                 let b = {right};
                 let r = if (unsafe {{ unknown() }}) {{ &a }} else {{ &b }};
                 if ({condition}) {{ abort(); }}
             }}"
        );
        let program = checked("borrowed_boolean.lang", &source);
        assert_eq!(program.report.analysis.may_abort, may_abort, "{source}");
    }
}

#[test]
fn an_unordered_float_leaves_both_ordered_comparisons_false() {
    let source = "import /fmt/raw as out;
    fn main() -> void {
        let n: f64 = 0.0 / 0.0;
        let @x: i64;
        let positive = n > 0.0;
        if (positive) { x = 1; }
        if (!positive) { x = 2; }
        out::write_i64(x);
    }";
    assert_eq!(accepts_and_runs("negated_test.lang", source), b"2");
    let errors = rejects("missing_nan.lang", &source.replace("!positive", "n <= 0.0"));
    assert_eq!(errors[0].code.code(), "C004");
}

#[test]
fn mutually_exclusive_task_initializers_supply_exactly_one_handle() {
    let source = "import /fmt/raw as out;
    fn work(n: i64) -> void {
        let @pending: Task<i64>;
        if (n > 1) { pending = spawn(|| 1); }
        if (n <= 1) { pending = spawn(|| 2); }
        out::write_i64(join(move pending));
    }
    fn main() -> void { work(2); work(0); }";
    assert_eq!(accepts_and_runs("one_task.lang", source), b"12");
    for (condition, code) in [("n <= 2", "C014"), ("n < 0", "C004")] {
        let errors = rejects("task_count.lang", &source.replace("n <= 1", condition));
        assert_eq!(errors[0].code.code(), code, "{condition}: {errors:?}");
    }
}

#[test]
fn mutable_parameters_are_not_global_constants() {
    rejects(
        "soundness_f1_mutable_bool_param.lang",
        "import /fmt/raw as out;\n\
         struct S { a: i64; }\n\
         fn f(@flag: bool, @cond: bool, @s: S) -> i64 {\n\
             if (cond) { flag = true; }\n\
             if (flag) { let x = move s.a; 1 }\n\
             else { let x = move s.a; let y = move s.a; 2 }\n\
         }\n\
         fn main() -> void { let s = S { a: 1 }; out::write_i64(f(false, false, move s)); }\n",
    );

    rejects(
        "soundness_f1_mutable_index_param.lang",
        "fn f(@i: usize, @cond: bool) -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             if (cond) { i = 0; }\n\
             let x = move a[1];\n\
             drop x;\n\
             let y = remove(&mut a, i);\n\
             drop y;\n\
             drop a;\n\
         }\n\
         fn main() -> void { f(1, false); }\n",
    );

    rejects(
        "soundness_f1_uninitialized_binding.lang",
        "import /fmt/raw as out;\n\
         struct S { a: i64; }\n\
         fn f(@cond: bool, @s: S) -> i64 {\n\
             let @flag: bool;\n\
             if (cond) { flag = true; }\n\
             if (flag) { let x = move s.a; 1 }\n\
             else { let x = move s.a; let y = move s.a; 2 }\n\
         }\n\
         fn main() -> void { let s = S { a: 1 }; out::write_i64(f(false, move s)); }\n",
    );
}

#[test]
fn conditional_nested_array_length_does_not_borrow_another_arm() {
    assert_no_accepted_resource_violation(
        "soundness_f1_nested_path.lang",
        "struct P { xs: Array<i64>; }\n\
         fn f(@a: Array<i64>, @cond: bool) -> void {\n\
             let @p: P;\n\
             if (cond) { p = P { xs: move a }; }\n\
             else { p = P { xs: [1, 2, 3] }; }\n\
             let x = move p.xs[2];\n\
             drop x;\n\
             drop p;\n\
         }\n\
         fn main() -> void { let @a: Array<i64> = [1]; f(move a, true); }\n",
    );
}

#[test]
fn exclusive_helper_mutations_replace_descendant_facts() {
    rejects(
        "soundness_f2_punch_element.lang",
        "fn punch(a: &mut Array<i64>) -> void {\n\
             let x = move a[0];\n\
             drop x;\n\
         }\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2];\n\
             punch(&mut a);\n\
             let x = move a[0];\n\
             drop x;\n\
             drop a;\n\
         }\n",
    );

    rejects(
        "soundness_f2_clear.lang",
        "fn wipe(a: &mut Array<i64>) -> void { clear(a); }\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2];\n\
             wipe(&mut a);\n\
             let x = move a[0];\n\
             drop x;\n\
             drop a;\n\
         }\n",
    );

    rejects(
        "soundness_f2_nested_element.lang",
        "struct P { xs: Array<i64>; y: i64; }\n\
         fn take(p: &mut P) -> void { let x = move (*p).xs[0]; drop x; }\n\
         fn main() -> void {\n\
             let @p = P { xs: [1, 2, 3], y: 2 };\n\
             take(&mut p);\n\
             let x = move p.xs[0];\n\
             drop x;\n\
             drop p;\n\
         }\n",
    );

    rejects(
        "soundness_f2_nested_whole_field.lang",
        "struct P { xs: Array<i64>; y: i64; }\n\
         fn take(p: &mut P) -> void { let x = move (*p).xs; drop x; }\n\
         fn main() -> void {\n\
             let @p = P { xs: [1, 2, 3], y: 2 };\n\
             take(&mut p);\n\
             let x = move p.xs[0];\n\
             drop x;\n\
             drop p;\n\
         }\n",
    );

    accepts_and_runs(
        "soundness_f2_field_update.lang",
        "import /fmt/raw as out;\n\
         struct P { x: i64; y: i64; }\n\
         fn set_x(p: &mut P, value: i64) -> void { (*p).x = value; }\n\
         fn main() -> void {\n\
             let @p = P { x: 1, y: 2 };\n\
             set_x(&mut p, 5);\n\
             out::write_i64(p.x + p.y);\n\
         }\n",
    );
}

#[test]
fn recombination_requires_a_source_instance_witness() {
    rejects(
        "soundness_f3_helper_distinct_sources.lang",
        "fn make(value: i64) -> Matrix<i64> { matrix_from_values(1, 1, [value]) }\n\
         fn view(m: &mut Matrix<i64>) -> RowView<i64> { matrix_rows(m) }\n\
         fn main() -> void {\n\
             let @left = make(1);\n\
             let @right = make(2);\n\
             let a: RowView<i64> = view(&mut left);\n\
             let b: RowView<i64> = view(&mut right);\n\
             let @whole = recombine_rows(move a, move b);\n\
             drop whole;\n\
         }\n",
    );

    rejects(
        "soundness_f3_direct_distinct_sources.lang",
        "fn main() -> void {\n\
             let @left: Matrix<i64> = matrix_from_values(1, 1, [1]);\n\
             let @right: Matrix<i64> = matrix_from_values(1, 1, [2]);\n\
             let a: RowView<i64> = matrix_rows(&mut left);\n\
             let b: RowView<i64> = matrix_rows(&mut right);\n\
             let @whole = recombine_rows(move a, move b);\n\
             drop whole;\n\
         }\n",
    );

    rejects(
        "soundness_f3_wrong_source_append.lang",
        "fn main() -> void {\n\
             let @left: Matrix<i64> = matrix_from_values(1, 1, [1]);\n\
             let @right: Matrix<i64> = matrix_from_values(1, 1, [2]);\n\
             let @a: RowView<i64> = matrix_rows(&mut left);\n\
             let b: RowView<i64> = matrix_rows(&mut right);\n\
             append_rows(&mut a, move b);\n\
         }\n",
    );

    assert_eq!(
        accepts_and_runs(
            "soundness_f3_same_source_recombine.lang",
            "import /fmt/raw as out;\n\
             fn join_row_parts<T>(a: RowView<T>, b: RowView<T>) -> RowView<T> {\n\
                 recombine_rows(move a, move b)\n\
             }\n\
             fn main() -> void {\n\
                 let @m: Matrix<i64> = matrix_from_values(4, 1, [1, 2, 3, 4]);\n\
                 let v = matrix_rows(&mut m);\n\
                 let (a, b) = split_rows(move v, 2);\n\
                 let @whole = join_row_parts(move a, move b);\n\
                 out::write_i64(row_count(&whole) as i64);\n\
                 drop whole;\n\
             }\n",
        ),
        b"4",
    );
}

#[test]
fn overlap_does_not_bridge_slot_ids_to_storage_roles() {
    let key = PartitionKey::empty();
    let slot = |raw| SlotId::from_u32(raw);
    let storage = |raw| StorageRoleId::from_u32(raw);
    let separate = AbstractState::single(
        key.clone(),
        BaseState::reachable(
            BTreeSet::new(),
            [MustFact::separate(slot(1), slot(2))].into_iter().collect(),
        ),
    );
    assert!(matches!(
        may_overlap(&separate, storage(2), storage(1)),
        Overlap::Unknown(MissingReason::NoSeparationOrAlias { .. })
    ));

    let alias = AbstractState::single(
        key,
        BaseState::reachable(
            [some_lang::analysis::MayFact::may_alias(
                storage(1),
                storage(2),
            )]
            .into_iter()
            .collect(),
            BTreeSet::new(),
        ),
    );
    assert!(matches!(
        may_overlap(&alias, storage(1), storage(2)),
        Overlap::Possible(_)
    ));
}

#[test]
fn may_abort_covers_aborting_intrinsics_and_dump() {
    for (name, source) in [
        (
            "soundness_abort_matrix_from_values.lang",
            "fn main() -> void {\n\
                 let @m = matrix_from_values(2, 2, [1, 2, 3]);\n\
                 drop m;\n\
             }\n",
        ),
        (
            "soundness_abort_split_rows.lang",
            "fn main() -> void {\n\
                 let @m = matrix_from_values(1, 1, [1]);\n\
                 let v = matrix_rows(&mut m);\n\
                 let (a, b) = split_rows(move v, 5);\n\
                 drop a;\n\
                 drop b;\n\
                 drop m;\n\
             }\n",
        ),
        (
            "soundness_abort_element_mut.lang",
            "fn main() -> void {\n\
                 let @m = matrix_from_values(1, 1, [1]);\n\
                 let @v = matrix_rows(&mut m);\n\
                 let cell = element_mut(&mut v, 5, 0);\n\
                 drop cell;\n\
                 drop v;\n\
                 drop m;\n\
             }\n",
        ),
        (
            "soundness_abort_remove.lang",
            "fn main() -> void {\n\
                 let @a: Array<i64> = [1, 2];\n\
                 let x = remove(&mut a, 9);\n\
                 drop x;\n\
                 drop a;\n\
             }\n",
        ),
        (
            "soundness_abort_push.lang",
            "fn main() -> void {\n\
                 let @a: Array<i64> = [1, 2];\n\
                 push(&mut a, 3);\n\
                 drop a;\n\
             }\n",
        ),
    ] {
        let checked = checked(name, source);
        assert!(
            checked.report.analysis.may_abort,
            "`{name}` can abort at runtime and must be marked may-abort"
        );
        assert!(
            analysis_text(&checked).contains("may-abort true"),
            "`{name}` dump analysis must report may-abort true"
        );
        if let ExecutionOutcome::Aborted { .. } =
            execute_checked(&checked, ExecutionLimits::unlimited())
        {
            assert!(checked.report.analysis.may_abort);
        }
    }

    let parse = checked(
        "soundness_abort_parse_i64_err.lang",
        "fn main() -> void {\n\
             match (parse_i64(\"12\")) {\n\
                 Result::Ok(v) => { drop v; },\n\
                 Result::Err(e) => { drop e; },\n\
             }\n\
         }\n",
    );
    assert!(
        !parse.report.analysis.may_abort,
        "a defined Err result is not a source abort"
    );
    assert!(analysis_text(&parse).contains("may-abort false"));
}

#[test]
fn accepted_valid_programs_never_reach_a_resource_violation() {
    for (name, source, expected) in [
        (
            "soundness_valid_array.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @a: Array<i64> = [1, 2];\n\
                 push(&mut a, 3);\n\
                 let x = remove(&mut a, 1);\n\
                 out::write_i64(x);\n\
                 drop a;\n\
             }\n",
            &b"2"[..],
        ),
        (
            "soundness_valid_split_recombine.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @m: Matrix<i64> = matrix_from_values(4, 1, [1, 2, 3, 4]);\n\
                 let v = matrix_rows(&mut m);\n\
                 let (a, b) = split_rows(move v, 2);\n\
                 let @whole = recombine_rows(move a, move b);\n\
                 out::write_i64(row_count(&whole) as i64);\n\
                 drop whole;\n\
             }\n",
            &b"4"[..],
        ),
    ] {
        assert_eq!(accepts_and_runs(name, source), expected);
    }
}
