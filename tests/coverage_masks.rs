//! Fixed-mask coverage transport and family folding regressions (D10).
//!
//! These tests exercise the source-indexed coverage witness rather than the
//! concrete runtime. A coverage witness must follow the loop sequence
//!
//! ```text
//! entry:     Cover(I, {A, B, R})
//! take Some: Cover(I, {A, B, selected, R})
//! append A:  Cover(I, {A, B, R})
//! append B:  Cover(I, {A, B, R})
//! take None: Cover(I, {A, B})
//! recombine: Cover(I, {whole})
//! ```
//!
//! Exact index membership, layout adjacency, and dynamic bounds remain runtime
//! obligations. The static mask tracks the finite prepared group-role
//! vocabulary only.

use std::collections::BTreeSet;

use some_lang::analysis::{AnalysisLimits, GroupMask, MustFact, GROUP_MASK_BITS};
use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};
use some_lang::driver::{
    analyze_main, check_main, compile_mir_test_source, execute_checked, AnalysisReport, CheckedProgram,
    CompiledProgram,
};
use some_lang::ids::{BodyId, DomainPortId, ProgramPoint};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

fn compile(name: &str, text: &str) -> CompiledProgram {
    compile_mir_test_source(name, text)
        .unwrap_or_else(|diagnostics| panic!("expected a compiled program, got {diagnostics:?}"))
}

fn check_ok(name: &str, text: &str) -> CheckedProgram {
    let program = compile(name, text);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a checked program, got {diagnostics:?}"))
}

fn check_rejected(name: &str, text: &str) -> Vec<some_lang::diagnostic::Diagnostic> {
    let program = compile(name, text);
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err("expected the capability analysis to reject the program");
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Capability(CapabilityCode::MissingPermission)
        )),
        "expected a C001 capability rejection, got {diagnostics:?}"
    );
    diagnostics
}

fn analyze(name: &str, text: &str) -> AnalysisReport {
    let program = compile(name, text);
    analyze_main(&program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a complete analysis, got {diagnostics:?}"))
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct CoverFact {
    body: BodyId,
    point: ProgramPoint,
    port: DomainPortId,
    mask: GroupMask,
}

fn cover_facts(report: &AnalysisReport) -> BTreeSet<CoverFact> {
    let mut facts = BTreeSet::new();
    for (_, context) in report.analysis.contexts.iter() {
        for (point, state) in &context.nodes {
            for (_, base) in state.iter() {
                let Some(must) = base.must() else {
                    continue;
                };
                for fact in must {
                    if let MustFact::Covers(port, mask) = *fact {
                        facts.insert(CoverFact {
                            body: context.key().body,
                            point: *point,
                            port,
                            mask,
                        });
                    }
                }
            }
        }
    }
    facts
}

fn main_body(report: &AnalysisReport) -> BodyId {
    report
        .analysis
        .contexts
        .get(report.root)
        .expect("root context")
        .key()
        .body
}

fn main_cover_facts(report: &AnalysisReport) -> BTreeSet<CoverFact> {
    let body = main_body(report);
    cover_facts(report)
        .into_iter()
        .filter(|fact| fact.body == body)
        .collect()
}

fn mask_lengths(report: &AnalysisReport) -> BTreeSet<usize> {
    main_cover_facts(report)
        .iter()
        .map(|fact| fact.mask.len())
        .collect()
}

const PARTITION_LOOP: &str = "enum Group { A, B }\n\
     fn expect(condition: bool) -> void { if (!condition) { abort(); } }\n\
     fn main() -> void {\n\
         let @m = matrix_from_values(4, 2, [1, 2, 3, 4, 5, 6, 7, 8]);\n\
         let @v = matrix_rows(&mut m);\n\
         let (@a, rest) = split_rows(move v, 0);\n\
         let (@b, @remaining) = split_rows(move rest, 0);\n\
         while (true) {\n\
             match (take_row(&mut remaining)) {\n\
                 Option::Some(row) => { append_rows(&mut a, move row); },\n\
                 Option::None => { break; },\n\
             }\n\
         }\n\
         drop remaining;\n\
         expect(row_count(&a) + row_count(&b) == 4);\n\
         drop a;\n\
         drop b;\n\
         drop m;\n\
     }\n";

#[test]
fn loop_invariant_sequence_retains_a_fixed_mask() {
    let report = analyze("coverage_loop.lang", PARTITION_LOOP);
    let lengths = mask_lengths(&report);
    // Full source, one split output pair, and the normalized loop mask. The
    // selected occurrence is folded into a destination before the loop join.
    for expected in [1_usize, 2, 3] {
        assert!(
            lengths.contains(&expected),
            "expected a coverage mask of width {expected}, saw {lengths:?}"
        );
    }
    assert!(
        lengths.iter().all(|length| *length <= 4),
        "loop coverage must not grow per iteration: {lengths:?}"
    );
}

#[test]
fn selected_survivor_is_folded_before_the_role_is_reused() {
    // A second iteration exercises role reuse: the selected role is folded into
    // the destination by append before the same split/take roles are used again.
    let source = "fn main() -> void {\n\
         let @m = matrix_from_values(6, 1, [1, 2, 3, 4, 5, 6]);\n\
         let @v = matrix_rows(&mut m);\n\
         let (@a, rest) = split_rows(move v, 0);\n\
         let (@b, @remaining) = split_rows(move rest, 0);\n\
         let @turn: bool = true;\n\
         while (true) {\n\
             match (take_row(&mut remaining)) {\n\
                 Option::Some(row) => {\n\
                     if (turn) { append_rows(&mut a, move row); turn = false; }\n\
                     else { append_rows(&mut b, move row); turn = true; }\n\
                 },\n\
                 Option::None => { break; },\n\
             }\n\
         }\n\
         abort();\n\
     }\n";
    let report = analyze("coverage_reuse.lang", source);
    let lengths = mask_lengths(&report);
    assert!(lengths.contains(&3), "normalized loop mask: {lengths:?}");
    assert!(lengths.iter().all(|length| *length <= 4));
    let second = analyze("coverage_reuse_again.lang", source);
    assert_eq!(main_cover_facts(&report), main_cover_facts(&second));
}

#[test]
fn ending_one_live_selection_keeps_the_other() {
    let source = "fn main() -> void {\n\
         let @m = matrix_from_values(2, 1, [1, 2]);\n\
         let @v = matrix_rows(&mut m);\n\
         let (@a, @b) = split_rows(move v, 1);\n\
         let first = take_row(&mut a);\n\
         let second = take_row(&mut b);\n\
         drop first;\n\
         drop second;\n\
         drop a;\n\
         drop b;\n\
         drop m;\n\
     }\n";
    check_ok("coverage_two_origins.lang", source);
}

#[test]
fn split_then_recombine_updates_coverage() {
    let source = "fn main() -> void {\n\
         let @m = matrix_from_values(4, 1, [1, 2, 3, 4]);\n\
         let @v = matrix_rows(&mut m);\n\
         let (@a, @b) = split_rows(move v, 2);\n\
         let @whole = recombine_rows(move a, move b);\n\
         drop whole;\n\
         drop m;\n\
     }\n";
    let report = analyze("coverage_split_recombine.lang", source);
    let lengths = mask_lengths(&report);
    assert!(lengths.contains(&1));
    assert!(lengths.contains(&2));
}

#[test]
fn append_folds_the_selected_role_without_growth() {
    let source = "fn main() -> void {\n\
         let @m = matrix_from_values(4, 1, [1, 2, 3, 4]);\n\
         let @v = matrix_rows(&mut m);\n\
         let (@a, rest) = split_rows(move v, 0);\n\
         let (@b, @remaining) = split_rows(move rest, 0);\n\
         while (true) {\n\
             match (take_row(&mut remaining)) {\n\
                 Option::Some(row) => { append_rows(&mut a, move row); },\n\
                 Option::None => { break; },\n\
             }\n\
         }\n\
         abort();\n\
     }\n";
    let report = analyze("coverage_append_fold.lang", source);
    let lengths = mask_lengths(&report);
    assert!(lengths.contains(&3), "normalized loop mask: {lengths:?}");
    assert!(lengths.iter().all(|length| *length <= 4));
}

#[test]
fn released_nonempty_group_invalidates_recombination() {
    let source = "fn main() -> void {\n\
         let @m = matrix_from_values(5, 1, [1, 2, 3, 4, 5]);\n\
         let v = matrix_rows(&mut m);\n\
         let (a, rest) = split_rows(move v, 2);\n\
         let (b, tail) = split_rows(move rest, 1);\n\
         drop tail;\n\
         let @whole = recombine_rows(move a, move b);\n\
         drop whole;\n\
         drop m;\n\
     }\n";
    let diagnostics = check_rejected("coverage_released_group.lang", source);
    assert!(diagnostics
        .iter()
        .any(|diagnostic| diagnostic.message.contains("RecombineRows")));
}

#[test]
fn incomplete_coverage_is_rejected_while_a_member_survives() {
    let source = "fn main() -> void {\n\
         let @m = matrix_from_values(5, 1, [1, 2, 3, 4, 5]);\n\
         let v = matrix_rows(&mut m);\n\
         let (a, rest) = split_rows(move v, 2);\n\
         let (b, tail) = split_rows(move rest, 1);\n\
         let @whole = recombine_rows(move a, move b);\n\
         drop whole;\n\
         drop tail;\n\
         drop m;\n\
     }\n";
    check_rejected("coverage_incomplete.lang", source);
}

#[test]
fn wrong_source_with_a_shared_allocation_site_is_rejected() {
    let source = "fn make(seed: i64) -> Matrix<i64> {\n\
         matrix_from_values(1, 1, [seed])\n\
     }\n\
     fn main() -> void {\n\
         let @left = make(1);\n\
         let @right = make(2);\n\
         let a = matrix_rows(&mut left);\n\
         let b = matrix_rows(&mut right);\n\
         let @whole = recombine_rows(move a, move b);\n\
         drop whole;\n\
         drop left;\n\
         drop right;\n\
     }\n";
    check_rejected("coverage_same_origin.lang", source);
}

#[test]
fn row_pipeline_check_run_and_output_are_unchanged() {
    let source = include_str!("../examples/row_pipeline.lang");
    let checked = check_ok("examples/row_pipeline.lang", source);
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    let output = match outcome {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected row_pipeline to return normally, got {other:?}"),
    };
    assert_eq!(
        output,
        include_bytes!("../examples/row_pipeline.stdout").as_slice()
    );
}

#[test]
fn coverage_masks_and_roles_are_deterministic_and_bounded() {
    let first = analyze("coverage_determinism_a.lang", PARTITION_LOOP);
    let second = analyze("coverage_determinism_b.lang", PARTITION_LOOP);
    let first_facts = cover_facts(&first);
    let second_facts = cover_facts(&second);
    assert_eq!(first_facts, second_facts);
    assert!(!first_facts.is_empty());

    let body = main_body(&first);
    let shape = &first
        .bodies_prepared
        .get(body)
        .expect("main prepared shape")
        .shape;
    let declared: BTreeSet<u32> = shape
        .group_roles()
        .values()
        .map(|role| role.raw())
        .collect();
    assert!(!declared.is_empty(), "matrix operations need group roles");
    for fact in &first_facts {
        if fact.body != body {
            continue;
        }
        for index in fact.mask.iter() {
            assert!(index < GROUP_MASK_BITS);
            assert!(
                declared.contains(&index),
                "coverage role {index} is not in the prepared vocabulary {declared:?}"
            );
        }
    }
    let role_map: Vec<_> = shape
        .group_roles()
        .iter()
        .map(|(slot, role)| (*slot, role.raw()))
        .collect();
    let second_shape = &second
        .bodies_prepared
        .get(body)
        .expect("second main prepared shape")
        .shape;
    let second_role_map: Vec<_> = second_shape
        .group_roles()
        .iter()
        .map(|(slot, role)| (*slot, role.raw()))
        .collect();
    assert_eq!(role_map, second_role_map);
}
