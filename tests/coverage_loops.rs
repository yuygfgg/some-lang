//! Loop-invariant coverage-mask and exact A/B boundary regressions (D10).
//!
//! The required `partition_rows` sequence is
//!
//! ```text
//! loop entry:  Cover(I, {A, B, R})
//! take Some:   Cover(I, {A, B, selected, R})
//! route to A:  Cover(I, {A, B, R})
//! route to B:  Cover(I, {A, B, R})
//! take None:   R is empty; Cover(I, {A, B})
//! ```
//!
//! Both routing branches must normalize to the destination group roles before
//! the loop-header intersection. The exit then exports an exact two-role mask
//! through the call boundary, so the caller's `recombine_rows` uses the exact
//! coverage path rather than the coarse same-source fallback.

use std::collections::{BTreeMap, BTreeSet};

use some_lang::analysis::{AbstractState, AnalysisLimits, BaseState, GroupMask, MustFact};
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{
    analyze_main, check_main, compile_mir_test_source, execute_checked, AnalysisReport, CheckedProgram,
    CompiledProgram,
};
use some_lang::ids::{BodyId, DomainPortId, ProgramPoint};
use some_lang::mir::{CallTarget, Operand, TerminatorKind};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};
use some_lang::types::prelude::IntrinsicKind;

fn compile(name: &str, text: &str) -> CompiledProgram {
    compile_mir_test_source(name, text)
        .unwrap_or_else(|diagnostics| panic!("expected a compiled program, got {diagnostics:?}"))
}

fn check_ok(name: &str, text: &str) -> CheckedProgram {
    let program = compile(name, text);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a checked program, got {diagnostics:?}"))
}

fn check_rejected(name: &str, text: &str) -> Vec<Diagnostic> {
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

fn body_ids_by_name(program: &CompiledProgram) -> BTreeMap<String, BodyId> {
    let mut names = BTreeMap::new();
    for (definition, name) in &program.def_name {
        if let Some(body) = program.body_of.get(definition) {
            names.insert(name.clone(), *body);
        }
    }
    names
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

fn state_masks(state: &AbstractState) -> BTreeSet<GroupMask> {
    let mut masks = BTreeSet::new();
    for (_, base) in state.iter() {
        if let BaseState::Reachable { must, .. } = base {
            for fact in must {
                if let MustFact::Covers(_, mask) = *fact {
                    masks.insert(mask);
                }
            }
        }
    }
    masks
}

fn node_masks(report: &AnalysisReport, body: BodyId, point: ProgramPoint) -> BTreeSet<GroupMask> {
    let mut masks = BTreeSet::new();
    for (_, context) in report.analysis.contexts.iter() {
        if context.key().body != body {
            continue;
        }
        if let Some(state) = context.nodes.get(&point) {
            masks.extend(state_masks(state));
        }
    }
    masks
}

fn exit_masks(report: &AnalysisReport, body: BodyId) -> BTreeSet<GroupMask> {
    let mut masks = BTreeSet::new();
    for (_, context) in report.analysis.contexts.iter() {
        if context.key().body != body {
            continue;
        }
        for state in context.exits.values() {
            masks.extend(state_masks(state));
        }
    }
    masks
}

fn body_cover_masks(report: &AnalysisReport, body: BodyId) -> BTreeSet<GroupMask> {
    cover_facts(report)
        .into_iter()
        .filter(|fact| fact.body == body)
        .map(|fact| fact.mask)
        .collect()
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

fn mask_has_len(masks: &BTreeSet<GroupMask>, len: usize) -> bool {
    masks.iter().any(|mask| mask.len() == len)
}

fn partition_source(routing: &str, tail: &str) -> String {
    format!(
        "fn partition_rows(@source: &mut Matrix<i64>) -> (RowView<i64>, RowView<i64>) {{\n\
             let (@a, rest) = split_rows(matrix_rows(move source), 0);\n\
             let (@b, @remaining) = split_rows(move rest, 0);\n\
             let @index: usize = 0;\n\
             while (true) {{\n\
                 match (take_row(&mut remaining)) {{\n\
                     Option::Some(row) => {{\n\
                         {routing}\n\
                         index += 1;\n\
                     }},\n\
                     Option::None => {{ break; }},\n\
                 }}\n\
             }}\n\
             drop remaining;\n\
             (move a, move b)\n\
         }}\n\
         {tail}"
    )
}

fn recombine_main() -> &'static str {
    "fn main() -> void {\n\
         let @m = matrix_from_values(4, 2, [1, 2, 3, 4, 5, 6, 7, 8]);\n\
         let (@a, @b) = partition_rows(&mut m);\n\
         let @whole = recombine_rows(move a, move b);\n\
         drop whole;\n\
         drop m;\n\
     }\n"
}

fn drop_main() -> &'static str {
    "fn main() -> void {\n\
         let @m = matrix_from_values(4, 2, [1, 2, 3, 4, 5, 6, 7, 8]);\n\
         let (@a, @b) = partition_rows(&mut m);\n\
         drop a;\n\
         drop b;\n\
         drop m;\n\
     }\n"
}

#[test]
fn partition_rows_loop_exports_exact_ab_coverage_and_recombines() {
    let routing = "if (index % 2 == 0) { append_rows(&mut a, move row); }\n\
                   else { append_rows(&mut b, move row); }";
    let source = partition_source(routing, recombine_main());
    let checked = check_ok("coverage_loop_exact.lang", &source);
    let report = analyze("coverage_loop_exact.lang", &source);
    let names = body_ids_by_name(&checked.program);
    let partition = names["partition_rows"];
    let main = main_body(&report);

    let exits = exit_masks(&report, partition);
    assert!(!exits.is_empty(), "partition_rows must have an exit mask");
    assert!(
        exits.iter().all(|mask| mask.len() == 2),
        "the loop exit must be exactly Cover(I, {{A, B}}), saw {exits:?}"
    );
    assert!(
        mask_has_len(&body_cover_masks(&report, main), 2),
        "the caller must carry the exact two-role returned mask"
    );
}

#[test]
fn both_routing_branches_normalize_to_the_loop_header_mask() {
    let routing = "if (index % 2 == 0) { append_rows(&mut a, move row); }\n\
                   else { append_rows(&mut b, move row); }";
    let source = partition_source(routing, drop_main());
    let checked = check_ok("coverage_loop_branches.lang", &source);
    let report = analyze("coverage_loop_branches.lang", &source);
    let names = body_ids_by_name(&checked.program);
    let partition = names["partition_rows"];
    let prepared = report
        .bodies_prepared
        .get(partition)
        .expect("prepared body");
    let body = checked
        .program
        .bodies
        .iter()
        .find(|body| body.id == partition)
        .expect("typed body");

    let header = body
        .iter_blocks()
        .find_map(|(block, basic_block)| {
            let TerminatorKind::Branch {
                condition: Operand::Local(local),
                ..
            } = &basic_block.terminator.kind
            else {
                return None;
            };
            (prepared.shape.branch_constant(*local) == Some(true)).then_some(block)
        })
        .expect("while (true) header block");
    let header_masks = node_masks(&report, partition, ProgramPoint::new(header, 0));
    assert_eq!(
        header_masks.len(),
        1,
        "the loop header must join one fixed mask, saw {header_masks:?}"
    );
    let header_mask = *header_masks.iter().next().expect("header mask");
    assert_eq!(header_mask.len(), 3, "loop entry is Cover(I, {{A, B, R}})");

    let mut append_continuations = Vec::new();
    for (_, basic_block) in body.iter_blocks() {
        let TerminatorKind::Call {
            target: CallTarget::Intrinsic(intrinsic),
            continuation,
            ..
        } = &basic_block.terminator.kind
        else {
            continue;
        };
        let kind = checked
            .program
            .definitions
            .intrinsic(*intrinsic)
            .map(|definition| definition.intrinsic_kind);
        if kind == Some(IntrinsicKind::AppendRows) {
            append_continuations.push(*continuation);
        }
    }
    assert_eq!(
        append_continuations.len(),
        2,
        "the routing example has one append per branch"
    );
    for continuation in append_continuations {
        let masks = node_masks(&report, partition, ProgramPoint::new(continuation, 0));
        assert!(
            masks.contains(&header_mask),
            "routing branch did not normalize to {header_mask}: {masks:?}"
        );
    }

    let loop_masks: BTreeSet<GroupMask> = body_cover_masks(&report, partition);
    assert!(
        loop_masks.iter().all(|mask| mask.len() <= 4),
        "the selected role must fold without per-iteration growth: {loop_masks:?}"
    );
}

#[test]
fn take_none_eliminates_the_proven_empty_residual_group() {
    let source = "fn partition_rows(@source: &mut Matrix<i64>) -> RowView<i64> {\n\
         let (@a, rest) = split_rows(matrix_rows(move source), 0);\n\
         let (@b, @remaining) = split_rows(move rest, 0);\n\
         let @index: usize = 0;\n\
         while (true) {\n\
             match (take_row(&mut remaining)) {\n\
                 Option::Some(row) => {\n\
                     if (index % 2 == 0) { append_rows(&mut a, move row); }\n\
                     else { append_rows(&mut b, move row); }\n\
                     index += 1;\n\
                 },\n\
                 Option::None => { break; },\n\
             }\n\
         }\n\
         // `remaining` is still live here. Only take_row exhaustion proves it\n\
         // empty, so this recombination must use Cover(I, {A, B}).\n\
         let @whole = recombine_rows(move a, move b);\n\
         drop remaining;\n\
         move whole\n\
     }\n\
     fn main() -> void {\n\
         let @m = matrix_from_values(4, 2, [1, 2, 3, 4, 5, 6, 7, 8]);\n\
         let @whole = partition_rows(&mut m);\n\
         drop whole;\n\
         drop m;\n\
     }\n";
    let checked = check_ok("coverage_loop_take_none.lang", source);
    let report = analyze("coverage_loop_take_none.lang", source);
    let names = body_ids_by_name(&checked.program);
    let partition = names["partition_rows"];
    let masks = body_cover_masks(&report, partition);
    assert!(
        mask_has_len(&masks, 2),
        "the loop exit must retain Cover(I, {{A, B}}): {masks:?}"
    );
}

#[test]
fn missing_a_b_group_after_a_loop_is_rejected_statically() {
    let source = "fn main() -> void {\n\
         let @m = matrix_from_values(4, 2, [1, 2, 3, 4, 5, 6, 7, 8]);\n\
         let @v = matrix_rows(&mut m);\n\
         let (@a, rest) = split_rows(move v, 0);\n\
         let (@b, @remaining) = split_rows(move rest, 0);\n\
         let @index: usize = 0;\n\
         while (true) {\n\
             match (take_row(&mut remaining)) {\n\
                 Option::Some(row) => {\n\
                     if (index % 2 == 0) { append_rows(&mut a, move row); }\n\
                     else { append_rows(&mut b, move row); }\n\
                     index += 1;\n\
                 },\n\
                 Option::None => { break; },\n\
             }\n\
         }\n\
         // Drop one complete group and recombine with the empty residual. B is\n\
         // nonempty, so the pair cannot cover the source.\n\
         drop b;\n\
         let @whole = recombine_rows(move a, move remaining);\n\
         drop whole;\n\
         drop m;\n\
     }\n";
    let diagnostics = check_rejected("coverage_loop_missing_group.lang", source);
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("RecombineRows")),
        "the returned masks must reject the incomplete recombine: {diagnostics:?}"
    );
}

#[test]
fn swapped_append_destinations_still_export_exact_coverage() {
    let routing = "if (index % 2 == 0) { append_rows(&mut b, move row); }\n\
                   else { append_rows(&mut a, move row); }";
    let source = partition_source(routing, recombine_main());
    let checked = check_ok("coverage_loop_swapped.lang", &source);
    let report = analyze("coverage_loop_swapped.lang", &source);
    let names = body_ids_by_name(&checked.program);
    let exits = exit_masks(&report, names["partition_rows"]);
    assert!(!exits.is_empty());
    assert!(
        exits.iter().all(|mask| mask.len() == 2),
        "permuted appends must still normalize to A and B: {exits:?}"
    );
    assert!(mask_has_len(
        &body_cover_masks(&report, main_body(&report)),
        2
    ));
}

#[test]
fn released_nonempty_residual_invalidates_exact_recombination() {
    let source = "fn main() -> void {\n\
         let @m = matrix_from_values(5, 1, [1, 2, 3, 4, 5]);\n\
         let @v = matrix_rows(&mut m);\n\
         let (@a, rest) = split_rows(move v, 0);\n\
         let (@b, @remaining) = split_rows(move rest, 0);\n\
         while (true) {\n\
             match (take_row(&mut remaining)) {\n\
                 Option::Some(row) => {\n\
                     append_rows(&mut a, move row);\n\
                     break;\n\
                 },\n\
                 Option::None => { break; },\n\
             }\n\
         }\n\
         // Exhaustion was never reached, so the released residual may still\n\
         // hold rows that the returned A/B pair does not cover.\n\
         drop remaining;\n\
         let @whole = recombine_rows(move a, move b);\n\
         drop whole;\n\
         drop m;\n\
     }\n";
    let diagnostics = check_rejected("coverage_loop_released_residual.lang", source);
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("RecombineRows")),
        "a released nonempty residual must invalidate exact recombine: {diagnostics:?}"
    );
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
fn coverage_loop_masks_contexts_and_limits_are_deterministic() {
    let routing = "if (index % 2 == 0) { append_rows(&mut a, move row); }\n\
                   else { append_rows(&mut b, move row); }";
    let source = partition_source(routing, recombine_main());
    let first = analyze("coverage_loop_det_a.lang", &source);
    let second = analyze("coverage_loop_det_b.lang", &source);
    assert_eq!(cover_facts(&first), cover_facts(&second));
    assert_eq!(
        first.analysis.contexts.len(),
        second.analysis.contexts.len()
    );
    assert_eq!(
        first.analysis.processed_items,
        second.analysis.processed_items
    );
}
