//! Interprocedural coverage-mask and source-association transport (D10).
//!
//! These regressions pin the boundary behaviour of the fixed group-role
//! vocabulary:
//!
//! - argument packages import `Covers`/`BelongsTo`/`SameSource`/`Separate`
//!   facts into the callee with the caller roles translated to callee roles;
//! - a callee return projects only the groups that are actually returned back
//!   onto the caller destination, preserving unrelated caller coverage and
//!   outstanding loans;
//! - recombination uses the transported exact mask rather than the older
//!   coarse same-port fallback.
//!
//! Exact layout, adjacency, and per-element membership remain runtime
//! obligations; only the finite prepared group-role vocabulary is tracked.

use std::collections::{BTreeMap, BTreeSet};

use some_lang::analysis::{
    apply_exit, AbstractState, AnalysisLimits, BaseState, CallMapping, ContextKey, ContextShape,
    ContextTable, GroupMask, GroupRoleId, MustFact, PartitionKey, PreparedBodyShape,
};
use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};
use some_lang::driver::{
    analyze_main, check_main, compile_mir_test_source, execute_checked, AnalysisReport, CheckedProgram,
    CompiledProgram,
};
use some_lang::ids::{BodyId, DomainPortId, ProgramPoint, SignatureId, SlotId, TypeId};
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

fn body_ids_by_name(program: &CompiledProgram) -> BTreeMap<String, BodyId> {
    let mut names = BTreeMap::new();
    for (definition, name) in &program.def_name {
        if let Some(body) = program.body_of.get(definition) {
            names.insert(name.clone(), *body);
        }
    }
    names
}

fn body_cover_masks(report: &AnalysisReport, body: BodyId) -> BTreeSet<GroupMask> {
    cover_facts(report)
        .into_iter()
        .filter(|fact| fact.body == body)
        .map(|fact| fact.mask)
        .collect()
}

fn covers_with_len(report: &AnalysisReport, body: BodyId, len: usize) -> bool {
    body_cover_masks(report, body)
        .iter()
        .any(|mask| mask.len() == len)
}

const COMBINE: &str = "fn combine(@a: RowView<i64>, @b: RowView<i64>) -> RowView<i64> {\n\
     recombine_rows(move a, move b)\n\
 }\n";

/// A callee that splits one source into two exactly covering groups and returns
/// both. The caller recombines them; exact A,B coverage is accepted.
#[test]
fn callee_split_return_recombines_with_exact_coverage() {
    let source = "fn split_two(@source: &mut Matrix<i64>) -> (RowView<i64>, RowView<i64>) {\n\
         let (@a, @b) = split_rows(matrix_rows(move source), 2);\n\
         (move a, move b)\n\
     }\n\
     fn main() -> void {\n\
         let @m = matrix_from_values(4, 1, [1, 2, 3, 4]);\n\
         let (@a, @b) = split_two(&mut m);\n\
         let @whole = recombine_rows(move a, move b);\n\
         drop whole;\n\
         drop m;\n\
     }\n";
    let checked = check_ok("coverage_boundary_exact.lang", source);
    let report = analyze("coverage_boundary_exact.lang", source);
    let main = main_body(&report);
    assert!(
        covers_with_len(&report, main, 2),
        "expected a two-role exact caller mask, saw {:?}",
        body_cover_masks(&report, main)
    );
    // The returned groups are associated with one source instance, so both the
    // caller and the callee bodies record exact two-role masks.
    let names = body_ids_by_name(&checked.program);
    let callee = names["split_two"];
    assert!(
        covers_with_len(&report, callee, 2),
        "expected the callee to return a two-role mask, saw {:?}",
        body_cover_masks(&report, callee)
    );
}

/// A callee returns three groups; recombining only two leaves the third group
/// unaccounted for, so the exact mask rejects the caller recombination.
#[test]
fn missing_group_after_return_is_rejected() {
    let source =
        "fn three(@source: &mut Matrix<i64>) -> (RowView<i64>, RowView<i64>, RowView<i64>) {\n\
         let (@a, rest) = split_rows(matrix_rows(move source), 0);\n\
         let (@b, @remaining) = split_rows(move rest, 0);\n\
         (move a, move b, move remaining)\n\
     }\n\
     fn main() -> void {\n\
         let @m = matrix_from_values(4, 1, [1, 2, 3, 4]);\n\
         let (@a, @b, @remaining) = three(&mut m);\n\
         let @whole = recombine_rows(move a, move b);\n\
         drop whole;\n\
         drop remaining;\n\
         drop m;\n\
     }\n";
    check_rejected("coverage_boundary_missing.lang", source);
}

/// A callee releases a nonempty residual group before returning. The callee
/// leaves a covered role behind that it does not return, so the caller keeps its
/// original coverage requirement and cannot recombine the returned pair.
#[test]
fn incomplete_coverage_after_return_is_rejected() {
    let source = "fn partial(@source: &mut Matrix<i64>) -> (RowView<i64>, RowView<i64>) {\n\
         let (@a, rest) = split_rows(matrix_rows(move source), 0);\n\
         let (@b, @remaining) = split_rows(move rest, 0);\n\
         drop remaining;\n\
         (move a, move b)\n\
     }\n\
     fn main() -> void {\n\
         let @m = matrix_from_values(4, 1, [1, 2, 3, 4]);\n\
         let (@a, @b) = partial(&mut m);\n\
         let @whole = recombine_rows(move a, move b);\n\
         drop whole;\n\
         drop m;\n\
     }\n";
    check_rejected("coverage_boundary_incomplete.lang", source);
}

/// Two views of two distinct source instances that share one allocation site are
/// rejected even though they arrive through helper calls and share a port.
#[test]
fn wrong_source_instance_after_return_is_rejected() {
    let source = "fn make(seed: i64) -> Matrix<i64> {\n\
         matrix_from_values(1, 1, [seed])\n\
     }\n\
     fn views(@left: Matrix<i64>, @right: Matrix<i64>) -> (RowView<i64>, RowView<i64>) {\n\
         let @a = matrix_rows(&mut left);\n\
         let @b = matrix_rows(&mut right);\n\
         (move a, move b)\n\
     }\n\
     fn main() -> void {\n\
         let @left = make(1);\n\
         let @right = make(2);\n\
         let (@a, @b) = views(move left, move right);\n\
         let @whole = recombine_rows(move a, move b);\n\
         drop whole;\n\
     }\n";
    check_rejected("coverage_boundary_wrong_instance.lang", source);
}

/// A by-value view argument package imports its `Covers` mask into the callee in
/// the callee's own group-role vocabulary.
#[test]
fn argument_coverage_masks_are_imported() {
    let source = format!(
        "{COMBINE}\
         fn main() -> void {{\n\
             let @m = matrix_from_values(4, 1, [1, 2, 3, 4]);\n\
             let (@a, @b) = split_rows(matrix_rows(&mut m), 2);\n\
             let @whole = combine(move a, move b);\n\
             abort();\n\
         }}\n"
    );
    let program = compile("coverage_boundary_import.lang", &source);
    let report = analyze_main(&program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a complete analysis, {diagnostics:?}"));
    let names = body_ids_by_name(&program);
    let callee = names["combine"];
    let contexts: Vec<_> = report
        .analysis
        .contexts
        .iter()
        .filter(|(_, context)| context.key().body == callee)
        .map(|(_, context)| context)
        .collect();
    assert!(!contexts.is_empty(), "combine must be analyzed");
    let mut saw_two_role_mask = false;
    for context in contexts {
        for (_, base) in context.key().entry.iter() {
            let Some(must) = base.must() else {
                continue;
            };
            for fact in must {
                if let MustFact::Covers(_, mask) = fact {
                    if mask.len() == 2 {
                        saw_two_role_mask = true;
                    }
                }
            }
        }
    }
    assert!(
        saw_two_role_mask,
        "combine entry must import the two-role argument coverage mask"
    );
}

/// An outstanding element loan on one group blocks a callee recombination that
/// would otherwise consume the group pair.
#[test]
fn outstanding_group_loan_prevents_recombination() {
    let source = format!(
        "{COMBINE}\
         fn main() -> void {{\n\
             let @m = matrix_from_values(2, 2, [1, 2, 3, 4]);\n\
             let (@a, @b) = split_rows(matrix_rows(&mut m), 1);\n\
             let cell = element_mut(&mut a, 0, 0);\n\
             let @whole = combine(move a, move b);\n\
             abort();\n\
         }}\n"
    );
    check_rejected("coverage_boundary_external_loan.lang", &source);
}

/// A function named `partition_rows` that splits at an exact boundary returns
/// exact A,B coverage to its caller, and the caller can recombine the result.
#[test]
fn partition_rows_returns_exact_ab_coverage() {
    let source = "fn partition_rows(@source: &mut Matrix<i64>) -> (RowView<i64>, RowView<i64>) {\n\
         let (@a, @b) = split_rows(matrix_rows(move source), 2);\n\
         (move a, move b)\n\
     }\n\
     fn main() -> void {\n\
         let @m = matrix_from_values(4, 2, [1, 2, 3, 4, 5, 6, 7, 8]);\n\
         let (@a, @b) = partition_rows(&mut m);\n\
         let @whole = recombine_rows(move a, move b);\n\
         drop whole;\n\
         drop m;\n\
     }\n";
    let checked = check_ok("coverage_boundary_partition.lang", source);
    let report = analyze("coverage_boundary_partition.lang", source);
    let main = main_body(&report);
    assert!(
        covers_with_len(&report, main, 2),
        "partition_rows must return exact A,B coverage"
    );
    let names = body_ids_by_name(&checked.program);
    assert!(
        covers_with_len(&report, names["partition_rows"], 2),
        "partition_rows itself must carry the exact two-role mask"
    );
}

/// `row_pipeline` still checks, runs, and produces byte-identical output.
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

/// Coverage masks and context identities are deterministic across analyses.
#[test]
fn coverage_masks_and_contexts_are_deterministic() {
    let source = "fn partition_rows(@source: &mut Matrix<i64>) -> (RowView<i64>, RowView<i64>) {\n\
         let (@a, @b) = split_rows(matrix_rows(move source), 2);\n\
         (move a, move b)\n\
     }\n\
     fn main() -> void {\n\
         let @m = matrix_from_values(4, 1, [1, 2, 3, 4]);\n\
         let (@a, @b) = partition_rows(&mut m);\n\
         let @whole = recombine_rows(move a, move b);\n\
         drop whole;\n\
         drop m;\n\
     }\n";
    let first = analyze("coverage_boundary_det_a.lang", source);
    let second = analyze("coverage_boundary_det_b.lang", source);
    assert_eq!(cover_facts(&first), cover_facts(&second));
    assert_eq!(
        first.analysis.contexts.len(),
        second.analysis.contexts.len()
    );
    let first_names = {
        let program = compile("coverage_boundary_det_a.lang", source);
        body_ids_by_name(&program)
    };
    let first_partition = first_names["partition_rows"];
    assert!(covers_with_len(&first, first_partition, 2));
    assert!(covers_with_len(&second, first_partition, 2));
}

fn empty_state() -> AbstractState {
    AbstractState::single(
        PartitionKey::empty(),
        BaseState::reachable(BTreeSet::new(), BTreeSet::new()),
    )
}

fn covers_state(port: DomainPortId, mask: GroupMask) -> AbstractState {
    let mut must = BTreeSet::new();
    must.insert(MustFact::covers(port, mask));
    AbstractState::single(
        PartitionKey::empty(),
        BaseState::reachable(BTreeSet::new(), must),
    )
}

fn fold_callee(return_slot: SlotId, fields: [SlotId; 2]) -> PreparedBodyShape {
    let shape = ContextShape::builder()
        .env_field_slots(return_slot, fields.iter().copied())
        .group_role(fields[0], GroupRoleId::from_u32(1))
        .group_role(fields[1], GroupRoleId::from_u32(2))
        .build();
    PreparedBodyShape {
        body: BodyId::from_u32(0),
        shape,
        parameter_slots: Vec::new(),
        parameter_modes: Vec::new(),
        return_slot,
        return_storage: Vec::new(),
        writable_slots: BTreeSet::new(),
        generic_params: Vec::new(),
        signature: SignatureId::from_u32(0),
        local_types: BTreeMap::from([(return_slot, TypeId::from_u32(0))]),
        local_slots: BTreeMap::new(),
        borrow_origins: BTreeMap::new(),
    }
}

/// A many-to-one fold maps several callee return roles onto one caller family
/// role (and the reverse one-to-many expansion) without duplicating mask bits.
#[test]
fn many_to_one_family_fold_deduplicates_returned_mask() {
    let port = DomainPortId::from_u32(7);
    let return_slot = SlotId::from_u32(10);
    let f1 = SlotId::from_u32(11);
    let f2 = SlotId::from_u32(12);
    let destination = SlotId::from_u32(30);
    let callee = fold_callee(return_slot, [f1, f2]);
    let caller_shape = ContextShape::builder()
        .group_role(destination, GroupRoleId::from_u32(7))
        .build();

    let callee_exit = covers_state(
        port,
        GroupMask::from_indices([1, 2]).expect("callee roles fit the mask"),
    );
    let caller_suspended = covers_state(
        port,
        GroupMask::from_indices([4]).expect("caller role fits the mask"),
    );
    let mut mapping = CallMapping {
        callee_return_slot: return_slot,
        caller_destination_slot: destination,
        ..CallMapping::default()
    };
    // Both returned callee groups fold onto one caller family role.
    mapping.return_group_relations = vec![
        (GroupRoleId::from_u32(1), GroupRoleId::from_u32(7)),
        (GroupRoleId::from_u32(2), GroupRoleId::from_u32(7)),
    ];
    mapping
        .imported_cover_roles
        .insert(port, BTreeSet::from([4]));

    let first = apply_exit(
        &callee_exit,
        &callee,
        &mapping,
        &caller_suspended,
        &caller_shape,
    );
    let first_mask = first
        .iter()
        .find_map(|(_, base)| match base.must() {
            Some(must) => must.iter().find_map(|fact| match fact {
                MustFact::Covers(candidate, mask) if *candidate == port => Some(*mask),
                _ => None,
            }),
            None => None,
        })
        .expect("folded caller coverage");
    assert_eq!(
        first_mask,
        GroupMask::from_indices([7]).expect("one folded role"),
        "fold must collapse to one caller role"
    );
    assert_eq!(first_mask.len(), 1, "duplicate roles must not accumulate");

    // One-to-many expansion: one callee family role becomes two caller groups.
    let mut expansion = mapping.clone();
    expansion.return_group_relations = vec![
        (GroupRoleId::from_u32(1), GroupRoleId::from_u32(7)),
        (GroupRoleId::from_u32(1), GroupRoleId::from_u32(8)),
    ];
    let second = apply_exit(
        &callee_exit,
        &callee,
        &expansion,
        &caller_suspended,
        &caller_shape,
    );
    let second_mask = second
        .iter()
        .find_map(|(_, base)| match base.must() {
            Some(must) => must.iter().find_map(|fact| match fact {
                MustFact::Covers(candidate, mask) if *candidate == port => Some(*mask),
                _ => None,
            }),
            None => None,
        })
        .expect("expanded caller coverage");
    assert_eq!(
        second_mask,
        GroupMask::from_indices([7, 8]).expect("two expanded roles")
    );

    // Re-running the fold is deterministic.
    let repeat = apply_exit(
        &callee_exit,
        &callee,
        &mapping,
        &caller_suspended,
        &caller_shape,
    );
    assert_eq!(first, repeat);
}

/// Alpha-equivalent context entries with the same mask reuse one context while a
/// different mask interns a distinct context.
#[test]
fn context_keys_reuse_equal_masks_and_separate_different_masks() {
    let port = DomainPortId::from_u32(3);
    let body = BodyId::from_u32(0);
    let mut table = ContextTable::new();

    let mask = GroupMask::from_indices([1, 2]).expect("mask");
    let entry = covers_state(port, mask);
    let (first, first_new) = table
        .intern(ContextKey::new(body, Vec::new(), entry.clone()))
        .expect("intern");
    let (second, second_new) = table
        .intern(ContextKey::new(body, Vec::new(), entry))
        .expect("intern equal entry");
    assert_eq!(first, second);
    assert!(first_new);
    assert!(!second_new);

    let different = covers_state(
        port,
        GroupMask::from_indices([1, 3]).expect("different mask"),
    );
    let (third, third_new) = table
        .intern(ContextKey::new(body, Vec::new(), different))
        .expect("intern different mask");
    assert_ne!(first, third);
    assert!(third_new);

    let empty_entry = empty_state();
    let (fourth, _) = table
        .intern(ContextKey::new(body, Vec::new(), empty_entry))
        .expect("intern empty");
    assert_ne!(first, fourth);
    assert_eq!(table.len(), 3);
}
