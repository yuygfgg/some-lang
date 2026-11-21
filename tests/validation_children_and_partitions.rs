//! Confirmed validation regressions for the second audit pass.

use std::collections::BTreeSet;

use some_lang::analysis::shape::FieldStep;
use some_lang::analysis::{
    AbstractState, AnalysisLimits, BaseState, MayFact, MustFact, PartitionKey,
};
use some_lang::driver::{build_runtime_program, check_main, compile_mir_test_source, CheckedProgram};
use some_lang::runtime::{ExecutionLimits, Machine, RuntimeProgram};
use some_lang::validation::{
    check_observation, observe, MismatchKind, ObservationConfig, RoleInterpretation,
};

fn checked(name: &str, text: &str) -> CheckedProgram {
    let program = compile_mir_test_source(name, text)
        .unwrap_or_else(|diagnostics| panic!("expected a compiled program, got {diagnostics:?}"));
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a checked program, got {diagnostics:?}"))
}

fn runtime_machine(runtime: &RuntimeProgram) -> Machine<'_> {
    Machine::new(runtime, ExecutionLimits::unlimited())
}

fn root_body(checked: &CheckedProgram) -> some_lang::ids::BodyId {
    checked
        .report
        .analysis
        .contexts
        .get(checked.report.root)
        .expect("root context")
        .key()
        .body
}

#[test]
fn partially_moved_aggregate_is_not_full_or_owned() {
    let checked = checked(
        "partial_move.lang",
        "struct Pair { left: i64; right: i64; }\n\
         fn main() -> void {\n\
             let @p = Pair { left: 1, right: 2 };\n\
             let x = move p.left;\n\
             drop x;\n\
             drop p;\n\
         }\n",
    );
    let body_id = root_body(&checked);
    let runtime = build_runtime_program(&checked.program);
    let mut machine = runtime_machine(&runtime);
    let prepared = &checked.report.bodies_prepared;
    let body = prepared.get(body_id).expect("prepared root body");
    let mut first = true;
    let mut saw_vacant = false;
    let mut failures = Vec::new();

    machine.execute_with_boundary(body_id, |machine| {
        let Some(activation) = machine.activations().last() else {
            return;
        };
        if activation.body != body_id {
            return;
        }
        if first {
            first = false;
            return;
        }
        let observation = observe(machine, prepared);
        for field_slot in body.shape.field_paths().keys() {
            if !observation
                .must
                .contains(&MustFact::field_vacant(*field_slot))
            {
                continue;
            }
            let Some(path) = body.shape.field_path(*field_slot) else {
                continue;
            };
            let parent = path.base;
            saw_vacant = true;
            if observation.must.contains(&MustFact::full(parent)) {
                failures.push(format!(
                    "partially moved aggregate still projects Full({parent})"
                ));
            }
            if observation.must.contains(&MustFact::owns(parent)) {
                failures.push(format!(
                    "partially moved aggregate still projects Owns({parent})"
                ));
            }
            let mut must = BTreeSet::new();
            must.insert(MustFact::full(parent));
            let injected = AbstractState::single(
                PartitionKey::empty(),
                BaseState::reachable(BTreeSet::new(), must),
            );
            let report = check_observation(&observation, &injected);
            if !report.mismatches.iter().any(|mismatch| {
                matches!(
                    &mismatch.kind,
                    MismatchKind::MustNotSupported {
                        fact: MustFact::Full(candidate)
                    } if *candidate == parent
                )
            }) {
                failures.push(format!(
                    "injected abstract Full({parent}) was not refuted after a field move"
                ));
            }
        }
    });

    assert!(
        saw_vacant,
        "no field was observed vacant after a partial move"
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

fn check_loan_targets(
    name: &str,
    source: &str,
    expected_step: FieldStep,
    saw_target: &mut bool,
    failures: &mut Vec<String>,
) {
    let checked = checked(name, source);
    let body_id = root_body(&checked);
    let runtime = build_runtime_program(&checked.program);
    let mut machine = runtime_machine(&runtime);
    let prepared = &checked.report.bodies_prepared;
    let body = prepared.get(body_id).expect("prepared root body");
    let mut first = true;

    machine.execute_with_boundary(body_id, |machine| {
        let Some(activation) = machine.activations().last() else {
            return;
        };
        if activation.body != body_id {
            return;
        }
        if first {
            first = false;
            return;
        }
        let point = activation.point;
        let Some(state) = checked
            .report
            .analysis
            .contexts
            .get(checked.report.root)
            .and_then(|context| context.nodes.get(&point))
        else {
            return;
        };
        let interpretation = RoleInterpretation::from_machine(machine, prepared);
        let observation = observe(machine, prepared);
        for loan in observation.loans.values().filter(|loan| loan.live) {
            let Some(role) = loan.role else {
                continue;
            };
            for target in &loan.targets {
                let expected = body.shape.field_paths().keys().copied().find(|slot| {
                    body.shape
                        .field_path(*slot)
                        .is_some_and(|path| path.steps.last() == Some(&expected_step))
                        && interpretation.field_cell(*slot) == Some(*target)
                });
                let Some(expected) = expected else {
                    continue;
                };
                *saw_target = true;
                if !loan.target_slots.contains(&expected) {
                    failures.push(format!(
                        "{name}: loan {role} target cell {target} resolved to {:?}, expected field slot {expected}",
                        loan.target_slots
                    ));
                }
                let abstract_targets = state.iter().any(|(_, base)| match base {
                    BaseState::Reachable { may, .. } => may
                        .contains(&MayFact::targets(role, expected)),
                    BaseState::Unreachable => false,
                });
                if !abstract_targets {
                    failures.push(format!(
                        "{name}: abstract state has no Targets({role}, {expected}) for the field target"
                    ));
                }
                if !observation.may.contains(&MayFact::targets(role, expected)) {
                    failures.push(format!(
                        "{name}: observation did not emit Targets({role}, {expected})"
                    ));
                }
            }
        }
    });
}

#[test]
fn field_and_element_loans_target_prepared_child_slots() {
    let mut saw_field = false;
    let mut saw_element = false;
    let mut failures = Vec::new();

    check_loan_targets(
        "field_loan.lang",
        "struct Pair { left: i64; right: i64; }\n\
         fn main() -> void {\n\
             let @p = Pair { left: 1, right: 2 };\n\
             let r = &p.left;\n\
             let y = p.right;\n\
             drop r; drop y; drop p;\n\
         }\n",
        FieldStep::Field(some_lang::ids::FieldId::from_u32(3)),
        &mut saw_field,
        &mut failures,
    );
    check_loan_targets(
        "element_loan.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1,2,3];\n\
             let r = &a[1];\n\
             let y = a[0];\n\
             drop r; drop y; drop a;\n\
         }\n",
        FieldStep::Element(1),
        &mut saw_element,
        &mut failures,
    );

    assert!(saw_field, "no field loan target was reached");
    assert!(saw_element, "no element loan target was reached");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn generator_frames_select_reachable_prepared_partitions() {
    let checked = checked(
        "generator_labels.lang",
        "gen counter(n: i64) -> i64 {\n\
             let @i: i64 = 0;\n\
             while (i < n) { yield i; i += 1; }\n\
         }\n\
         fn main() -> void {\n\
             let @g = counter(2);\n\
             let a = next(&mut g);\n\
             drop a;\n\
             drop g;\n\
         }\n",
    );
    let body_id = root_body(&checked);
    let runtime = build_runtime_program(&checked.program);
    let mut machine = runtime_machine(&runtime);
    let prepared = &checked.report.bodies_prepared;
    let mut first = true;
    let mut checked_points = 0_usize;
    let mut saw_frame_label = false;
    let mut failures = Vec::new();

    machine.execute_with_boundary(body_id, |machine| {
        let Some(activation) = machine.activations().last() else {
            return;
        };
        if activation.body != body_id {
            return;
        }
        if first {
            first = false;
            return;
        }
        let point = activation.point;
        let Some(state) = checked
            .report
            .analysis
            .contexts
            .get(checked.report.root)
            .and_then(|context| context.nodes.get(&point))
        else {
            return;
        };
        let observation = observe(machine, prepared);
        for key in state.iter().map(|(key, _)| key) {
            if observation.labels.len() != key.len() {
                failures.push(format!(
                    "point {point:?}: concrete label width {} != prepared key width {}",
                    observation.labels.len(),
                    key.len()
                ));
            }
        }
        if observation
            .labels
            .iter()
            .any(|label| matches!(label, some_lang::analysis::ObservationLabel::FrameState(_)))
        {
            saw_frame_label = true;
        }
        let report = check_observation(&observation, state);
        if report
            .mismatches
            .iter()
            .any(|mismatch| matches!(mismatch.kind, MismatchKind::PartitionMissing { .. }))
        {
            failures.push(format!(
                "point {point:?}: generator partition was missing: {:?}",
                report.mismatches
            ));
        }
        checked_points += 1;
    });

    assert!(checked_points > 0, "no generator boundary was checked");
    assert!(
        saw_frame_label,
        "no generator frame state label was projected"
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn default_configuration_accepts_a_dropped_binding() {
    assert_eq!(
        ObservationConfig::default(),
        ObservationConfig::conservative()
    );
    assert_ne!(ObservationConfig::default(), ObservationConfig::full());

    let checked = checked(
        "default_config.lang",
        "fn main() -> void { let @x: i64 = 1; drop x; }\n",
    );
    let body_id = root_body(&checked);
    let runtime = build_runtime_program(&checked.program);
    let mut machine = runtime_machine(&runtime);
    let prepared = &checked.report.bodies_prepared;
    let mut first = true;
    let mut checked_points = 0_usize;
    let mut failures = Vec::new();

    machine.execute_with_boundary(body_id, |machine| {
        let Some(activation) = machine.activations().last() else {
            return;
        };
        if activation.body != body_id {
            return;
        }
        if first {
            first = false;
            return;
        }
        let Some(state) = checked
            .report
            .analysis
            .contexts
            .get(checked.report.root)
            .and_then(|context| context.nodes.get(&activation.point))
        else {
            return;
        };
        let observation = observe(machine, prepared);
        let report = check_observation(&observation, state);
        checked_points += 1;
        if !report.is_ok() {
            failures.push(format!("{:?}: {:?}", activation.point, report.mismatches));
        }
    });

    assert!(checked_points > 0, "no MIR boundary was checked");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
