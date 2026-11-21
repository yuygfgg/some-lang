use std::collections::BTreeSet;

use some_lang::analysis::{AbstractState, AnalysisLimits, BaseState, MustFact, ObservationLabel};
use some_lang::driver::{build_runtime_program, check_main, compile_mir_test_source, CheckedProgram};
use some_lang::ids::BodyId;
use some_lang::runtime::{ExecutionLimits, Machine};
use some_lang::validation::{check_observation, observe, MismatchKind};

fn checked(name: &str, text: &str) -> CheckedProgram {
    let program = compile_mir_test_source(name, text)
        .unwrap_or_else(|diagnostics| panic!("expected a compiled program, got {diagnostics:?}"));
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a checked program, got {diagnostics:?}"))
}

fn root_body(checked: &CheckedProgram) -> BodyId {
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
fn suspended_generator_frame_children_are_projected() {
    let checked = checked(
        "generator_children.lang",
        "gen counter(n: i64) -> i64 {\n\
             let @i: i64 = 0;\n\
             while (i < n) { yield i; i += 1; }\n\
         }\n\
         fn main() -> void {\n\
             let @g = counter(2);\n\
             let a = next(&mut g);\n\
             drop a;\n\
             let b = next(&mut g);\n\
             drop b;\n\
             drop g;\n\
         }\n",
    );
    let body_id = root_body(&checked);
    let runtime = build_runtime_program(&checked.program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let prepared = &checked.report.bodies_prepared;
    let mut first = true;
    let mut suspended_points = 0_usize;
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
        for (key, _) in state.iter() {
            if observation.labels.len() != key.len() {
                failures.push(format!(
                    "point {point:?}: concrete label width {} != prepared key width {}",
                    observation.labels.len(),
                    key.len()
                ));
            }
        }
        if !observation
            .labels
            .iter()
            .any(|label| matches!(label, ObservationLabel::FrameState(_)))
        {
            return;
        }
        suspended_points += 1;
        let report = check_observation(&observation, state);
        if report
            .mismatches
            .iter()
            .any(|mismatch| matches!(mismatch.kind, MismatchKind::PartitionMissing { .. }))
        {
            failures.push(format!(
                "point {point:?}: suspended generator partition was missing: {:?}",
                report.mismatches
            ));
        } else if !report.is_ok() {
            failures.push(format!("point {point:?}: {:?}", report.mismatches));
        }
    });

    assert!(
        suspended_points > 0,
        "no suspended generator boundary was checked"
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn field_move_still_refutes_injected_whole_slot_ownership() {
    let checked = checked(
        "field_move.lang",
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
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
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
            if observation.must.contains(&MustFact::full(parent))
                || observation.must.contains(&MustFact::owns(parent))
            {
                failures.push(format!(
                    "partially moved aggregate still projects whole-slot ownership for {parent}"
                ));
            }
            let mut must = BTreeSet::new();
            must.insert(MustFact::full(parent));
            must.insert(MustFact::owns(parent));
            let injected = AbstractState::single(
                some_lang::analysis::PartitionKey::empty(),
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
