//! Focused validation regressions for confirmed observation defects.

#[path = "support/program.rs"]
pub mod program;

use std::collections::{BTreeMap, BTreeSet};

use program::checked;
use some_lang::analysis::{
    AbstractState, BaseState, CardinalityClass, InitAlternative, MayFact, MustFact,
};
use some_lang::driver::build_runtime_program;
use some_lang::ids::{BodyId, CellId, LocalId, ProgramPoint};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine, RuntimeValue};
use some_lang::types::RefMode;
use some_lang::validation::{
    check_observation, observe, observe_with, ObservationConfig, RoleInterpretation,
};

fn runtime_machine(runtime: &some_lang::runtime::RuntimeProgram) -> Machine<'_> {
    Machine::new(runtime, ExecutionLimits::unlimited())
}

fn valid_cells(activation: &some_lang::runtime::Activation) -> impl Iterator<Item = CellId> + '_ {
    activation
        .locals
        .iter()
        .copied()
        .filter(|cell| *cell != CellId::from_u64(u64::MAX))
}

#[test]
fn a_recursive_argument_can_select_a_local_or_an_inherited_reference() {
    for call in [
        "let arg = if (n % 2 == 0) { &local } else { x }; let rest = visit(arg, n - 1);",
        "let rest = visit(if (n % 2 == 0) { &local } else { x }, n - 1);",
    ] {
        let source = format!(
            r#"
fn visit(x: &i64, n: usize) -> i64 {{
    if (n == 0) {{ return 0; }}
    let local = *x + 1;
    {call}
    *x + rest
}}
fn main() -> void {{ let x = 1; if (visit(&x, 4) != 8) {{ abort(); }} }}
"#
        );
        let checked = checked("recursive_choice.lang", &source);
        let report = &checked.report;
        let visit = program::body_id(&checked.program, "visit");
        let runtime = build_runtime_program(&checked.program);
        let mut machine = runtime_machine(&runtime);
        let mut holders = BTreeSet::new();
        let entry = ProgramPoint::new(runtime.body(visit).unwrap().entry, 0);
        let result =
            machine.execute_with_boundary(program::body_id(&checked.program, "main"), |machine| {
                let frame = machine.activations().last().unwrap();
                if frame.body != visit || frame.point != entry {
                    return;
                }
                let roles = RoleInterpretation::from_machine(machine, &report.bodies_prepared);
                let arg = frame.locals[0];
                let RuntimeValue::Reference(reference) = machine.storage().value(arg).unwrap()
                else {
                    panic!("expected a reference");
                };
                let holder = roles.cell_slot(arg).unwrap();
                let target = roles.cell_slot(reference.target.cell).unwrap();
                let loan = roles.loan_role(reference.loans[0]).unwrap();
                holders.insert(holder);
                assert!(report.analysis.contexts.iter().any(|(_, ctx)| {
                    ctx.key().body == visit
                        && ctx.key().entry.iter().any(|(_, base)| {
                            base.may().is_some_and(|may| {
                                may.contains(&MayFact::held_by(loan, holder))
                                    && may.contains(&MayFact::targets(loan, target))
                            })
                        })
                }));
            });
        assert!(
            matches!(result, ExecutionOutcome::Returned { .. }),
            "{result:?}"
        );
        assert_eq!(holders.len(), 2);
    }
}

#[test]
fn a_returned_loan_keeps_the_role_of_its_recursive_activation() {
    let source = r#"
fn visit(x: &mut i64, n: usize) -> &mut i64 {
    if (n > 0) {
        let @local = *x + 1;
        let returned = visit(&mut local, n - 1);
        *returned += 1;
    }
    &mut *x
}
fn main() -> void { let @x = 0; let answer = visit(&mut x, 4); }
"#;
    let checked = checked("recursive_loan.lang", source);
    let report = &checked.report;
    let visit = program::body_id(&checked.program, "visit");
    let runtime = build_runtime_program(&checked.program);
    let mut machine = runtime_machine(&runtime);
    let mut returned = 0;
    let result =
        machine.execute_with_boundary(program::body_id(&checked.program, "main"), |machine| {
            let frames = machine.activations();
            let frame = frames.last().unwrap();
            if frame.body != visit {
                return;
            }
            let mut context = report.root;
            for pair in frames.windows(2) {
                context = report
                    .analysis
                    .waiters
                    .iter()
                    .find_map(|(_, w)| {
                        (w.caller == context && w.call_point == pair[0].point).then_some(w.callee)
                    })
                    .unwrap();
            }
            let state = report
                .analysis
                .contexts
                .get(context)
                .unwrap()
                .nodes
                .get(&frame.point)
                .unwrap();
            let roles = RoleInterpretation::from_machine(machine, &report.bodies_prepared);
            for &cell in &frame.locals {
                let Ok(RuntimeValue::Reference(r)) = machine.storage().value(cell) else {
                    continue;
                };
                if !frame.locals.contains(&r.target.cell) {
                    continue;
                }
                // The returned reference targets this frame's local. Its creating
                // frame has gone, so the current borrow site has a different role.
                let holder = roles.cell_slot(cell).unwrap();
                let target = roles.cell_slot(r.target.cell).unwrap();
                let loan = roles.loan_role(r.loans[0]).unwrap();
                assert!(state.iter().any(|(_, base)| base
                    .may()
                    .is_some_and(|may| may.contains(&MayFact::held_by(loan, holder))
                        && may.contains(&MayFact::targets(loan, target)))));
                if !machine.loans().get(r.loans[0]).unwrap().parents.is_empty() {
                    returned += 1;
                }
            }
        });
    assert!(matches!(result, ExecutionOutcome::Returned { .. }));
    assert!(returned >= 4);
}

#[test]
fn recursive_activation_does_not_project_the_outer_frame() {
    let checked = checked(
        "rec.lang",
        "fn rec(n: i64) -> i64 {\n\
             let @x: i64 = n;\n\
             if (n == 0) {\n\
                 let y: i64 = move x;\n\
                 return y;\n\
             }\n\
             let z: i64 = rec(n - 1);\n\
             x + z\n\
         }\n\
         fn main() -> void { print_i64(rec(1)); }\n",
    );
    let root = checked.report.root;
    let root_body = checked
        .report
        .analysis
        .contexts
        .get(root)
        .expect("root context")
        .key()
        .body;
    let runtime = build_runtime_program(&checked.program);
    let mut machine = runtime_machine(&runtime);
    let prepared = &checked.report.bodies_prepared;
    let mut checked_vacancies = 0_usize;
    let mut failures = Vec::new();

    machine.execute_with_boundary(root_body, |machine| {
        let Some(activation) = machine.activations().last() else {
            return;
        };
        let Some(body) = prepared.get(activation.body) else {
            return;
        };
        let interpretation = RoleInterpretation::from_machine(machine, prepared);
        let observation = observe(machine, prepared);
        for (index, cell) in activation.locals.iter().enumerate() {
            if *cell == CellId::from_u64(u64::MAX) {
                continue;
            }
            let Some(entry) = machine.storage().cell(*cell) else {
                continue;
            };
            if !machine.storage().is_live(*cell) || entry.is_present() {
                continue;
            }
            let Ok(raw) = u32::try_from(index) else {
                continue;
            };
            let Some(slot) = body.shape.direct_local_slot(LocalId::from_u32(raw)) else {
                continue;
            };
            checked_vacancies += 1;
            if interpretation.slot_root(slot) != Some(*cell) {
                failures.push(format!(
                    "current vacant cell {cell} is not the root of slot {slot}: {:?}",
                    interpretation.slot_root(slot)
                ));
            }
            if observation.must.contains(&MustFact::full(slot)) {
                failures.push(format!(
                    "current vacant cell {cell} still projects Full({slot}) from an outer activation"
                ));
            }
            if !observation.must.contains(&MustFact::vacant(slot)) {
                failures.push(format!(
                    "current vacant cell {cell} does not project Vacant({slot})"
                ));
            }
        }
    });

    assert!(
        checked_vacancies > 0,
        "no vacant inner-frame cell was reached"
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn exclusive_loan_suspends_observed_capabilities() {
    let checked = checked(
        "read.lang",
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r = &mut x;\n\
             *r = 2;\n\
             drop r;\n\
             drop x;\n\
         }\n",
    );
    let root = checked.report.root;
    let root_body = checked
        .report
        .analysis
        .contexts
        .get(root)
        .expect("root context")
        .key()
        .body;
    let runtime = build_runtime_program(&checked.program);
    let mut machine = runtime_machine(&runtime);
    let prepared = &checked.report.bodies_prepared;
    let mut checked_loans = 0_usize;
    let mut failures = Vec::new();

    machine.execute_with_boundary(root_body, |machine| {
        let Some(activation) = machine.activations().last() else {
            return;
        };
        if activation.body != root_body {
            return;
        }
        let point = activation.point;
        let observation = observe(machine, prepared);
        for loan in observation.loans.values() {
            if !loan.live || loan.mode != RefMode::Exclusive {
                continue;
            }
            for slot in &loan.target_slots {
                checked_loans += 1;
                if observation.must.contains(&MustFact::can_read(*slot)) {
                    failures.push(format!(
                        "live exclusive loan still observes CanRead({slot}) at {point:?}"
                    ));
                }
                if observation.must.contains(&MustFact::can_write(*slot)) {
                    failures.push(format!(
                        "live exclusive loan still observes CanWrite({slot}) at {point:?}"
                    ));
                }
                let Some(state) = checked
                    .report
                    .analysis
                    .contexts
                    .get(root)
                    .and_then(|context| context.nodes.get(&point))
                else {
                    continue;
                };
                let mut wrong = AbstractState::new();
                for (key, base) in state.iter() {
                    if let BaseState::Reachable { may, must } = base {
                        let mut must = must.clone();
                        must.insert(MustFact::can_read(*slot));
                        wrong.insert(key.clone(), BaseState::reachable(may.clone(), must));
                    }
                }
                let report = check_observation(&observation, &wrong);
                if !report.mismatches.iter().any(|mismatch| {
                    matches!(
                        &mismatch.kind,
                        some_lang::validation::MismatchKind::MustNotSupported {
                            fact: MustFact::CanRead(candidate)
                        } if candidate == slot
                    )
                }) {
                    failures.push(format!(
                        "injected Must CanRead({slot}) was not rejected by the observation"
                    ));
                }
            }
        }
    });

    assert!(
        checked_loans > 0,
        "no live exclusive loan target was reached"
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn loans_in_distinct_bodies_use_their_own_roles() {
    let checked = checked(
        "twobodies.lang",
        "fn f() -> i64 {\n\
             let @x: i64 = 1;\n\
             let r = &x;\n\
             *r\n\
         }\n\
         fn g() -> i64 {\n\
             let @y: i64 = 2;\n\
             let r = &y;\n\
             *r\n\
         }\n\
         fn main() -> void { print_i64(f() + g()); }\n",
    );
    let mut bodies: BTreeMap<String, BodyId> = BTreeMap::new();
    for (definition, name) in &checked.program.def_name {
        if let Some(body) = checked.program.body_of.get(definition) {
            bodies.insert(name.clone(), *body);
        }
    }
    let f_body = *bodies.get("f").expect("f body");
    let g_body = *bodies.get("g").expect("g body");
    let root = checked.report.root;
    let root_body = checked
        .report
        .analysis
        .contexts
        .get(root)
        .expect("root context")
        .key()
        .body;
    let prepared = &checked.report.bodies_prepared;
    let f_role = prepared
        .get(f_body)
        .and_then(|body| body.shape.borrows().values().next())
        .map(|roles| roles.loan)
        .expect("f loan role");
    let g_role = prepared
        .get(g_body)
        .and_then(|body| body.shape.borrows().values().next())
        .map(|roles| roles.loan)
        .expect("g loan role");
    assert_ne!(f_role, g_role);

    let runtime = build_runtime_program(&checked.program);
    let mut machine = runtime_machine(&runtime);
    let mut checked_g_loans = 0_usize;
    let mut failures = Vec::new();

    machine.execute_with_boundary(root_body, |machine| {
        let Some(activation) = machine.activations().last() else {
            return;
        };
        if activation.body != g_body {
            return;
        }
        let observation = observe(machine, prepared);
        let locals: BTreeSet<CellId> = valid_cells(activation).collect();
        for loan in observation.loans.values() {
            if !loan.live || !loan.targets.iter().any(|cell| locals.contains(cell)) {
                continue;
            }
            checked_g_loans += 1;
            if loan.role != Some(g_role) {
                failures.push(format!(
                    "g loan {:?} was labelled {:?}, expected {:?}",
                    loan.instance, loan.role, g_role
                ));
            }
            if loan.role == Some(f_role) {
                failures.push(format!(
                    "g loan {:?} collided with f role {:?}",
                    loan.instance, f_role
                ));
            }
        }
    });

    assert!(checked_g_loans > 0, "no live g loan was reached");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn field_children_are_projected_not_filtered() {
    let checked = checked(
        "fields.lang",
        "struct Pair { left: i64; right: i64; }\n\
         fn main() -> void {\n\
             let @p = Pair { left: 1, right: 2 };\n\
             let x = move p.left;\n\
             drop x;\n\
             drop p;\n\
         }\n",
    );
    let root = checked.report.root;
    let root_body = checked
        .report
        .analysis
        .contexts
        .get(root)
        .expect("root context")
        .key()
        .body;
    let runtime = build_runtime_program(&checked.program);
    let mut machine = runtime_machine(&runtime);
    let prepared = &checked.report.bodies_prepared;
    let mut saw_full = false;
    let mut saw_vacant = false;
    let mut failures = Vec::new();

    machine.execute_with_boundary(root_body, |machine| {
        let Some(activation) = machine.activations().last() else {
            return;
        };
        if activation.body != root_body {
            return;
        }
        let Some(body) = prepared.get(root_body) else {
            return;
        };
        let interpretation = RoleInterpretation::from_machine(machine, prepared);
        let observation = observe(machine, prepared);
        for field_slot in body.shape.field_paths().keys() {
            let Some(cell) = interpretation.field_cell(*field_slot) else {
                continue;
            };
            let Some(entry) = machine.storage().cell(cell) else {
                continue;
            };
            if !observation
                .cells
                .get(&cell)
                .is_some_and(|observed| observed.slot == Some(*field_slot))
            {
                failures.push(format!(
                    "field slot {field_slot} child {cell} is absent from the cell projection"
                ));
            }
            if !machine.storage().is_live(cell) {
                continue;
            }
            if entry.is_present() {
                saw_full = true;
                if !observation
                    .must
                    .contains(&MustFact::field_full(*field_slot))
                {
                    failures.push(format!("present field slot {field_slot} lacks FieldFull"));
                }
            } else {
                saw_vacant = true;
                if !observation
                    .must
                    .contains(&MustFact::field_vacant(*field_slot))
                {
                    failures.push(format!("vacant field slot {field_slot} lacks FieldVacant"));
                }
            }
        }
    });

    assert!(saw_full, "no present field child was reached");
    assert!(saw_vacant, "no vacant field child was reached");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn default_observation_config_is_conservative_and_accepts_valid_programs() {
    assert_eq!(
        ObservationConfig::default(),
        ObservationConfig::conservative()
    );
    assert_ne!(ObservationConfig::default(), ObservationConfig::full());

    let checked = checked(
        "config.lang",
        "fn main() -> void { let @x: i64 = 1; drop x; }\n",
    );
    let root = checked.report.root;
    let root_body = checked
        .report
        .analysis
        .contexts
        .get(root)
        .expect("root context")
        .key()
        .body;
    let runtime = build_runtime_program(&checked.program);
    let mut machine = runtime_machine(&runtime);
    let prepared = &checked.report.bodies_prepared;
    let mut saw_initialization = false;
    let mut saw_cardinality = false;
    let mut checked_points = 0_usize;
    let mut failures = Vec::new();
    let mut first = true;

    machine.execute_with_boundary(root_body, |machine| {
        let Some(activation) = machine.activations().last() else {
            return;
        };
        if activation.body != root_body {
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
            .get(root)
            .and_then(|context| context.nodes.get(&point))
        else {
            return;
        };
        let interpretation = RoleInterpretation::from_machine(machine, prepared);
        let default = observe(machine, prepared);
        let report = check_observation(&default, state);
        checked_points += 1;
        if !report.is_ok() {
            failures.push(format!("{point:?}: {:?}", report.mismatches));
        }
        let full = observe_with(machine, &interpretation, ObservationConfig::full());
        if full
            .may
            .iter()
            .any(|fact| matches!(fact, MayFact::Initialization(_, InitAlternative::Full)))
        {
            saw_initialization = true;
        }
        if full
            .may
            .iter()
            .any(|fact| matches!(fact, MayFact::Cardinality(_, CardinalityClass::One)))
        {
            saw_cardinality = true;
        }
    });

    assert!(checked_points > 0, "no MIR boundary was checked");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(
        saw_initialization,
        "explicit full observation omitted initialization may facts"
    );
    assert!(
        saw_cardinality,
        "explicit full observation omitted cardinality may facts"
    );
}
