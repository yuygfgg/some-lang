//! The child context is the completion summary. Bind its return port to
//! the join destination without dispatching the closure again.
use super::*;
use crate::analysis::boundary::CallMapping;
use crate::analysis::facts::CompletionObligation::{Child, Drain, Join};

/// A group belongs to its parent task. A wrapper's Send implementation
/// cannot grant a different task permission to enroll or drain its children.
pub(super) fn imports_group(entry: &AbstractState) -> bool {
    entry.iter().any(|(_, base)| {
        base.may().is_some_and(|may| {
            may.iter()
                .any(|fact| matches!(fact, MayFact::Outstanding(_, Drain(..))))
        })
    })
}

struct Enrollment {
    required: bool,
    children: Vec<ContextId>,
}

/// Multiple closures can reach a single spawn site. The site guarantees at
/// least one child only when it appears in every path to this group drain.
fn pending_children(
    holder: SlotId,
    group: bool,
    may: &MaySet,
    must: &MustSet,
) -> Option<Vec<Enrollment>> {
    if !must.contains(&MustFact::full(holder)) || !must.contains(&MustFact::owns(holder)) {
        return None;
    }
    let mut sites = BTreeMap::<_, Vec<_>>::new();
    let mut owned = false;
    for &fact in may {
        let MayFact::Outstanding(slot, obligation) = fact else {
            continue;
        };
        if slot != holder {
            continue;
        }
        match obligation {
            Join(..) if !group => owned = true,
            Drain(..) if group => owned = true,
            Child(id, body, point) => sites.entry((body, point)).or_default().push(id),
            _ => {}
        }
    }
    if !owned || (!group && sites.is_empty()) {
        return None;
    }
    let mut enrollments = Vec::new();
    for ((body, point), children) in sites {
        // Two calls of a spawn helper can both be required. Only a
        // definite child may replace the pre-drain value unconditionally.
        let mut required = group && must.contains(&MustFact::Enrolled(holder, body, point));
        let mut choices = Vec::new();
        for child in children {
            if group && must.contains(&MustFact::EnrolledChild(holder, body, point, child)) {
                enrollments.push(Enrollment {
                    required: true,
                    children: vec![child],
                });
                required = false;
            } else {
                choices.push(child);
            }
        }
        if !choices.is_empty() {
            enrollments.push(Enrollment {
                required,
                children: choices,
            });
        }
    }
    Some(enrollments)
}

impl ProgramSolver<'_> {
    pub(super) fn process_join(
        &mut self,
        context: ContextId,
        point: ProgramPoint,
        input: AbstractState,
        terminator: &TerminatorKind,
    ) -> Result<(), AnalysisFailure> {
        let TerminatorKind::Call {
            target,
            arguments,
            destination,
            continuation,
            site,
            ..
        } = terminator
        else {
            unreachable!("a join is a call");
        };
        let group = *target != CallTarget::Join;
        let body = self.body_of(context).unwrap();
        let shape = self.context_shapes[&context].clone();
        let Some(task) = arguments
            .first()
            .and_then(|a| a.operand.as_local())
            .and_then(|local| shape.direct_local_slot(local))
        else {
            return Err(self.internal("join requires a task handle", body, Some(point)));
        };
        let result_slot = slot_for_place(&shape, &self.bodies[&body], *destination).unwrap();
        let mut outcomes = AbstractState::new();
        for (key, base) in input.into_entries() {
            let BaseState::Reachable { may, mut must } = base else {
                continue;
            };
            let Some(sites) = pending_children(task, group, &may, &must) else {
                self.mark_bad_at(
                    context,
                    point,
                    FailureReason::new(
                        Code::MissingPermission,
                        "join requires an owned, unconsumed task or group",
                    )
                    .with_check(Requirement::Join, CheckOutcome::Unproven),
                );
                return Ok(());
            };
            if group {
                // A drain of an empty group returns unit.
                must.insert(MustFact::full(result_slot));
                must.insert(MustFact::owns(result_slot));
                must.insert(MustFact::can_read(result_slot));
            }
            let current = AbstractState::single(key, BaseState::from_sets(may, must));
            let mut joined = if group {
                current.clone()
            } else {
                AbstractState::new()
            };
            for enrollment in sites {
                let mut applied = AbstractState::new();
                for child in enrollment.children {
                    self.completion_sites
                        .entry(child)
                        .or_default()
                        .insert((context, point));
                    let entry = self.contexts.get(child).expect("registered child").key();
                    let child_shape = &self.context_shapes[&child];
                    let returned = child_shape
                        .direct_local_slot(self.bodies[&entry.body].return_local)
                        .unwrap();
                    let mapping = CallMapping::for_join(
                        child_shape,
                        &entry.entry,
                        returned,
                        &shape,
                        result_slot,
                    );
                    // At a repeated site the group can contain one or multiple
                    // implementations. The next member can run alone or together
                    // with any previous choice. A single handle selects one.
                    let observer = Waiter {
                        caller: context,
                        call_site: *site,
                        call_point: point,
                        callee: child,
                        continuation: *continuation,
                        destination: *destination,
                        callable_slot: None,
                        mapping,
                        suspended_caller: if group {
                            joined.join(&applied)
                        } else {
                            current.clone()
                        },
                    };
                    for result in self.apply_summary(&observer, None)? {
                        let result = self.partition_callables(context, point, result)?;
                        applied = applied.join(&result);
                    }
                }
                // Enrollment proves the site ran at least once. On the other
                // paths an empty group must also be allowed to finish.
                joined = if enrollment.required {
                    applied
                } else {
                    joined.join(&applied)
                };
                if group && joined.is_unreachable() {
                    break;
                }
            }
            let Some(result) = crate::analysis::transfer::consume_completion(&shape, joined, task)
            else {
                self.mark_bad_at(
                    context,
                    point,
                    FailureReason::new(
                        Code::SurvivingDependency,
                        "worker cleanup would invalidate a live dependency",
                    ),
                );
                return Ok(());
            };
            outcomes = outcomes.join(&result);
        }
        if !outcomes.is_unreachable() {
            self.join_node(context, ProgramPoint::new(*continuation, 0), outcomes)?;
        }
        self.check_limits(body, point)
    }
}
