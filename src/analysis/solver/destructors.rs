use super::*;
use crate::analysis::facts::DropGuard;
use crate::ids::{LoanRoleId, PlaceId, TypeId};
use crate::types::{RefMode, TypeKind};

impl ProgramSolver<'_> {
    /// A concrete construction supplies a receiver even when the object later
    /// moves into dynamically indexed storage. Direct cleanup also checks the
    /// receiver's current field loans, which may have changed since construction.
    pub(super) fn check_constructed_receiver(
        &mut self,
        body_id: BodyId,
        point: ProgramPoint,
        shape: &ContextShape,
        after: &AbstractState,
    ) -> Result<(), AnalysisFailure> {
        let body = &self.bodies[&body_id];
        if let OperationKind::Construct { destination, .. } = body.operation_at(point).unwrap().kind
        {
            self.check_destructor_at(body, shape, destination, after, None)?;
        }
        Ok(())
    }

    pub(super) fn apply_destructors(
        &mut self,
        context: ContextId,
        body_id: BodyId,
        point: ProgramPoint,
        shape: &ContextShape,
        mut state: AbstractState,
    ) -> Result<AbstractState, AnalysisFailure> {
        let body = &self.bodies[&body_id];
        let mut targets = Vec::new();
        match &body.operation_at(point).unwrap().kind {
            OperationKind::Drop { target, .. } => targets.push(*target),
            OperationKind::Cleanup { set, .. } => {
                if let Some(set) = self.prepared.cleanup_set(*set) {
                    let mut output = AbstractState::new();
                    for (key, base) in state.iter() {
                        let Some(may) = base.may() else {
                            continue;
                        };
                        let mut partition = AbstractState::single(key.clone(), base.clone());
                        // The normal cleanup transfer diagnoses unorderable sets.
                        if let Ok(ordered) = crate::analysis::ordered_cleanup_roots(shape, set, may)
                        {
                            for place in ordered {
                                partition = self.check_destructor_at(
                                    body,
                                    shape,
                                    place,
                                    &partition,
                                    Some((context, point)),
                                )?;
                            }
                        }
                        output = output.join(&partition);
                    }
                    return Ok(output);
                }
            }
            OperationKind::Store { destination, .. } => {
                targets.extend(
                    body.iter_places()
                        .filter(|(_, place)| place.is_direct() && place.base == *destination)
                        .map(|(id, _)| id),
                );
            }
            OperationKind::Move { destination, .. } | OperationKind::Copy { destination, .. } => {
                targets.push(*destination)
            }
            _ => {}
        }
        for place in targets {
            state = self.check_destructor_at(body, shape, place, &state, Some((context, point)))?;
        }
        Ok(state)
    }

    fn check_destructor_at(
        &mut self,
        caller: &TypedBody,
        shape: &ContextShape,
        place: PlaceId,
        state: &AbstractState,
        site: Option<(ContextId, ProgramPoint)>,
    ) -> Result<AbstractState, AnalysisFailure> {
        let Some(ty) = shape.place_value_type(place) else {
            return Ok(state.clone());
        };
        let mut output = AbstractState::new();
        for (key, caller_state) in state.iter() {
            let BaseState::Reachable { may, must } = caller_state else {
                continue;
            };
            let Some((slot, _)) =
                super::super::transfer::place_slot(shape, caller, may, must, place)
            else {
                output.insert_join(key.clone(), caller_state.clone());
                continue;
            };
            let current = self.apply_value_destructors(
                caller.id,
                shape,
                vec![(slot, ty)],
                AbstractState::single(key.clone(), caller_state.clone()),
                site,
            )?;
            for (key, base) in current.iter() {
                output.insert_join(key.clone(), base.clone());
            }
        }
        Ok(output)
    }

    /// A spawned closure owns the captures that remain when its body returns.
    pub(super) fn apply_capture_destructors(
        &mut self,
        context: ContextId,
        body_id: BodyId,
        point: ProgramPoint,
        shape: &ContextShape,
        state: AbstractState,
    ) -> Result<AbstractState, AnalysisFailure> {
        let Some(environment) = shape.env_parameter() else {
            return Ok(state);
        };
        let captures = shape
            .env_field_slots(environment)
            .iter()
            .rev()
            .filter_map(|&slot| shape.field_value_type(slot).map(|ty| (slot, ty)))
            .collect();
        self.apply_value_destructors(body_id, shape, captures, state, Some((context, point)))
    }

    fn apply_value_destructors(
        &mut self,
        body_id: BodyId,
        shape: &ContextShape,
        mut pending: Vec<(SlotId, TypeId)>,
        mut current: AbstractState,
        site: Option<(ContextId, ProgramPoint)>,
    ) -> Result<AbstractState, AnalysisFailure> {
        while let Some((slot, ty)) = pending.pop() {
            if let Some((_, point)) = site {
                let mut next = AbstractState::new();
                for (partition, base) in current.iter() {
                    let effects =
                        self.apply_container_drop(shape, slot, ty, base, body_id, point)?;
                    next.insert_join(partition.clone(), effects);
                }
                current = next;
            }
            if let Some(TypeKind::Nominal {
                definition,
                arguments,
            }) = self.types.get(ty)
            {
                if let Some(&destructor) = self.prepared.destructors.get(definition) {
                    let arguments = arguments.clone();
                    let mut next = AbstractState::new();
                    for (partition, base) in current.iter() {
                        let effects = self
                            .destructor_effects(destructor, &arguments, slot, shape, base, site)?;
                        // A destructor can mutate storage through an
                        // exclusive reference held in the receiver. Its
                        // summary contains base facts but no caller tags.
                        let mut key = partition.clone();
                        super::super::transfer::clear_aliased_tags(shape, base, &mut key);
                        next.insert_join(key, effects);
                    }
                    current = next;
                }
            }
            if site.is_some() {
                for &child in shape.field_children(slot).iter().rev() {
                    if let Some(ty) = shape.field_value_type(child) {
                        pending.push((child, ty));
                    }
                }
            }
        }
        Ok(current)
    }

    fn destructor_effects(
        &mut self,
        (hook, loan): (BodyId, LoanRoleId),
        arguments: &[TypeId],
        slot: SlotId,
        shape: &ContextShape,
        caller_state: &BaseState,
        site: Option<(ContextId, ProgramPoint)>,
    ) -> Result<BaseState, AnalysisFailure> {
        let BaseState::Reachable { may, must } = caller_state else {
            return Ok(BaseState::unreachable());
        };
        let full =
            must.contains(&MustFact::full(slot)) || must.contains(&MustFact::field_full(slot));
        let may_be_full = may.contains(&MayFact::Initialization(
            slot,
            crate::analysis::InitAlternative::Full,
        )) || may.contains(&MayFact::FieldInitialization(
            slot,
            crate::analysis::InitAlternative::Full,
        ));
        if !full && !may_be_full {
            return Ok(caller_state.clone());
        }
        let mut roots = BTreeSet::from([slot]);
        let before = crate::analysis::boundary::receiver_component(caller_state, shape, &roots);
        let callee = self.enter_destructor(hook, arguments, slot, loan, shape, &before)?;
        let Some(site) = site else {
            return Ok(caller_state.clone());
        };
        self.destructor_sites
            .entry(callee)
            .or_default()
            .insert(site);
        let data = self.contexts.get(callee).unwrap();
        let mut output = if full {
            BaseState::unreachable()
        } else {
            caller_state.clone()
        };
        // Replacing a borrowed reference disconnects its former lender from
        // the receiver. Its restored access still belongs to the caller.
        for fact in before.may().into_iter().flatten() {
            if let MayFact::Targets(_, target) = *fact {
                roots.insert(target);
            }
        }
        for (_, exit) in data.exits.values().flat_map(|states| states.iter()) {
            let after = crate::analysis::boundary::receiver_component(exit, shape, &roots);
            let (Some(old_may), Some(old_must), Some(new_may), Some(new_must)) =
                (before.may(), before.must(), after.may(), after.must())
            else {
                continue;
            };
            let may = may.difference(old_may).chain(new_may).copied().collect();
            let must = must.difference(old_must).chain(new_must).copied().collect();
            output = output.join(&BaseState::reachable(may, must));
        }
        Ok(output)
    }

    fn enter_destructor(
        &mut self,
        hook: BodyId,
        arguments: &[TypeId],
        target: SlotId,
        loan: LoanRoleId,
        caller: &ContextShape,
        caller_state: &BaseState,
    ) -> Result<ContextId, AnalysisFailure> {
        let mut shape = self.shape_for_body(hook, arguments)?;
        // A generic receiver can acquire concrete inline fields after
        // the shared program schema was prepared.
        if shape.field_children(target) != caller.field_children(target) {
            shape.merge_foreign_field_schema(caller);
        }
        let parameter = self.prepared.get(hook).unwrap().parameter_slots[0];
        let BaseState::Reachable { may, must } = caller_state else {
            unreachable!("reachable receiver")
        };
        let mut may = may.clone();
        let mut must = must.clone();
        for (_, entry) in shape.entry_state().iter() {
            if let BaseState::Reachable { must: local, .. } = entry {
                must.extend(local);
            }
        }
        must.extend([
            MustFact::full(target),
            MustFact::can_read(target),
            MustFact::can_write(target),
        ]);
        may.extend([
            MayFact::live_loan(loan),
            MayFact::held_by(loan, parameter),
            MayFact::targets(loan, target),
            MayFact::DropGuard(loan, DropGuard::Receiver),
        ]);
        for (&id, &mode) in caller.loan_modes() {
            shape.record_loan_mode(id, mode);
        }
        shape.record_loan_mode(loan, RefMode::Exclusive);
        let entry =
            AbstractState::single(shape.entry_partition_key(), BaseState::reachable(may, must));
        let key = ContextKey::new(hook, arguments.to_vec(), entry.clone());
        let (context, new) = self
            .contexts
            .intern(key)
            .map_err(|error| self.internal(error.to_string(), hook, None))?;
        if new {
            self.usage.facts += entry.fact_count();
            self.context_shapes.insert(context, shape.into());
            self.roots.push(context);
            let start = ProgramPoint::new(self.bodies[&hook].entry, 0);
            self.join_node(context, start, entry)?;
            self.check_limits(hook, start)?;
        }
        Ok(context)
    }
}
