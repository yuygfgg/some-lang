use super::*;
use crate::analysis::facts::DropGuard;
use crate::analysis::shape::OwnershipConvention;
use crate::analysis::transfer::release_holder_loans;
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
        match body.operation_at(point).unwrap().kind {
            OperationKind::Construct { destination, .. } => {
                // Construction checks the new receiver alone. Cleanup will
                // visit its children when their owner goes out of scope.
                let Some(ty) = shape.place_value_type(destination) else {
                    return Ok(());
                };
                let receiver =
                    super::super::prepare::unboxed_type(self.types, self.definitions, ty);
                if matches!(self.types.get(receiver), Some(TypeKind::Nominal { definition, .. })
                    if self.prepared.destructors.contains_key(definition))
                {
                    self.check_destructor_at(body, shape, destination, after.clone(), None)?;
                }
            }
            // Lowering writes a field with Move. The last write can complete
            // several enclosing records without a Construct instruction.
            OperationKind::Move { destination, .. } => {
                let field = shape.place_slot(destination);
                let mut parent = field.and_then(|slot| shape.field_parent(slot));
                while let Some(slot) = parent {
                    if let Some(&ty) = shape.destructor_records.get(&slot) {
                        self.apply_value_destructors(
                            body_id,
                            shape,
                            vec![(slot, ty)],
                            after.clone(),
                            None,
                        )?;
                    }
                    parent = shape.field_parent(slot);
                }
            }
            _ => {}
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
            state = self.check_destructor_at(body, shape, place, state, Some((context, point)))?;
        }
        Ok(state)
    }

    pub(super) fn check_destructor_at(
        &mut self,
        caller: &TypedBody,
        shape: &ContextShape,
        place: PlaceId,
        state: AbstractState,
        site: Option<(ContextId, ProgramPoint)>,
    ) -> Result<AbstractState, AnalysisFailure> {
        let Some(ty) = shape.place_value_type(place) else {
            return Ok(state);
        };
        let mut output = AbstractState::new();
        for (key, caller_state) in state.into_entries() {
            let BaseState::Reachable { may, must } = &caller_state else {
                continue;
            };
            let Some((slot, _)) =
                super::super::transfer::place_slot(shape, caller, may, must, place)
            else {
                output.insert_join(key, caller_state);
                continue;
            };
            let current = self.apply_value_destructors(
                caller.id,
                shape,
                vec![(slot, ty)],
                AbstractState::single(key, caller_state),
                site,
            )?;
            for (key, base) in current.into_entries() {
                output.insert_join(key, base);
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
                // Container cleanup can invalidate Boolean observations.
                // It leaves partition keys and the loan relation unchanged.
                for base in current.values_mut() {
                    if let BaseState::Reachable { may, must } = base {
                        self.apply_container_drop(shape, slot, ty, may, must, (body_id, point))?;
                    }
                }
            }
            // A box uniquely owns its payload. The handle slot carries the
            // payload fields unless the layout stops at a recursive edge.
            let receiver = if shape.is_box_slot(slot) && !shape.field_children(slot).is_empty() {
                super::super::prepare::unboxed_type(self.types, self.definitions, ty)
            } else {
                ty
            };
            if let Some(TypeKind::Nominal {
                definition,
                arguments,
            }) = self.types.get(receiver)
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
                self.queue_frame_guards(shape, slot, ty, &mut current, &mut pending);
                for &child in shape.field_children(slot).iter().rev() {
                    if let Some(ty) = shape.field_value_type(child) {
                        pending.push((child, ty));
                    }
                }
            }
        }
        Ok(current)
    }

    /// A suspended frame keeps the slots of its saved locals. A guard can
    /// discharge a claim or task in its destructor. Keep each obligation
    /// until the ordinary destructor transfer proves that it has ended.
    fn queue_frame_guards(
        &self,
        shape: &ContextShape,
        slot: SlotId,
        ty: TypeId,
        state: &mut AbstractState,
        pending: &mut Vec<(SlotId, TypeId)>,
    ) {
        let Some(TypeKind::GeneratorFrame { body, arguments }) = self.types.get(ty) else {
            return;
        };
        let Some(frame) = self.prepared.get(*body) else {
            return;
        };
        let owners: BTreeSet<_> = state
            .iter()
            .flat_map(|(_, base)| base.may().into_iter().flatten())
            .filter_map(|fact| match *fact {
                MayFact::Outstanding(holder, _) => Some(shape.field_base(holder).unwrap_or(holder)),
                _ => None,
            })
            .filter(|&owner| shape.frame_contains_slot(slot, owner))
            .collect();
        if owners.is_empty() {
            return;
        }
        // Plain references in the dying frame release their loans before
        // their owners run drop. A yielded reference in the caller survives.
        for base in state.values_mut() {
            let BaseState::Reachable { may, must } = base else {
                continue;
            };
            for &local in frame.shape.direct_locals().values() {
                if shape.slot_convention(local) == Some(OwnershipConvention::Reference)
                    && !release_holder_loans(shape, may, must, local)
                {
                    return;
                }
            }
        }
        pending.extend(
            frame
                .frame_local_types(self.types, arguments)
                .filter_map(|(local, ty)| owners.contains(&local).then_some((local, ty?))),
        );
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
        let BaseState::Reachable {
            may: old_may,
            must: old_must,
        } = &before
        else {
            unreachable!("reachable receiver")
        };
        for fact in old_may {
            if let MayFact::Targets(_, target) = *fact {
                roots.insert(target);
            }
        }
        // The projected receiver excludes unrelated holders of a literal
        // or frame loan. These copies survive even when the hook replaces
        // the receiver's field and disconnects the loan from the exit.
        let retained: BTreeSet<_> = may
            .difference(old_may)
            .filter_map(|fact| match *fact {
                MayFact::HeldBy(loan, _, _) => Some(loan),
                _ => None,
            })
            .collect();
        let saved = may.iter().filter(|fact| {
            !old_may.contains(fact)
                || crate::analysis::boundary::loan_extent(fact)
                    .is_some_and(|loan| retained.contains(&loan))
        });
        for (_, exit) in data.exits.values().flat_map(|states| states.iter()) {
            let after = crate::analysis::boundary::receiver_component(exit, shape, &roots);
            let BaseState::Reachable {
                may: new_may,
                must: new_must,
            } = after
            else {
                continue;
            };
            let may = saved.clone().copied().chain(new_may).collect();
            let must = must
                .iter()
                .filter(|fact| !old_must.contains(fact))
                .chain(new_must.iter())
                .collect();
            output = output.join(&BaseState::from_sets(may, must));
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
        shape.import_borrowed_layouts(caller, [target]);
        let parameter = self.prepared.get(hook).unwrap().parameter_slots[0];
        let BaseState::Reachable { may, must } = caller_state else {
            unreachable!("reachable receiver")
        };
        let mut may = may.clone();
        let mut must = must.clone();
        for (_, entry) in shape.entry_state().iter() {
            if let BaseState::Reachable { must: local, .. } = entry {
                must.extend(local.iter());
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
            AbstractState::single(shape.entry_partition_key(), BaseState::from_sets(may, must));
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
