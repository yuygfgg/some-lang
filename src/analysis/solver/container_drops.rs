//! Effects of destroying elements represented by a container's aggregate
//! loan set. An element may be absent or shared storage may have other owners.

use super::*;
use crate::analysis::prepare::{concrete_capture_type, stored_field_types};
use crate::ids::TypeId;
use crate::types::{BuiltinType, InternalType, RefMode, TypeDefKind, TypeKind};

impl ProgramSolver<'_> {
    /// A hook can reach a lender only through a loan in its own receiver.
    /// Track that path separately for each field, capture and frame local.
    /// The same type can occur both inside and outside a hook's receiver.
    fn may_access_lender_on_drop(&self, roots: Vec<TypeId>) -> bool {
        let mut pending: Vec<_> = roots.into_iter().map(|ty| (ty, false)).collect();
        let mut seen = BTreeSet::new();
        while let Some((ty, in_receiver)) = pending.pop() {
            if !seen.insert((ty, in_receiver)) {
                continue;
            }
            match self.types.get(ty) {
                Some(TypeKind::Nominal {
                    definition,
                    arguments,
                }) => {
                    let Some(def) = self.definitions.type_def(*definition) else {
                        return true;
                    };
                    let receiver =
                        in_receiver || self.definitions.destructor(*definition).is_some();
                    match &def.kind {
                        TypeDefKind::Struct { .. } | TypeDefKind::Enum { .. } => {
                            for field in stored_field_types(self.types, def, arguments) {
                                let Some(field) = field else { return true };
                                pending.push((field, receiver));
                            }
                        }
                        TypeDefKind::Builtin(
                            BuiltinType::RowView
                            | BuiltinType::Frame
                            | BuiltinType::Task
                            | BuiltinType::TaskGroup,
                        ) if receiver => return true,
                        TypeDefKind::Builtin(_) | TypeDefKind::ForeignHandle => {
                            pending.extend(arguments.iter().map(|&ty| (ty, receiver)));
                        }
                    }
                }
                Some(TypeKind::InlineArray { element, .. }) => {
                    pending.push((*element, in_receiver))
                }
                Some(TypeKind::Tuple(parts)) => {
                    pending.extend(parts.iter().map(|&ty| (ty, in_receiver)))
                }
                Some(TypeKind::Closure {
                    body, arguments, ..
                }) => {
                    pending.extend(arguments.iter().map(|&ty| (ty, in_receiver)));
                    for i in 0..self
                        .definitions
                        .closure_capture_count(*body)
                        .unwrap_or_default()
                    {
                        let Some(ty) = self.definitions.closure_capture_type(*body, i as u32)
                        else {
                            return true;
                        };
                        pending.push((ty, in_receiver));
                    }
                }
                Some(TypeKind::GeneratorFrame { body, arguments }) => {
                    pending.extend(arguments.iter().map(|&ty| (ty, in_receiver)));
                    if let Some(frame) = self.bodies.get(body) {
                        pending.extend(
                            frame
                                .iter_locals()
                                .map(|(_, local)| (local.ty, in_receiver)),
                        );
                    }
                }
                Some(TypeKind::Reference { .. } | TypeKind::Slice { .. }) => {
                    if in_receiver {
                        return true;
                    }
                }
                // A call borrows this handle. The callable owns the captures
                // and its implementation facts determine their drop effects.
                Some(TypeKind::Internal(InternalType::CallableEnvironment)) => {}
                Some(TypeKind::Function(_) | TypeKind::Internal(_) | TypeKind::Parameter(_))
                | None => return true,
                _ => {}
            }
        }
        false
    }

    /// A function signature erases its environment. Only the implementation
    /// facts on this value can prove that its captures leave lenders alone.
    fn callable_may_access_lender(
        &self,
        ids: impl Iterator<Item = ImplementationId>,
        environment: Option<(&ContextShape, SlotId, &MaySet)>,
    ) -> bool {
        let mut known = false;
        for id in ids {
            known = true;
            let Some((body, _)) = self.implementations.get(&id) else {
                return true;
            };
            let Some(bindings) = self.implementation_bindings.get(&id) else {
                return true;
            };
            let Some(count) = self.definitions.closure_capture_count(*body) else {
                return true;
            };
            for index in 0..count {
                let capture = self.definitions.closure_capture_type(*body, index as u32);
                let concrete =
                    capture.and_then(|ty| concrete_capture_type(self.types, ty, bindings));
                let Some(ty) = concrete else { return true };
                if matches!(self.types.get(ty), Some(TypeKind::Function(_))) {
                    // A wrapper owns the callback stored at this capture
                    // position. Follow its implementations, not its signature.
                    let Some((shape, owner, may)) = environment else {
                        return true;
                    };
                    let Some(&field) = shape.env_field_slots(owner).get(index) else {
                        return true;
                    };
                    if self.opaque_payload(shape, ty, field, may) {
                        return true;
                    }
                } else if self.may_access_lender_on_drop(vec![ty]) {
                    return true;
                }
            }
        }
        !known
    }

    fn opaque_payload(&self, shape: &ContextShape, ty: TypeId, slot: SlotId, may: &MaySet) -> bool {
        match self.types.get(ty) {
            Some(TypeKind::Nominal {
                definition,
                arguments,
            }) => {
                matches!(
                    self.definitions
                        .type_def(*definition)
                        .and_then(|def| def.builtin()),
                    Some(
                        BuiltinType::Array
                            | BuiltinType::Box
                            | BuiltinType::Shared
                            | BuiltinType::Claim
                            | BuiltinType::Matrix
                    )
                ) && self.may_access_lender_on_drop(arguments.clone())
            }
            Some(TypeKind::Function(_)) => self.callable_may_access_lender(
                may.iter().filter_map(|&fact| match fact {
                    MayFact::Implementation(holder, id) if holder == slot => Some(id),
                    _ => None,
                }),
                Some((shape, slot, may)),
            ),
            Some(TypeKind::GeneratorFrame { body, arguments }) => {
                let Some(frame) = self.prepared.get(*body) else {
                    return true;
                };
                let mut owned = Vec::new();
                for (local, ty) in frame.frame_local_types(self.types, arguments) {
                    if !frame.shape.callable_locals.contains_key(&local) {
                        let Some(ty) = ty else { return true };
                        owned.push(ty);
                        continue;
                    }
                    let ids = may.iter().filter_map(|&fact| match fact {
                        MayFact::Depends(holder, DependencyTarget::FrameCallback(saved, id))
                            if holder == slot && saved == local =>
                        {
                            Some(id)
                        }
                        _ => None,
                    });
                    if self.callable_may_access_lender(ids, None) {
                        return true;
                    }
                }
                self.may_access_lender_on_drop(owned)
            }
            Some(TypeKind::Closure { .. } | TypeKind::InlineArray { .. }) => {
                self.may_access_lender_on_drop(vec![ty])
            }
            _ => false,
        }
    }

    pub(super) fn apply_container_drop(
        &self,
        shape: &ContextShape,
        slot: SlotId,
        ty: TypeId,
        may: &MaySet,
        must: &mut MustSet,
        (body, point): (BodyId, ProgramPoint),
    ) -> Result<(), AnalysisFailure> {
        if !self.opaque_payload(shape, ty, slot, may) {
            return Ok(());
        }
        let owned: BTreeSet<_> = super::super::transfer::subtree_slots(shape, slot)
            .into_iter()
            .chain(shape.frame_storage_subtree_slots(slot))
            .collect();
        let loans: BTreeSet<_> = may
            .iter()
            .filter_map(|fact| match *fact {
                MayFact::HeldBy(loan, holder, _)
                    if owned.contains(&holder)
                        && shape.loan_mode(loan) != Some(RefMode::Shared) =>
                {
                    Some(loan)
                }
                _ => None,
            })
            .collect();
        let mut overwritten = BTreeSet::new();
        for fact in may {
            let MayFact::Targets(loan, target) = *fact else {
                continue;
            };
            if !loans.contains(&loan) || owned.contains(&target) {
                continue;
            }
            let target_ty = shape.field_value_type(target).or_else(|| {
                self.prepared
                    .iter()
                    .find_map(|(_, prepared)| prepared.local_types.get(&target).copied())
            });
            match target_ty.and_then(|ty| self.types.get(ty)) {
                Some(TypeKind::Bool) => {
                    overwritten.insert(target);
                }
                Some(TypeKind::Integer(_) | TypeKind::Float(_) | TypeKind::Void) => {}
                // Coarse element roles do not say which callable, reference or
                // resource the callback installs. Keeping the old permissions
                // or implementation labels could incorrectly validate its use.
                _ => {
                    return Err(AnalysisFailure::Unsupported(UnsupportedOp::new(
                        body,
                        point,
                        UnsupportedFeature::OpaqueDestructor,
                    )))
                }
            }
        }
        for slot in overwritten {
            must.remove(&MustFact::BoolValue(slot, false));
            must.remove(&MustFact::BoolValue(slot, true));
        }
        Ok(())
    }

    pub(super) fn container_intrinsic_input(
        &self,
        context: ContextId,
        body: BodyId,
        point: ProgramPoint,
        kind: Option<IntrinsicKind>,
        args: &[crate::mir::CallArgument],
        mut state: AbstractState,
    ) -> Result<AbstractState, AnalysisFailure> {
        if self.prepared.destructors.is_empty()
            || !matches!(
                kind,
                Some(
                    IntrinsicKind::Clear
                        | IntrinsicKind::SharedPublish
                        | IntrinsicKind::SharedRelease
                )
            )
        {
            return Ok(state);
        }
        let Some(local) = args.first().and_then(|arg| arg.operand.as_local()) else {
            return Ok(state);
        };
        let shape = &self.context_shapes[&context];
        let Some(holder) = shape.direct_local_slot(local) else {
            return Ok(state);
        };
        let caller = &self.bodies[&body];
        let Some(ty) = caller
            .iter_places()
            .find_map(|(id, place)| {
                (place.is_direct() && place.base == local)
                    .then(|| shape.place_value_type(id))
                    .flatten()
            })
            .or_else(|| caller.local_type(local).copied())
        else {
            return Ok(state);
        };
        for base in state.values_mut() {
            let BaseState::Reachable { may, must } = base else {
                continue;
            };
            if let (Some(IntrinsicKind::Clear), Some(TypeKind::Reference { target: ty, .. })) =
                (kind, self.types.get(ty))
            {
                let loans = super::super::transfer::loans_held_by(may, holder);
                for &fact in may.iter() {
                    if let MayFact::Targets(loan, slot) = fact {
                        if loans.contains(&loan) {
                            self.apply_container_drop(shape, slot, *ty, may, must, (body, point))?;
                        }
                    }
                }
            } else {
                self.apply_container_drop(shape, holder, ty, may, must, (body, point))?;
            }
        }
        Ok(state)
    }
}
