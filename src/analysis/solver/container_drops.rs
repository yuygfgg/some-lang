//! Effects of destroying elements represented by a container's aggregate
//! loan set. An element may be absent or shared storage may have other owners.

use super::*;
use crate::ids::TypeId;
use crate::types::{BuiltinType, RefMode, TypeDefKind, TypeKind};

impl ProgramSolver<'_> {
    /// Follow owned types only. Crossing a reference does not destroy its target.
    fn may_contain_hook(&self, mut pending: Vec<TypeId>) -> bool {
        let mut seen = BTreeSet::new();
        while let Some(ty) = pending.pop() {
            if !seen.insert(ty) {
                continue;
            }
            match self.types.get(ty) {
                Some(TypeKind::Nominal {
                    definition,
                    arguments,
                }) => {
                    if self.definitions.destructor(*definition).is_some() {
                        return true;
                    }
                    pending.extend(arguments);
                    if let Some(def) = self.definitions.type_def(*definition) {
                        match &def.kind {
                            TypeDefKind::Struct { fields } => {
                                pending.extend(fields.iter().map(|field| field.ty))
                            }
                            TypeDefKind::Enum { variants } => {
                                pending.extend(variants.iter().flat_map(|v| &v.payload))
                            }
                            TypeDefKind::Builtin(_) | TypeDefKind::ForeignHandle => {}
                        }
                    }
                }
                Some(TypeKind::InlineArray { element, .. }) => pending.push(*element),
                Some(TypeKind::Tuple(parts)) => pending.extend(parts),
                Some(TypeKind::Closure {
                    body, arguments, ..
                }) => {
                    pending.extend(arguments);
                    for i in 0..self
                        .definitions
                        .closure_capture_count(*body)
                        .unwrap_or_default()
                    {
                        pending.extend(self.definitions.closure_capture_type(*body, i as u32));
                    }
                }
                Some(TypeKind::GeneratorFrame { body, arguments }) => {
                    pending.extend(arguments);
                    if let Some(frame) = self.bodies.get(body) {
                        pending.extend(frame.iter_locals().map(|(_, local)| local.ty));
                    }
                }
                Some(TypeKind::Function(_)) => return true,
                _ => {}
            }
        }
        false
    }

    /// A function signature erases its environment. Only the implementation
    /// facts on this value can prove that none of its owned captures run hooks.
    fn callable_may_contain_hook(&self, ids: impl Iterator<Item = ImplementationId>) -> bool {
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
                let concrete = capture.and_then(|ty| {
                    crate::analysis::prepare::concrete_capture_type(self.types, ty, bindings)
                });
                if concrete.is_none_or(|ty| self.may_contain_hook(vec![ty])) {
                    return true;
                }
            }
        }
        !known
    }

    fn opaque_payload(&self, ty: TypeId, slot: SlotId, may: &BTreeSet<MayFact>) -> bool {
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
                ) && self.may_contain_hook(arguments.clone())
            }
            Some(TypeKind::Function(_)) => {
                self.callable_may_contain_hook(may.iter().filter_map(|&fact| match fact {
                    MayFact::Implementation(holder, id) if holder == slot => Some(id),
                    _ => None,
                }))
            }
            Some(TypeKind::GeneratorFrame { body, arguments }) => {
                let Some(frame) = self.prepared.get(*body) else {
                    return true;
                };
                let mut owned = arguments.clone();
                for &local in frame.shape.direct_locals().values() {
                    if !frame.shape.callable_locals.contains_key(&local) {
                        owned.push(frame.local_types[&local]);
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
                    if self.callable_may_contain_hook(ids) {
                        return true;
                    }
                }
                self.may_contain_hook(owned)
            }
            Some(TypeKind::Closure { .. } | TypeKind::InlineArray { .. }) => {
                self.may_contain_hook(vec![ty])
            }
            _ => false,
        }
    }

    pub(super) fn apply_container_drop(
        &self,
        shape: &ContextShape,
        slot: SlotId,
        ty: TypeId,
        state: &BaseState,
        body: BodyId,
        point: ProgramPoint,
    ) -> Result<BaseState, AnalysisFailure> {
        let BaseState::Reachable { may, must } = state else {
            return Ok(state.clone());
        };
        if !self.opaque_payload(ty, slot, may) {
            return Ok(state.clone());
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
        let mut must = must.clone();
        must.retain(
            |fact| !matches!(fact, MustFact::BoolValue(slot, _) if overwritten.contains(slot)),
        );
        Ok(BaseState::reachable(may.clone(), must))
    }

    pub(super) fn container_intrinsic_input(
        &self,
        context: ContextId,
        body: BodyId,
        point: ProgramPoint,
        kind: Option<IntrinsicKind>,
        args: &[crate::mir::CallArgument],
        state: AbstractState,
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
        let mut output = AbstractState::new();
        for (key, base) in state.iter() {
            let mut current = base.clone();
            if let (Some(IntrinsicKind::Clear), Some(TypeKind::Reference { target: ty, .. })) =
                (kind, self.types.get(ty))
            {
                if let Some(may) = base.may() {
                    let loans: BTreeSet<_> = may
                        .iter()
                        .filter_map(|fact| match *fact {
                            MayFact::HeldBy(loan, slot, _) if slot == holder => Some(loan),
                            _ => None,
                        })
                        .collect();
                    for fact in may {
                        if let MayFact::Targets(loan, slot) = fact {
                            if loans.contains(loan) {
                                current = self.apply_container_drop(
                                    shape, *slot, *ty, &current, body, point,
                                )?;
                            }
                        }
                    }
                }
            } else {
                current = self.apply_container_drop(shape, holder, ty, &current, body, point)?;
            }
            output.insert_join(key.clone(), current);
        }
        Ok(output)
    }
}
