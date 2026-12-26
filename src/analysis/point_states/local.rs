//! Limit a transfer to the facts it can read or change.
//!
//! The regular transfer rule still checks the operation. If a selected
//! local has an outside dependency, the caller uses the complete state.

use std::collections::BTreeSet;

use crate::analysis::boundary::Dependencies;
use crate::analysis::facts::{InitAlternative, MayFact, MustFact};
use crate::analysis::shape::{ContextShape, OwnershipConvention};
use crate::analysis::state::{AbstractState, BaseState};
use crate::ids::SlotId;
use crate::mir::{Operand, OperationKind, Projection, TypedBody};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Effect {
    StorageLive,
    Arithmetic,
    Value,
    Cleanup,
}

pub(super) struct LocalTransfer {
    slots: Vec<SlotId>,
    effect: Effect,
    includes_fields: bool,
}

impl LocalTransfer {
    pub(super) fn new(shape: &ContextShape, body: &TypedBody, op: &OperationKind) -> Option<Self> {
        if shape.plain_locals.is_empty() {
            return None;
        }
        let mut locals = Vec::new();
        let effect = match op {
            OperationKind::StorageLive(local) => {
                let slot = shape.direct_local_slot(*local)?;
                if shape.destructor_records.contains_key(&slot) {
                    return None;
                }
                locals.push(Some(*local));
                Effect::StorageLive
            }
            OperationKind::StorageDead(local) => {
                locals.push(Some(*local));
                Effect::Value
            }
            OperationKind::Store { destination, .. } => {
                locals.push(Some(*destination));
                Effect::Cleanup
            }
            OperationKind::Constant { .. }
            | OperationKind::Unary { .. }
            | OperationKind::Binary { .. }
            | OperationKind::Convert { .. }
            | OperationKind::CheckPlace(_) => Effect::Arithmetic,
            // Replacing a field drops its old value before installing the new one.
            OperationKind::Move { destination, .. } if !body.place(*destination)?.is_direct() => {
                Effect::Cleanup
            }
            OperationKind::Construct { .. }
            | OperationKind::Copy { .. }
            | OperationKind::Move { .. } => Effect::Value,
            OperationKind::Drop { .. } => Effect::Cleanup,
            // Use one projection for the complete cleanup set. The regular
            // transfer still validates survivors and orders the roots.
            OperationKind::Cleanup { set, .. } => {
                for &root in &shape.cleanup_set(*set)?.roots {
                    let place = body.place(root)?;
                    if !place.is_direct() {
                        return None;
                    }
                    locals.push(Some(place.base));
                }
                Effect::Cleanup
            }
            _ => return None,
        };

        let mut includes_fields = false;
        crate::mir::visit_places(op, &mut |id| {
            let place = body.place(id).filter(|p| {
                p.projections.iter().all(|step| {
                    matches!(
                        step,
                        Projection::Field(_)
                            | Projection::TupleField(_)
                            | Projection::VariantPayload(_, _)
                    )
                })
            });
            locals.push(place.map(|p| {
                includes_fields |= !p.is_direct();
                p.base
            }));
        });
        crate::mir::visit_operands(op, &mut |operand| {
            if let Operand::Local(local) = operand {
                locals.push(Some(*local));
            }
        });

        let direct_drop = !includes_fields
            && matches!(
                op,
                OperationKind::Drop { .. } | OperationKind::Cleanup { .. }
            );
        let mut slots = Vec::with_capacity(locals.len());
        for local in locals {
            let local = local?;
            let slot = shape.direct_local_slot(local)?;
            slots.push(slot);
            if effect == Effect::StorageLive {
                continue;
            }
            // A reference owns only its descriptor. The isolation check
            // rejects every live holder or borrow of this descriptor.
            let descriptor = direct_drop
                && shape.slot_convention(slot) == Some(OwnershipConvention::Reference)
                && shape.env_parameter() != Some(slot)
                && shape.field_children(slot).is_empty();
            if !shape.plain_locals.contains(&local) && !descriptor {
                return None;
            }
            if !shape.field_children(slot).is_empty() {
                includes_fields = true;
                slots.extend(shape.field_descendants(slot));
            }
        }
        Some(Self {
            slots,
            effect,
            includes_fields,
        })
    }

    /// Select the same slots in every partition. Include the cost of
    /// inspecting dependencies in the solver's fact visit count.
    pub(super) fn project(
        &self,
        shape: &ContextShape,
        state: &AbstractState,
        cache: &mut Option<Dependencies>,
    ) -> Option<(AbstractState, usize)> {
        let check = self.includes_fields || matches!(self.effect, Effect::Cleanup | Effect::Value);
        let mut visits = 0;
        if check && cache.is_none() {
            let (index, cost) = Dependencies::collect(state);
            *cache = Some(index);
            visits = cost;
        }
        let dependencies = cache.as_ref().filter(|_| check);
        // An isolated slot cannot hold a loan. Only preexisting stale
        // loans can make its destruction affect another slot.
        let cleanup = self.effect == Effect::Cleanup && dependencies.is_some_and(|d| d.stale_loans);
        let mut selected = AbstractState::new();
        for (key, base) in state.iter() {
            let BaseState::Reachable { may, must } = base else {
                return None;
            };
            if dependencies.is_some_and(|d| !d.isolated(shape, &self.slots, must)) {
                return None;
            }
            let mut selected_must = BTreeSet::new();
            let mut selected_may = if cleanup {
                may.clone()
            } else {
                BTreeSet::new()
            };
            for &slot in &self.slots {
                selected_must.extend(
                    shape
                        .footprint(slot)
                        .iter()
                        .copied()
                        .map(MustFact::valid_storage)
                        .filter(|f| must.contains(f)),
                );
                if self.effect == Effect::StorageLive {
                    continue;
                }
                selected_must.extend(local_facts(slot).into_iter().filter(|f| must.contains(f)));
                if cleanup {
                    continue;
                }
                for alternative in [InitAlternative::Full, InitAlternative::Vacant] {
                    for fact in [
                        MayFact::initialization(slot, alternative),
                        MayFact::field_initialization(slot, alternative),
                    ] {
                        if may.contains(&fact) {
                            selected_may.insert(fact);
                        }
                    }
                }
            }
            selected.insert(
                key.clone(),
                BaseState::Reachable {
                    may: selected_may,
                    must: selected_must,
                },
            );
        }
        Some((selected, visits))
    }
}

fn local_facts(slot: SlotId) -> [MustFact; 10] {
    [
        MustFact::Full(slot),
        MustFact::Vacant(slot),
        MustFact::Owns(slot),
        MustFact::FieldFull(slot),
        MustFact::FieldVacant(slot),
        MustFact::CanRead(slot),
        MustFact::CanWrite(slot),
        MustFact::BoolValue(slot, false),
        MustFact::BoolValue(slot, true),
        MustFact::InactivePayload(slot),
    ]
}
