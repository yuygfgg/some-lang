//! A shared borrow of a complete record can have a different name at each
//! call. Give an isolated lender one name per formal parameter. The full
//! input facts still distinguish different values and thread contracts.
//! Restore the caller's roles before checking and applying each exit.

use super::{rename_loan, value_pairs, CallMapping, ValueMap};
use crate::analysis::facts::{DependencyTarget, MayFact};
use crate::analysis::prepare::{PreparedBodyShape, RoleAllocator};
use crate::analysis::shape::{ContextShape, OwnershipConvention};
use crate::analysis::state::{AbstractState, BaseState};
use crate::ids::{LoanRoleId, SlotId};
use crate::types::definitions::Definitions;
use crate::types::{RefMode, TypeInterner, TypeKind};
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
pub(in crate::analysis) struct Input {
    parameter: SlotId,
    target: SlotId,
    loan: LoanRoleId,
}

impl Input {
    pub(in crate::analysis) fn reserve(
        prepared: &PreparedBodyShape,
        types: &TypeInterner,
        defs: &Definitions,
        allocator: &mut RoleAllocator,
        schema: &mut ContextShape,
    ) -> Option<Self> {
        if !prepared.generic_params.is_empty() || !prepared.shape.independent_result {
            return None;
        }
        let mut references = prepared.parameter_slots.iter().filter_map(|&slot| {
            match types.get(*prepared.local_types.get(&slot)?)? {
                TypeKind::Reference { mode, target } => Some((slot, *mode, *target)),
                _ => None,
            }
        });
        let (parameter, RefMode::Shared, ty) = references.next()? else {
            return None;
        };
        if references.next().is_some() {
            return None;
        }
        let TypeKind::Nominal { definition, .. } = types.get(ty)? else {
            return None;
        };
        defs.type_def(*definition)?.fields()?;
        // An optional layout can exceed the expansion budget for large
        // arrays. Such calls keep the normal caller-specific boundary.
        let layout = prepared.input_layout(types, defs, allocator).ok()?;
        let [(_, target, grant)] = layout.grants.as_slice() else {
            return None;
        };
        schema.merge_foreign_field_schema(&layout.shape);
        Some(Self {
            parameter,
            target: *target,
            loan: grant.loan,
        })
    }

    // A second loan, a partial view or a stored reference couples the
    // argument to other caller storage. Keep its original identity.
    pub(in crate::analysis) fn enter(
        self,
        caller: &ContextShape,
        callee: &ContextShape,
        mapping: &CallMapping,
        entry: &mut AbstractState,
    ) -> Option<Renaming> {
        let (target, grant) = mapping.shared_origin()?;
        if !caller.direct_locals().values().any(|&slot| slot == target)
            || caller.field_value_type(target)? != callee.field_value_type(self.target)?
        {
            return None;
        }
        let storage = caller.footprint(target);
        for (_, base) in entry.iter() {
            let may = base.may()?;
            if !may.contains(&MayFact::held_by(grant, self.parameter))
                || !may.contains(&MayFact::targets(grant, target))
                || !may.iter().all(|fact| match *fact {
                    MayFact::Depends(
                        _,
                        DependencyTarget::CurrentThread | DependencyTarget::ThreadLocalSharing,
                    ) => true,
                    MayFact::LiveLoan(id) => id == grant,
                    MayFact::HeldBy(id, slot, None) => id == grant && slot == self.parameter,
                    MayFact::Targets(id, slot) => id == grant && slot == target,
                    MayFact::NeedsAddress(id, s) => id == grant && storage.contains(&s),
                    MayFact::NeedsLifetime(id, a) => {
                        id == grant
                            && storage
                                .iter()
                                .any(|&s| caller.storage_allocation(s) == Some(a))
                    }
                    _ => false,
                })
            {
                return None;
            }
        }
        let mut names = ValueMap::default();
        let pairs = value_pairs(caller, target, callee, self.target);
        if pairs.len() != caller.value_slots(target).count()
            || pairs.len() != callee.value_slots(self.target).count()
        {
            return None;
        }
        for (from, to) in pairs {
            if caller.is_owned_array_slot(from)
                || caller.is_element_slot(from)
                || caller.is_box_slot(from)
                || caller.is_generator_frame_slot(from)
                || caller.group_role(from).is_some()
                || caller.field_variant(from).is_some()
                || caller.variant_position_for_slot(from).is_some()
                || caller.slot_convention(from) == Some(OwnershipConvention::Reference)
                || !caller.env_field_slots(from).is_empty()
                || caller.field_value_type(from)? != callee.field_value_type(to)?
                || caller.slot_copyable(from) != callee.slot_copyable(to)
                || caller.thread_contract(from) != callee.thread_contract(to)
            {
                return None;
            }
            let ([left], [right]) = (caller.footprint(from), callee.footprint(to)) else {
                return None;
            };
            names.slots.insert(from, to);
            names.storage.insert(*left, *right);
            names.allocations.insert(
                caller.storage_allocation(*left)?,
                callee.storage_allocation(*right)?,
            );
        }
        let forward = Renaming {
            names,
            loan: (grant, self.loan),
        };
        forward.apply(caller, entry);
        Some(forward.inverse())
    }
}

pub(in crate::analysis) struct Renaming {
    names: ValueMap,
    loan: (LoanRoleId, LoanRoleId),
}

impl Renaming {
    fn inverse(self) -> Self {
        fn reverse<T: Ord>(map: BTreeMap<T, T>) -> BTreeMap<T, T> {
            map.into_iter().map(|(a, b)| (b, a)).collect()
        }
        Self {
            names: ValueMap {
                slots: reverse(self.names.slots),
                storage: reverse(self.names.storage),
                allocations: reverse(self.names.allocations),
            },
            loan: (self.loan.1, self.loan.0),
        }
    }

    pub(in crate::analysis) fn apply(&self, shape: &ContextShape, state: &mut AbstractState) {
        let loan = BTreeMap::from([self.loan]);
        for base in state.values_mut() {
            if let BaseState::Reachable { may, must } = base {
                *may = may
                    .iter()
                    .map(|&fact| {
                        let fact = if super::may_roles(&fact).any(|r| self.names.maps(r)) {
                            self.names.rename_may(shape, fact)
                        } else {
                            fact
                        };
                        rename_loan(fact, &loan)
                    })
                    .collect();
                *must = must.iter().map(|&f| self.names.rename_must(f)).collect();
            }
        }
    }

    pub(in crate::analysis) fn formal(&self) -> LoanRoleId {
        self.loan.0
    }
}
