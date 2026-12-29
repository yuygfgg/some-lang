//! Suspension states use the local slots of a generator body. Two live
//! frames of that body must not share the contents of a borrowed local.
//! Give each independently resumable frame its own referent layout.
//! Use that layout only for complete private values with isolated grants.
//! External or ambiguous loans retain their original identities.

use super::{FrameSuspension, YieldProjection};
use crate::analysis::boundary::value_pairs;
use crate::analysis::facts::{MayFact, MustFact};
use crate::analysis::prepare::{member_kind, InputLayout, PreparedBodyShape, RoleAllocator};
use crate::analysis::shape::{
    BorrowRoles, ContextShape, MemberKind, OwnershipConvention, ViewStart,
};
use crate::analysis::state::{AbstractState, MaySet};
use crate::analysis::transfer::{include_parent_loans, loans_held_by};
use crate::ids::{BodyId, LoanRoleId, SlotId, StorageRoleId};
use crate::mir::TypedBody;
use crate::types::{definitions::Definitions, markers, RefMode, TypeInterner, TypeKind};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct FrameLenders {
    // Each key is either a frame binding or a reference field in its item.
    grants: BTreeMap<SlotId, Lender>,
}

struct Lender {
    target: SlotId,
    roles: BorrowRoles,
}

struct Suspension<'a> {
    shape: &'a ContextShape,
    locals: &'a BTreeSet<SlotId>,
    state: &'a AbstractState,
}

impl FrameLenders {
    pub(super) fn reserve(
        &mut self,
        owner: &PreparedBodyShape,
        bodies: &BTreeMap<BodyId, TypedBody>,
        types: &TypeInterner,
        definitions: &Definitions,
        allocator: &mut RoleAllocator,
        schema: &mut ContextShape,
    ) {
        let references = owner
            .shape
            .generator_frame_slots()
            .intersection(owner.shape.writable_slots())
            .filter_map(|&slot| {
                if owner.shape.slot_is_temporary(slot) {
                    return None;
                }
                let TypeKind::GeneratorFrame { body, .. } =
                    types.get(*owner.local_types.get(&slot)?)?
                else {
                    return None;
                };
                let reference = definitions
                    .signatures()
                    .get(bodies.get(body)?.signature)?
                    .yielded?;
                let TypeKind::Reference { target, .. } = types.get(reference)? else {
                    return None;
                };
                let supported = match member_kind(types, definitions, *target) {
                    MemberKind::Independent => markers::reference_free(definitions, types, *target),
                    MemberKind::Projected => {
                        markers::only_holds_loans(definitions, types, *target)
                            && markers::non_retaining_input(definitions, types, *target)
                    }
                    MemberKind::Opaque => false,
                };
                supported.then_some((slot, reference))
            })
            .collect::<Vec<_>>();
        if references.is_empty() {
            return;
        }
        // Large or unresolved layouts keep the ordinary projection.
        let Ok(layout) = owner.referent_layout(references, types, definitions, allocator) else {
            return;
        };
        // A record can retain shared references to plain local data. A
        // field without a matching grant prevents the entire projection.
        let fields = layout
            .shape
            .field_value_types
            .iter()
            .filter_map(|(&slot, &ty)| {
                let TypeKind::Reference {
                    mode: RefMode::Shared,
                    target,
                } = types.get(ty)?
                else {
                    return None;
                };
                markers::plain_data(definitions, types, *target).then_some((slot, ty))
            })
            .collect::<Vec<_>>();
        self.install(layout, schema);
        if !fields.is_empty() {
            if let Ok(inner) = owner.referent_layout(fields, types, definitions, allocator) {
                self.install(inner, schema);
            }
        }
    }

    fn install(&mut self, layout: InputLayout, schema: &mut ContextShape) {
        schema.merge_foreign_field_schema(&layout.shape);
        for (holder, target, roles) in layout.grants {
            schema.mark_frame_local(target);
            if schema.is_owned_array_slot(target) || schema.fixed_array_length(target).is_some() {
                schema
                    .view_starts
                    .insert(roles.loan, ViewStart::Absolute(0));
            }
            self.grants.insert(holder, Lender { target, roles });
        }
    }

    /// Include the referent and its reference fields in the frame's lifetime.
    pub(super) fn include(
        &self,
        frame: SlotId,
        shape: &ContextShape,
        slots: &mut BTreeSet<SlotId>,
        storage: &mut BTreeSet<StorageRoleId>,
    ) {
        let Some(root) = self.grants.get(&frame) else {
            return;
        };
        let mut pending = vec![root];
        while let Some(lender) = pending.pop() {
            for slot in shape.value_slots(lender.target) {
                slots.insert(slot);
                storage.extend(shape.footprint(slot));
                if let Some(nested) = self.grants.get(&slot) {
                    pending.push(nested);
                }
            }
        }
    }

    pub(super) fn project(
        &self,
        frame: SlotId,
        suspension: &FrameSuspension,
        shape: &ContextShape,
        locals: &BTreeSet<SlotId>,
        payload: Option<SlotId>,
        marker: LoanRoleId,
    ) -> Option<YieldProjection> {
        let root = self.grants.get(&frame)?;
        let input = Suspension {
            shape,
            locals,
            state: &suspension.state,
        };
        let mut output = YieldProjection {
            needs_receiver: true,
            lender: Some(root.roles.allocation),
            ..Default::default()
        };
        let mut pending = vec![(root, suspension.yielded_slot?, payload?)];
        while let Some((lender, source, destination)) = pending.pop() {
            let slot = input.project_grant(lender, source, destination, &mut output)?;
            output.may.insert(MayFact::held_by(marker, destination));
            for (from, to) in referent_pairs(shape, slot, lender.target)? {
                input.project_value(from, to, &mut output)?;
                if shape.slot_convention(to) == Some(OwnershipConvention::Reference) {
                    pending.push((self.grants.get(&to)?, from, to));
                }
            }
        }
        Some(output)
    }
}

impl Suspension<'_> {
    // A callback can resume a frame it does not own. Identify private
    // storage in the generator's layout, including its inline frames.
    fn private(&self, slot: SlotId) -> bool {
        self.locals.contains(&slot)
            || self.shape.frame_values().iter().any(|(owner, nested)| {
                self.locals.contains(owner)
                    && !self.shape.is_box_slot(*owner)
                    && nested.child_slots.contains(&slot)
            })
    }

    /// Every path must yield the same private target with the same mode.
    fn project_grant(
        &self,
        lender: &Lender,
        holder: SlotId,
        destination: SlotId,
        output: &mut YieldProjection,
    ) -> Option<SlotId> {
        let roles = &lender.roles;
        let mode = self.shape.loan_mode(roles.loan)?;
        let mut source = None;
        let mut inline = false;
        for (_, base) in self.state.iter() {
            let may = base.may()?;
            let mut found = false;
            for loan in loans_held_by(may, holder) {
                let mut frames = may.yielding_frames(loan).peekable();
                if frames.peek().is_some() && frames.all(|owner| self.private(owner)) {
                    continue;
                }
                let slot = self.isolated_target(may, loan, holder)?;
                if self.shape.loan_mode(loan)? != mode
                    || source.is_some_and(|previous| previous != slot)
                {
                    return None;
                }
                source = Some(slot);
                inline |= !(self.shape.in_owned_array_payload(slot)
                    || self.shape.selects_array_payload(loan, slot));
                if may.contains(&MayFact::SuspendsExclusive(loan)) {
                    output.may.insert(MayFact::SuspendsExclusive(roles.loan));
                }
                found = true;
            }
            if !found {
                return None;
            }
        }
        let source = source?;
        let owner = self.shape.field_base(source).unwrap_or(source);
        self.require(MustFact::owns(owner))?;
        roles.grant(destination, lender.target, &mut output.may);
        // Moving the frame does not move a heap array's elements.
        if inline {
            output.pins_address = true;
            output.may.extend(
                roles
                    .storage
                    .iter()
                    .map(|&s| MayFact::needs_address(roles.loan, s)),
            );
        }
        output.must.insert(MustFact::owns(lender.target));
        Some(source)
    }

    fn require(&self, fact: MustFact) -> Option<()> {
        self.state
            .iter()
            .all(|(_, base)| base.must().is_some_and(|must| must.contains(&fact)))
            .then_some(())
    }

    fn project_value(&self, from: SlotId, to: SlotId, output: &mut YieldProjection) -> Option<()> {
        let full = |slot| {
            if self.shape.is_field_slot(slot) {
                MustFact::field_full(slot)
            } else {
                MustFact::full(slot)
            }
        };
        self.require(full(from))?;
        for &storage in self.shape.footprint(from) {
            self.require(MustFact::valid_storage(storage))?;
        }
        output.must.insert(full(to));
        output.must.extend(
            self.shape
                .footprint(to)
                .iter()
                .copied()
                .map(MustFact::valid_storage),
        );
        Some(())
    }

    /// Only rename an isolated grant. A reborrow kept inside the generator
    /// must still suspend its parent when the parent leaves the frame.
    fn isolated_target(&self, may: &MaySet, loan: LoanRoleId, holder: SlotId) -> Option<SlotId> {
        let shape = self.shape;
        let mut targets = may.targets(loan);
        let slot = targets.next()?;
        if targets.next().is_some()
            || !self.private(slot)
            || !may.contains(&MayFact::live_loan(loan))
        {
            return None;
        }
        let mut grants = BTreeSet::from([loan]);
        include_parent_loans(may, &mut grants);
        let owner = shape.field_base(slot).unwrap_or(slot);
        let storage = shape.footprint(slot);
        let simple = may.iter().all(|fact| match *fact {
            MayFact::Parent(child, parent) => !grants.contains(&parent) || grants.contains(&child),
            MayFact::Targets(id, other) if grants.contains(&id) => {
                shape.field_base(other).unwrap_or(other) == owner
                    && shape.is_in_storage_subtree(slot, other)
            }
            MayFact::FamilyMemberMoved(root, _) | MayFact::CursorMemberMoved(root, _) => {
                root != owner
            }
            MayFact::Targets(_, other) | MayFact::Suspends(_, other) => {
                shape.field_base(other).unwrap_or(other) != owner
            }
            MayFact::MayAlias(a, b) => !storage.contains(&a) && !storage.contains(&b),
            MayFact::LiveLoan(_) | MayFact::SuspendsExclusive(_) => true,
            MayFact::HeldBy(id, at, None) if id == loan => at == holder,
            MayFact::HeldBy(id, at, None) => !grants.contains(&id) || self.private(at),
            MayFact::NeedsAddress(id, address) if grants.contains(&id) => may
                .targets(id)
                .any(|s| shape.footprint(s).contains(&address)),
            MayFact::NeedsAddress(_, address) => !storage.contains(&address),
            MayFact::NeedsLifetime(id, allocation) if grants.contains(&id) => storage
                .iter()
                .chain(shape.footprint(owner))
                .any(|&s| shape.storage_allocation(s) == Some(allocation)),
            _ => super::loan_fact_id(fact).is_none_or(|id| !grants.contains(&id)),
        });
        simple.then_some(slot)
    }
}
/// A borrow through an index can name the entire array. The caller
/// receives one initialized element. Never project the array handle or
/// its length as part of that element.
fn referent_pairs(
    shape: &ContextShape,
    source: SlotId,
    target: SlotId,
) -> Option<Vec<(SlotId, SlotId)>> {
    let ty = shape.field_value_type(target)?;
    if shape.field_value_type(source)? != ty {
        let element =
            shape.is_owned_array_slot(source) || shape.fixed_array_length(source).is_some();
        return (element
            && shape.sequence_element(source) == Some(ty)
            && shape.field_children(target).is_empty())
        .then(|| vec![(source, target)]);
    }
    if shape.is_owned_array_slot(source)
        && shape.is_owned_array_slot(target)
        && shape.field_children(target).is_empty()
    {
        return Some(vec![(source, target)]);
    }
    let pairs = value_pairs(shape, source, shape, target);
    (pairs.len() == shape.value_slots(source).count()
        && pairs.len() == shape.value_slots(target).count())
    .then_some(pairs)
}
