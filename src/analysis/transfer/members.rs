//! Transfer between precise members and an array with erased indices.
//! An insertion adds to the possible holders. A selection projects the
//! relevant field paths and leaves the unselected members on the array.

use super::*;
use crate::analysis::shape::{MemberStep, OwnershipConvention};
use crate::analysis::thread;

/// Start a new family with no inhabited variant payloads. Each incoming
/// member removes the exclusions that its active fields contradict.
pub(super) fn exclude_payloads(shape: &ContextShape, must: &mut MustSet, array: SlotId) {
    if let Some(fields) = shape.element_summaries(array) {
        for (path, &member) in fields {
            if path
                .iter()
                .any(|s| matches!(s, MemberStep::Field(FieldStep::VariantPayload(..))))
            {
                must.insert(MustFact::InactivePayload(member));
            }
        }
    }
}

/// On an empty sequence every member has initialized captures and no
/// member inhabits a variant payload. An insertion can weaken either
/// guarantee. At a control-flow join both paths must still establish it.
pub(in crate::analysis) fn empty_summary(shape: &ContextShape, must: &mut MustSet, array: SlotId) {
    fn initialize(shape: &ContextShape, must: &mut MustSet, owner: SlotId) {
        for &field in shape.env_field_slots(owner) {
            must.insert(MustFact::full(field));
            must.insert(MustFact::CaptureReady(field));
            must.remove(&MustFact::vacant(field));
            initialize(shape, must, field);
        }
    }
    if let Some(fields) = shape.element_summaries(array) {
        exclude_payloads(shape, must, array);
        for &member in fields.values() {
            initialize(shape, must, member);
        }
    } else {
        initialize(shape, must, array);
    }
}

/// A resource under a different tag cannot be present in this member.
/// An unknown tag contributes all payloads, including those with no loans.
pub(in crate::analysis) fn inactive_payload(
    shape: &ContextShape,
    must: &MustSet,
    field: SlotId,
) -> bool {
    let mut slot = field;
    loop {
        if must.contains(&MustFact::InactivePayload(slot)) {
            return true;
        }
        let Some(parent) = shape.member_parent(slot) else {
            return false;
        };
        if let Some(tag) = shape
            .field_path(slot)
            .and_then(|path| path.steps.last())
            .and_then(|step| step.variant())
        {
            if active_field_variant(shape, must, parent).is_some_and(|active| active != tag) {
                return true;
            }
        }
        slot = parent;
    }
}

/// A write through an unknown index can replace any matching field.
/// A helper may receive a reference to a member's subfield without its
/// selector. In that case, check every compatible suffix of the path.
pub(super) fn weaken_indexed_fields(
    shape: &ContextShape,
    body: &TypedBody,
    source: PlaceId,
    array: SlotId,
    prefix: &[MemberStep],
    before: &MustSet,
    after: &mut MustSet,
) {
    let independent = shape.independent_place(source);
    let source = slot_for_place(shape, body, source);
    let can_activate = |path: &[MemberStep]| {
        // Only resource payloads have exclusions. A plain value cannot
        // populate one, even if both options use the same Some selector.
        if independent {
            return false;
        }
        let Some(source) = source else {
            return true;
        };
        let mut active = false;
        for start in 0..path.len() {
            if !path[..start].ends_with(prefix) {
                continue;
            }
            shape.visit_member_sources(source, &path[start..], &mut |field| {
                active |= !inactive_payload(shape, before, field);
            });
        }
        active
    };
    if let Some(paths) = shape.element_summaries(array) {
        for (path, &field) in paths {
            let absent = MustFact::InactivePayload(field);
            if after.contains(&absent) && can_activate(path) {
                after.remove(&absent);
            }
        }
    }
    for &item in shape.field_children(array) {
        for field in shape.field_descendants(item) {
            if shape.field_variant(field).is_none() {
                continue;
            }
            after.remove(&MustFact::field_full(field));
            let absent = MustFact::InactivePayload(field);
            if after.contains(&absent) {
                let Some(steps) = shape.relative_field_steps(item, field) else {
                    continue;
                };
                let path: Vec<_> = steps
                    .into_iter()
                    .map(|step| match step {
                        FieldStep::Element(_) => MemberStep::Each,
                        step => MemberStep::Field(step),
                    })
                    .collect();
                if can_activate(&path) {
                    after.remove(&absent);
                }
            }
        }
    }
}

/// Keep the possible lenders separate at a call. Every candidate enters a
/// new call context. Larger families keep their conservative summary.
const MAX_CHOICES: usize = 64;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis) struct MemberGrant {
    loan: LoanRoleId,
    target: SlotId,
    parent: Option<LoanRoleId>,
}

impl MemberGrant {
    pub(in crate::analysis) fn select(self, may: &mut MaySet) {
        may.retain(|fact| match *fact {
            MayFact::Targets(loan, _) if loan == self.loan => false,
            MayFact::Parent(loan, parent) if loan == self.loan => {
                self.parent.is_none_or(|selected| selected == parent)
            }
            _ => true,
        });
        may.insert(MayFact::targets(self.loan, self.target));
    }
}

fn sole_holder(may: &MaySet, loan: LoanRoleId) -> Option<SlotId> {
    let mut holders = may.iter().filter_map(|fact| match *fact {
        MayFact::HeldBy(id, slot, _) if id == loan => Some(slot),
        _ => None,
    });
    let holder = holders.next()?;
    holders.next().is_none().then_some(holder)
}

fn unique_grant(may: &MaySet, holder: SlotId) -> Option<LoanRoleId> {
    let grants = loans_held_by(may, holder);
    let loan = *grants.first().filter(|_| grants.len() == 1)?;
    (sole_holder(may, loan)? == holder).then_some(loan)
}

/// The parent grant still pins the sequence. A known index can identify
/// one element's fields without changing the parent's target or storage.
pub(super) fn indexed_grant(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    holder: SlotId,
) -> Option<(LoanRoleId, SlotId, Option<SlotId>)> {
    let loan = unique_grant(may, holder)?;
    let (site, source) = local_borrow_site(shape, body, loan)?;
    let OperationKind::Borrow { destination, .. } = body.operation_at(site)?.kind else {
        return None;
    };
    if slot_for_place(shape, body, destination)? != holder {
        return None;
    }
    let place = body.place(source)?;
    if !matches!(place.projections.last(), Some(Projection::Index(_))) {
        return None;
    }
    let array = element_family_base(shape, body, may, must, source)?;
    if loan_targets(may, &[loan]) != BTreeSet::from([array]) {
        return None;
    }
    let index = shape.element_place(source)?.index;
    let item = indexed_child(shape, body, may, must, array, source, index);
    Some((loan, array, item))
}

/// A helper can return a reborrow inside a temporary record or enum. If
/// several elements share the same tag, the returned role has all their
/// parents. Each parent must belong to the same fixed array and select
/// exactly one distinct possible target.
fn returned_grants(shape: &ContextShape, may: &MaySet, field: SlotId) -> Option<Vec<MemberGrant>> {
    let loan = unique_grant(may, field)?;
    let mut targets = loan_targets(may, &[loan]);
    let mode = shape.loan_mode(loan)?;
    if !(2..=MAX_CHOICES).contains(&targets.len()) {
        return None;
    }
    let mut grants = Vec::with_capacity(targets.len());
    let mut source = None;
    for parent in parent_loans(may, loan) {
        let source_mode = shape.loan_mode(parent)?;
        if (mode == RefMode::Exclusive && source_mode != RefMode::Exclusive)
            || !may.contains(&MayFact::live_loan(parent))
        {
            return None;
        }
        let holder = sole_holder(may, parent)?;
        let array = shape.field_base(holder)?;
        let index = outer_element_index(shape, array, holder)?;
        if index >= shape.fixed_array_length(array)? || *source.get_or_insert(array) != array {
            return None;
        }
        let owners = loan_targets(may, &[parent]);
        let target = *owners.first().filter(|_| owners.len() == 1)?;
        if !targets.remove(&target) {
            return None;
        }
        grants.push(MemberGrant {
            loan,
            target,
            parent: Some(parent),
        });
    }
    targets.is_empty().then_some(grants)
}

pub(in crate::analysis) fn argument_members(
    shape: &ContextShape,
    body: &TypedBody,
    base: &BaseState,
    slot: SlotId,
    convention: crate::mir::ArgumentConvention,
) -> Option<Vec<MemberGrant>> {
    let (may, must) = (base.may()?, base.must()?);
    if convention == crate::mir::ArgumentConvention::Value {
        return shape
            .field_children(slot)
            .iter()
            .filter(|&&field| {
                !shape.is_element_slot(field)
                    && shape.slot_convention(field) == Some(OwnershipConvention::Reference)
            })
            .find_map(|&field| returned_grants(shape, may, field));
    }
    let mode = convention.reference_mode()?;
    let (loan, array, item) = indexed_grant(shape, body, may, must, slot)?;
    if shape.loan_mode(loan)? != mode {
        return None;
    }
    let members = item
        .as_ref()
        .map(std::slice::from_ref)
        .unwrap_or_else(|| shape.field_children(array));
    // A prepared prefix alone cannot exclude an element in the tail.
    if item.is_none()
        && (members.len() > MAX_CHOICES || shape.fixed_array_length(array)? != members.len() as u64)
    {
        return None;
    }
    // Plain elements already use the ordinary disjoint-member transfer.
    let first = *members.first()?;
    if !shape
        .field_descendants(first)
        .into_iter()
        .any(|field| shape.slot_convention(field) == Some(OwnershipConvention::Reference))
        || !members.iter().all(|&member| {
            shape.is_element_slot(member) && must.contains(&MustFact::field_full(member))
        })
    {
        return None;
    }
    Some(
        members
            .iter()
            .map(|&target| MemberGrant {
                loan,
                target,
                parent: None,
            })
            .collect(),
    )
}

/// The field after an index, or after the dereference of a borrowed
/// member. The same path identifies a weak write and a subsequent read.
pub(super) fn member_projection(
    shape: &ContextShape,
    body: &TypedBody,
    id: PlaceId,
) -> Option<Vec<MemberStep>> {
    let place = body.place(id)?;
    let path = shape
        .indexed_field_path(id, place)
        .map(|(_, path)| path)
        .or_else(|| structural_steps_after_dereference(place))?;
    Some(path.into_iter().map(MemberStep::Field).collect())
}

fn grant_source(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    holder: SlotId,
) -> Option<PlaceId> {
    let loans = loans_held_by(may, holder);
    if loans.len() != 1 {
        return None;
    }
    local_borrow_source(shape, body, *loans.first()?)
}

/// Preserve the entire path after the first erased index. A helper can
/// append indices to a field selected in its caller.
pub(super) fn write_projection(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    id: PlaceId,
    array: SlotId,
) -> Vec<MemberStep> {
    let through_grant = || {
        let place = body.place(id)?;
        let suffix = place.projections.strip_prefix(&[Projection::Dereference])?;
        let holder = shape.direct_local_slot(place.base)?;
        if let Some(mut path) = granted_path(shape, may, holder, array) {
            for step in suffix {
                path.push(MemberStep::from_projection(step)?);
            }
            return Some(path);
        }
        if !suffix.is_empty() {
            return None;
        }
        let origin = grant_source(shape, body, may, holder)?;
        member_projection(shape, body, origin)
    };
    member_write_path(shape, body, id, array)
        .or_else(through_grant)
        .or_else(|| member_projection(shape, body, id))
        .unwrap_or_default()
}

/// An array argument can point at a field in a family. Record the
/// complete path while the original grant is still available.
pub(super) fn member_grant(shape: &ContextShape, holder: SlotId, array: SlotId) -> bool {
    !shape.array_paths(array).is_empty()
        && shape
            .array_referents
            .get(&holder)
            .is_some_and(|referent| Some(referent.ty) != shape.array_type(array))
}

/// A missing structural selector need not mean an ambiguous loan.
pub(super) fn independent_array_grant(
    shape: &ContextShape,
    may: &MaySet,
    holder: SlotId,
    array: SlotId,
) -> bool {
    member_grant(shape, holder, array)
        && shape.array_referents[&holder].independent
        && unique_grant(may, holder).is_some_and(|loan| {
            shape.loan_mode(loan) == Some(RefMode::Exclusive) && loan_paths(may, loan).eq([None])
        })
}

enum RecordedPath<'a> {
    Unrecorded,
    Ambiguous,
    Known(&'a [MemberStep]),
}

fn loan_paths(may: &MaySet, loan: LoanRoleId) -> impl Iterator<Item = Option<(TypeId, u32)>> + '_ {
    may.range(MayFact::MemberPath(loan, None)..)
        .map_while(move |fact| match *fact {
            MayFact::MemberPath(id, path) if id == loan => Some(path),
            _ => None,
        })
}

/// Only an unrecorded grant can fall back to its local borrow site.
/// A join can retain several grants or several paths of one grant.
fn recorded_path<'a>(
    shape: &'a ContextShape,
    may: &MaySet,
    holder: SlotId,
    array: SlotId,
) -> RecordedPath<'a> {
    let inner_array = member_grant(shape, holder, array);
    if !inner_array
        && shape.array_paths(array).is_empty()
        && shape.callback_paths(array).is_empty()
        && shape.reference_paths(array).is_empty()
    {
        return RecordedPath::Unrecorded;
    }
    let loans = loans_held_by(may, holder);
    let mut paths = loans.iter().flat_map(|&loan| loan_paths(may, loan));
    let Some(path) = paths.next() else {
        return if inner_array {
            RecordedPath::Ambiguous
        } else {
            RecordedPath::Unrecorded
        };
    };
    if loans.len() != 1 || paths.next().is_some() {
        return RecordedPath::Ambiguous;
    }
    path.filter(|&(ty, _)| shape.array_layout_type(array) == Some(ty))
        .and_then(|(_, index)| shape.grant_paths(array).nth(index as usize))
        .map_or(RecordedPath::Ambiguous, RecordedPath::Known)
}

pub(super) fn unresolved_grant(
    shape: &ContextShape,
    may: &MaySet,
    holder: SlotId,
    array: SlotId,
) -> bool {
    matches!(
        recorded_path(shape, may, holder, array),
        RecordedPath::Ambiguous
    )
}

/// Follow an unambiguous grant chain to its index. Each intervening
/// field reborrow contributes a suffix to the original selector.
fn granted_path(
    shape: &ContextShape,
    may: &MaySet,
    holder: SlotId,
    array: SlotId,
) -> Option<Vec<MemberStep>> {
    match recorded_path(shape, may, holder, array) {
        RecordedPath::Known(path) => return Some(path.to_vec()),
        RecordedPath::Ambiguous => return None,
        RecordedPath::Unrecorded => {}
    }
    let loans = loans_held_by(may, holder);
    let loan = *loans.first().filter(|_| loans.len() == 1)?;
    let mut steps = Vec::new();
    for id in grant_chain(may, loan, array) {
        let Some(member) = shape.indexed_reborrows.get(&id) else {
            continue;
        };
        steps.extend(member.path.iter().rev().copied());
        if !member.through_member {
            steps.reverse();
            return Some(steps);
        }
    }
    None
}

enum ReferenceOrigin {
    Holder { slot: SlotId, suffix: usize },
    Family(SlotId),
}

/// A stored reference starts its own access path. An unknown index
/// selects any holder in the underlying array, even through a slice.
/// Opening a box preserves the enclosing reference's grant.
fn reference_origin(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    id: PlaceId,
) -> Option<ReferenceOrigin> {
    let place = body.place(id)?;
    let (base, start) = place_path_start(shape, place)?;
    let index = (start..place.projections.len()).rev().find(|&i| {
        place.projections[i] == Projection::Dereference
            && dereference_kind(shape, place, i) == Dereference::Reference
    })?;
    let holder = |slot| ReferenceOrigin::Holder {
        slot,
        suffix: index + 1,
    };
    if index == start {
        return Some(holder(base));
    }
    let prefix = crate::mir::Place::new(place.base, place.projections[..index].to_vec());
    if let Some(slot) = resolve_place_path_slot(shape, may, must, &prefix) {
        return Some(holder(slot));
    }
    let family = (start..index)
        .rev()
        .find_map(|i| match place.projections[i] {
            Projection::Index(_) | Projection::IndexCursor(_) => {
                indexed_family(shape, body, may, must, place, i).map(|(array, _)| array)
            }
            _ => None,
        });
    family
        .or_else(|| shape.place_slot(id))
        .map(ReferenceOrigin::Family)
}

/// A reference into a callback family authorizes dispatch. A strong
/// update needs a concrete row to replace its implementation and captures.
pub(super) fn unresolved_reference_update(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    id: PlaceId,
    destructive: bool,
) -> bool {
    match reference_origin(shape, body, may, must, id) {
        None => false,
        Some(ReferenceOrigin::Family(base)) => may.iter().any(|fact| {
            let MayFact::HeldBy(loan, slot, _) = *fact else {
                return false;
            };
            loan_paths(may, loan).next().is_some() && shape.is_in_storage_subtree(slot, base)
        }),
        Some(ReferenceOrigin::Holder { slot, .. }) => intrinsic_reference_targets(may, slot)
            .into_iter()
            .any(|root| match recorded_path(shape, may, slot, root) {
                RecordedPath::Unrecorded => false,
                RecordedPath::Ambiguous => true,
                RecordedPath::Known(path) => destructive && is_callback_path(shape, root, path),
            }),
    }
}

/// Find the index into this particular array. A known row can bring the
/// inner table into scope. An unknown row leaves both selectors in the
/// outer summary. A cursor can supply the row through an earlier grant.
pub(super) fn selected_path(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    id: PlaceId,
    array: SlotId,
) -> Option<Vec<MemberStep>> {
    let place = body.place(id)?;
    let append = |mut prefix: Vec<MemberStep>, start: usize| {
        for (i, step) in place.projections.iter().enumerate().skip(start) {
            // A box shares its payload's slot. A borrowed reference
            // starts a new path in the storage of a different lender.
            if *step == Projection::Dereference
                && matches!(dereference_kind(shape, place, i), Dereference::Box(_))
            {
                continue;
            }
            prefix.push(MemberStep::from_projection(step)?);
        }
        Some(prefix)
    };
    for (position, step) in place.projections.iter().enumerate().rev() {
        if !matches!(step, Projection::Index(_) | Projection::IndexCursor(_)) {
            continue;
        }
        let Some((root, holder)) = indexed_family(shape, body, may, must, place, position) else {
            continue;
        };
        if root != array {
            continue;
        }
        if let Some(h) = holder {
            if let RecordedPath::Known(prefix) = recorded_path(shape, may, h, array) {
                if let Some(ReferenceOrigin::Holder { slot, suffix }) =
                    reference_origin(shape, body, may, must, id)
                {
                    if slot == h && suffix <= position {
                        return append(prefix.to_vec(), suffix);
                    }
                }
            }
            if member_grant(shape, h, array) {
                return append(granted_path(shape, may, h, array)?, position);
            }
        }
        return append(Vec::new(), position + 1);
    }
    // A reference produced by iteration already selects an array element.
    let ReferenceOrigin::Holder { slot, suffix } = reference_origin(shape, body, may, must, id)?
    else {
        return None;
    };
    append(granted_path(shape, may, slot, array)?, suffix)
}

fn is_callback_path(shape: &ContextShape, array: SlotId, path: &[MemberStep]) -> bool {
    shape
        .callback_paths(array)
        .binary_search_by(|candidate| candidate.as_slice().cmp(path))
        .is_ok()
}

/// Keep intermediate field and variant selectors while a reborrow
/// crosses a call. They identify the holders below the selected member.
pub(super) fn resource_path(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    id: PlaceId,
    array: SlotId,
) -> Option<Vec<MemberStep>> {
    if shape.callback_paths(array).is_empty()
        && shape.reference_paths(array).is_empty()
        && shape.array_paths(array).is_empty()
    {
        return None;
    }
    let path = selected_path(shape, body, may, must, id, array)?;
    (shape
        .array_paths(array)
        .iter()
        .any(|candidate| candidate.starts_with(&path))
        || is_callback_path(shape, array, &path)
        || shape.reference_paths(array).binary_search(&path).is_ok())
    .then_some(path)
}

/// Recording a path through a container does not grant permission to
/// replace the container's tasks or other completion handles.
pub(super) fn can_delegate_field(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    id: PlaceId,
    array: SlotId,
) -> bool {
    resource_path(shape, body, may, must, id, array).is_some_and(|path| {
        shape.member_kind(id) == MemberKind::Projected || is_callback_path(shape, array, &path)
    })
}

/// A borrowed enum can be the field of an unknown array element. Discard
/// a branch only if every possible choice excludes the same payload.
pub(super) fn variant_absent(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    id: PlaceId,
    array: SlotId,
    tag: crate::ids::VariantId,
) -> bool {
    if shape.element_summaries(array).is_none()
        && shape.fixed_array_length(array) != Some(shape.field_children(array).len() as u64)
    {
        return false;
    }
    let Some(path) = resource_path(shape, body, may, must, id, array) else {
        return false;
    };
    shape.callback_paths(array).iter().any(|field| {
        if !matches!(field.strip_prefix(path.as_slice()),
            Some([MemberStep::Field(FieldStep::VariantPayload(v, _))]) if *v == tag)
        {
            return false;
        }
        let mut seen = false;
        let mut absent = true;
        shape.visit_array_members(array, field, &mut |slot| {
            seen = true;
            absent &= inactive_payload(shape, must, slot);
        });
        seen && absent
    })
}

/// Dispatch through the selected field only when every reachable state
/// agrees on its path. An empty list reports an unresolved implementation.
pub(in crate::analysis) fn indexed_callables(
    shape: &ContextShape,
    body: &TypedBody,
    input: &AbstractState,
    id: PlaceId,
    array: SlotId,
) -> Option<Vec<SlotId>> {
    if !array_slot(shape, array) {
        return None;
    }
    let mut paths = input.iter().filter_map(|(_, base)| match base {
        BaseState::Reachable { may, must } => {
            Some(selected_path(shape, body, may, must, id, array))
        }
        _ => None,
    });
    let path = paths.next()?;
    if !paths.all(|other| other == path) {
        return Some(Vec::new());
    }
    let path = path?;
    if path.is_empty() {
        return None;
    }
    let mut slots = Vec::new();
    shape.visit_array_members(array, &path, &mut |s| {
        if input
            .iter()
            .filter_map(|(_, base)| base.must())
            .any(|must| !inactive_payload(shape, must, s))
        {
            slots.push(s);
        }
    });
    Some(slots)
}

/// An append through a borrowed member can pin the enclosing array.
/// Recover the path from that grant to the inner element.
pub(super) fn projected_append(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    reference: &ReferenceArgument,
    array: SlotId,
) -> Vec<MemberStep> {
    if shape.element_summaries(array).is_none() && shape.array_paths(array).is_empty() {
        return Vec::new();
    }
    let path = reference.slot.and_then(|holder| {
        granted_path(shape, may, holder, array).or_else(|| {
            let id = grant_source(shape, body, may, holder)?;
            Some(write_projection(shape, body, may, id, array))
        })
    });
    match path {
        Some(mut steps) if !steps.is_empty() => {
            steps.push(MemberStep::Each);
            steps
        }
        _ => Vec::new(),
    }
}

/// A write at an unknown index can reach any prepared element.
/// Each candidate keeps both its original callback and the incoming
/// implementation. No single write can restore all their captures.
pub(super) fn weak_callback_update(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &mut MustSet,
    incoming: SlotId,
    array: SlotId,
    path: &[MemberStep],
) {
    let elements = shape.field_children(array);
    if elements.is_empty()
        || (shape.array_paths(array).is_empty() && shape.callback_paths(array).is_empty())
    {
        return;
    }
    let has_callback = may.iter().any(|fact| match *fact {
        MayFact::Implementation(slot, _) => shape.is_in_storage_subtree(slot, incoming),
        _ => false,
    });
    if !has_callback {
        return;
    }
    let mut updated = must.clone();
    for &element in elements {
        shape.visit_member_sources(element, path, &mut |target| {
            if !shape.is_owned_array_slot(target) && shape.field_children(target).is_empty() {
                copy_holder_facts(may, incoming, target);
                transfer_env_fields(shape, incoming, target, may, &mut updated, false);
            } else {
                copy_element_holders(shape, may, &mut updated, &[incoming], &[], target);
            }
        });
    }
    must.retain(|fact| updated.contains(fact));
}

/// Insert one owned value at a prepared index or into an erased family.
/// The operation leaves all other members and the array handle in place.
pub(super) fn install_array_member(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &mut MustSet,
    item: SlotId,
    array: SlotId,
    element: Option<SlotId>,
    path: &[MemberStep],
) {
    let package = element.unwrap_or(array);
    if element.is_none() {
        weak_callback_update(shape, may, must, item, array, path);
    }
    if let Some(slot) = element {
        transfer_subtree_holder_facts(shape, may, must, item, slot);
        move_field_tree(shape, may, must, item, slot);
        install_field_full(must, slot);
        install_field_storage(shape, must, slot);
    } else if !path.is_empty() {
        let pairs = shape.projected_summary_pairs(item, shape, array, path);
        transfer_erased_holders(shape, may, must, item, array, pairs);
    } else {
        transfer_erased_holder_facts(shape, may, must, item, array);
    }
    transfer_env_fields(shape, item, package, may, must, true);
    // A frame value keeps its body cells as loan holders. Once the
    // frame is stored in the array, those holders must be owned by
    // the array slot so destroying the array ends its frames'
    // internal loans.
    if let Some(schema) = shape.frame_value(item) {
        for child in schema.child_slots.clone() {
            if child != item {
                move_holder_facts(may, child, array, |_| None);
            }
        }
    }
    retarget_self_loans(
        may,
        item,
        array,
        shape.footprint(item),
        shape.footprint(array),
    );
    consume_slot_facts(may, must, item);
}

/// When the whole array loses its length, project each prepared index.
/// A push or an array literal instead supplies one member at a time.
fn erased_holder_pairs(
    shape: &ContextShape,
    source: SlotId,
    destination: SlotId,
) -> Vec<(SlotId, SlotId)> {
    if shape.element_summaries(destination).is_none() {
        return Vec::new();
    }
    if shape.is_owned_array_slot(source)
        && shape.array_depth(source) == shape.array_depth(destination)
    {
        return shape
            .field_children(source)
            .iter()
            .flat_map(|&item| shape.element_summary_pairs(item, shape, destination))
            .collect();
    }
    shape.element_summary_pairs(source, shape, destination)
}

/// A nested array can already have lost its indices. Its summaries hold
/// resources just like indexed fields. The root's own summaries travel
/// separately with the root's environment.
fn member_descendants(shape: &ContextShape, root: SlotId) -> impl Iterator<Item = SlotId> + '_ {
    shape.field_descendants(root).into_iter().flat_map(|field| {
        let summaries = shape
            .element_summaries(field)
            .into_iter()
            .flat_map(|s| s.values().copied());
        std::iter::once(field).chain(summaries)
    })
}

/// Move a value into a slot shared by several possible layouts or indices.
pub(super) fn transfer_erased_holder_facts(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &mut MustSet,
    source: SlotId,
    destination: SlotId,
) {
    let pairs = erased_holder_pairs(shape, source, destination);
    transfer_erased_holders(shape, may, must, source, destination, pairs);
}

pub(super) fn transfer_erased_holders(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &mut MustSet,
    source: SlotId,
    destination: SlotId,
    pairs: Vec<(SlotId, SlotId)>,
) {
    let restrictions = thread::summary(shape, may, must, source);
    for (member, summary) in pairs {
        // An absent variant contributes no captures to the family. Its
        // storage may still be vacant from an earlier loop iteration.
        if inactive_payload(shape, must, member) {
            continue;
        }
        must.remove(&MustFact::InactivePayload(summary));
        thread::clear_restrictions(member, may);
        move_holder_facts(may, member, summary, |prior| {
            thread::retained_shared_loan(shape, source, member, destination, prior)
        });
        transfer_env_fields(shape, member, summary, may, must, true);
    }
    for slot in std::iter::once(source).chain(member_descendants(shape, source)) {
        // Only the public value crosses this boundary. Its structural thread
        // restrictions can differ from those of its private representation.
        thread::clear_restrictions(slot, may);
        move_holder_facts(may, slot, destination, |prior| {
            thread::retained_shared_loan(shape, source, slot, destination, prior)
        });
        if slot != source && shape.is_field_slot(slot) {
            set_array_emptiness(shape, must, slot, |_| false);
            install_field_vacant(must, slot);
        }
    }
    restrictions.introduce(destination, may);
}

/// Join possible dependencies and implementations below a family root onto
/// one selected slot. Constant-index selections resolve to a prepared child and
/// therefore expose only that child's alternatives; a dynamic index keeps the
/// family root and conservatively exposes the union of its members.
pub(super) fn copy_family_value_facts(
    shape: &ContextShape,
    may: &mut MaySet,
    root: SlotId,
    destination: SlotId,
) {
    let family: BTreeSet<SlotId> = std::iter::once(root)
        .chain(shape.field_descendants(root))
        .collect();
    let selected: Vec<_> = may
        .iter()
        .filter_map(|fact| match fact {
            MayFact::Implementation(slot, implementation) if family.contains(slot) => {
                Some(MayFact::implementation(destination, *implementation))
            }
            MayFact::Depends(slot, dependency) if family.contains(slot) => {
                Some(MayFact::depends(destination, *dependency))
            }
            _ => None,
        })
        .collect();
    may.extend(selected);
}

/// A dynamic subscript cannot reach a prepared member before the view.
/// Prepared positions are ordered, but they need not be contiguous.
pub(super) fn members_from(shape: &ContextShape, array: SlotId, start: u64) -> &[SlotId] {
    let children = shape.field_children(array);
    if start == 0 {
        return children;
    }
    let first = children.partition_point(|&child| {
        shape
            .element_slot_index(child)
            .is_some_and(|(_, i)| i < start)
    });
    &children[first..]
}

/// The outer subscript can be unknown even when the inner one is fixed.
/// Follow the suffix in each row instead of copying the row as its item.
pub(super) fn copy_nested_holders(
    shape: &ContextShape,
    body: &TypedBody,
    may: &mut MaySet,
    must: &mut MustSet,
    place: &crate::mir::Place,
    destination: SlotId,
) -> bool {
    let index =
        |step: &Projection| matches!(step, Projection::Index(_) | Projection::IndexCursor(_));
    let path = &place.projections;
    let Some(first) = path.iter().position(index) else {
        return false;
    };
    let tail = &path[first + 1..];
    if !tail.iter().any(index)
        || tail
            .iter()
            .any(|p| !index(p) && structural_step(p).is_none())
    {
        return false;
    }
    let Some((array, holder)) = indexed_family(shape, body, may, must, place, first) else {
        return false;
    };
    let lower = holder
        .and_then(|slot| shape.view_offset(slot, may))
        .unwrap_or(0);
    let mut candidates = vec![array];
    for (position, step) in path.iter().enumerate().skip(first) {
        let mut next = Vec::new();
        for slot in candidates {
            if let Some(field) = project_at(shape, may, place, slot, holder, position) {
                next.push(field);
                continue;
            }
            if !index(step) {
                continue;
            }
            if shape.element_summaries(slot).is_some() {
                let suffix: Vec<_> = path[position + 1..]
                    .iter()
                    .map(|p| structural_step(p).map_or(MemberStep::Each, MemberStep::Field))
                    .collect();
                copy_projection(shape, may, must, slot, destination, &suffix, false);
                continue;
            }
            let start = if position == first { lower } else { 0 };
            next.extend_from_slice(members_from(shape, slot, start));
        }
        candidates = next;
    }
    copy_family_value_facts(shape, may, array, destination);
    copy_family_env_fields(shape, may, must, array, destination);
    copy_element_holders(shape, may, must, &candidates, &[], destination);
    true
}

/// An indexed reference keeps the loans held by the chosen element. An
/// indexed aggregate keeps them in the corresponding payload fields. A
/// dynamic index must join every possible holder, without granting any
/// definite initialization to a particular field.
pub(super) fn copy_element_holders(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &mut MustSet,
    candidates: &[SlotId],
    steps: &[FieldStep],
    destination: SlotId,
) {
    if candidates.is_empty() {
        return;
    }
    let direct = shape.slot_convention(destination) == Some(OwnershipConvention::Reference)
        || shape.is_owned_array_slot(destination);
    let fields = !shape.field_children(destination).is_empty();
    let pending = may
        .iter()
        .filter_map(|fact| match fact {
            MayFact::Outstanding(holder, _) | MayFact::CapturedField(holder, ..) => Some(*holder),
            _ => None,
        })
        .collect::<BTreeSet<_>>();
    if !direct && !fields && pending.is_empty() {
        return;
    }
    let mut copy_item = |from, to| {
        copy_holder_facts(may, from, to);
        transfer_env_fields(shape, from, to, may, must, false);
        // A row can lose its indices here. Use the same field paths as
        // an ordinary move and keep other loans on the array handle.
        if shape.is_owned_array_slot(to) && shape.field_children(to).is_empty() {
            let summaries: BTreeMap<_, _> =
                erased_holder_pairs(shape, from, to).into_iter().collect();
            // An erased array of functions keeps its positional captures
            // on the array itself. A replaced cell can carry a vacancy
            // that the original array did not have.
            let positional = shape.positional_captures(to);
            for child in member_descendants(shape, from) {
                let target = summaries.get(&child).copied().unwrap_or(to);
                copy_holder_facts(may, child, target);
                if target != to || positional {
                    transfer_env_fields(shape, child, target, may, must, false);
                }
            }
        }
    };
    for &candidate in candidates {
        let Some(item) = shape.field_slot_relative(candidate, steps) else {
            continue;
        };
        // A handle without declared fields can itself own a completion
        // obligation or an external loan. Materialize those on the selected
        // item even if the precise element slot disappears at this boundary.
        if direct || pending.contains(&item) {
            copy_item(item, destination);
        }
        if fields {
            for (from, to) in shape.field_pairs(item, destination) {
                copy_item(from, to);
            }
        }
    }
}

/// A move through an unknown index and a removal both select one member.
/// Keep the rest of the family alive. Its vacancy and cardinality describe
/// the array itself, never the item that was just selected.
pub(super) fn copy_selected_member(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &mut MustSet,
    array: SlotId,
    destination: SlotId,
) {
    let selected: Vec<_> = may
        .iter()
        .filter_map(|&fact| match fact {
            MayFact::HeldBy(..)
            | MayFact::ViewOffset(..)
            | MayFact::Outstanding(..)
            | MayFact::CapturedField(..) => holder_fact_at(fact, array, destination, |_| None),
            _ => None,
        })
        .collect();
    may.extend(selected);
    copy_family_value_facts(shape, may, array, destination);
    copy_element_holders(
        shape,
        may,
        must,
        shape.field_children(array),
        &[],
        destination,
    );
    copy_indexed_exclusions(shape, must, array, destination, &[]);
    copy_projected_member(shape, may, must, array, destination, &[]);
    copy_family_env_fields(shape, may, must, array, destination);
}

/// Only a complete index layout describes every selectable element.
/// A prepared prefix alone cannot exclude a variant in the remaining tail.
pub(super) fn copy_indexed_exclusions(
    shape: &ContextShape,
    must: &mut MustSet,
    array: SlotId,
    destination: SlotId,
    prefix: &[FieldStep],
) {
    let candidates = shape.field_children(array);
    if !candidates.is_empty() && shape.fixed_array_length(array) == Some(candidates.len() as u64) {
        for field in shape.field_descendants(destination) {
            if !shape.resource_payloads.contains(&field) {
                continue;
            }
            let Some(path) = shape.relative_field_steps(destination, field) else {
                continue;
            };
            if candidates.iter().all(|&item| {
                shape
                    .field_slot_relative(item, prefix)
                    .and_then(|root| shape.field_slot_relative(root, &path))
                    .is_some_and(|slot| inactive_payload(shape, must, slot))
            }) {
                must.insert(MustFact::InactivePayload(field));
            }
        }
    }
}

/// A borrowed member can pin the whole family. A nested slice may hide
/// outer indices, but the remaining field selectors still restrict the loan.
pub(super) fn copy_projected_member(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &mut MustSet,
    array: SlotId,
    destination: SlotId,
    path: &[MemberStep],
) {
    copy_projection(shape, may, must, array, destination, path, true);
}

/// A helper can receive &rows[i].field. Its projections start inside
/// that field, not at the root of the member. After a join the prefix
/// can be unknown. Keep all matching lenders, but no definite tag.
pub(super) fn copy_borrowed_member(
    shape: &ContextShape,
    body: &TypedBody,
    may: &mut MaySet,
    must: &mut MustSet,
    source: PlaceId,
    array: SlotId,
    destination: SlotId,
) {
    let path = selected_path(shape, body, may, must, source, array);
    let mut project = |path: &[MemberStep], definite| {
        if shape.element_summaries(array).is_some() {
            copy_projection(shape, may, must, array, destination, path, definite);
        } else {
            let mut candidates = Vec::new();
            shape.visit_array_members(array, path, &mut |field| candidates.push(field));
            copy_element_holders(shape, may, must, &candidates, &[], destination);
        }
    };
    if let Some(path) = path {
        project(&path, true);
    } else if !shape.independent_place(source) {
        // A plain value cannot hold a loan. For `*field` the empty
        // suffix would otherwise match every reference in the member.
        let suffix = member_projection(shape, body, source).unwrap_or_default();
        for candidate in shape.reference_paths(array) {
            if candidate.ends_with(&suffix) {
                project(candidate, false);
            }
        }
    }
}

fn copy_projection(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &mut MustSet,
    array: SlotId,
    destination: SlotId,
    path: &[MemberStep],
    definite: bool,
) {
    let Some(fields) = shape.element_summaries(array) else {
        return;
    };
    let reference = |slot| shape.slot_convention(slot) == Some(OwnershipConvention::Reference);
    if reference(destination) {
        for (field, &holder) in fields {
            if field.ends_with(path) && reference(holder) {
                copy_holder_facts(may, holder, destination);
            }
        }
        return;
    }
    // A write through an imported grant can lose its field selector.
    // Preserve all such loans on every candidate field. A loan's numeric
    // identity never indicates the field that contains it.
    let residual = loans_held_by(may, array);
    for (field, summary) in shape.projected_summary_pairs(destination, shape, array, path) {
        if must.contains(&MustFact::InactivePayload(summary)) {
            // Another possible row can still contain this payload.
            if definite {
                must.insert(MustFact::InactivePayload(field));
            }
            continue;
        }
        copy_holder_facts(may, summary, field);
        transfer_env_fields(shape, summary, field, may, must, false);
        if reference(summary) {
            for &loan in &residual {
                inherit_grant(shape, may, array, field, loan);
            }
        }
    }
}

/// Copy the environment fields of every possible family member onto a selected
/// slot. This keeps a dynamic callable selection's capture package available to
/// the call boundary without inventing a single implementation.
pub(super) fn copy_family_env_fields(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &mut MustSet,
    root: SlotId,
    destination: SlotId,
) {
    // A family of records uses the same storage for its member summaries.
    // copy_projected_member and copy_element_holders already routed each
    // resource to its field. Only a callable has positional captures.
    if !shape.positional_captures(destination) {
        return;
    }
    for source in std::iter::once(root).chain(shape.field_descendants(root)) {
        if shape.element_summaries(source).is_none() {
            transfer_env_fields(shape, source, destination, may, must, false);
        }
    }
}
