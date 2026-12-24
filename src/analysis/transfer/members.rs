//! Transfer between precise members and an array with erased indices.
//! An insertion adds to the possible holders. A selection projects the
//! relevant field paths and leaves the unselected members on the array.

use super::*;
use crate::analysis::shape::{MemberStep, OwnershipConvention};
use crate::analysis::thread;

/// On an empty sequence every member has initialized captures and no
/// member inhabits a variant payload. An insertion can weaken either
/// guarantee. At a control-flow join both paths must still establish it.
pub(in crate::analysis) fn empty_summary(shape: &ContextShape, must: &mut MustSet, array: SlotId) {
    fn initialize(shape: &ContextShape, must: &mut MustSet, owner: SlotId) {
        for &field in shape.env_field_slots(owner) {
            must.insert(MustFact::full(field));
            must.remove(&MustFact::vacant(field));
            initialize(shape, must, field);
        }
    }
    if let Some(fields) = shape.element_summaries(array) {
        for (path, &member) in fields {
            if path
                .iter()
                .any(|s| matches!(s, MemberStep::Field(FieldStep::VariantPayload(..))))
            {
                must.insert(MustFact::InactivePayload(member));
            }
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
    source: Option<SlotId>,
    array: SlotId,
    prefix: &[MemberStep],
    before: &MustSet,
    after: &mut MustSet,
) {
    let can_activate = |path: &[MemberStep]| {
        let Some(source) = source else { return true };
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

/// A reference to a field can be stored in a temporary before assignment.
/// A unique local grant still identifies the field in the original member.
pub(super) fn write_projection(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    id: PlaceId,
) -> Vec<MemberStep> {
    let original = body
        .place(id)
        .filter(|p| p.projections == [Projection::Dereference])
        .and_then(|p| shape.direct_local_slot(p.base))
        .and_then(|holder| grant_source(shape, body, may, holder));
    member_projection(shape, body, original.unwrap_or(id)).unwrap_or_default()
}

/// An append through a borrowed member can pin the enclosing array.
/// Recover the path from that grant to the inner element.
pub(super) fn projected_append(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    reference: &ReferenceArgument,
    array: SlotId,
) -> Vec<MemberStep> {
    if shape.element_summaries(array).is_none() {
        return Vec::new();
    }
    let path = reference.slot.and_then(|holder| {
        let id = grant_source(shape, body, may, holder)?;
        let source = body.place(id)?;
        if resolve_place_path_slot(shape, may, must, source) == Some(array) {
            return None;
        }
        member_projection(shape, body, id)
    });
    match path {
        Some(mut steps) if !steps.is_empty() => {
            steps.push(MemberStep::Each);
            steps
        }
        _ => Vec::new(),
    }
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
            for child in member_descendants(shape, from) {
                let target = summaries.get(&child).copied().unwrap_or(to);
                copy_holder_facts(may, child, target);
                if target != to {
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
            MayFact::HeldBy(..) | MayFact::Outstanding(..) | MayFact::CapturedField(..) => {
                holder_fact_at(fact, array, destination, |_| None)
            }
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
    // Only a complete index layout describes every selectable element.
    // A prepared prefix alone cannot exclude a variant in the remaining tail.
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
                    .field_slot_relative(item, &path)
                    .is_some_and(|slot| inactive_payload(shape, must, slot))
            }) {
                must.insert(MustFact::InactivePayload(field));
            }
        }
    }
    copy_projected_member(shape, may, must, array, destination, &[]);
    copy_family_env_fields(shape, may, must, array, destination);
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
            must.insert(MustFact::InactivePayload(field));
            continue;
        }
        copy_holder_facts(may, summary, field);
        transfer_env_fields(shape, summary, field, may, must, false);
        if reference(summary) {
            may.extend(residual.iter().map(|&loan| MayFact::held_by(loan, field)));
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
    for source in std::iter::once(root).chain(shape.field_descendants(root)) {
        transfer_env_fields(shape, source, destination, may, must, false);
    }
}
