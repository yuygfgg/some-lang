//! Exact append positions and empty arrays in a family of records.
//!
//! The root position counts elements. Each inner path denotes an array
//! that is empty in every element. A write can preserve a proven path
//! or invalidate it for all possible destinations.

use super::*;

/// An empty array satisfies every guarantee about its members.
/// Keep each guarantee separately so the ordinary must-set intersection
/// handles a join between e.g. [] and [[]] (every row is still empty).
fn empty_at(slot: SlotId, index: u32) -> MustFact {
    if index == 0 {
        MustFact::EmptyArray(slot)
    } else {
        MustFact::EmptyArraysAt(slot, index)
    }
}

/// Resolve a family guarantee to the corresponding array in one member.
/// After the first inner array, its own path table describes the suffix.
pub(super) fn member_path_fact(
    shape: &ContextShape,
    mut item: SlotId,
    path: &[MemberStep],
) -> Option<MustFact> {
    for (i, step) in path.iter().enumerate() {
        match *step {
            MemberStep::Field(field) => item = shape.field_child(item, field)?,
            MemberStep::Each => {
                let index = shape
                    .array_paths(item)
                    .iter()
                    .position(|p| *p == path[i + 1..])?;
                return Some(MustFact::EmptyArraysAt(item, index as u32 + 1));
            }
        }
    }
    shape
        .is_owned_array_slot(item)
        .then_some(MustFact::EmptyArray(item))
}

/// A selected member inherits only the facts true of every element.
/// The outer array's own length never describes the selected value.
pub(super) fn select_empty_arrays(
    shape: &ContextShape,
    must: &mut MustSet,
    array: SlotId,
    member: SlotId,
) {
    for (index, path) in shape.array_paths(array).iter().enumerate() {
        if !must.contains(&MustFact::EmptyArraysAt(array, index as u32 + 1)) {
            continue;
        }
        if let Some(fact) = member_path_fact(shape, member, path) {
            must.insert(fact);
            if let MustFact::EmptyArray(field) = fact {
                members::empty_summary(shape, must, field);
            }
        }
    }
}

fn append_positions(slot: SlotId) -> std::ops::RangeInclusive<MustFact> {
    MustFact::AppendPosition(slot, 0)..=MustFact::AppendPosition(slot, u64::MAX)
}

/// Ordinary joins intersect the must sets. A component that coalesces
/// several caller slots must also agree on one position.
pub(in crate::analysis) fn append_position(must: &MustSet, slot: SlotId) -> Option<u64> {
    let mut position = must.contains(&MustFact::EmptyArray(slot)).then_some(0);
    for &fact in must.details().range(append_positions(slot)) {
        let MustFact::AppendPosition(_, index) = fact else {
            continue;
        };
        if position.replace(index).is_some_and(|old| old != index) {
            return None;
        }
    }
    position
}

pub(in crate::analysis) fn forget_append_position(must: &mut MustSet, slot: SlotId) {
    while let Some(&fact) = must.details().range(append_positions(slot)).next() {
        must.remove(&fact);
    }
}

/// Track exact lengths only within the finite prefix of prepared slots.
/// The end of that prefix still matters when a remove shortens the array.
pub(in crate::analysis) fn remember_position(
    shape: &ContextShape,
    must: &mut MustSet,
    slot: SlotId,
    position: Option<u64>,
) {
    if let Some(index) = position {
        if shape.element_child(slot, index.saturating_sub(1)).is_some() {
            must.insert(MustFact::AppendPosition(slot, index));
        }
    }
}

/// A position outside the current length has no backing cell.
pub(in crate::analysis) fn absent_member(
    shape: &ContextShape,
    must: &MustSet,
    slot: SlotId,
) -> bool {
    std::iter::successors(Some(slot), |&s| shape.field_parent(s)).any(|s| {
        shape.element_slot_index(s).is_some_and(|(array, index)| {
            append_position(must, array).is_some_and(|length| index >= length)
        })
    })
}

pub(super) fn set_array_emptiness(
    shape: &ContextShape,
    must: &mut MustSet,
    slot: SlotId,
    empty: impl Fn(u32) -> bool,
) {
    if shape.is_owned_array_slot(slot) {
        forget_append_position(must, slot);
    }
    for index in 0..shape.array_path_count(slot) {
        if empty(index) {
            must.insert(empty_at(slot, index));
            if index == 0 {
                members::empty_summary(shape, must, slot);
            }
        } else {
            must.remove(&empty_at(slot, index));
        }
    }
}

pub(super) fn move_array_emptiness(
    shape: &ContextShape,
    must: &mut MustSet,
    source: SlotId,
    destination: SlotId,
) {
    if source == destination || shape.array_path_count(destination) == 0 {
        return;
    }
    if shape.is_owned_array_slot(destination) {
        let position = append_position(must, source);
        forget_append_position(must, source);
        forget_append_position(must, destination);
        remember_position(shape, must, destination, position);
    }
    for index in 0..shape.array_path_count(destination) {
        if must.remove(&empty_at(source, index))
            && (index == 0
                || shape.array_paths(source).get(index as usize - 1)
                    == shape.array_paths(destination).get(index as usize - 1))
        {
            must.insert(empty_at(destination, index));
            if index == 0 {
                members::empty_summary(shape, must, destination);
            }
        } else {
            must.remove(&empty_at(destination, index));
        }
    }
}

/// Only a projection rooted at this family identifies a member path.
/// A reborrow can omit outer fields or indices. Forget all paths then.
pub(super) fn member_write_path(
    shape: &ContextShape,
    body: &TypedBody,
    place: PlaceId,
    array: SlotId,
) -> Option<Vec<MemberStep>> {
    let place = body.place(place)?;
    let mut root = shape.direct_local_slot(place.base)?;
    let mut steps = place.projections.iter();
    for step in steps.by_ref() {
        if matches!(step, Projection::Index(_) | Projection::IndexCursor(_)) {
            if root != array {
                return None;
            }
            return steps.map(MemberStep::from_projection).collect();
        }
        root = shape.field_child(root, structural_step(step)?)?;
    }
    None
}

/// Replacing one part of a member only affects guarantees below it.
/// A known incoming array can preserve a guarantee, but cannot establish
/// one for the other elements.
pub(super) fn weaken_array_paths(
    shape: &ContextShape,
    must: &mut MustSet,
    array: SlotId,
    prefix: &[MemberStep],
    incoming: Option<(&MustSet, SlotId)>,
) {
    for (index, path) in shape.array_paths(array).iter().enumerate() {
        let fact = MustFact::EmptyArraysAt(array, index as u32 + 1);
        let Some(tail) = path.strip_prefix(prefix) else {
            continue;
        };
        if must.contains(&fact)
            && !incoming.is_some_and(|(before, source)| {
                member_path_fact(shape, source, tail).is_some_and(|f| before.contains(&f))
            })
        {
            must.remove(&fact);
        }
    }
}

pub(super) fn invalidate_parent_arrays(
    shape: &ContextShape,
    must: &mut MustSet,
    slot: SlotId,
    incoming: Option<(&MustSet, SlotId)>,
) {
    let mut current = slot;
    while let Some(parent) = shape.field_parent(current) {
        if !shape.array_paths(parent).is_empty() {
            let steps = shape.relative_field_steps(parent, slot).unwrap_or_default();
            let prefix = steps
                .into_iter()
                .skip(1)
                .map(|step| match step {
                    FieldStep::Element(_) => MemberStep::Each,
                    step => MemberStep::Field(step),
                })
                .collect::<Vec<_>>();
            weaken_array_paths(shape, must, parent, &prefix, incoming);
        }
        current = parent;
    }
}

/// Move definite emptiness with a whole handle, including a payload such as
/// Result::Ok(xs). A dynamic cursor can only use a fact true of every member.
pub(super) fn update_array_emptiness(
    shape: &ContextShape,
    body: &TypedBody,
    kind: &OperationKind,
    write_target: Option<SlotId>,
    may: &MaySet,
    input: &MustSet,
    must: &mut MustSet,
) {
    let whole = |id| {
        let place = body.place(id)?;
        let slot = shape.slot_for_place(id, place)?;
        if selects_whole_slot(shape, body, id, slot) {
            return Some(slot);
        }
        // Resolve the grant before the move can change its target.
        // A complete array handle and a distinct array field of a borrowed
        // record both have an exact slot. A family summary does not.
        let [Projection::Dereference, fields @ ..] = place.projections.as_slice() else {
            return None;
        };
        let holder = shape.direct_local_slot(place.base)?;
        if fields.is_empty() {
            shape.array_referents.get(&holder)?;
            let target = resolve_place_path_slot(shape, may, input, place)?;
            return whole_array_grant(shape, may, holder, target).then_some(target);
        }
        if !shape.non_handle_references.contains(&holder)
            || fields.iter().any(|step| structural_step(step).is_none())
        {
            return None;
        }
        let field = resolve_place_path_slot(shape, may, input, place)?;
        (shape.array_layout_type(field)? == shape.place_value_type(id)?).then_some(field)
    };
    match *kind {
        OperationKind::Construct {
            kind: AggregateKind::Array { .. } | AggregateKind::InlineArray { .. },
            ref fields,
            destination,
        } => {
            if let Some(slot) = whole(destination) {
                set_array_emptiness(shape, must, slot, |index| {
                    if index == 0 {
                        return fields.is_empty() && shape.is_owned_array_slot(slot);
                    }
                    let path = &shape.array_paths(slot)[index as usize - 1];
                    fields.iter().all(|field| {
                        field
                            .as_local()
                            .and_then(|x| shape.direct_local_slot(x))
                            .and_then(|x| member_path_fact(shape, x, path))
                            .is_some_and(|fact| input.contains(&fact))
                    })
                });
                if shape.is_owned_array_slot(slot) {
                    remember_position(shape, must, slot, Some(fields.len() as u64));
                }
            }
        }
        OperationKind::Store {
            destination,
            incoming,
        } => {
            if let Some(slot) = shape.direct_local_slot(destination) {
                if let Some(from) = incoming.as_local().and_then(|x| shape.direct_local_slot(x)) {
                    move_array_emptiness(shape, must, from, slot);
                } else {
                    set_array_emptiness(shape, must, slot, |_| false);
                }
            }
        }
        OperationKind::Move {
            source,
            destination,
        } => {
            let Some(slot) = write_target else { return };
            let cursor = body
                .place(source)
                .and_then(|p| match p.projections.as_slice() {
                    [Projection::IndexCursor(_) | Projection::Index(_)] => {
                        shape.direct_local_slot(p.base)
                    }
                    _ => None,
                });
            if !array_slot(shape, slot) && !shape.is_field_slot(slot) && cursor.is_none() {
                return;
            }
            let from = whole(source);
            let incoming = from.map(|x| (input, x));
            if shape.is_field_slot(slot) {
                invalidate_parent_arrays(shape, must, slot, incoming);
            }
            if coarse_array_member(shape, body, destination, slot) {
                if let Some(path) =
                    members::selected_path(shape, body, may, input, destination, slot)
                {
                    weaken_array_paths(shape, must, slot, &path, incoming);
                } else {
                    set_array_emptiness(shape, must, slot, |_| false);
                }
                for field in shape.field_descendants(slot) {
                    set_array_emptiness(shape, must, field, |_| false);
                }
                return;
            }
            if let Some(from) = from {
                if whole(destination) == Some(slot) {
                    move_array_emptiness(shape, must, from, slot);
                    return;
                }
            }
            set_array_emptiness(shape, must, slot, |_| false);
            if let Some(array) = cursor.filter(|_| whole(destination).is_some()) {
                select_empty_arrays(shape, must, array, slot);
            }
        }
        _ => {}
    }
}
