//! An exclusive element reference retains the position selected by the
//! caller. Moving a field through it leaves that field vacant until a
//! write through the same grant restores the same path.
use super::*;

fn through_holder<'a>(
    shape: &ContextShape,
    body: &'a TypedBody,
    source: PlaceId,
    holder: SlotId,
) -> Option<&'a [Projection]> {
    let path = &body.places[source];
    if shape.direct_local_slot(path.base) != Some(holder)
        || shape.slot_convention(holder) != Some(OwnershipConvention::Reference)
    {
        return None;
    }
    path.projections.strip_prefix(&[Projection::Dereference])
}

pub(super) fn selected(
    shape: &ContextShape,
    body: &TypedBody,
    source: PlaceId,
    holder: SlotId,
) -> bool {
    through_holder(shape, body, source, holder)
        .is_some_and(|path| path.iter().all(|s| structural_step(s).is_some()))
}

/// A compound update can introduce a short reborrow of a scalar
/// field. Follow the unique grant chain back to the selected member.
fn element_grant(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    grant: LoanRoleId,
    target: SlotId,
) -> Option<(LoanRoleId, ProgramPoint)> {
    for loan in grant_chain(may, grant, target) {
        if !may.contains(&MayFact::live_loan(loan))
            || pending(may).any(|(_, pending, _, _)| pending == loan)
        {
            return None;
        }
        let (at, source) = local_borrow_site(shape, body, loan)?;
        match body.places[source].projections.as_slice() {
            [Projection::Index(_)] if shape.independent_place(source) => return Some((loan, at)),
            [Projection::Dereference, fields @ ..]
                if shape.scalar_projections.contains(&source)
                    && fields.iter().all(|s| structural_step(s).is_some()) => {}
            _ => return None,
        }
    }
    None
}

/// A move of a disjoint sibling can make an owner partial without
/// changing the element behind this grant. An inner index belongs to
/// the selected element and cannot identify a vacancy in the owner.
pub(super) fn covers_read(
    shape: &ContextShape,
    body: &TypedBody,
    (may, must): (&MaySet, &MustSet),
    place: PlaceId,
    (target, holder): (SlotId, Option<SlotId>),
) -> bool {
    let Some(holder) = holder else { return false };
    if !array_slot(shape, target) && !shape.is_element_slot(target) {
        return false;
    }
    let Some(path) = through_holder(shape, body, place, holder) else {
        return false;
    };
    if !shape.independent_place(place)
        || !must.contains(&MustFact::full(holder))
        || !slot_may_hold_value(must, target)
    {
        return false;
    }
    if let Some((array, index)) = shape.element_slot_index(target) {
        if may.contains(&MayFact::family_member_moved(
            array,
            FamilyMemberKey::Constant(index),
        )) {
            return false;
        }
    }
    let structural = path.iter().all(|s| structural_step(s).is_some());
    let grants = loans_held_by(may, holder);
    for &grant in &grants {
        let Some((origin, at)) = element_grant(shape, body, may, grant, target) else {
            return false;
        };
        // Structural moves have explicit restoration records. A nested
        // array or box must stay complete throughout the grant.
        if structural || shape.loan_mode(origin) == Some(RefMode::Shared) {
            continue;
        }
        let Some(OperationKind::Borrow { destination, .. }) =
            body.operation_at(at).map(|op| &op.kind)
        else {
            return false;
        };
        if !borrow_feeds_only(shape, body, at, *destination, GrantUse::PreserveMember) {
            return false;
        }
    }
    !grants.is_empty()
}

/// A move or explicit drop through a descriptor must leave a vacancy
/// that only the same exclusive grant can repair.
pub(super) fn vacancy_grant(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    source: PlaceId,
    root: SlotId,
    holder: SlotId,
) -> Option<LoanRoleId> {
    let mut grants = holder_loans(shape, may, holder);
    if grants.len() != 1 {
        return None;
    }
    let grant = *grants.first()?;
    include_parent_loans(may, &mut grants);
    // A split leaves other exclusive grants on the same sequence root.
    // Each grant outside this chain must select a disjoint region.
    if loans_targeting(may, root)
        .difference(&grants)
        .any(|&other| !regions::separate_from(may, must, holder, other))
        || !reference_target_full(shape, must, root)
        || subtree_has_hole_except(shape, must, may, root, |key| {
            sibling(body, grant, source, key)
        })
        || !can_take_member(shape, may, must, root, Some(holder))
    {
        return None;
    }
    Some(grant)
}

/// Only the move rule can split resource holders from the array or
/// prove that another pending move selected a disjoint field.
pub(super) fn source(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    id: PlaceId,
) -> Option<(SlotId, Option<SlotId>)> {
    if shape.member_kind(id) == MemberKind::Opaque {
        return None;
    }
    let place = &body.places[id];
    let holder = shape.direct_local_slot(place.base)?;
    if !selected(shape, body, id, holder) {
        return None;
    }
    let root = dereference_target_slot(shape, may, must, holder, Dereference::Reference).ok()?;
    array_slot(shape, root).then_some((root, Some(holder)))
}

/// Grant paths are sorted and include each prefix. Only the leaves hold
/// resources. In particular, a box need not add a step to this path.
fn leaves(paths: &[Vec<MemberStep>]) -> impl Iterator<Item = &[MemberStep]> {
    paths.iter().enumerate().filter_map(|(i, path)| {
        (!paths.get(i + 1).is_some_and(|next| next.starts_with(path))).then_some(path.as_slice())
    })
}

/// A selection moves one member. The other members can still hold the
/// same loans and implementations, so retain the alternatives on the array.
pub(super) fn take_resources(
    shape: &ContextShape,
    body: &TypedBody,
    may: &mut MaySet,
    must: &mut MustSet,
    source: PlaceId,
    array: SlotId,
    destination: SlotId,
) -> bool {
    let Some(prefix) = members::selected_path(shape, body, may, must, source, array) else {
        return false;
    };
    // A move through a member grant inherits exclusions proved for
    // every row. Otherwise a take from an all-None family can invent Some.
    if shape.element_summaries(array).is_some() {
        for (field, summary) in shape.projected_summary_pairs(destination, shape, array, &prefix) {
            if must.contains(&MustFact::InactivePayload(summary)) {
                must.insert(MustFact::InactivePayload(field));
            }
        }
    } else if let Some(fields) = prefix
        .iter()
        .map(|step| step.field())
        .collect::<Option<Vec<_>>>()
    {
        members::copy_indexed_exclusions(shape, must, array, destination, &fields);
    }
    let mut found = false;
    let references = leaves(shape.reference_paths(array)).map(|path| (path, false));
    let callbacks = leaves(shape.callback_paths(array)).map(|path| (path, true));
    for (path, callback) in references.chain(callbacks) {
        let Some(tail) = path.strip_prefix(prefix.as_slice()) else {
            continue;
        };
        let Some(target) = tail.iter().try_fold(destination, |slot, step| {
            shape.field_child(slot, step.field()?)
        }) else {
            return false;
        };
        let mut matched = false;
        shape.visit_array_members(array, path, &mut |holder| {
            matched = true;
            if !members::inactive_payload(shape, must, holder) {
                copy_holder_facts(may, holder, target);
                if callback {
                    transfer_env_fields(shape, holder, target, may, must, false);
                }
            }
        });
        if !matched {
            return false;
        }
        if !callback {
            for loan in loans_held_by(may, array) {
                inherit_grant(shape, may, array, target, loan);
            }
        }
        found = true;
    }
    found
}

pub(super) fn pending(
    may: &MaySet,
) -> impl Iterator<Item = (SlotId, LoanRoleId, BodyId, PlaceId)> + '_ {
    may.range(MayFact::FamilyMemberMoved(SlotId::from_u32(0), FamilyMemberKey::Constant(0))..)
        .filter_map(|fact| match *fact {
            MayFact::FamilyMemberMoved(root, FamilyMemberKey::Borrowed(grant, body, path)) => {
                Some((root, grant, body, path))
            }
            _ => None,
        })
}

pub(super) fn vacant(body: &TypedBody, may: &MaySet, place: PlaceId) -> bool {
    pending(may)
        .any(|(_, _, scope, source)| scope == body.id && body.place(source) == body.place(place))
}

/// A different field of the same record cannot overlap the vacancy.
/// A prefix of the path can expose the entire incomplete record.
fn separate(left: &crate::mir::Place, right: &crate::mir::Place) -> bool {
    let first_difference = left
        .iter_projections()
        .zip(right.iter_projections())
        .find(|(a, b)| a != b);
    matches!(
        first_difference,
        Some(
            (Projection::Field(_), Projection::Field(_))
                | (Projection::TupleField(_), Projection::TupleField(_))
        )
    )
}

/// Only vacancies reached through this same descriptor can use its
/// field selectors to prove disjointness.
pub(super) fn sibling(
    body: &TypedBody,
    grant: LoanRoleId,
    source: PlaceId,
    key: FamilyMemberKey,
) -> bool {
    let FamilyMemberKey::Borrowed(other, scope, prior) = key else {
        return false;
    };
    grant == other
        && scope == body.id
        && body.places[source].base == body.places[prior].base
        && separate(&body.places[source], &body.places[prior])
}

/// Allow independent sibling reads and writes. Keep the descriptor pinned
/// until the same grant restores the original field on every path.
pub(super) fn check_access(
    shape: &ContextShape,
    body: &TypedBody,
    kind: &OperationKind,
    may: &MaySet,
) -> Result<Option<(SlotId, SlotId)>, FailureReason> {
    let mut target = None;
    for (root, grant, scope, source) in pending(may) {
        if scope != body.id {
            continue;
        }
        let prior = &body.places[source];
        if !operation_mentions_local(body, kind, prior.base) {
            continue;
        }
        let denied = || {
            FailureReason::new(
                Code::VacancyViolation,
                "restore the moved field before using the borrowed member",
            )
            .with_check(Requirement::Restoration, CheckOutcome::Unproven)
            .with_declaration(body, source)
        };
        let Some(holder) = shape.direct_local_slot(prior.base) else {
            return Err(denied());
        };
        if holder_loans(shape, may, holder) != BTreeSet::from([grant])
            || !may.targets(grant).eq([root])
        {
            return Err(denied());
        }
        match *kind {
            OperationKind::Copy { source, .. } if body.places[source].base == prior.base => {
                if !shape.independent_place(source) || !separate(prior, &body.places[source]) {
                    return Err(denied());
                }
            }
            OperationKind::Move { source, .. } if body.places[source].base == prior.base => {
                if !selected(shape, body, source, holder) || !separate(prior, &body.places[source])
                {
                    return Err(denied());
                }
            }
            OperationKind::Move { .. }
            | OperationKind::Copy { .. }
            | OperationKind::Drop {
                reason: CleanupReason::AssignmentOverwrite,
                ..
            } => {}
            _ => return Err(denied()),
        }
        let destination = assignment_destination(kind).ok_or_else(denied)?;
        let place = &body.places[destination];
        if place.base != prior.base {
            continue;
        }
        // Another pending path can be repaired first. An ordinary
        // sibling overwrite still needs an independent value.
        let sibling_write = selected(shape, body, destination, holder)
            && separate(prior, place)
            && (shape.independent_place(destination) || vacant(body, may, destination));
        if (place != prior && !sibling_write) || target.is_some_and(|slot| slot != (root, holder)) {
            return Err(denied());
        }
        target = Some((root, holder));
    }
    Ok(target)
}

pub(super) fn restore(body: &TypedBody, may: &mut MaySet, root: SlotId, destination: PlaceId) {
    let repaired: Vec<_> = pending(may)
        .filter(|&(array, _, scope, source)| {
            scope == body.id && array == root && body.place(source) == body.place(destination)
        })
        .collect();
    for (_, grant, scope, source) in repaired {
        may.remove(&MayFact::family_member_moved(
            root,
            FamilyMemberKey::Borrowed(grant, scope, source),
        ));
    }
}
