//! Permissions for disjoint portions of one sequence.
//!
//! Compare each live loan's original selection with the current operation.
//! The check confers no rights on the container or on a later operation.

use super::*;
use crate::mir::{BindingMutability, LocalRole, Place};

fn interval(shape: &ContextShape, selection: &Projection) -> Option<(u64, u64)> {
    match *selection {
        Projection::Index(index) => {
            let start = shape.constant_local(index)?;
            Some((start, start.checked_add(1)?))
        }
        Projection::Subslice { start, end } => Some((
            match start {
                Some(id) => shape.constant_local(id)?,
                None => 0,
            },
            match end {
                Some(id) => shape.constant_local(id)?,
                None => u64::MAX,
            },
        )),
        _ => None,
    }
}

fn separated(
    shape: &ContextShape,
    body: &TypedBody,
    root: SlotId,
    loan: LoanRoleId,
    (point, id): (ProgramPoint, PlaceId),
    current: &Place,
) -> bool {
    let Some((origin, source)) = local_borrow_site(shape, body, loan) else {
        return false;
    };
    let Some(previous) = body.place(source).filter(|p| p.base == current.base) else {
        return false;
    };
    // Slices of two distinct owned fields can both pin the same record.
    if let Some(field) = sliced_array_field(shape, root, current) {
        return sliced_array_field(shape, root, previous).is_some_and(|other| field != other);
    }
    let (Some((left, prefix)), Some((right, other))) = (
        previous.projections.split_last(),
        current.projections.split_last(),
    ) else {
        return false;
    };
    if prefix != other || !matches!(prefix, [] | [Projection::Dereference]) {
        return false;
    }
    if shape.proofs().disjoint.contains(&(origin, point, id)) {
        return true;
    }
    // A local view can start at a different offset on the next iteration.
    // Only the point-specific proof above rules out intervening back edges.
    if !prefix.is_empty()
        && !body
            .local(current.base)
            .is_some_and(|d| d.role == LocalRole::Parameter)
    {
        return false;
    }
    matches!((interval(shape, left), interval(shape, right)),
        (Some((a, b)), Some((c, d))) if b <= c || d <= a)
}

pub(super) fn siblings(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    site: (ProgramPoint, PlaceId),
    (target, holder): (SlotId, Option<SlotId>),
    mode: RefMode,
) -> Option<BTreeSet<LoanRoleId>> {
    let place = body.place(site.1)?;
    if !matches!(
        place.projections.last(),
        Some(Projection::Index(_) | Projection::Subslice { .. })
    ) {
        return None;
    }
    let base = shape.direct_local_slot(place.base)?;
    let (root, parent) = if let Some(holder) = holder {
        // Relative bounds are comparable only on the same stable descriptor.
        if holder != base
            || !body
                .local(place.base)
                .is_some_and(|d| d.binding_mutability == BindingMutability::Immutable)
        {
            return None;
        }
        let mut grants = holder_loans(shape, may, holder).into_iter();
        let loan = grants.next()?;
        if grants.next().is_some()
            || shape.loan_mode(loan) != Some(RefMode::Exclusive)
            || !may.contains(&MayFact::live_loan(loan))
            || !may.contains(&MayFact::targets(loan, target))
        {
            return None;
        }
        (target, Some(loan))
    } else {
        if !shape.slot_writable(base)
            || (target != base
                && !(shape.is_element_slot(target) && shape.field_parent(target) == Some(base)))
        {
            return None;
        }
        (base, None)
    };

    let mut found = BTreeSet::new();
    for fact in may {
        let MayFact::Targets(loan, other) = *fact else {
            continue;
        };
        if Some(loan) == parent || !may.contains(&MayFact::live_loan(loan)) {
            continue;
        }
        if mode == RefMode::Shared
            && shape.loan_mode(loan) == Some(RefMode::Shared)
            && !may.contains(&MayFact::SuspendsExclusive(loan))
        {
            continue;
        }
        if !slot_is_in_subtree(shape, other, root) && !slot_is_in_subtree(shape, root, other) {
            continue;
        }
        if parent.is_some_and(|p| !may.contains(&MayFact::parent(loan, p)))
            || !separated(shape, body, root, loan, site, place)
        {
            return None;
        }
        found.insert(loan);
    }
    (!found.is_empty()).then_some(found)
}

/// The result of a reborrow is a subset of its source view. Keep its
/// separation from other views even when the original descriptor dies.
pub(super) fn record(
    shape: &ContextShape,
    may: &MaySet,
    must: &mut MustSet,
    parent: Option<SlotId>,
    destination: SlotId,
    siblings: Option<&BTreeSet<LoanRoleId>>,
) {
    if let Some(parent) = parent {
        let inherited: Vec<_> = must
            .iter()
            .filter_map(|&fact| match fact {
                MustFact::Separate(left, right) if left == parent => Some(right),
                MustFact::Separate(left, right) if right == parent => Some(left),
                _ => None,
            })
            .collect();
        for other in inherited {
            if other != destination {
                must.insert(MustFact::separate(destination, other));
            }
        }
    }
    let Some(siblings) = siblings else { return };
    for &fact in may {
        let MayFact::HeldBy(loan, holder, _) = fact else {
            continue;
        };
        if siblings.contains(&loan)
            && holder != destination
            && must.contains(&MustFact::full(holder))
            && shape.slot_convention(holder)
                == Some(crate::analysis::OwnershipConvention::Reference)
            && loans_held_by(may, holder).len() == 1
        {
            must.insert(MustFact::separate(destination, holder));
        }
    }
}

/// A static loan role can describe multiple occurrences. Check all of
/// its holders before using a separation fact to authorize an access.
pub(super) fn separate_from(
    may: &MaySet,
    must: &MustSet,
    holder: SlotId,
    loan: LoanRoleId,
) -> bool {
    let mut found = false;
    for &fact in may {
        if let MayFact::HeldBy(id, other, _) = fact {
            if id == loan {
                if !must.contains(&MustFact::separate(holder, other)) {
                    return false;
                }
                found = true;
            }
        }
    }
    found
}

pub(super) fn permits(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    site: (ProgramPoint, PlaceId),
    resolved: (SlotId, Option<SlotId>),
    mode: RefMode,
) -> bool {
    siblings(shape, body, may, site, resolved, mode).is_some()
}
