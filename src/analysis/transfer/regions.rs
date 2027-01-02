//! Permissions for disjoint portions of one sequence.
//!
//! Compare each live loan's original selection with the current operation.
//! The check confers no rights on the container or on a later operation.

use super::*;
use crate::analysis::shape::LoanOriginSite;
use crate::mir::symbolic::RegionSite;
use crate::mir::{BindingMutability, LocalRole, Place};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Access {
    Read,
    Write,
    Take,
}

impl From<RefMode> for Access {
    fn from(mode: RefMode) -> Self {
        match mode {
            RefMode::Shared => Self::Read,
            RefMode::Exclusive => Self::Write,
        }
    }
}

pub(super) fn stable_view(shape: &ContextShape, body: &TypedBody, local: LocalId) -> bool {
    shape.stable_views.contains(&local)
        || body
            .local(local)
            .is_some_and(|decl| decl.binding_mutability == BindingMutability::Immutable)
}

fn bounds(shape: &ContextShape, selection: &Projection) -> Option<(u64, Option<u64>)> {
    match *selection {
        Projection::Index(index) => {
            let start = shape.constant_local(index)?;
            Some((start, Some(start.checked_add(1)?)))
        }
        Projection::Subslice { start, end } => Some((
            match start {
                Some(id) => shape.constant_local(id)?,
                None => 0,
            },
            match end {
                Some(id) => Some(shape.constant_local(id)?),
                None => None,
            },
        )),
        _ => None,
    }
}

/// Two suffixes of an unknown-length sequence can both be empty.
/// A known end, however, has to fit for the selection to succeed.
pub(super) fn constant_overlap(
    shape: &ContextShape,
    left: &Projection,
    right: &Projection,
) -> Option<bool> {
    let (a, b) = bounds(shape, left)?;
    let (c, d) = bounds(shape, right)?;
    let (end_a, end_c) = (b.unwrap_or(u64::MAX), d.unwrap_or(u64::MAX));
    if a == end_a || c == end_c || end_a <= c || end_c <= a {
        return Some(false);
    }
    (b.is_some() || d.is_some()).then_some(true)
}

/// A reference can name either a sequence or one of its members. A slice
/// of an owned field stays in that field. Never cross a stored reference.
fn member_fields(place: &Place) -> Option<(bool, &[Projection])> {
    let path = place
        .projections
        .strip_prefix(&[Projection::Dereference])
        .unwrap_or(&place.projections);
    let (indexed, tail) = match path {
        [Projection::Index(_), tail @ ..] => (true, tail),
        _ => (false, path),
    };
    let fields = match tail {
        [fields @ .., Projection::Subslice { .. }] => fields,
        _ => tail,
    };
    (!fields.is_empty()
        && fields
            .iter()
            .all(|p| matches!(p, Projection::Field(_) | Projection::TupleField(_))))
    .then_some((indexed, fields))
}

fn separated(
    shape: &ContextShape,
    body: &TypedBody,
    loan: LoanRoleId,
    (point, id): (ProgramPoint, PlaceId),
    current: &Place,
) -> bool {
    let proved = |site| shape.scalar_facts().disjoint.contains(&(site, point, id));
    let Some((origin, source)) = local_borrow_site(shape, body, loan) else {
        // Imported loans can name the same point in a different body.
        // Only trust the output role allocated here for this split.
        let Some(site) = shape
            .loan_origin(loan)
            .and_then(|id| shape.loan_origin_site(id))
        else {
            return false;
        };
        return match *site {
            LoanOriginSite::SplitAtPrefix(at) => shape
                .split_at_roles(at)
                .is_some_and(|roles| roles.prefix_loan == loan && proved(RegionSite::Prefix(at))),
            LoanOriginSite::SplitAtSuffix(at) => shape
                .split_at_roles(at)
                .is_some_and(|roles| roles.suffix_loan == loan && proved(RegionSite::Suffix(at))),
            _ => false,
        };
    };
    // The point-specific proof compares evaluated bounds in one coordinate
    // system. A reborrow can have a different local base from its owner.
    if proved(RegionSite::Borrow(origin)) {
        return true;
    }
    let Some(previous) = body.place(source).filter(|p| p.base == current.base) else {
        return false;
    };
    // The indices may be equal. Only a differing field selector proves
    // separation. A prefix still overlaps all of its descendants.
    if let Some((indexed, fields)) = member_fields(current) {
        return member_fields(previous).is_some_and(|(other, path)| {
            indexed == other && fields.iter().zip(path).any(|(a, b)| a != b)
        });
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
    // A local view can start at a different offset on the next iteration.
    // Only the point-specific proof above rules out intervening back edges.
    if !prefix.is_empty()
        && !body
            .local(current.base)
            .is_some_and(|d| d.role == LocalRole::Parameter)
    {
        return false;
    }
    constant_overlap(shape, left, right) == Some(false)
}

pub(super) fn siblings(
    shape: &ContextShape,
    body: &TypedBody,
    facts: (&MaySet, &MustSet),
    site: (ProgramPoint, PlaceId),
    resolved: (SlotId, Option<SlotId>),
    access: Access,
) -> Option<BTreeSet<LoanRoleId>> {
    let comparisons = compare_siblings(shape, body, facts, site, resolved, access)?;
    comparisons.missing.is_empty().then_some(comparisons.loans)
}

/// The result of checking one selection against its live competitors.
/// A new holder can inherit separation only after every comparison succeeds.
#[derive(Default)]
pub(super) struct Comparisons {
    loans: BTreeSet<LoanRoleId>,
    pub(super) missing: BTreeSet<LoanRoleId>,
}

impl Comparisons {
    pub(super) fn confirmed(&self) -> Option<&BTreeSet<LoanRoleId>> {
        (!self.loans.is_empty() && self.missing.is_empty()).then_some(&self.loans)
    }

    pub(super) fn into_confirmed(self) -> BTreeSet<LoanRoleId> {
        if self.missing.is_empty() {
            self.loans
        } else {
            BTreeSet::new()
        }
    }
}

/// A missing comparison is useful evidence only when the sibling rule
/// applies. An unsupported access path cannot use a separation assumption.
pub(super) fn compare_siblings(
    shape: &ContextShape,
    body: &TypedBody,
    (may, must): (&MaySet, &MustSet),
    site: (ProgramPoint, PlaceId),
    (target, holder): (SlotId, Option<SlotId>),
    access: Access,
) -> Option<Comparisons> {
    let place = body.place(site.1)?;
    // A suspended parent can delegate another field. This proof gives
    // the parent no permission to read, overwrite or move that field.
    let delegate = matches!(body.operation_at(site.0).map(|op| &op.kind),
        Some(OperationKind::Borrow { source, .. }) if *source == site.1)
        && member_fields(place).is_some();
    match place.projections.last() {
        Some(Projection::Index(_)) => {}
        Some(Projection::Subslice { .. }) if access != Access::Take => {}
        _ if delegate => {}
        _ => return None,
    }
    let base = shape.direct_local_slot(place.base)?;
    let (root, parent) = if let Some(holder) = holder {
        // Relative bounds are comparable only on the same stable descriptor.
        if holder != base || !stable_view(shape, body, place.base) {
            return None;
        }
        // A validated owner choice resolves one grant for this operation.
        // Keep the other grants in the state and in the conflict scan below.
        let chosen = body
            .operation_at(site.0)
            .and_then(|op| op.assumption(crate::mir::AssumptionKind::Target))
            .is_some();
        let mut grants = holder_loans(shape, may, holder)
            .into_iter()
            .filter(|&loan| !chosen || may.contains(&MayFact::targets(loan, target)));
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
        // Taking an owned element leaves a hole. The binding need not be
        // mutable, but the move must still prove ownership and initialization.
        if (!shape.slot_writable(base) && access != Access::Take)
            || (target != base
                && !(shape.is_element_slot(target) && shape.field_parent(target) == Some(base)))
        {
            return None;
        }
        (base, None)
    };

    let mut comparisons = Comparisons::default();
    for fact in may {
        let (MayFact::Targets(loan, other) | MayFact::Suspends(loan, other)) = *fact else {
            continue;
        };
        if Some(loan) == parent || !may.contains(&MayFact::live_loan(loan)) {
            continue;
        }
        if access == Access::Read
            && shape.loan_mode(loan) == Some(RefMode::Shared)
            && !may.contains(&MayFact::SuspendsExclusive(loan))
        {
            continue;
        }
        if !slot_is_in_subtree(shape, other, root) && !slot_is_in_subtree(shape, root, other) {
            continue;
        }
        // A selection stays inside its source view. A grant already
        // separate from that entire view needs no relative index proof.
        // Check every holder, just as for direct access through this view.
        if holder.is_some_and(|h| separate_from(may, must, h, loan)) {
            continue;
        }
        // A slice can itself be a reborrow. Its exclusive ancestors grant
        // access to this view; only competing loans need a separation proof.
        if slot_is_in_subtree(shape, root, other)
            && shape.loan_mode(loan) == Some(RefMode::Exclusive)
            && parent.is_some_and(|p| {
                unique_grants(may, p).any(|id| id == loan) && !loan_descends_from(may, loan, p)
            })
        {
            continue;
        }
        // A loan can select a payload of an already delegated field.
        // Compare the original field borrow against its sibling. Every
        // reborrow must remain on that one unambiguous grant chain.
        let mut sibling = loan;
        if let Some(grant) = parent {
            if delegate {
                sibling = unique_grants(may, loan)
                    .take_while(|id| may.contains(&MayFact::targets(*id, root)))
                    .find(|id| may.contains(&MayFact::parent(*id, grant)))?;
            } else if !may.contains(&MayFact::parent(loan, grant)) {
                return None;
            }
        }
        if !separated(shape, body, sibling, site, place) {
            comparisons.missing.insert(loan);
        }
        comparisons.loans.insert(loan);
    }
    (!comparisons.loans.is_empty()).then_some(comparisons)
}

/// Only distinct top-level arrays prove disjoint storage by identity.
/// A field or a projected element can name part of another such root.
pub(super) fn record_root(shape: &ContextShape, must: &mut MustSet, holder: SlotId, root: SlotId) {
    if array_slot(shape, root) && shape.field_parent(root).is_none() {
        must.insert(MustFact::ViewRoot(holder, root));
    }
}

pub(super) fn root(must: &MustSet, holder: SlotId) -> Option<SlotId> {
    let mut roots = must
        .details()
        .range(MustFact::ViewRoot(holder, SlotId::from_u32(0))..)
        .map_while(|fact| match *fact {
            MustFact::ViewRoot(slot, root) if slot == holder => Some(root),
            _ => None,
        });
    let target = roots.next()?;
    roots.next().is_none().then_some(target)
}

/// A role collects the lenders of every instance. Only a definite
/// holder-to-root relation can narrow this set after a join.
pub(super) fn targets(
    must: &MustSet,
    holder: SlotId,
    mut targets: BTreeSet<SlotId>,
) -> BTreeSet<SlotId> {
    if targets.len() > 1 {
        if let Some(target) = root(must, holder).filter(|t| targets.contains(t)) {
            targets.retain(|&candidate| candidate == target);
        }
    }
    targets
}

/// A helper can return views of two different arrays at the same site.
/// Releasing the last instance for one array frees its storage even if
/// another instance of the role survives. A child or an unknown holder
/// still requires all possible lenders.
pub(super) fn release_root(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &MustSet,
    holder: SlotId,
) -> Option<SlotId> {
    let owner = root(must, holder)?;
    let grants = loans_held_by(may, holder);
    let &loan = grants.first().filter(|_| grants.len() == 1)?;
    if !may.contains(&MayFact::targets(loan, owner))
        || may.targets(loan).nth(1).is_none()
        || may.suspensions(loan).next().is_some()
        || may
            .iter()
            .any(|f| matches!(f, MayFact::Parent(_, parent) if *parent == loan))
        || !may
            .holders(loan)
            .all(|other| other == holder || root(must, other).is_some_and(|target| target != owner))
        || !reference_target_full(shape, must, owner)
        || subtree_has_hole(shape, must, may, owner)
    {
        return None;
    }
    may.remove(&MayFact::targets(loan, owner));
    for &storage in shape.footprint(owner) {
        may.remove(&MayFact::needs_address(loan, storage));
    }
    Some(owner)
}

pub(super) fn peers(must: &MustSet, holder: SlotId) -> impl Iterator<Item = SlotId> + '_ {
    must.details().iter().filter_map(move |&fact| match fact {
        MustFact::Separate(left, right) if left == holder => Some(right),
        MustFact::Separate(left, right) if right == holder => Some(left),
        _ => None,
    })
}

/// One task handle represents all of its child's captures. A view
/// remains separate only if every captured grant excludes it.
pub(super) fn outside_captures(
    may: &MaySet,
    must: &MustSet,
    captures: &BTreeSet<SlotId>,
) -> Vec<SlotId> {
    let holders = may
        .iter()
        .filter_map(|&fact| match fact {
            MayFact::HeldBy(_, slot, _) if captures.contains(&slot) => Some(slot),
            _ => None,
        })
        .collect::<Vec<_>>();
    common_peers(must, &holders)
        .filter(|other| !captures.contains(other))
        .collect()
}

/// Return the views that are disjoint from every input.
pub(super) fn common_peers<'a>(
    must: &'a MustSet,
    holders: &'a [SlotId],
) -> impl Iterator<Item = SlotId> + 'a {
    holders
        .first()
        .into_iter()
        .flat_map(|&first| peers(must, first))
        .filter(|&other| {
            holders
                .iter()
                .all(|&h| must.contains(&MustFact::separate(h, other)))
        })
}

/// The result of a reborrow is a subset of its source view. Keep its
/// separation from other views even when the original descriptor dies.
pub(super) fn inherit(must: &mut MustSet, parent: SlotId, destination: SlotId) {
    let inherited: Vec<_> = peers(must, parent).collect();
    for other in inherited {
        if other != destination {
            must.insert(MustFact::separate(destination, other));
        }
    }
}

pub(super) fn record(
    shape: &ContextShape,
    may: &MaySet,
    must: &mut MustSet,
    parent: Option<SlotId>,
    destination: SlotId,
    siblings: Option<&BTreeSet<LoanRoleId>>,
) {
    if let Some(parent) = parent {
        inherit(must, parent, destination);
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
pub(in crate::analysis) fn separate_from(
    may: &MaySet,
    must: &MustSet,
    holder: SlotId,
    loan: LoanRoleId,
) -> bool {
    let mut found = false;
    for other in may.holders(loan) {
        if !must.contains(&MustFact::separate(holder, other))
            && !matches!((root(must, holder), root(must, other)), (Some(a), Some(b)) if a != b)
        {
            return false;
        }
        found = true;
    }
    found
}

pub(super) fn permits(
    shape: &ContextShape,
    body: &TypedBody,
    facts: (&MaySet, &MustSet),
    site: (ProgramPoint, PlaceId),
    resolved: (SlotId, Option<SlotId>),
    access: impl Into<Access>,
) -> bool {
    siblings(shape, body, facts, site, resolved, access.into()).is_some()
}
