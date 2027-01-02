//! Resolve evidence at the operation that needs it. No claim changes
//! the incoming set of loans or the recorded vacancies.

use super::*;
use crate::mir::{Assumption, AssumptionKind, LocalRole};

fn invalid(claim: &Assumption, outcome: CheckOutcome, message: &'static str) -> FailureReason {
    FailureReason::new(Code::FalseAssumption, message)
        .with_check(Requirement::Assumption { kind: claim.kind }, outcome)
        .with_origin(claim.span, "assumption supplied here")
}

fn claim_at(body: &TypedBody, point: ProgramPoint, kind: AssumptionKind) -> Option<&Assumption> {
    body.operation_at(point)?.assumption(kind)
}

/// A local guarantee of presence is sufficient only if the ordinary
/// transfer can account for every resource in the selected value.
fn independent_owner(
    shape: &ContextShape,
    path: &crate::mir::Place,
    may: &MaySet,
    source: PlaceId,
    target: SlotId,
) -> Option<SlotId> {
    if !matches!(path.projections.as_slice(), [Projection::Index(_)])
        || !shape.independent_place(source)
    {
        return None;
    }
    let root = shape.direct_local_slot(path.base)?;
    if !array_slot(shape, root) || (target != root && shape.field_parent(target) != Some(root)) {
        return None;
    }
    let outstanding = may.iter().any(|fact| match *fact {
        MayFact::FamilyMemberMoved(slot, FamilyMemberKey::Borrowed(..))
        | MayFact::CursorMemberMoved(slot, _) => slot == root,
        _ => false,
    });
    (!outstanding).then_some(root)
}

/// A successful check of one owned element can establish its presence
/// without establishing that of any sibling. A borrowed vacancy also
/// carries a restoration obligation, which this claim cannot discharge.
pub(super) fn element(
    shape: &ContextShape,
    body: &TypedBody,
    (may, must): (&MaySet, &MustSet),
    (point, source): (ProgramPoint, PlaceId),
    target: SlotId,
) -> TransferResult<bool> {
    let path = &body.places[source];
    let claim = claim_at(body, point, AssumptionKind::Initialized);
    if path.is_direct() {
        return Ok(false);
    }
    let conflict = selected_vacancy(shape, body, may, must, source, target);
    let array = independent_owner(shape, path, may, source, target);
    let Some(root) = array else {
        if let Some(claim) = claim {
            return Err(invalid(
                claim, CheckOutcome::Unsupported,
                "`assume_initialized` cannot supply references, callbacks, or outstanding obligations for an array element",
            ).into());
        }
        return if conflict.is_some() {
            Err(Rejection::unproven(Requirement::Initialized))
        } else {
            Ok(false)
        };
    };
    if absent_member(shape, must, target) {
        return Err(Rejection::unavailable(must, target));
    }
    if !slot_initialized(shape, must, root) && !partial_inline_owner(shape, must, root) {
        // A statement about a cell cannot supply a missing owner.
        return if conflict.is_some() || claim.is_some() {
            Err(Rejection::unavailable(must, root))
        } else {
            Ok(false)
        };
    }
    let Some(key) = conflict else {
        return Ok(true);
    };
    let taken = shape
        .scalar_facts()
        .vacant_elements
        .get(&(point, source))
        .copied();
    let vacant = taken.is_some()
        || (shape.is_element_slot(target) && must.contains(&MustFact::field_vacant(target)));
    if let Some(claim) = claim {
        if vacant {
            let mut error = invalid(
                claim,
                CheckOutcome::Violated,
                "the selected element is uninitialized",
            );
            if let Some((span, label)) =
                taken.and_then(|(at, _)| diagnostics::vacancy_origin(body, at))
            {
                error = error.with_origin(span, label);
            }
            return Err(error.into());
        }
        return Ok(true);
    }
    // Index temporaries record the earlier evaluation. An imported
    // family or a merged vacancy need not have a local witness.
    let previous = taken
        .map(|(_, index)| index)
        .or(match key {
            FamilyMemberKey::Dynamic(index) => Some(index),
            _ => None,
        })
        .and_then(|id| body.local(id))
        .filter(|decl| decl.role == LocalRole::Temporary)
        .map(|decl| decl.source.primary);
    let requirement = Requirement::ElementInitialized { previous };
    Err(if vacant {
        Rejection::violated(requirement)
    } else {
        Rejection::unproven(requirement)
    })
}

fn binding(shape: &ContextShape, body: &TypedBody, slot: SlotId) -> Option<LocalId> {
    shape.direct_locals().iter().find_map(|(&id, &candidate)| {
        (candidate == slot
            && body
                .local(id)
                .is_some_and(|decl| matches!(decl.role, LocalRole::Binding | LocalRole::Parameter)))
        .then_some(id)
    })
}

struct Anchor {
    binding: LocalId,
    loan: LoanRoleId,
    overlaps: bool,
}

/// A site may stand for multiple simultaneous borrows. The holder must
/// identify this occurrence in both directions. A copy, a suspended child,
/// or an alternative holder cannot inherit a claim about a different value.
fn anchor(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    loan: LoanRoleId,
    (point, place): (ProgramPoint, PlaceId),
) -> Option<Anchor> {
    let holder = may.holders(loan).next()?;
    if !may.contains(&MayFact::live_loan(loan))
        || !must.contains(&MustFact::full(holder))
        || shape.slot_convention(holder) != Some(OwnershipConvention::Reference)
        || may.holders(loan).any(|other| other != holder)
        || loans_held_by(may, holder).len() != 1
        || may.targets(loan).count() != 1
    {
        return None;
    }
    let (origin, previous) = local_borrow_site(shape, body, loan)?;
    let earlier = body.place(previous)?;
    let current = body.place(place)?;
    if point == origin
        || earlier.base != current.base
        || earlier.projections.len() != current.projections.len()
    {
        return None;
    }
    let base = shape.direct_local_slot(current.base)?;
    let target = may.targets(loan).next()?;
    if earlier.projections.len() == 1 {
        if base != target && shape.field_parent(target) != Some(base) {
            return None;
        }
    } else if !regions::stable_view(shape, body, current.base)
        || !holder_loans(shape, may, base)
            .iter()
            .any(|&parent| may.contains(&MayFact::parent(loan, parent)))
    {
        return None;
    }

    let left = earlier.sequence_selection()?;
    let right = current.sequence_selection()?;
    let overlaps = shape
        .scalar_facts()
        .overlapping
        .contains(&(origin, point, place))
        || regions::constant_overlap(shape, left, right) == Some(true);
    Some(Anchor {
        binding: binding(shape, body, holder)?,
        loan,
        overlaps,
    })
}

/// Validate each named operand even if ordinary analysis already proved
/// separation. An anchor can discharge only its own comparison with the new
/// selection. Nothing here relates two of the older selections to each other.
fn separate_loans(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    site: (ProgramPoint, PlaceId),
    claim: &Assumption,
    missing: &mut BTreeSet<LoanRoleId>,
) -> TransferResult<()> {
    for &binding in &claim.anchors {
        let selected = shape
            .direct_local_slot(binding)
            .and_then(|holder| loans_held_by(may, holder).first().copied())
            .and_then(|loan| anchor(shape, body, may, must, loan, site))
            .filter(|a| a.binding == binding)
            .ok_or_else(|| {
                invalid(
                    claim,
                    CheckOutcome::Unresolved,
                    "each `assume_disjoint` binding must hold one live borrow from this sequence",
                )
            })?;
        if selected.overlaps {
            return Err(invalid(
                claim,
                CheckOutcome::Violated,
                "these two selections overlap whenever the access succeeds",
            )
            .with_loan(shape, body, selected.loan)
            .into());
        }
        missing.remove(&selected.loan);
    }
    Ok(())
}

pub(super) fn comparisons(
    shape: &ContextShape,
    body: &TypedBody,
    (may, must): (&MaySet, &MustSet),
    site: (ProgramPoint, PlaceId),
    resolved: (SlotId, Option<SlotId>),
    access: regions::Access,
) -> TransferResult<regions::Comparisons> {
    let mut comparisons =
        regions::compare_siblings(shape, body, (may, must), site, resolved, access)
            .unwrap_or_default();
    if let Some(claim) = claim_at(body, site.0, AssumptionKind::Disjoint) {
        separate_loans(
            shape,
            body,
            may,
            must,
            site,
            claim,
            &mut comparisons.missing,
        )?;
    }
    Ok(comparisons)
}

pub(super) fn separation_failure(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    site: (ProgramPoint, PlaceId),
    access: diagnostics::Access,
    missing: &BTreeSet<LoanRoleId>,
) -> Rejection {
    let Some(&first) = missing.first() else {
        return Rejection::unproven(match access {
            diagnostics::Access::Read | diagnostics::Access::Borrow(RefMode::Shared) => {
                Requirement::ReadPermission
            }
            diagnostics::Access::Move => Requirement::NoConflictingLoan,
            _ => Requirement::WritePermission,
        });
    };
    let conflict = |loan, anchors, outcome| {
        diagnostics::borrow_conflict(shape, body, loan, access)
            .with_check(Requirement::Disjoint { anchors }, outcome)
            .into()
    };
    let mut anchors = Vec::with_capacity(missing.len());
    for &loan in missing {
        if let Some(selected) = anchor(shape, body, may, must, loan, site) {
            if selected.overlaps {
                return conflict(loan, vec![selected.binding], CheckOutcome::Violated);
            }
            anchors.push(selected.binding);
        }
    }
    if anchors.len() != missing.len() {
        return Rejection::unproven(Requirement::NoConflictingLoan);
    }
    anchors.sort_unstable();
    conflict(first, anchors, CheckOutcome::Unproven)
}

/// An assignment can check the same pair of selections as a borrow.
/// Report the actual competitors, but do not attach a claim to the
/// overwrite cleanup or to the incoming value.
pub(super) fn require_disjoint_write(
    shape: &ContextShape,
    body: &TypedBody,
    (may, must): (&MaySet, &MustSet),
    site: (ProgramPoint, PlaceId),
    resolved: (SlotId, Option<SlotId>),
) -> TransferResult<()> {
    let Some(comparisons) = regions::compare_siblings(
        shape,
        body,
        (may, must),
        site,
        resolved,
        regions::Access::Write,
    ) else {
        return Err(Rejection::unproven(Requirement::WritePermission));
    };
    if comparisons.confirmed().is_none() {
        return Err(separation_failure(
            shape,
            body,
            may,
            must,
            site,
            diagnostics::Access::Write,
            &comparisons.missing,
        ));
    }
    Ok(())
}

/// Resolve a slice selection without granting access to its owner. Every
/// alternative has to identify a live local allocation and its own loan.
/// A name cannot select between two different subranges of one allocation.
struct SliceSources {
    holder: SlotId,
    owners: BTreeMap<LocalId, SlotId>,
}

impl SliceSources {
    fn collect(
        shape: &ContextShape,
        body: &TypedBody,
        may: &MaySet,
        must: &MustSet,
        source: PlaceId,
        mode: RefMode,
    ) -> Option<Self> {
        let element = *shape.scalar_slice_selections.get(&source)?;
        let holder = shape.direct_local_slot(body.place(source)?.base)?;
        if !must.contains(&MustFact::full(holder))
            || !must.contains(&MustFact::can_read(holder))
            || shape.slot_convention(holder) != Some(OwnershipConvention::Reference)
        {
            return None;
        }
        let mut owners = BTreeMap::new();
        for loan in loans_held_by(may, holder) {
            let target = may.targets(loan).next()?;
            if !may.contains(&MayFact::live_loan(loan))
                || may.targets(loan).nth(1).is_some()
                || !shape.is_owned_array_slot(target)
                || shape.field_parent(target).is_some()
                || !slot_initialized(shape, must, target)
                || shape.sequence_element(target)? != element
                || (mode == RefMode::Exclusive && shape.loan_mode(loan)? != RefMode::Exclusive)
            {
                return None;
            }
            let (_, from) = local_borrow_site(shape, body, loan)?;
            let original = body.place(from)?;
            // The descriptor comes from a direct array slice. A handle
            // move can change the target slot but never the allocation.
            // Consult the current loan target, not the original binding.
            if !matches!(
                original.projections.as_slice(),
                [Projection::Subslice { .. }]
            ) || !shape.is_owned_array_slot(shape.direct_local_slot(original.base)?)
                || owners
                    .insert(binding(shape, body, target)?, target)
                    .is_some()
            {
                return None;
            }
        }
        if let Some(known) = regions::root(must, holder) {
            owners.retain(|_, slot| *slot == known);
        }
        (!owners.is_empty()).then_some(Self { holder, owners })
    }
}

pub(super) fn target(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    source: PlaceId,
    mode: RefMode,
    claim: &Assumption,
) -> TransferResult<(SlotId, SlotId)> {
    debug_assert_eq!(claim.kind, AssumptionKind::Target);
    let choices = SliceSources::collect(shape, body, may, must, source, mode).ok_or_else(|| {
        invalid(
            claim,
            CheckOutcome::Unsupported,
            "`assume_target` requires live slice grants from distinct local arrays",
        )
    })?;
    let [binding] = claim.anchors.as_ref() else {
        return Err(Rejection::missing_transfer());
    };
    let Some(&owner) = choices.owners.get(binding) else {
        // A later predecessor can add this target to the joined input.
        // The solver must settle the obligation before publishing success.
        return Err(Rejection::PendingTarget(invalid(
            claim,
            CheckOutcome::Unresolved,
            "the named array is not a possible source of this slice",
        )));
    };
    Ok((owner, choices.holder))
}

pub(super) fn unresolved_selection(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    source: PlaceId,
    mode: RefMode,
) -> Rejection {
    if let Some(choices) = SliceSources::collect(shape, body, may, must, source, mode) {
        if choices.owners.len() > 1 {
            let candidates = choices.owners.into_keys().collect();
            return Rejection::Check(CheckEvidence::new(
                Requirement::Target { candidates },
                CheckOutcome::Unresolved,
            ));
        }
    }
    Rejection::unproven(Requirement::LiveDescriptor)
}
