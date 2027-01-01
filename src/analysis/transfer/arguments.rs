//! Inspect intrinsic inputs before the transfer consumes any of them.
//! Constants have no holder. A grant can identify several potential lenders.

use super::*;

pub(super) struct ReferenceArgument {
    pub(super) slot: Option<SlotId>,
    pub(super) targets: BTreeSet<SlotId>,
}

impl ReferenceArgument {
    pub(super) fn holder(&self) -> TransferResult<SlotId> {
        self.slot
            .ok_or_else(|| Rejection::unproven(Requirement::LiveDescriptor))
    }

    pub(super) fn unique_target(&self) -> TransferResult<SlotId> {
        let mut choices = self.targets.iter();
        let Some(&target) = choices.next() else {
            return Err(Rejection::unproven(Requirement::LiveDescriptor));
        };
        if choices.next().is_some() {
            return Err(Rejection::unresolved(Requirement::LiveDescriptor));
        }
        Ok(target)
    }
}

/// The call owns a value argument or controls its package. An immediate
/// constant is already usable and needs no slot cleanup.
pub(super) fn value(
    shape: &ContextShape,
    argument: &CallArgument,
    must: &MustSet,
) -> TransferResult<Option<SlotId>> {
    let Operand::Local(local) = argument.operand else {
        return Ok(None);
    };
    let slot = shape
        .direct_local_slot(local)
        .ok_or_else(Rejection::missing_transfer)?;
    if !must.contains(&MustFact::full(slot)) {
        return Err(Rejection::unavailable(must, slot));
    }
    if !must.contains(&MustFact::can_read(slot)) {
        return Err(Rejection::unproven(Requirement::ReadPermission));
    }
    if !must.contains(&MustFact::owns(slot)) && !must.contains(&MustFact::controls_package(slot)) {
        return Err(Rejection::unproven(Requirement::Ownership));
    }
    Ok(Some(slot))
}

/// A transfer of the whole package requires a concrete holder.
pub(super) fn owned(
    shape: &ContextShape,
    argument: &CallArgument,
    must: &MustSet,
) -> TransferResult<SlotId> {
    value(shape, argument, must)?.ok_or_else(|| Rejection::unproven(Requirement::Ownership))
}

/// Check access first. Array edits can have special rules for a grant
/// whose exact member path is unknown.
pub(super) fn access(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    argument: &CallArgument,
    mode: RefMode,
) -> TransferResult<ReferenceArgument> {
    let Some(slot) = value(shape, argument, must)? else {
        if mode == RefMode::Exclusive {
            return Err(Rejection::violated(Requirement::WritePermission));
        }
        return Ok(ReferenceArgument {
            slot: None,
            targets: BTreeSet::new(),
        });
    };
    let targets = intrinsic_reference_targets(may, must, slot);
    for &target in &targets {
        if !slot_initialized(shape, must, target) {
            return Err(Rejection::unavailable(must, target));
        }
        match mode {
            RefMode::Shared => {
                if !read_authorized(shape, may, must, target, Some(slot)) {
                    return Err(Rejection::unproven(Requirement::ReadPermission));
                }
            }
            RefMode::Exclusive => {
                if !slot_owns(shape, must, target) {
                    return Err(Rejection::unproven(Requirement::Ownership));
                }
                // The argument's loan supplies write authority after the
                // original exclusive borrow suspended the lender.
                if !write_authorized(shape, may, must, target, Some(slot)) {
                    return Err(Rejection::unproven(Requirement::WritePermission));
                }
            }
        }
    }
    Ok(ReferenceArgument {
        slot: Some(slot),
        targets,
    })
}

pub(super) fn reference(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    argument: &CallArgument,
    mode: RefMode,
) -> TransferResult<ReferenceArgument> {
    let reference = access(shape, may, must, argument, mode)?;
    if mode == RefMode::Exclusive {
        let holder = reference.holder()?;
        if reference
            .targets
            .iter()
            .any(|&target| members::unresolved_grant(shape, may, holder, target))
        {
            return Err(Rejection::unresolved(Requirement::LiveDescriptor));
        }
    }
    Ok(reference)
}

/// Reading the length only requires access to the descriptor. A vacant
/// array element does not prevent this observation.
pub(super) fn length(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    argument: &CallArgument,
) -> TransferResult<ReferenceArgument> {
    if let Ok(input) = reference(shape, may, must, argument, RefMode::Shared) {
        return Ok(input);
    }
    let slot = owned(shape, argument, must)?;
    let targets = intrinsic_reference_targets(may, must, slot);
    if targets
        .iter()
        .any(|&target| !sequence_metadata_readable(shape, may, must, target, Some(slot)))
    {
        return Err(Rejection::unproven(Requirement::ReadPermission));
    }
    Ok(ReferenceArgument {
        slot: Some(slot),
        targets,
    })
}

pub(super) fn consume(
    shape: &ContextShape,
    argument: &CallArgument,
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    let Some(slot) = value(shape, argument, must)? else {
        return Ok(());
    };
    if let Some(mode) = argument.convention.reference_mode() {
        for target in intrinsic_reference_targets(may, must, slot) {
            if !must.contains(&MustFact::full(target)) {
                return Err(Rejection::unavailable(must, target));
            }
            let (access, requirement) = match mode {
                RefMode::Shared => (MustFact::can_read(target), Requirement::ReadPermission),
                RefMode::Exclusive => (MustFact::can_write(target), Requirement::WritePermission),
            };
            if !must.contains(&access) {
                return Err(Rejection::unproven(requirement));
            }
        }
    }
    for member in subtree_slots(shape, slot) {
        consume_slot_facts(may, must, member);
    }
    Ok(())
}
