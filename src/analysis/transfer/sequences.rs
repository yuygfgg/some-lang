//! Permission transfers for ordinary slices, strided views and lane cursors.
//! Selection preserves a grant. Splitting delegates two disjoint grants.
//! Recombination preserves the inputs on the failure edge.

use super::*;

pub(super) fn select(
    shape: &ContextShape,
    body: &TypedBody,
    mode: RefMode,
    arguments: &[CallArgument],
    destination: PlaceId,
    may: &mut MaySet,
    must: &mut MustSet,
) -> bool {
    let Some((source, indices)) = arguments.split_first() else {
        return false;
    };
    let Some(reference) = inspect_reference_argument(shape, may, must, source, mode) else {
        return false;
    };
    let Some(result) = slot_for_place(shape, body, destination) else {
        return false;
    };
    for index in indices {
        if !consume_intrinsic_argument(shape, index, may, must) {
            return false;
        }
    }
    if let Some(input) = reference.slot {
        regions::inherit(must, input, result);
        if let Some(root) = single_reference_target(&reference) {
            regions::record_root(shape, must, result, root);
        }
        if mode == RefMode::Shared && !shape.slot_is_temporary(input) {
            copy_holder_facts(may, input, result);
        } else {
            move_holder_facts(may, input, result, |_| None);
            consume_slot_facts(may, must, input);
        }
        // Index zero of a one-item projection can select any element
        // of the original sequence. Discard its physical offset.
        for loan in loans_held_by(may, result) {
            may.insert(MayFact::ViewOffset(loan, result, body.id, None));
        }
    }
    install_reserved_slot(must, result, true);
    true
}

pub(super) fn split(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    arguments: &[CallArgument],
    destination: PlaceId,
    may: &mut MaySet,
    must: &mut MustSet,
) -> bool {
    let boundary = match (shape.intrinsic_kind(point), arguments) {
        (Some(IntrinsicKind::SplitLane), [_]) => None,
        (_, [_, arg]) => {
            let Some(boundary) = inspect_value_argument(shape, arg, must) else {
                return false;
            };
            boundary
        }
        _ => return false,
    };
    let Some(roles) = shape.split_at_roles(point).copied() else {
        return false;
    };
    let Some(reference) =
        inspect_reference_argument(shape, may, must, &arguments[0], RefMode::Exclusive)
    else {
        return false;
    };
    let Some(target) = single_reference_target(&reference) else {
        return false;
    };
    let Some(input) = reference.slot else {
        return false;
    };
    let Some(result) = slot_for_place(shape, body, destination) else {
        return false;
    };

    // The input reference is consumed. Its source/lender facts are handed to
    // the two fixed output loans. Other instances of its role can outlive
    // this split when a helper returns multiple disjoint views. The reserved
    // output roles are reused on every loop iteration; no new abstract loan is
    // allocated by the transfer.
    let head = shape.field_child(result, FieldStep::Tuple(0));
    let tail = shape.field_child(result, FieldStep::Tuple(1));
    shape.capture_view_start(roles.prefix_loan, head.unwrap_or(result), Some(input), may);
    shape.capture_view_start(roles.suffix_loan, tail.unwrap_or(result), Some(input), may);
    let input_loans = loans_held_by(may, input);
    let mut parents = BTreeSet::new();
    let mut restorations = BTreeSet::new();
    let mut addresses = BTreeSet::new();
    let mut lifetimes = BTreeSet::new();
    for loan in &input_loans {
        for fact in may.iter() {
            match *fact {
                MayFact::Parent(child, parent) if child == *loan => {
                    parents.insert(parent);
                }
                MayFact::RestoreOnEnd(candidate, contract) if candidate == *loan => {
                    restorations.insert(contract);
                }
                MayFact::NeedsAddress(candidate, storage) if candidate == *loan => {
                    addresses.insert(storage);
                }
                MayFact::NeedsLifetime(candidate, allocation) if candidate == *loan => {
                    lifetimes.insert(allocation);
                }
                _ => {}
            }
        }
    }
    let ending: BTreeSet<LoanRoleId> = input_loans
        .iter()
        .copied()
        .filter(|&loan| {
            loan != roles.prefix_loan
                && loan != roles.suffix_loan
                && may.holders(loan).all(|holder| holder == input)
        })
        .collect();
    end_loans(may, &ending);

    consume_slot_facts(may, must, result);
    install_reserved_slot(must, result, true);
    let allocation = shape
        .footprint(target)
        .first()
        .and_then(|storage| shape.storage_allocation(*storage))
        .unwrap_or(roles.allocation);
    for (loan, field) in [(roles.prefix_loan, head), (roles.suffix_loan, tail)] {
        let holder = field.unwrap_or(result);
        install_loan_facts(shape, may, loan, holder, target, allocation, &[]);
        add_loan_parents(may, loan, parents.iter().copied());
        for contract in &restorations {
            may.insert(MayFact::restore_on_end(loan, *contract));
        }
        for storage in &addresses {
            may.insert(MayFact::needs_address(loan, *storage));
        }
        for lifetime in &lifetimes {
            may.insert(MayFact::needs_lifetime(loan, *lifetime));
        }
        regions::inherit(must, input, holder);
        if must.contains(&MustFact::ViewRoot(input, target)) {
            must.insert(MustFact::ViewRoot(holder, target));
        }
    }
    consume_slot_facts(may, must, input);
    if let Some(boundary) = boundary {
        consume_slot_facts(may, must, boundary);
    }

    // Both outputs are exclusive loans aimed at one source slot. Direct access
    // stays suspended until every output loan ends.
    must.remove(&MustFact::can_read(target));
    must.remove(&MustFact::can_write(target));

    if let (Some(head), Some(tail)) = (head, tail) {
        if head != tail {
            must.insert(MustFact::same_source(head, tail));
            must.insert(MustFact::separate(head, tail));
        }
    }
    close_same_source(must);
    true
}

/// The failure tuple contains the original descriptors in argument order.
/// Loan role order depends on where the views originated and can differ.
pub(super) fn outcomes(
    shape: &ContextShape,
    result: SlotId,
    arguments: &[CallArgument],
    (input_may, input_must): (&MaySet, &MustSet),
    key: &PartitionKey,
    may: &MaySet,
    must: &MustSet,
) -> Option<[(PartitionKey, BaseState); 2]> {
    let position = shape.variant_position_for_slot(result)?;
    let [ok, err] = shape.field_children(result) else {
        return None;
    };
    let [left, right] = shape.field_children(*err) else {
        return None;
    };
    let ok_tag = shape.field_variant(*ok)?;
    let err_tag = shape.field_variant(*err)?;
    let mut error_may = may.clone();
    let mut error_must = must.clone();
    let slot = |arg: &CallArgument| shape.direct_local_slot(arg.operand.as_local()?);
    let a = slot(&arguments[0])?;
    let b = slot(&arguments[1])?;
    for (slot, field, sibling, other_field) in [(a, *left, b, *right), (b, *right, a, *left)] {
        for loan in loans_held_by(input_may, slot) {
            remove_loan_holder(&mut error_may, loan, result);
            error_may.insert(MayFact::held_by(loan, field));
            error_may.extend(
                view_snapshots(input_may, loan, slot)
                    .map(|(scope, index)| MayFact::ViewOffset(loan, field, scope, index)),
            );
        }
        if let Some(root) = regions::root(input_must, slot) {
            error_must.insert(MustFact::ViewRoot(field, root));
        }
        for other in regions::peers(input_must, slot) {
            let peer = if other == sibling { other_field } else { other };
            error_must.insert(MustFact::separate(field, peer));
        }
        install_field_full(&mut error_must, field);
    }
    install_field_full(&mut error_must, *err);

    // The joined range remains disjoint from a third view only if both
    // inputs were disjoint from it. Its first element comes from the left.
    let mut ok_may = may.clone();
    let mut ok_must = must.clone();
    transfer_holder_facts(&mut ok_may, &mut ok_must, result, *ok);
    install_field_full(&mut ok_must, *ok);
    ok_must.extend(
        regions::common_peers(input_must, &[a, b]).map(|other| MustFact::separate(*ok, other)),
    );
    if let Some(root) = regions::root(input_must, a)
        .filter(|&root| input_must.contains(&MustFact::ViewRoot(b, root)))
    {
        ok_must.insert(MustFact::ViewRoot(*ok, root));
    }
    Some([
        (
            key.with_label_at(position, ObservationLabel::Tag(err_tag)),
            BaseState::from_sets(error_may, error_must).normalized(),
        ),
        (
            key.with_label_at(position, ObservationLabel::Tag(ok_tag)),
            BaseState::from_sets(ok_may, ok_must).normalized(),
        ),
    ])
}

pub(super) fn recombine(
    shape: &ContextShape,
    body: &TypedBody,
    arguments: &[CallArgument],
    destination: PlaceId,
    may: &mut MaySet,
    must: &mut MustSet,
) -> bool {
    if arguments.len() != 2 {
        return false;
    }
    let (Some(Some(left_slot)), Some(Some(right_slot))) = (
        inspect_value_argument(shape, &arguments[0], must),
        inspect_value_argument(shape, &arguments[1], must),
    ) else {
        return false;
    };
    let [left_target] = intrinsic_reference_targets(may, must, left_slot)
        .into_iter()
        .collect::<Vec<_>>()[..]
    else {
        return false;
    };
    let [right_target] = intrinsic_reference_targets(may, must, right_slot)
        .into_iter()
        .collect::<Vec<_>>()[..]
    else {
        return false;
    };
    let left_loans = loans_held_by(may, left_slot);
    let right_loans = loans_held_by(may, right_slot);
    // Calls to the same helper may return separate occurrences of one
    // loan role. The run time checks adjacency and concrete identities.
    if left_loans.is_empty()
        || right_loans.is_empty()
        || (!left_loans.is_disjoint(&right_loans)
            && !must.contains(&MustFact::separate(left_slot, right_slot)))
    {
        return false;
    }
    let mut held = left_loans.clone();
    held.extend(right_loans.iter().copied());
    if has_live_target_loan(may, left_slot) || has_live_target_loan(may, right_slot) {
        return false;
    }
    let Some(result) = slot_for_place(shape, body, destination) else {
        return false;
    };
    let projected = left_loans
        .iter()
        .any(|&loan| view_snapshots(may, loan, left_slot).any(|(_, start)| start.is_none()));
    // Vacancies on the targets already use the source coordinates.
    // Translate only facts stored on the two descriptors themselves.
    for (slot, target) in [(left_slot, left_target), (right_slot, right_target)] {
        let offset = shape.view_offset(slot, may);
        let holes: Vec<_> = may
            .iter()
            .filter_map(|fact| match *fact {
                MayFact::FamilyMemberMoved(owner, key) if owner == slot => {
                    Some(MayFact::family_member_moved(target, key.shifted(offset)))
                }
                MayFact::CursorMemberMoved(owner, cursor) if owner == slot => {
                    Some(MayFact::cursor_member_moved(target, cursor))
                }
                _ => None,
            })
            .collect();
        consume_slot_facts(may, must, slot);
        may.extend(holes);
    }
    install_reserved_slot(must, result, true);
    for loan in held {
        may.insert(MayFact::held_by(loan, result));
        if projected {
            may.insert(MayFact::ViewOffset(loan, result, body.id, None));
        }
    }
    // Both outcomes keep the source exclusively borrowed: `Ok` returns one
    // merged exclusive view and `Err` returns the original two views.
    must.remove(&MustFact::can_read(left_target));
    must.remove(&MustFact::can_write(left_target));
    if left_target != right_target {
        must.remove(&MustFact::can_read(right_target));
        must.remove(&MustFact::can_write(right_target));
    }
    close_same_source(must);
    true
}
