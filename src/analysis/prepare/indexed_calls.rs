//! Prove that a call selects a previously unvisited callback in an owned array.
use super::*;
use crate::mir::{visit::reaches_without, BinaryOp, Operand};

pub(in crate::analysis) fn fresh_indexed_call(
    body: &TypedBody,
    shape: &ContextShape,
    defs: &Definitions,
    point: ProgramPoint,
) -> bool {
    let Some(TerminatorKind::Call {
        target: CallTarget::Callable(id),
        continuation,
        ..
    }) = body.terminator_at(point).map(|t| &t.kind)
    else {
        return false;
    };
    let place = &body.places[*id];
    let [Projection::Index(index), path @ ..] = place.projections.as_slice() else {
        return false;
    };
    let array = place.base;
    let fields = |path: &[Projection]| {
        path.iter()
            .all(|p| matches!(p, Projection::Field(_) | Projection::TupleField(_)))
    };
    if body.locals[array].role != LocalRole::Parameter
        || !shape
            .direct_local_slot(array)
            .is_some_and(|s| shape.is_owned_array_slot(s))
        || !fields(path)
    {
        return false;
    }

    // The owner cannot escape, change order, or expose this field at
    // another site. Calls on disjoint fields do not change its captures.
    for (block, data) in body.iter_blocks() {
        let term = &data.terminator.kind;
        if matches!(term, TerminatorKind::Call { destination, .. } if body.places[*destination].base == array)
        {
            return false;
        }
        let mut used = false;
        crate::mir::visit_terminator_operands(term, &mut |op| used |= op.as_local() == Some(array));
        for op in &data.operations {
            crate::mir::visit_operands(&op.kind, &mut |op| used |= op.as_local() == Some(array));
            match op.kind {
                OperationKind::Store { destination, .. } if destination == array => return false,
                OperationKind::CheckPlace(_) => continue,
                OperationKind::Drop { target, .. } if body.places[target].is_direct() => continue,
                OperationKind::Borrow {
                    source,
                    destination,
                    mode,
                } if body.places[source].base == array => {
                    let TerminatorKind::Call {
                        target, arguments, ..
                    } = term
                    else {
                        return false;
                    };
                    if arguments.first().and_then(|a| a.operand.as_local())
                        != direct_local_of_place(body, destination)
                    {
                        return false;
                    }
                    match target {
                        CallTarget::Intrinsic(id)
                            if mode == RefMode::Shared
                                && defs
                                    .intrinsic(*id)
                                    .is_some_and(|d| d.intrinsic_kind == IntrinsicKind::Len) => {}
                        CallTarget::Callable(callee) if *callee == source => {
                            let [Projection::Index(_), other @ ..] =
                                body.places[source].projections.as_slice()
                            else {
                                return false;
                            };
                            if block != point.block
                                && (!fields(other)
                                    || path.starts_with(other)
                                    || other.starts_with(path))
                            {
                                return false;
                            }
                        }
                        _ => return false,
                    }
                }
                _ => crate::mir::visit_places(&op.kind, &mut |id| {
                    used |= body.places[id].base == array
                }),
            }
        }
        if used {
            return false;
        }
    }
    advancing_index(body, shape, point.block, *continuation, *index)
}

/// Follow the single-definition copies of a range cursor. Each return
/// to the call must increment the cursor and take a new snapshot.
fn advancing_index(
    body: &TypedBody,
    shape: &ContextShape,
    site: BlockId,
    next: BlockId,
    mut index: LocalId,
) -> bool {
    let writes = local_write_sources(body, None);
    let mut copies = Vec::new();
    while let Some([LocalWriteSource::Local(source)]) = writes.get(&index).map(Vec::as_slice) {
        if copies.len() == writes.len() {
            return false;
        }
        copies.push(index);
        index = *source;
    }
    if body.locals[index].role != LocalRole::Temporary
        || writes.get(&index).is_none_or(|w| w.len() != 2)
    {
        return false;
    }
    let mut stores = Vec::new();
    let mut snapshots = BTreeMap::new();
    for (block, data) in body.iter_blocks() {
        for (i, op) in data.operations.iter().enumerate() {
            match op.kind {
                OperationKind::Store {
                    destination,
                    incoming: Operand::Local(value),
                } if destination == index => {
                    let advance = i.checked_sub(1).is_some_and(|i| {
                        matches!(data.operations[i].kind,
                        OperationKind::Binary { op: BinaryOp::Add, left: Operand::Local(counter),
                            right: Operand::Local(step), destination }
                        if counter == index && shape.constant_local(step) == Some(1)
                            && direct_local_of_place(body, destination) == Some(value))
                    });
                    stores.push((block, advance));
                }
                OperationKind::Copy { destination, .. }
                | OperationKind::Move { destination, .. } => {
                    if let Some(id) = direct_local_of_place(body, destination) {
                        snapshots.insert(id, (block, i));
                    }
                }
                _ => {}
            }
        }
    }
    stores.sort_by_key(|&(_, advance)| advance);
    let [(init, false), (step, true)] = stores.as_slice() else {
        return false;
    };
    if *init == site
        || *step == site
        || reaches_without(&body.blocks, next, *init, site)
        || reaches_without(&body.blocks, next, site, *step)
    {
        return false;
    }
    let mut use_at = (site, usize::MAX);
    for copy in copies {
        let Some(&(block, offset)) = snapshots.get(&copy) else {
            return false;
        };
        if block == *step
            || (use_at.0 == block && offset >= use_at.1)
            || reaches_without(&body.blocks, *step, use_at.0, block)
        {
            return false;
        }
        use_at = (block, offset);
    }
    true
}
