//! Check the counting loop that gives an owned cursor its exhaustion edge.
//! Only the guard can enter the take block. Every path to the increment
//! must pass that take. A break can go directly to the common exit.

use super::{Issue, VerifyContext};
use crate::ids::{BlockId, ConstantId, LocalId, PlaceId};
use crate::mir::{
    successors, visit_operands, visit_places, visit_terminator_operands, visit_terminator_places,
    ArgumentConvention, BinaryOp, CallTarget, CleanupReason, Constant, LocalRole, Operand,
    OperationKind as Op, Place, Projection, TerminatorKind as Term, TypedBody,
};
use crate::types::{prelude::IntrinsicKind, RefMode};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn verify(context: &VerifyContext<'_>, body: &TypedBody, issues: &mut Vec<Issue>) {
    let mut guards = Vec::new();
    let mut takes = BTreeSet::new();
    for (id, block) in body.iter_blocks() {
        if let Some(member) = block.terminator.owned_cursor() {
            guards.push((id, member));
        }
        for op in &block.operations {
            if let Op::Move { source, .. } = op.kind {
                if body.place(source).is_some_and(|p| {
                    p.projections
                        .iter()
                        .any(|s| matches!(s, Projection::IndexCursor(_)))
                }) {
                    takes.insert((id, source));
                }
            }
        }
    }
    if guards.is_empty() && takes.is_empty() {
        return;
    }
    let mut predecessors = BTreeMap::<_, Vec<_>>::new();
    for (id, block) in body.iter_blocks() {
        for next in successors(&block.terminator.kind) {
            predecessors.entry(next).or_default().push(id);
        }
    }
    for (header, member) in guards {
        if let Some(take) = verify_loop(context, body, &predecessors, header, member) {
            if takes.remove(&(take, member)) {
                continue;
            }
        }
        issues.push(Issue::new(
            body.blocks[header].terminator.source,
            "owned cursor must take one member for each index from zero to the sequence length",
        ));
    }
    for (id, _) in takes {
        issues.push(Issue::new(
            body.blocks[id].terminator.source,
            "cursor move has no matching owned sequence guard",
        ));
    }
}

/// Cleanup of an unrelated binding on a branch edge does not change the
/// cursor. The loop's owner, index and bound are all private temporaries.
fn operations(body: &TypedBody, id: BlockId) -> Option<Vec<&Op>> {
    Some(
        body.block(id)?
            .operations
            .iter()
            .filter_map(|op| match op.kind {
                Op::Drop {
                    reason: CleanupReason::AssignmentOverwrite,
                    ..
                } => None,
                Op::Drop {
                    target,
                    reason: CleanupReason::LastUse,
                } if body.place(target).is_some_and(|p| {
                    matches!(
                        p.projections.as_slice(),
                        [] | [Projection::Field(_) | Projection::TupleField(_)]
                    ) && body.local(p.base).is_some_and(|d| {
                        matches!(d.role, LocalRole::Binding | LocalRole::Parameter)
                    })
                }) =>
                {
                    None
                }
                _ => Some(&op.kind),
            })
            .collect(),
    )
}

fn verify_loop(
    context: &VerifyContext<'_>,
    body: &TypedBody,
    predecessors: &BTreeMap<BlockId, Vec<BlockId>>,
    header: BlockId,
    member: PlaceId,
) -> Option<BlockId> {
    let element = body.place(member)?;
    let [Projection::IndexCursor(index)] = element.projections.as_slice() else {
        return None;
    };
    let Term::Branch {
        condition: Operand::Local(test),
        then_block: take,
        else_block: exit,
    } = body.block(header)?.terminator.kind
    else {
        return None;
    };
    if take == exit || predecessors.get(&take)?.as_slice() != [header] {
        return None;
    }
    let guard = operations(body, header)?;
    let [Op::Binary {
        op: BinaryOp::Lt,
        left: Operand::Local(cursor),
        right: Operand::Local(bound),
        destination,
    }] = guard.as_slice()
    else {
        return None;
    };
    let private = [element.base, *index, *bound];
    if cursor != index
        || index == bound
        || private[0] == *index
        || private[0] == *bound
        || body.place(*destination)? != &Place::direct(test)
        || private.contains(&test)
        || private.iter().any(|&local| {
            body.local(local)
                .is_none_or(|d| d.role != LocalRole::Temporary)
        })
    {
        return None;
    }
    let first = operations(body, take)?;
    let Op::Move {
        source,
        destination,
    } = first.first()?
    else {
        return None;
    };
    if *source != member
        || !body.place(*destination)?.is_direct()
        || private.contains(&body.place(*destination)?.base)
    {
        return None;
    }

    let (init, advance) = control_edges(
        context,
        body,
        predecessors.get(&header)?,
        header,
        *index,
        &private,
    )?;
    let &[measure] = predecessors.get(&init)?.as_slice() else {
        return None;
    };
    check_length(context, body, measure, private)?;
    let control = [init, header, advance];
    if control.contains(&exit) || [header, init, take].contains(&body.entry) || measure == take {
        return None;
    }
    check_private_access(body, control, measure, take, private)?;
    check_advance(
        predecessors,
        advance,
        take,
        [body.entry, header, init, exit],
    )?;
    Some(take)
}

/// Both control edges are unconditional. The first starts at zero. The
/// second increments this same local by exactly one.
fn control_edges(
    context: &VerifyContext<'_>,
    body: &TypedBody,
    incoming: &[BlockId],
    header: BlockId,
    index: LocalId,
    private: &[LocalId; 3],
) -> Option<(BlockId, BlockId)> {
    let integer = |id: ConstantId, expected| {
        context.constants.is_none_or(
            |pool| matches!(pool.get(id), Some(Constant::Int { bits, .. }) if *bits == expected),
        )
    };
    let mut init = None;
    let mut advance = None;
    for &id in incoming {
        if body.block(id)?.terminator.kind != Term::Goto(header) {
            return None;
        }
        match operations(body, id)?.as_slice() {
            [Op::Store {
                destination,
                incoming: Operand::Constant(value),
            }] if *destination == index && integer(*value, 0) && init.is_none() => init = Some(id),
            [Op::Binary {
                op: BinaryOp::Add,
                left: Operand::Local(current),
                right: Operand::Constant(value),
                destination,
            }, Op::Store {
                destination: target,
                incoming: Operand::Local(next),
            }] if *current == index
                && *target == index
                && integer(*value, 1)
                && !private.contains(next)
                && body.place(*destination)? == &Place::direct(*next)
                && advance.is_none() =>
            {
                advance = Some(id)
            }
            _ => return None,
        }
    }
    Some((init?, advance?))
}

/// The only predecessor of initialization must read the private owner's length.
fn check_length(
    context: &VerifyContext<'_>,
    body: &TypedBody,
    measure: BlockId,
    private: [LocalId; 3],
) -> Option<()> {
    let [array, _, bound] = private;
    let Term::Call {
        target: CallTarget::Intrinsic(intrinsic),
        arguments,
        destination,
        ..
    } = &body.block(measure)?.terminator.kind
    else {
        return None;
    };
    let [arg] = arguments.as_slice() else {
        return None;
    };
    let arg_local = arg.operand.as_local()?;
    if context.definitions.is_some_and(|defs| {
        defs.intrinsic(*intrinsic)
            .is_none_or(|d| d.intrinsic_kind != IntrinsicKind::Len)
    }) || arg.convention != ArgumentConvention::Reference(RefMode::Shared)
        || body.place(*destination)? != &Place::direct(bound)
        || private.contains(&arg_local)
    {
        return None;
    }
    let source = operations(body, measure)?;
    let [.., Op::Store {
        destination: owner,
        incoming: Operand::Local(input),
    }, Op::Borrow {
        source,
        mode: RefMode::Shared,
        destination,
    }] = source.as_slice()
    else {
        return None;
    };
    if *owner != array
        || private.contains(input)
        || body.place(*source)? != &Place::direct(*owner)
        || body.place(*destination)? != &Place::direct(arg_local)
    {
        return None;
    }
    Some(())
}

fn check_private_access(
    body: &TypedBody,
    control: [BlockId; 3],
    measure: BlockId,
    take: BlockId,
    private: [LocalId; 3],
) -> Option<()> {
    // No operation outside the loop control may read, replace or lend the
    // private owner, bound or index. The loop exit still drops those locals.
    for (id, block) in body.iter_blocks() {
        if control.contains(&id) {
            continue;
        }
        let ops = operations(body, id)?;
        let ops = if id == measure {
            &ops[..ops.len() - 2]
        } else if id == take {
            &ops[1..]
        } else {
            &ops[..]
        };
        let mut used = false;
        let protected = |place| body.place(place).is_some_and(|p| private.contains(&p.base));
        let operand = |value: &Operand| value.as_local().is_some_and(|s| private.contains(&s));
        for op in ops {
            match op {
                Op::Drop { .. } => continue,
                Op::Store { destination, .. } if private.contains(destination) => return None,
                _ => {}
            }
            visit_places(op, &mut |id| used |= protected(id));
            visit_operands(op, &mut |arg| used |= operand(arg));
        }
        if id != measure {
            visit_terminator_places(&block.terminator.kind, &mut |id| used |= protected(id));
            visit_terminator_operands(&block.terminator.kind, &mut |arg| used |= operand(arg));
        }
        if used {
            return None;
        }
    }

    Some(())
}

fn check_advance(
    predecessors: &BTreeMap<BlockId, Vec<BlockId>>,
    advance: BlockId,
    take: BlockId,
    outside: [BlockId; 4],
) -> Option<()> {
    // Walk backwards to reject a forged entry or a path that can increment
    // the cursor before taking an item. Unreachable increments are valid
    // when every path through the body returns or breaks.
    let mut pending = vec![advance];
    let mut visited = BTreeSet::new();
    while let Some(id) = pending.pop() {
        if outside.contains(&id) {
            return None;
        }
        if id != take && visited.insert(id) {
            pending.extend(predecessors.get(&id).into_iter().flatten().copied());
        }
    }
    Some(())
}
