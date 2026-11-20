//! Deterministic read-only visitors over typed MIR.
//!
//! Callbacks run in allocation order: blocks by `BlockId`, then operations in
//! source evaluation order. No visitor mutates MIR.

use crate::ids::{BlockId, PlaceId};

use super::body::{Body, CallTarget, OperationKind, Terminator, TerminatorKind};
use super::place::Operand;

/// Visit operand references in one operation.
pub fn visit_operands(kind: &OperationKind, f: &mut impl FnMut(&Operand)) {
    match kind {
        OperationKind::Construct { fields, .. } => {
            for field in fields {
                f(field);
            }
        }
        OperationKind::Unary { argument, .. } => f(argument),
        OperationKind::Binary { left, right, .. } => {
            f(left);
            f(right);
        }
        OperationKind::Convert { argument, .. } => f(argument),
        OperationKind::Store { incoming, .. } => f(incoming),
        OperationKind::StorageLive(_)
        | OperationKind::CheckPlace(_)
        | OperationKind::StorageDead(_)
        | OperationKind::ResolvePlace { .. }
        | OperationKind::Constant { .. }
        | OperationKind::Copy { .. }
        | OperationKind::Move { .. }
        | OperationKind::Borrow { .. }
        | OperationKind::Drop { .. }
        | OperationKind::Cleanup { .. } => {}
    }
}

/// Visit operand references in one terminator.
pub fn visit_terminator_operands(kind: &TerminatorKind, f: &mut impl FnMut(&Operand)) {
    match kind {
        TerminatorKind::Branch { condition, .. } => f(condition),
        TerminatorKind::Call { arguments, .. } => {
            for argument in arguments {
                f(&argument.operand);
            }
        }
        TerminatorKind::Suspend { yielded, .. } => f(yielded),
        TerminatorKind::Goto(_)
        | TerminatorKind::SwitchTag { .. }
        | TerminatorKind::Return
        | TerminatorKind::CompleteGenerator
        | TerminatorKind::Abort
        | TerminatorKind::Unreachable => {}
    }
}

/// Visit place references in one operation.
pub fn visit_places(kind: &OperationKind, f: &mut impl FnMut(PlaceId)) {
    match kind {
        OperationKind::CheckPlace(source) | OperationKind::ResolvePlace { source, .. } => {
            f(*source)
        }
        OperationKind::Constant { destination, .. } => f(*destination),
        OperationKind::Copy {
            source,
            destination,
        }
        | OperationKind::Move {
            source,
            destination,
        } => {
            f(*source);
            f(*destination);
        }
        OperationKind::Borrow {
            source,
            destination,
            ..
        } => {
            f(*source);
            f(*destination);
        }
        OperationKind::Construct { destination, .. }
        | OperationKind::Unary { destination, .. }
        | OperationKind::Binary { destination, .. }
        | OperationKind::Convert { destination, .. } => f(*destination),
        OperationKind::Drop { target, .. } => f(*target),
        OperationKind::StorageLive(_)
        | OperationKind::StorageDead(_)
        | OperationKind::Store { .. }
        | OperationKind::Cleanup { .. } => {}
    }
}

/// Visit place references in one terminator.
pub fn visit_terminator_places(kind: &TerminatorKind, f: &mut impl FnMut(PlaceId)) {
    match kind {
        TerminatorKind::SwitchTag { value, .. } => f(*value),
        TerminatorKind::Call {
            target,
            destination,
            ..
        } => {
            match target {
                CallTarget::Callable(place) | CallTarget::GeneratorResume { frame: place } => {
                    f(*place);
                }
                CallTarget::Direct(_)
                | CallTarget::Spawn
                | CallTarget::Join
                | CallTarget::GeneratorConstructor(_)
                | CallTarget::Intrinsic(_) => {}
            }
            f(*destination);
        }
        TerminatorKind::Goto(_)
        | TerminatorKind::Branch { .. }
        | TerminatorKind::Return
        | TerminatorKind::Suspend { .. }
        | TerminatorKind::CompleteGenerator
        | TerminatorKind::Abort
        | TerminatorKind::Unreachable => {}
    }
}

/// Successor blocks of one terminator, deduplicated in first-written order.
pub fn successors(kind: &TerminatorKind) -> Vec<BlockId> {
    let mut result = Vec::new();
    let mut push = |block: BlockId| {
        if !result.contains(&block) {
            result.push(block);
        }
    };

    match kind {
        TerminatorKind::Goto(target) => push(*target),
        TerminatorKind::Branch {
            then_block,
            else_block,
            ..
        } => {
            push(*then_block);
            push(*else_block);
        }
        TerminatorKind::SwitchTag { targets, .. } => {
            for (_, block) in targets {
                push(*block);
            }
        }
        TerminatorKind::Call { continuation, .. }
        | TerminatorKind::Suspend { continuation, .. } => push(*continuation),
        TerminatorKind::Return
        | TerminatorKind::CompleteGenerator
        | TerminatorKind::Abort
        | TerminatorKind::Unreachable => {}
    }

    result
}

/// Visit every non-terminating operation in block order.
pub fn visit_body_operations<Ty, Op, F>(body: &Body<Ty, Op>, f: &mut F)
where
    F: FnMut(BlockId, u32, &Op),
{
    for (block_id, block) in body.iter_blocks() {
        for (index, operation) in block.operations.iter().enumerate() {
            let index = u32::try_from(index).unwrap_or(u32::MAX);
            f(block_id, index, operation);
        }
    }
}

/// Visit every terminator in block order.
pub fn visit_body_terminators<Ty, Op, F>(body: &Body<Ty, Op>, f: &mut F)
where
    F: FnMut(BlockId, &Terminator),
{
    for (block_id, block) in body.iter_blocks() {
        f(block_id, &block.terminator);
    }
}

/// Visit every operand in block, operation, and terminator order.
pub fn visit_body_operands<Ty, Op, F>(body: &Body<Ty, Op>, f: &mut F)
where
    Op: OperationRef,
    F: FnMut(&Operand),
{
    for (_, block) in body.iter_blocks() {
        for operation in &block.operations {
            visit_operands(operation.kind_ref(), f);
        }
        visit_terminator_operands(&block.terminator.kind, f);
    }
}

/// Visit every place in block, operation, and terminator order.
pub fn visit_body_places<Ty, Op, F>(body: &Body<Ty, Op>, f: &mut F)
where
    Op: OperationRef,
    F: FnMut(PlaceId),
{
    for (_, block) in body.iter_blocks() {
        for operation in &block.operations {
            visit_places(operation.kind_ref(), f);
        }
        visit_terminator_places(&block.terminator.kind, f);
    }
}

/// Read access to the operation kind for the narrow body-level visitors.
pub trait OperationRef {
    /// Borrow the operation payload.
    fn kind_ref(&self) -> &OperationKind;
}

impl OperationRef for super::body::Operation {
    fn kind_ref(&self) -> &OperationKind {
        &self.kind
    }
}
