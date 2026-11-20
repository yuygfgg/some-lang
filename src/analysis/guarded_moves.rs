//! Path-sensitive initialization proofs for field moves in loops.

use std::collections::{BTreeMap, BTreeSet};

use crate::ids::{BlockId, FrameStateId, LocalId, PlaceId, ProgramPoint};
use crate::mir::{
    successors, visit_operands, visit_terminator_operands, AggregateKind, BinaryOp, Constant,
    ConstantPool, Operand, OperationKind, Place, Projection, TerminatorKind, TypedBody,
};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Value {
    // Values at the upper bound represent all larger nonnegative integers.
    Number(u64),
    WholeRecord,
}

#[derive(Clone, Default, PartialEq, Eq, PartialOrd, Ord)]
struct State {
    values: BTreeMap<LocalId, Value>,
    present: bool,
}

struct Proof<'a> {
    body: &'a TypedBody,
    constants: &'a ConstantPool,
    cleanups: &'a crate::mir::CleanupSetTable,
    aliased: BTreeSet<LocalId>,
    upper: u64,
    indices: &'a BTreeMap<LocalId, u64>,
}

impl Proof<'_> {
    fn constant(&self, id: crate::ids::ConstantId) -> Option<Value> {
        match self.constants.get(id)? {
            Constant::Bool(value) => Some(Value::Number(u64::from(*value))),
            // These bit patterns are nonnegative in every supported integer type.
            Constant::Int { bits, .. } if *bits <= i8::MAX as u128 => {
                Some(Value::Number((*bits as u64).min(self.upper)))
            }
            _ => None,
        }
    }

    fn operand(&self, state: &State, operand: Operand) -> Option<Value> {
        match operand {
            Operand::Constant(id) => self.constant(id),
            Operand::Local(local) => state.values.get(&local).copied(),
        }
    }

    fn binary(&self, state: &State, op: BinaryOp, left: Operand, right: Operand) -> Option<Value> {
        let (Value::Number(a), Value::Number(b)) =
            (self.operand(state, left)?, self.operand(state, right)?)
        else {
            return None;
        };
        let value = match op {
            BinaryOp::Add => a.saturating_add(b).min(self.upper),
            _ if a == self.upper && b == self.upper => return None,
            BinaryOp::Eq => u64::from(a == b),
            BinaryOp::Lt => u64::from(a < b),
            _ => return None,
        };
        Some(Value::Number(value))
    }

    fn write(&self, state: &mut State, field: Option<&Place>, place: &Place, value: Option<Value>) {
        state.values.remove(&place.base);
        if place.is_direct() && !self.aliased.contains(&place.base) {
            if let Some(value) = value {
                state.values.insert(place.base, value);
            }
        }
        if let Some(field) = field.filter(|field| field.base == place.base) {
            let same_element = match (place.projections.as_slice(), field.projections.as_slice()) {
                ([Projection::Index(a)], [Projection::Index(b)]) => self
                    .indices
                    .get(a)
                    .is_some_and(|i| self.indices.get(b) == Some(i)),
                _ => false,
            };
            if place == field || same_element {
                state.present = true;
            } else if place.is_direct() {
                state.present = value == Some(Value::WholeRecord);
            }
        }
    }

    fn take(&self, state: &mut State, field: Option<&Place>, place: &Place) {
        state.values.remove(&place.base);
        let Some(field) = field else { return };
        if place.base == field.base
            && (matches!(field.projections.as_slice(), [Projection::Index(_)])
                || place.projections.starts_with(&field.projections)
                || field.projections.starts_with(&place.projections))
        {
            state.present = false;
        }
    }

    fn operation(&self, state: &mut State, field: Option<&Place>, op: &OperationKind) {
        use OperationKind::*;
        let place = |id: PlaceId| self.body.place(id).expect("verified place");
        let (dest, value) = match *op {
            Constant { value, destination } => (destination, self.constant(value)),
            Copy {
                source,
                destination,
            }
            | Move {
                source,
                destination,
            } => {
                let src = place(source);
                let value = src
                    .is_direct()
                    .then(|| state.values.get(&src.base).copied())
                    .flatten();
                if matches!(op, Move { .. }) {
                    self.take(state, field, src);
                }
                (destination, value)
            }
            Binary {
                op,
                left,
                right,
                destination,
            } => (destination, self.binary(state, op, left, right)),
            Construct {
                ref kind,
                destination,
                ..
            } => {
                let value = matches!(kind, AggregateKind::Record(_) | AggregateKind::Tuple(_))
                    .then_some(Value::WholeRecord);
                visit_operands(op, &mut |operand| {
                    if let Operand::Local(local) = *operand {
                        self.take(state, field, &Place::direct(local));
                    }
                });
                (destination, value)
            }
            Store {
                destination,
                incoming,
            } => {
                let value = self.operand(state, incoming);
                if let Operand::Local(local) = incoming {
                    self.take(state, field, &Place::direct(local));
                }
                self.write(state, field, &Place::direct(destination), value);
                return;
            }
            Borrow { destination, .. }
            | Unary { destination, .. }
            | Convert { destination, .. } => (destination, None),
            Drop { target, .. } => {
                self.take(state, field, place(target));
                return;
            }
            CheckPlace(_) => return,
            StorageLive(local) | StorageDead(local) | ResolvePlace { handle: local, .. } => {
                self.take(state, field, &Place::direct(local));
                return;
            }
            Cleanup { set, .. } => {
                if let Some(cleanup) = self.cleanups.get(set) {
                    for root in &cleanup.roots {
                        self.take(state, field, place(*root));
                    }
                } else {
                    *state = State::default();
                }
                return;
            }
        };
        self.write(state, field, place(dest), value);
    }

    fn proves(&self, point: ProgramPoint, field: &Place, budget: &mut usize) -> bool {
        let field = Some(field);
        let mut pending = vec![(self.body.entry, State::default())];
        let mut seen = BTreeSet::new();
        let mut reached = false;
        while let Some((id, mut state)) = pending.pop() {
            if !seen.insert((id, state.clone())) {
                continue;
            }
            let block = self.body.block(id).expect("verified block");
            let Some(left) = budget.checked_sub(block.operations.len() + state.values.len() + 1)
            else {
                *budget = 0;
                return false;
            };
            *budget = left;
            for (index, operation) in block.operations.iter().enumerate() {
                if id == point.block && index == point.operation as usize {
                    reached = true;
                    if !state.present {
                        return false;
                    }
                }
                self.operation(&mut state, field, &operation.kind);
            }
            let term = &block.terminator.kind;
            if let TerminatorKind::Branch {
                condition,
                then_block,
                else_block,
            } = term
            {
                if let Some(Value::Number(value)) = self.operand(&state, *condition) {
                    pending.push((if value == 0 { *else_block } else { *then_block }, state));
                    continue;
                }
            }
            if matches!(
                term,
                TerminatorKind::Call { .. } | TerminatorKind::Suspend { .. }
            ) {
                visit_terminator_operands(term, &mut |operand| {
                    if let Operand::Local(local) = *operand {
                        self.take(&mut state, field, &Place::direct(local));
                    }
                });
            }
            if let TerminatorKind::Call { destination, .. } = term {
                self.write(
                    &mut state,
                    field,
                    self.body.place(*destination).expect("verified call"),
                    None,
                );
            }
            for successor in successors(term) {
                pending.push((successor, state.clone()));
            }
        }
        reached
    }

    /// Trace scalar control flow only while every branch has one known outcome.
    fn yield_sequence(&self) -> Option<Vec<FrameStateId>> {
        let mut state = State::default();
        let mut id = self.body.entry;
        let mut budget = 4096_usize;
        let mut yields = Vec::new();
        loop {
            let block = self.body.block(id)?;
            budget = budget.checked_sub(block.operations.len() + 1)?;
            for operation in &block.operations {
                self.operation(&mut state, None, &operation.kind);
            }
            id = match &block.terminator.kind {
                TerminatorKind::Goto(target) => *target,
                TerminatorKind::Branch {
                    condition,
                    then_block,
                    else_block,
                } => {
                    let Value::Number(value) = self.operand(&state, *condition)? else {
                        return None;
                    };
                    if value == 0 {
                        *else_block
                    } else {
                        *then_block
                    }
                }
                TerminatorKind::Suspend {
                    state: label,
                    yielded,
                    continuation,
                } => {
                    if yields.len() == 32 {
                        return None;
                    }
                    yields.push(*label);
                    if let Operand::Local(local) = yielded {
                        state.values.remove(local);
                    }
                    *continuation
                }
                TerminatorKind::CompleteGenerator | TerminatorKind::Return => {
                    return Some(yields);
                }
                _ => return None,
            };
        }
    }
}

/// Keep only definite proofs. The ordinary ownership analysis handles every
/// point for which the optional refinement runs out of precision or work.
pub(super) fn prove(
    body: &TypedBody,
    constants: &ConstantPool,
    cleanups: &crate::mir::CleanupSetTable,
    indices: &BTreeMap<LocalId, u64>,
) -> (BTreeSet<ProgramPoint>, Option<Vec<FrameStateId>>) {
    let mut predecessors = BTreeMap::<BlockId, Vec<BlockId>>::new();
    let mut aliased = BTreeSet::new();
    let mut candidates = Vec::new();
    let mut upper = 2;
    for (id, block) in body.iter_blocks() {
        for successor in successors(&block.terminator.kind) {
            predecessors.entry(successor).or_default().push(id);
        }
        for (index, operation) in block.operations.iter().enumerate() {
            match operation.kind {
                OperationKind::Borrow { source, .. }
                | OperationKind::ResolvePlace { source, .. } => {
                    if let Some(place) = body.place(source) {
                        aliased.insert(place.base);
                    }
                }
                OperationKind::Move { source, .. } => {
                    if let Some(place) = body.place(source) {
                        if matches!(
                            place.projections.as_slice(),
                            [Projection::Field(_) | Projection::TupleField(_)]
                        ) {
                            candidates.push((ProgramPoint::new(id, index as u32), place));
                        }
                    }
                }
                OperationKind::Copy { source, .. } => {
                    if let Some(place) = body.place(source) {
                        if matches!(place.projections.as_slice(), [Projection::Index(local)] if indices.contains_key(local))
                        {
                            candidates.push((ProgramPoint::new(id, index as u32), place));
                        }
                    }
                }
                OperationKind::Constant { value, .. } => {
                    if let Some(Constant::Int { bits, .. }) = constants.get(value) {
                        if *bits <= i8::MAX as u128 {
                            upper = upper.max(*bits as u64 + 1);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    let proof = Proof {
        body,
        constants,
        cleanups,
        aliased,
        upper,
        indices,
    };
    let mut budget = 65536;
    let mut result = BTreeSet::new();
    for (point, field) in candidates {
        if budget == 0 || proof.aliased.contains(&field.base) {
            continue;
        }
        let indexed = matches!(field.projections.as_slice(), [Projection::Index(_)]);
        let mut pending = predecessors.get(&point.block).cloned().unwrap_or_default();
        let mut seen = BTreeSet::new();
        while let Some(id) = pending.pop() {
            if id == point.block
                || (indexed && predecessors.get(&id).is_some_and(|preds| preds.len() > 1))
            {
                if proof.proves(point, field, &mut budget) {
                    result.insert(point);
                }
                break;
            }
            if seen.insert(id) {
                pending.extend(predecessors.get(&id).into_iter().flatten().copied());
            }
        }
    }
    let sequence = (body.kind == crate::mir::BodyKind::Generator)
        .then(|| proof.yield_sequence())
        .flatten();
    (result, sequence)
}
