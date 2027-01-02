//! Track initialized members and generator suspensions for small counters.
//! States with the same counters share one set of definite initializations.
//! This finite domain never sends a loop invariant to the scalar solver.

use std::collections::{BTreeMap, BTreeSet};

use super::shape::FieldStep;
use crate::ids::{FrameStateId, LocalId, PlaceId, ProgramPoint};
use crate::mir::visit::cyclic_blocks;
use crate::mir::{
    flow_order, successors, visit_operands, visit_terminator_operands, AggregateKind, BinaryOp,
    BodyKind, CleanupReason, CleanupSetTable, Constant, ConstantPool, LocalRole, Operand,
    OperationKind, Place, Projection, TerminatorKind, TypedBody,
};
use crate::types::RefMode;

// The exact values 0 through 127 fit every integer type. A sum at or
// above this boundary represents all larger nonnegative integers.
const LARGE: u8 = 128;

/// A comparison needs two values that the current domain groups together.
struct Refine;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Value {
    Number(u8),
    WholeRecord,
}

type Member = (LocalId, FieldStep);
type Members = BTreeSet<Member>;
type Values = BTreeMap<LocalId, Value>;

#[derive(Clone, Default)]
struct State {
    values: Values,
    present: Members,
}

#[derive(Default)]
pub(super) struct Facts {
    pub moves: BTreeSet<ProgramPoint>,
    pub sequence: Option<Vec<FrameStateId>>,
}

struct Flow<'a> {
    body: &'a TypedBody,
    constants: &'a ConstantPool,
    cleanups: &'a CleanupSetTable,
    indices: &'a BTreeMap<LocalId, u64>,
    reads: BTreeMap<ProgramPoint, Member>,
    members: BTreeMap<LocalId, Members>,
    /// All numbers at or above this value occupy one class.
    threshold: u8,
}

impl Flow<'_> {
    fn operand(&self, state: &State, operand: Operand) -> Option<Value> {
        match operand {
            Operand::Local(local) => state.values.get(&local).copied(),
            Operand::Constant(id) => match self.constants.get(id)? {
                Constant::Bool(b) => Some(Value::Number(u8::from(*b))),
                Constant::Int { bits, .. } if *bits < u128::from(LARGE) => {
                    Some(Value::Number((*bits as u8).min(self.threshold)))
                }
                _ => None,
            },
        }
    }

    fn binary(
        &self,
        state: &State,
        op: BinaryOp,
        left: Operand,
        right: Operand,
    ) -> Result<Option<Value>, Refine> {
        let Some((Value::Number(a), Value::Number(b))) =
            self.operand(state, left).zip(self.operand(state, right))
        else {
            return Ok(None);
        };
        let value = match op {
            BinaryOp::Add => a.saturating_add(b).min(self.threshold),
            BinaryOp::Eq | BinaryOp::Lt if a == self.threshold && b == self.threshold => {
                if self.threshold == LARGE {
                    return Ok(None);
                }
                return Err(Refine);
            }
            BinaryOp::Eq => u8::from(a == b),
            BinaryOp::Lt => u8::from(a < b),
            _ => return Ok(None),
        };
        Ok(Some(Value::Number(value)))
    }

    fn member(&self, place: &Place) -> Option<Member> {
        let step = match place.projections.as_slice() {
            [Projection::Field(id)] => FieldStep::Field(*id),
            [Projection::TupleField(i)] => FieldStep::Tuple(*i),
            [Projection::Index(i)] => FieldStep::Element(*self.indices.get(i)?),
            _ => return None,
        };
        Some((place.base, step))
    }

    fn write(&self, state: &mut State, place: &Place, value: Option<Value>) {
        state.values.remove(&place.base);
        if place.is_direct() {
            if let Some(value) = value {
                state.values.insert(place.base, value);
            }
        }
        let Some(members) = self.members.get(&place.base) else {
            return;
        };
        if place.is_direct() {
            state.present.retain(|(base, _)| *base != place.base);
            if value == Some(Value::WholeRecord) {
                state.present.extend(members);
            }
        } else if let Some(member) = self.member(place) {
            if members.contains(&member) {
                state.present.insert(member);
            }
        }
    }

    fn take(&self, state: &mut State, place: &Place) {
        state.values.remove(&place.base);
        if !self.members.contains_key(&place.base) {
            return;
        }
        // A nested extraction also makes the enclosing field incomplete.
        // An array extraction can use a different index on each iteration.
        match place.projections.first() {
            Some(Projection::Field(id)) => {
                state.present.remove(&(place.base, FieldStep::Field(*id)));
            }
            Some(Projection::TupleField(i)) => {
                state.present.remove(&(place.base, FieldStep::Tuple(*i)));
            }
            _ => state.present.retain(|(base, _)| *base != place.base),
        }
    }

    fn operation(&self, state: &mut State, op: &OperationKind) -> Result<(), Refine> {
        use OperationKind::*;
        let place = |id: PlaceId| self.body.place(id).expect("verified place");
        let (dest, value) = match *op {
            Constant { value, destination } => {
                (destination, self.operand(state, Operand::Constant(value)))
            }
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
                    self.take(state, src);
                }
                (destination, value)
            }
            Binary {
                op,
                left,
                right,
                destination,
            } => (destination, self.binary(state, op, left, right)?),
            Construct {
                ref kind,
                destination,
                ..
            } => {
                let value = matches!(kind, AggregateKind::Record(_) | AggregateKind::Tuple(_))
                    .then_some(Value::WholeRecord);
                visit_operands(op, &mut |operand| {
                    if let Operand::Local(local) = *operand {
                        self.take(state, &Place::direct(local));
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
                    self.take(state, &Place::direct(local));
                }
                self.write(state, &Place::direct(destination), value);
                return Ok(());
            }
            Borrow {
                source,
                mode,
                destination,
            } => {
                // A scalar can change through an exclusive reference from
                // this point on. Earlier counter tests remain valid.
                if mode == RefMode::Exclusive {
                    self.take(state, place(source));
                }
                (destination, None)
            }
            Unary { destination, .. } | Convert { destination, .. } => (destination, None),
            Drop { target, .. } => {
                self.take(state, place(target));
                return Ok(());
            }
            ProofStart { .. } | ProofAssert { .. } | CheckPlace(_) => return Ok(()),
            StorageLive(local) | StorageDead(local) => {
                self.take(state, &Place::direct(local));
                return Ok(());
            }
            Cleanup { set, .. } => {
                if let Some(cleanup) = self.cleanups.get(set) {
                    for root in &cleanup.roots {
                        self.take(state, place(*root));
                    }
                } else {
                    *state = State::default();
                }
                return Ok(());
            }
        };
        self.write(state, place(dest), value);
        Ok(())
    }

    /// A field move needs a counter only if it can repeat. An indexed
    /// read can need a repair only if some operation can make a hole.
    /// Leave aliased aggregates to the ordinary loan and vacancy rules.
    fn collect(&mut self) {
        use OperationKind::*;
        let mut aliased = BTreeSet::new();
        let mut holes = BTreeSet::new();
        let mut fields = false;
        for (id, block) in self.body.iter_blocks() {
            for (i, op) in block.operations.iter().enumerate() {
                let source = match op.kind {
                    Borrow { source, .. } => {
                        aliased.insert(self.body.places[source].base);
                        continue;
                    }
                    Move { source, .. }
                    | Copy { source, .. }
                    | Drop {
                        target: source,
                        reason: CleanupReason::ExplicitDrop,
                    } => &self.body.places[source],
                    _ => continue,
                };
                // Destructuring evaluates its temporary anew each time.
                // Only a named owner can carry a hole into a later visit.
                if !matches!(
                    self.body.locals[source.base].role,
                    LocalRole::Binding | LocalRole::Parameter
                ) {
                    continue;
                }
                if !matches!(op.kind, Copy { .. })
                    && matches!(source.projections.first(), Some(Projection::Index(_)))
                {
                    holes.insert(source.base);
                }
                let Some(member) = self.member(source) else {
                    continue;
                };
                match (&op.kind, member.1) {
                    (Move { .. }, FieldStep::Field(_) | FieldStep::Tuple(_)) => fields = true,
                    (Copy { .. }, FieldStep::Element(_)) => {}
                    _ => continue,
                }
                self.reads.insert(ProgramPoint::new(id, i as u32), member);
            }
        }
        let cyclic = if fields {
            let (order, _) = flow_order(self.body);
            cyclic_blocks(self.body, &order)
        } else {
            BTreeSet::new()
        };
        self.reads.retain(|point, (base, step)| {
            !aliased.contains(base)
                && match step {
                    FieldStep::Element(_) => holes.contains(base),
                    _ => cyclic.contains(&point.block),
                }
        });
        for &member in self.reads.values() {
            self.members.entry(member.0).or_default().insert(member);
        }
    }

    /// Intersect presence at identical counter states. Revisit a block
    /// only if another path has removed a guarantee. A generator has an
    /// exact sequence only while the walk follows one terminating path.
    fn run(&self) -> Result<Facts, Refine> {
        use std::collections::btree_map::Entry;
        let mut reads = self.reads.clone();
        let mut seen = BTreeMap::new();
        let mut pending = vec![(self.body.entry, State::default())];
        let mut sequence = (self.body.kind == BodyKind::Generator).then(Vec::new);
        while let Some((id, mut state)) = pending.pop() {
            if reads.is_empty() && sequence.is_none() {
                break;
            }
            let block = &self.body.blocks[id];
            match seen.entry((id, state.values.clone())) {
                Entry::Vacant(v) => {
                    v.insert(state.present.clone());
                }
                Entry::Occupied(mut o) => {
                    sequence = None;
                    let common = o.get_mut();
                    let old = common.len();
                    common.retain(|m| state.present.contains(m));
                    if old == common.len() {
                        continue;
                    }
                    state.present.clone_from(common);
                }
            }
            for (i, op) in block.operations.iter().enumerate() {
                let point = ProgramPoint::new(id, i as u32);
                // A use is valid on every path unless some visit finds
                // the member vacant. An unreachable use has no such visit.
                if let Entry::Occupied(read) = reads.entry(point) {
                    if !state.present.contains(read.get()) {
                        read.remove();
                    }
                }
                self.operation(&mut state, &op.kind)?;
            }
            let term = &block.terminator.kind;
            match *term {
                TerminatorKind::Branch {
                    condition,
                    then_block,
                    else_block,
                } => {
                    if let Some(Value::Number(value)) = self.operand(&state, condition) {
                        pending.push((if value == 0 { else_block } else { then_block }, state));
                        continue;
                    }
                    sequence = None;
                }
                TerminatorKind::Suspend {
                    state: label,
                    yielded,
                    ..
                } => {
                    if let Some(order) = &mut sequence {
                        order.push(label);
                    }
                    if let Operand::Local(local) = yielded {
                        self.take(&mut state, &Place::direct(local));
                    }
                }
                TerminatorKind::Call { destination, .. } => {
                    sequence = None;
                    visit_terminator_operands(term, &mut |operand| {
                        if let Operand::Local(local) = *operand {
                            self.take(&mut state, &Place::direct(local));
                        }
                    });
                    self.write(&mut state, &self.body.places[destination], None);
                }
                TerminatorKind::Goto(_)
                | TerminatorKind::CompleteGenerator
                | TerminatorKind::Return => {}
                _ => sequence = None,
            }
            for target in successors(term) {
                pending.push((target, state.clone()));
            }
        }
        Ok(Facts {
            moves: reads.into_keys().collect(),
            sequence,
        })
    }
}

pub(super) fn analyze(
    body: &TypedBody,
    constants: &ConstantPool,
    cleanups: &CleanupSetTable,
    indices: &BTreeMap<LocalId, u64>,
) -> Facts {
    let mut flow = Flow {
        body,
        constants,
        cleanups,
        indices,
        reads: BTreeMap::new(),
        members: BTreeMap::new(),
        threshold: 1,
    };
    flow.collect();
    // Nonnegative sums preserve the distinction between zero and positive.
    // Refine only when equality or order could distinguish two members of
    // the same class. Discard every tentative decision before restarting.
    loop {
        match flow.run() {
            Ok(facts) => return facts,
            Err(Refine) => flow.threshold *= 2,
        }
    }
}
