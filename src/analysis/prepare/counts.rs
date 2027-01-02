//! Relate a count or a zero test to the current contents of one owner.
//! Only shared inputs can carry this relation across a return. A caller
//! still checks the callee's ordinary effects and all argument permissions.

use super::{
    direct_local_of_place, ContextShape, PreparedBodyShape, PreparedBodyShapeTable, Scalar,
};
use crate::ids::{BlockId, BodyId, LocalId, PlaceId, ProgramPoint, SlotId};
use crate::mir::{
    flow_order, BinaryOp, CallTarget, ConstantPool, LocalRole, Operand, OperationKind, Place,
    Projection, TerminatorKind, TypedBody, UnaryOp,
};
use crate::types::{prelude::IntrinsicKind, RefMode};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Origin {
    Owner(LocalId),
    Input(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Observation {
    Count,
    /// The Boolean value that means the count is zero.
    EmptyWhen(bool),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Value {
    View(Origin),
    Observed(Origin, Observation),
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Summary {
    input: usize,
    observation: Observation,
    // Returning the length does not prove that the body never reads an element.
    length_only: bool,
}

type Summaries = BTreeMap<BodyId, Summary>;
type State = BTreeMap<LocalId, Value>;

impl PreparedBodyShapeTable {
    /// Start with the two measuring operations. Revisit callers only when
    /// a callee proves a return relation. A cycle cannot justify itself.
    pub(crate) fn prepare_counts(
        &mut self,
        bodies: &BTreeMap<BodyId, &TypedBody>,
        constants: &ConstantPool,
        foreign: &BTreeSet<BodyId>,
    ) {
        let mut callers = BTreeMap::<BodyId, Vec<BodyId>>::new();
        let mut pending = BTreeSet::new();
        for (&id, body) in bodies {
            if measures_count(&self.entries[&id].shape) {
                pending.insert(id);
            }
            for (_, block) in body.iter_blocks() {
                if let TerminatorKind::Call {
                    target: CallTarget::Direct(callee),
                    ..
                } = block.terminator.kind
                {
                    callers.entry(callee).or_default().push(id);
                }
            }
        }
        let mut summaries = Summaries::new();
        while let Some(id) = pending.pop_first() {
            let layout = self.entries.get_mut(&id).expect("prepared body");
            let Some(summary) = analyze(bodies[&id], layout, constants, &summaries) else {
                continue;
            };
            // Check the model itself, but never export its observations.
            // The foreign call marshals the buffer before the callee runs.
            if !foreign.contains(&id) && summaries.insert(id, summary) != Some(summary) {
                pending.extend(callers.get(&id).into_iter().flatten().copied());
            }
        }
    }
}

fn measures_count(shape: &ContextShape) -> bool {
    shape.intrinsic_kinds().values().any(is_count)
}

fn is_count(kind: &IntrinsicKind) -> bool {
    matches!(kind, IntrinsicKind::Len | IntrinsicKind::RowCount)
}

pub(super) fn prepare_single(
    body: &TypedBody,
    layout: &mut PreparedBodyShape,
    pool: &ConstantPool,
) {
    if measures_count(&layout.shape) {
        analyze(body, layout, pool, &Summaries::new());
    }
}

/// Local IDs stay valid when the solver gives a recursive activation new slots.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(in crate::analysis) struct CountFacts {
    edges: BTreeMap<BlockId, (LocalId, bool)>,
    lengths: BTreeMap<ProgramPoint, usize>,
}

impl ContextShape {
    pub(in crate::analysis) fn empty_edge(&self, block: BlockId) -> Option<(SlotId, bool)> {
        let &(owner, empty_when) = self.counts.edges.get(&block)?;
        Some((self.direct_local_slot(owner)?, empty_when))
    }

    pub(in crate::analysis) fn length_input(&self, point: ProgramPoint) -> Option<usize> {
        if self.intrinsic_kind(point) == Some(IntrinsicKind::Len) {
            Some(0)
        } else {
            self.counts.lengths.get(&point).copied()
        }
    }
}

fn analyze(
    body: &TypedBody,
    layout: &mut PreparedBodyShape,
    constants: &ConstantPool,
    summaries: &Summaries,
) -> Option<Summary> {
    let proof = Proof {
        body,
        shape: &layout.shape,
        constants,
    };
    let mut facts = CountFacts::default();
    let mut returns = Vec::new();
    let mut incoming = BTreeMap::<BlockId, State>::new();
    let (order, headers) = flow_order(body);
    // A loop must obtain fresh measurements. Never carry an observation
    // from a previous iteration or a suspended generator into a new one.
    for &header in &headers {
        incoming.insert(header, State::new());
    }
    if !headers.contains(&body.entry) {
        let entry = incoming.entry(body.entry).or_default();
        let params = body
            .iter_locals()
            .filter(|(_, d)| d.role == LocalRole::Parameter);
        for (i, ((local, _), mode)) in params.zip(&layout.parameter_modes).enumerate() {
            if *mode == Some(RefMode::Shared) {
                entry.insert(local, Value::View(Origin::Input(i)));
            }
        }
    }
    for id in order {
        let Some(mut state) = incoming.remove(&id) else {
            continue;
        };
        let block = &body.blocks[id];
        for op in &block.operations {
            proof.operation(&mut state, &op.kind);
        }
        let term = &block.terminator.kind;
        match *term {
            TerminatorKind::Call {
                ref target,
                ref arguments,
                destination,
                ..
            } => {
                let point = ProgramPoint::terminator(id, block.operations.len() as u32);
                let measurement = match target {
                    CallTarget::Direct(callee) => summaries.get(callee).map(|s| {
                        if s.length_only {
                            facts.lengths.insert(point, s.input);
                        }
                        (s.input, s.observation)
                    }),
                    _ => proof
                        .shape
                        .intrinsic_kind(point)
                        .filter(is_count)
                        .map(|_| (0, Observation::Count)),
                };
                let value = measurement.and_then(|(input, observation)| {
                    let arg = arguments.get(input)?.operand.as_local()?;
                    let Value::View(origin) = *state.get(&arg)? else {
                        return None;
                    };
                    Some(Value::Observed(origin, observation))
                });
                proof.write(&mut state, destination, value);
            }
            TerminatorKind::Branch {
                condition: Operand::Local(test),
                ..
            } => {
                if let Some(&Value::Observed(Origin::Owner(root), Observation::EmptyWhen(when))) =
                    state.get(&test)
                {
                    facts.edges.insert(id, (root, when));
                }
            }
            TerminatorKind::Return => returns.push(state.get(&body.return_local).copied()),
            TerminatorKind::Suspend { .. } => state.clear(),
            _ => {}
        }
        // Retain only observations that agree on every incoming path.
        // A straight-line continuation can take the state without a copy.
        let mut next = layout
            .possible_successors(body, id)
            .into_iter()
            .filter(|n| !headers.contains(n));
        let Some(first) = next.next() else { continue };
        let merge = |old: &mut State| old.retain(|key, value| state.get(key) == Some(value));
        for other in next {
            incoming
                .entry(other)
                .and_modify(merge)
                .or_insert_with(|| state.clone());
        }
        incoming.entry(first).and_modify(merge).or_insert(state);
    }
    layout.shape.counts = facts;
    // Every reachable return must describe the same input and observation.
    let Value::Observed(Origin::Input(input), observation) = returns.first().copied().flatten()?
    else {
        return None;
    };
    if !returns.iter().all(|result| *result == returns[0]) {
        return None;
    }
    Some(Summary {
        input,
        observation,
        length_only: crate::analysis::transfer::reads_only_length(&layout.shape, body, input),
    })
}

struct Proof<'a> {
    body: &'a TypedBody,
    shape: &'a ContextShape,
    constants: &'a ConstantPool,
}

impl Proof<'_> {
    fn owner(&self, local: LocalId) -> bool {
        self.shape.direct_local_slot(local).is_some_and(|slot| {
            self.shape.is_owned_array_slot(slot) || self.shape.is_row_view_slot(slot)
        })
    }

    fn forget(&self, state: &mut State, local: LocalId) {
        state.remove(&local);
        if self.owner(local) {
            state.retain(|_, value| match value {
                Value::View(origin) | Value::Observed(origin, _) => *origin != Origin::Owner(local),
            });
        }
    }

    fn write(&self, state: &mut State, destination: PlaceId, value: Option<Value>) {
        if let Some(local) = direct_local_of_place(self.body, destination) {
            self.assign(state, local, value);
        }
    }

    fn assign(&self, state: &mut State, local: LocalId, value: Option<Value>) {
        self.forget(state, local);
        if let Some(value) = value {
            state.insert(local, value);
        }
    }

    fn view(&self, state: &State, source: &Place) -> Option<Value> {
        use Projection::Subslice;
        // A bounded slice can be empty while its owner still contains tasks.
        match source.projections.as_slice() {
            []
            | [Subslice {
                start: None,
                end: None,
            }] if self.owner(source.base) => Some(Value::View(Origin::Owner(source.base))),
            _ if source.is_whole_reborrow() => state.get(&source.base).copied(),
            _ => None,
        }
    }

    fn literal(&self, operand: Operand) -> Option<Scalar> {
        match operand {
            Operand::Constant(id) => Scalar::constant(Some(self.constants), id),
            Operand::Local(id) => self
                .shape
                .constant_local(id)
                .map(|n| Scalar::Int(n.into()))
                .or_else(|| self.shape.branch_constant(id).map(Scalar::Bool)),
        }
    }

    fn compare(&self, state: &State, op: BinaryOp, left: Operand, right: Operand) -> Option<Value> {
        use BinaryOp::*;
        use Observation::*;
        use Scalar::*;
        let observed = |operand: Operand| state.get(&operand.as_local()?).copied();
        // Put the observed value on the left before interpreting the test.
        let (value, op, bound) = if let Some(value) = observed(left) {
            (value, op, self.literal(right)?)
        } else {
            let swapped = match op {
                Lt => Gt,
                Le => Ge,
                Gt => Lt,
                Ge => Le,
                Eq | Ne => op,
                _ => return None,
            };
            (observed(right)?, swapped, self.literal(left)?)
        };
        let Value::Observed(root, observation) = value else {
            return None;
        };
        // Counts are unsigned. Require an equivalence because a known
        // empty array also lets the checker prune the opposite edge.
        let when = match (observation, op, bound) {
            (Count, Eq | Le, Int(0)) | (Count, Lt, Int(1)) => true,
            (Count, Ne | Gt, Int(0)) | (Count, Ge, Int(1)) => false,
            (EmptyWhen(b), Eq, Bool(v)) => b == v,
            (EmptyWhen(b), Ne, Bool(v)) => b != v,
            _ => return None,
        };
        Some(Value::Observed(root, EmptyWhen(when)))
    }

    fn operation(&self, state: &mut State, op: &OperationKind) {
        use OperationKind::*;
        let (destination, value) = match *op {
            Copy {
                source,
                destination,
            }
            | Move {
                source,
                destination,
            } => {
                let local = direct_local_of_place(self.body, source);
                let value = local.and_then(|l| state.get(&l).copied());
                if let (Move { .. }, Some(l)) = (op, local) {
                    self.forget(state, l);
                }
                (destination, value)
            }
            Store {
                destination,
                incoming,
            } => {
                let value = incoming.as_local().and_then(|l| state.get(&l).copied());
                self.assign(state, destination, value);
                return;
            }
            Borrow {
                source,
                mode,
                destination,
            } => {
                let place = &self.body.places[source];
                let value = if mode == RefMode::Shared {
                    self.view(state, place)
                } else {
                    // The borrower can change the value through any alias.
                    self.forget(state, place.base);
                    None
                };
                (destination, value)
            }
            Binary {
                op,
                left,
                right,
                destination,
            } => (destination, self.compare(state, op, left, right)),
            Unary {
                op: UnaryOp::Not,
                argument: Operand::Local(arg),
                destination,
            } => {
                let value = match state.get(&arg) {
                    Some(&Value::Observed(root, Observation::EmptyWhen(when))) => {
                        Some(Value::Observed(root, Observation::EmptyWhen(!when)))
                    }
                    _ => None,
                };
                (destination, value)
            }
            Constant { destination, .. }
            | Unary { destination, .. }
            | Construct { destination, .. }
            | Convert { destination, .. } => (destination, None),
            Drop { target, .. } => {
                if let Some(local) = direct_local_of_place(self.body, target) {
                    self.forget(state, local);
                }
                return;
            }
            StorageDead(local) => return self.forget(state, local),
            StorageLive(local) if self.body.locals[local].role != LocalRole::Parameter => {
                return self.forget(state, local)
            }
            Cleanup { set, .. } => {
                if let Some(cleanup) = self.shape.cleanup_set(set) {
                    for &root in &cleanup.roots {
                        self.forget(state, self.body.places[root].base);
                    }
                } else {
                    state.clear();
                }
                return;
            }
            StorageLive(_) | ProofStart { .. } | ProofAssert { .. } | CheckPlace(_) => return,
        };
        self.write(state, destination, value);
    }
}
