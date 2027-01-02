//! A finite transition table for the feasible outcomes of related tests.
//!
//! Each history denotes a conjunction of evaluated branch outcomes. We
//! extend only histories that reach the test and only with feasible arms.
//! An unobserved branch leaves the history unchanged. Both consumers walk
//! the same table without retaining expressions or a solver.

use super::*;
use terms::Id;

/// A body-local index. Zero denotes the empty history.
pub(crate) type Guard = usize;

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Paths {
    transitions: BTreeMap<(BlockId, Guard), [Option<Guard>; 2]>,
    entries: BTreeSet<BlockId>,
}

impl Paths {
    pub(crate) fn resets(&self, block: BlockId) -> bool {
        self.entries.contains(&block)
    }

    pub(crate) fn branch(&self, block: BlockId, taken: bool, guard: Guard) -> Option<Guard> {
        self.transitions
            .get(&(block, guard))
            .map_or(Some(guard), |pair| pair[taken as usize])
    }

    pub(crate) fn successor(
        &self,
        block: BlockId,
        taken: Option<bool>,
        target: BlockId,
        guard: Guard,
    ) -> Option<Guard> {
        let guard = match taken {
            Some(taken) => self.branch(block, taken, guard)?,
            None => guard,
        };
        Some(if self.resets(target) { 0 } else { guard })
    }
}

pub(super) struct Branch {
    test: Bool,
    reach: Bool,
    inputs: BTreeSet<Id>,
    record: bool,
}

/// A conditional action can leave different permissions at a later join.
/// Plain scalar updates already have value versions. They only affect
/// ownership if the local can be vacant or borrowed. An expression temporary
/// alone (for example a tag passed straight to a call) needs no history.
#[derive(Default)]
pub(super) struct Observations {
    pub blocks: BTreeSet<BlockId>,
    pub scalars: BTreeSet<LocalId>,
}

impl Observations {
    pub fn collect(body: &TypedBody, types: &TypeInterner) -> Self {
        use crate::mir::{
            visit_operands, visit_terminator_operands, BindingMutability, CleanupReason,
        };
        use OperationKind::*;

        // A direct, copy-only scalar needs just its initialization predicate.
        // A move, a borrow, or a call that takes the local itself requires
        // the ordinary resource state, including all holders and dependencies.
        let mut scalars = BTreeSet::new();
        let mut resources = BTreeSet::new();
        for (id, decl) in body.iter_locals() {
            if !matches!(
                types.get(decl.ty),
                Some(TypeKind::Bool | TypeKind::Integer(_) | TypeKind::Float(_) | TypeKind::Void)
            ) {
                resources.insert(id);
            } else if decl.role == LocalRole::Binding
                && decl.binding_mutability == BindingMutability::VacantMutable
            {
                scalars.insert(id);
            }
        }
        for (_, block) in body.iter_blocks() {
            visit_terminator_operands(&block.terminator.kind, &mut |op| {
                resources.extend(op.as_local());
            });
            for operation in &block.operations {
                visit_operands(&operation.kind, &mut |op| {
                    resources.extend(op.as_local());
                });
                match operation.kind {
                    Move { source, .. }
                    | Borrow { source, .. }
                    | Drop {
                        target: source,
                        reason: CleanupReason::ExplicitDrop,
                    } => {
                        resources.insert(body.places[source].base);
                    }
                    _ => {}
                }
            }
        }
        resources.retain(|&id| body.locals[id].role != LocalRole::Temporary);
        scalars.retain(|id| !resources.contains(id));
        let blocks = body
            .iter_blocks()
            .filter_map(|(id, block)| {
                let visible = block.operations.iter().any(|op| match op.kind {
                    Borrow { .. } => true,
                    Store { destination, .. } => resources.contains(&destination),
                    _ => {
                        let mut used = false;
                        visit_places(&op.kind, &mut |p| {
                            used |= resources.contains(&body.places[p].base)
                        });
                        used
                    }
                });
                visible.then_some(id)
            })
            .collect();
        Self { blocks, scalars }
    }
}

/// Only an effect on a path that reaches a join can make the two states
/// differ there. In particular, an early return cannot affect a later join.
#[derive(Clone, Copy, Default)]
pub(super) struct Outcomes {
    arms: [bool; 2],
    observed: bool,
}

impl Outcomes {
    pub fn one(arm: usize) -> Self {
        Self {
            arms: [arm == 0, arm == 1],
            observed: false,
        }
    }

    fn joined(self) -> bool {
        self.arms == [true; 2]
    }

    pub fn merge(&mut self, other: Self) {
        self.arms[0] |= other.arms[0];
        self.arms[1] |= other.arms[1];
        self.observed |= other.observed;
    }
}

impl State {
    /// The two arms of a short-circuit test can both reach the same
    /// operation without all paths going through it. For `a || b`, both
    /// values of `a` reach the true block, but the false continuation is
    /// still pending. Only close an unobserved decision at its full join.
    pub(super) fn observe(&mut self, visible: bool, pending: &BTreeMap<BlockId, State>) {
        self.outcomes.retain(|source, outcomes| {
            if outcomes.joined()
                && !outcomes.observed
                && !pending.values().any(|s| s.outcomes.contains_key(source))
            {
                return false;
            }
            outcomes.observed |= visible;
            true
        });
    }
}

impl Analysis<'_> {
    pub(super) fn branch(
        &mut self,
        state: &mut State,
        block: BlockId,
        condition: Operand,
    ) -> [Bool; 2] {
        let t = &self.terms;
        let test = match self.operand(state, condition) {
            Some(Value::Predicate(b)) => b,
            _ => t.predicate(),
        };
        let reach = state.reach;
        if !matches!(self.purpose, Purpose::Indices) {
            let inputs = t.inputs(test.0);
            // A joined test can matter through other comparisons, including
            // dominating ones. Follow the transitive closure of shared inputs.
            let mut related = inputs.clone();
            loop {
                let before = related.len();
                for (&id, outcomes) in &state.outcomes {
                    let earlier = self.branches.get_mut(&id).expect("preceding branch");
                    if !related.is_disjoint(&earlier.inputs) {
                        related.extend(&earlier.inputs);
                        earlier.record |= outcomes.joined() && outcomes.observed;
                    }
                }
                if before == related.len() {
                    break;
                }
            }
            self.branches.insert(
                block,
                Branch {
                    test,
                    reach,
                    inputs,
                    record: false,
                },
            );
        }
        [t.and(reach, t.not(test)), t.and(reach, test)]
    }

    /// Histories are private to one invocation and one loop iteration.
    /// Save only a transition that excludes an arm or distinguishes its
    /// successors. Every retained distinction has the same lifetime as the
    /// resource state that depends on it, even after the final test.
    pub(super) fn paths(
        &mut self,
        order: &[BlockId],
        headers: BTreeSet<BlockId>,
    ) -> Result<Paths, Failure> {
        let mut paths = Paths::default();
        let mut guards = BTreeMap::from([(Bool::TRUE, 0)]);
        let mut incoming = BTreeMap::<BlockId, BTreeSet<Bool>>::new();
        for &block in order {
            if block == self.body.entry || headers.contains(&block) {
                incoming.entry(block).or_default().insert(Bool::TRUE);
            }
            let Some(histories) = incoming.remove(&block) else {
                continue;
            };
            let term = &self.body.blocks[block].terminator.kind;
            let (
                TerminatorKind::Branch {
                    then_block,
                    else_block,
                    ..
                },
                Some(branch),
            ) = (term, self.branches.get(&block))
            else {
                for target in successors(term) {
                    if !headers.contains(&target) {
                        incoming.entry(target).or_default().extend(&histories);
                    }
                }
                continue;
            };
            let (test, reach, record) = (branch.test, branch.reach, branch.record);
            for history in histories {
                let current = guards[&history];
                let t = &self.terms;
                let arms = [t.not(test), test];
                let possible = self.decisions.arms(self.session, t, history, reach, test)?;
                let mut next = [None; 2];
                for (i, target) in [*else_block, *then_block].into_iter().enumerate() {
                    if !possible[i] {
                        continue;
                    }
                    let outcome = if record && possible[1 - i] {
                        t.and(history, arms[i])
                    } else {
                        history
                    };
                    let index = guards.len();
                    next[i] = Some(*guards.entry(outcome).or_insert(index));
                    if !headers.contains(&target) {
                        incoming.entry(target).or_default().insert(outcome);
                    }
                }
                if next != [Some(current); 2] {
                    paths.transitions.insert((block, current), next);
                }
            }
        }
        if guards.len() > 1 {
            paths.entries = headers;
            paths.entries.insert(self.body.entry);
        }
        Ok(paths)
    }
}
