//! Function-local scalar facts for liveness and capability analysis.
//!
//! Cut cycles at their headers and start each header with arbitrary values.
//! Track direct definitions and the conditions under which each operation
//! can continue. Only finite decisions leave a body. The expressions and
//! solver state stay out of capability shapes and function summaries.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::ids::{BlockId, LocalId, PlaceId, ProgramPoint};
use crate::mir::visit::cyclic_blocks;
use crate::mir::{
    flow_order, successors, visit_places, BinaryOp, CleanupSetTable, Constant, ConstantPool,
    LocalRole, NumericType, Operand, OperationKind, Place, Projection, TerminatorKind, TypedBody,
    UnaryOp,
};
use crate::types::{prelude::IntrinsicKind, IntType, RefMode, TypeInterner, TypeKind};

mod counterexample;
mod cvc5;
mod paths;
mod query;
mod regions;
mod smtlib;
mod terms;
mod values;

pub(crate) use counterexample::counterexample;
use paths::{Branch, Observations, Outcomes};
pub(crate) use paths::{Guard, Paths};
use query::Decisions;
pub(crate) use query::Session;
use regions::Region;
pub(crate) use regions::RegionSite;
use terms::{Bool, Int, Terms};
use values::Value;

/// A required scalar decision failed. Never treat this as a feasible path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Failure {
    Unavailable(String),
    Internal(String),
    Limit(String),
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unavailable(message) | Self::Internal(message) | Self::Limit(message) => {
                f.write_str(message)
            }
        }
    }
}

impl std::error::Error for Failure {}

#[derive(Debug, Default, Eq, PartialEq)]
pub(crate) struct Facts {
    pub paths: Paths,
    /// Plain unaliased locals assigned on every path to a read or loop edge.
    pub initialized: BTreeMap<ProgramPoint, Vec<LocalId>>,
    pub safe_arithmetic: BTreeSet<ProgramPoint>,
    pub indices: BTreeMap<LocalId, u64>,
    /// Pairs of single-use evaluated indices into the same owned sequence.
    pub distinct_members: BTreeSet<(LocalId, LocalId)>,
    /// A prepared element retains its absolute position across a join,
    /// even when the temporary used to select it is no longer available.
    pub excluded_positions: BTreeSet<(LocalId, u64)>,
    pub disjoint: BTreeSet<(RegionSite, ProgramPoint, PlaceId)>,
    /// An unavoidable conflict, not merely one satisfying assignment.
    pub overlapping: BTreeSet<(ProgramPoint, ProgramPoint, PlaceId)>,
    /// A dominating move or drop selected this element and no write
    /// could have restored it. Keep the operation and its evaluated index.
    pub vacant_elements: BTreeMap<(ProgramPoint, PlaceId), (ProgramPoint, LocalId)>,
}

#[derive(Clone)]
struct State {
    reach: Bool,
    values: BTreeMap<LocalId, Value>,
    // The expression under which a conditionally assigned scalar is full.
    // Absence means that no assignment has established its presence.
    present: BTreeMap<LocalId, Bool>,
    outcomes: BTreeMap<BlockId, Outcomes>,
    regions: BTreeMap<RegionSite, Region>,
    unrepaired: BTreeSet<ProgramPoint>,
}

impl State {
    fn forget(&mut self, local: LocalId) {
        self.values.remove(&local);
        self.present.remove(&local);
        self.regions.retain(|_, region| region.base != local);
    }

    fn entry() -> Self {
        Self {
            reach: Bool::TRUE,
            values: BTreeMap::new(),
            outcomes: BTreeMap::new(),
            present: BTreeMap::new(),
            regions: BTreeMap::new(),
            unrepaired: BTreeSet::new(),
        }
    }

    fn merge(&mut self, mut other: Self, analysis: &Analysis<'_>) {
        if other.reach == Bool::FALSE {
            return;
        }
        if self.reach == Bool::FALSE {
            *self = other;
            return;
        }
        let terms = &analysis.terms;
        // Keep the common definition of a binding. An expression temporary
        // (including a materialized short-circuit result) can directly
        // select its value with the predecessor's predicate.
        let choice = self.reach;
        self.reach = terms.or(self.reach, other.reach);
        self.values.retain(|local, value| {
            let Some(&right) = other.values.get(local) else {
                return false;
            };
            if *value == right {
                return true;
            }
            let joined = if analysis.body.locals[*local].role == LocalRole::Temporary {
                value.select(terms, choice, right)
            } else {
                // Different assignments give the local a fresh identity
                // shared by all reads after this join.
                analysis.unknown(*local)
            };
            match joined {
                Some(selected) => {
                    *value = selected;
                    true
                }
                None => false,
            }
        });
        // At a join a scalar is present if one predecessor reached this
        // block with the scalar present. Its numeric value can be unknown.
        for (&local, guard) in &mut self.present {
            let right = other.present.remove(&local).unwrap_or(Bool::FALSE);
            if *guard != right {
                *guard = terms.or(terms.and(choice, *guard), terms.and(other.reach, right));
            }
        }
        for (local, guard) in other.present {
            self.present.insert(local, terms.and(other.reach, guard));
        }
        for (block, outcomes) in other.outcomes {
            self.outcomes.entry(block).or_default().merge(outcomes);
        }
        // A snapshot must dominate the access in this acyclic region.
        self.regions
            .retain(|point, _| other.regions.contains_key(point));
        self.unrepaired
            .retain(|point| other.unrepaired.contains(point));
    }
}

struct Analysis<'a> {
    body: &'a TypedBody,
    types: &'a TypeInterner,
    constants: &'a ConstantPool,
    cleanups: &'a CleanupSetTable,
    indices: BTreeSet<LocalId>,
    selections: BTreeSet<LocalId>,
    session: &'a Session,
    observations: Observations,
    terms: Terms,
    decisions: Decisions,
    purpose: Purpose<'a>,
    branches: BTreeMap<BlockId, Branch>,
    may_abort_in: Option<BlockId>,
    result: Facts,
}

impl Analysis<'_> {
    fn possible(&mut self, test: Bool) -> Result<bool, Failure> {
        self.decisions.possible(self.session, &self.terms, test)
    }

    fn check_presence(
        &mut self,
        state: &State,
        point: ProgramPoint,
        local: LocalId,
    ) -> Result<(), Failure> {
        if let Some(&present) = state.present.get(&local) {
            if !self.possible(self.terms.and(state.reach, self.terms.not(present)))? {
                self.result
                    .initialized
                    .entry(point)
                    .or_default()
                    .push(local);
            }
        }
        Ok(())
    }

    fn initial_state(&self, id: BlockId, selector: Option<Int>, header: bool) -> State {
        let mut initial = State::entry();
        if header {
            // An input first used on a short-circuited arm must still
            // denote the same value on the other arm.
            for (local, decl) in self.body.iter_locals() {
                if matches!(decl.role, LocalRole::Parameter | LocalRole::Binding) {
                    self.read(&mut initial, local);
                }
            }
        }
        if let Some(selector) = selector {
            initial.reach = self
                .terms
                .equal(selector, self.terms.constant(id.raw_u64()));
        }
        initial
    }

    fn call(
        &mut self,
        state: &mut State,
        point: ProgramPoint,
        destination: PlaceId,
        arguments: &[crate::mir::CallArgument],
        cyclic: bool,
    ) -> Result<(), Failure> {
        let place = &self.body.places[destination];
        if !place.is_direct() {
            state.unrepaired.clear();
            if matches!(place.projections.as_slice(), [Projection::TupleField(_)]) {
                state.values.remove(&place.base);
            }
            return Ok(());
        }
        // An ordinary return has a fresh identity. A split captures the
        // original view, except where several instances can coexist.
        let value = match self.purpose {
            Purpose::Ownership(intrinsics)
                if !cyclic && intrinsics.get(&point) == Some(&IntrinsicKind::SplitAt) =>
            {
                self.split_at(state, point, arguments)
            }
            _ => None,
        };
        self.write(state, place.base, value)
    }

    fn run(mut self) -> Result<Facts, Failure> {
        let (order, headers) = flow_order(self.body);
        let cyclic = if !headers.is_empty() && matches!(self.purpose, Purpose::Ownership(_)) {
            cyclic_blocks(self.body, &order)
        } else {
            BTreeSet::new()
        };
        let track_paths = !matches!(self.purpose, Purpose::Indices);
        let mut incoming = BTreeMap::new();
        // Acyclic regions can converge after different loop exits. Keep
        // their entry choices exclusive when selecting expression results.
        let entry = (!headers.is_empty()).then(|| self.terms.integer(IntType::Usize));
        for &id in &order {
            let block = &self.body.blocks[id];
            let mut state = incoming
                .remove(&id)
                .unwrap_or_else(|| self.initial_state(id, entry, headers.contains(&id)));
            if track_paths {
                state.observe(self.observations.blocks.contains(&id), &incoming);
            }
            for (index, operation) in block.operations.iter().enumerate() {
                self.operation(
                    &mut state,
                    ProgramPoint::new(id, index as u32),
                    &operation.kind,
                    cyclic.contains(&id),
                )?;
            }
            let term = &block.terminator.kind;
            let branch = match *term {
                TerminatorKind::Branch {
                    condition,
                    then_block,
                    else_block,
                } if then_block != else_block => {
                    let edges = self.branch(&mut state, id, condition);
                    Some((then_block, edges))
                }
                TerminatorKind::Call {
                    ref arguments,
                    destination,
                    ..
                } => {
                    let point = ProgramPoint::terminator(id, block.operations.len() as u32);
                    self.call(
                        &mut state,
                        point,
                        destination,
                        arguments,
                        cyclic.contains(&id),
                    )?;
                    None
                }
                _ => None,
            };
            let arm = matches!(term, TerminatorKind::SwitchTag { .. })
                .then(|| self.terms.integer(IntType::Usize));
            let successors = successors(term);
            // A loop starts with fresh scalar values. Hand off established
            // initialization to the ordinary resource fixed point first.
            if !state.present.is_empty()
                && matches!(self.purpose, Purpose::Ownership(_))
                && successors.iter().any(|target| headers.contains(target))
            {
                let point = ProgramPoint::terminator(id, block.operations.len() as u32);
                for &local in state.present.keys() {
                    self.check_presence(&state, point, local)?;
                }
            }
            let mut outgoing = successors
                .into_iter()
                .filter(|target| !headers.contains(target));
            let Some(first) = outgoing.next() else {
                continue;
            };
            let mut send = |next: BlockId, mut edge: State| {
                if let Some((taken, paths)) = &branch {
                    let arm = (next == *taken) as usize;
                    edge.reach = paths[arm];
                    if track_paths {
                        edge.outcomes.insert(id, Outcomes::one(arm));
                    }
                } else if let Some(selector) = arm {
                    edge.reach = self.terms.and(
                        edge.reach,
                        self.terms
                            .equal(selector, self.terms.constant(next.raw_u64())),
                    );
                }
                match incoming.entry(next) {
                    std::collections::btree_map::Entry::Vacant(entry) => {
                        entry.insert(edge);
                    }
                    std::collections::btree_map::Entry::Occupied(mut entry) => {
                        entry.get_mut().merge(edge, &self)
                    }
                }
            };
            // Straight-line continuations can take the incoming environment.
            for next in outgoing {
                send(next, state.clone());
            }
            send(first, state);
        }
        if !self.branches.is_empty() {
            self.result.paths = self.paths(&order, headers)?;
        }
        Ok(self.result)
    }
}

pub(crate) fn branch_paths(
    session: &Session,
    body: &TypedBody,
    types: &TypeInterner,
    constants: &ConstantPool,
    cleanups: &CleanupSetTable,
) -> Result<Paths, Failure> {
    let analysis = Analysis::new(session, body, types, constants, cleanups, Purpose::Branches);
    Ok(analysis.run()?.paths)
}

/// An element layout needs its constant indices before the worklist starts.
/// Defer every other query until the body is actually reached.
pub(crate) fn constant_indices(
    session: &Session,
    body: &TypedBody,
    types: &TypeInterner,
    constants: &ConstantPool,
    cleanups: &CleanupSetTable,
    candidates: BTreeSet<LocalId>,
) -> Result<BTreeMap<LocalId, u64>, Failure> {
    if candidates.is_empty() {
        return Ok(BTreeMap::new());
    }
    let mut analysis = Analysis::new(session, body, types, constants, cleanups, Purpose::Indices);
    analysis.indices = candidates;
    Ok(analysis.run()?.indices)
}

pub(crate) fn prepare(
    session: &Session,
    body: &TypedBody,
    types: &TypeInterner,
    constants: &ConstantPool,
    cleanups: &CleanupSetTable,
    intrinsics: &BTreeMap<ProgramPoint, IntrinsicKind>,
) -> Result<Facts, Failure> {
    let analysis = Analysis::new(
        session,
        body,
        types,
        constants,
        cleanups,
        Purpose::Ownership(intrinsics),
    );
    analysis.run()
}

enum Purpose<'a> {
    Branches,
    Ownership(&'a BTreeMap<ProgramPoint, IntrinsicKind>),
    Indices,
    Diagnostic,
}

impl<'a> Analysis<'a> {
    fn new(
        session: &'a Session,
        body: &'a TypedBody,
        types: &'a TypeInterner,
        constants: &'a ConstantPool,
        cleanups: &'a CleanupSetTable,
        purpose: Purpose<'a>,
    ) -> Self {
        let mut selections = BTreeSet::new();
        if matches!(purpose, Purpose::Ownership(_)) {
            // Only single-use temporaries can name a specific selection
            // throughout the ownership analysis.
            let mut repeated = BTreeSet::new();
            for (_, block) in body.iter_blocks() {
                for op in &block.operations {
                    visit_places(&op.kind, &mut |id| {
                        for step in &body.places[id].projections {
                            if let Projection::Index(index) = *step {
                                if body.locals[index].role == LocalRole::Temporary
                                    && !selections.insert(index)
                                {
                                    repeated.insert(index);
                                }
                            }
                        }
                    });
                }
            }
            selections.retain(|index| !repeated.contains(index));
        }
        let has_branch = body
            .iter_blocks()
            .any(|(_, block)| matches!(block.terminator.kind, TerminatorKind::Branch { .. }));
        Self {
            body,
            types,
            constants,
            cleanups,
            indices: BTreeSet::new(),
            selections,
            session,
            observations: if has_branch
                && matches!(purpose, Purpose::Ownership(_) | Purpose::Branches)
            {
                Observations::collect(body, types)
            } else {
                Observations::default()
            },
            terms: Terms::default(),
            decisions: Decisions::default(),
            purpose,
            branches: BTreeMap::new(),
            may_abort_in: None,
            result: Facts::default(),
        }
    }
}
