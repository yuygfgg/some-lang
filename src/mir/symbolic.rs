//! Scalar path proofs for capability analysis.
//!
//! Cut cycles at their headers and start each header with arbitrary values.
//! Within each acyclic region, a local denotes its current expression. A join
//! selects one incoming environment, including its reachability predicate.
//! Only finite, proved facts leave this pass. No solver state enters a shape.

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};

use z3::ast::{Ast, Bool, Dynamic, Int};
use z3::{Params, SatResult, Solver};

use crate::ids::{BlockId, LocalId, PlaceId, ProgramPoint};
use crate::mir::{
    flow_order, successors, visit_places, BinaryOp, CleanupSetTable, Constant, ConstantPool,
    LocalRole, NumericType, Operand, OperationKind, Place, Projection, TerminatorKind, TypedBody,
    UnaryOp,
};
use crate::types::{prelude::IntrinsicKind, IntTypeExt, RefMode, TypeInterner, TypeKind};

mod counterexample;
mod paths;
mod regions;
mod values;

pub(crate) use counterexample::counterexample;
use paths::Branch;
pub(crate) use paths::{GuardMask, Paths};
use regions::Region;
pub(crate) use regions::RegionSite;
use values::Value;

#[derive(Debug, Default, Eq, PartialEq)]
pub(crate) struct Proofs {
    pub paths: Paths,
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
    outcomes: BTreeMap<BlockId, u8>,
    regions: BTreeMap<RegionSite, Region>,
    unrepaired: BTreeSet<ProgramPoint>,
}

impl State {
    fn forget(&mut self, local: LocalId) {
        self.values.remove(&local);
        self.regions.retain(|_, region| region.base != local);
    }

    fn entry() -> Self {
        Self {
            reach: Bool::from_bool(true),
            values: BTreeMap::new(),
            outcomes: BTreeMap::new(),
            regions: BTreeMap::new(),
            unrepaired: BTreeSet::new(),
        }
    }

    fn merge(&mut self, other: Self) {
        // Entry selectors and switch choices make incoming paths disjoint.
        // Select every local with the same incoming predicate.
        let select = self.reach.clone();
        self.reach = Bool::or(&[&select, &other.reach]).simplify();
        self.values.retain(|local, value| {
            let Some(joined) = other
                .values
                .get(local)
                .and_then(|v| value.select(&select, v))
            else {
                return false;
            };
            *value = joined;
            true
        });
        for (block, outcomes) in other.outcomes {
            *self.outcomes.entry(block).or_default() |= outcomes;
        }
        // A snapshot must dominate the access in this acyclic region.
        self.regions
            .retain(|point, _| other.regions.contains_key(point));
        self.unrepaired
            .retain(|point| other.unrepaired.contains(point));
    }
}

/// Keep one incremental solver per compiler pass, local to the compiling
/// thread. A fresh assertion scope isolates each body, including its inputs.
#[derive(Default)]
pub(crate) struct ProofSession {
    solver: OnceCell<Option<Solver>>,
}

impl ProofSession {
    fn scope(&self) -> Option<&Solver> {
        let solver = self
            .solver
            .get_or_init(|| {
                let mut params = Params::new();
                params.set_u32("rlimit", 30_000);
                let solver = Solver::new();
                solver.set_params(&params).ok()?;
                Some(solver)
            })
            .as_ref()?;
        solver.push();
        Some(solver)
    }
}

/// Keep branch precision independent of index and arithmetic queries.
struct Budget(usize);

impl Budget {
    fn check(&mut self, solver: &Solver, assumptions: &[Bool]) -> SatResult {
        if self.0 == 0 {
            return SatResult::Unknown;
        }
        self.0 -= 1;
        solver.check_assumptions(assumptions)
    }
}

/// A filter for useful queries. An omitted pair preserves both edges.
fn inputs(test: &Bool) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    let mut variables = BTreeSet::new();
    let mut work = vec![Dynamic::from_ast(test)];
    while let Some(term) = work.pop() {
        if !seen.insert(term.get_z3_ast()) {
            continue;
        }
        if term.is_const() {
            if term.as_bool().is_some_and(|b| b.as_bool().is_none())
                || term.as_int().is_some_and(|n| n.as_i128().is_none())
            {
                variables.insert(term.decl().name());
            }
        } else {
            work.extend(term.children());
        }
    }
    variables
}

struct Proof<'a> {
    body: &'a TypedBody,
    types: &'a TypeInterner,
    constants: &'a ConstantPool,
    cleanups: &'a CleanupSetTable,
    aliased: BTreeSet<LocalId>,
    indices: BTreeSet<LocalId>,
    selections: BTreeSet<LocalId>,
    solver: &'a Solver,
    queries: Budget,
    branch_queries: Budget,
    conflict_queries: Budget,
    purpose: Purpose<'a>,
    branches: BTreeMap<BlockId, Branch>,
    result: Proofs,
}

impl Drop for Proof<'_> {
    fn drop(&mut self) {
        self.solver.pop(1).expect("one assertion scope per body");
    }
}

impl Proof<'_> {
    fn check(&mut self, assumptions: &[Bool]) -> SatResult {
        self.queries.check(self.solver, assumptions)
    }

    fn run(mut self) -> Proofs {
        let (order, headers) = flow_order(self.body);
        let cyclic = if !headers.is_empty() && matches!(self.purpose, Purpose::Ownership(_)) {
            cyclic_blocks(self.body, &order)
        } else {
            BTreeSet::new()
        };
        let mut incoming = BTreeMap::new();
        let entry = (!headers.is_empty()).then(|| Int::fresh_const("entry"));
        for &id in &order {
            let block = &self.body.blocks[id];
            let mut state = incoming.remove(&id).unwrap_or_else(|| {
                let mut initial = State::entry();
                if let Some(selector) = &entry {
                    initial.reach = selector.eq(id.raw_u64());
                }
                initial
            });
            for (index, operation) in block.operations.iter().enumerate() {
                self.operation(
                    &mut state,
                    ProgramPoint::new(id, index as u32),
                    &operation.kind,
                    cyclic.contains(&id),
                );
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
                    let place = &self.body.places[destination];
                    if !place.is_direct() {
                        state.unrepaired.clear();
                    }
                    if place.is_direct() {
                        // A cyclic split can have several live instances with
                        // different boundaries. Do not reuse one snapshot.
                        let point = ProgramPoint::terminator(id, block.operations.len() as u32);
                        let value = match self.purpose {
                            Purpose::Ownership(intrinsics)
                                if !cyclic.contains(&id)
                                    && intrinsics.get(&point) == Some(&IntrinsicKind::SplitAt) =>
                            {
                                self.split_at(&mut state, point, arguments)
                            }
                            _ => self.unknown(place.base),
                        };
                        self.write(&mut state, place.base, value);
                    } else if matches!(place.projections.as_slice(), [Projection::TupleField(_)]) {
                        state.values.remove(&place.base);
                    }
                    None
                }
                _ => None,
            };
            let arm =
                matches!(term, TerminatorKind::SwitchTag { .. }).then(|| Int::fresh_const("arm"));
            for next in successors(term) {
                if headers.contains(&next) {
                    continue;
                }
                let mut edge = state.clone();
                if let Some((taken, paths)) = &branch {
                    let arm = (next == *taken) as usize;
                    edge.reach = paths[arm].clone();
                    edge.outcomes.insert(id, 1 << arm);
                } else if let Some(selector) = &arm {
                    edge.reach = Bool::and(&[&state.reach, &selector.eq(next.raw_u64())]);
                }
                match incoming.entry(next) {
                    std::collections::btree_map::Entry::Vacant(entry) => {
                        entry.insert(edge);
                    }
                    std::collections::btree_map::Entry::Occupied(mut entry) => {
                        entry.get_mut().merge(edge)
                    }
                }
            }
        }
        if self.branches.len() > 1 {
            self.relate_branches(&order);
        }
        self.result.paths.set_entries(self.body.entry, headers);
        std::mem::take(&mut self.result)
    }
}

pub(crate) fn branch_paths(
    session: &ProofSession,
    body: &TypedBody,
    types: &TypeInterner,
    constants: &ConstantPool,
    cleanups: &CleanupSetTable,
) -> Paths {
    Proof::new(session, body, types, constants, cleanups, Purpose::Branches)
        .map(|proof| proof.run().paths)
        .unwrap_or_default()
}

/// An element layout needs its constant indices before the worklist starts.
/// Defer every other query until the body is actually reached.
pub(crate) fn constant_indices(
    session: &ProofSession,
    body: &TypedBody,
    types: &TypeInterner,
    constants: &ConstantPool,
    cleanups: &CleanupSetTable,
    candidates: BTreeSet<LocalId>,
) -> BTreeMap<LocalId, u64> {
    if candidates.is_empty() {
        return BTreeMap::new();
    }
    let Some(mut proof) = Proof::new(session, body, types, constants, cleanups, Purpose::Indices)
    else {
        return BTreeMap::new();
    };
    proof.indices = candidates;
    proof.run().indices
}

pub(crate) fn prepare(
    session: &ProofSession,
    body: &TypedBody,
    types: &TypeInterner,
    constants: &ConstantPool,
    cleanups: &CleanupSetTable,
    intrinsics: &BTreeMap<ProgramPoint, IntrinsicKind>,
) -> Proofs {
    Proof::new(
        session,
        body,
        types,
        constants,
        cleanups,
        Purpose::Ownership(intrinsics),
    )
    .map(Proof::run)
    .unwrap_or_default()
}

enum Purpose<'a> {
    Branches,
    Ownership(&'a BTreeMap<ProgramPoint, IntrinsicKind>),
    Indices,
    Diagnostic,
}

impl<'a> Proof<'a> {
    fn new(
        session: &'a ProofSession,
        body: &'a TypedBody,
        types: &'a TypeInterner,
        constants: &'a ConstantPool,
        cleanups: &'a CleanupSetTable,
        purpose: Purpose<'a>,
    ) -> Option<Self> {
        // The ordinary checker remains authoritative when an optional refinement
        // exceeds its budget. Bound both expression construction and solver work.
        if body.blocks.len() > 160 || body.locals.len() > 1024 {
            return None;
        }
        let mut aliased = BTreeSet::new();
        let mut has_branch = false;
        let mut has_borrow = false;
        let mut selections = BTreeSet::new();
        let mut repeated = BTreeSet::new();
        let mut arithmetic = false;
        let mut operations = 0;
        for (_, block) in body.iter_blocks() {
            operations += block.operations.len();
            has_branch |= matches!(block.terminator.kind, TerminatorKind::Branch { .. });
            for operation in &block.operations {
                if matches!(purpose, Purpose::Ownership(_)) {
                    visit_places(&operation.kind, &mut |id| {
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
                arithmetic |= matches!(
                    operation.kind,
                    OperationKind::Binary {
                        op: BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul,
                        ..
                    } | OperationKind::Unary {
                        op: UnaryOp::Neg,
                        ..
                    } | OperationKind::Convert { .. }
                );
                if let OperationKind::Borrow { source, mode, .. } = operation.kind {
                    let place = &body.places[source];
                    if matches!(
                        place.projections.as_slice(),
                        [] | [Projection::TupleField(_)]
                    ) && mode == RefMode::Exclusive
                    {
                        aliased.insert(place.base);
                    }
                    has_borrow |= matches!(
                        place.projections.last(),
                        Some(Projection::Subslice { .. } | Projection::Index(_))
                    );
                }
            }
        }
        selections.retain(|index| !repeated.contains(index));
        let useful = match purpose {
            Purpose::Branches => has_branch,
            Purpose::Ownership(_) => has_branch || has_borrow || arithmetic || selections.len() > 1,
            Purpose::Indices | Purpose::Diagnostic => true,
        };
        if operations > 4096 || !useful {
            return None;
        }
        Some(Proof {
            body,
            types,
            constants,
            cleanups,
            aliased,
            indices: BTreeSet::new(),
            selections,
            solver: session.scope()?,
            queries: Budget(128),
            branch_queries: Budget(128),
            conflict_queries: Budget(32),
            purpose,
            branches: BTreeMap::new(),
            result: Proofs::default(),
        })
    }
}

/// A snapshot taken before a loop is unique. One taken in the loop may
/// have several live instances. Traverse the reverse graph in decreasing
/// finish order to find exactly the strongly connected components.
fn cyclic_blocks(body: &TypedBody, order: &[BlockId]) -> BTreeSet<BlockId> {
    let mut predecessors = BTreeMap::<BlockId, Vec<BlockId>>::new();
    let mut cyclic = BTreeSet::new();
    for &block in order {
        for target in successors(&body.blocks[block].terminator.kind) {
            if target == block {
                cyclic.insert(block);
            }
            predecessors.entry(target).or_default().push(block);
        }
    }
    let mut seen = BTreeSet::new();
    for &root in order {
        let mut pending = vec![root];
        let mut component = Vec::new();
        while let Some(block) = pending.pop() {
            if seen.insert(block) {
                component.push(block);
                pending.extend(predecessors.remove(&block).unwrap_or_default());
            }
        }
        if component.len() > 1 {
            cyclic.extend(component);
        }
    }
    cyclic
}
