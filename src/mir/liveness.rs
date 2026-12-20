//! End loans at the last use of their holders. The checker and both execution
//! backends see the same drops. Moving a value transfers its loans, so only a
//! non-consuming use or a dead definition needs a new drop.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

mod holders;
use super::symbolic::{branch_paths, GuardMask, Paths};
use super::{
    successors, visit_operands, visit_terminator_operands, CallTarget, CleanupReason,
    CleanupSetTable, ConstantPool, Operation, OperationKind, TerminatorKind, TypedBody,
};
use crate::ids::{BlockId, LocalId, PlaceId};
use crate::types::{Definitions, TypeInterner};
use holders::Holders;

type Places = BTreeSet<PlaceId>;

/// A read keeps the value in its slot. A move (including an operand consumed
/// by a call) and an explicit drop both need the old value but leave no loan
/// behind. Implicit scope cleanup requires no last read of a trivial holder.
#[derive(Clone, Copy)]
enum Access {
    Read,
    Consume,
    Define,
    Clear,
}

struct Event {
    index: usize,
    holder: PlaceId,
    access: Access,
}

impl Event {
    /// Propagate liveness to the previous instruction. Return true when the
    /// instruction leaves a value in storage that no successor can observe.
    fn propagate(&self, live: &mut Places) -> bool {
        match self.access {
            Access::Read => live.insert(self.holder),
            Access::Consume => {
                live.insert(self.holder);
                false
            }
            Access::Define => !live.remove(&self.holder),
            Access::Clear => {
                live.remove(&self.holder);
                false
            }
        }
    }
}

#[derive(Default)]
struct Block {
    events: Vec<Event>,
    successors: Vec<BlockId>,
    predecessors: Vec<BlockId>,
}

type Graph = BTreeMap<BlockId, Block>;

/// The event stream contains only local values relevant to liveness.
/// Projected accesses read the base even when they overwrite a field.
struct Events<'a> {
    body: &'a TypedBody,
    holders: &'a Holders,
    index: usize,
    events: Vec<Event>,
}

impl Events<'_> {
    fn record(&mut self, holder: PlaceId, access: Access) {
        self.events.push(Event {
            index: self.index,
            holder,
            access,
        });
    }

    fn root(&mut self, local: LocalId, access: Access) {
        if let Some(&root) = self.holders.roots.get(&local) {
            self.record(root, access);
        }
        if matches!(access, Access::Read | Access::Consume) {
            for owner in self.holders.lenders.get(&local).into_iter().flatten() {
                if let Some(&root) = self.holders.roots.get(owner) {
                    self.record(root, Access::Read);
                }
            }
        }
    }

    fn local(&mut self, local: LocalId, access: Access) {
        self.root(local, access);
        if let Some(fields) = self.holders.fields.get(&local) {
            for &field in fields.values() {
                self.record(field, access);
            }
        }
    }

    fn place(&mut self, id: PlaceId, access: Access) {
        let p = &self.body.places[id];
        let Some((step, tail)) = p.projections.split_first() else {
            return self.local(p.base, access);
        };
        self.root(p.base, Access::Read);
        if let Some(&field) = self
            .holders
            .fields
            .get(&p.base)
            .and_then(|fields| fields.get(step))
        {
            self.record(
                field,
                if tail.is_empty() {
                    access
                } else {
                    Access::Read
                },
            );
        }
    }

    fn operation(&mut self, op: &OperationKind, cleanups: &CleanupSetTable) {
        use Access::*;
        use OperationKind::*;
        visit_operands(op, &mut |operand| {
            if let Some(id) = operand.as_local() {
                self.local(id, Consume);
            }
        });
        match *op {
            ProofStart { .. } | ProofAssert { .. } => {}
            StorageLive(id) if self.body.locals[id].role == super::LocalRole::Parameter => {
                self.local(id, Define);
            }
            StorageLive(id) | StorageDead(id) => self.local(id, Clear),
            CheckPlace(id) => self.place(id, Read),
            Store { destination, .. } => self.local(destination, Define),
            Drop { target, reason } => {
                let place = &self.body.places[target];
                if place.is_direct() {
                    if let Some(callee) = self.holders.environments.get(&place.base) {
                        self.local(*callee, Read);
                    }
                }
                let access = match reason {
                    CleanupReason::ExplicitDrop | CleanupReason::Temporary => Consume,
                    _ => Clear,
                };
                self.place(target, access);
            }
            Cleanup { set, .. } => {
                for &root in &cleanups.get(set).expect("verified cleanup set").roots {
                    self.place(root, Clear);
                }
            }
            Copy {
                source,
                destination,
            }
            | Move {
                source,
                destination,
            }
            | Borrow {
                source,
                destination,
                ..
            } => {
                let access = if matches!(op, Move { .. }) {
                    Consume
                } else {
                    Read
                };
                self.place(source, access);
                self.place(destination, Define);
            }
            Constant { destination, .. }
            | Construct { destination, .. }
            | Unary { destination, .. }
            | Binary { destination, .. }
            | Convert { destination, .. } => self.place(destination, Define),
        }
    }

    fn terminator(&mut self, term: &TerminatorKind) {
        use Access::*;
        visit_terminator_operands(term, &mut |operand| {
            if let Some(id) = operand.as_local() {
                self.local(id, Consume);
                if matches!(term, TerminatorKind::Call { .. }) {
                    if let Some(lender) = self.holders.arguments.get(&id) {
                        self.local(*lender, Read);
                    }
                }
            }
        });
        match term {
            TerminatorKind::SwitchTag { value, .. } => self.place(*value, Read),
            TerminatorKind::Call {
                target,
                destination,
                ..
            } => {
                match target {
                    CallTarget::Callable(value) => self.place(*value, Read),
                    CallTarget::GeneratorResume { frame } => self.place(*frame, Consume),
                    _ => {}
                }
                self.place(*destination, Define);
            }
            _ => {}
        }
    }
}

fn graph(body: &TypedBody, holders: &Holders, cleanups: &CleanupSetTable) -> Graph {
    let mut graph = Graph::new();
    for (id, block) in body.iter_blocks() {
        let mut events = Events {
            body,
            holders,
            index: 0,
            events: Vec::new(),
        };
        for operation in &block.operations {
            events.operation(&operation.kind, cleanups);
            events.index += 1;
        }
        let term = &block.terminator.kind;
        events.terminator(term);
        let next = successors(term);
        for &target in &next {
            graph.entry(target).or_default().predecessors.push(id);
        }
        let info = graph.entry(id).or_default();
        info.events = events.events;
        info.successors = next;
    }
    graph
}

/// Use a separate liveness equation for each reachable set of branch
/// outcomes. A plain CFG has just one such node per block.
type NodeId = (BlockId, GuardMask);

#[derive(Default)]
struct Node {
    predecessors: Vec<NodeId>,
    live_out: Places,
}

#[derive(Default)]
struct Liveness {
    live_in: Places,
    live_out: Places,
}

type Solution = BTreeMap<BlockId, Liveness>;

/// Build the reachable part of the product graph. Bound the number of
/// additional nodes independently of the ordinary CFG.
fn solve(body: &TypedBody, graph: &Graph, paths: &Paths) -> Option<Solution> {
    let entry = (body.entry, 0);
    let mut nodes = BTreeMap::from([(entry, Node::default())]);
    let mut todo = vec![entry];
    while let Some((id, guards)) = todo.pop() {
        let mut connect = |next, taken| {
            let Some(mask) = paths.successor(id, taken, next, guards) else {
                return;
            };
            let key = (next, mask);
            let target = nodes.entry(key).or_insert_with(|| {
                todo.push(key);
                Node::default()
            });
            target.predecessors.push((id, guards));
        };
        if let TerminatorKind::Branch {
            then_block,
            else_block,
            ..
        } = body.blocks[id].terminator.kind
        {
            connect(then_block, Some(true));
            connect(else_block, Some(false));
        } else {
            for &next in &graph[&id].successors {
                connect(next, None);
            }
        }
        if nodes.len() > graph.len() + 2048 {
            return None;
        }
    }

    // A use on any path through the next iteration keeps the current value
    // alive on the backedge. Each live-out set only grows.
    let mut pending: VecDeque<_> = nodes.keys().rev().copied().collect();
    let mut queued: BTreeSet<_> = nodes.keys().copied().collect();
    let mut solution = Solution::new();
    // If an unusually large graph exhausts this pass, use plain CFG
    // liveness or keep the original lexical cleanup.
    let mut budget = 2_000_000usize;
    while let Some(key @ (id, _)) = pending.pop_front() {
        queued.remove(&key);
        let node = &nodes[&key];
        budget = budget.checked_sub(node.live_out.len() + graph[&id].events.len() + 1)?;
        let mut live = node.live_out.clone();
        for event in graph[&id].events.iter().rev() {
            event.propagate(&mut live);
        }
        if !live.is_empty() {
            for pred in node.predecessors.clone() {
                budget = budget.checked_sub(live.len())?;
                let out = &mut nodes.get_mut(&pred)?.live_out;
                let size = out.len();
                out.extend(&live);
                if size != out.len() && queued.insert(pred) {
                    pending.push_back(pred);
                }
            }
        }
        solution.entry(id).or_default().live_in.extend(live);
    }
    // A physical drop runs in every branch context that reaches its block.
    // It is legal only if none of those contexts needs the old value.
    for ((id, _), node) in nodes {
        solution.get_mut(&id)?.live_out.extend(node.live_out);
    }
    Some(solution)
}

type Drops = BTreeMap<BlockId, BTreeMap<usize, Places>>;

/// Unlike a direct drop, a field drop has to project an existing parent.
/// Walk backwards to the last definition on every incoming path. Reject
/// any path that ends the holder or its parent before the projection.
fn field_present_on_entry(
    graph: &Graph,
    drops: &Drops,
    entry: BlockId,
    block: BlockId,
    root: PlaceId,
    field: PlaceId,
    budget: &mut usize,
) -> bool {
    if block == entry {
        return false;
    }
    let mut pending = graph[&block].predecessors.clone();
    let mut seen = BTreeSet::new();
    while let Some(id) = pending.pop() {
        if !seen.insert(id) {
            continue;
        }
        let info = &graph[&id];
        let Some(left) = budget.checked_sub(info.events.len() + info.predecessors.len() + 1) else {
            *budget = 0;
            return false;
        };
        *budget = left;
        let last = info
            .events
            .iter()
            .rev()
            .find(|event| event.holder == field && !matches!(event.access, Access::Read));
        let after = last.map_or(0, |event| event.index + 1);
        if drops.get(&id).is_some_and(|plan| {
            plan.range(after..)
                .any(|(_, places)| places.contains(&root) || places.contains(&field))
        }) {
            return false;
        }
        match last {
            Some(event) if matches!(event.access, Access::Define) => {}
            None if id != entry => pending.extend(&info.predecessors),
            _ => return false,
        }
    }
    true
}

pub(super) fn end_dead_loans(
    body: &mut TypedBody,
    defs: &Definitions,
    types: &TypeInterner,
    constants: &ConstantPool,
    cleanups: &CleanupSetTable,
    proofs: &super::symbolic::ProofSession,
) {
    let holders = Holders::new(body, defs, types);
    if holders.roots.is_empty() {
        return;
    }
    let graph = graph(body, &holders, cleanups);
    let Some(mut solution) = solve(body, &graph, &Paths::default()) else {
        return;
    };
    let crosses_branch = solution.iter().any(|(id, live)| {
        !live.live_out.is_empty()
            && matches!(
                body.blocks[*id].terminator.kind,
                TerminatorKind::Branch { .. }
            )
    });
    if crosses_branch {
        let paths = branch_paths(proofs, body, types, constants, cleanups);
        if paths != Paths::default() {
            if let Some(refined) = solve(body, &graph, &paths) {
                solution = refined;
            }
        }
    }

    let mut drops = Drops::new();
    let mut projected_entries = BTreeSet::new();
    for (&id, facts) in &solution {
        let block = &graph[&id];
        let operations = &body.blocks[id].operations;
        let mut live = facts.live_out.clone();
        let mut at_exit = live.clone();
        let mut last_access = BTreeMap::new();
        for event in block.events.iter().rev() {
            // A single instruction can both access an alias and define its
            // lender. Only the outgoing value can expire after that instruction.
            let final_access = last_access.insert(event.holder, event.index) != Some(event.index);
            if !event.propagate(&mut live) || !final_access {
                continue;
            }
            if event.index == operations.len() {
                at_exit.insert(event.holder);
            } else {
                // A replacement has two consecutive moves. The second move
                // must restore the referent before any loan can end.
                let after = event.index + 1;
                let paired = operations.get(after).is_some_and(|next| {
                    operations[event.index].starts_replacement(next, &body.places)
                });
                drops
                    .entry(id)
                    .or_default()
                    .entry(after + usize::from(paired))
                    .or_default()
                    .insert(event.holder);
            }
        }
        // A value used on only one arm ends on entry to the other arm. All
        // predecessors agree that the value is dead at this entry. A drop
        // of an already vacant slot has no effect.
        for &next in &block.successors {
            let Some(target) = solution.get(&next) else {
                continue;
            };
            for &holder in at_exit.difference(&target.live_in) {
                if !body.places[holder].is_direct() {
                    projected_entries.insert((next, holder));
                }
                drops
                    .entry(next)
                    .or_default()
                    .entry(0)
                    .or_default()
                    .insert(holder);
            }
        }
    }
    let mut budget = 65_536;
    for (id, field) in projected_entries {
        let base = body.places[field].base;
        let root = holders.roots[&base];
        // The field itself may already be vacant on another incoming edge.
        // A live sibling can still prove that the parent exists on all edges.
        let present = holders.fields[&base].values().any(|&witness| {
            (field == witness || solution[&id].live_in.contains(&witness))
                && field_present_on_entry(
                    &graph,
                    &drops,
                    body.entry,
                    id,
                    root,
                    witness,
                    &mut budget,
                )
        });
        if !present {
            drops
                .entry(id)
                .or_default()
                .entry(0)
                .or_default()
                .remove(&field);
        }
    }
    for (id, mut insertions) in drops {
        let block = &mut body.blocks[id];
        let original = std::mem::take(&mut block.operations);
        let mut source = block.terminator.source;
        for (index, op) in original.into_iter().map(Some).chain([None]).enumerate() {
            if let Some(places) = insertions.remove(&index) {
                for target in holders.drop_order(&body.places, places) {
                    block.operations.push(Operation::new(
                        source,
                        OperationKind::Drop {
                            target,
                            reason: CleanupReason::LastUse,
                        },
                    ));
                }
            }
            if let Some(op) = op {
                source = op.source;
                block.operations.push(op);
            }
        }
    }
}
