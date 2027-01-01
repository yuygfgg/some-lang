//! Solver table data for interprocedural tabulation.
//!
//! This module owns only the deterministic container types: immutable context
//! keys, context records, waiters, and their allocators. It deliberately does
//! not implement the worklist algorithm.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::{Arc, OnceLock};

use super::point_states::Snapshot;

use crate::analysis::boundary::CallMapping;
use crate::analysis::state::AbstractState;
use crate::analysis::transfer::{FailureReason, FrameSuspension};
use crate::ids::{
    BlockId, BodyId, CallSiteId, ContextId, FrameStateId, IdCounter, IdOverflow, ImplementationId,
    LoanRoleId, PlaceId, ProgramPoint, SlotId, TypeId, WaiterId,
};

/// The exit table label for a returning partition.
///
/// Non-`Result` bodies use [`ExitLabel::Ordinary`]. A body whose return local
/// carries the prelude `Result` type splits its returning partitions into
/// [`ExitLabel::Ok`] and [`ExitLabel::Err`] using the fixed return carrier
/// position.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum ExitLabel {
    /// The ordinary return path of a non-`Result` body.
    Ordinary,
    /// The `Ok` return path.
    Ok,
    /// The `Err` return path.
    Err,
}

impl fmt::Display for ExitLabel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ExitLabel::Ordinary => f.write_str("Ordinary"),
            ExitLabel::Ok => f.write_str("Ok"),
            ExitLabel::Err => f.write_str("Err"),
        }
    }
}

/// Immutable identity of one tabulated context.
///
/// The caller supplies interned type IDs in declaration order. The entry
/// state is normalized before interning.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct ContextKey {
    /// The body being tabulated.
    pub body: BodyId,
    /// The admitted generic arguments in declaration order.
    pub type_arguments: Vec<TypeId>,
    /// The canonical entry state.
    pub entry: AbstractState,
    /// Callable implementations bound by the entry. Empty for direct calls.
    pub implementations: Vec<ImplementationId>,
    pub(crate) shared_slices: BTreeMap<crate::ids::LoanRoleId, (u64, u64)>,
    pub(crate) index_arguments: BTreeMap<crate::ids::LocalId, u64>,
    /// The imported grant controls writes and which loans a child hands back.
    pub(crate) shared_modes: BTreeMap<crate::ids::LoanRoleId, crate::types::RefMode>,
    /// Spawn transfers the closure to the child. An ordinary call borrows it.
    pub(crate) owns_environment: bool,
}

impl ContextKey {
    /// Construct a canonical context key.
    pub fn new(body: BodyId, type_arguments: Vec<TypeId>, entry: AbstractState) -> Self {
        Self {
            body,
            type_arguments,
            entry: entry.normalized(),
            implementations: Vec::new(),
            shared_slices: BTreeMap::new(),
            index_arguments: BTreeMap::new(),
            shared_modes: BTreeMap::new(),
            owns_environment: false,
        }
    }

    /// Attach the sorted, deduplicated implementation bindings for a callable
    /// dispatch context.
    pub fn with_implementations(mut self, mut implementations: Vec<ImplementationId>) -> Self {
        implementations.sort_unstable();
        implementations.dedup();
        self.implementations = implementations;
        self
    }
}

/// The mutable table data for one context.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContextData {
    key: Arc<ContextKey>,
    /// Joined input states at reached points.
    pub nodes: super::point_states::PointStates,
    /// Exit states by label.
    pub exits: BTreeMap<ExitLabel, AbstractState>,
    /// Generator suspension exits keyed by prepared frame state.
    pub suspensions: BTreeMap<FrameStateId, FrameSuspension>,
    /// The joined generator completion state, when a completion path exists.
    pub generator_completed: Option<AbstractState>,
    /// A required safety check failed in this context.
    pub bad: bool,
    /// The program points that made this context Bad.
    ///
    /// This is diagnostic evidence only. A context can also be marked Bad
    /// because a callee is Bad; in that case the propagation point is recorded
    /// here as well as the original callee point.
    pub bad_points: BTreeSet<ProgramPoint>,
    /// Distinct local failures in visit order. A propagated Bad point has no
    /// local reason. Revisiting a point can expose a different requirement.
    pub bad_reasons: BTreeMap<ProgramPoint, Vec<FailureReason>>,
    /// The context can abort without a continuing exit.
    pub may_abort: bool,
    /// Whether this invocation can suspend its current task.
    pub may_park: bool,
    /// Parking caused by instructions, callbacks, and cleanup inside the body.
    /// For a foreign model this excludes the opaque implementation itself.
    pub body_may_park: bool,
    /// Implicit cleanup can enter this body with state outside the tabulated entries.
    pub(crate) has_opaque_entry: bool,
    /// Calls and child entries safe on a worker stack in this context.
    pub(crate) no_park_calls: BTreeSet<CallSiteId>,
    /// Reached blocks that can abort, used to select effects for one resume.
    pub(crate) abort_blocks: BTreeSet<BlockId>,
    /// Waiters that observe this context's exits.
    pub waiters: BTreeSet<WaiterId>,
}

impl ContextData {
    /// Create an empty record for a canonical key.
    pub fn new(key: ContextKey) -> Self {
        Self {
            key: Arc::new(key),
            nodes: Default::default(),
            exits: BTreeMap::new(),
            suspensions: BTreeMap::new(),
            generator_completed: None,
            bad: false,
            bad_points: BTreeSet::new(),
            bad_reasons: BTreeMap::new(),
            may_abort: false,
            may_park: true,
            body_may_park: true,
            has_opaque_entry: false,
            no_park_calls: BTreeSet::new(),
            abort_blocks: BTreeSet::new(),
            waiters: BTreeSet::new(),
        }
    }

    /// Record a failure detected here or propagated from a callee.
    ///
    /// Returns `true` when this is the first time the context becomes Bad.
    pub fn record_bad(&mut self, point: ProgramPoint, reason: Option<FailureReason>) -> bool {
        let first = !self.bad;
        self.bad = true;
        self.bad_points.insert(point);
        if let Some(reason) = reason {
            let at_point = self.bad_reasons.entry(point).or_default();
            if !at_point.contains(&reason) {
                at_point.push(reason);
            }
        }
        first
    }

    /// The immutable context key.
    pub fn key(&self) -> &ContextKey {
        &self.key
    }

    /// Total stored facts in the canonical entry, node, and exit states.
    pub fn fact_count(&self) -> usize {
        self.key
            .entry
            .fact_count()
            .saturating_add(self.nodes.fact_count())
            .saturating_add(
                self.exits
                    .values()
                    .map(AbstractState::fact_count)
                    .sum::<usize>(),
            )
            .saturating_add(
                self.suspensions
                    .values()
                    .map(|suspension| suspension.state.fact_count())
                    .sum::<usize>(),
            )
            .saturating_add(
                self.generator_completed
                    .as_ref()
                    .map(AbstractState::fact_count)
                    .unwrap_or(0),
            )
    }
}

/// Immutable interning table keyed by [`ContextKey`].
#[derive(Clone, Debug, Default)]
pub struct ContextTable {
    entries: BTreeMap<ContextId, ContextData>,
    keys: BTreeMap<Arc<ContextKey>, ContextId>,
    counter: IdCounter<ContextId>,
}

impl ContextTable {
    /// Create an empty context table.
    pub fn new() -> Self {
        Self::default()
    }

    /// Intern a canonical key, returning its ID and whether it was new.
    pub fn intern(&mut self, key: ContextKey) -> Result<(ContextId, bool), IdOverflow> {
        if let Some(id) = self.keys.get(&key) {
            return Ok((*id, false));
        }
        let id = self.counter.alloc()?;
        // The index and the record share the immutable entry state.
        let data = ContextData::new(key);
        self.keys.insert(Arc::clone(&data.key), id);
        self.entries.insert(id, data);
        Ok((id, true))
    }

    /// Resolve a context record.
    pub fn get(&self, id: ContextId) -> Option<&ContextData> {
        self.entries.get(&id)
    }

    /// Mutably resolve a context record.
    pub fn get_mut(&mut self, id: ContextId) -> Option<&mut ContextData> {
        self.entries.get_mut(&id)
    }

    /// Resolve the ID for an already interned key.
    pub fn id_for(&self, key: &ContextKey) -> Option<ContextId> {
        self.keys.get(key).copied()
    }

    /// Iterate contexts in ID order.
    pub fn iter(&self) -> impl Iterator<Item = (ContextId, &ContextData)> {
        self.entries.iter().map(|(id, data)| (*id, data))
    }

    /// Number of interned contexts.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// True when no context has been interned.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Total stored facts across all contexts.
    pub fn fact_count(&self) -> usize {
        self.entries
            .values()
            .map(ContextData::fact_count)
            .fold(0_usize, usize::saturating_add)
    }

    /// Counts used by solver limits. Waiter count is zero because waiters live
    /// in [`WaiterTable`]; use [`table_counts`] for the combined value.
    pub fn counts(&self) -> TableCounts {
        TableCounts {
            contexts: self.len(),
            waiters: 0,
            facts: self.fact_count(),
        }
    }
}

/// One suspended caller waiting for a callee context.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Waiter {
    /// The suspended caller context.
    pub caller: ContextId,
    /// The call site inside the caller body.
    pub call_site: CallSiteId,
    /// The caller program point that names the call terminator.
    pub call_point: ProgramPoint,
    /// The callee context.
    pub callee: ContextId,
    /// The caller continuation block.
    pub continuation: BlockId,
    /// The caller destination place.
    pub destination: PlaceId,
    /// The selected receiver. Two elements can call the same body with
    /// the same entry state and still require different capture updates.
    pub callable_slot: Option<SlotId>,
    /// The parameter and role mapping for this call.
    pub mapping: CallMapping,
    /// The caller state with the boundary component suspended.
    pub suspended_caller: AbstractState,
}

type WaiterIdentity = (
    ContextId,
    ProgramPoint,
    ContextId,
    BlockId,
    PlaceId,
    Option<SlotId>,
    // One call point can dispatch different lenders to the same context.
    Option<(SlotId, LoanRoleId)>,
);

fn identity(waiter: &Waiter) -> WaiterIdentity {
    (
        waiter.caller,
        waiter.call_point,
        waiter.callee,
        waiter.continuation,
        waiter.destination,
        waiter.callable_slot,
        waiter.mapping.shared_origin(),
    )
}

/// Solver reads use load() and release expanded facts after applying the
/// exit. A borrowed public inspection pins its own copy until the next join.
#[derive(Clone, Debug)]
struct WaiterRecord {
    waiter: Waiter,
    saved: Option<Snapshot>,
    expanded: OnceLock<Box<Waiter>>,
}

impl WaiterRecord {
    fn new(mut waiter: Waiter) -> Self {
        let saved = Snapshot::take(&mut waiter.suspended_caller);
        Self {
            waiter,
            saved,
            expanded: OnceLock::new(),
        }
    }

    fn size(&self) -> (usize, usize) {
        match &self.saved {
            Some(saved) => saved.size(),
            None => (
                self.waiter.suspended_caller.fact_count(),
                self.waiter.suspended_caller.entry_count(),
            ),
        }
    }

    fn load(&self) -> Waiter {
        let mut waiter = self.waiter.clone();
        if let Some(saved) = &self.saved {
            waiter.suspended_caller = saved.load();
        }
        waiter
    }

    fn get(&self) -> &Waiter {
        if self.saved.is_none() {
            return &self.waiter;
        }
        self.expanded.get_or_init(|| Box::new(self.load()))
    }

    fn get_mut(&mut self) -> &mut Waiter {
        if let Some(saved) = self.saved.take() {
            self.waiter.suspended_caller = self
                .expanded
                .take()
                .map(|w| w.suspended_caller)
                .unwrap_or_else(|| saved.load());
        }
        &mut self.waiter
    }

    fn join(&mut self, caller: AbstractState) {
        let existing = self.get_mut();
        if existing.suspended_caller != caller {
            existing.suspended_caller = existing.suspended_caller.join(&caller).normalized();
        }
        self.saved = Snapshot::take(&mut existing.suspended_caller);
    }
}

/// Waiters indexed by structural identity.
#[derive(Clone, Debug, Default)]
pub struct WaiterTable {
    entries: BTreeMap<WaiterId, WaiterRecord>,
    identities: BTreeMap<WaiterIdentity, WaiterId>,
    counter: IdCounter<WaiterId>,
}

impl WaiterTable {
    /// Create an empty waiter table.
    pub fn new() -> Self {
        Self::default()
    }

    /// Insert a waiter, deduplicating by structural identity.
    ///
    /// The returned boolean is `true` when a new waiter was inserted. When an
    /// equivalent waiter already exists, its suspended caller state is joined
    /// with the new state while the original mapping is retained; the solver
    /// re-applies known exits after the join.
    pub fn insert_dedup(&mut self, waiter: Waiter) -> Result<(WaiterId, bool), IdOverflow> {
        let key = identity(&waiter);
        if let Some(id) = self.identities.get(&key).copied() {
            if let Some(existing) = self.entries.get_mut(&id) {
                existing.join(waiter.suspended_caller);
            }
            return Ok((id, false));
        }
        let id = self.counter.alloc()?;
        self.identities.insert(key, id);
        self.entries.insert(id, WaiterRecord::new(waiter));
        Ok((id, true))
    }

    pub(super) fn load(&self, id: WaiterId) -> Option<Waiter> {
        Some(self.entries.get(&id)?.load())
    }

    pub(super) fn size(&self, id: WaiterId) -> Option<(usize, usize)> {
        Some(self.entries.get(&id)?.size())
    }

    pub(super) fn site(&self, id: WaiterId) -> (ContextId, ProgramPoint) {
        let waiter = &self.entries[&id].waiter;
        (waiter.caller, waiter.call_point)
    }

    pub(super) fn calls(&self) -> impl Iterator<Item = (ContextId, CallSiteId, ContextId)> + '_ {
        self.entries.values().map(|record| {
            let waiter = &record.waiter;
            (waiter.caller, waiter.call_site, waiter.callee)
        })
    }

    /// Resolve a waiter.
    pub fn get(&self, id: WaiterId) -> Option<&Waiter> {
        self.entries.get(&id).map(WaiterRecord::get)
    }

    /// Mutably resolve a waiter.
    pub fn get_mut(&mut self, id: WaiterId) -> Option<&mut Waiter> {
        self.entries.get_mut(&id).map(WaiterRecord::get_mut)
    }

    /// Resolve the ID for an existing structural identity.
    pub fn id_for(&self, waiter: &Waiter) -> Option<WaiterId> {
        self.identities.get(&identity(waiter)).copied()
    }

    /// Iterate waiters in ID order.
    pub fn iter(&self) -> impl Iterator<Item = (WaiterId, &Waiter)> {
        self.entries.iter().map(|(id, waiter)| (*id, waiter.get()))
    }

    /// Number of waiters.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// True when no waiter exists.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Total suspended-caller facts across all waiters.
    pub fn fact_count(&self) -> usize {
        self.entries
            .values()
            .map(|waiter| waiter.size().0)
            .fold(0_usize, usize::saturating_add)
    }

    /// Counts used by solver limits.
    pub fn counts(&self) -> TableCounts {
        TableCounts {
            contexts: 0,
            waiters: self.len(),
            facts: self.fact_count(),
        }
    }
}

/// Counts used to check solver limits.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct TableCounts {
    /// Number of interned contexts.
    pub contexts: usize,
    /// Number of registered waiters.
    pub waiters: usize,
    /// Number of stored facts across contexts and waiters.
    pub facts: usize,
}

/// Combined counts for a context and waiter table.
pub fn table_counts(contexts: &ContextTable, waiters: &WaiterTable) -> TableCounts {
    TableCounts {
        contexts: contexts.len(),
        waiters: waiters.len(),
        facts: contexts.fact_count().saturating_add(waiters.fact_count()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analysis::boundary::CallMapping;
    use crate::analysis::facts::MayFact;
    use crate::analysis::partitions::PartitionKey;
    use crate::analysis::state::BaseState;
    use crate::ids::{LoanRoleId, SlotId, StorageRoleId};

    fn empty_state() -> AbstractState {
        AbstractState::single(
            PartitionKey::empty(),
            BaseState::reachable(BTreeSet::new(), BTreeSet::new()),
        )
    }

    fn mapping() -> CallMapping {
        CallMapping {
            parameter_pairs: Vec::new(),
            argument_targets: Vec::new(),
            shared_storage: BTreeSet::new(),
            shared_loans: BTreeSet::new(),
            argument_slots: Vec::new(),
            callee_return_slot: SlotId::from_u32(9),
            caller_destination_slot: SlotId::from_u32(8),
            callee_local_roles: BTreeSet::new(),
            callee_local_storage: BTreeSet::new(),
            callee_local_loans: BTreeSet::new(),
            callee_local_allocations: BTreeSet::new(),
            shared_targets: BTreeSet::new(),
            vacant_targets: BTreeSet::new(),
            ordinary_targets: BTreeSet::new(),
            ..CallMapping::default()
        }
    }

    #[test]
    fn equivalent_keys_intern_to_one_id() {
        let mut table = ContextTable::new();
        let mut may = BTreeSet::new();
        may.insert(MayFact::live_loan(LoanRoleId::from_u32(1)));
        let mut reversed_may = BTreeSet::new();
        reversed_may.insert(MayFact::live_loan(LoanRoleId::from_u32(1)));
        let entry = AbstractState::single(
            PartitionKey::empty(),
            BaseState::reachable(reversed_may, BTreeSet::new()),
        );
        let key = ContextKey::new(BodyId::from_u32(0), Vec::new(), entry);
        let (first, first_new) = table.intern(key.clone()).unwrap();
        let (second, second_new) = table.intern(key).unwrap();
        assert_eq!(first, second);
        assert!(first_new);
        assert!(!second_new);
        assert_eq!(table.len(), 1);
        assert_eq!(table.fact_count(), 1);
    }

    #[test]
    fn different_type_arguments_are_distinct() {
        let mut table = ContextTable::new();
        let entry = empty_state();
        let (left, _) = table
            .intern(ContextKey::new(
                BodyId::from_u32(0),
                vec![TypeId::from_u32(1)],
                entry.clone(),
            ))
            .unwrap();
        let (right, _) = table
            .intern(ContextKey::new(
                BodyId::from_u32(0),
                vec![TypeId::from_u32(2)],
                entry,
            ))
            .unwrap();
        assert_ne!(left, right);
        assert_eq!(table.len(), 2);
    }

    #[test]
    fn revisits_keep_distinct_evidence_without_changing_solver_status() {
        use crate::diagnostic::CapabilityCode;

        let key = ContextKey::new(BodyId::from_u32(0), Vec::new(), empty_state());
        let mut context = ContextData::new(key);
        let point = ProgramPoint::new(BlockId::from_u32(0), 0);
        let first = FailureReason::new(CapabilityCode::MissingPermission, "unresolved target");
        let second = FailureReason::new(CapabilityCode::ConflictingBorrow, "conflict");
        assert!(context.record_bad(point, None));
        assert!(!context.record_bad(point, Some(first.clone())));
        assert!(!context.record_bad(point, Some(second.clone())));
        assert!(!context.record_bad(point, Some(first.clone())));
        assert_eq!(context.bad_reasons[&point], [first, second]);
        assert_eq!(context.bad_points.len(), 1);
        assert_eq!(context.fact_count(), 0);
    }

    #[test]
    fn waiters_dedup_and_join_suspended_calls() {
        let mut table = WaiterTable::new();
        let mut mapping = mapping();
        mapping.shared_storage.insert(StorageRoleId::from_u32(1));
        let waiter = Waiter {
            caller: ContextId::from_u32(0),
            call_site: CallSiteId::from_u32(0),
            call_point: ProgramPoint::new(BlockId::from_u32(0), 0),
            callee: ContextId::from_u32(1),
            continuation: BlockId::from_u32(1),
            destination: PlaceId::from_u32(1),
            callable_slot: None,
            mapping: mapping.clone(),
            suspended_caller: empty_state(),
        };
        let (first, first_new) = table.insert_dedup(waiter.clone()).unwrap();
        let mut stronger = waiter.clone();
        let key = PartitionKey::empty();
        let mut may = BTreeSet::new();
        may.insert(MayFact::live_loan(LoanRoleId::from_u32(2)));
        stronger.suspended_caller =
            AbstractState::single(key, BaseState::reachable(may, BTreeSet::new()));
        let (second, second_new) = table.insert_dedup(stronger).unwrap();
        assert_eq!(first, second);
        assert!(first_new);
        assert!(!second_new);
        assert_eq!(table.len(), 1);
        assert_eq!(table.get(first).unwrap().mapping, mapping);
        assert_eq!(table.fact_count(), 1);
        assert_eq!(table.counts().waiters, 1);
    }
}
