//! Lossless per-block history for joined program-point states.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::{Bound, Index};
use std::sync::{Arc, OnceLock};

use super::boundary::Dependencies;
use super::facts::{MayFact, MustFact};
use super::partitions::PartitionKey;
use super::shape::ContextShape;
use super::state::{AbstractState, BaseState};
use super::transfer::{transfer_operation, CheckedStep};
use crate::ids::{ImplementationId, ProgramPoint, SlotId, StorageRoleId};
use crate::mir::TypedBody;

mod local;
use local::LocalTransfer;

/// Keep the common one-role predicates inline. A full MustFact also has
/// room for a domain mask, which would waste eight words on each run.
#[derive(Clone, Debug, Eq, PartialEq)]
enum RunHead {
    ValidStorage(StorageRoleId),
    Full(SlotId),
    Vacant(SlotId),
    FieldFull(SlotId),
    FieldVacant(SlotId),
    InactivePayload(SlotId),
    CanRead(SlotId),
    CanWrite(SlotId),
    Owns(SlotId),
    CaptureReady(SlotId),
    EmptyArray(SlotId),
    Single(Box<MustFact>),
}

impl From<MustFact> for RunHead {
    fn from(fact: MustFact) -> Self {
        match fact {
            MustFact::ValidStorage(id) => Self::ValidStorage(id),
            MustFact::Full(id) => Self::Full(id),
            MustFact::Vacant(id) => Self::Vacant(id),
            MustFact::FieldFull(id) => Self::FieldFull(id),
            MustFact::FieldVacant(id) => Self::FieldVacant(id),
            MustFact::InactivePayload(id) => Self::InactivePayload(id),
            MustFact::CanRead(id) => Self::CanRead(id),
            MustFact::CanWrite(id) => Self::CanWrite(id),
            MustFact::Owns(id) => Self::Owns(id),
            MustFact::CaptureReady(id) => Self::CaptureReady(id),
            MustFact::EmptyArray(id) => Self::EmptyArray(id),
            other => Self::Single(Box::new(other)),
        }
    }
}

/// The allocator gives a record's fields consecutive roles. Store a sorted
/// run once. The active solver state and transfer budget still see each fact.
#[derive(Clone, Debug, Eq, PartialEq)]
struct GuaranteeRun {
    first: RunHead,
    count: u32,
}

impl GuaranteeRun {
    fn at(&self, offset: u32) -> Option<MustFact> {
        let next = |id: SlotId| SlotId::from_u64(id.raw_u64() + u64::from(offset));
        Some(match self.first {
            RunHead::ValidStorage(id) => {
                MustFact::ValidStorage(StorageRoleId::from_u64(id.raw_u64() + u64::from(offset))?)
            }
            RunHead::Full(id) => MustFact::Full(next(id)?),
            RunHead::Vacant(id) => MustFact::Vacant(next(id)?),
            RunHead::FieldFull(id) => MustFact::FieldFull(next(id)?),
            RunHead::FieldVacant(id) => MustFact::FieldVacant(next(id)?),
            RunHead::InactivePayload(id) => MustFact::InactivePayload(next(id)?),
            RunHead::CanRead(id) => MustFact::CanRead(next(id)?),
            RunHead::CanWrite(id) => MustFact::CanWrite(next(id)?),
            RunHead::Owns(id) => MustFact::Owns(next(id)?),
            RunHead::CaptureReady(id) => MustFact::CaptureReady(next(id)?),
            RunHead::EmptyArray(id) => MustFact::EmptyArray(next(id)?),
            RunHead::Single(ref fact) => return (offset == 0).then_some(**fact),
        })
    }

    fn encode(facts: impl IntoIterator<Item = MustFact>) -> Box<[Self]> {
        let mut runs = Vec::<Self>::new();
        for fact in facts {
            if let Some(last) = runs.last_mut() {
                if last.count < u32::MAX && last.at(last.count) == Some(fact) {
                    last.count += 1;
                    continue;
                }
            }
            runs.push(Self {
                first: fact.into(),
                count: 1,
            });
        }
        runs.into_boxed_slice()
    }

    fn facts(&self) -> impl Iterator<Item = MustFact> + '_ {
        (0..self.count).map(|offset| self.at(offset).expect("encoded role range"))
    }
}

/// A complete partition without the search trees needed for transfer.
/// The same representation holds suspended callers and new block entries.
#[derive(Clone, Debug, Eq, PartialEq)]
struct StoredFacts {
    may: Box<[MayFact]>,
    must: Box<[GuaranteeRun]>,
}

impl StoredFacts {
    fn capture(base: &BaseState) -> Option<Self> {
        Some(Self {
            may: base.may()?.iter().copied().collect(),
            must: GuaranteeRun::encode(base.must()?.iter().copied()),
        })
    }

    fn size(&self) -> usize {
        self.may.len() + self.must.len()
    }

    fn load(&self) -> BaseState {
        BaseState::Reachable {
            may: self.may.iter().copied().collect(),
            must: self.must.iter().flat_map(GuaranteeRun::facts).collect(),
        }
    }
}

/// A suspended caller only needs its entire state when the callee exits.
/// Encode each partition independently. No guard or callable label is lost.
#[derive(Clone, Debug)]
pub(super) struct Snapshot(Vec<(PartitionKey, StoredFacts)>);

impl Snapshot {
    pub(super) fn take(state: &mut AbstractState) -> Option<Self> {
        let mut entries = Vec::with_capacity(state.entry_count());
        for (key, base) in state.iter() {
            entries.push((key.clone(), StoredFacts::capture(base)?));
        }
        let result = Self(entries);
        if result.size().0 >= state.fact_count() {
            return None;
        }
        *state = AbstractState::new();
        Some(result)
    }

    pub(super) fn size(&self) -> (usize, usize) {
        let facts = self.0.iter().map(|(_, facts)| facts.size()).sum();
        (facts, self.0.len())
    }

    pub(super) fn load(&self) -> AbstractState {
        let mut result = AbstractState::new();
        for (key, facts) in &self.0 {
            *result.entry_or_insert_reachable(key) = facts.load();
        }
        result
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Change {
    Remove(PartitionKey),
    // None records an explicit unreachable entry. Remove deletes its key.
    Create(PartitionKey, Option<StoredFacts>),
    FromCommon(PartitionKey, Arc<BaseState>),
    // A transfer often makes the same change under many branch guards.
    // Store the delta once without merging their path-specific states.
    Toggle(Box<[PartitionKey]>, Box<[MayFact]>, Box<[GuaranteeRun]>),
}

impl Change {
    fn difference(old: &BaseState, new: &BaseState) -> Option<(Vec<MayFact>, Vec<MustFact>)> {
        let may = old
            .may()?
            .symmetric_difference(new.may()?)
            .copied()
            .collect();
        let must = old
            .must()?
            .symmetric_difference(new.must()?)
            .copied()
            .collect();
        Some((may, must))
    }

    fn between(
        before: &AbstractState,
        after: &AbstractState,
        common: Option<&Arc<BaseState>>,
    ) -> Vec<Self> {
        let mut changes = Vec::new();
        let mut toggles = BTreeMap::<_, Vec<PartitionKey>>::new();
        for (key, old) in before.iter() {
            let Some(new) = after.get(key) else {
                changes.push(Self::Remove(key.clone()));
                continue;
            };
            if let Some((may, must)) = Self::difference(old, new) {
                if !may.is_empty() || !must.is_empty() {
                    toggles.entry((may, must)).or_default().push(key.clone());
                }
            } else if old != new {
                changes.push(Self::Create(key.clone(), StoredFacts::capture(new)));
            }
        }
        for (key, new) in after.iter() {
            if before.get(key).is_some() {
                continue;
            }
            // Most block entries and enum alternatives share the same
            // storage layout. Reuse it when the delta is smaller than a
            // complete snapshot. The shared base never changes on a revisit.
            if let Some(common) = common {
                if let Some((may_delta, must_delta)) = Self::difference(common, new) {
                    if may_delta.len() + must_delta.len() < new.fact_count() {
                        changes.push(Self::FromCommon(key.clone(), common.clone()));
                        if !may_delta.is_empty() || !must_delta.is_empty() {
                            toggles
                                .entry((may_delta, must_delta))
                                .or_default()
                                .push(key.clone());
                        }
                        continue;
                    }
                }
            }
            changes.push(Self::Create(key.clone(), StoredFacts::capture(new)));
        }
        changes.extend(toggles.into_iter().map(|((may, must), keys)| {
            Self::Toggle(
                keys.into_boxed_slice(),
                may.into_boxed_slice(),
                GuaranteeRun::encode(must),
            )
        }));
        changes
    }

    fn apply(&self, state: &mut AbstractState) {
        match self {
            Self::Remove(key) => {
                state.remove(key);
            }
            Self::Create(key, base) => {
                *state.entry_or_insert_reachable(key) = base
                    .as_ref()
                    .map_or(BaseState::Unreachable, StoredFacts::load);
            }
            Self::FromCommon(key, common) => {
                *state.entry_or_insert_reachable(key) = common.as_ref().clone();
            }
            Self::Toggle(keys, may_changes, must_changes) => {
                for key in keys {
                    let Some(BaseState::Reachable { may, must }) = state.get_mut(key) else {
                        unreachable!("a fact delta requires an existing partition");
                    };
                    toggle(may, may_changes.iter().copied());
                    toggle(must, must_changes.iter().flat_map(GuaranteeRun::facts));
                }
            }
        }
    }

    fn facts(&self) -> usize {
        match self {
            Self::Remove(_) | Self::FromCommon(..) => 0,
            Self::Create(_, base) => base.as_ref().map_or(0, StoredFacts::size),
            Self::Toggle(_, may, must) => may.len() + must.len(),
        }
    }
}

fn toggle<T: Ord>(set: &mut BTreeSet<T>, changes: impl Iterator<Item = T>) {
    for item in changes {
        if !set.remove(&item) {
            set.insert(item);
        }
    }
}

#[derive(Clone, Debug)]
struct Record {
    changes: Vec<Change>,
    entries: usize,
    // Borrowed inspection is a public API. Solver reads use load(), and
    // streaming dumps use visit(), so neither pins expanded history.
    expanded: OnceLock<AbstractState>,
}

/// Joined states in MIR order. Each block starts from the empty state.
#[derive(Clone, Debug, Default)]
pub struct PointStates {
    records: BTreeMap<ProgramPoint, Record>,
    latest: Option<(ProgramPoint, AbstractState)>,
    delta_facts: usize,
    common: Option<Arc<BaseState>>,
    // Valid only for the current cursor, never for a replayed state.
    dependencies: Option<Dependencies>,
    max_entries: usize,
    widened_guards: BTreeSet<ProgramPoint>,
}

impl PartialEq for PointStates {
    fn eq(&self, other: &Self) -> bool {
        // Insertion order determines the common base. Equal changes
        // preserve equality of preceding states, but different encodings
        // can also yield the same state.
        self.len() == other.len()
            && self
                .records
                .iter()
                .zip(&other.records)
                .all(|((p, a), (q, b))| {
                    p == q && (a.changes == b.changes || self.load(p) == other.load(q))
                })
    }
}
impl Eq for PointStates {}

pub(super) struct LocalStep {
    pub visits: usize,
    pub may_abort: bool,
    pub successor: LocalSuccessor,
}

pub(super) enum LocalSuccessor {
    /// A new point directly after the cached cursor. The entry count is
    /// unchanged because only toggles can use this path.
    Appended(usize),
    /// An existing point or a different block. Use the normal solver join
    /// so the successor still accounts for all previous visits.
    Join(AbstractState),
}

impl PointStates {
    /// Implementations held by each slot at any reached point in this context.
    /// Both sides of a toggle belong to its history, so the deltas suffice.
    pub(super) fn callable_candidates(&self) -> BTreeMap<SlotId, BTreeSet<ImplementationId>> {
        let mut candidates = BTreeMap::<_, BTreeSet<_>>::new();
        let mut record = |fact: &MayFact| {
            if let MayFact::Implementation(slot, implementation) = *fact {
                candidates.entry(slot).or_default().insert(implementation);
            }
        };
        for change in self.records.values().flat_map(|r| &r.changes) {
            match change {
                Change::Create(_, Some(state)) => state.may.iter().for_each(&mut record),
                Change::Toggle(_, may, _) => may.iter().for_each(&mut record),
                Change::Remove(_) | Change::Create(_, None) | Change::FromCommon(..) => {}
            }
        }
        candidates
    }

    /// Transfer the whole local and its inline fields together. The same
    /// scalar guarantees describe each field. A borrow, an index or an
    /// indirect access still requires the complete transfer.
    pub(super) fn advance_local(
        &mut self,
        shape: &ContextShape,
        body: &TypedBody,
        point: ProgramPoint,
    ) -> Option<LocalStep> {
        let transfer = LocalTransfer::new(shape, body, &body.operation_at(point)?.kind)?;
        let next = ProgramPoint::new(point.block, point.operation.checked_add(1)?);
        let append = self.latest.as_ref().is_some_and(|(p, _)| *p == point)
            && !self.records.contains_key(&next);
        let mut loaded = if append {
            None
        } else {
            Some(self.load(&point)?)
        };
        let state = match loaded.as_mut() {
            Some(state) => state,
            None => &mut self.latest.as_mut()?.1,
        };
        let mut scratch = None;
        let cache = if append {
            &mut self.dependencies
        } else {
            &mut scratch
        };
        let (before, visits) = transfer.project(shape, state, cache)?;
        let CheckedStep::Continue {
            successor: after,
            may_abort,
        } = transfer_operation(shape, body, point, &before)
        else {
            return None;
        };
        let changes = Change::between(&before, &after, None);
        if changes.iter().any(|c| !matches!(c, Change::Toggle(..))) {
            return None;
        }
        for change in &changes {
            if matches!(change, Change::Toggle(_, may, _) if may.iter().any(Dependencies::tracks)) {
                *cache = None;
            }
            change.apply(state);
        }
        let entries = state.entry_count();
        let successor = if append {
            self.delta_facts += changes.iter().map(Change::facts).sum::<usize>();
            self.records.insert(
                next,
                Record {
                    changes,
                    entries,
                    expanded: OnceLock::new(),
                },
            );
            self.latest.as_mut()?.0 = next;
            LocalSuccessor::Appended(entries)
        } else {
            LocalSuccessor::Join(loaded?)
        };
        Some(LocalStep {
            visits: visits + before.fact_count(),
            may_abort,
            successor,
        })
    }

    pub fn len(&self) -> usize {
        self.records.len()
    }
    pub fn is_empty(&self) -> bool {
        self.records.is_empty()
    }
    pub fn contains_key(&self, point: &ProgramPoint) -> bool {
        self.records.contains_key(point)
    }
    pub fn keys(&self) -> impl Iterator<Item = &ProgramPoint> {
        self.records.keys()
    }
    pub fn values(&self) -> impl Iterator<Item = &AbstractState> {
        self.keys().map(|point| &self[point])
    }
    pub fn get(&self, point: &ProgramPoint) -> Option<&AbstractState> {
        let record = self.records.get(point)?;
        Some(
            record
                .expanded
                .get_or_init(|| self.load(point).expect("record exists")),
        )
    }

    /// No instruction follows a terminator in its block. Move the cursor
    /// into the transfer and keep the lossless history for later joins.
    /// Return the input and the number of facts released from this table.
    pub(super) fn take_input(
        &mut self,
        body: &TypedBody,
        point: ProgramPoint,
    ) -> Option<(AbstractState, usize)> {
        if body.terminator_at(point).is_some()
            && self.latest.as_ref().is_some_and(|(at, _)| *at == point)
        {
            self.dependencies = None;
            let (_, state) = self.latest.take()?;
            let released = state.fact_count();
            return Some((state, released));
        }
        Some((self.load(&point)?, 0))
    }

    pub(crate) fn load(&self, point: &ProgramPoint) -> Option<AbstractState> {
        let record = self.records.get(point)?;
        if let Some(state) = record.expanded.get() {
            return Some(state.clone());
        }
        let mut start = Bound::Included(ProgramPoint::new(point.block, 0));
        let mut state = AbstractState::new();
        if let Some((at, latest)) = &self.latest {
            if at.block == point.block && at <= point {
                start = Bound::Excluded(*at);
                state = latest.clone();
            }
        }
        for (_, record) in self.records.range((start, Bound::Included(*point))) {
            for change in &record.changes {
                change.apply(&mut state);
            }
        }
        Some(state)
    }

    pub(crate) fn visit<E>(
        &self,
        mut visit: impl FnMut(ProgramPoint, &AbstractState) -> Result<(), E>,
    ) -> Result<(), E> {
        let mut block = None;
        let mut state = AbstractState::new();
        for (point, record) in &self.records {
            if block != Some(point.block) {
                state = AbstractState::new();
                block = Some(point.block);
            }
            for change in &record.changes {
                change.apply(&mut state);
            }
            visit(*point, &state)?;
        }
        Ok(())
    }

    pub(super) fn entries_at(&self, point: ProgramPoint) -> Option<usize> {
        self.records.get(&point).map(|record| record.entries)
    }

    /// Drop optional branch distinctions before charging the partition
    /// budget. Keep the coarser domain on all later visits to this point.
    /// Required tag, frame and callable labels always retain their positions.
    pub(super) fn join_at(
        &mut self,
        point: ProgramPoint,
        incoming: AbstractState,
        limit: usize,
    ) -> bool {
        let previous = self.load(&point);
        let mut joined = match &previous {
            Some(prior) => prior.join(&incoming),
            None => incoming,
        };
        // Keep the optional path product small even with a large budget
        // for required tags and callable identities.
        const MAX_GUARDED_ENTRIES: usize = 32;
        if joined.entry_count() > limit.min(MAX_GUARDED_ENTRIES) {
            self.widened_guards.insert(point);
        }
        if self.widened_guards.contains(&point) {
            joined = joined.forget_guards();
        }
        let changed = previous.is_none_or(|prior| !joined.leq(&prior));
        self.insert(point, joined);
        changed
    }

    pub fn insert(&mut self, point: ProgramPoint, state: AbstractState) {
        let previous = self
            .records
            .range(..point)
            .next_back()
            .filter(|(p, _)| p.block == point.block)
            .and_then(|(p, _)| self.load(p))
            .unwrap_or_default();
        // A new fixed-point iteration can revise the middle of a block.
        // Rebase the next delta before replacing its predecessor.
        let next = self
            .records
            .range((Bound::Excluded(point), Bound::Unbounded))
            .next()
            .filter(|(p, _)| p.block == point.block)
            .and_then(|(p, _)| Some((*p, self.load(p)?)));
        if let Some((p, next_state)) = next {
            self.record(p, &state, &next_state);
        }
        self.record(point, &previous, &state);
        self.dependencies = None;
        self.latest = Some((point, state));
    }

    fn record(&mut self, point: ProgramPoint, before: &AbstractState, after: &AbstractState) {
        // The first block after the entry prologue sees the allocated
        // locals. Keep a single immutable baseline per invocation. Callable
        // observations must remain explicit in the history, since the solver
        // scans the deltas for implementation identities.
        if self.common.is_none() && before.is_unreachable() && !self.records.is_empty() {
            if let Some((_, BaseState::Reachable { may, must })) = after.iter().next() {
                let mut may = may.clone();
                may.retain(|f| !matches!(f, MayFact::Implementation(..)));
                self.common = Some(Arc::new(BaseState::Reachable {
                    may,
                    must: must.clone(),
                }));
            }
        }
        let changes = Change::between(before, after, self.common.as_ref());
        self.delta_facts += changes.iter().map(Change::facts).sum::<usize>();
        let record = Record {
            changes,
            entries: after.entry_count(),
            expanded: OnceLock::new(),
        };
        let entries = record.entries;
        if let Some(old) = self.records.insert(point, record) {
            self.delta_facts -= old.changes.iter().map(Change::facts).sum::<usize>();
            if entries < old.entries && old.entries == self.max_entries {
                self.max_entries = self.records.values().map(|r| r.entries).max().unwrap_or(0);
            }
        }
        self.max_entries = self.max_entries.max(entries);
    }

    pub(crate) fn fact_count(&self) -> usize {
        self.delta_facts
            + self.common.as_ref().map_or(0, |base| base.fact_count())
            + self
                .latest
                .as_ref()
                .map_or(0, |(_, state)| state.fact_count())
    }

    pub(crate) fn max_entries(&self) -> usize {
        self.max_entries
    }
}

impl Index<&ProgramPoint> for PointStates {
    type Output = AbstractState;
    fn index(&self, point: &ProgramPoint) -> &Self::Output {
        self.get(point).expect("unknown program point")
    }
}

impl<'a> IntoIterator for &'a PointStates {
    type Item = (&'a ProgramPoint, &'a AbstractState);
    type IntoIter = Box<dyn Iterator<Item = Self::Item> + 'a>;
    fn into_iter(self) -> Self::IntoIter {
        Box::new(self.keys().map(|p| (p, &self[p])))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::{BlockId, SlotId};

    #[test]
    fn field_runs_round_trip_across_gaps_and_maximum_ids() {
        let mut facts = Vec::new();
        for i in [0, 1, 4, u32::MAX - 1, u32::MAX] {
            let slot = SlotId::from_u32(i);
            facts.extend([
                MustFact::ValidStorage(StorageRoleId::from_u32(i)),
                MustFact::Full(slot),
                MustFact::Vacant(slot),
                MustFact::InactivePayload(slot),
                MustFact::FieldFull(slot),
                MustFact::CanRead(slot),
                MustFact::CanWrite(slot),
                MustFact::CaptureReady(slot),
                MustFact::EmptyArray(slot),
                MustFact::FieldVacant(slot),
                MustFact::Owns(slot),
                MustFact::BoolValue(slot, true),
            ]);
        }
        facts.sort();
        let runs = GuaranteeRun::encode(facts.clone());
        assert!(runs.len() < facts.len());
        let decoded: Vec<_> = runs.iter().flat_map(GuaranteeRun::facts).collect();
        assert_eq!(decoded, facts);
    }

    #[test]
    fn a_block_entry_without_a_common_base_uses_lossless_runs() {
        let key = PartitionKey::empty();
        let point = ProgramPoint::new(BlockId::from_u32(0), 0);
        let mut input = AbstractState::reachable(key.clone());
        let base = input.get_mut(&key).unwrap();
        for i in 0..1024 {
            base.insert_must(MustFact::valid_storage(StorageRoleId::from_u32(i)));
            base.insert_must(MustFact::vacant(SlotId::from_u32(i)));
        }
        let slot = SlotId::from_u32(1024);
        let implementation = ImplementationId::from_u32(1);
        base.insert_may(MayFact::Implementation(slot, implementation));
        let mut history = PointStates::default();
        history.insert(point, input.clone());
        // Release the live cursor. This forces the next read to replay the entry.
        history.latest = None;
        assert_eq!(history.fact_count(), 3);
        assert_eq!(history.load(&point), Some(input));
        assert_eq!(
            history.callable_candidates()[&slot],
            BTreeSet::from([implementation])
        );
        let mut unreachable = AbstractState::new();
        *unreachable.entry_or_insert_reachable(&key) = BaseState::Unreachable;
        history.insert(point, unreachable.clone());
        history.latest = None;
        assert_eq!(history.load(&point), Some(unreachable));
        assert_eq!(history.fact_count(), 0);
        assert!(history.callable_candidates().is_empty());
    }

    #[test]
    fn transferring_the_terminator_releases_only_the_working_copy() {
        let program = crate::driver::compile_source(
            "cursor.lang",
            "fn main() -> void { let x = 1; if (x == 1) { return; } }",
        )
        .unwrap();
        let body = &program.bodies[0];
        let first = ProgramPoint::new(body.entry, 0);
        let last = ProgramPoint::new(
            body.entry,
            body.block(body.entry).unwrap().operations.len() as u32,
        );
        assert_ne!(first, last);
        let key = PartitionKey::empty();
        let mut state = AbstractState::reachable(key.clone());
        let mut history = PointStates::default();
        let slot = SlotId::from_u32(1);
        state
            .get_mut(&key)
            .unwrap()
            .insert_must(MustFact::full(slot));
        history.insert(first, state.clone());
        assert_eq!(history.take_input(body, first), Some((state.clone(), 0)));
        state
            .get_mut(&key)
            .unwrap()
            .insert_must(MustFact::can_read(slot));
        history.insert(last, state.clone());
        let stored = history.fact_count();
        let (input, released) = history.take_input(body, last).unwrap();
        assert_eq!(input, state);
        assert_eq!(released, state.fact_count());
        assert_eq!(history.fact_count() + released, stored);
        // A second visit reconstructs the same state from the block history.
        assert_eq!(history.take_input(body, last), Some((state, 0)));
        assert_eq!(history.fact_count() + released, stored);
    }

    #[test]
    fn a_loan_needs_a_live_holder_in_each_partition() {
        use crate::analysis::partitions::ObservationLabel;
        use crate::ids::{LoanRoleId, VariantId};
        let key = PartitionKey::empty();
        let other = key.with_label_at(0, ObservationLabel::Tag(VariantId::from_u32(1)));
        let loan = LoanRoleId::from_u32(1);
        let held = MayFact::held_by(loan, SlotId::from_u32(2));
        let live = MayFact::live_loan(loan);
        let mut state = AbstractState::new();
        state.entry_or_insert_reachable(&key).insert_may(live);
        state.entry_or_insert_reachable(&other).insert_may(held);
        assert!(Dependencies::collect(&state).0.stale_loans);
        state.entry_or_insert_reachable(&key).insert_may(held);
        assert!(Dependencies::collect(&state).0.stale_loans);
        state.entry_or_insert_reachable(&other).insert_may(live);
        let (index, visits) = Dependencies::collect(&state);
        assert!(!index.stale_loans);
        assert_eq!(visits, 4);
    }

    #[test]
    fn local_deltas_match_full_transfers_at_every_point() {
        use crate::analysis::{analyze_body, prepare_body_shape, AnalysisLimits, RoleAllocator};
        for statements in [
            "let @s = 0; while (s < 4) { s += 1; } let pair = (s, s); drop pair;",
            "let @p = (1, true); p.0 = 2; let q = p; let flag = q.1;",
            "let @p = ((1, true), (2, false)); p.0 = p.1; let q = move p; let x = q.0.0;",
            "let @p = (1, 2); let held = &p.0; p.1 = 3; let x = *held;",
            "let @p = (1, 2); let held = &p.0; p.0 = 3; let x = *held;",
            "let p = (1, 2); let q = move p; let x = p.0;",
            "let p = Option::Some((1, true)); let q = move p; drop q;",
            "let @p = ((1, true), (2, false)); let r = &mut p;
             let q = p.0.1; (*r).0 = (4, false);",
            "let @p: [(i64, bool); 2] = [(1, true), (2, false)];
             let old = move p[0]; p[0] = old; let q = move p; drop q;",
            "let seed = 7; let held = &seed; let @sum = 0;
             { let pair = (sum, true); let x = pair.0; sum = x + 1; }
             let result = *held + sum;",
            "let @x = 2; { let p = &mut x; let n = 3; *p += n; } let y = x;",
            "let x = 7; let y = move x; let z = x;",
            "let @x = 1; { let p = &mut x; *p = 3; } let y = x;",
            "let @x = 1; let p = &x; let @y = 0; while (y < 4) { y += 1; } x = 3;",
            "let @x = 1; let p = &mut x; let y = move x; *p += 1;",
            "let @x = 1; let p = &x; let @y = 0;
             while (y < 3) {
                 let choice = if (y > 0) { Option::Some(1) } else { Option::None };
                 y += 1;
                 match (choice) { Option::Some(z) => { y += z; }, Option::None => {} }
             }
             let z = *p + y;",
        ] {
            let source = format!("fn main() -> void {{ {statements} }}");
            let program = crate::driver::compile_source("delta.lang", &source).unwrap();
            let body = &program.bodies[0];
            let mut shape = prepare_body_shape(
                body,
                &program.types,
                &program.definitions,
                &mut RoleAllocator::new(),
            )
            .unwrap()
            .shape;
            let limits = AnalysisLimits::default();
            let delta = analyze_body(body, &shape, &limits);
            shape.plain_locals.clear();
            assert_eq!(
                delta.unwrap(),
                analyze_body(body, &shape, &limits).unwrap(),
                "{statements}"
            );
        }
    }

    #[test]
    fn common_block_layouts_save_space_without_changing_observations() {
        let slot = SlotId::from_u32(3);
        let implementation = ImplementationId::from_u32(7);
        let block = |n| ProgramPoint::new(BlockId::from_u32(n), 0);
        let state = |n| {
            let mut state = AbstractState::new();
            let base = state.entry_or_insert_reachable(&PartitionKey::empty());
            for i in 0..200 {
                base.insert_must(MustFact::full(SlotId::from_u32(i)));
            }
            base.insert_must(MustFact::can_read(SlotId::from_u32(n)));
            if n == 1 {
                base.insert_may(MayFact::Implementation(slot, implementation));
            }
            state
        };
        let mut forward = PointStates::default();
        let mut reverse = PointStates::default();
        for n in 0..20 {
            forward.insert(block(n), state(n));
            reverse.insert(block(19 - n), state(19 - n));
        }
        assert!(forward.fact_count() < 700);
        assert_eq!(forward, reverse);
        assert_eq!(
            forward.callable_candidates()[&slot],
            BTreeSet::from([implementation])
        );
        forward.insert(block(1), state(0));
        assert_ne!(forward, reverse);
        assert!(forward.callable_candidates().is_empty());
        assert_eq!(forward.load(&block(2)), Some(state(2)));
        forward.insert(block(1), state(1));
        assert_eq!(forward, reverse);
    }

    #[test]
    fn replacing_a_point_preserves_other_states_and_cached_reads() {
        let mut states = PointStates::default();
        let mut reference = BTreeMap::new();
        for (i, (block, operation)) in [(0, 4), (0, 0), (1, 0), (0, 2), (0, 0), (1, 3), (0, 2)]
            .into_iter()
            .enumerate()
        {
            let point = ProgramPoint::new(BlockId::from_u32(block), operation);
            let mut state = AbstractState::new();
            if i % 3 != 0 {
                state
                    .entry_or_insert_reachable(&PartitionKey::empty())
                    .insert_must(MustFact::full(SlotId::from_u32(i as u32)));
            }
            states.insert(point, state.clone());
            reference.insert(point, state);
            let mut expanded = BTreeMap::new();
            states
                .visit::<()>(|p, state| {
                    expanded.insert(p, state.clone());
                    Ok(())
                })
                .unwrap();
            assert_eq!(expanded, reference);
            for (p, expected) in &reference {
                assert_eq!(states.get(p), Some(expected));
            }
        }
    }
}
