//! Lossless per-block history for joined program-point states.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::{Bound, Index};
use std::sync::{Arc, OnceLock};

use super::facts::{MayFact, MustFact};
use super::partitions::PartitionKey;
use super::shape::ContextShape;
use super::state::{AbstractState, BaseState};
use super::transfer::{transfer_operation, CheckedStep};
use crate::ids::{ImplementationId, ProgramPoint, SlotId};
use crate::mir::{Operand, OperationKind, TypedBody};

#[derive(Clone, Debug, Eq, PartialEq)]
enum Change {
    Remove(PartitionKey),
    Create(PartitionKey, BaseState),
    FromCommon(PartitionKey, Arc<BaseState>),
    Toggle(PartitionKey, Vec<MayFact>, Vec<MustFact>),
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
        for (key, old) in before.iter() {
            let Some(new) = after.get(key) else {
                changes.push(Self::Remove(key.clone()));
                continue;
            };
            if let Some((may, must)) = Self::difference(old, new) {
                if !may.is_empty() || !must.is_empty() {
                    changes.push(Self::Toggle(key.clone(), may, must));
                }
            } else if old != new {
                changes.push(Self::Create(key.clone(), new.clone()));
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
                            changes.push(Self::Toggle(key.clone(), may_delta, must_delta));
                        }
                        continue;
                    }
                }
            }
            changes.push(Self::Create(key.clone(), new.clone()));
        }
        changes
    }

    fn apply(&self, state: &mut AbstractState) {
        match self {
            Self::Remove(key) => {
                state.remove(key);
            }
            Self::Create(key, base) => {
                *state.entry_or_insert_reachable(key) = base.clone();
            }
            Self::FromCommon(key, common) => {
                *state.entry_or_insert_reachable(key) = common.as_ref().clone();
            }
            Self::Toggle(key, may_changes, must_changes) => {
                let Some(BaseState::Reachable { may, must }) = state.get_mut(key) else {
                    unreachable!("a fact delta requires an existing partition");
                };
                toggle(may, may_changes);
                toggle(must, must_changes);
            }
        }
    }

    fn facts(&self) -> usize {
        match self {
            Self::Remove(_) | Self::FromCommon(..) => 0,
            Self::Create(_, base) => base.fact_count(),
            Self::Toggle(_, may, must) => may.len() + must.len(),
        }
    }
}

fn toggle<T: Ord + Copy>(set: &mut BTreeSet<T>, changes: &[T]) {
    for item in changes {
        if !set.remove(item) {
            set.insert(*item);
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
    scalar_cursor: bool,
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

pub(super) struct ScalarStep {
    pub visits: usize,
    pub may_abort: bool,
    pub successor: ScalarSuccessor,
}

pub(super) enum ScalarSuccessor {
    /// A new point directly after the cached cursor. The entry count is
    /// unchanged because a scalar operation preserves the partition keys.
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
                Change::Create(_, state) => state.may().into_iter().flatten().for_each(&mut record),
                Change::Toggle(_, may, _) => may.iter().for_each(&mut record),
                Change::Remove(_) | Change::FromCommon(..) => {}
            }
        }
        candidates
    }

    /// Apply a transfer whose footprint is restricted to independent direct
    /// scalar locals. An operation on a loan, a projection or an aggregate
    /// uses the complete transfer. Keep the original partition keys.
    pub(super) fn advance_scalar(
        &mut self,
        shape: &ContextShape,
        body: &TypedBody,
        point: ProgramPoint,
    ) -> Option<ScalarStep> {
        if shape.scalar_locals.is_empty() {
            return None;
        }
        let op = &body.operation_at(point)?.kind;
        let mut locals = Vec::new();
        match op {
            OperationKind::StorageLive(local) => {
                let slot = shape.direct_local_slot(*local)?;
                if shape.destructor_records.contains_key(&slot) {
                    return None;
                }
                locals.push(Some(*local));
            }
            OperationKind::StorageDead(local)
            | OperationKind::Store {
                destination: local, ..
            } => locals.push(Some(*local)),
            OperationKind::Constant { .. }
            | OperationKind::Copy { .. }
            | OperationKind::Move { .. }
            | OperationKind::Drop { .. }
            | OperationKind::Unary { .. }
            | OperationKind::Binary { .. }
            | OperationKind::Convert { .. }
            | OperationKind::CheckPlace(_) => {}
            _ => return None,
        }
        crate::mir::visit_places(op, &mut |p| {
            locals.push(body.place(p).filter(|p| p.is_direct()).map(|p| p.base));
        });
        crate::mir::visit_operands(op, &mut |operand| {
            if let Operand::Local(local) = operand {
                locals.push(Some(*local));
            }
        });
        let storage = matches!(op, OperationKind::StorageLive(_));
        let slots = locals
            .into_iter()
            .map(|id| {
                shape.direct_local_slot(id.filter(|i| storage || shape.scalar_locals.contains(i))?)
            })
            .collect::<Option<Vec<_>>>()?;
        let sensitive = matches!(
            op,
            OperationKind::Drop { .. }
                | OperationKind::Move { .. }
                | OperationKind::Copy { .. }
                | OperationKind::Store { .. }
                | OperationKind::StorageDead(_)
        );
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
        let mut before = AbstractState::new();
        let mut visits = 0;
        for (key, base) in state.iter() {
            let BaseState::Reachable { may, must } = base else {
                return None;
            };
            // Numeric operations only read scalar guarantees. A move, copy,
            // drop or store can also affect references, dependencies and domain
            // facts. Fall back if the selected cells have any such connection.
            if sensitive && !(append && self.scalar_cursor) {
                if !super::boundary::isolated_scalars(shape, &slots, may, must) {
                    return None;
                }
                visits += may.len();
            }
            let mut selected_must = BTreeSet::new();
            let mut selected_may = BTreeSet::new();
            for &slot in &slots {
                selected_must.extend(
                    shape
                        .footprint(slot)
                        .iter()
                        .copied()
                        .map(MustFact::valid_storage)
                        .filter(|f| must.contains(f)),
                );
                if storage {
                    continue;
                }
                selected_must.extend(scalar_facts(slot).into_iter().filter(|f| must.contains(f)));
                for alternative in [
                    super::facts::InitAlternative::Full,
                    super::facts::InitAlternative::Vacant,
                ] {
                    for fact in [
                        MayFact::initialization(slot, alternative),
                        MayFact::field_initialization(slot, alternative),
                    ] {
                        if may.contains(&fact) {
                            selected_may.insert(fact);
                        }
                    }
                }
            }
            before.insert(
                key.clone(),
                BaseState::Reachable {
                    may: selected_may,
                    must: selected_must,
                },
            );
        }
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
            ScalarSuccessor::Appended(entries)
        } else {
            ScalarSuccessor::Join(loaded?)
        };
        Some(ScalarStep {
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
        self.scalar_cursor = scalar_state(&state);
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

fn scalar_facts(slot: crate::ids::SlotId) -> [MustFact; 9] {
    [
        MustFact::Full(slot),
        MustFact::Vacant(slot),
        MustFact::Owns(slot),
        MustFact::FieldFull(slot),
        MustFact::FieldVacant(slot),
        MustFact::CanRead(slot),
        MustFact::CanWrite(slot),
        MustFact::BoolValue(slot, false),
        MustFact::BoolValue(slot, true),
    ]
}

fn scalar_state(state: &AbstractState) -> bool {
    let Some(BaseState::Reachable { may, must }) = state.get(&PartitionKey::empty()) else {
        return false;
    };
    state.entry_count() == 1
        && may.iter().all(|f| {
            matches!(
                f,
                MayFact::Initialization(..) | MayFact::FieldInitialization(..)
            )
        })
        && must.iter().all(|f| {
            matches!(
                f,
                MustFact::ValidStorage(_)
                    | MustFact::Full(_)
                    | MustFact::Vacant(_)
                    | MustFact::FieldFull(_)
                    | MustFact::FieldVacant(_)
                    | MustFact::Owns(_)
                    | MustFact::CanRead(_)
                    | MustFact::CanWrite(_)
                    | MustFact::BoolValue(..)
            )
        })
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
    fn scalar_deltas_match_full_transfers_at_every_point() {
        use crate::analysis::{analyze_body, prepare_body_shape, AnalysisLimits, RoleAllocator};
        for statements in [
            "let @s = 0; while (s < 4) { s += 1; } let pair = (s, s); drop pair;",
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
            shape.scalar_locals.clear();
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
