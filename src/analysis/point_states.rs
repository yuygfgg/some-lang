//! Lossless per-block history for joined program-point states.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::{Bound, Index};
use std::sync::OnceLock;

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
    Toggle(PartitionKey, Vec<MayFact>, Vec<MustFact>),
}

impl Change {
    fn between(before: &AbstractState, after: &AbstractState) -> Vec<Self> {
        let mut changes = Vec::new();
        for (key, old) in before.iter() {
            let Some(new) = after.get(key) else {
                changes.push(Self::Remove(key.clone()));
                continue;
            };
            if let (
                BaseState::Reachable { may: a, must: b },
                BaseState::Reachable { may: c, must: d },
            ) = (old, new)
            {
                let may: Vec<_> = a.symmetric_difference(c).copied().collect();
                let must: Vec<_> = b.symmetric_difference(d).copied().collect();
                if !may.is_empty() || !must.is_empty() {
                    changes.push(Self::Toggle(key.clone(), may, must));
                }
            } else if old != new {
                changes.push(Self::Create(key.clone(), new.clone()));
            }
        }
        for (key, new) in after.iter() {
            if before.get(key).is_none() {
                changes.push(Self::Create(key.clone(), new.clone()));
            }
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
            Self::Remove(_) => 0,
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
    scalar_cursor: bool,
    max_entries: usize,
}

impl PartialEq for PointStates {
    fn eq(&self, other: &Self) -> bool {
        self.records
            .iter()
            .map(|(p, r)| (p, &r.changes))
            .eq(other.records.iter().map(|(p, r)| (p, &r.changes)))
    }
}
impl Eq for PointStates {}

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
                Change::Remove(_) => {}
            }
        }
        candidates
    }

    /// Append the ordinary transfer delta for independent scalar locals. With
    /// no loans, aggregate fields, or partitions, all other facts are invariant.
    /// Joins and operations with a wider footprint use the full transfer.
    pub(super) fn advance_scalar(
        &mut self,
        shape: &ContextShape,
        body: &TypedBody,
        point: ProgramPoint,
    ) -> Option<(usize, bool)> {
        if !self.scalar_cursor {
            return None;
        }
        let next = ProgramPoint::new(point.block, point.operation.checked_add(1)?);
        let (cursor, state) = self.latest.as_mut()?;
        if *cursor != point || self.records.contains_key(&next) {
            return None;
        }
        let op = &body.operation_at(point)?.kind;
        let mut locals = Vec::new();
        match op {
            OperationKind::StorageLive(local)
            | OperationKind::StorageDead(local)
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
        let key = PartitionKey::empty();
        let BaseState::Reachable { may, must } = state.get(&key)? else {
            return None;
        };
        let mut selected_must = BTreeSet::new();
        let mut selected_may = BTreeSet::new();
        for local in locals {
            let local = local.filter(|id| shape.scalar_locals.contains(id))?;
            let slot = shape.direct_local_slot(local)?;
            selected_must.extend(
                scalar_facts(slot)
                    .into_iter()
                    .chain(
                        shape
                            .footprint(slot)
                            .iter()
                            .copied()
                            .map(MustFact::valid_storage),
                    )
                    .filter(|f| must.contains(f)),
            );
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
        let before = AbstractState::single(
            key,
            BaseState::Reachable {
                may: selected_may,
                must: selected_must,
            },
        );
        let CheckedStep::Continue {
            successor: after,
            may_abort,
        } = transfer_operation(shape, body, point, &before)
        else {
            return None;
        };
        if !scalar_state(&after) {
            return None;
        }
        let changes = Change::between(&before, &after);
        for change in &changes {
            change.apply(state);
            self.delta_facts += change.facts();
        }
        self.records.insert(
            next,
            Record {
                changes,
                entries: 1,
                expanded: OnceLock::new(),
            },
        );
        *cursor = next;
        Some((before.fact_count(), may_abort))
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
        let changes = Change::between(before, after);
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
            "let x = 7; let y = move x; print_i64(x);",
            "let @x = 1; { let p = &mut x; *p = 3; } let y = x;",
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
