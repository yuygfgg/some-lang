//! Base may/must states, partitioned abstract states, and their lattice
//! operations.
//!
//! For reachable base states:
//!
//! ```text
//! a <= b  =  a.may subset b.may  and  a.must superset b.must
//! a || b  =  (a.may union b.may, a.must intersect b.must)
//! ```
//!
//! `Unreachable` is the identity for join and the least element. An empty
//! [`AbstractState`] means every partition is unreachable.
//!
//! # Normalization
//!
//! A slot cannot be guaranteed both `Full` and `Vacant`; normalization removes
//! both guarantees. A definite initialization state excludes the opposite
//! alternative for the same slot or field. Unknown initialization stays unknown.
//!
//! Normalization only removes redundant/contradictory facts. Derived facts are
//! never inserted into the stored sets by this module.

use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::ids::{SlotId, TypeId};

use super::facts::{InitAlternative, MayFact, MustFact};
use super::partitions::PartitionKey;

/// A structural contradiction in a raw may/must fact pair.
///
/// This validator is for tests, generation, and defensive boundary checks. It
/// never normalizes and reports success; callers that want normalization must
/// invoke [`BaseState::normalize`] explicitly.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum ConsistencyError {
    /// Both `Full` and `Vacant` are guaranteed for the slot.
    GuaranteedFullAndVacant { slot: SlotId },
    /// `Full` is guaranteed while `Vacant` initialization is also possible.
    GuaranteedFullWithVacantAlternative { slot: SlotId },
    /// `Vacant` is guaranteed while `Full` initialization is also possible.
    GuaranteedVacantWithFullAlternative { slot: SlotId },
    /// Both field-full and field-vacant are guaranteed for the field slot.
    GuaranteedFieldFullAndVacant { slot: SlotId },
    /// Field-full is guaranteed while field-vacant is also possible.
    GuaranteedFieldFullWithVacantAlternative { slot: SlotId },
    /// Field-vacant is guaranteed while field-full is also possible.
    GuaranteedFieldVacantWithFullAlternative { slot: SlotId },
}

impl fmt::Display for ConsistencyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ConsistencyError::GuaranteedFullAndVacant { slot } => {
                write!(f, "slot {slot} is guaranteed both full and vacant")
            }
            ConsistencyError::GuaranteedFullWithVacantAlternative { slot } => {
                write!(f, "slot {slot} is guaranteed full but may also be vacant")
            }
            ConsistencyError::GuaranteedVacantWithFullAlternative { slot } => {
                write!(f, "slot {slot} is guaranteed vacant but may also be full")
            }
            ConsistencyError::GuaranteedFieldFullAndVacant { slot } => {
                write!(f, "field slot {slot} is guaranteed both full and vacant")
            }
            ConsistencyError::GuaranteedFieldFullWithVacantAlternative { slot } => {
                write!(
                    f,
                    "field slot {slot} is guaranteed full but may also be vacant"
                )
            }
            ConsistencyError::GuaranteedFieldVacantWithFullAlternative { slot } => {
                write!(
                    f,
                    "field slot {slot} is guaranteed vacant but may also be full"
                )
            }
        }
    }
}

impl std::error::Error for ConsistencyError {}

/// One unreachable or reachable base state.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum BaseState {
    /// No concrete execution reaches this point.
    Unreachable,
    /// A reachable state with possible and guaranteed facts.
    Reachable {
        /// Possible facts.
        may: BTreeSet<MayFact>,
        /// Guaranteed facts.
        must: BTreeSet<MustFact>,
    },
}

impl BaseState {
    /// The unreachable base state.
    pub const fn unreachable() -> Self {
        Self::Unreachable
    }

    /// Build a canonical reachable state, then normalize it.
    pub fn reachable(mut may: BTreeSet<MayFact>, mut must: BTreeSet<MustFact>) -> Self {
        normalize_sets(&mut may, &mut must);
        Self::Reachable { may, must }
    }

    /// True for the unreachable base state.
    pub fn is_unreachable(&self) -> bool {
        matches!(self, Self::Unreachable)
    }

    /// Borrow the may set, or `None` when unreachable.
    pub fn may(&self) -> Option<&BTreeSet<MayFact>> {
        match self {
            Self::Unreachable => None,
            Self::Reachable { may, .. } => Some(may),
        }
    }

    /// Borrow the must set, or `None` when unreachable.
    pub fn must(&self) -> Option<&BTreeSet<MustFact>> {
        match self {
            Self::Unreachable => None,
            Self::Reachable { must, .. } => Some(must),
        }
    }

    /// Total number of stored may and must facts.
    pub fn fact_count(&self) -> usize {
        match self {
            Self::Unreachable => 0,
            Self::Reachable { may, must } => may.len() + must.len(),
        }
    }

    /// The domain order. `Unreachable` is below every state.
    pub fn leq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Unreachable, _) => true,
            (Self::Reachable { .. }, Self::Unreachable) => false,
            (
                Self::Reachable {
                    may: left_may,
                    must: left_must,
                },
                Self::Reachable {
                    may: right_may,
                    must: right_must,
                },
            ) => left_may.is_subset(right_may) && left_must.is_superset(right_must),
        }
    }

    /// Least upper bound. `Unreachable` is the identity.
    pub fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Unreachable, state) | (state, Self::Unreachable) => state.clone(),
            (
                Self::Reachable {
                    may: left_may,
                    must: left_must,
                },
                Self::Reachable {
                    may: right_may,
                    must: right_must,
                },
            ) => {
                let may = left_may.union(right_may).copied().collect();
                let must = left_must.intersection(right_must).copied().collect();
                Self::reachable(may, must)
            }
        }
    }

    /// Apply normalization in place. Unreachable states are unchanged.
    pub fn normalize(&mut self) {
        if let Self::Reachable { may, must } = self {
            normalize_sets(may, must);
        }
    }

    /// Return a normalized copy.
    pub fn normalized(mut self) -> Self {
        self.normalize();
        self
    }

    /// Validate the stored sets without normalizing them.
    pub fn check_consistency(&self) -> Result<(), ConsistencyError> {
        match self {
            Self::Unreachable => Ok(()),
            Self::Reachable { may, must } => Self::validate_sets(may, must),
        }
    }

    /// Validate raw may/must sets without modifying them.
    ///
    /// Symmetric-pair spelling does not affect the result. Contradictions are
    /// reported rather than repaired.
    pub fn validate_sets(
        may: &BTreeSet<MayFact>,
        must: &BTreeSet<MustFact>,
    ) -> Result<(), ConsistencyError> {
        let full_slots = slots_with_must(must, |fact| match fact {
            MustFact::Full(slot) => Some(*slot),
            _ => None,
        });
        let vacant_slots = slots_with_must(must, |fact| match fact {
            MustFact::Vacant(slot) => Some(*slot),
            _ => None,
        });

        if let Some(slot) = full_slots.intersection(&vacant_slots).next() {
            return Err(ConsistencyError::GuaranteedFullAndVacant { slot: *slot });
        }

        let may_vacant = slots_with_may(may, |fact| match fact {
            MayFact::Initialization(slot, InitAlternative::Vacant) => Some(*slot),
            _ => None,
        });
        if let Some(slot) = full_slots.intersection(&may_vacant).next() {
            return Err(ConsistencyError::GuaranteedFullWithVacantAlternative { slot: *slot });
        }

        let may_full = slots_with_may(may, |fact| match fact {
            MayFact::Initialization(slot, InitAlternative::Full) => Some(*slot),
            _ => None,
        });
        if let Some(slot) = vacant_slots.intersection(&may_full).next() {
            return Err(ConsistencyError::GuaranteedVacantWithFullAlternative { slot: *slot });
        }

        let field_full_slots = slots_with_must(must, |fact| match fact {
            MustFact::FieldFull(slot) => Some(*slot),
            _ => None,
        });
        let field_vacant_slots = slots_with_must(must, |fact| match fact {
            MustFact::FieldVacant(slot) => Some(*slot),
            _ => None,
        });
        if let Some(slot) = field_full_slots.intersection(&field_vacant_slots).next() {
            return Err(ConsistencyError::GuaranteedFieldFullAndVacant { slot: *slot });
        }
        let may_field_vacant = slots_with_may(may, |fact| match fact {
            MayFact::FieldInitialization(slot, InitAlternative::Vacant) => Some(*slot),
            _ => None,
        });
        if let Some(slot) = field_full_slots.intersection(&may_field_vacant).next() {
            return Err(ConsistencyError::GuaranteedFieldFullWithVacantAlternative { slot: *slot });
        }
        let may_field_full = slots_with_may(may, |fact| match fact {
            MayFact::FieldInitialization(slot, InitAlternative::Full) => Some(*slot),
            _ => None,
        });
        if let Some(slot) = field_vacant_slots.intersection(&may_field_full).next() {
            return Err(ConsistencyError::GuaranteedFieldVacantWithFullAlternative { slot: *slot });
        }

        Ok(())
    }

    /// Insert a may fact, canonicalizing and normalizing. Returns whether the
    /// fact survives in the stored set.
    pub fn insert_may(&mut self, fact: MayFact) -> bool {
        let fact = fact.canonicalize();
        let Self::Reachable { may, must } = self else {
            return false;
        };
        may.insert(fact);
        normalize_sets(may, must);
        may.contains(&fact)
    }

    /// Insert a must fact, canonicalizing and normalizing. Returns whether the
    /// fact survives in the stored set.
    pub fn insert_must(&mut self, fact: MustFact) -> bool {
        let fact = fact.canonicalize();
        let Self::Reachable { may, must } = self else {
            return false;
        };
        must.insert(fact);
        normalize_sets(may, must);
        must.contains(&fact)
    }

    /// Remove a may fact, canonicalizing its symmetric payload. Returns whether
    /// the fact was present.
    pub fn remove_may(&mut self, fact: MayFact) -> bool {
        match self {
            Self::Unreachable => false,
            Self::Reachable { may, .. } => may.remove(&fact.canonicalize()),
        }
    }

    /// Remove a must fact, canonicalizing its symmetric payload. Returns whether
    /// the fact was present.
    pub fn remove_must(&mut self, fact: MustFact) -> bool {
        match self {
            Self::Unreachable => false,
            Self::Reachable { must, .. } => must.remove(&fact.canonicalize()),
        }
    }
}

impl fmt::Display for BaseState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unreachable => f.write_str("Unreachable"),
            Self::Reachable { may, must } => {
                f.write_str("Reachable{may:[")?;
                for (position, fact) in may.iter().enumerate() {
                    if position > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{fact}")?;
                }
                f.write_str("], must:[")?;
                for (position, fact) in must.iter().enumerate() {
                    if position > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{fact}")?;
                }
                f.write_str("]}")
            }
        }
    }
}

/// A pointwise map from partition keys to base states.
///
/// Only reached combinations are stored. Absent keys mean unreachable.
#[derive(Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd)]
pub struct AbstractState {
    entries: BTreeMap<PartitionKey, BaseState>,
}

impl AbstractState {
    /// Start each invocation and loop iteration with a fresh branch history.
    pub(super) fn enter_block(
        self,
        point: crate::ids::ProgramPoint,
        paths: &crate::mir::symbolic::Paths,
    ) -> AbstractState {
        if point.operation == 0 && paths.resets(point.block) {
            self.forget_guards()
        } else {
            self
        }
    }

    pub(super) fn forget_guards(self) -> Self {
        if self.iter().all(|(key, _)| key.guards == 0) {
            return self;
        }
        let mut next = AbstractState::new();
        for (mut key, base) in self.into_entries() {
            key.guards = 0;
            next.insert_join(key, base);
        }
        next
    }

    /// The empty state, where every partition is unreachable.
    pub fn new() -> Self {
        Self::default()
    }

    /// The unreachable state (an alias for [`AbstractState::new`]).
    pub fn unreachable() -> Self {
        Self::new()
    }

    /// Build a state from entries, normalizing and absorbing unreachable ones.
    pub fn from_entries<I>(entries: I) -> Self
    where
        I: IntoIterator<Item = (PartitionKey, BaseState)>,
    {
        let mut state = Self::new();
        for (key, base) in entries {
            state.insert(key, base);
        }
        state
    }

    /// A state with one entry.
    pub fn single(key: PartitionKey, base: BaseState) -> Self {
        Self::from_entries([(key, base)])
    }

    /// A state with one empty reachable entry.
    pub fn reachable(key: PartitionKey) -> Self {
        Self::single(key, BaseState::reachable(BTreeSet::new(), BTreeSet::new()))
    }

    /// Insert or replace a partition entry. Unreachable entries are absorbed.
    pub fn insert(&mut self, key: PartitionKey, base: BaseState) {
        let base = base.normalized();
        if base.is_unreachable() {
            self.entries.remove(&key);
        } else {
            self.entries.insert(key, base);
        }
    }

    /// Insert an entry, joining pointwise when the key already exists.
    ///
    /// Transfers use this when a carrier operation can map two distinct input
    /// keys to the same output key. Joining preserves both successor states;
    /// replacing one with the other would drop reachable executions.
    pub fn insert_join(&mut self, key: PartitionKey, base: BaseState) {
        if base.is_unreachable() {
            return;
        }
        match self.entries.get_mut(&key) {
            Some(existing) => {
                let joined = existing.join(&base);
                *existing = joined.normalized();
            }
            None => self.insert(key, base),
        }
    }

    /// Move an already normalized partition to a branch. Only a guard
    /// collision requires merging facts. Return the cost of that merge.
    pub(super) fn route(&mut self, key: PartitionKey, base: BaseState) -> usize {
        use std::collections::btree_map::Entry;
        if base.is_unreachable() {
            return 0;
        }
        match self.entries.entry(key) {
            Entry::Vacant(entry) => {
                entry.insert(base);
                0
            }
            Entry::Occupied(mut entry) => {
                let old = entry.get();
                let cost = old.fact_count() + base.fact_count();
                entry.insert(old.join(&base));
                cost
            }
        }
    }

    /// Ensure a key has a reachable entry.
    pub fn insert_reachable(&mut self, key: PartitionKey) {
        self.entries
            .entry(key)
            .or_insert_with(|| BaseState::reachable(BTreeSet::new(), BTreeSet::new()));
    }

    /// Get or create a reachable entry for `key`.
    pub fn entry_or_insert_reachable(&mut self, key: &PartitionKey) -> &mut BaseState {
        self.entries
            .entry(key.clone())
            .or_insert_with(|| BaseState::reachable(BTreeSet::new(), BTreeSet::new()))
    }

    /// Borrow the entry for `key`.
    pub fn get(&self, key: &PartitionKey) -> Option<&BaseState> {
        self.entries.get(key)
    }

    /// Mutably borrow the entry for `key`.
    pub fn get_mut(&mut self, key: &PartitionKey) -> Option<&mut BaseState> {
        self.entries.get_mut(key)
    }

    /// Remove the entry for `key`.
    pub fn remove(&mut self, key: &PartitionKey) -> Option<BaseState> {
        self.entries.remove(key)
    }

    /// Borrow all entries in partition-key order.
    pub fn entries(&self) -> &BTreeMap<PartitionKey, BaseState> {
        &self.entries
    }

    pub(super) fn into_entries(self) -> BTreeMap<PartitionKey, BaseState> {
        self.entries
    }

    pub(super) fn values_mut(&mut self) -> impl Iterator<Item = &mut BaseState> {
        self.entries.values_mut()
    }

    /// Iterate entries in partition-key order.
    pub fn iter(&self) -> impl Iterator<Item = (&PartitionKey, &BaseState)> {
        self.entries.iter()
    }

    /// Number of stored entries, including any explicitly unreachable ones.
    pub fn entry_count(&self) -> usize {
        self.entries.len()
    }

    /// Total number of stored facts across all entries.
    pub fn fact_count(&self) -> usize {
        self.entries.values().map(BaseState::fact_count).sum()
    }

    /// True when every stored entry is unreachable (or there are no entries).
    pub fn is_unreachable(&self) -> bool {
        self.entries.values().all(BaseState::is_unreachable)
    }

    /// The pointwise domain order.
    pub fn leq(&self, other: &Self) -> bool {
        for (key, left) in &self.entries {
            match other.entries.get(key) {
                Some(right) => {
                    if !left.leq(right) {
                        return false;
                    }
                }
                None => {
                    if !left.is_unreachable() {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Pointwise join. Unreachable partitions are absorbed.
    pub fn join(&self, other: &Self) -> Self {
        let mut result = Self::new();
        for (key, left) in &self.entries {
            let joined = match other.entries.get(key) {
                Some(right) => left.join(right),
                None => left.clone(),
            };
            result.insert(key.clone(), joined);
        }
        for (key, right) in &other.entries {
            if !self.entries.contains_key(key) {
                result.insert(key.clone(), right.clone());
            }
        }
        result
    }

    /// Join any iterator of states. An empty iterator yields the empty state.
    pub fn join_all<I, B>(states: I) -> Self
    where
        I: IntoIterator<Item = B>,
        B: Borrow<Self>,
    {
        let mut result = Self::new();
        for state in states {
            result = result.join(state.borrow());
        }
        result
    }

    /// Normalize every entry and drop unreachable ones.
    pub fn normalize(&mut self) {
        let keys: Vec<PartitionKey> = self.entries.keys().cloned().collect();
        for key in keys {
            let remove = match self.entries.get_mut(&key) {
                Some(base) => {
                    base.normalize();
                    base.is_unreachable()
                }
                None => false,
            };
            if remove {
                self.entries.remove(&key);
            }
        }
    }

    /// Return a normalized copy.
    pub fn normalized(mut self) -> Self {
        self.normalize();
        self
    }

    /// Validate every entry without normalizing. Entries are checked in key
    /// order, so the first reported contradiction is deterministic.
    pub fn check_consistency(&self) -> Result<(), ConsistencyError> {
        for base in self.entries.values() {
            base.check_consistency()?;
        }
        Ok(())
    }
}

impl fmt::Display for AbstractState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("AbstractState{")?;
        for (position, (key, base)) in self.entries.iter().enumerate() {
            if position > 0 {
                f.write_str("; ")?;
            }
            write!(f, "{key} => {base}")?;
        }
        f.write_str("}")
    }
}

// Most transfers already use canonical facts. Keep the tree intact until a
// symmetric pair actually needs reordering.
fn canonicalize<T: Copy + Ord>(facts: &mut BTreeSet<T>, canonical: impl Fn(T) -> T) {
    if facts.iter().any(|&fact| fact != canonical(fact)) {
        *facts = std::mem::take(facts).into_iter().map(canonical).collect();
    }
}

fn normalize_sets(may: &mut BTreeSet<MayFact>, must: &mut BTreeSet<MustFact>) {
    canonicalize(may, MayFact::canonicalize);
    canonicalize(must, MustFact::canonicalize);

    // Most fields are initialized. Probe their counterparts only for
    // vacancies. The ordered ranges also skip unrelated storage facts.
    let first = SlotId::from_u32(0);
    let last = SlotId::from_u32(u32::MAX);
    let mut payloads = Vec::new();
    let conflicts: Vec<_> = must
        .range(MustFact::Vacant(first)..=MustFact::Vacant(last))
        .chain(must.range(MustFact::FieldVacant(first)..=MustFact::FieldVacant(last)))
        .chain(must.range(
            MustFact::VacantPayload(first, TypeId::from_u32(0))
                ..=MustFact::VacantPayload(last, TypeId::from_u32(u32::MAX)),
        ))
        .filter_map(|&vacant| {
            let full = match vacant {
                MustFact::Vacant(slot) => MustFact::Full(slot),
                MustFact::FieldVacant(slot) => MustFact::FieldFull(slot),
                MustFact::VacantPayload(slot, _) => {
                    payloads.push((slot, vacant));
                    return None;
                }
                _ => return None,
            };
            must.contains(&full).then_some((full, vacant))
        })
        .collect();
    for (full, vacant) in conflicts {
        must.remove(&full);
        must.remove(&vacant);
    }
    // Filling the payload or consuming its owner ends this vacancy.
    for (slot, fact) in payloads {
        if !must.contains(&MustFact::owns(slot))
            || !(must.contains(&MustFact::vacant(slot))
                || must.contains(&MustFact::field_vacant(slot)))
        {
            must.remove(&fact);
        }
    }
    may.retain(|fact| match *fact {
        MayFact::Initialization(slot, InitAlternative::Vacant) => {
            !must.contains(&MustFact::full(slot))
        }
        MayFact::Initialization(slot, InitAlternative::Full) => {
            !must.contains(&MustFact::vacant(slot))
        }
        MayFact::FieldInitialization(slot, InitAlternative::Vacant) => {
            !must.contains(&MustFact::field_full(slot))
        }
        MayFact::FieldInitialization(slot, InitAlternative::Full) => {
            !must.contains(&MustFact::field_vacant(slot))
        }
        _ => true,
    });
}

fn slots_with_must<F>(must: &BTreeSet<MustFact>, extract: F) -> BTreeSet<SlotId>
where
    F: Fn(&MustFact) -> Option<SlotId>,
{
    must.iter().filter_map(extract).collect()
}

fn slots_with_may<F>(may: &BTreeSet<MayFact>, extract: F) -> BTreeSet<SlotId>
where
    F: Fn(&MayFact) -> Option<SlotId>,
{
    may.iter().filter_map(extract).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analysis::facts::CardinalityClass;

    fn slot(raw: u32) -> SlotId {
        SlotId::from_u32(raw)
    }

    fn empty_reachable() -> BaseState {
        BaseState::reachable(BTreeSet::new(), BTreeSet::new())
    }

    #[test]
    fn join_is_idempotent_and_uses_must_intersection() {
        let mut left = empty_reachable();
        left.insert_must(MustFact::full(slot(0)));
        let mut right = empty_reachable();
        right.insert_must(MustFact::full(slot(1)));
        let joined = left.join(&right);
        assert_eq!(joined, joined.join(&joined));
        assert_eq!(joined.must().unwrap().len(), 0);
        assert!(left.join(&left) == left);
    }

    #[test]
    fn normalization_covers_both_ends_of_every_vacancy_range() {
        for id in [0, u32::MAX] {
            let s = slot(id);
            let payload = MustFact::VacantPayload(s, TypeId::from_u32(id));
            let mut facts = BTreeSet::from([MustFact::Owns(s), MustFact::Vacant(s), payload]);
            normalize_sets(&mut BTreeSet::new(), &mut facts);
            assert!(facts.contains(&payload));
            facts.extend([
                MustFact::Full(s),
                MustFact::FieldFull(s),
                MustFact::FieldVacant(s),
            ]);
            normalize_sets(&mut BTreeSet::new(), &mut facts);
            assert_eq!(facts, BTreeSet::from([MustFact::Owns(s)]));
        }
    }

    #[test]
    fn normalization_removes_contradictory_initialization() {
        let mut must = BTreeSet::new();
        must.insert(MustFact::Full(slot(0)));
        must.insert(MustFact::Vacant(slot(0)));
        let state = BaseState::reachable(BTreeSet::new(), must);
        let must = state.must().unwrap();
        assert!(!must.contains(&MustFact::Full(slot(0))));
        assert!(!must.contains(&MustFact::Vacant(slot(0))));
    }

    #[test]
    fn definite_full_drops_vacant_alternative() {
        let mut may = BTreeSet::new();
        may.insert(MayFact::Initialization(slot(0), InitAlternative::Vacant));
        may.insert(MayFact::Initialization(slot(0), InitAlternative::Full));
        let mut must = BTreeSet::new();
        must.insert(MustFact::Full(slot(0)));
        let state = BaseState::reachable(may, must);
        let may = state.may().unwrap();
        assert!(!may.contains(&MayFact::Initialization(slot(0), InitAlternative::Vacant)));
        assert!(may.contains(&MayFact::Initialization(slot(0), InitAlternative::Full)));
    }

    #[test]
    fn field_conflicts_leave_whole_slot_guarantees_intact() {
        let s = slot(0);
        let full = MustFact::full(s);
        let field = MayFact::field_initialization(s, InitAlternative::Vacant);
        let state = BaseState::reachable(
            [field, MayFact::initialization(s, InitAlternative::Vacant)].into(),
            [full, MustFact::field_full(s), MustFact::field_vacant(s)].into(),
        );
        assert_eq!(state.may().unwrap(), &BTreeSet::from([field]));
        assert_eq!(state.must().unwrap(), &BTreeSet::from([full]));
        assert_eq!(state.clone().normalized(), state);
    }

    #[test]
    fn normalization_merges_reversed_pairs() {
        let pair = MustFact::SameSource(slot(0), slot(1));
        let reversed = MustFact::SameSource(slot(1), slot(0));
        let state = BaseState::reachable(BTreeSet::new(), [pair, reversed].into());
        assert_eq!(state.must().unwrap(), &BTreeSet::from([pair]));
    }

    #[test]
    fn missing_full_is_not_vacancy() {
        let state = BaseState::reachable(BTreeSet::new(), BTreeSet::new());
        let must = state.must().unwrap();
        assert!(!must.contains(&MustFact::Full(slot(0))));
        assert!(!must.contains(&MustFact::Vacant(slot(0))));
    }

    #[test]
    fn definite_vacancy_excludes_full_alternatives_for_slots_and_fields() {
        let state = BaseState::reachable(
            [
                MayFact::initialization(slot(0), InitAlternative::Full),
                MayFact::field_initialization(slot(1), InitAlternative::Full),
            ]
            .into(),
            [MustFact::vacant(slot(0)), MustFact::field_vacant(slot(1))].into(),
        );
        assert!(state.may().unwrap().is_empty());
        assert_eq!(state.check_consistency(), Ok(()));
    }

    #[test]
    fn consistency_rejects_raw_conflicts() {
        let mut must = BTreeSet::new();
        must.insert(MustFact::Full(slot(0)));
        must.insert(MustFact::Vacant(slot(0)));
        assert_eq!(
            BaseState::validate_sets(&BTreeSet::new(), &must),
            Err(ConsistencyError::GuaranteedFullAndVacant { slot: slot(0) })
        );

        let mut may = BTreeSet::new();
        may.insert(MayFact::cardinality(slot(0), CardinalityClass::Zero));
        let mut must = BTreeSet::new();
        must.insert(MustFact::Vacant(slot(0)));
        assert_eq!(BaseState::validate_sets(&may, &must), Ok(()));
    }

    #[test]
    fn completion_is_compatible_with_full_and_is_intersected_on_join() {
        let completed = {
            let mut must = BTreeSet::new();
            must.insert(MustFact::full(slot(0)));
            must.insert(MustFact::frame_completed(slot(0)));
            BaseState::reachable(BTreeSet::new(), must)
        };
        let must = completed.must().unwrap();
        assert!(must.contains(&MustFact::full(slot(0))));
        assert!(must.contains(&MustFact::frame_completed(slot(0))));
        assert_eq!(completed.check_consistency(), Ok(()));

        let ongoing = empty_reachable();
        let joined = completed.join(&ongoing);
        assert!(!joined
            .must()
            .unwrap()
            .contains(&MustFact::frame_completed(slot(0))));
    }

    #[test]
    fn unreachable_is_join_identity_and_absorbed() {
        let key = PartitionKey::empty();
        let mut state = AbstractState::reachable(key.clone());
        state
            .entry_or_insert_reachable(&key)
            .insert_may(MayFact::live_loan(crate::ids::LoanRoleId::from_u32(0)));
        let empty = AbstractState::new();
        assert_eq!(empty.join(&state), state);
        assert_eq!(state.join(&empty), state);
        let mut with_unreachable = state.clone();
        with_unreachable.insert(key, BaseState::Unreachable);
        assert_eq!(with_unreachable.join(&state), state);
    }
}
