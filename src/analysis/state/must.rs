//! A sparse bitmap for the common one-role guarantees.
//!
//! Role IDs are global. A single call can refer to a few dense ranges that
//! are far apart. Store only nonempty words, sorted by predicate and role.
//! Facts with additional data retain their ordinary ordered representation.

use super::set::{merge_by, Pair};
use super::{FactSet, MustFact, RoleMask};
use crate::ids::{SlotId, StorageRoleId};
use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::fmt;

// Keep the order of these predicates in sync with MustFact for ordered iteration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Predicate {
    ValidStorage,
    Full,
    EmptyArray,
    InactivePayload,
    Vacant,
    FieldFull,
    FieldVacant,
    CaptureReady,
    Owns,
    CanRead,
    CanWrite,
}

impl Predicate {
    fn split(fact: &MustFact) -> Option<(Self, u32)> {
        Some(match *fact {
            MustFact::ValidStorage(id) => (Self::ValidStorage, id.index() as u32),
            MustFact::Full(id) => (Self::Full, id.index() as u32),
            MustFact::EmptyArray(id) => (Self::EmptyArray, id.index() as u32),
            MustFact::InactivePayload(id) => (Self::InactivePayload, id.index() as u32),
            MustFact::Vacant(id) => (Self::Vacant, id.index() as u32),
            MustFact::FieldFull(id) => (Self::FieldFull, id.index() as u32),
            MustFact::FieldVacant(id) => (Self::FieldVacant, id.index() as u32),
            MustFact::CaptureReady(id) => (Self::CaptureReady, id.index() as u32),
            MustFact::Owns(id) => (Self::Owns, id.index() as u32),
            MustFact::CanRead(id) => (Self::CanRead, id.index() as u32),
            MustFact::CanWrite(id) => (Self::CanWrite, id.index() as u32),
            _ => return None,
        })
    }

    fn fact(self, id: u32) -> MustFact {
        let slot = SlotId::from_u32(id);
        match self {
            Self::ValidStorage => MustFact::ValidStorage(StorageRoleId::from_u32(id)),
            Self::Full => MustFact::Full(slot),
            Self::EmptyArray => MustFact::EmptyArray(slot),
            Self::InactivePayload => MustFact::InactivePayload(slot),
            Self::Vacant => MustFact::Vacant(slot),
            Self::FieldFull => MustFact::FieldFull(slot),
            Self::FieldVacant => MustFact::FieldVacant(slot),
            Self::CaptureReady => MustFact::CaptureReady(slot),
            Self::Owns => MustFact::Owns(slot),
            Self::CanRead => MustFact::CanRead(slot),
            Self::CanWrite => MustFact::CanWrite(slot),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Key(Predicate, u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Word {
    key: Key,
    bits: u64,
}

/// Select the same storage roles and value slots in every partition.
pub(in crate::analysis) struct Projection {
    slots: RoleMask<SlotId>,
    storage: RoleMask<StorageRoleId>,
}

impl Projection {
    pub(in crate::analysis) fn new(
        slots: impl IntoIterator<Item = SlotId>,
        storage: impl IntoIterator<Item = StorageRoleId>,
    ) -> Self {
        Self {
            slots: slots.into_iter().collect(),
            storage: storage.into_iter().collect(),
        }
    }

    pub(in crate::analysis) fn contains(&self, slot: SlotId) -> bool {
        self.slots.contains(slot)
    }

    fn bits(&self, Key(predicate, index): Key) -> u64 {
        if predicate == Predicate::ValidStorage {
            self.storage.bits(index.into())
        } else {
            self.slots.bits(index.into())
        }
    }
}

impl Word {
    fn single(fact: &MustFact) -> Option<Self> {
        let (predicate, id) = Predicate::split(fact)?;
        Some(Self {
            key: Key(predicate, id / 64),
            bits: 1 << (id % 64),
        })
    }

    fn first(self) -> MustFact {
        let Key(predicate, index) = self.key;
        predicate.fact(index * 64 + self.bits.trailing_zeros())
    }
}

/// Value details that disappear when the owner is destroyed. A move
/// also removes the slot's Boolean and relational facts.
fn value_detail_slot(fact: &MustFact) -> Option<SlotId> {
    match *fact {
        MustFact::VacantPayload(slot, _)
        | MustFact::AppendPosition(slot, _)
        | MustFact::EmptyArraysAt(slot, _)
        | MustFact::Enrolled(slot, ..)
        | MustFact::EnrolledChild(slot, ..)
        | MustFact::SharedOrigin(slot, _)
        | MustFact::FrameCompleted(slot)
        | MustFact::ControlsPackage(slot) => Some(slot),
        _ => None,
    }
}

/// Definite guarantees in one partition. Iteration follows `MustFact` order.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct MustSet {
    words: Vec<Word>,
    details: FactSet<MustFact>,
}

impl MustSet {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn is_empty(&self) -> bool {
        self.words.is_empty() && self.details.is_empty()
    }

    pub fn len(&self) -> usize {
        self.words
            .iter()
            .map(|w| w.bits.count_ones() as usize)
            .sum::<usize>()
            + self.details.len()
    }

    /// The history budget counts consecutive roles of one predicate as one
    /// run, including a run that crosses a word boundary.
    pub(in crate::analysis) fn runs(&self) -> usize {
        let mut count = self.details.len();
        let mut continuation = None;
        for &Word {
            key: Key(predicate, index),
            bits,
        } in &self.words
        {
            let previous = u64::from(continuation == Some(Key(predicate, index)));
            count += (bits & !((bits << 1) | previous)).count_ones() as usize;
            continuation = (bits >> 63 != 0).then_some(Key(predicate, index + 1));
        }
        count
    }

    fn find(&self, key: Key) -> Result<usize, usize> {
        self.words.binary_search_by_key(&key, |w| w.key)
    }

    pub fn contains(&self, fact: &MustFact) -> bool {
        match Word::single(fact) {
            Some(w) => self
                .find(w.key)
                .is_ok_and(|i| self.words[i].bits & w.bits != 0),
            None => self.details.contains(fact),
        }
    }

    pub fn insert(&mut self, fact: MustFact) -> bool {
        let Some(w) = Word::single(&fact) else {
            return self.details.insert(fact);
        };
        match self.find(w.key) {
            Ok(i) => {
                let bits = &mut self.words[i].bits;
                let old = *bits;
                *bits |= w.bits;
                *bits != old
            }
            Err(i) => {
                self.words.insert(i, w);
                true
            }
        }
    }

    pub fn remove(&mut self, fact: &MustFact) -> bool {
        let Some(w) = Word::single(fact) else {
            return self.details.remove(fact);
        };
        let Ok(i) = self.find(w.key) else {
            return false;
        };
        let bits = &mut self.words[i].bits;
        let old = *bits;
        *bits &= !w.bits;
        if *bits == 0 {
            self.words.remove(i);
        }
        old & w.bits != 0
    }

    pub fn iter(&self) -> impl Iterator<Item = MustFact> + '_ {
        let mut words = self.words.iter().copied();
        let mut word = words.next();
        let mut details = self.details.iter().copied().peekable();
        std::iter::from_fn(move || {
            let Some(w) = &mut word else {
                return details.next();
            };
            let fact = w.first();
            if details.peek().is_some_and(|other| *other < fact) {
                return details.next();
            }
            w.bits &= w.bits - 1;
            if w.bits == 0 {
                word = words.next();
            }
            Some(fact)
        })
    }

    /// Facts that carry more than a single storage or slot role, plus
    /// frame completion and package control. No bitmap predicate occurs here.
    pub(in crate::analysis) fn details(&self) -> &FactSet<MustFact> {
        &self.details
    }

    pub(in crate::analysis) fn retain_details(&mut self, keep: impl FnMut(&MustFact) -> bool) {
        self.details.retain(keep);
    }

    fn select(
        &self,
        roles: &Projection,
        include: impl Fn(Predicate) -> bool,
        keep: impl Fn(&MustFact) -> bool,
    ) -> Self {
        let words = self
            .words
            .iter()
            .filter_map(|&Word { key, bits }| {
                if !include(key.0) {
                    return None;
                }
                let bits = bits & roles.bits(key);
                (bits != 0).then_some(Word { key, bits })
            })
            .collect();
        Self {
            words,
            details: self.details.iter().copied().filter(keep).collect(),
        }
    }

    /// Copy the single-role guarantees selected by a call boundary. The
    /// caller decides which relations and payloads cross that boundary.
    pub(in crate::analysis) fn project(
        &self,
        slots: &BTreeSet<SlotId>,
        storage: &BTreeSet<StorageRoleId>,
        keep: impl Fn(&MustFact) -> bool,
    ) -> Self {
        let roles = Projection::new(slots.iter().copied(), storage.iter().copied());
        self.select(&roles, |_| true, keep)
    }

    /// A plain local needs storage, initialization, access and Boolean facts.
    pub(in crate::analysis) fn locals(&self, roles: &Projection) -> Self {
        self.select(
            roles,
            |kind| match kind {
                Predicate::ValidStorage
                | Predicate::Full
                | Predicate::Vacant
                | Predicate::Owns
                | Predicate::FieldFull
                | Predicate::FieldVacant
                | Predicate::CanRead
                | Predicate::CanWrite
                | Predicate::InactivePayload => true,
                Predicate::EmptyArray | Predicate::CaptureReady => false,
            },
            |fact| matches!(fact, MustFact::BoolValue(slot, _) if roles.contains(*slot)),
        )
    }

    /// Drop the value guarantees of these slots. Storage stays live until
    /// the lifetime of the container or the inline frame ends.
    pub(in crate::analysis) fn drop_values(
        &mut self,
        slots: &BTreeSet<SlotId>,
        storage: Option<&BTreeSet<StorageRoleId>>,
    ) {
        let roles = Projection::new(
            slots.iter().copied(),
            storage.into_iter().flatten().copied(),
        );
        self.words.retain_mut(|word| {
            word.bits &= !roles.bits(word.key);
            word.bits != 0
        });
        self.details
            .retain(|fact| value_detail_slot(fact).is_none_or(|slot| !roles.contains(slot)));
    }

    /// Consume a single slot, including its relations with other slots.
    /// Slot IDs and storage IDs belong to different domains.
    pub(in crate::analysis) fn consume_slot(&mut self, slot: SlotId) {
        let id = slot.index() as u32;
        let bit = 1u64 << (id % 64);
        self.words.retain_mut(|word| {
            let Key(predicate, index) = word.key;
            if predicate != Predicate::ValidStorage && index == id / 64 {
                word.bits &= !bit;
            }
            word.bits != 0
        });
        self.details.retain(|fact| match *fact {
            MustFact::Separate(left, right)
            | MustFact::SameSource(left, right)
            | MustFact::ViewRoot(left, right) => left != slot && right != slot,
            MustFact::BoolValue(s, _) | MustFact::BelongsTo(s, _) => s != slot,
            _ => value_detail_slot(fact) != Some(slot),
        });
    }

    pub(in crate::analysis) fn has_vacant_field(&self, members: &RoleMask<SlotId>) -> bool {
        let start = self
            .words
            .partition_point(|w| w.key.0 < Predicate::FieldVacant);
        self.words[start..]
            .iter()
            .take_while(|w| w.key.0 == Predicate::FieldVacant)
            .any(|w| w.bits & members.bits(w.key.1.into()) != 0)
    }

    pub(in crate::analysis) fn retain(&mut self, mut keep: impl FnMut(&MustFact) -> bool) {
        self.words.retain_mut(|word| {
            let mut rest = *word;
            while rest.bits != 0 {
                if !keep(&rest.first()) {
                    word.bits &= !(rest.bits & rest.bits.wrapping_neg());
                }
                rest.bits &= rest.bits - 1;
            }
            word.bits != 0
        });
        self.details.retain(keep);
    }

    fn align<'a>(&'a self, other: &'a Self) -> impl Iterator<Item = Pair<'a, Word>> {
        merge_by(&self.words, &other.words, |a, b| a.key.cmp(&b.key))
    }

    pub fn is_superset(&self, other: &Self) -> bool {
        self.align(other).all(|pair| match pair {
            Pair::Left(_) => true,
            Pair::Right(_) => false,
            Pair::Both(a, b) => a.bits & b.bits == b.bits,
        }) && self.details.is_superset(&other.details)
    }

    pub(in crate::analysis) fn intersection(&self, other: &Self) -> Self {
        let words = self
            .align(other)
            .filter_map(|pair| {
                let Pair::Both(a, b) = pair else { return None };
                let bits = a.bits & b.bits;
                (bits != 0).then_some(Word { key: a.key, bits })
            })
            .collect();
        Self {
            words,
            details: self.details.intersection(&other.details).copied().collect(),
        }
    }

    pub(in crate::analysis) fn symmetric_difference(&self, other: &Self) -> Self {
        let words = self
            .align(other)
            .filter_map(|pair| match pair {
                Pair::Left(w) | Pair::Right(w) => Some(*w),
                Pair::Both(a, b) => {
                    let bits = a.bits ^ b.bits;
                    (bits != 0).then_some(Word { key: a.key, bits })
                }
            })
            .collect();
        Self {
            words,
            details: self
                .details
                .symmetric_difference(&other.details)
                .copied()
                .collect(),
        }
    }

    pub(in crate::analysis) fn toggle(&mut self, changes: &Self) {
        for &w in &changes.words {
            match self.find(w.key) {
                Ok(i) => {
                    self.words[i].bits ^= w.bits;
                    if self.words[i].bits == 0 {
                        self.words.remove(i);
                    }
                }
                Err(i) => self.words.insert(i, w),
            }
        }
        self.details.toggle(changes.details.as_slice());
    }

    /// A slot cannot be both full and vacant. Clear both guarantees on a conflict.
    pub(super) fn normalize(&mut self) {
        super::canonicalize(&mut self.details, MustFact::canonicalize);
        let mut changed = false;
        for i in 0..self.words.len() {
            let Key(predicate, index) = self.words[i].key;
            let full = match predicate {
                Predicate::Vacant => Predicate::Full,
                Predicate::FieldVacant => Predicate::FieldFull,
                _ => continue,
            };
            if let Ok(j) = self.find(Key(full, index)) {
                let conflicts = self.words[i].bits & self.words[j].bits;
                if conflicts != 0 {
                    self.words[i].bits &= !conflicts;
                    self.words[j].bits &= !conflicts;
                    changed = true;
                }
            }
        }
        if changed {
            self.words.retain(|w| w.bits != 0);
        }
    }
}

impl Extend<MustFact> for MustSet {
    fn extend<I: IntoIterator<Item = MustFact>>(&mut self, iter: I) {
        for fact in iter {
            self.insert(fact);
        }
    }
}

impl FromIterator<MustFact> for MustSet {
    fn from_iter<I: IntoIterator<Item = MustFact>>(iter: I) -> Self {
        let mut result = Self::new();
        result.extend(iter);
        result
    }
}

impl<const N: usize> From<[MustFact; N]> for MustSet {
    fn from(facts: [MustFact; N]) -> Self {
        facts.into_iter().collect()
    }
}

impl Ord for MustSet {
    fn cmp(&self, other: &Self) -> Ordering {
        self.iter().cmp(other.iter())
    }
}

impl PartialOrd for MustSet {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Debug for MustSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analysis::GroupMask;
    use crate::ids::{DomainPortId, TypeId};
    use proptest::prelude::*;

    fn facts() -> impl Strategy<Value = Vec<MustFact>> {
        let id = prop_oneof![0u32..135, (u32::MAX - 65)..=u32::MAX, any::<u32>()];
        let fact = (id, 0u8..18).prop_map(|(id, kind)| {
            let slot = SlotId::from_u32(id);
            match kind {
                0 => MustFact::ValidStorage(StorageRoleId::from_u32(id)),
                1 => MustFact::Full(slot),
                2 => MustFact::EmptyArray(slot),
                3 => MustFact::AppendPosition(slot, id as u64),
                4 => MustFact::InactivePayload(slot),
                5 => MustFact::BoolValue(slot, false),
                6 => MustFact::Vacant(slot),
                7 => MustFact::VacantPayload(slot, TypeId::from_u32(id)),
                8 => MustFact::FieldFull(slot),
                9 => MustFact::FieldVacant(slot),
                10 => MustFact::FrameCompleted(slot),
                11 => MustFact::CaptureReady(slot),
                12 => MustFact::Owns(slot),
                13 => MustFact::ControlsPackage(slot),
                14 => MustFact::CanRead(slot),
                15 => MustFact::CanWrite(slot),
                16 => MustFact::separate(slot, SlotId::from_u32(5)),
                _ => MustFact::Covers(
                    DomainPortId::from_u32(id),
                    GroupMask::singleton(511).unwrap(),
                ),
            }
        });
        prop::collection::vec(fact, 0..96)
    }

    fn check(set: &MustSet, expected: &BTreeSet<MustFact>) {
        assert_eq!(set.is_empty(), expected.is_empty());
        assert_eq!(set.len(), expected.len());
        assert!(set.iter().eq(expected.iter().copied()));
        assert!(expected.iter().all(|f| set.contains(f)));
        assert_eq!(set, &expected.iter().copied().collect::<MustSet>());
    }

    proptest! {
        #![proptest_config(ProptestConfig { cases: 128, .. ProptestConfig::default() })]

        #[test]
        fn matches_ordered_sets(left in facts(), right in facts()) {
            let (mut a, mut b) = (MustSet::new(), BTreeSet::new());
            for f in left {
                prop_assert_eq!(a.insert(f), b.insert(f));
                prop_assert!(!a.insert(f));
            }
            let c: MustSet = right.iter().copied().collect();
            let d: BTreeSet<_> = right.iter().copied().collect();
            check(&a, &b);
            let members: RoleMask<_> = right.iter().filter_map(|fact| {
                Predicate::split(fact).map(|(_, id)| SlotId::from_u32(id))
            }).collect();
            let vacant = b.iter().any(|fact| matches!(fact, MustFact::FieldVacant(slot) if members.contains(*slot)));
            prop_assert_eq!(a.has_vacant_field(&members), vacant);
            prop_assert_eq!(a.cmp(&c), b.cmp(&d));
            prop_assert_eq!(a.is_superset(&c), b.is_superset(&d));
            let common = a.intersection(&c);
            check(&common, &b.intersection(&d).copied().collect());
            prop_assert!(a.is_superset(&common));
            let delta = a.symmetric_difference(&c);
            check(&delta, &b.symmetric_difference(&d).copied().collect());
            let mut replay = a.clone();
            replay.toggle(&delta);
            check(&replay, &d);
            replay.toggle(&delta);
            check(&replay, &b);
            for f in right {
                prop_assert_eq!(a.remove(&f), b.remove(&f));
            }
            check(&a, &b);
            a.retain(|fact| !matches!(fact, MustFact::Full(_) | MustFact::BoolValue(..)));
            b.retain(|fact| !matches!(fact, MustFact::Full(_) | MustFact::BoolValue(..)));
            check(&a, &b);
        }
    }

    #[test]
    fn consumption_removes_only_the_named_slot_and_its_relations() {
        let [left, slot, right] = [63, 64, 65].map(SlotId::from_u32);
        let port = DomainPortId::from_u32(64);
        let preserved = MustSet::from([
            MustFact::ValidStorage(StorageRoleId::from_u32(64)),
            MustFact::Covers(port, GroupMask::singleton(2).unwrap()),
            MustFact::FieldVacant(left),
            MustFact::BoolValue(right, true),
            MustFact::separate(left, right),
            MustFact::BelongsTo(left, port),
        ]);
        let mut facts = preserved.clone();
        facts.extend([
            MustFact::Full(slot),
            MustFact::Owns(slot),
            MustFact::CanRead(slot),
            MustFact::FieldVacant(slot),
            MustFact::BoolValue(slot, false),
            MustFact::AppendPosition(slot, 3),
            MustFact::BelongsTo(slot, port),
            MustFact::same_source(left, slot),
            MustFact::separate(slot, right),
        ]);
        let selected = [slot, right].into_iter().collect();
        assert!(facts.has_vacant_field(&selected));
        facts.consume_slot(slot);
        assert_eq!(facts, preserved);
        assert!(!facts.has_vacant_field(&selected));
    }

    #[test]
    fn runs_span_words_but_not_predicates_or_gaps() {
        let mut set = MustSet::new();
        for id in (0..130).chain(191..258).chain((u32::MAX - 64)..=u32::MAX) {
            set.insert(MustFact::Full(SlotId::from_u32(id)));
            set.insert(MustFact::ValidStorage(StorageRoleId::from_u32(id)));
        }
        assert_eq!(set.runs(), 6);
        set.remove(&MustFact::Full(SlotId::from_u32(64)));
        assert_eq!(set.runs(), 7);
        set.insert(MustFact::BoolValue(SlotId::from_u32(1), true));
        set.insert(MustFact::BoolValue(SlotId::from_u32(2), true));
        assert_eq!(set.runs(), 9);
    }

    #[test]
    fn local_projection_keeps_slot_and_storage_ids_independent() {
        let slot = SlotId::from_u32;
        let storage = StorageRoleId::from_u32;
        let selected = Projection::new([slot(64), slot(0), slot(64)], [storage(1)]);
        let mut facts = MustSet::from([
            MustFact::ValidStorage(storage(0)),
            MustFact::ValidStorage(storage(1)),
            MustFact::Full(slot(0)),
            MustFact::Full(slot(1)),
            MustFact::BoolValue(slot(64), true),
            MustFact::FieldVacant(slot(64)),
            MustFact::EmptyArray(slot(64)),
            MustFact::CaptureReady(slot(0)),
            MustFact::SharedOrigin(slot(64), crate::ids::GroupOriginId::from_u32(7)),
        ]);
        assert_eq!(
            facts.locals(&selected),
            MustSet::from([
                MustFact::ValidStorage(storage(1)),
                MustFact::Full(slot(0)),
                MustFact::BoolValue(slot(64), true),
                MustFact::FieldVacant(slot(64)),
            ])
        );
        facts.drop_values(
            &BTreeSet::from([slot(0), slot(64)]),
            Some(&BTreeSet::from([storage(1)])),
        );
        assert_eq!(
            facts,
            MustSet::from([
                MustFact::ValidStorage(storage(0)),
                MustFact::Full(slot(1)),
                MustFact::BoolValue(slot(64), true),
            ])
        );
    }
}
