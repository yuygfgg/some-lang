//! Sparse sets of typed role IDs. A context uses a few dense ranges
//! of global IDs, including those borrowed from distant callers.

use crate::ids::Idx;
use std::marker::PhantomData;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::analysis) struct RoleMask<I> {
    words: Vec<(u64, u64)>,
    marker: PhantomData<fn() -> I>,
}

impl<I> Default for RoleMask<I> {
    fn default() -> Self {
        Self {
            words: Vec::new(),
            marker: PhantomData,
        }
    }
}

impl<I: Idx> RoleMask<I> {
    pub(in crate::analysis) fn insert(&mut self, id: I) -> bool {
        let index = id.raw() / 64;
        let bit = 1 << (id.raw() % 64);
        match self.words.binary_search_by_key(&index, |&(i, _)| i) {
            Ok(i) => {
                let previous = self.words[i].1;
                self.words[i].1 |= bit;
                previous & bit == 0
            }
            Err(i) => {
                self.words.insert(i, (index, bit));
                true
            }
        }
    }

    pub(super) fn bits(&self, index: u64) -> u64 {
        self.words
            .binary_search_by_key(&index, |&(i, _)| i)
            .map_or(0, |i| self.words[i].1)
    }

    pub(in crate::analysis) fn contains(&self, id: I) -> bool {
        self.bits(id.raw() / 64) & (1 << (id.raw() % 64)) != 0
    }

    pub(in crate::analysis) fn is_subset(&self, other: &Self) -> bool {
        self.words
            .iter()
            .all(|&(i, bits)| other.bits(i) & bits == bits)
    }
}

impl<I: Idx> FromIterator<I> for RoleMask<I> {
    fn from_iter<T: IntoIterator<Item = I>>(iter: T) -> Self {
        let mut result = Self::default();
        for id in iter {
            result.insert(id);
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::LoanRoleId;
    use proptest::prelude::*;
    use std::collections::BTreeSet;

    fn loans() -> impl Strategy<Value = Vec<LoanRoleId>> {
        let id = prop_oneof![0..200u32, u32::MAX - 65..=u32::MAX, any::<u32>()];
        prop::collection::vec(id.prop_map(LoanRoleId::from_u32), 0..128)
    }

    proptest! {
        #[test]
        fn membership_and_coverage_match_ordered_sets(left in loans(), right in loans()) {
            let mut a = RoleMask::default();
            let mut expected = BTreeSet::new();
            for &loan in &left {
                prop_assert_eq!(a.insert(loan), expected.insert(loan));
                prop_assert!(!a.insert(loan));
            }
            let b: RoleMask<_> = right.iter().copied().collect();
            let union: RoleMask<_> = left.iter().chain(&right).copied().collect();
            let other: BTreeSet<_> = right.into_iter().collect();
            for &loan in expected.union(&other) {
                prop_assert_eq!(a.contains(loan), expected.contains(&loan));
            }
            prop_assert_eq!(a.is_subset(&b), expected.is_subset(&other));
            prop_assert!(a.is_subset(&union) && b.is_subset(&union));
            prop_assert_eq!(a, expected.into_iter().rev().collect());
        }
    }
}
