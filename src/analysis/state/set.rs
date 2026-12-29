//! Small ordered sets of atomic facts. The solver usually copies or scans
//! an entire partition. Keep its facts in one contiguous allocation.

use std::{
    cmp::Ordering,
    fmt,
    ops::{Bound, RangeBounds},
    slice, vec,
};

/// Align sorted facts or bitmap words without materializing the union.
pub(super) enum Pair<'a, T> {
    Left(&'a T),
    Both(&'a T, &'a T),
    Right(&'a T),
}

pub(super) fn merge_by<'a, T>(
    mut left: &'a [T],
    mut right: &'a [T],
    compare: impl Fn(&T, &T) -> Ordering + 'a,
) -> impl Iterator<Item = Pair<'a, T>> {
    std::iter::from_fn(move || {
        let order = match (left.first(), right.first()) {
            (Some(a), Some(b)) => compare(a, b),
            (Some(_), None) => Ordering::Less,
            (None, Some(_)) => Ordering::Greater,
            (None, None) => return None,
        };
        Some(match order {
            Ordering::Less => Pair::Left(left.split_off_first()?),
            Ordering::Greater => Pair::Right(right.split_off_first()?),
            Ordering::Equal => Pair::Both(left.split_off_first()?, right.split_off_first()?),
        })
    })
}

fn changes<'a, T: Ord>(left: &'a [T], right: &'a [T]) -> impl Iterator<Item = &'a T> {
    merge_by(left, right, Ord::cmp).filter_map(|pair| match pair {
        Pair::Left(fact) | Pair::Right(fact) => Some(fact),
        Pair::Both(..) => None,
    })
}

/// A sorted set of facts. Iteration and comparisons follow the order of `T`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct FactSet<T>(Vec<T>);

impl<T> Default for FactSet<T> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<T: fmt::Debug> fmt::Debug for FactSet<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self).finish()
    }
}

impl<T: Ord> FactSet<T> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(super) fn as_slice(&self) -> &[T] {
        &self.0
    }

    pub fn iter(&self) -> slice::Iter<'_, T> {
        self.0.iter()
    }

    pub fn range(&self, range: impl RangeBounds<T>) -> slice::Iter<'_, T> {
        let start = match range.start_bound() {
            Bound::Included(f) => self.0.partition_point(|x| x < f),
            Bound::Excluded(f) => self.0.partition_point(|x| x <= f),
            Bound::Unbounded => 0,
        };
        let end = match range.end_bound() {
            Bound::Included(f) => self.0.partition_point(|x| x <= f),
            Bound::Excluded(f) => self.0.partition_point(|x| x < f),
            Bound::Unbounded => self.len(),
        };
        self.0[start..end].iter()
    }

    pub fn contains(&self, fact: &T) -> bool {
        self.0.binary_search(fact).is_ok()
    }

    pub fn insert(&mut self, fact: T) -> bool {
        if self.0.last().is_none_or(|last| *last < fact) {
            self.0.push(fact);
            return true;
        }
        let Err(i) = self.0.binary_search(&fact) else {
            return false;
        };
        self.0.insert(i, fact);
        true
    }

    pub fn remove(&mut self, fact: &T) -> bool {
        let Ok(i) = self.0.binary_search(fact) else {
            return false;
        };
        self.0.remove(i);
        true
    }

    pub fn retain(&mut self, keep: impl FnMut(&T) -> bool) {
        self.0.retain(keep);
    }

    /// Apply a sorted symmetric difference. A single edit can reuse the
    /// allocation. A batch must not shift the same suffix for every edit.
    pub(in crate::analysis) fn toggle(&mut self, delta: &[T])
    where
        T: Copy,
    {
        match delta {
            [] => (),
            [fact] => match self.0.binary_search(fact) {
                Ok(i) => {
                    self.0.remove(i);
                }
                Err(i) => self.0.insert(i, *fact),
            },
            _ => self.0 = changes(&self.0, delta).copied().collect(),
        }
    }

    fn merge<'a>(&'a self, other: &'a Self) -> impl Iterator<Item = Pair<'a, T>> {
        merge_by(&self.0, &other.0, Ord::cmp)
    }

    pub fn is_subset(&self, other: &Self) -> bool {
        self.len() <= other.len() && self.difference(other).next().is_none()
    }

    pub fn is_superset(&self, other: &Self) -> bool {
        other.is_subset(self)
    }

    pub fn union<'a>(&'a self, other: &'a Self) -> impl Iterator<Item = &'a T> {
        self.merge(other).map(|pair| match pair {
            Pair::Left(fact) | Pair::Right(fact) | Pair::Both(fact, _) => fact,
        })
    }

    pub fn intersection<'a>(&'a self, other: &'a Self) -> impl Iterator<Item = &'a T> {
        self.merge(other).filter_map(|pair| match pair {
            Pair::Both(fact, _) => Some(fact),
            _ => None,
        })
    }

    pub fn difference<'a>(&'a self, other: &'a Self) -> impl Iterator<Item = &'a T> {
        self.merge(other).filter_map(|pair| match pair {
            Pair::Left(fact) => Some(fact),
            _ => None,
        })
    }

    pub fn symmetric_difference<'a>(&'a self, other: &'a Self) -> impl Iterator<Item = &'a T> {
        changes(&self.0, &other.0)
    }
}

impl<T> IntoIterator for FactSet<T> {
    type Item = T;
    type IntoIter = vec::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<'a, T> IntoIterator for &'a FactSet<T> {
    type Item = &'a T;
    type IntoIter = slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl<T: Ord> FromIterator<T> for FactSet<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        let mut items: Vec<_> = iter.into_iter().collect();
        items.sort_unstable();
        items.dedup();
        Self(items)
    }
}

impl<T: Ord> Extend<T> for FactSet<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        let start = self.len().saturating_sub(1);
        self.0.extend(iter);
        if !self.0[start..].is_sorted_by(|a, b| a < b) {
            self.0.sort_unstable();
            self.0.dedup();
        }
    }
}

impl<'a, T: Ord + Copy> Extend<&'a T> for FactSet<T> {
    fn extend<I: IntoIterator<Item = &'a T>>(&mut self, iter: I) {
        self.extend(iter.into_iter().copied())
    }
}

impl<T: Ord, const N: usize> From<[T; N]> for FactSet<T> {
    fn from(items: [T; N]) -> Self {
        items.into_iter().collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;
    use std::collections::BTreeSet;

    #[test]
    fn bulk_changes_keep_one_copy_of_each_fact() {
        let mut set = FactSet::from([0, 1, 63, 64]);
        set.extend((0..32_768).rev());
        assert!(set.iter().copied().eq(0..32_768));
        let even: Vec<_> = (0..32_768).step_by(2).collect();
        set.toggle(&even);
        assert!(set.iter().copied().eq((1..32_768).step_by(2)));
        set.toggle(&even);
        assert!(set.iter().copied().eq(0..32_768));
    }

    proptest! {
        #[test]
        fn operations_follow_set_order(
            left in prop::collection::vec(any::<u8>(), 0..96),
            right in prop::collection::vec(any::<u8>(), 0..96),
            first in 0u8..128,
            last in 128u8..=255,
        ) {
            let mut actual = FactSet::new();
            let mut expected = BTreeSet::new();
            for x in left {
                prop_assert_eq!(actual.insert(x), expected.insert(x));
            }
            let b: FactSet<_> = right.iter().copied().collect();
            let mut combined = actual.clone();
            combined.extend(&right);
            let other: BTreeSet<_> = right.into_iter().collect();
            prop_assert!(combined.iter().eq(expected.union(&other)));
            prop_assert!(actual.iter().eq(&expected));
            prop_assert!(actual.range(first..=last).eq(expected.range(first..=last)));
            prop_assert!(actual.range(..first).eq(expected.range(..first)));
            prop_assert!(actual.range(last..).eq(expected.range(last..)));
            prop_assert!(actual.union(&b).eq(expected.union(&other)));
            prop_assert!(actual.intersection(&b).eq(expected.intersection(&other)));
            prop_assert!(actual.difference(&b).eq(expected.difference(&other)));
            prop_assert_eq!(actual.is_subset(&b), expected.is_subset(&other));
            let changes = actual.symmetric_difference(&b).copied().collect::<Vec<_>>();
            prop_assert!(changes.iter().eq(expected.symmetric_difference(&other)));
            actual.toggle(&changes);
            prop_assert_eq!(&actual, &b);
            actual.toggle(&changes);
            for x in other {
                prop_assert_eq!(actual.remove(&x), expected.remove(&x));
            }
            prop_assert!(actual.iter().eq(&expected));
        }
    }
}
