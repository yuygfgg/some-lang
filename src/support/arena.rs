//! Typed dense arena storage.
//!
//! `Arena` is deliberately small: it owns a `Vec<T>` and a checked ID counter.
//! Worklists, fact sets, and persistent maps are ordinary standard-library
//! collections elsewhere in the compiler.

use std::ops::{Index, IndexMut};

use crate::ids::{IdCounter, IdOverflow, Idx};

/// An owned vector indexed by one typed ID domain.
#[derive(Debug, Clone)]
pub struct Arena<I: Idx, T> {
    items: Vec<T>,
    base: u64,
    counter: IdCounter<I>,
}

impl<I: Idx, T> Arena<I, T> {
    /// Create an empty arena whose first allocation is the domain's first ID.
    pub fn new() -> Self {
        Self::with_counter(IdCounter::new())
    }

    /// Create an empty arena that continues a caller-supplied counter.
    ///
    /// The arena records the counter's current position as its index base, so
    /// IDs allocated before the arena was created need not be stored here.
    pub fn with_counter(counter: IdCounter<I>) -> Self {
        let base = counter.next_raw() as u64;
        Self {
            items: Vec::new(),
            base,
            counter,
        }
    }

    /// Store `value` and return its fresh ID.
    ///
    /// On overflow the value is dropped and no ID is consumed.
    pub fn alloc(&mut self, value: T) -> Result<I, IdOverflow> {
        let id = self.counter.alloc()?;
        self.items.push(value);
        Ok(id)
    }

    pub fn get(&self, id: I) -> Option<&T> {
        self.offset(id).and_then(|offset| self.items.get(offset))
    }

    pub fn get_mut(&mut self, id: I) -> Option<&mut T> {
        self.offset(id)
            .and_then(|offset| self.items.get_mut(offset))
    }

    /// Iterate in allocation order, yielding each element with its ID.
    pub fn iter(&self) -> impl Iterator<Item = (I, &T)> + '_ {
        let base = self.base;
        self.items
            .iter()
            .enumerate()
            .map(move |(offset, value)| (I::from_raw(base + offset as u64), value))
    }

    /// Iterate mutably in allocation order, yielding each element with its ID.
    pub fn iter_mut(&mut self) -> impl Iterator<Item = (I, &mut T)> + '_ {
        let base = self.base;
        self.items
            .iter_mut()
            .enumerate()
            .map(move |(offset, value)| (I::from_raw(base + offset as u64), value))
    }

    pub fn len(&self) -> usize {
        self.items.len()
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// The raw ID that the next successful allocation will use.
    pub fn next_raw(&self) -> u128 {
        self.counter.next_raw()
    }

    fn offset(&self, id: I) -> Option<usize> {
        let raw = id.raw();
        let offset = raw.checked_sub(self.base)?;
        usize::try_from(offset).ok()
    }
}

impl<I: Idx, T> Default for Arena<I, T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<I: Idx, T> Index<I> for Arena<I, T> {
    type Output = T;

    fn index(&self, index: I) -> &Self::Output {
        self.get(index).expect("arena ID out of range")
    }
}

impl<I: Idx, T> IndexMut<I> for Arena<I, T> {
    fn index_mut(&mut self, index: I) -> &mut Self::Output {
        self.get_mut(index).expect("arena ID out of range")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::{FileId, LocalId, PlaceId};

    #[test]
    fn allocates_in_order_and_indexes_by_id() {
        let mut arena = Arena::<LocalId, &'static str>::new();
        let first = arena.alloc("first").unwrap();
        let second = arena.alloc("second").unwrap();

        assert_eq!(first.index(), 0);
        assert_eq!(second.index(), 1);
        assert_eq!(arena[first], "first");
        assert_eq!(arena[second], "second");
        assert_eq!(arena.len(), 2);
        assert!(!arena.is_empty());
    }

    #[test]
    fn iterates_with_ids_in_allocation_order() {
        let mut arena = Arena::<PlaceId, u32>::new();
        arena.alloc(10).unwrap();
        arena.alloc(20).unwrap();
        arena.alloc(30).unwrap();

        let pairs: Vec<(usize, u32)> = arena
            .iter()
            .map(|(id, value)| (id.index(), *value))
            .collect();
        assert_eq!(pairs, vec![(0, 10), (1, 20), (2, 30)]);
    }

    #[test]
    fn supplied_counter_sets_the_index_base() {
        let counter = IdCounter::<FileId>::with_start(7);
        let mut arena = Arena::<FileId, &'static str>::with_counter(counter);
        let id = arena.alloc("seventh").unwrap();

        assert_eq!(id, FileId::from_u32(7));
        assert_eq!(arena[id], "seventh");
        assert!(arena.get(FileId::from_u32(0)).is_none());
    }

    #[test]
    fn overflow_is_reported_without_storing() {
        let counter = IdCounter::<FileId>::with_start(u64::from(u32::MAX));
        let mut arena = Arena::<FileId, u8>::with_counter(counter);

        assert!(arena.alloc(1).is_ok());
        assert!(arena.alloc(2).is_err());
        assert_eq!(arena.len(), 1);
    }

    #[test]
    fn mutation_preserves_indexing() {
        let mut arena = Arena::<LocalId, u8>::new();
        let id = arena.alloc(1).unwrap();
        *arena.get_mut(id).unwrap() = 9;
        arena[id] = 11;
        assert_eq!(arena[id], 11);
    }
}
