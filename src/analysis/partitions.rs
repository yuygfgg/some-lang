//! Finite observation partitions for abstract states.
//!
//! A partition key is a vector of observation labels. There are two canonical
//! forms:
//!
//! - [`PartitionKey::new`] builds the historical sorted, duplicate-free set.
//!   This form is still used by contexts with no fixed observation positions
//!   and by tests that name arbitrary observation combinations.
//! - [`PartitionKey::positional`] builds a vector whose index is the fixed
//!   observation position. Variant and implementation carriers use this form,
//!   so the label at position `i` always describes the same prepared carrier.
//!
//! Preparation fixes the number and order of positions. Missing positions are
//! read as [`ObservationLabel::Inactive`] by [`PartitionKey::label_at`], which
//! lets an old empty key participate conservatively in a switch without
//! enumerating every possible lattice point.
//!
//! The canonical label order inside a set is the derived
//! [`ObservationLabel`] order, which is the declaration order below followed by
//! payload order:
//!
//! 1. `Inactive`
//! 2. `Tag`
//! 3. `Closure`
//! 4. `FrameState`

use std::fmt;
use std::sync::Arc;

use crate::ids::{BodyId, FrameStateId, VariantId};

/// One finite observation coordinate.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum ObservationLabel {
    /// The carrier is in an inactive state.
    Inactive,
    /// An enum tag or variant alternative.
    Tag(VariantId),
    /// Code of a single function value. Generic bindings remain in the implementation facts.
    Closure(BodyId),
    /// A generator frame state.
    FrameState(FrameStateId),
}

impl fmt::Display for ObservationLabel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ObservationLabel::Inactive => f.write_str("Inactive"),
            ObservationLabel::Tag(variant) => write!(f, "Tag({variant})"),
            ObservationLabel::Closure(body) => {
                write!(f, "Closure({body})")
            }
            ObservationLabel::FrameState(state) => write!(f, "FrameState({state})"),
        }
    }
}

/// A deterministic key for one reached observation combination.
#[derive(Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct PartitionKey {
    // Most transfers keep every label intact. A branch changes only its
    // guard mask, so all of its program points can share the same labels.
    labels: Arc<[ObservationLabel]>,
    // Local branch outcomes. A call keeps these in the suspended caller.
    pub(super) guards: crate::mir::symbolic::GuardMask,
}

impl PartitionKey {
    /// Build a key, sorting and deduplicating its labels.
    pub fn new(mut labels: Vec<ObservationLabel>) -> Self {
        labels.sort_unstable();
        labels.dedup();
        Self::positional(labels)
    }

    /// Build a positional key without sorting or deduplicating.
    ///
    /// Index `i` is the fixed observation position `i`. Callers must use this
    /// constructor for prepared variant/implementation carriers; using
    /// [`PartitionKey::new`] would lose the position association.
    pub fn positional(labels: Vec<ObservationLabel>) -> Self {
        Self {
            labels: labels.into(),
            guards: 0,
        }
    }

    /// Build a positional key from any label iterator.
    pub fn from_positional<I>(labels: I) -> Self
    where
        I: IntoIterator<Item = ObservationLabel>,
    {
        Self::positional(labels.into_iter().collect())
    }

    /// The empty key, used by contexts with no observation coordinates.
    pub fn empty() -> Self {
        Self::new(Vec::new())
    }

    /// Borrow the canonical label slice.
    pub fn labels(&self) -> &[ObservationLabel] {
        &self.labels
    }

    /// Number of labels.
    pub fn len(&self) -> usize {
        self.labels.len()
    }

    /// True when the key has no labels.
    pub fn is_empty(&self) -> bool {
        self.labels.is_empty()
    }

    /// True when `label` is present.
    ///
    /// Positional keys are deliberately unsorted, so this cannot rely on a
    /// binary search even though the set-form constructor sorts its labels.
    pub fn contains(&self, label: ObservationLabel) -> bool {
        self.labels.contains(&label)
    }

    /// The label at one fixed position, or `Inactive` when the position is
    /// absent.
    ///
    /// An empty key and a key with a short vector therefore behave as unknown
    /// carriers; they never claim a specific variant.
    pub fn label_at(&self, position: usize) -> ObservationLabel {
        self.labels
            .get(position)
            .copied()
            .unwrap_or(ObservationLabel::Inactive)
    }

    /// Forget a consumed enum value. Frame states have their own transfer rules.
    pub(super) fn clear_tag(&mut self, position: usize) {
        if matches!(self.label_at(position), ObservationLabel::Tag(_)) {
            Arc::make_mut(&mut self.labels)[position] = ObservationLabel::Inactive;
        }
    }

    /// A consumed value has no remaining enum or frame observation.
    pub(super) fn clear_label(&mut self, position: usize) {
        if self.label_at(position) != ObservationLabel::Inactive {
            Arc::make_mut(&mut self.labels)[position] = ObservationLabel::Inactive;
        }
    }

    /// Return a copy with `label` installed at `position`.
    ///
    /// Short keys are padded with `Inactive`; the result is positional and is
    /// never sorted. Existing labels stay at their original indices.
    pub fn with_label_at(&self, position: usize, label: ObservationLabel) -> Self {
        if self.labels.get(position) == Some(&label) {
            return self.clone();
        }
        let mut labels = self.labels.to_vec();
        if labels.len() <= position {
            labels.resize(position.saturating_add(1), ObservationLabel::Inactive);
        }
        labels[position] = label;
        Self {
            labels: labels.into(),
            guards: self.guards,
        }
    }

    /// Return a positional key of exactly `width` labels, padding missing
    /// positions with `Inactive`.
    ///
    /// A key that already has a different explicit width is treated as unknown:
    /// all positions become `Inactive`. This keeps a key that crossed a
    /// different prepared context from claiming a variant for the current one.
    pub fn padded_for_width(&self, width: usize) -> Self {
        if self.labels.len() == width {
            return self.clone();
        }
        Self {
            labels: vec![ObservationLabel::Inactive; width].into(),
            guards: self.guards,
        }
    }
}

impl fmt::Display for PartitionKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("[")?;
        for (position, label) in self.labels.iter().enumerate() {
            if position > 0 {
                f.write_str(",")?;
            }
            write!(f, "{label}")?;
        }
        f.write_str("]")?;
        if self.guards != 0 {
            write!(f, "@{:02x}", self.guards)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn branch_labels_change_only_on_the_taken_path() {
        let tag = ObservationLabel::Tag(VariantId::from_u32(3));
        let frame = ObservationLabel::FrameState(FrameStateId::from_u32(1));
        let entry = PartitionKey::positional(vec![tag, frame]);
        let mut branch = entry.clone();
        branch.clear_tag(1);
        assert_eq!(branch, entry);
        branch.clear_tag(0);
        branch.clear_label(1);
        branch.clear_label(2);
        assert_eq!(branch.labels(), &[ObservationLabel::Inactive; 2]);
        assert_eq!(entry.labels(), &[tag, frame]);
    }

    #[test]
    fn keys_normalize_label_order_and_duplicates() {
        let a = PartitionKey::new(vec![
            ObservationLabel::Tag(VariantId::from_u32(2)),
            ObservationLabel::Inactive,
            ObservationLabel::Tag(VariantId::from_u32(1)),
            ObservationLabel::Inactive,
        ]);
        let b = PartitionKey::new(vec![
            ObservationLabel::Inactive,
            ObservationLabel::Tag(VariantId::from_u32(1)),
            ObservationLabel::Tag(VariantId::from_u32(2)),
        ]);
        assert_eq!(a, b);
        assert_eq!(
            a.labels(),
            &[
                ObservationLabel::Inactive,
                ObservationLabel::Tag(VariantId::from_u32(1)),
                ObservationLabel::Tag(VariantId::from_u32(2)),
            ]
        );
    }
}
