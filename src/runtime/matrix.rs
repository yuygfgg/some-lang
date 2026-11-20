//! Concrete matrix storage and row-view descriptors.
//!
//! A matrix owns one dense row-major backing allocation. Row views never copy
//! matrix elements: they carry the source domain identity, the held group
//! identity, dimensions, and either an index table or a validated stride.
//! Empty rows still have member identity even though they own no element cells.

use std::sync::Arc;

use crate::ids::{AllocationId, CellId, DomainInstanceId, GroupInstanceId, LoanInstanceId, TypeId};

use super::value::ValueOccurrenceId;

/// Maximum entries in a materialized row-membership table (8 MiB of indices).
pub const MAX_INDEX_TABLE_ROWS: usize = 1 << 20;

/// One dense row-major matrix value.
///
/// The handle cell owns the matrix value. Moving the handle preserves the
/// backing allocation and every element cell. `elements` is in row-major order
/// and always has `rows * columns` entries.
#[derive(Debug)]
pub struct MatrixValue {
    /// The concrete source domain bound to this matrix instance.
    pub source: DomainInstanceId,
    /// The dense row-major backing allocation.
    pub allocation: AllocationId,
    /// The number of rows.
    pub rows: u64,
    /// The number of columns.
    pub columns: u64,
    /// Element cells in row-major order.
    pub elements: Vec<CellId>,
    /// The declared element type.
    pub element_ty: TypeId,
}

impl MatrixValue {
    /// The number of dense elements.
    pub fn element_count(&self) -> usize {
        self.elements.len()
    }
}

/// One row-layout representation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RowLayoutValue {
    /// Ordered membership retained in a temporary index table.
    IndexTable {
        /// The table allocation. It contains no element cells.
        table: AllocationId,
        /// Source row indices in view order.
        indices: Vec<u64>,
    },
    /// Compact positive-stride membership.
    Stride {
        /// The first source row.
        first: u64,
        /// The number of rows.
        count: u64,
        /// The positive stride between consecutive rows.
        step: u64,
    },
}

impl RowLayoutValue {
    /// The number of rows represented by this layout.
    pub fn count(&self) -> u64 {
        match self {
            RowLayoutValue::IndexTable { indices, .. } => indices.len() as u64,
            RowLayoutValue::Stride { count, .. } => *count,
        }
    }

    /// True when this descriptor uses an index table.
    pub const fn is_index_table(&self) -> bool {
        matches!(self, RowLayoutValue::IndexTable { .. })
    }

    /// The table allocation when this is an index-table layout.
    pub const fn table(&self) -> Option<AllocationId> {
        match self {
            RowLayoutValue::IndexTable { table, .. } => Some(*table),
            RowLayoutValue::Stride { .. } => None,
        }
    }

    /// The ordered source rows represented by this layout.
    ///
    /// A stride descriptor can only be constructed after validation, so the
    /// checked arithmetic here should not fail for a live value. Returning a
    /// structured error rather than panicking keeps malformed test descriptors
    /// observable.
    pub fn indices(&self) -> Result<Vec<u64>, LayoutError> {
        match self {
            RowLayoutValue::IndexTable { indices, .. } => Ok(indices.clone()),
            RowLayoutValue::Stride { first, count, step } => {
                if *step == 0 {
                    return Err(LayoutError::NonPositiveStep);
                }
                let capacity = usize::try_from(*count).map_err(|_| LayoutError::Overflow)?;
                if capacity > MAX_INDEX_TABLE_ROWS {
                    return Err(LayoutError::Overflow);
                }
                let mut indices = Vec::new();
                indices
                    .try_reserve_exact(capacity)
                    .map_err(|_| LayoutError::Overflow)?;
                for index in 0..*count {
                    let offset = index.checked_mul(*step).ok_or(LayoutError::Overflow)?;
                    let row = first.checked_add(offset).ok_or(LayoutError::Overflow)?;
                    indices.push(row);
                }
                Ok(indices)
            }
        }
    }
}

/// A structured row-layout validation failure.
///
/// The prelude `LayoutError` enum has three source-visible variants. The
/// concrete runtime keeps a finer-grained error so tests and diagnostics can
/// distinguish overflow from duplicate membership without changing the source
/// type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LayoutError {
    /// The candidate belongs to a different source instance.
    SourceMismatch,
    /// The candidate stride is zero.
    NonPositiveStep,
    /// Checked index arithmetic overflowed.
    Overflow,
    /// A candidate index is outside the source row domain.
    OutOfBounds,
    /// The candidate names one source row more than once.
    DuplicateMember,
    /// The candidate omits a held member.
    IncompleteCoverage,
    /// The candidate covers the held members in a different order.
    OutOfOrder,
    /// The candidate does not match the held descriptor.
    LayoutMismatch,
}

impl LayoutError {
    /// A stable short description.
    pub const fn message(self) -> &'static str {
        match self {
            LayoutError::SourceMismatch => "row layout source mismatch",
            LayoutError::NonPositiveStep => "row layout step must be positive",
            LayoutError::Overflow => "row layout index arithmetic overflowed",
            LayoutError::OutOfBounds => "row layout index is outside the source domain",
            LayoutError::DuplicateMember => "row layout contains a duplicate row",
            LayoutError::IncompleteCoverage => "row layout omits held row members",
            LayoutError::OutOfOrder => "row layout does not preserve held row order",
            LayoutError::LayoutMismatch => "row layout does not match held membership",
        }
    }

    /// The source-visible prelude variant category.
    pub const fn prelude_category(self) -> LayoutErrorCategory {
        match self {
            LayoutError::SourceMismatch => LayoutErrorCategory::SourceMismatch,
            LayoutError::IncompleteCoverage => LayoutErrorCategory::IncompleteCoverage,
            _ => LayoutErrorCategory::LayoutMismatch,
        }
    }
}

impl std::fmt::Display for LayoutError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.message())
    }
}

/// The source-visible `LayoutError` variant categories.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LayoutErrorCategory {
    /// Wrong source identity.
    SourceMismatch,
    /// A structural layout problem.
    LayoutMismatch,
    /// Missing held membership.
    IncompleteCoverage,
}

/// A dependency record kept alive while any row view needs the source.
///
/// Splitting and appending views clone the host-side `Arc`, not the runtime
/// value. The final owner releases the underlying source loans.
#[derive(Debug)]
pub struct MatrixDependency {
    /// The call that transferred the source reference into the view.
    pub site: (crate::ids::BodyId, crate::ids::ProgramPoint),
    /// The concrete reference occurrence that holds the source loans.
    pub holder: ValueOccurrenceId,
    /// The source loans retained by the view group.
    pub loans: Vec<LoanInstanceId>,
}

/// One concrete row view.
#[derive(Debug)]
pub struct RowViewValue {
    /// The source matrix domain instance.
    pub source: DomainInstanceId,
    /// The held permission-group identity.
    pub permission: GroupInstanceId,
    /// The full source row count, retained even for empty groups.
    pub source_rows: u64,
    /// The contiguous column count.
    pub columns: u64,
    /// The declared element type.
    pub element_ty: TypeId,
    /// The current descriptor representation.
    pub layout: RowLayoutValue,
    /// Source dependencies shared with other views of the same source.
    pub dependencies: Vec<Arc<MatrixDependency>>,
}

impl RowViewValue {
    /// The number of rows held by this view.
    pub fn rows(&self) -> u64 {
        self.layout.count()
    }

    /// True when this view holds no row members.
    pub fn is_empty(&self) -> bool {
        self.rows() == 0
    }

    /// The ordered source rows held by this view.
    pub fn indices(&self) -> Result<Vec<u64>, LayoutError> {
        self.layout.indices()
    }
}

/// Validate a candidate positive-stride descriptor against held membership.
///
/// Validation is pure so it can run before any representation change. The
/// result is the ordered candidate row list on success.
pub fn validate_stride(
    source_rows: u64,
    held: &[u64],
    first: u64,
    count: u64,
    step: u64,
) -> Result<Vec<u64>, LayoutError> {
    if step == 0 {
        return Err(LayoutError::NonPositiveStep);
    }
    if count > 0 {
        let last_offset = (count - 1).checked_mul(step).ok_or(LayoutError::Overflow)?;
        let last = first
            .checked_add(last_offset)
            .ok_or(LayoutError::Overflow)?;
        if last >= source_rows {
            return Err(LayoutError::OutOfBounds);
        }
    }
    let count_usize = usize::try_from(count).map_err(|_| LayoutError::Overflow)?;
    if count_usize != held.len() {
        return Err(if count_usize < held.len() {
            LayoutError::IncompleteCoverage
        } else {
            LayoutError::LayoutMismatch
        });
    }
    let mut candidate = Vec::new();
    candidate
        .try_reserve_exact(count_usize)
        .map_err(|_| LayoutError::Overflow)?;
    for index in 0..count {
        let offset = index.checked_mul(step).ok_or(LayoutError::Overflow)?;
        let row = first.checked_add(offset).ok_or(LayoutError::Overflow)?;
        if row >= source_rows {
            return Err(LayoutError::OutOfBounds);
        }
        candidate.push(row);
    }
    if candidate == held {
        return Ok(candidate);
    }
    let candidate_set: std::collections::BTreeSet<u64> = candidate.iter().copied().collect();
    let held_set: std::collections::BTreeSet<u64> = held.iter().copied().collect();
    if candidate_set == held_set {
        Err(LayoutError::OutOfOrder)
    } else if candidate_set.len() < held_set.len() {
        Err(LayoutError::IncompleteCoverage)
    } else {
        Err(LayoutError::LayoutMismatch)
    }
}

/// A structured recombination membership failure.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RecombinationError {
    /// One group names a row outside the source domain.
    OutOfDomain(u64),
    /// Both groups name the same source row.
    DuplicateRow(u64),
    /// The groups do not cover every source row.
    IncompleteCoverage {
        /// The number of distinct rows covered.
        covered: u64,
        /// The full source row count.
        source_rows: u64,
    },
}

/// Merge two separated row groups into full source order.
///
/// Separation alone is insufficient: the merged membership must cover exactly
/// `0..source_rows` with no duplicates.
pub fn recombine_membership(
    source_rows: u64,
    left: &[u64],
    right: &[u64],
) -> Result<Vec<u64>, RecombinationError> {
    let mut rows = std::collections::BTreeSet::new();
    for row in left.iter().chain(right.iter()) {
        if *row >= source_rows {
            return Err(RecombinationError::OutOfDomain(*row));
        }
        if !rows.insert(*row) {
            return Err(RecombinationError::DuplicateRow(*row));
        }
    }
    if rows.len() as u64 != source_rows {
        return Err(RecombinationError::IncompleteCoverage {
            covered: rows.len() as u64,
            source_rows,
        });
    }
    Ok(rows.into_iter().collect())
}
