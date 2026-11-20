//! Deterministic execution trace events.
//!
//! Events name concrete identities and never host pointers. Ordered sets are
//! emitted as sorted vectors so dumps are stable across runs.

use std::collections::{BTreeMap, BTreeSet};

use crate::ids::{AllocationId, CellId, DomainInstanceId, GroupInstanceId, LoanInstanceId, TypeId};
use crate::mir::CleanupReason;
use crate::types::RefMode;

use super::error::AbortReasonKind;

/// An identity for a trace position. It equals the number of events emitted.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TraceId(u64);

impl TraceId {
    /// Construct a trace identity from a raw event count.
    pub const fn from_u64(raw: u64) -> Self {
        Self(raw)
    }

    /// The raw event count.
    pub const fn raw(self) -> u64 {
        self.0
    }
}

impl std::fmt::Display for TraceId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "TraceId({})", self.0)
    }
}

/// A compact event category used for deterministic counts.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TraceEventKind {
    /// A shared slot changed controller.
    PackageHandoff,
    /// A storage allocation was created.
    Allocation,
    /// A cell's storage lifetime began.
    StorageLive,
    /// A cell's storage lifetime ended.
    StorageDead,
    /// A cell was read.
    CellRead,
    /// A cell was written.
    CellWrite,
    /// A loan was created.
    BorrowCreated,
    /// A loan ended.
    BorrowEnded,
    /// A value moved between cells.
    Move,
    /// Inline content relocated.
    Relocation,
    /// An owned array backing allocation was created.
    ArrayAllocation,
    /// An owned array grew into a fresh backing allocation.
    ArrayGrowth,
    /// An owned array element was removed.
    ArrayRemoval,
    /// An owned array was cleared in place.
    ArrayClear,
    /// A row group's member authority was transferred.
    GroupTransferred,
    /// A row-membership index table was allocated.
    IndexTableAllocated,
    /// A row-membership index table was released.
    IndexTableReleased,
    /// A row-layout conversion was attempted.
    RowLayoutConverted,
    /// An exclusive element loan was projected from a row view.
    ElementBorrowed,
    /// A write through an element loan reached its source matrix cell.
    SourceCellWritten,
    /// A function or closure activation was entered.
    Call,
    /// A cleanup step ran.
    Cleanup,
    /// A generator suspended.
    Suspension,
    /// A child loan ended and restored its parent.
    Restoration,
    /// A source abort occurred.
    Abort,
}

/// One deterministic runtime trace event.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TraceEvent {
    /// The ordered claim and publish events identify which publication a claim acquired.
    PackageHandoff { payload: CellId, task: crate::ids::ActivationId, claimed: bool },
    /// A new allocation was created.
    Allocation {
        /// The new allocation.
        allocation: AllocationId,
        /// The first cell in the allocation.
        cell: CellId,
        /// The declared type of the first cell.
        ty: TypeId,
    },
    /// A cell became storage-live.
    StorageLive {
        /// The live cell.
        cell: CellId,
    },
    /// A cell's storage lifetime ended.
    StorageDead {
        /// The dead cell.
        cell: CellId,
    },
    /// A cell was read.
    CellRead {
        /// The read cell.
        cell: CellId,
    },
    /// A cell was written.
    CellWrite {
        /// The written cell.
        cell: CellId,
    },
    /// A loan was created.
    BorrowCreated {
        /// The new loan.
        loan: LoanInstanceId,
        /// Shared or exclusive.
        mode: RefMode,
        /// Sorted target footprint.
        cells: Vec<CellId>,
        /// Sorted parent loans.
        parents: Vec<LoanInstanceId>,
    },
    /// A loan ended.
    BorrowEnded {
        /// The ended loan.
        loan: LoanInstanceId,
    },
    /// A value moved from one cell to another.
    Move {
        /// Source cell.
        from: CellId,
        /// Destination cell.
        to: CellId,
        /// Sorted relocated inline cells.
        cells: Vec<CellId>,
    },
    /// Inline content was relocated.
    Relocation {
        /// Sorted relocated cells.
        cells: Vec<CellId>,
    },
    /// An owned array backing allocation was created.
    ///
    /// Arrays are table-less: they use an explicit ordered element list and
    /// never allocate an index table.
    ArrayAllocation {
        /// The backing allocation.
        allocation: AllocationId,
        /// The handle cell that owns the backing allocation.
        handle: CellId,
        /// The current length.
        length: u64,
        /// The usable capacity (equal to length in this implementation).
        capacity: u64,
    },
    /// An owned array grew into a fresh backing allocation.
    ArrayGrowth {
        /// The released backing allocation.
        from: AllocationId,
        /// The new backing allocation.
        to: AllocationId,
        /// The length before growth.
        old_length: u64,
        /// The length after growth.
        new_length: u64,
    },
    /// One element was removed and the following elements shifted left.
    ArrayRemoval {
        /// The backing allocation retained by the array.
        allocation: AllocationId,
        /// The removed index.
        index: u64,
        /// The length after removal.
        length: u64,
    },
    /// Every element was destroyed while the backing allocation was retained.
    ArrayClear {
        /// The retained backing allocation.
        allocation: AllocationId,
        /// The length before clearing.
        length_before: u64,
    },
    /// A row group's member authority was transferred.
    GroupTransferred {
        /// The source matrix domain.
        source: DomainInstanceId,
        /// The receiving group identity.
        group: GroupInstanceId,
        /// The number of rows held by the receiving group.
        rows: u64,
    },
    /// A row-membership index table was allocated.
    IndexTableAllocated {
        /// The table allocation.
        allocation: AllocationId,
        /// The owning row group.
        group: GroupInstanceId,
        /// The initial row count.
        rows: u64,
    },
    /// A row-membership index table was released.
    IndexTableReleased {
        /// The released table allocation.
        allocation: AllocationId,
        /// The former owning row group.
        group: GroupInstanceId,
    },
    /// One row-layout conversion attempt completed.
    RowLayoutConverted {
        /// The row group that was converted.
        group: GroupInstanceId,
        /// True when the stride descriptor was installed.
        accepted: bool,
        /// The original index table, when the view had one.
        table: Option<AllocationId>,
        /// The table released by a successful conversion.
        released: Option<AllocationId>,
    },
    /// One exclusive element projection was created from a row view.
    ElementBorrowed {
        /// The new child loan.
        loan: LoanInstanceId,
        /// The exact source matrix cell.
        cell: CellId,
        /// The source matrix domain.
        source: DomainInstanceId,
        /// The logical view row.
        row: u64,
        /// The logical view column.
        column: u64,
        /// The concrete source row selected by the view layout.
        source_row: u64,
        /// The static borrow origin of the projection.
        origin: crate::ids::LoanOriginId,
    },
    /// A write through an element loan reached its source matrix cell.
    SourceCellWritten {
        /// The written source matrix cell.
        cell: CellId,
        /// The source matrix domain.
        source: DomainInstanceId,
        /// The static domain creation origin.
        source_origin: crate::ids::DomainOriginId,
        /// The logical view row.
        row: u64,
        /// The logical view column.
        column: u64,
        /// The concrete source row selected by the view layout.
        source_row: u64,
        /// The static borrow origin of the projection that authorized the write.
        origin: crate::ids::LoanOriginId,
    },
    /// One function or closure activation was entered.
    Call {
        /// The caller activation.
        caller: crate::ids::ActivationId,
        /// The entered body.
        callee: crate::ids::BodyId,
    },
    /// One cleanup step destroyed a value.
    Cleanup {
        /// The destroyed cell.
        cell: CellId,
        /// Why cleanup ran.
        reason: CleanupReason,
    },
    /// A generator suspended.
    Suspension {
        /// The suspended activation.
        activation: crate::ids::ActivationId,
        /// The generator body that suspended.
        body: crate::ids::BodyId,
    },
    /// A child loan ended and restored its parent.
    Restoration {
        /// The restored parent loan.
        parent: LoanInstanceId,
    },
    /// The source aborted.
    Abort {
        /// The abort category.
        kind: AbortReasonKind,
    },
}

impl TraceEvent {
    /// The event kind.
    pub const fn kind(&self) -> TraceEventKind {
        match self {
            TraceEvent::Allocation { .. } => TraceEventKind::Allocation,
            TraceEvent::StorageLive { .. } => TraceEventKind::StorageLive,
            TraceEvent::StorageDead { .. } => TraceEventKind::StorageDead,
            TraceEvent::CellRead { .. } => TraceEventKind::CellRead,
            TraceEvent::CellWrite { .. } => TraceEventKind::CellWrite,
            TraceEvent::BorrowCreated { .. } => TraceEventKind::BorrowCreated,
            TraceEvent::BorrowEnded { .. } => TraceEventKind::BorrowEnded,
            TraceEvent::Move { .. } => TraceEventKind::Move,
            TraceEvent::Relocation { .. } => TraceEventKind::Relocation,
            TraceEvent::ArrayAllocation { .. } => TraceEventKind::ArrayAllocation,
            TraceEvent::ArrayGrowth { .. } => TraceEventKind::ArrayGrowth,
            TraceEvent::ArrayRemoval { .. } => TraceEventKind::ArrayRemoval,
            TraceEvent::ArrayClear { .. } => TraceEventKind::ArrayClear,
            TraceEvent::GroupTransferred { .. } => TraceEventKind::GroupTransferred,
            TraceEvent::IndexTableAllocated { .. } => TraceEventKind::IndexTableAllocated,
            TraceEvent::IndexTableReleased { .. } => TraceEventKind::IndexTableReleased,
            TraceEvent::RowLayoutConverted { .. } => TraceEventKind::RowLayoutConverted,
            TraceEvent::ElementBorrowed { .. } => TraceEventKind::ElementBorrowed,
            TraceEvent::SourceCellWritten { .. } => TraceEventKind::SourceCellWritten,
            TraceEvent::Call { .. } => TraceEventKind::Call,
            TraceEvent::Cleanup { .. } => TraceEventKind::Cleanup,
            TraceEvent::Suspension { .. } => TraceEventKind::Suspension,
            TraceEvent::Restoration { .. } => TraceEventKind::Restoration,
            TraceEvent::Abort { .. } => TraceEventKind::Abort,
            TraceEvent::PackageHandoff { .. } => TraceEventKind::PackageHandoff,
        }
    }
}

/// Ordered trace storage with per-kind counts.
#[derive(Debug, Clone, Default)]
pub struct TraceSink {
    disabled: bool,
    events: Vec<TraceEvent>,
    counts: BTreeMap<TraceEventKind, u64>,
}

impl TraceSink {
    /// Create an empty trace.
    pub fn new() -> Self {
        Self {
            disabled: false,
            events: Vec::new(),
            counts: BTreeMap::new(),
        }
    }

    pub(crate) fn disabled() -> Self {
        Self {
            disabled: true,
            ..Self::new()
        }
    }

    pub(crate) fn is_enabled(&self) -> bool {
        !self.disabled
    }

    /// Append one event.
    pub fn push(&mut self, event: TraceEvent) {
        if self.disabled {
            return;
        }
        *self.counts.entry(event.kind()).or_insert(0) += 1;
        self.events.push(event);
    }

    /// The current trace identity (the number of events so far).
    pub fn id(&self) -> TraceId {
        TraceId::from_u64(self.events.len() as u64)
    }

    /// All events in emission order.
    pub fn events(&self) -> &[TraceEvent] {
        &self.events
    }

    /// Per-kind counts.
    pub fn counts(&self) -> &BTreeMap<TraceEventKind, u64> {
        &self.counts
    }

    /// The count for one event kind.
    pub fn count(&self, kind: TraceEventKind) -> u64 {
        self.counts.get(&kind).copied().unwrap_or(0)
    }

    /// Number of stored events.
    pub fn len(&self) -> usize {
        self.events.len()
    }

    /// True when the trace is empty.
    pub fn is_empty(&self) -> bool {
        self.events.is_empty()
    }

    /// Sorted vector form for deterministic diagnostics and tests.
    pub fn cells_of(set: &BTreeSet<CellId>) -> Vec<CellId> {
        set.iter().copied().collect()
    }
}
