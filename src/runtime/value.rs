//! Runtime values, aggregate shapes, owner handles, and references.
//!
//! `RuntimeValue` is affine: it intentionally does not implement `Clone`.
//! Diagnostic and test snapshots use the separate [`ObservedValue`] type, which
//! can be cloned and compared but can never be installed back into storage.

use std::collections::BTreeSet;

use crate::ids::{
    ActivationId, AllocationId, BodyId, CellId, CleanupSetId, DomainInstanceId, FieldId,
    FrameStateId, GroupInstanceId, Idx, LoanInstanceId, ScopeId, TaskGroupId, TypeDefId, TypeId,
    VariantId,
};

use super::matrix::{LayoutError, MatrixValue, RowLayoutValue, RowViewValue};
use crate::types::{FloatType, IntType};

use super::numeric::{FloatValue, IntegerValue, NumericValue};

/// A non-reused identity for one live value occurrence.
///
/// A reference value is one occurrence. Copying a shared reference creates a
/// fresh occurrence and adds it as a holder; moving a reference transports the
/// occurrence unchanged.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ValueOccurrenceId(u64);

impl ValueOccurrenceId {
    /// Construct an occurrence identity from a raw counter value.
    pub const fn from_u64(raw: u64) -> Self {
        Self(raw)
    }

    /// The raw backing value.
    pub const fn raw(self) -> u64 {
        self.0
    }
}

impl Idx for ValueOccurrenceId {
    const KIND: &'static str = "ValueOccurrenceId";
    const MAX_RAW: u64 = u64::MAX;

    fn from_raw(raw: u64) -> Self {
        Self(raw)
    }

    fn raw(self) -> u64 {
        self.0
    }
}

impl std::fmt::Display for ValueOccurrenceId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "ValueOccurrenceId({})", self.0)
    }
}

/// One loan yielded outward by a generator and the exact occurrence that
/// carried it out of the frame.
///
/// Shared references can have several holders, so a surviving loan instance is
/// not by itself evidence that the yielded value is still live. The holder
/// distinguishes the yielded occurrence from copies left behind in the frame.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct OutwardLoan {
    /// The loan retained by the yielded occurrence.
    pub loan: LoanInstanceId,
    /// The yielded occurrence that holds the loan while it remains live.
    pub holder: ValueOccurrenceId,
}

/// The descriptor a runtime reference names.
///
/// A reference never stores a host reference. It names the target cell, its
/// allocation lifetime, and the ordered cell footprint established at borrow
/// time.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ReferenceTarget {
    /// The exact target cell.
    pub cell: CellId,
    /// The allocation whose lifetime the descriptor requires.
    pub allocation: AllocationId,
    /// Ordered inline footprint used for access and relocation checks.
    pub footprint: std::sync::Arc<BTreeSet<CellId>>,
}

impl ReferenceTarget {
    /// Construct a target descriptor.
    pub fn new(
        cell: CellId,
        allocation: AllocationId,
        footprint: impl Into<std::sync::Arc<BTreeSet<CellId>>>,
    ) -> Self {
        Self {
            cell,
            allocation,
            footprint: footprint.into(),
        }
    }
}

/// The complete source sequence a slice view belongs to.
///
/// A slot identifies a source even when it has no element cells.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SliceSource {
    /// The owner slot at the time the source was first sliced.
    pub slot: CellId,
    /// The complete source element cells in source order.
    pub cells: Vec<CellId>,
    /// This view's zero-based offset in `cells`.
    pub start: usize,
    /// Physical distance between samples, or the original lane count.
    pub stride: u64,
    /// Remaining columns of an interleaved lane set, including empty lanes.
    /// Ordinary and strided views each have one element per logical row.
    pub lanes: Option<u64>,
}

impl SliceSource {
    pub(crate) fn whole(slot: CellId, cells: &[CellId]) -> Self {
        Self {
            slot,
            cells: cells.to_vec(),
            start: 0,
            stride: 1,
            lanes: None,
        }
    }

    pub(crate) fn contiguous(&self) -> bool {
        self.stride == 1 && self.lanes.is_none()
    }

    /// Index in the original sequence. A partially consumed set of lanes
    /// still visits the remaining columns of each frame in physical order.
    fn position(&self, index: usize) -> Option<usize> {
        let columns = self.lanes.unwrap_or(1);
        let index = u64::try_from(index).ok()?;
        let row = index.checked_div(columns)?;
        let offset = row.checked_mul(self.stride)?.checked_add(index % columns)?;
        self.start.checked_add(usize::try_from(offset).ok()?)
    }

    /// An empty suffix starts just past the last physical sample. Advancing
    /// by another full stride could leave the allocation or overflow.
    pub(crate) fn boundary(&self, index: usize, length: usize) -> Option<usize> {
        match index.cmp(&length) {
            std::cmp::Ordering::Less => self.position(index),
            std::cmp::Ordering::Equal if length == 0 => Some(self.start),
            std::cmp::Ordering::Equal => self.position(length - 1)?.checked_add(1),
            std::cmp::Ordering::Greater => None,
        }
    }

    /// Check a concrete element list against its physical coordinates.
    pub(crate) fn matches(&self, cells: &[CellId]) -> bool {
        if self.contiguous() {
            return self
                .cells
                .get(self.start..)
                .is_some_and(|rest| rest.starts_with(cells));
        }
        self.stride > 0
            && self.start <= self.cells.len()
            && self.lanes.is_none_or(|count| count <= self.stride)
            && cells
                .iter()
                .enumerate()
                .all(|(i, cell)| self.position(i).and_then(|p| self.cells.get(p)) == Some(cell))
    }
}

/// One concrete reference value.
#[derive(Debug)]
pub struct ReferenceValue {
    /// The named target descriptor.
    pub target: ReferenceTarget,
    /// Shared or exclusive authority.
    pub mode: crate::types::RefMode,
    /// Loans that authorize this reference.
    pub loans: Vec<LoanInstanceId>,
    /// This specific value occurrence.
    pub holder: ValueOccurrenceId,
    /// For a sequence view, the exact element cells in index order.
    ///
    /// A reference to an ordinary place leaves this `None`. Sequence views
    /// always carry an explicit range so indexing does not have to reconstruct
    /// element boundaries from a mixed inline footprint.
    pub elements: Option<Vec<CellId>>,
    /// The complete source sequence and this view's offset in it.
    pub source: Option<SliceSource>,
    /// The sequence length when this is a sequence view.
    pub length: Option<u64>,
    /// The element type when this is a sequence view.
    pub element_ty: Option<TypeId>,
}

/// An owned growable array handle.
///
/// The handle names a separate backing allocation. Moving the handle does not
/// move the backing allocation or any element cell. Growth allocates a fresh
/// backing allocation, moves every element, then releases the old one.
#[derive(Debug)]
pub struct ArrayHandle {
    /// The separately allocated backing store.
    pub allocation: AllocationId,
    /// Explicit element cells in index order. `len == elements.len()`.
    pub elements: Vec<CellId>,
    /// The declared element type.
    pub element_ty: TypeId,
    /// Number of elements the backing can hold before relocation.
    pub capacity: u64,
}

impl ArrayHandle {
    /// The current sequence length.
    pub fn len(&self) -> usize {
        self.elements.len()
    }

    /// True when the array holds no elements.
    pub fn is_empty(&self) -> bool {
        self.elements.is_empty()
    }
}

/// A Box handle. Moving the handle preserves the payload allocation and cells.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoxHandle {
    /// The separately allocated payload allocation.
    pub allocation: AllocationId,
    /// The payload cell inside that allocation.
    pub payload: CellId,
    /// The declared payload type.
    pub payload_ty: TypeId,
}

/// The fixed component layout recorded inside one aggregate value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AggregateShape {
    /// Tuple components in declaration order.
    Tuple { element_types: Vec<TypeId> },
    /// Record fields in layout order.
    Record {
        definition: TypeDefId,
        fields: Vec<(FieldId, TypeId)>,
    },
    /// Inline array elements in index order.
    InlineArray { element: TypeId, length: u64 },
    /// One active variant and its payload types.
    Variant {
        variant: VariantId,
        payload_types: Vec<TypeId>,
    },
}

impl AggregateShape {
    /// Component types in component order.
    ///
    /// A malformed inline-array length that cannot be represented as a host
    /// length is reported as [`LayoutError::Overflow`]; the runtime never
    /// truncates it or fabricates a replacement type.
    pub fn component_types(&self) -> Result<Vec<TypeId>, LayoutError> {
        let count = match self {
            AggregateShape::Tuple { element_types } => element_types.len(),
            AggregateShape::Record { fields, .. } => fields.len(),
            AggregateShape::InlineArray { length, .. } => {
                usize::try_from(*length).map_err(|_| LayoutError::Overflow)?
            }
            AggregateShape::Variant { payload_types, .. } => payload_types.len(),
        };
        let mut component_types = Vec::new();
        component_types
            .try_reserve_exact(count)
            .map_err(|_| LayoutError::Overflow)?;
        match self {
            AggregateShape::Tuple { element_types } => {
                component_types.extend(element_types.iter().copied())
            }
            AggregateShape::Record { fields, .. } => {
                component_types.extend(fields.iter().map(|(_, ty)| *ty))
            }
            AggregateShape::InlineArray { element, .. } => {
                component_types.extend(std::iter::repeat_n(*element, count));
            }
            AggregateShape::Variant { payload_types, .. } => {
                component_types.extend(payload_types.iter().copied())
            }
        }
        Ok(component_types)
    }

    /// Find the component index for a record field.
    pub fn record_field_index(&self, field: FieldId) -> Option<usize> {
        match self {
            AggregateShape::Record { fields, .. } => {
                fields.iter().position(|(candidate, _)| *candidate == field)
            }
            _ => None,
        }
    }

    /// The active variant identity, when this is a variant shape.
    pub const fn variant(&self) -> Option<VariantId> {
        match self {
            AggregateShape::Variant { variant, .. } => Some(*variant),
            _ => None,
        }
    }
}

/// One concrete aggregate or variant value. Components are explicit cells.
#[derive(Debug)]
pub struct AggregateValue {
    /// The component layout.
    pub shape: AggregateShape,
    /// Component cell handles in layout order.
    pub components: Vec<CellId>,
}

/// The affine runtime value stored in a present cell.
#[derive(Debug)]
pub enum RuntimeValue {
    /// Opaque pointer bits, meaningful only in this execution's C host.
    ForeignHandle(u64),
    Atomic(super::sync::AtomicCell),
    Shared(std::sync::Arc<super::sync::SharedGroup>),
    Claim(std::sync::Arc<super::sync::SharedGroup>),
    /// The unique join obligation for a child execution.
    Task(ActivationId),
    /// The unique obligation to wait for the remaining children.
    TaskGroup(TaskGroupId),
    /// An integer with canonical bits.
    Integer(IntegerValue),
    /// A floating value with raw IEEE bits.
    Float(FloatValue),
    /// A Boolean.
    Bool(bool),
    /// The unit value.
    Unit,
    /// An aggregate whose components are separate cells.
    Aggregate(AggregateValue),
    /// A Box owner handle.
    Box(BoxHandle),
    /// An owned growable array handle.
    Array(ArrayHandle),
    /// One dense row-major matrix owner handle.
    Matrix(MatrixValue),
    /// One row-view permission descriptor.
    RowView(RowViewValue),
    /// A closure environment owner with its captured field cells.
    ///
    /// The fields are explicit component cells in capture order. The body is
    /// the closure body that projects those fields through its hidden
    /// environment parameter.
    Closure {
        /// Concrete generic bindings retained by this instance.
        bindings: crate::types::TypeSubstitution,
        /// The closure body that owns this environment.
        body: BodyId,
        /// Capture field cells in explicit-then-implicit order.
        fields: Vec<CellId>,
    },
    /// A concrete reference descriptor.
    Reference(ReferenceValue),
    /// One generator frame instance.
    ///
    /// Frame locals live in a dedicated allocation and persist across resumes.
    /// Moving the frame value preserves those cells; it never rebases stored
    /// references. `outward_loans` records loans created by the most recent
    /// yielded value while that value is held outside the frame.
    GeneratorFrame {
        /// Concrete generic bindings retained by this instance.
        bindings: crate::types::TypeSubstitution,
        /// The generator body that owns this frame.
        body: BodyId,
        /// The current prepared frame state.
        state: FrameStateId,
        /// Frame-local cells indexed by `LocalId`.
        locals: Vec<CellId>,
        /// True once completion cleanup has run and the completed state is set.
        completed: bool,
        /// Lexical scopes active at the saved state.
        active_scopes: Vec<ScopeId>,
        /// The cleanup set saved with the state.
        cleanup_set: CleanupSetId,
        /// Loans held by values yielded out of this frame and not yet ended.
        outward_loans: Vec<OutwardLoan>,
        /// The allocation that owns every frame-local cell.
        allocation: AllocationId,
    },
    /// Immutable program bytes.
    Bytes(Vec<u8>),
}

impl RuntimeValue {
    /// The numeric value when this is an integer or float.
    pub const fn numeric(&self) -> Option<NumericValue> {
        match self {
            RuntimeValue::Integer(value) => Some(NumericValue::Integer(*value)),
            RuntimeValue::Float(value) => Some(NumericValue::Float(*value)),
            _ => None,
        }
    }

    /// The integer type when this is an integer.
    pub const fn integer_type(&self) -> Option<IntType> {
        match self {
            RuntimeValue::Integer(value) => Some(value.ty()),
            _ => None,
        }
    }

    /// The floating type when this is a float.
    pub const fn float_type(&self) -> Option<FloatType> {
        match self {
            RuntimeValue::Float(value) => Some(value.ty()),
            _ => None,
        }
    }
}

/// A cloneable, execution-inert snapshot of one runtime value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObservedValue {
    ForeignHandle(u64),
    Atomic(super::sync::Scalar),
    Shared(CellId),
    Claim(CellId),
    /// A child execution whose result can be joined.
    Task(ActivationId),
    TaskGroup(TaskGroupId),
    /// A vacant component or cell.
    Vacant,
    /// An integer snapshot.
    Integer {
        /// The concrete integer type.
        ty: IntType,
        /// Canonical bits.
        bits: u64,
    },
    /// A floating snapshot.
    Float {
        /// The concrete floating type.
        ty: FloatType,
        /// Raw IEEE bits.
        bits: u64,
    },
    /// A Boolean snapshot.
    Bool(bool),
    /// The unit snapshot.
    Unit,
    /// An aggregate snapshot with recursively observed components.
    Aggregate {
        /// The aggregate shape.
        shape: AggregateShape,
        /// Observed components in layout order.
        components: Vec<ObservedValue>,
    },
    /// A Box handle snapshot with the recursively observed payload.
    Box {
        /// Handled payload type.
        payload_ty: TypeId,
        /// Observed payload.
        payload: Box<ObservedValue>,
    },
    /// An owned array snapshot. Elements are observed in index order.
    Array {
        /// The declared element type.
        element_ty: TypeId,
        /// Usable element slots.
        capacity: u64,
        /// Observed elements in index order.
        elements: Vec<ObservedValue>,
    },
    /// A dense matrix snapshot with recursively observed elements.
    Matrix {
        /// The concrete source domain.
        source: DomainInstanceId,
        /// The backing allocation.
        allocation: AllocationId,
        /// The row count.
        rows: u64,
        /// The column count.
        columns: u64,
        /// The declared element type.
        element_ty: TypeId,
        /// Observed row-major elements.
        elements: Vec<ObservedValue>,
    },
    /// A row-view descriptor snapshot.
    RowView {
        /// The source matrix domain.
        source: DomainInstanceId,
        /// The held permission-group identity.
        permission: GroupInstanceId,
        /// The full source row count.
        source_rows: u64,
        /// The held row count.
        rows: u64,
        /// The column count.
        columns: u64,
        /// The declared element type.
        element_ty: TypeId,
        /// The descriptor representation.
        layout: RowLayoutValue,
        /// Source loans retained by the group.
        loans: Vec<LoanInstanceId>,
    },
    /// A closure environment snapshot with recursively observed captures.
    Closure {
        /// The closure body that owns the environment.
        body: BodyId,
        /// Observed capture fields in capture order.
        fields: Vec<ObservedValue>,
    },
    /// A reference snapshot. Targets are identities, never pointers.
    Reference {
        /// The target cell identity.
        target: CellId,
        /// The target allocation identity.
        allocation: AllocationId,
        /// Reference mode.
        mode: crate::types::RefMode,
        /// Loans authorizing this occurrence.
        loans: Vec<LoanInstanceId>,
        /// The observed occurrence.
        holder: ValueOccurrenceId,
        /// Sequence length for a view reference.
        length: Option<u64>,
        /// Sequence elements for a view reference.
        elements: Option<Vec<CellId>>,
    },
    /// A suspended or completed generator frame snapshot.
    GeneratorFrame {
        /// The generator body.
        body: BodyId,
        /// The current prepared frame state.
        state: FrameStateId,
        /// True once completion cleanup has run.
        completed: bool,
        /// Observed frame locals in `LocalId` order.
        locals: Vec<ObservedValue>,
    },
    /// Immutable bytes.
    Bytes(Vec<u8>),
}
