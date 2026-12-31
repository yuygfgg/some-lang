//! Resolved declarations from `std/prelude/builtins/` and their intrinsic bindings.

use std::collections::BTreeMap;

use crate::ids::{
    DefId, FieldId, GenericParamId, IntrinsicId, SignatureId, TypeDefId, TypeId, VariantId,
};
use crate::types::definitions::{BuiltinType, ValueKind};
use crate::types::interner::TypeInterner;

/// Reserved prelude type-definition identities.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreludeTypeIds {
    pub array: TypeDefId,
    pub boxed: TypeDefId,
    pub matrix: TypeDefId,
    pub row_view: TypeDefId,
    pub option: TypeDefId,
    pub result: TypeDefId,
    pub row_layout: TypeDefId,
    pub layout_error: TypeDefId,
    pub parse_error: TypeDefId,
    pub range: TypeDefId,
    pub atomic: TypeDefId,
    pub task: TypeDefId,
    pub task_group: TypeDefId,
    pub shared: TypeDefId,
    pub claim: TypeDefId,
    pub strided: TypeDefId,
    pub lanes: TypeDefId,
}

/// One prelude generic parameter.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PreludeGeneric {
    pub id: GenericParamId,
    pub name: &'static str,
}

/// A field header before symbol interning.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreludeField {
    pub id: FieldId,
    pub name: &'static str,
    pub ty: TypeId,
}

/// A variant header before symbol interning.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreludeVariant {
    pub id: VariantId,
    pub name: &'static str,
    pub payload: Vec<TypeId>,
}

/// The declaration shape of one prelude type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PreludeTypeKind {
    Builtin(BuiltinType),
    Struct(Vec<PreludeField>),
    Enum(Vec<PreludeVariant>),
}

/// A reserved prelude type header.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreludeTypeHeader {
    pub id: TypeDefId,
    pub name: &'static str,
    pub generics: Vec<PreludeGeneric>,
    pub kind: PreludeTypeKind,
}

/// One intrinsic parameter shape.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntrinsicParam {
    pub name: &'static str,
    pub ty: TypeId,
    pub mutable: bool,
    pub vacant: bool,
}

/// The analysis-visible operation class of one registered intrinsic.
///
/// This is deliberately separate from [`ValueKind`]: analyses dispatch on a
/// stable registry kind instead of comparing user-visible names or inferring
/// behavior from interned primitive `TypeId`s.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum IntrinsicKind {
    /// Construct an empty array.
    Array,
    /// Read the length of a shared slice or view.
    Len,
    /// Append one item to an exclusive array.
    Push,
    /// Append a shared byte slice to an exclusive byte array.
    AppendBytes,
    /// Remove one item from an exclusive array.
    Remove,
    /// Clear an exclusive array.
    Clear,
    /// Box a value.
    Boxed,
    /// Take the value out of a box.
    Unbox,
    /// Build a matrix from row-major values.
    MatrixFromValues,
    /// Borrow rows from an exclusive matrix.
    MatrixRows,
    /// Count the rows in a shared view.
    RowCount,
    /// Count the columns in a shared view.
    ColumnCount,
    /// Split a row view at an index.
    SplitRows,
    /// Take the first row from an exclusive view.
    TakeRow,
    /// Append rows to an exclusive view.
    AppendRows,
    /// Try to apply a row layout.
    TryRowLayout,
    /// Project one mutable element from an exclusive view.
    ElementMut,
    /// Recombine two row views.
    RecombineRows,
    BitCast,
    /// Parse an `i64` from a byte string.
    ParseI64,
    /// Stop execution without returning.
    Abort,
    /// Split an exclusive slice at an index.
    SplitAt,
    /// Recombine two compatible exclusive slice views.
    RecombineSlices,
    /// Sequence views keep the element type and the input borrow mode.
    Strided,
    StridedMut,
    StridedLen,
    StridedStride,
    StridedSelect,
    StridedSelectMut,
    StridedSlice,
    StridedSliceMut,
    SplitStrided,
    LanesMut,
    LaneCount,
    SplitLane,
    AtomicNew,
    AtomicLoad,
    AtomicStore,
    AtomicExchange,
    AtomicCompareExchange,
    AtomicFetchAdd,
    AtomicFetchSub,
    Spawn,
    TaskGroupNew,
    SpawnIn,
    TaskGroupWait,
    Join,
    RequestCancel,
    CancelRequested,
    SharedNew,
    SharedRetain,
    SharedTryClaim,
    ClaimMut,
    SharedPublish,
    SharedRelease,
    /// Inspect an opaque C handle without dereferencing it.
    FfiIsNull,
    /// Produce an unconstrained scalar or handle in a foreign analysis model.
    ModelUnknown,
    /// Exchange a shared request for an independent, owned reply at expansion time.
    HostExchange,
    /// Move an owned value into an exclusive target and return its old value.
    MemReplace,
    /// A registered intrinsic without an analysis-specific kind yet.
    Other,
}

/// Bind interface declarations to compiler operations by name.
pub(super) const INTRINSIC_REGISTRY: &[(&str, IntrinsicKind)] = &[
    ("array", IntrinsicKind::Array),
    ("len", IntrinsicKind::Len),
    ("push", IntrinsicKind::Push),
    ("remove", IntrinsicKind::Remove),
    ("clear", IntrinsicKind::Clear),
    ("boxed", IntrinsicKind::Boxed),
    ("unbox", IntrinsicKind::Unbox),
    ("matrix_from_values", IntrinsicKind::MatrixFromValues),
    ("matrix_rows", IntrinsicKind::MatrixRows),
    ("row_count", IntrinsicKind::RowCount),
    ("column_count", IntrinsicKind::ColumnCount),
    ("split_rows", IntrinsicKind::SplitRows),
    ("take_row", IntrinsicKind::TakeRow),
    ("append_rows", IntrinsicKind::AppendRows),
    ("try_row_layout", IntrinsicKind::TryRowLayout),
    ("element_mut", IntrinsicKind::ElementMut),
    ("recombine_rows", IntrinsicKind::RecombineRows),
    ("bit_cast", IntrinsicKind::BitCast),
    ("parse_i64", IntrinsicKind::ParseI64),
    ("abort", IntrinsicKind::Abort),
    ("split_at", IntrinsicKind::SplitAt),
    ("recombine_slices", IntrinsicKind::RecombineSlices),
    ("atomic", IntrinsicKind::AtomicNew),
    ("atomic_load", IntrinsicKind::AtomicLoad),
    ("atomic_store", IntrinsicKind::AtomicStore),
    ("atomic_exchange", IntrinsicKind::AtomicExchange),
    (
        "atomic_compare_exchange",
        IntrinsicKind::AtomicCompareExchange,
    ),
    ("atomic_fetch_add", IntrinsicKind::AtomicFetchAdd),
    ("atomic_fetch_sub", IntrinsicKind::AtomicFetchSub),
    ("spawn", IntrinsicKind::Spawn),
    ("task_group", IntrinsicKind::TaskGroupNew),
    ("spawn_in", IntrinsicKind::SpawnIn),
    ("join_group", IntrinsicKind::TaskGroupWait),
    ("join", IntrinsicKind::Join),
    ("request_cancel", IntrinsicKind::RequestCancel),
    ("cancel_requested", IntrinsicKind::CancelRequested),
    ("shared", IntrinsicKind::SharedNew),
    ("retain", IntrinsicKind::SharedRetain),
    ("try_claim", IntrinsicKind::SharedTryClaim),
    ("claim_mut", IntrinsicKind::ClaimMut),
    ("publish", IntrinsicKind::SharedPublish),
    ("release", IntrinsicKind::SharedRelease),
    ("ffi_is_null", IntrinsicKind::FfiIsNull),
    ("model_unknown", IntrinsicKind::ModelUnknown),
    ("__meta_exchange", IntrinsicKind::HostExchange),
    ("__mem_replace", IntrinsicKind::MemReplace),
    ("__append_bytes", IntrinsicKind::AppendBytes),
    ("__strided", IntrinsicKind::Strided),
    ("__strided_mut", IntrinsicKind::StridedMut),
    ("__strided_len", IntrinsicKind::StridedLen),
    ("__strided_stride", IntrinsicKind::StridedStride),
    ("__strided_select", IntrinsicKind::StridedSelect),
    ("__strided_select_mut", IntrinsicKind::StridedSelectMut),
    ("__strided_slice", IntrinsicKind::StridedSlice),
    ("__strided_slice_mut", IntrinsicKind::StridedSliceMut),
    ("__split_strided", IntrinsicKind::SplitStrided),
    ("__lanes_mut", IntrinsicKind::LanesMut),
    ("__lane_count", IntrinsicKind::LaneCount),
    ("__split_lane", IntrinsicKind::SplitLane),
];

impl IntrinsicKind {
    /// Atomic operations use either the integer subset or the full scalar set.
    pub fn atomic_integers_only(self) -> Option<bool> {
        match self {
            Self::AtomicNew
            | Self::AtomicLoad
            | Self::AtomicStore
            | Self::AtomicExchange
            | Self::AtomicCompareExchange => Some(false),
            Self::AtomicFetchAdd | Self::AtomicFetchSub => Some(true),
            _ => None,
        }
    }

    pub fn is_parallel(self) -> bool {
        self.atomic_integers_only().is_some()
            || matches!(
                self,
                Self::Spawn
                    | Self::TaskGroupNew
                    | Self::SpawnIn
                    | Self::TaskGroupWait
                    | Self::Join
                    | Self::RequestCancel
                    | Self::CancelRequested
                    | Self::SharedNew
                    | Self::SharedRetain
                    | Self::SharedTryClaim
                    | Self::ClaimMut
                    | Self::SharedPublish
                    | Self::SharedRelease
            )
    }
    /// Map a registered intrinsic name to its analysis kind.
    ///
    /// This is registry construction, not analysis dispatch: callers should
    /// use [`Prelude::kind`] or [`Prelude::kind_by_name`].
    pub fn from_registered_name(name: &str) -> Self {
        INTRINSIC_REGISTRY
            .iter()
            .find_map(|(candidate, kind)| (*candidate == name).then_some(*kind))
            .unwrap_or(Self::Other)
    }

    /// Resolve one intrinsic kind from explicit definition metadata.
    ///
    /// Missing definitions are [`IntrinsicKind::Other`]. This never derives a
    /// kind from allocation order or any other implicit registry.
    pub fn from_definitions(intrinsics: &[IntrinsicDef], id: IntrinsicId) -> Self {
        intrinsics
            .iter()
            .find(|intrinsic| intrinsic.id == id)
            .map(|intrinsic| intrinsic.intrinsic_kind)
            .unwrap_or(Self::Other)
    }

    /// Whether operations of this kind can invalidate an aliased saved
    /// destination.
    pub fn invalidates_saved_destination(self) -> bool {
        matches!(
            self,
            Self::Push | Self::AppendBytes | Self::Remove | Self::Clear | Self::Unbox
        )
    }
}

/// Declaration metadata for a compiler-provided operation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntrinsicDef {
    pub id: IntrinsicId,
    pub name: &'static str,
    pub def_id: DefId,
    pub signature_id: SignatureId,
    pub generics: Vec<PreludeGeneric>,
    pub params: Vec<IntrinsicParam>,
    pub result: TypeId,
    pub kind: ValueKind,
    /// Stable operation class used by analysis dispatch.
    pub intrinsic_kind: IntrinsicKind,
    pub yielded: Option<TypeId>,
}

impl IntrinsicDef {
    pub fn generic_ids(&self) -> Vec<GenericParamId> {
        self.generics.iter().map(|generic| generic.id).collect()
    }
}

/// Complete compiler-known prelude metadata for one compilation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Prelude {
    pub type_ids: PreludeTypeIds,
    pub type_headers: Vec<PreludeTypeHeader>,
    pub intrinsics: Vec<IntrinsicDef>,
    pub generic_names: BTreeMap<GenericParamId, &'static str>,
    pub next_type_def: u64,
    pub next_def: u64,
    pub next_generic: u64,
    pub next_field: u64,
    pub next_variant: u64,
    pub next_signature: u64,
    pub next_intrinsic: u64,
}

impl Prelude {
    /// Build the fixed prelude metadata against a type interner.
    ///
    /// Type and intrinsic shapes are interned before any source declaration is
    /// resolved, so `TypeId`s returned here stay stable in the same interner.
    pub fn new(types: &mut TypeInterner) -> Self {
        super::interface::resolve(types)
    }

    pub fn intrinsic_by_name(&self, name: &str) -> Option<&IntrinsicDef> {
        self.intrinsics
            .iter()
            .find(|intrinsic| intrinsic.name == name)
    }

    pub fn intrinsic(&self, id: IntrinsicId) -> Option<&IntrinsicDef> {
        self.intrinsics.iter().find(|intrinsic| intrinsic.id == id)
    }

    /// The analysis kind of one registered intrinsic.
    pub fn kind(&self, id: IntrinsicId) -> Option<IntrinsicKind> {
        self.intrinsic(id).map(|intrinsic| intrinsic.intrinsic_kind)
    }

    /// Look up the analysis kind of a registered intrinsic by name.
    pub fn kind_by_name(&self, name: &str) -> Option<IntrinsicKind> {
        self.intrinsic_by_name(name)
            .map(|intrinsic| intrinsic.intrinsic_kind)
    }
}
