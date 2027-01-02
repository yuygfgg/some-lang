//! Immutable prepared context shape for abstract transfer.
//!
//! A [`ContextShape`] is the finite, prepared view of one MIR context that the
//! transfer rules need. It maps body-local places and locals to fixed schema
//! slots, storage roles to allocation roles, and borrow program points to the
//! reserved loan roles created there. All lookups are optional so a malformed
//! or incomplete shape is reported by the transfer layer rather than by a
//! panic.
//!
//! The builder is deliberately test friendly: it accepts already-allocated
//! identifier values and never allocates roles itself. Maps use [`BTreeMap`]
//! and footprints are sorted and deduplicated, so dumps and iteration are
//! deterministic.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::Arc;

use crate::analysis::facts::{GroupRoleId, MayFact, MustFact, RestorationContractId};
use crate::analysis::partitions::{ObservationLabel, PartitionKey};
use crate::analysis::prepare::PrepareError;
use crate::analysis::query::ExitObligation;
use crate::analysis::state::{AbstractState, BaseState, MaySet, MustSet, RoleMask};
use crate::ids::{
    AllocationRoleId, BodyId, DomainPortId, FieldId, FrameStateId, LoanOriginId, LoanRoleId,
    LocalId, PlaceId, ProgramPoint, SelectionId, SlotId, StorageOriginId, StorageRoleId, TypeId,
    VariantId,
};
use crate::mir::{CleanupSet, CleanupSetTable, Place, Projection, TypedBody};
use crate::types::prelude::IntrinsicKind;
use crate::types::RefMode;

/// A single offset must hold for every possible origin or partition.
pub(super) fn common_view_offset(mut offsets: impl Iterator<Item = Option<u64>>) -> Option<u64> {
    let first = offsets.next()??;
    offsets.all(|other| other == Some(first)).then_some(first)
}

/// Keep every start for a descriptor. A callback can return a start in
/// another body's coordinates alongside one in the current body.
pub(super) fn view_snapshots(
    may: &MaySet,
    loan: LoanRoleId,
    holder: SlotId,
) -> impl Iterator<Item = (BodyId, Option<u64>)> + '_ {
    let at = |scope, value| MayFact::ViewOffset(loan, holder, BodyId::from_u32(scope), value);
    may.range(at(0, None)..=at(u32::MAX, Some(u64::MAX)))
        .filter_map(|fact| match *fact {
            MayFact::ViewOffset(_, _, scope, value) => Some((scope, value)),
            _ => None,
        })
}

/// The ownership convention prepared for a slot.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum OwnershipConvention {
    /// The slot contains an ordinary by-value resource.
    OrdinaryValue,
    /// The slot contains a shared or exclusive reference.
    Reference,
}

impl fmt::Display for OwnershipConvention {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            OwnershipConvention::OrdinaryValue => f.write_str("ordinary-value"),
            OwnershipConvention::Reference => f.write_str("reference"),
        }
    }
}

/// One structural step from an aggregate base slot to a declared child.
///
/// Field selectors and provably constant element indices form a finite inline
/// child path. Indirection (`Dereference`), dynamic indexing, and subslicing
/// stop the inline layout.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum FieldStep {
    /// A declared record field.
    Field(FieldId),
    /// A positional tuple component.
    Tuple(u32),
    /// A variant payload component.
    VariantPayload(VariantId, u32),
    /// A prepared element child at one provably constant index.
    ///
    /// Element children exist only for arrays with a statically known length.
    /// Dynamic indices keep the coarse element family and never produce this
    /// step.
    Element(u64),
}

/// A path within a length-erased member. An inner array can be precise in
/// the source and already erased in the destination, or the other way round.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) enum MemberStep {
    Field(FieldStep),
    Each,
}

impl MemberStep {
    pub(super) fn field(self) -> Option<FieldStep> {
        match self {
            Self::Field(field) => Some(field),
            Self::Each => None,
        }
    }

    /// A family keeps the structural path but erases individual indices.
    pub(super) fn from_projection(projection: &Projection) -> Option<Self> {
        Some(match *projection {
            Projection::Field(field) => Self::Field(FieldStep::Field(field)),
            Projection::TupleField(i) => Self::Field(FieldStep::Tuple(i)),
            Projection::VariantPayload(tag, i) => Self::Field(FieldStep::VariantPayload(tag, i)),
            Projection::Index(_) | Projection::IndexCursor(_) => Self::Each,
            _ => return None,
        })
    }
}

impl FieldStep {
    /// The variant introduced by this step, when it is a payload selector.
    pub const fn variant(self) -> Option<VariantId> {
        match self {
            FieldStep::VariantPayload(variant, _) => Some(variant),
            FieldStep::Field(_) | FieldStep::Tuple(_) | FieldStep::Element(_) => None,
        }
    }

    /// The constant element index selected by this step, when it is an element.
    pub const fn element(self) -> Option<u64> {
        match self {
            FieldStep::Element(index) => Some(index),
            FieldStep::Field(_) | FieldStep::Tuple(_) | FieldStep::VariantPayload(_, _) => None,
        }
    }
}

impl fmt::Display for FieldStep {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FieldStep::Field(field) => write!(f, "Field({field})"),
            FieldStep::Tuple(index) => write!(f, "Tuple({index})"),
            FieldStep::VariantPayload(variant, index) => {
                write!(f, "VariantPayload({variant}, {index})")
            }
            FieldStep::Element(index) => write!(f, "Element({index})"),
        }
    }
}

/// The structural path from an aggregate base slot to one prepared field slot.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct FieldPath {
    /// The aggregate base slot that owns the inline layout.
    pub base: SlotId,
    /// Structural selectors from the base to the field in source order.
    pub steps: Vec<FieldStep>,
}

impl FieldPath {
    /// Construct a field path.
    pub fn new(base: SlotId, steps: Vec<FieldStep>) -> Self {
        Self { base, steps }
    }

    /// The nearest variant selected by this path, when any.
    pub fn variant(&self) -> Option<VariantId> {
        self.steps.iter().rev().find_map(|step| step.variant())
    }
}

/// The fixed `Ok`/`Err` variants of a `Result`-returning body.
///
/// The return local is a nominal enum carrier, so the solver can split its
/// returning partitions into `Ok` and `Err` exits without consulting source
/// names or the type interner again.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct ResultExit {
    /// The `Ok` variant.
    pub ok_variant: VariantId,
    /// The `Err` variant.
    pub err_variant: VariantId,
}

impl ResultExit {
    /// Construct a result exit description.
    pub const fn new(ok_variant: VariantId, err_variant: VariantId) -> Self {
        Self {
            ok_variant,
            err_variant,
        }
    }
}

/// One prepared variant-carrier observation position.
///
/// The position is the index in every [`PartitionKey`] produced for this
/// context. `labels` is the fixed finite label set for the position: `Inactive`
/// followed by every variant of the carrier's nominal enum type.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct VariantObservation {
    /// The body-local carrier.
    pub local: LocalId,
    /// The prepared slot that stores the carrier value.
    pub slot: SlotId,
    /// The fixed position in the partition label vector.
    pub position: usize,
    /// The fixed label set, beginning with `Inactive`.
    pub labels: Vec<ObservationLabel>,
}

impl VariantObservation {
    /// Construct one observation position.
    pub fn new(
        local: LocalId,
        slot: SlotId,
        position: usize,
        labels: Vec<ObservationLabel>,
    ) -> Self {
        Self {
            local,
            slot,
            position,
            labels,
        }
    }
}

/// Initialization of a selected array element can change independently
/// of the rest of the array. Its reference still pins the original storage.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct IndexedReborrow {
    pub holder: SlotId,
    pub member: SlotId,
    /// A field selected through a local reference needs a live indexed
    /// ancestor. The possible origins of that local do not prove one.
    pub through_member: bool,
    /// A field selector belongs to the grant. A callee need not spell it.
    pub path: Arc<[MemberStep]>,
    pub independent: bool,
}

/// A source index is relative to one array type. An index into a table
/// does not also index the row handle stored in that table.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Default)]
pub(super) struct ArrayBorrow {
    pub container: Option<TypeId>,
    pub index: Option<u64>,
}

/// The declared array behind an exclusive reference. Its slot can be
/// an entire lender even when only one nested array is editable.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub(super) struct ArrayReferent {
    pub ty: TypeId,
    pub independent: bool,
}

/// The reserved loan roles created by one prepared `Borrow` point.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BorrowRoles {
    /// Immutable program storage for a reference-valued constant.
    pub static_target: Option<SlotId>,
    /// The reserved loan identity.
    pub loan: LoanRoleId,
    /// The ordered storage footprint that the loan borrows.
    pub storage: Vec<StorageRoleId>,
    /// The allocation whose lifetime the loan needs.
    pub allocation: AllocationRoleId,
    /// The parent loan for a reborrow, when present.
    pub parent: Option<LoanRoleId>,
    /// The restoration contract attached to the loan, when present.
    pub restoration: Option<RestorationContractId>,
    /// The aggregate field selected by the borrow source, when it is a record,
    /// tuple, or variant field. Distinct field borrows from one coarse
    /// aggregate can coexist.
    pub field: Option<usize>,
}

/// Metadata for one prepared element place.
///
/// Constant-index places may additionally name the concrete element child
/// slot allocated for a statically known array length. Dynamic or unknown
/// indices keep the family approximation: all indices of one base share the
/// base aggregate slot and element value type, and the runtime remains
/// authoritative for per-element initialization and same-index double moves.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct ElementPlace {
    /// The prepared aggregate slot that owns the element family.
    pub base: SlotId,
    /// The resolved value type of one family member.
    pub element_type: TypeId,
    /// The provably constant index of this place, when preparation resolved it.
    pub index: Option<u64>,
}

impl ElementPlace {
    /// Construct coarse element-place metadata without a constant index.
    pub const fn new(base: SlotId, element_type: TypeId) -> Self {
        Self {
            base,
            element_type,
            index: None,
        }
    }

    /// Construct element-place metadata with a resolved constant index.
    pub const fn with_index(base: SlotId, element_type: TypeId, index: u64) -> Self {
        Self {
            base,
            element_type,
            index: Some(index),
        }
    }
}

/// Reserved roles for one generator body's persistent internal self-loan.
///
/// The internal loan is created by the constructor and survives suspension. It
/// is represented as a self-loan: the frame slot both holds it and is its
/// target. That keeps inline frame movement blocked while allowing external
/// exclusive access once any yielded child loan has ended.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct GeneratorInternalRoles {
    /// The persistent internal loan role.
    pub loan: LoanRoleId,
    /// The static origin of the internal loan.
    pub origin: LoanOriginId,
    /// A reserved storage role for later generator-body analysis.
    pub storage: StorageRoleId,
}

impl GeneratorInternalRoles {
    /// Construct the reserved generator internal roles.
    pub const fn new(loan: LoanRoleId, origin: LoanOriginId, storage: StorageRoleId) -> Self {
        Self {
            loan,
            origin,
            storage,
        }
    }
}

/// The prepared frame layout vocabulary of one generator body.
///
/// Every generator local is frame-resident, so `locals` maps each source local
/// to its prepared frame slot. The caller owns a `GeneratorFrame` value whose
/// coarse slot is refined by these child roles. `yielded_slot` is reserved for
/// the value carried out of one suspension; the caller's per-resume loan is
/// related to its dependencies.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GeneratorFrameSchema {
    /// The generator body this frame stores.
    pub body: BodyId,
    /// Source local to frame-resident slot mapping in local order.
    pub locals: BTreeMap<LocalId, SlotId>,
    /// The persistent internal self-loan roles.
    pub internal: GeneratorInternalRoles,
    /// The reserved slot for one yielded payload.
    pub yielded_slot: SlotId,
    /// The reserved storage roles for the yielded payload.
    pub yielded_storage: Vec<StorageRoleId>,
}

impl GeneratorFrameSchema {
    /// Construct a generator frame schema.
    pub fn new(
        body: BodyId,
        locals: BTreeMap<LocalId, SlotId>,
        internal: GeneratorInternalRoles,
        yielded_slot: SlotId,
        yielded_storage: Vec<StorageRoleId>,
    ) -> Self {
        Self {
            body,
            locals,
            internal,
            yielded_slot,
            yielded_storage,
        }
    }
}

/// Reserved roles created at one `GeneratorResume` call site.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct ResumeRoles {
    /// The reserved yielded-loan role.
    pub loan: LoanRoleId,
    /// The static origin of the yielded loan.
    pub origin: LoanOriginId,
    /// The generator body whose frame this site resumes, when resolvable.
    pub generator: Option<BodyId>,
    /// The generator frame's type arguments in declaration order.
    ///
    /// Two instantiations of one generic generator body share a `BodyId` but
    /// have distinct frame types and exits. The resume site must filter the
    /// tabulated contexts by this vector instead of aggregating every
    /// instantiation.
    pub type_arguments: Vec<crate::ids::TypeId>,
}

impl ResumeRoles {
    /// Construct resume roles.
    pub const fn new(
        loan: LoanRoleId,
        origin: LoanOriginId,
        generator: Option<BodyId>,
        type_arguments: Vec<crate::ids::TypeId>,
    ) -> Self {
        Self {
            loan,
            origin,
            generator,
            type_arguments,
        }
    }
}

/// Prepared frame-state information for one generator-frame value stored in a
/// caller context.
///
/// The frame's body-local slots and storage roles keep their globally unique
/// prepared identities. Attaching them here lets a frame move include the
/// inline payload cells while a Box handle move keeps the payload stable.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FrameValueSchema {
    /// The generator body stored in this frame.
    pub body: BodyId,
    /// The constructor/initial frame state.
    pub initial: FrameStateId,
    /// The completed frame state.
    pub completed: FrameStateId,
    /// Every static suspension state in deterministic order.
    pub yields: Vec<FrameStateId>,
    /// Proven suspension order. An empty sequence proves immediate completion.
    pub(super) yield_sequence: Option<Vec<(FrameStateId, FrameStateId)>>,
    /// The fixed partition observation position for this frame slot.
    pub position: usize,
    /// The fixed labels for this position, beginning with `Inactive`.
    pub labels: Vec<ObservationLabel>,
    /// The persistent internal loan role.
    pub internal: LoanRoleId,
    /// Every body slot stored in the frame.
    pub child_slots: Vec<SlotId>,
    /// Every body storage role stored in the frame.
    pub child_storage: Vec<StorageRoleId>,
}

impl FrameValueSchema {
    /// Construct one frame-value schema. The position is installed when the
    /// observation is attached to a shape.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        body: BodyId,
        initial: FrameStateId,
        completed: FrameStateId,
        yields: Vec<FrameStateId>,
        labels: Vec<ObservationLabel>,
        internal: LoanRoleId,
        child_slots: Vec<SlotId>,
        child_storage: Vec<StorageRoleId>,
    ) -> Self {
        Self {
            body,
            initial,
            completed,
            yields,
            yield_sequence: None,
            position: 0,
            labels,
            internal,
            child_slots,
            child_storage,
        }
    }

    pub(super) fn with_yield_sequence(mut self, sites: Option<&[FrameStateId]>) -> Self {
        let Some(sites) = sites else { return self };
        let max = self
            .yields
            .iter()
            .copied()
            .fold(self.completed, FrameStateId::max)
            .raw_u64();
        if max + sites.len() as u64 > u64::from(u32::MAX) {
            return self;
        }
        let mut next = max as u32;
        let mut seen = BTreeSet::new();
        let mut sequence = Vec::with_capacity(sites.len());
        for site in sites {
            let label = if seen.insert(*site) {
                *site
            } else {
                next += 1;
                let occurrence = FrameStateId::from_u32(next);
                self.yields.push(occurrence);
                self.labels.push(ObservationLabel::FrameState(occurrence));
                occurrence
            };
            sequence.push((label, *site));
        }
        self.yield_sequence = Some(sequence);
        self
    }
}

/// Reserved roles for one slice `split_at` call site.
///
/// The two loans are fixed per program point so a loop reuses them instead of
/// creating a new abstract origin on every iteration. The prefix role is
/// allocated before the suffix role, which keeps the tuple-field transfer order
/// stable.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct SplitAtRoles {
    /// The child loan carried by the prefix output.
    pub prefix_loan: LoanRoleId,
    /// The child loan carried by the suffix output.
    pub suffix_loan: LoanRoleId,
    /// Fallback allocation lifetime for source facts inherited by the outputs.
    pub allocation: AllocationRoleId,
}

impl SplitAtRoles {
    /// Construct the reserved split roles.
    pub const fn new(
        prefix_loan: LoanRoleId,
        suffix_loan: LoanRoleId,
        allocation: AllocationRoleId,
    ) -> Self {
        Self {
            prefix_loan,
            suffix_loan,
            allocation,
        }
    }
}

/// Fixed group-role indices reserved for one matrix or row-view call site.
///
/// The names describe the role the operation can introduce. A split replaces
/// one covered role by its prefix and suffix; take adds a selected role while
/// the residual role stays on the source; append folds the incoming selection
/// into the destination role; recombine consumes the complete covered groups
/// and creates one whole role. `element_family` is the coarse array-element
/// family role retained for member operations that do not alter matrix
/// coverage.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct MatrixGroupRoles {
    /// A whole matrix or row-view source group.
    pub full: GroupRoleId,
    /// The prefix output of a row split.
    pub split_prefix: GroupRoleId,
    /// The suffix output of a row split.
    pub split_suffix: GroupRoleId,
    /// The selected row produced by `take_row`.
    pub take_selected: GroupRoleId,
    /// The residual source group after a taken row.
    pub take_residual: GroupRoleId,
    /// The destination group of `append_rows`.
    pub append_destination: GroupRoleId,
    /// The whole group produced by `recombine_rows`.
    pub recombine: GroupRoleId,
    /// A coarse array element family role.
    pub element_family: GroupRoleId,
}

/// Reserved abstract roles for one matrix or row-view intrinsic call site.
///
/// Preparation reserves these identities once per `ProgramPoint` so a transfer
/// rule never allocates roles. `domain_loans` are source-domain loans that may
/// be held by row-view groups; `element_loans` are child loans produced by
/// `element_mut`. The storage and allocation roles are retained for view and
/// group footprints. The exact layout and membership validation remains a
/// runtime obligation; these roles only give the coarse capability analysis a
/// finite vocabulary.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MatrixRoles {
    /// The source-domain port associated with this call site.
    pub domain_port: DomainPortId,
    /// Fixed group-role vocabulary for coverage masks.
    pub groups: MatrixGroupRoles,
    /// Reserved source-domain loan roles.
    pub domain_loans: Vec<LoanRoleId>,
    /// Reserved element-child loan roles.
    pub element_loans: Vec<LoanRoleId>,
    /// Reserved storage roles for group/view footprints.
    pub storage: Vec<StorageRoleId>,
    /// Reserved allocation role for the lifetime requirement.
    pub allocation: AllocationRoleId,
}

impl MatrixRoles {
    /// Construct a reserved matrix role set.
    pub fn new(
        domain_port: DomainPortId,
        groups: MatrixGroupRoles,
        domain_loans: Vec<LoanRoleId>,
        element_loans: Vec<LoanRoleId>,
        storage: Vec<StorageRoleId>,
        allocation: AllocationRoleId,
    ) -> Self {
        Self {
            domain_port,
            groups,
            domain_loans,
            element_loans,
            storage,
            allocation,
        }
    }
}

/// The creation site or projection named by one prepared storage origin.
///
/// These labels are metadata only. They never change a transfer rule; they make
/// the fixed storage-origin table auditable in a schema dump.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum StorageOriginSite {
    /// A direct local declaration or parameter.
    Local { local: LocalId },
    /// A declared aggregate field or tuple/variant component.
    Field { base: SlotId, steps: Vec<FieldStep> },
    /// A constant-index element child of an array or slice family.
    Element { base: SlotId, index: u64 },
    /// One reserved closure environment capture field.
    EnvironmentField { base: SlotId, index: u32 },
    /// A generator frame's persistent internal loan storage.
    GeneratorInternal { body: BodyId },
    /// A generator frame's reserved yielded payload storage.
    GeneratorYielded { body: BodyId },
    /// A reserved matrix/row intrinsic storage role.
    MatrixStorage { point: ProgramPoint, index: u32 },
}

impl fmt::Display for StorageOriginSite {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StorageOriginSite::Local { local } => write!(f, "local {local}"),
            StorageOriginSite::Field { base, steps } => {
                write!(f, "field base {base} steps [")?;
                for (index, step) in steps.iter().enumerate() {
                    if index > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{step}")?;
                }
                f.write_str("]")
            }
            StorageOriginSite::Element { base, index } => {
                write!(f, "element base {base} index {index}")
            }
            StorageOriginSite::EnvironmentField { base, index } => {
                write!(f, "environment-field base {base} index {index}")
            }
            StorageOriginSite::GeneratorInternal { body } => {
                write!(f, "generator-internal body {body}")
            }
            StorageOriginSite::GeneratorYielded { body } => {
                write!(f, "generator-yielded body {body}")
            }
            StorageOriginSite::MatrixStorage { point, index } => write!(
                f,
                "matrix-storage point block {} operation {} index {}",
                point.block, point.operation, index
            ),
        }
    }
}

/// The creation site named by one prepared loan origin.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum LoanOriginSite {
    /// A source borrow operation at this program point.
    Borrow(ProgramPoint),
    /// A generator resume site at this program point.
    Resume(ProgramPoint),
    /// A generator frame's persistent internal self-loan.
    GeneratorInternal(BodyId),
    /// The prefix output loan of a slice `split_at` site.
    SplitAtPrefix(ProgramPoint),
    /// The suffix output loan of a slice `split_at` site.
    SplitAtSuffix(ProgramPoint),
    /// A reserved source-domain or element-child matrix loan.
    MatrixRole { point: ProgramPoint, index: u32 },
}

impl fmt::Display for LoanOriginSite {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LoanOriginSite::Borrow(point) => write!(
                f,
                "borrow point block {} operation {}",
                point.block, point.operation
            ),
            LoanOriginSite::Resume(point) => write!(
                f,
                "resume point block {} operation {}",
                point.block, point.operation
            ),
            LoanOriginSite::GeneratorInternal(body) => write!(f, "generator-internal body {body}"),
            LoanOriginSite::SplitAtPrefix(point) => write!(
                f,
                "split-at-prefix point block {} operation {}",
                point.block, point.operation
            ),
            LoanOriginSite::SplitAtSuffix(point) => write!(
                f,
                "split-at-suffix point block {} operation {}",
                point.block, point.operation
            ),
            LoanOriginSite::MatrixRole { point, index } => write!(
                f,
                "matrix-role point block {} operation {} index {}",
                point.block, point.operation, index
            ),
        }
    }
}

/// The selecting operation represented by one reserved selection role.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum SelectionKind {
    /// A declared aggregate field projection.
    Field,
    /// A constant-index element child or a dynamic element-family selection.
    Element,
    /// A matrix/row group selection.
    Row,
}

impl fmt::Display for SelectionKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SelectionKind::Field => f.write_str("field"),
            SelectionKind::Element => f.write_str("element"),
            SelectionKind::Row => f.write_str("row"),
        }
    }
}

/// One prepared selection role reserved for a field, element, or row selector.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectionRecord {
    /// The reserved selection identity.
    pub id: SelectionId,
    /// The kind of selecting operation.
    pub kind: SelectionKind,
    /// The selected prepared slot, when one child slot exists.
    pub slot: Option<SlotId>,
    /// The aggregate base slot, when the selection is structural.
    pub base: Option<SlotId>,
    /// The constant element index, when the selection is constant.
    pub index: Option<u64>,
    /// The structural path of a field selection.
    pub steps: Vec<FieldStep>,
    /// The matrix call site of a row selection.
    pub point: Option<ProgramPoint>,
    /// The selected group role of a row selection.
    pub group: Option<GroupRoleId>,
}

impl SelectionRecord {
    /// Construct a field selection record.
    pub fn field(id: SelectionId, slot: SlotId, base: SlotId, steps: Vec<FieldStep>) -> Self {
        Self {
            id,
            kind: SelectionKind::Field,
            slot: Some(slot),
            base: Some(base),
            index: None,
            steps,
            point: None,
            group: None,
        }
    }

    /// Construct an element selection record.
    pub fn element(
        id: SelectionId,
        slot: Option<SlotId>,
        base: SlotId,
        index: Option<u64>,
    ) -> Self {
        Self {
            id,
            kind: SelectionKind::Element,
            slot,
            base: Some(base),
            index,
            steps: Vec::new(),
            point: None,
            group: None,
        }
    }

    /// Construct a row selection record.
    pub fn row(id: SelectionId, point: ProgramPoint, group: GroupRoleId) -> Self {
        Self {
            id,
            kind: SelectionKind::Row,
            slot: None,
            base: None,
            index: None,
            steps: Vec::new(),
            point: Some(point),
            group: Some(group),
        }
    }
}

impl BorrowRoles {
    /// Establish a live loan into initialized storage supplied outside this frame.
    pub(super) fn grant_external(
        &self,
        holder: SlotId,
        target: SlotId,
        may: &mut MaySet,
        must: &mut MustSet,
    ) {
        self.grant(holder, target, may);
        for &storage in &self.storage {
            may.insert(MayFact::needs_address(self.loan, storage));
            must.insert(MustFact::valid_storage(storage));
        }
        must.extend([MustFact::full(target), MustFact::can_read(target)]);
    }

    /// Connect the holder to the lender. The caller supplies address
    /// requirements and the initialization state of the storage.
    pub(super) fn grant(&self, holder: SlotId, target: SlotId, may: &mut MaySet) {
        may.extend([
            MayFact::live_loan(self.loan),
            MayFact::held_by(self.loan, holder),
            MayFact::targets(self.loan, target),
            MayFact::needs_lifetime(self.loan, self.allocation),
        ]);
    }

    /// Construct borrow roles without a parent or restoration contract.
    pub fn new(
        loan: LoanRoleId,
        allocation: AllocationRoleId,
        storage: Vec<StorageRoleId>,
    ) -> Self {
        Self {
            loan,
            storage,
            allocation,
            static_target: None,
            parent: None,
            restoration: None,
            field: None,
        }
    }

    /// Attach an aggregate field selector.
    pub fn with_field(mut self, field: usize) -> Self {
        self.field = Some(field);
        self
    }

    /// Attach a parent loan.
    pub fn with_parent(mut self, parent: LoanRoleId) -> Self {
        self.parent = Some(parent);
        self
    }

    /// Attach a restoration contract.
    pub fn with_restoration(mut self, restoration: RestorationContractId) -> Self {
        self.restoration = Some(restoration);
        self
    }
}

/// How an operation reaches storage protected by a user destructor.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub(super) struct DropAccess {
    pub holder: Option<PlaceId>,
    pub holder_is_base: bool,
    pub indirect: bool,
    pub interior: bool,
    pub protected_field: bool,
    /// A direct record under construction can still contain vacant fields.
    pub construction_owner: Option<LocalId>,
}

/// The information needed to move a field of a selected array member.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum MemberKind {
    Independent,
    /// Each reference and callback has a structural path in the member.
    Projected,
    Opaque,
}

/// A member grant stores an index in this shared layout. Only the first
/// group participates in array length and emptiness facts.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct MemberPaths {
    pub arrays: Vec<Vec<MemberStep>>,
    pub callbacks: Vec<Vec<MemberStep>>,
    pub references: Vec<Vec<MemberStep>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ArraySlot {
    depth: u32,
    ty: Option<TypeId>,
    paths: Arc<MemberPaths>,
}

/// How a slice obtains its start in the current body's coordinates.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ViewStart {
    Absolute(u64),
    Relative(u64),
    RelativeIndex(LocalId),
    Unknown,
}

/// Tables built once for each body layout. Instantiation and imported
/// generic fields can refine the layout. Ordinary calls share it.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct BodyLayout {
    place_slots: BTreeMap<PlaceId, SlotId>,
    place_value_types: BTreeMap<PlaceId, TypeId>,
    place_copyable: BTreeMap<PlaceId, bool>,
    element_slots: BTreeMap<(SlotId, u64), SlotId>,
    field_slots: BTreeMap<(SlotId, Vec<FieldStep>), SlotId>,
    field_paths: BTreeMap<SlotId, FieldPath>,
    // Slots with structural fields or captures. Frame children depend on
    // the caller and live in ContextShape::frame_values.
    composite_slots: RoleMask<SlotId>,
    field_children: BTreeMap<SlotId, Vec<SlotId>>,
    field_parent: BTreeMap<SlotId, SlotId>,
    direct_local_slots: BTreeMap<LocalId, SlotId>,
    // Generator locals in the shared schema keep their original identities
    // when a reference crosses a callback or an adapter.
    frame_locals: RoleMask<SlotId>,
    slot_footprints: BTreeMap<SlotId, Vec<StorageRoleId>>,
    storage_allocations: BTreeMap<StorageRoleId, AllocationRoleId>,
    borrows: BTreeMap<ProgramPoint, BorrowRoles>,
    borrow_modes: BTreeMap<ProgramPoint, RefMode>,
    slot_copyable: BTreeMap<SlotId, bool>,
    slot_conventions: BTreeMap<SlotId, OwnershipConvention>,
    writable_slots: BTreeSet<SlotId>,
    temporary_slots: BTreeSet<SlotId>,
    callable_environment_slots: BTreeSet<SlotId>,
    env_field_slots: BTreeMap<SlotId, Vec<SlotId>>,
    capture_owners: BTreeMap<SlotId, SlotId>,
    capture_fields: BTreeMap<PlaceId, (SlotId, u32)>,
    matrix_roles: BTreeMap<ProgramPoint, MatrixRoles>,
    intrinsic_kinds: BTreeMap<ProgramPoint, IntrinsicKind>,
    array_edit_lengths: BTreeMap<ProgramPoint, u64>,
    group_roles: BTreeMap<SlotId, GroupRoleId>,
    take_none_variants: BTreeMap<SlotId, VariantId>,
    take_residual_slots: BTreeMap<SlotId, SlotId>,
    split_at_roles: BTreeMap<ProgramPoint, SplitAtRoles>,
    split_at_result_slots: BTreeSet<SlotId>,
    matrix_slots: BTreeSet<SlotId>,
    row_view_slots: BTreeSet<SlotId>,
    /// Owned arrays and inline arrays with nested array paths.
    array_slots: BTreeMap<SlotId, ArraySlot>,
    /// Types from each owning box down to its innermost payload.
    box_slots: BTreeMap<SlotId, Vec<TypeId>>,
    claim_slots: BTreeSet<SlotId>,
    branch_constants: BTreeMap<LocalId, bool>,
    cleanup_sets: CleanupSetTable,
    parameter_clears_children: Vec<bool>,
}

/// The defining body owns these sites across all calls and substitutions.
#[derive(Debug, Default, Eq, PartialEq)]
pub(super) struct OriginMetadata {
    pub(super) storage_origins: BTreeMap<StorageRoleId, StorageOriginId>,
    pub(super) storage_origin_sites: BTreeMap<StorageOriginId, StorageOriginSite>,
    pub(super) loan_origins: BTreeMap<LoanRoleId, LoanOriginId>,
    pub(super) loan_origin_sites: BTreeMap<LoanOriginId, LoanOriginSite>,
    pub(super) selections: BTreeMap<SelectionId, SelectionRecord>,
}

/// Immutable prepared shape for one abstract context.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ContextShape {
    layout: Arc<BodyLayout>,
    pub(super) origins: Arc<OriginMetadata>,
    /// The program's immutable byte strings are readable on every path,
    /// including paths on which no literal expression has executed.
    pub(super) literal_pool: Option<(SlotId, StorageRoleId, AllocationRoleId)>,
    /// Direct loans of immutable byte strings, including imported bodies.
    literal_loans: BTreeSet<LoanRoleId>,
    /// Exact lengths of inline arrays and handles proven to keep their length.
    pub(super) fixed_array_lengths: BTreeMap<SlotId, u64>,
    /// Records with a user destructor, including records nested in other values.
    pub(super) destructor_records: BTreeMap<SlotId, TypeId>,
    pub(super) drop_access: BTreeMap<PlaceId, DropAccess>,
    /// A proven sequence of repeated suspension sites for a finite generator.
    pub(super) yield_sequence: Option<Vec<FrameStateId>>,
    /// Addressable roles of other bodies. Local instantiated types take precedence.
    foreign_schema: Option<Arc<ContextShape>>,
    pub(super) array_payload_borrows: BTreeMap<LoanRoleId, ArrayBorrow>,
    /// Reference slots whose declared referent cannot be an Array or Box
    /// handle. A generic parameter without a concrete type proves neither.
    pub(super) non_handle_references: BTreeSet<SlotId>,
    pub(super) indexed_reborrows: BTreeMap<LoanRoleId, IndexedReborrow>,
    pub(super) array_referents: BTreeMap<SlotId, ArrayReferent>,
    /// Resources a projected value can carry after substitution.
    pub(super) member_kinds: BTreeMap<TypeId, MemberKind>,
    /// Direct call parameters whose bodies only access a member through its fields.
    pub(super) member_parameters: BTreeSet<(BodyId, usize)>,
    pub(super) independent_result: bool,
    /// A row view can cross a call without its matrix or creation site.
    matrix_domain_loans: BTreeSet<LoanRoleId>,
    pub(super) row_view_types: BTreeSet<TypeId>,
    pub(super) selected_row_loans: BTreeSet<LoanRoleId>,
    /// Each body shares scalar facts across all type instantiations. The
    /// layout needs index values early. Other facts wait for the first call.
    scalar_facts: Arc<std::sync::OnceLock<crate::mir::symbolic::Facts>>,
    pub(super) guarded_moves: BTreeSet<ProgramPoint>,
    pub(super) plain_locals: BTreeSet<LocalId>,
    /// Scalar projections reached through a descriptor or an owned box.
    pub(super) scalar_projections: BTreeSet<PlaceId>,
    /// Place prefixes whose next dereference opens an owned box. The box
    /// and its payload share a slot, even when the payload is a reference.
    pub(super) box_dereferences: BTreeMap<LocalId, BTreeMap<Vec<Projection>, TypeId>>,
    pub(super) shared_scalar_projections: BTreeSet<PlaceId>,
    /// Element type of a scalar slice projection, including a subslice.
    pub(super) scalar_slice_selections: BTreeMap<PlaceId, TypeId>,
    /// A mutable descriptor with one definition and no grant to replace it.
    pub(super) stable_views: BTreeSet<LocalId>,
    pub(super) thread_slots: BTreeMap<SlotId, super::thread::Contract>,
    pub(super) thread_places: BTreeMap<PlaceId, super::thread::Contract>,
    pub(super) element_places: BTreeMap<PlaceId, ElementPlace>,
    /// State carried by fields of a length-erased array. Each field path
    /// retains its own capture or completion summary across all indices.
    pub(super) element_summaries: BTreeMap<SlotId, BTreeMap<Vec<MemberStep>, SlotId>>,
    pub(super) summary_owners: BTreeMap<SlotId, SlotId>,
    /// Variant fields that contain a projected resource.
    pub(super) resource_payloads: BTreeSet<SlotId>,
    pub(super) field_value_types: BTreeMap<SlotId, TypeId>,
    loan_modes: BTreeMap<LoanRoleId, RefMode>,
    /// Direct slices of an owned sequence keep their bounds across captures.
    pub(super) direct_slices: BTreeMap<LoanRoleId, (SlotId, u64, u64)>,
    pub(crate) shared_slices: BTreeMap<LoanRoleId, (u64, u64)>,
    /// A single incoming grant establishes a default relative origin.
    parameter_origins: BTreeSet<LoanRoleId>,
    /// Offsets in a callee are relative to the views passed to that body.
    pub(super) view_scope: Option<BodyId>,
    pub(super) view_starts: BTreeMap<LoanRoleId, ViewStart>,
    /// The element type of each sequence and each reference to a sequence.
    pub(super) sequence_elements: BTreeMap<SlotId, TypeId>,
    /// Share the same set of constructors with later generic instantiations.
    pub(super) closure_candidates: Arc<super::prepare::ClosureCandidates>,
    env_parameter: Option<SlotId>,
    generator_internal: Option<GeneratorInternalRoles>,
    generator_frame: Option<GeneratorFrameSchema>,
    pub(super) resumes: BTreeMap<ProgramPoint, ResumeRoles>,
    variant_observations: Vec<VariantObservation>,
    /// Erased function values have a fixed coordinate after the enum and
    /// frame positions. A collection can hold several bodies at once and
    /// must never be given a single choice for its element family.
    pub(crate) callable_locals: BTreeMap<SlotId, LocalId>,
    frame_values: BTreeMap<SlotId, FrameValueSchema>,
    generator_frame_slots: BTreeSet<SlotId>,
    variant_position_by_slot: BTreeMap<SlotId, usize>,
    /// Nested enum and generator state observations, indexed by each ancestor.
    pub(super) nested_tags: BTreeMap<SlotId, Vec<(SlotId, usize)>>,
    variant_position_by_local: BTreeMap<LocalId, usize>,
    pub(super) boolean_slots: BTreeSet<SlotId>,
    pub(super) boolean_literals: BTreeMap<crate::ids::ConstantId, bool>,
    pub(super) counts: super::prepare::CountFacts,
    pub(super) constant_locals: BTreeMap<LocalId, u64>,
    /// Index values copied directly from a parameter in this body.
    pub(super) index_parameters: BTreeMap<LocalId, usize>,
    entry_state: AbstractState,
    exit_obligations: Vec<ExitObligation>,
    /// A root has no suspended caller to check restoration after a parameter moves.
    pub(super) root_targets: BTreeMap<SlotId, SlotId>,
    result_exit: Option<ResultExit>,
}

impl ContextShape {
    pub(super) fn prepare_scalar_facts(
        &self,
        session: &crate::mir::symbolic::Session,
        body: &TypedBody,
        types: &crate::types::TypeInterner,
        pool: &crate::mir::ConstantPool,
    ) -> Result<(), PrepareError> {
        if self.scalar_facts.get().is_none() {
            let scalar_facts = crate::mir::symbolic::prepare(
                session,
                body,
                types,
                pool,
                self.cleanup_sets(),
                self.intrinsic_kinds(),
            )
            .map_err(PrepareError::Symbolic)?;
            self.scalar_facts.get_or_init(|| scalar_facts);
        }
        Ok(())
    }

    pub(super) fn scalar_facts(&self) -> &crate::mir::symbolic::Facts {
        // Standalone transfers can use a manually built shape.
        static EMPTY: std::sync::LazyLock<crate::mir::symbolic::Facts> =
            std::sync::LazyLock::new(Default::default);
        self.scalar_facts.get().unwrap_or(&EMPTY)
    }

    /// Keep the prepared layout and rebuild the entry facts for a substitution.
    pub(super) fn into_builder(self) -> ContextShapeBuilder {
        ContextShapeBuilder {
            shape: self,
            parameters: Vec::new(),
        }
    }

    /// Start a test-friendly shape builder.
    pub fn builder() -> ContextShapeBuilder {
        ContextShapeBuilder::new()
    }

    /// Resolve an explicit cleanup set prepared for this context.
    pub fn cleanup_set(&self, id: crate::ids::CleanupSetId) -> Option<&CleanupSet> {
        self.layout.cleanup_sets.get(id)
    }

    /// All explicit cleanup sets prepared for this context.
    pub fn cleanup_sets(&self) -> &CleanupSetTable {
        &self.layout.cleanup_sets
    }

    /// Per parameter, whether a clear/length-changing operation can remove
    /// referent children without leaving per-child facts.
    pub fn parameter_clears_children(&self) -> &[bool] {
        &self.layout.parameter_clears_children
    }

    fn layout_mut(&mut self) -> &mut BodyLayout {
        Arc::make_mut(&mut self.layout)
    }

    /// Resolve a prepared place to its slot.
    pub fn place_slot(&self, place: PlaceId) -> Option<SlotId> {
        self.layout.place_slots.get(&place).copied()
    }

    /// The resolved value type of a prepared place, when preparation could
    /// determine it.
    ///
    /// For a projected place this is the type of the projected value, not the
    /// type of the base local. In particular a `Dereference` place resolves to
    /// the reference target type, and `Index`/`Subslice` resolve to the element
    /// type. Generic parameters are preserved rather than erased.
    pub fn place_value_type(&self, place: PlaceId) -> Option<TypeId> {
        self.layout.place_value_types.get(&place).copied()
    }

    /// Whether the projected value of a prepared place may be copied
    /// implicitly, when preparation could determine it.
    pub fn place_copyable(&self, place: PlaceId) -> Option<bool> {
        self.layout.place_copyable.get(&place).copied()
    }

    /// The coarse element-family metadata of an indexed prepared place.
    pub fn element_place(&self, place: PlaceId) -> Option<ElementPlace> {
        self.element_places.get(&place).copied()
    }

    /// Whether a prepared place belongs to an element family.
    pub fn is_element_place(&self, place: PlaceId) -> bool {
        self.element_places.contains_key(&place)
    }

    /// Whether a slot owns at least one prepared element place. This is the
    /// coarse aggregate-family role: all indices of the base share it.
    pub fn is_element_family_base(&self, slot: SlotId) -> bool {
        self.element_places
            .values()
            .any(|element| element.base == slot)
    }

    /// All prepared element places in place order.
    pub fn element_places(&self) -> &BTreeMap<PlaceId, ElementPlace> {
        &self.element_places
    }

    /// The prepared element child at one constant index of an array slot.
    pub fn element_child(&self, base: SlotId, index: u64) -> Option<SlotId> {
        self.element_slots().get(&(base, index)).copied()
    }

    pub(crate) fn element_summaries(
        &self,
        array: SlotId,
    ) -> Option<&BTreeMap<Vec<MemberStep>, SlotId>> {
        self.element_summaries
            .get(&array)
            .or_else(|| self.foreign_schema.as_ref()?.element_summaries.get(&array))
    }

    /// Match concrete fields to their summaries in a length-erased array.
    /// Sibling fields can have the same type but different effects.
    pub(super) fn element_summary_pairs(
        &self,
        item: SlotId,
        destination: &Self,
        array: SlotId,
    ) -> Vec<(SlotId, SlotId)> {
        self.projected_summary_pairs(item, destination, array, &[])
    }

    pub(super) fn projected_summary_pairs(
        &self,
        item: SlotId,
        destination: &Self,
        array: SlotId,
        prefix: &[MemberStep],
    ) -> Vec<(SlotId, SlotId)> {
        let Some(fields) = destination.element_summaries(array) else {
            return Vec::new();
        };
        let mut result = Vec::new();
        for (path, &target) in fields {
            if let Some(tail) = path.strip_prefix(prefix) {
                self.visit_member_sources(item, tail, &mut |source| result.push((source, target)));
            }
        }

        // A recursive array has the same member paths at each depth. Follow
        // the finite source layout until the next index is already erased.
        let Some(ty) = destination.array_type(array) else {
            return result;
        };
        let mut index = 0;
        while let Some(&(source, _)) = result.get(index) {
            index += 1;
            if self.array_type(source) != Some(ty) {
                continue;
            }
            for (path, &target) in fields {
                self.visit_array_members(source, path, &mut |field| result.push((field, target)));
            }
        }
        result
    }

    pub(super) fn summary_owner(&self, slot: SlotId) -> Option<SlotId> {
        self.summary_owners
            .get(&slot)
            .or_else(|| self.foreign_schema.as_ref()?.summary_owners.get(&slot))
            .copied()
    }

    /// Follow a member's ownership path even when a nested array has
    /// replaced its indexed fields with summary slots.
    pub(super) fn member_parent(&self, slot: SlotId) -> Option<SlotId> {
        self.field_parent(slot).or_else(|| self.summary_owner(slot))
    }

    pub(super) fn visit_member_sources(
        &self,
        source: SlotId,
        path: &[MemberStep],
        visit: &mut impl FnMut(SlotId),
    ) {
        match path {
            [] => visit(source),
            [MemberStep::Field(step), rest @ ..] => {
                if let Some(child) = self.field_child(source, *step) {
                    self.visit_member_sources(child, rest, visit);
                }
            }
            [MemberStep::Each, rest @ ..] => self.visit_array_members(source, rest, visit),
        }
    }

    pub(super) fn visit_array_members(
        &self,
        array: SlotId,
        path: &[MemberStep],
        visit: &mut impl FnMut(SlotId),
    ) {
        if let Some(fields) = self.element_summaries(array) {
            if let Some(&member) = fields.get(path) {
                visit(member);
            }
        } else {
            // An append beyond a prepared prefix can put a callback on
            // the handle. Erasing positions must include that tail too.
            if path.is_empty()
                && (self.field_children(array).is_empty() || self.positional_captures(array))
            {
                visit(array);
            }
            for &item in self.field_children(array) {
                self.visit_member_sources(item, path, visit);
            }
        }
    }

    pub(super) fn positional_captures(&self, slot: SlotId) -> bool {
        self.element_summaries(slot).is_none()
            && (self.env_fields().contains_key(&slot)
                || self
                    .foreign_schema
                    .as_ref()
                    .is_some_and(|s| s.env_fields().contains_key(&slot)))
    }

    pub(super) fn independent_place(&self, place: PlaceId) -> bool {
        self.member_kind(place) == MemberKind::Independent
    }

    pub(super) fn independent_type(&self, ty: TypeId) -> bool {
        self.member_kinds.get(&ty) == Some(&MemberKind::Independent)
    }

    pub(super) fn member_kind(&self, place: PlaceId) -> MemberKind {
        self.place_value_type(place)
            .and_then(|ty| self.member_kinds.get(&ty).copied())
            .unwrap_or(MemberKind::Opaque)
    }

    pub(super) fn accepts_member(&self, body: BodyId, parameter: usize) -> bool {
        self.foreign_schema
            .as_ref()
            .is_some_and(|schema| schema.member_parameters.contains(&(body, parameter)))
    }

    pub(super) fn indexed_field_path(
        &self,
        id: PlaceId,
        place: &Place,
    ) -> Option<(usize, Vec<FieldStep>)> {
        let array = self.element_place(id)?.base;
        if self.place_slot(id)? != array {
            return None;
        }
        let index = place
            .projections
            .iter()
            .rposition(|p| matches!(p, Projection::Index(_) | Projection::IndexCursor(_)))?;
        Some((index, Self::member_fields(&place.projections[index + 1..])?))
    }

    fn member_fields(tail: &[Projection]) -> Option<Vec<FieldStep>> {
        tail.iter()
            .map(|step| match *step {
                Projection::Field(id) => Some(FieldStep::Field(id)),
                Projection::TupleField(index) => Some(FieldStep::Tuple(index)),
                _ => None,
            })
            .collect()
    }

    /// A weak write cannot invalidate a capture or a completion summary.
    pub(super) fn contains_element_summary(&self, array: SlotId, path: &[FieldStep]) -> bool {
        if let Some(fields) = self.element_summaries(array) {
            let path: Vec<_> = path.iter().copied().map(MemberStep::Field).collect();
            return fields.iter().any(|(field, &holder)| {
                field.starts_with(&path)
                    // Untyped entries record an enclosing tag only.
                    && self.field_value_type(holder).is_some()
                    && self.slot_convention(holder) != Some(OwnershipConvention::Reference)
            });
        }
        self.field_children(array).iter().any(|&item| {
            self.is_element_slot(item)
                && !self.field_children(item).is_empty()
                && self.field_slot_relative(item, path).is_some_and(|slot| {
                    std::iter::once(slot)
                        .chain(self.field_descendants(slot))
                        .any(|child| {
                            (self.env_fields().contains_key(&child)
                                || self
                                    .foreign_schema
                                    .as_ref()
                                    .is_some_and(|schema| schema.env_fields().contains_key(&child)))
                                && !self.is_owned_array_slot(child)
                        })
                })
        })
    }

    /// All prepared constant-index element children keyed by array slot.
    pub fn element_slots(&self) -> &BTreeMap<(SlotId, u64), SlotId> {
        self.foreign_schema
            .as_ref()
            .map_or(&self.layout.element_slots, |schema| {
                &schema.layout.element_slots
            })
    }

    /// Whether a prepared slot is a constant-index element child.
    pub fn is_element_slot(&self, slot: SlotId) -> bool {
        self.field_path(slot)
            .and_then(|path| path.steps.last().and_then(|step| step.element()))
            .is_some()
    }

    /// The constant index and owning array slot of an element child.
    pub fn element_slot_index(&self, slot: SlotId) -> Option<(SlotId, u64)> {
        let path = self.field_path(slot)?;
        let index = path.steps.last()?.element()?;
        let array = if path.steps.len() <= 1 {
            path.base
        } else {
            let prefix = &path.steps[..path.steps.len() - 1];
            self.field_slot(path.base, prefix)?
        };
        Some((array, index))
    }

    /// Resolve a structural field path to its prepared child slot.
    pub fn field_slot(&self, base: SlotId, steps: &[FieldStep]) -> Option<SlotId> {
        let key = (base, steps.to_vec());
        self.layout
            .field_slots
            .get(&key)
            .or_else(|| self.foreign_schema.as_ref()?.layout.field_slots.get(&key))
            .copied()
    }

    /// Resolve a structural path relative to any aggregate slot.
    ///
    /// Unlike [`ContextShape::field_slot`], `base` may itself be a prepared
    /// field slot. The lookup first tries the exact `(base, steps)` index and
    /// then walks the declared child tree, so a nested aggregate reached by a
    /// reference (for example the target of `&mut settings.a`) exposes its own
    /// declared fields without requiring a separate root-relative key.
    pub fn field_slot_relative(&self, base: SlotId, steps: &[FieldStep]) -> Option<SlotId> {
        if steps.is_empty() {
            return Some(base);
        }
        if let Some(slot) = self.field_slot(base, steps) {
            return Some(slot);
        }
        let mut current = base;
        for step in steps {
            current = self.field_child(current, *step)?;
        }
        Some(current)
    }

    /// The structural path of a prepared field slot.
    pub fn field_path(&self, slot: SlotId) -> Option<&FieldPath> {
        self.layout
            .field_paths
            .get(&slot)
            .or_else(|| self.foreign_schema.as_ref()?.layout.field_paths.get(&slot))
    }

    /// Whether a slot is a prepared aggregate field (it has a structural path).
    pub fn is_field_slot(&self, slot: SlotId) -> bool {
        self.field_path(slot).is_some()
    }

    /// The immediate parent of a prepared field slot.
    ///
    /// The parent is either another field slot or the aggregate base slot.
    pub fn field_parent(&self, slot: SlotId) -> Option<SlotId> {
        self.layout
            .field_parent
            .get(&slot)
            .or_else(|| self.foreign_schema.as_ref()?.layout.field_parent.get(&slot))
            .copied()
    }

    /// The aggregate base slot that owns a prepared field slot.
    pub fn field_base(&self, slot: SlotId) -> Option<SlotId> {
        self.field_path(slot).map(|path| path.base)
    }

    /// The immediate prepared child fields of a slot in declaration order.
    pub fn field_children(&self, slot: SlotId) -> &[SlotId] {
        self.layout
            .field_children
            .get(&slot)
            .or_else(|| {
                self.foreign_schema
                    .as_ref()?
                    .layout
                    .field_children
                    .get(&slot)
            })
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// The immediate prepared child field at one structural step.
    pub fn field_child(&self, slot: SlotId, step: FieldStep) -> Option<SlotId> {
        self.field_children(slot).iter().copied().find(|child| {
            self.field_path(*child)
                .and_then(|path| path.steps.last().copied())
                == Some(step)
        })
    }

    pub(super) fn thread_contract(&self, slot: SlotId) -> super::thread::Contract {
        // A member summary is storage inside its array. The public contract
        // applies until selection exposes a concrete field of the item.
        let slot = self.summary_owner(slot).unwrap_or(slot);
        self.thread_slots
            .get(&slot)
            .or_else(|| self.foreign_schema.as_ref()?.thread_slots.get(&slot))
            .copied()
            .unwrap_or_default()
    }

    /// The resolved value type of a prepared field slot.
    pub fn field_value_type(&self, slot: SlotId) -> Option<TypeId> {
        self.field_value_types
            .get(&slot)
            .or_else(|| self.foreign_schema.as_ref()?.field_value_types.get(&slot))
            .copied()
    }

    /// Whether a prepared field slot is implicitly copyable.
    pub fn field_copyable(&self, slot: SlotId) -> Option<bool> {
        self.is_field_slot(slot)
            .then(|| self.slot_copyable(slot))
            .flatten()
    }

    /// The nearest variant selected by a prepared field slot's path.
    pub fn field_variant(&self, slot: SlotId) -> Option<VariantId> {
        self.field_path(slot).and_then(FieldPath::variant)
    }

    /// The immediate child fields that belong to one variant payload.
    pub fn variant_field_slots(&self, base: SlotId, variant: VariantId) -> Vec<SlotId> {
        self.field_children(base)
            .iter()
            .copied()
            .filter(|child| {
                self.field_path(*child)
                    .and_then(|path| path.steps.last().and_then(|step| step.variant()))
                    == Some(variant)
            })
            .collect()
    }

    /// Every descendant field slot of a base or field slot in preorder.
    pub fn field_descendants(&self, slot: SlotId) -> Vec<SlotId> {
        let mut result = Vec::new();
        self.collect_field_descendants(slot, &mut result);
        result
    }

    fn collect_field_descendants(&self, slot: SlotId, result: &mut Vec<SlotId>) {
        for child in self.field_children(slot) {
            result.push(*child);
            self.collect_field_descendants(*child, result);
        }
    }

    /// Every descendant field slot in postorder (children before parents).
    ///
    /// This is the drop order for a whole aggregate.
    pub fn field_descendants_postorder(&self, slot: SlotId) -> Vec<SlotId> {
        let mut result = Vec::new();
        self.collect_field_descendants_postorder(slot, &mut result);
        result
    }

    fn collect_field_descendants_postorder(&self, slot: SlotId, result: &mut Vec<SlotId>) {
        for child in self.field_children(slot) {
            self.collect_field_descendants_postorder(*child, result);
            result.push(*child);
        }
    }

    /// Match the prepared field slots below two aggregate bases by structural
    /// path. Both bases are expected to have the same declared shape.
    pub fn field_pairs(&self, source: SlotId, destination: SlotId) -> Vec<(SlotId, SlotId)> {
        let mut result = Vec::new();
        self.collect_field_pairs(source, destination, &mut result);
        result
    }

    fn collect_field_pairs(
        &self,
        source: SlotId,
        destination: SlotId,
        result: &mut Vec<(SlotId, SlotId)>,
    ) {
        for source_child in self.field_children(source) {
            let Some(steps) = self.relative_field_steps(source, *source_child) else {
                continue;
            };
            let mut destination_child = destination;
            let mut found = true;
            for step in &steps {
                match self.field_child(destination_child, *step) {
                    Some(child) => destination_child = child,
                    None => {
                        found = false;
                        break;
                    }
                }
            }
            if found {
                result.push((*source_child, destination_child));
                self.collect_field_pairs(*source_child, destination_child, result);
            }
        }
    }

    /// Slots replaced by a whole-value write. A generator's suspended
    /// locals can share roles with another instance and are handled separately.
    pub(crate) fn value_slots(&self, root: SlotId) -> impl Iterator<Item = SlotId> + '_ {
        let mut first = Some(root);
        let mut pending = Vec::new();
        std::iter::from_fn(move || {
            let slot = first.take().or_else(|| pending.pop())?;
            pending.extend(self.field_children(slot));
            pending.extend(self.env_field_slots(slot));
            Some(slot)
        })
    }

    /// The structural steps from one aggregate or field slot down to a child.
    pub fn relative_field_steps(&self, source: SlotId, child: SlotId) -> Option<Vec<FieldStep>> {
        let mut steps = Vec::new();
        let mut current = child;
        loop {
            let path = self.field_path(current)?;
            steps.push(*path.steps.last()?);
            let parent = self.field_parent(current)?;
            if parent == source {
                steps.reverse();
                return Some(steps);
            }
            current = parent;
        }
    }

    /// All prepared field slots in path order.
    pub fn field_paths(&self) -> &BTreeMap<SlotId, FieldPath> {
        &self.layout.field_paths
    }

    /// All prepared immediate field-child lists.
    pub fn field_children_map(&self) -> &BTreeMap<SlotId, Vec<SlotId>> {
        &self.layout.field_children
    }

    pub(crate) fn share_foreign_schema(&mut self, schema: Arc<ContextShape>) {
        self.foreign_schema = Some(schema);
    }

    /// A generic caller can acquire concrete fields after the common schema
    /// was built. Preserve those roles when a callee borrows the aggregate.
    pub(super) fn import_borrowed_layouts(
        &mut self,
        caller: &ContextShape,
        targets: impl IntoIterator<Item = SlotId>,
    ) {
        fn differs(callee: &ContextShape, caller: &ContextShape, slot: SlotId) -> bool {
            let children = caller.field_children(slot);
            let captures = caller.env_field_slots(slot);
            // An instantiated Array<T> can keep the same slots as its
            // generic declaration. A helper needs the concrete type to
            // distinguish this handle from a borrowed inner array.
            caller.array_slot(slot) != callee.array_slot(slot)
                || caller.sequence_element(slot) != callee.sequence_element(slot)
                || children != callee.field_children(slot)
                || captures != callee.env_field_slots(slot)
                || children
                    .iter()
                    .chain(captures)
                    .any(|&child| differs(callee, caller, child))
        }
        if targets.into_iter().any(|target| {
            caller.field_path(target) != self.field_path(target) || differs(self, caller, target)
        }) {
            self.merge_borrowed_layout(caller);
        }
    }

    pub(super) fn is_boolean_slot(&self, slot: SlotId) -> bool {
        self.boolean_slots.contains(&slot)
            || self
                .foreign_schema
                .as_ref()
                .is_some_and(|s| s.boolean_slots.contains(&slot))
    }

    pub(crate) fn merge_foreign_field_schema(&mut self, other: &ContextShape) {
        self.merge_borrowed_layout(other);
        if let Some(frame) = other.generator_frame_schema() {
            for &slot in frame.locals.values() {
                self.mark_frame_local(slot);
            }
        }
        self.layout_mut()
            .row_view_slots
            .extend(&other.layout.row_view_slots);
        self.direct_slices.extend(&other.direct_slices);
        // A returned borrow of an owned sequence keeps its absolute
        // start. Relative starts need the descriptor's translated snapshot.
        self.view_starts.extend(
            other
                .view_starts
                .iter()
                .filter(|(_, start)| matches!(start, ViewStart::Absolute(_))),
        );
    }

    fn merge_borrowed_layout(&mut self, other: &ContextShape) {
        let layout = Arc::make_mut(&mut self.layout);
        self.element_summaries
            .extend(other.element_summaries.clone());
        self.summary_owners.extend(&other.summary_owners);
        self.thread_slots.extend(&other.thread_slots);
        self.fixed_array_lengths.extend(&other.fixed_array_lengths);
        self.sequence_elements.extend(&other.sequence_elements);
        self.boolean_slots.extend(&other.boolean_slots);
        self.matrix_domain_loans.extend(&other.matrix_domain_loans);
        self.selected_row_loans.extend(&other.selected_row_loans);
        self.array_payload_borrows.extend(
            other
                .array_payload_borrows
                .iter()
                .map(|(loan, index)| (*loan, *index)),
        );
        for (key, slot) in &other.layout.field_slots {
            layout.field_slots.entry(key.clone()).or_insert(*slot);
        }
        for (slot, path) in &other.layout.field_paths {
            layout
                .field_paths
                .entry(*slot)
                .or_insert_with(|| path.clone());
        }
        for (parent, children) in &other.layout.field_children {
            layout.composite_slots.insert(*parent);
            let entry = layout.field_children.entry(*parent).or_default();
            for child in children {
                if !entry.contains(child) {
                    entry.push(*child);
                }
            }
        }
        for (slot, parent) in &other.layout.field_parent {
            layout.field_parent.entry(*slot).or_insert(*parent);
        }
        for (slot, ty) in &other.field_value_types {
            self.field_value_types.entry(*slot).or_insert(*ty);
        }
        for (key, slot) in &other.layout.element_slots {
            layout.element_slots.entry(*key).or_insert(*slot);
        }
        for (slot, footprint) in &other.layout.slot_footprints {
            layout
                .slot_footprints
                .entry(*slot)
                .or_insert_with(|| footprint.clone());
        }
        for (storage, allocation) in &other.layout.storage_allocations {
            layout
                .storage_allocations
                .entry(*storage)
                .or_insert(*allocation);
        }
        for (slot, copyable) in &other.layout.slot_copyable {
            layout.slot_copyable.entry(*slot).or_insert(*copyable);
        }
        for (slot, convention) in &other.layout.slot_conventions {
            layout.slot_conventions.entry(*slot).or_insert(*convention);
        }
        self.loan_modes
            .extend(other.loan_modes.iter().map(|(loan, mode)| (*loan, *mode)));
        self.literal_loans.extend(&other.literal_loans);
        layout
            .writable_slots
            .extend(other.layout.writable_slots.iter().copied());
        layout.capture_owners.extend(&other.layout.capture_owners);
        for (slot, fields) in &other.layout.env_field_slots {
            layout.composite_slots.insert(*slot);
            layout
                .env_field_slots
                .entry(*slot)
                .or_insert_with(|| fields.clone());
        }
        for (slot, role) in &other.layout.group_roles {
            layout.group_roles.entry(*slot).or_insert(*role);
        }
        layout.box_slots.extend(other.layout.box_slots.clone());
        layout
            .claim_slots
            .extend(other.layout.claim_slots.iter().copied());
        layout.array_slots.extend(other.layout.array_slots.clone());
        self.generator_frame_slots
            .extend(other.generator_frame_slots.iter().copied());
    }

    /// All prepared field value types.
    pub fn field_value_types(&self) -> &BTreeMap<SlotId, TypeId> {
        &self.field_value_types
    }

    /// Resolve a direct local to its slot.
    pub fn direct_local_slot(&self, local: LocalId) -> Option<SlotId> {
        self.layout.direct_local_slots.get(&local).copied()
    }

    /// Resolve a place, falling back to the direct-local mapping for an
    /// unprojected place.
    pub fn slot_for_place(&self, place_id: PlaceId, place: &Place) -> Option<SlotId> {
        self.place_slot(place_id).or_else(|| {
            if place.is_direct() {
                self.direct_local_slot(place.base)
            } else {
                None
            }
        })
    }

    /// Whether a slot is a prepared closure environment field.
    pub fn is_env_field(&self, slot: SlotId) -> bool {
        self.capture_owner(slot).is_some()
    }

    /// A capture can outlive its concrete layout when a callback is erased.
    pub(super) fn capture_owner(&self, slot: SlotId) -> Option<SlotId> {
        self.layout
            .capture_owners
            .get(&slot)
            .or_else(|| {
                self.foreign_schema
                    .as_ref()?
                    .layout
                    .capture_owners
                    .get(&slot)
            })
            .copied()
    }

    /// The capture field slot for a closure environment base slot.
    ///
    /// The slice follows capture order and includes the union of possible
    /// fields for an erased function value.
    pub fn env_field_slots(&self, slot: SlotId) -> &[SlotId] {
        self.layout
            .env_field_slots
            .get(&slot)
            .or_else(|| {
                self.foreign_schema
                    .as_ref()?
                    .layout
                    .env_field_slots
                    .get(&slot)
            })
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// The prepared capture field slot at one environment index.
    pub fn env_field_slot(&self, slot: SlotId, index: u32) -> Option<SlotId> {
        self.env_field_slots(slot).get(index as usize).copied()
    }

    /// The closure body environment parameter.
    pub fn env_parameter(&self) -> Option<SlotId> {
        self.env_parameter
    }

    /// The resolved field slot of a capture place, when the place is
    /// `env.*.i`.
    pub fn capture_field_slot(&self, place: PlaceId) -> Option<SlotId> {
        self.layout.capture_fields.get(&place)?;
        self.place_slot(place)
    }

    /// The environment base slot and field index of a capture place.
    pub fn capture_field(&self, place: PlaceId) -> Option<(SlotId, u32)> {
        self.layout.capture_fields.get(&place).copied()
    }

    /// All prepared environment field slots in base-slot order.
    pub fn env_fields(&self) -> &BTreeMap<SlotId, Vec<SlotId>> {
        &self.layout.env_field_slots
    }

    /// The ordered storage footprint of a slot.
    pub fn slot_footprint(&self, slot: SlotId) -> Option<&[StorageRoleId]> {
        self.layout
            .slot_footprints
            .get(&slot)
            .or_else(|| {
                self.foreign_schema
                    .as_ref()?
                    .layout
                    .slot_footprints
                    .get(&slot)
            })
            .map(Vec::as_slice)
    }

    /// The footprint or an empty slice when none was prepared.
    pub fn footprint(&self, slot: SlotId) -> &[StorageRoleId] {
        self.slot_footprint(slot).unwrap_or(&[])
    }

    /// The allocation that owns one storage role.
    pub fn storage_allocation(&self, storage: StorageRoleId) -> Option<AllocationRoleId> {
        self.layout
            .storage_allocations
            .get(&storage)
            .or_else(|| {
                self.foreign_schema
                    .as_ref()?
                    .layout
                    .storage_allocations
                    .get(&storage)
            })
            .copied()
    }

    /// The prepared creation-site origin of one storage role.
    pub fn storage_origin(&self, storage: StorageRoleId) -> Option<StorageOriginId> {
        self.origins.storage_origins.get(&storage).copied()
    }

    /// All prepared storage-role origins in role order.
    pub fn storage_origins(&self) -> &BTreeMap<StorageRoleId, StorageOriginId> {
        &self.origins.storage_origins
    }

    /// The storage origin of one prepared storage role.
    pub fn storage_origin_site(&self, origin: StorageOriginId) -> Option<&StorageOriginSite> {
        self.origins.storage_origin_sites.get(&origin)
    }

    /// Count the actual arguments at entry. A suspended lender in the
    /// caller is not another view passed to this function. Dropping one
    /// parameter later must not change the coordinates of a surviving one.
    pub(super) fn record_parameter_origins(
        &mut self,
        entry: &AbstractState,
        parameters: &[SlotId],
    ) {
        let mut roots = BTreeMap::<SlotId, BTreeSet<LoanRoleId>>::new();
        let mut no_default = BTreeSet::new();
        for may in entry.iter().filter_map(|(_, base)| base.may()) {
            let grants = may
                .iter()
                .filter_map(|fact| match *fact {
                    // An array parameter can hold its elements' loans on the
                    // root. Only a reference parameter defines a view origin.
                    MayFact::HeldBy(loan, holder, _)
                        if parameters.contains(&holder)
                            && self.slot_convention(holder)
                                == Some(OwnershipConvention::Reference) =>
                    {
                        Some(loan)
                    }
                    _ => None,
                })
                .collect::<BTreeSet<_>>();
            for fact in may {
                match *fact {
                    MayFact::Targets(loan, root) if grants.contains(&loan) => {
                        roots.entry(root).or_default().insert(loan);
                    }
                    // A missing descriptor cannot imply a zero offset.
                    MayFact::ViewOffset(loan, holder, scope, _)
                        if parameters.contains(&holder) && self.view_scope == Some(scope) =>
                    {
                        no_default.insert(loan);
                    }
                    _ => {}
                }
            }
        }
        for loans in roots.into_values() {
            if loans.len() == 1 {
                self.parameter_origins.extend(loans);
            } else {
                no_default.extend(loans);
            }
        }
        self.parameter_origins
            .retain(|loan| !no_default.contains(loan));
    }

    /// Snapshot the start before the source descriptor can be consumed.
    /// Keep an explicit unknown if any path lacks a known offset.
    pub(super) fn capture_view_start(
        &self,
        loan: LoanRoleId,
        holder: SlotId,
        parent: Option<SlotId>,
        may: &mut MaySet,
    ) {
        let (Some(scope), Some(start)) = (self.view_scope, self.view_starts.get(&loan)) else {
            return;
        };
        let lower = match *start {
            ViewStart::Relative(lower) => lower,
            ViewStart::RelativeIndex(local) => {
                let Some(lower) = self.constant_local(local) else {
                    return;
                };
                lower
            }
            _ => return,
        };
        let Some(offsets) = parent.and_then(|holder| self.view_offsets(holder, may)) else {
            may.insert(MayFact::ViewOffset(loan, holder, scope, None));
            return;
        };
        for start in offsets {
            may.insert(MayFact::ViewOffset(
                loan,
                holder,
                scope,
                start.checked_add(lower),
            ));
        }
    }

    /// A captured slice can originate in a different body. Its local
    /// indices are meaningful only at the original borrow site.
    pub(super) fn shared_slice_range(
        &self,
        loan: LoanRoleId,
        target: SlotId,
    ) -> Option<(u64, u64)> {
        if let Some(&range) = self.shared_slices.get(&loan) {
            return Some(range);
        }
        let &(owner, start, end) = self
            .direct_slices
            .get(&loan)
            .or_else(|| self.foreign_schema.as_ref()?.direct_slices.get(&loan))?;
        (owner == target).then_some((start, end))
    }

    /// Restoring a member needs one definite index on every path.
    pub(super) fn view_offset(&self, holder: SlotId, may: &MaySet) -> Option<u64> {
        let mut starts = self.view_offsets(holder, may)?.into_iter();
        let first = starts.next()?;
        starts.next().is_none().then_some(first)
    }

    pub(super) fn sequence_element(&self, slot: SlotId) -> Option<TypeId> {
        self.sequence_elements
            .get(&slot)
            .or_else(|| self.foreign_schema.as_ref()?.sequence_elements.get(&slot))
            .copied()
    }

    /// A reference to rows[i] can still target the whole table. Its
    /// column offset cannot identify a row in that coarser layout.
    fn absolute_view_start(&self, loan: LoanRoleId, holder: SlotId, may: &MaySet) -> Option<u64> {
        let start = self
            .view_starts
            .get(&loan)
            .or_else(|| self.foreign_schema.as_ref()?.view_starts.get(&loan));
        let Some(ViewStart::Absolute(start)) = start else {
            return None;
        };
        if let Some(element) = self.sequence_element(holder) {
            let target = |i| MayFact::Targets(loan, SlotId::from_u32(i));
            for fact in may.range(target(0)..=target(u32::MAX)) {
                if let MayFact::Targets(_, slot) = *fact {
                    if self.sequence_element(slot) != Some(element) {
                        return None;
                    }
                }
            }
        }
        Some(*start)
    }

    /// A loan's live parent chain describes access rights. Releasing an
    /// intermediate holder can shorten that chain, but cannot move the slice.
    /// Keep all possible starts or return unknown. Never truncate the set.
    pub(super) fn view_offsets(&self, holder: SlotId, may: &MaySet) -> Option<BTreeSet<u64>> {
        const MAX_STARTS: usize = 8;
        let mut starts = BTreeSet::new();
        for &fact in may {
            let MayFact::HeldBy(loan, slot, _) = fact else {
                continue;
            };
            if slot != holder {
                continue;
            }
            // A resume marker protects the frame. Only the reference
            // grant on this holder selects a position in the sequence.
            if may.targets(loan).next().is_none() && may.yielding_frames(loan).next().is_some() {
                continue;
            }
            let origin = self
                .shared_slices
                .get(&loan)
                .map(|&(offset, _)| offset)
                .or_else(|| self.parameter_origins.contains(&loan).then_some(0));
            if let Some(offset) = origin {
                // A projection can discard the physical origin of just
                // this descriptor while other holders keep the same grant.
                if view_snapshots(may, loan, holder).any(|(_, start)| start.is_none()) {
                    return None;
                }
                starts.insert(offset);
            } else {
                let mut captured = false;
                for (scope, value) in view_snapshots(may, loan, holder) {
                    if self.view_scope != Some(scope) {
                        return None;
                    }
                    starts.insert(value?);
                    captured = true;
                }
                if !captured {
                    starts.insert(self.absolute_view_start(loan, holder, may)?);
                }
            }
            if starts.len() > MAX_STARTS {
                return None;
            }
        }
        (!starts.is_empty()).then_some(starts)
    }

    /// The prepared creation-site origin of one loan role.
    pub fn loan_origin(&self, loan: LoanRoleId) -> Option<LoanOriginId> {
        self.origins.loan_origins.get(&loan).copied()
    }

    pub(super) fn array_borrow(&self, loan: LoanRoleId) -> Option<ArrayBorrow> {
        self.array_payload_borrows
            .get(&loan)
            .or_else(|| {
                self.foreign_schema
                    .as_ref()?
                    .array_payload_borrows
                    .get(&loan)
            })
            .copied()
    }

    pub(super) fn selects_array_payload(&self, loan: LoanRoleId, slot: SlotId) -> bool {
        self.is_owned_array_slot(slot)
            && self.array_borrow(loan).is_some_and(|borrow| {
                borrow.container.is_none() || borrow.container == self.array_type(slot)
            })
    }

    pub(super) fn is_selected_row_loan(&self, loan: LoanRoleId) -> bool {
        self.selected_row_loans.contains(&loan)
            || self
                .foreign_schema
                .as_ref()
                .is_some_and(|schema| schema.selected_row_loans.contains(&loan))
    }

    /// All prepared loan-role origins in role order.
    pub fn loan_origins(&self) -> &BTreeMap<LoanRoleId, LoanOriginId> {
        &self.origins.loan_origins
    }

    /// The site of one prepared loan origin.
    pub fn loan_origin_site(&self, origin: LoanOriginId) -> Option<&LoanOriginSite> {
        self.origins.loan_origin_sites.get(&origin)
    }

    /// All reserved field, element, and row selection roles in identity order.
    pub fn selections(&self) -> &BTreeMap<SelectionId, SelectionRecord> {
        &self.origins.selections
    }

    /// The reserved internal self-loan roles for a generator body.
    pub fn generator_internal_roles(&self) -> Option<&GeneratorInternalRoles> {
        self.generator_internal.as_ref()
    }

    /// The reserved internal self-loan role, when this is a generator body.
    pub fn generator_internal_loan(&self) -> Option<LoanRoleId> {
        self.generator_internal.map(|roles| roles.loan)
    }

    /// Whether `loan` is a generator's persistent internal self-loan.
    ///
    /// One static role is reused by every live instance of a generator body.
    /// Callers that follow a holder must therefore keep the holder instance
    /// separate instead of letting the shared role gather every sibling frame.
    pub fn is_generator_internal_loan(&self, loan: LoanRoleId) -> bool {
        self.generator_internal_loan() == Some(loan)
            || self
                .frame_values
                .values()
                .any(|schema| schema.internal == loan)
            || self
                .loan_origin(loan)
                .and_then(|origin| self.loan_origin_site(origin))
                .is_some_and(|site| matches!(site, LoanOriginSite::GeneratorInternal(_)))
    }

    /// The prepared frame schema of a generator body.
    pub fn generator_frame_schema(&self) -> Option<&GeneratorFrameSchema> {
        self.generator_frame.as_ref()
    }

    /// The reserved yielded-loan roles at a resume site.
    pub fn resume_roles(&self, point: ProgramPoint) -> Option<&ResumeRoles> {
        self.resumes.get(&point)
    }

    /// The reserved yielded-loan role at a resume site.
    pub fn resume_loan(&self, point: ProgramPoint) -> Option<LoanRoleId> {
        self.resume_roles(point).map(|roles| roles.loan)
    }

    /// The generator body resumed at a call site, when preparation resolved it.
    pub fn resume_generator(&self, point: ProgramPoint) -> Option<BodyId> {
        self.resume_roles(point).and_then(|roles| roles.generator)
    }

    /// The frame storage footprint of a slot.
    ///
    /// Generator frame slots use the ordinary slot footprint; the dedicated
    /// accessor documents that uses which need the frame's inline storage roles
    /// (for example `NeedsAddress` on the persistent internal loan).
    pub fn frame_storage_roles(&self, slot: SlotId) -> &[StorageRoleId] {
        self.footprint(slot)
    }

    /// All prepared resume roles in program-point order.
    pub fn resume_loans(&self) -> &BTreeMap<ProgramPoint, ResumeRoles> {
        &self.resumes
    }

    /// The prepared borrow roles for a program point.
    pub fn borrow_roles(&self, point: ProgramPoint) -> Option<&BorrowRoles> {
        self.layout.borrows.get(&point)
    }

    /// Alias for [`ContextShape::borrow_roles`].
    pub fn borrow(&self, point: ProgramPoint) -> Option<&BorrowRoles> {
        self.borrow_roles(point)
    }

    /// The reference mode prepared for a borrow program point.
    pub fn borrow_mode(&self, point: ProgramPoint) -> Option<RefMode> {
        self.layout.borrow_modes.get(&point).copied()
    }

    /// The reference mode prepared for a reserved loan role.
    pub fn loan_mode(&self, loan: LoanRoleId) -> Option<RefMode> {
        self.loan_modes
            .get(&loan)
            .or_else(|| self.foreign_schema.as_ref()?.loan_modes.get(&loan))
            .copied()
    }

    /// The aggregate field selector of a prepared borrow loan.
    pub fn loan_field(&self, loan: LoanRoleId) -> Option<usize> {
        self.layout
            .borrows
            .values()
            .find(|roles| roles.loan == loan)
            .and_then(|roles| roles.field)
    }

    /// Whether a slot was prepared as copyable.
    pub fn slot_copyable(&self, slot: SlotId) -> Option<bool> {
        self.layout
            .slot_copyable
            .get(&slot)
            .or_else(|| {
                self.foreign_schema
                    .as_ref()?
                    .layout
                    .slot_copyable
                    .get(&slot)
            })
            .copied()
    }

    /// Whether a slot was prepared with write authority.
    ///
    /// This records binding mutability for a local. It lets a `Store` overwrite
    /// an initialized mutable binding or reused temporary even when a branch
    /// join has dropped the `CanWrite` guarantee.
    pub fn slot_writable(&self, slot: SlotId) -> bool {
        self.layout.writable_slots.contains(&slot)
            || self
                .foreign_schema
                .as_ref()
                .is_some_and(|schema| schema.layout.writable_slots.contains(&slot))
    }

    /// The prepared ownership convention of a slot.
    pub fn slot_convention(&self, slot: SlotId) -> Option<OwnershipConvention> {
        self.layout
            .slot_conventions
            .get(&slot)
            .or_else(|| {
                self.foreign_schema
                    .as_ref()?
                    .layout
                    .slot_conventions
                    .get(&slot)
            })
            .copied()
    }

    /// The prepared analysis kind of one intrinsic call site.
    ///
    /// Preparation records this from the explicit intrinsic registry. A
    /// single-body analysis that was not prepared through a `Definitions`
    /// instance falls back to the standard registry in the solver.
    pub fn intrinsic_kind(&self, point: ProgramPoint) -> Option<IntrinsicKind> {
        self.layout.intrinsic_kinds.get(&point).copied()
    }

    /// All prepared intrinsic call kinds in program-point order.
    pub fn intrinsic_kinds(&self) -> &BTreeMap<ProgramPoint, IntrinsicKind> {
        &self.layout.intrinsic_kinds
    }

    /// Array length before a local edit with a known position.
    pub(crate) fn array_edit_lengths(&self) -> &BTreeMap<ProgramPoint, u64> {
        &self.layout.array_edit_lengths
    }

    /// The reserved matrix roles at one intrinsic call site.
    pub fn matrix_roles(&self, point: ProgramPoint) -> Option<&MatrixRoles> {
        self.layout.matrix_roles.get(&point)
    }

    /// All reserved matrix roles in program-point order.
    pub fn matrix_roles_map(&self) -> &BTreeMap<ProgramPoint, MatrixRoles> {
        &self.layout.matrix_roles
    }

    /// The fixed group-role index of one prepared group slot.
    pub fn group_role(&self, slot: SlotId) -> Option<GroupRoleId> {
        self.layout
            .group_roles
            .get(&slot)
            .or_else(|| self.foreign_schema.as_ref()?.layout.group_roles.get(&slot))
            .copied()
    }

    /// All prepared group-role assignments in slot order.
    pub fn group_roles(&self) -> &BTreeMap<SlotId, GroupRoleId> {
        &self.layout.group_roles
    }

    /// The `Option::None` variant of a `take_row` result slot.
    ///
    /// The switch transfer uses this to apply proven-empty elimination on the
    /// exhaustion edge without consulting classifier parity or loop counters.
    pub fn take_none_variant(&self, slot: SlotId) -> Option<VariantId> {
        self.layout.take_none_variants.get(&slot).copied()
    }

    /// All `take_row` result slots with their `Option::None` variant.
    pub fn take_none_variants(&self) -> &BTreeMap<SlotId, VariantId> {
        &self.layout.take_none_variants
    }

    /// The residual source group slot for one `take_row` result.
    pub fn take_residual_slot(&self, result: SlotId) -> Option<SlotId> {
        self.layout.take_residual_slots.get(&result).copied()
    }

    /// All `take_row` result-to-residual slot mappings.
    pub fn take_residual_slots(&self) -> &BTreeMap<SlotId, SlotId> {
        &self.layout.take_residual_slots
    }

    /// A local whose every write installs the same Boolean constant.
    ///
    /// This is purely a control-flow refinement for a literal condition such as
    /// `while (true)`. It is not a loop-counter or arithmetic theorem.
    pub fn branch_constant(&self, local: LocalId) -> Option<bool> {
        self.layout.branch_constants.get(&local).copied()
    }

    pub(super) fn known_boolean(&self, operand: crate::mir::Operand) -> Option<bool> {
        match operand {
            crate::mir::Operand::Local(local) => self.branch_constant(local),
            crate::mir::Operand::Constant(id) => self.boolean_literals.get(&id).copied(),
        }
    }

    /// Record the reference mode of a loan role imported across a call
    /// boundary. Imported caller loans are not part of the callee's prepared
    /// borrow table, so their mode must travel with the callee context shape.
    pub fn record_loan_mode(&mut self, loan: LoanRoleId, mode: RefMode) {
        self.loan_modes.insert(loan, mode);
    }

    /// All locals with a proven Boolean branch value.
    pub fn branch_constants(&self) -> &BTreeMap<LocalId, bool> {
        &self.layout.branch_constants
    }

    /// The provable integer constant held by a local, when preparation proved
    /// that every write installs the same value.
    pub fn constant_local(&self, local: LocalId) -> Option<u64> {
        self.constant_locals.get(&local).copied()
    }

    /// All provable integer-constant locals in the prepared body.
    pub fn constant_locals(&self) -> &BTreeMap<LocalId, u64> {
        &self.constant_locals
    }

    /// The reserved slice split roles at one intrinsic call site.
    pub fn split_at_roles(&self, point: ProgramPoint) -> Option<&SplitAtRoles> {
        self.layout.split_at_roles.get(&point)
    }

    /// All reserved slice split role sets in program-point order.
    pub fn split_at_roles_map(&self) -> &BTreeMap<ProgramPoint, SplitAtRoles> {
        &self.layout.split_at_roles
    }

    /// Whether a slot is a split result tuple temporary.
    pub fn is_split_at_result(&self, slot: SlotId) -> bool {
        self.layout.split_at_result_slots.contains(&slot)
    }

    /// All split result tuple slots in canonical order.
    pub fn split_at_result_slots(&self) -> &BTreeSet<SlotId> {
        &self.layout.split_at_result_slots
    }

    /// Whether a loan role was reserved as a source-domain loan.
    pub fn is_matrix_domain_loan(&self, loan: LoanRoleId) -> bool {
        self.matrix_domain_loans.contains(&loan)
            || self
                .foreign_schema
                .as_ref()
                .is_some_and(|schema| schema.matrix_domain_loans.contains(&loan))
    }

    /// Whether a loan role was reserved as an element-child loan.
    pub fn is_matrix_element_loan(&self, loan: LoanRoleId) -> bool {
        self.layout
            .matrix_roles
            .values()
            .any(|roles| roles.element_loans.contains(&loan))
    }

    /// Whether a prepared slot has a matrix value type.
    pub fn is_matrix_slot(&self, slot: SlotId) -> bool {
        self.layout.matrix_slots.contains(&slot)
    }

    /// Whether a prepared slot has a row-view value type.
    pub fn is_row_view_slot(&self, slot: SlotId) -> bool {
        self.layout.row_view_slots.contains(&slot)
            || self
                .foreign_schema
                .as_ref()
                .is_some_and(|schema| schema.layout.row_view_slots.contains(&slot))
    }

    /// A cell and its group share a slot, but only the group owns the
    /// domain loan. A move of the whole view can transfer that loan.
    pub(super) fn is_row_member(&self, slot: SlotId, place: PlaceId) -> bool {
        self.is_row_view_slot(slot)
            && !self
                .place_value_type(place)
                .is_some_and(|ty| self.row_view_types.contains(&ty))
    }

    /// All matrix slots in canonical order.
    pub fn matrix_slots(&self) -> &BTreeSet<SlotId> {
        &self.layout.matrix_slots
    }

    /// All row-view slots in canonical order.
    pub fn row_view_slots(&self) -> &BTreeSet<SlotId> {
        &self.layout.row_view_slots
    }

    /// Whether a prepared slot holds an owned `Array` handle whose backing
    /// cells are separate from the handle value.
    pub fn is_owned_array_slot(&self, slot: SlotId) -> bool {
        self.array_depth(slot) > 0
    }

    fn array_slot(&self, slot: SlotId) -> Option<&ArraySlot> {
        self.layout
            .array_slots
            .get(&slot)
            .or_else(|| self.foreign_schema.as_ref()?.layout.array_slots.get(&slot))
    }

    pub(super) fn array_depth(&self, slot: SlotId) -> u32 {
        self.array_slot(slot).map_or(0, |array| array.depth)
    }

    /// Paths begin at an element of this array. A path without a
    /// selector denotes the element itself, as in Array<Array<T>>.
    pub(crate) fn array_paths(&self, slot: SlotId) -> &[Vec<MemberStep>] {
        self.array_slot(slot)
            .map_or(&[], |array| &array.paths.arrays)
    }

    pub(super) fn callback_paths(&self, slot: SlotId) -> &[Vec<MemberStep>] {
        self.array_slot(slot)
            .map_or(&[], |array| &array.paths.callbacks)
    }

    pub(super) fn reference_paths(&self, slot: SlotId) -> &[Vec<MemberStep>] {
        self.array_slot(slot)
            .map_or(&[], |array| &array.paths.references)
    }

    pub(super) fn grant_paths(&self, slot: SlotId) -> impl Iterator<Item = &[MemberStep]> {
        self.array_paths(slot)
            .iter()
            .chain(self.callback_paths(slot))
            .chain(self.reference_paths(slot))
            .map(Vec::as_slice)
            .chain(
                self.array_paths(slot)
                    .iter()
                    .flat_map(|path| (0..path.len()).map(move |len| &path[..len])),
            )
    }

    pub(super) fn array_path_count(&self, slot: SlotId) -> u32 {
        self.array_slot(slot)
            .map_or(0, |array| 1 + array.paths.arrays.len() as u32)
    }

    pub(crate) fn nested_arrays(&self) -> impl Iterator<Item = SlotId> + '_ {
        self.layout
            .array_slots
            .iter()
            .filter_map(|(&slot, array)| (!array.paths.arrays.is_empty()).then_some(slot))
    }

    pub(super) fn array_layout_type(&self, slot: SlotId) -> Option<TypeId> {
        self.array_slot(slot)?.ty
    }

    pub(super) fn array_type(&self, slot: SlotId) -> Option<TypeId> {
        self.array_slot(slot).filter(|a| a.depth > 0)?.ty
    }

    pub(super) fn fixed_array_length(&self, slot: SlotId) -> Option<u64> {
        self.fixed_array_lengths
            .get(&slot)
            .or_else(|| self.foreign_schema.as_ref()?.fixed_array_lengths.get(&slot))
            .copied()
    }

    /// Whether moving the enclosing value leaves this field in an array allocation.
    pub fn in_owned_array_payload(&self, mut slot: SlotId) -> bool {
        while let Some(parent) = self.field_parent(slot) {
            if self.is_element_slot(slot) && self.is_owned_array_slot(parent) {
                return true;
            }
            slot = parent;
        }
        false
    }

    /// All prepared variant-carrier observation positions in position order.
    pub fn variant_observations(&self) -> &[VariantObservation] {
        &self.variant_observations
    }

    /// Number of fixed variant observation positions.
    pub fn variant_position_count(&self) -> usize {
        self.variant_observations.len()
    }

    pub(super) fn callable_position(&self, slot: SlotId) -> Option<usize> {
        self.callable_locals
            .keys()
            .position(|s| *s == slot)
            .map(|index| self.variant_position_count() + index)
    }

    /// The fixed observation position of a carrier slot.
    pub fn variant_position_for_slot(&self, slot: SlotId) -> Option<usize> {
        self.variant_position_by_slot.get(&slot).copied()
    }

    /// The fixed observation position of a carrier local.
    pub fn variant_position_for_local(&self, local: LocalId) -> Option<usize> {
        self.variant_position_by_local.get(&local).copied()
    }

    /// The fixed label set of one observation position.
    pub fn variant_labels(&self, position: usize) -> &[ObservationLabel] {
        self.variant_observations
            .get(position)
            .map(|observation| observation.labels.as_slice())
            .unwrap_or(&[])
    }

    /// The canonical entry key for this shape.
    ///
    /// A context with fixed positions starts with every carrier `Inactive`.
    /// A context without positions keeps the historical empty key.
    pub fn entry_partition_key(&self) -> PartitionKey {
        PartitionKey::from_positional(std::iter::repeat_n(
            ObservationLabel::Inactive,
            self.variant_position_count() + self.callable_locals.len(),
        ))
    }

    /// Canonicalize a key for this shape.
    ///
    /// Keys of the right width keep their labels, empty keys become all
    /// `Inactive`, and keys of a foreign width become all `Inactive`.
    pub fn canonical_partition_key(&self, key: &PartitionKey) -> PartitionKey {
        key.padded_for_width(self.variant_position_count() + self.callable_locals.len())
    }

    pub(super) fn observe_field_tag(
        &mut self,
        slot: SlotId,
        labels: Vec<ObservationLabel>,
    ) -> usize {
        if let Some(&position) = self.variant_position_by_slot.get(&slot) {
            return position;
        }
        self.push_observation(None, slot, labels)
    }

    fn push_observation(
        &mut self,
        local: Option<LocalId>,
        slot: SlotId,
        labels: Vec<ObservationLabel>,
    ) -> usize {
        let position = self.variant_observations.len();
        self.variant_observations.push(VariantObservation::new(
            local.unwrap_or_else(|| LocalId::from_u32(u32::MAX)),
            slot,
            position,
            labels,
        ));
        self.variant_position_by_slot.insert(slot, position);
        let mut current = slot;
        while let Some(parent) = self.field_parent(current) {
            self.nested_tags
                .entry(parent)
                .or_default()
                .push((slot, position));
            current = parent;
        }
        if let Some(local) = local {
            self.variant_position_by_local.insert(local, position);
        }
        position
    }

    /// Install one generator-frame value observation on `slot`.
    ///
    /// The observation position is appended after every already prepared
    /// carrier position. Existing entry keys are widened with `Inactive` so a
    /// frame that has not been constructed yet never claims an initial or
    /// suspended state.
    pub fn add_frame_value(&mut self, local: LocalId, slot: SlotId, schema: FrameValueSchema) {
        self.add_frame_value_inner(Some(local), slot, schema);
    }

    /// Install one generator-frame value observation on a prepared structural
    /// slot that is not itself a direct local (for example a generic struct
    /// field instantiated with a generator type).
    pub fn add_frame_value_slot(&mut self, slot: SlotId, schema: FrameValueSchema) {
        self.add_frame_value_inner(None, slot, schema);
    }

    fn add_frame_value_inner(
        &mut self,
        local: Option<LocalId>,
        slot: SlotId,
        mut schema: FrameValueSchema,
    ) {
        if self.frame_values.contains_key(&slot) {
            return;
        }
        let position = self.push_observation(local, slot, schema.labels.clone());
        schema.position = position;
        let entries: Vec<(PartitionKey, BaseState)> = self
            .entry_state
            .iter()
            .map(|(key, base)| (key.clone(), base.clone()))
            .collect();
        let mut widened = AbstractState::new();
        for (key, base) in entries {
            let mut labels = key.labels().to_vec();
            labels.insert(position, ObservationLabel::Inactive);
            widened.insert(PartitionKey::positional(labels), base);
        }
        self.entry_state = widened;
        self.frame_values.insert(slot, schema);
    }

    pub(super) fn mark_frame_local(&mut self, slot: SlotId) {
        self.layout_mut().frame_locals.insert(slot);
    }

    /// A borrow can reach an inner generator even when this body only
    /// sees the frame through a generic reference.
    pub(super) fn is_frame_local(&self, slot: SlotId) -> bool {
        self.foreign_schema.as_ref().is_some_and(|schema| {
            schema
                .layout
                .frame_locals
                .contains(self.field_base(slot).unwrap_or(slot))
        })
    }

    /// The prepared frame-value schema of a frame slot.
    pub fn frame_value(&self, slot: SlotId) -> Option<&FrameValueSchema> {
        self.frame_values.get(&slot)
    }

    /// All prepared frame-value schemas in slot order.
    pub fn frame_values(&self) -> &BTreeMap<SlotId, FrameValueSchema> {
        &self.frame_values
    }

    /// The frame-value schema that owns a body slot, directly or as a child.
    pub fn frame_value_owner(&self, slot: SlotId) -> Option<&FrameValueSchema> {
        self.frame_values.get(&slot).or_else(|| {
            self.frame_values
                .values()
                .find(|schema| schema.child_slots.contains(&slot))
        })
    }

    /// The fixed observation position of a frame value.
    pub fn frame_state_position(&self, slot: SlotId) -> Option<usize> {
        self.frame_values.get(&slot).map(|schema| schema.position)
    }

    /// The inline body child slots of one frame value.
    pub fn frame_child_slots(&self, slot: SlotId) -> &[SlotId] {
        self.frame_values
            .get(&slot)
            .map(|schema| schema.child_slots.as_slice())
            .unwrap_or(&[])
    }

    /// The inline body storage roles of one frame value.
    pub fn frame_child_storage(&self, slot: SlotId) -> &[StorageRoleId] {
        self.frame_values
            .get(&slot)
            .map(|schema| schema.child_storage.as_slice())
            .unwrap_or(&[])
    }

    /// Whether `candidate` is a body cell stored inline in `frame`.
    pub fn frame_contains_slot(&self, frame: SlotId, candidate: SlotId) -> bool {
        self.frame_values
            .get(&frame)
            .is_some_and(|schema| schema.child_slots.contains(&candidate))
    }

    /// Every storage role stored inline in a frame value.
    pub fn frame_storage_subtree(&self, frame: SlotId) -> Vec<StorageRoleId> {
        let mut storage = self.frame_child_storage(frame).to_vec();
        for slot in self.frame_child_slots(frame) {
            for role in self.footprint(*slot) {
                if !storage.contains(role) {
                    storage.push(*role);
                }
            }
        }
        storage
    }

    /// Every prepared slot stored inline in a frame value, including nested
    /// fields and closure environment fields.
    pub fn frame_storage_subtree_slots(&self, frame: SlotId) -> Vec<SlotId> {
        let mut output = Vec::new();
        self.walk_storage(self.frame_child_slots(frame).to_vec(), |slot| {
            output.push(slot)
        });
        output
    }

    /// Collect the whole subtree once when a check queries many slots.
    pub(super) fn storage_members(&self, root: SlotId) -> RoleMask<SlotId> {
        self.walk_storage(vec![root], |_| {})
    }

    fn walk_storage(
        &self,
        mut stack: Vec<SlotId>,
        mut visit: impl FnMut(SlotId),
    ) -> RoleMask<SlotId> {
        let mut seen = RoleMask::default();
        while let Some(slot) = stack.pop() {
            if !seen.insert(slot) {
                continue;
            }
            visit(slot);
            if !self.storage_leaf(slot) {
                stack.extend(self.storage_children(slot));
            }
        }
        seen
    }

    fn storage_children(&self, slot: SlotId) -> impl Iterator<Item = SlotId> + '_ {
        self.field_children(slot)
            .iter()
            .chain(self.env_field_slots(slot))
            .chain(self.frame_child_slots(slot))
            .copied()
    }

    /// Rule out descendants before looking up individual child lists.
    pub(super) fn storage_leaf(&self, slot: SlotId) -> bool {
        !self.layout.composite_slots.contains(slot)
            && !self
                .foreign_schema
                .as_ref()
                .is_some_and(|schema| schema.layout.composite_slots.contains(slot))
            && !self.frame_values.contains_key(&slot)
    }

    /// Whether `candidate` is `root`, a prepared field/environment descendant,
    /// or a generator-frame inline child of `root`.
    pub fn is_in_storage_subtree(&self, candidate: SlotId, root: SlotId) -> bool {
        if candidate == root {
            return true;
        }
        if self.storage_leaf(root) {
            return false;
        }
        let mut stack = Vec::new();
        let mut seen = RoleMask::default();
        let mut slot = root;
        loop {
            for child in self.storage_children(slot) {
                if child == candidate {
                    return true;
                }
                if !self.storage_leaf(child) && seen.insert(child) {
                    stack.push(child);
                }
            }
            let Some(next) = stack.pop() else { break };
            slot = next;
        }
        false
    }

    /// The prepared entry state for this context.
    pub fn entry_state(&self) -> &AbstractState {
        &self.entry_state
    }

    /// The field slots that are definitely initialized for an entry parameter.
    ///
    /// Records and tuples initialize every declared field recursively. An enum
    /// parameter may be any variant, so its variant payload fields are left
    /// unknown and only the whole package is assumed full.
    fn initialized_fields(&self, slot: SlotId) -> Vec<SlotId> {
        let mut result = Vec::new();
        let mut stack = vec![slot];
        while let Some(parent) = stack.pop() {
            if let Some(children) = self.layout.field_children.get(&parent) {
                if children.iter().all(|child| {
                    self.layout
                        .field_paths
                        .get(child)
                        .and_then(|path| path.steps.last())
                        .is_some_and(|step| step.variant().is_some())
                }) {
                    continue;
                }
                for child in children {
                    result.push(*child);
                    stack.push(*child);
                }
            }
        }
        result
    }

    /// Initial loans belong only to the root context. Recursive calls receive
    /// their own argument facts from the ordinary call boundary.
    pub(super) fn bind_root_inputs(
        &mut self,
        inputs: &ContextShape,
        loans: Vec<(SlotId, SlotId, BorrowRoles)>,
    ) {
        for (holder, target, roles) in loans {
            let writable = inputs.loan_mode(roles.loan) == Some(RefMode::Exclusive);
            if writable {
                self.root_targets.insert(holder, target);
            }
            let fields = inputs.initialized_fields(target);
            for base in self.entry_state.values_mut() {
                let BaseState::Reachable { may, must } = base else {
                    continue;
                };
                roles.grant_external(holder, target, may, must);
                if writable {
                    // As for a caller's owned local, a move through this
                    // loan transfers the value and leaves a vacant target.
                    must.extend([MustFact::owns(target), MustFact::can_write(target)]);
                }
                for &child in &fields {
                    must.extend([MustFact::field_full(child), MustFact::can_read(child)]);
                    must.extend(
                        inputs
                            .footprint(child)
                            .iter()
                            .copied()
                            .map(MustFact::valid_storage),
                    );
                }
            }
        }
        self.entry_state.normalize();
    }

    pub(super) fn literal_facts(&self) -> impl Iterator<Item = MustFact> {
        self.literal_pool
            .into_iter()
            .flat_map(|(slot, storage, _)| {
                [
                    MustFact::full(slot),
                    MustFact::can_read(slot),
                    MustFact::valid_storage(storage),
                ]
            })
    }

    pub(super) fn is_literal_target(&self, slot: SlotId) -> bool {
        self.literal_pool.is_some_and(|(s, _, _)| s == slot)
    }

    pub(super) fn is_literal_loan(&self, loan: LoanRoleId) -> bool {
        self.literal_loans.contains(&loan)
            || self
                .foreign_schema
                .as_ref()
                .is_some_and(|s| s.literal_loans.contains(&loan))
    }

    /// The prepared exit obligations.
    pub fn exit_obligations(&self) -> &[ExitObligation] {
        &self.exit_obligations
    }

    /// The fixed `Ok`/`Err` return variants, when this body returns `Result`.
    pub fn result_exit(&self) -> Option<ResultExit> {
        self.result_exit
    }

    /// All prepared place-to-slot mappings in key order.
    pub fn places(&self) -> &BTreeMap<PlaceId, SlotId> {
        &self.layout.place_slots
    }

    /// All prepared place value types in place order.
    pub fn place_value_types(&self) -> &BTreeMap<PlaceId, TypeId> {
        &self.layout.place_value_types
    }

    /// All prepared direct-local-to-slot mappings in key order.
    pub fn direct_locals(&self) -> &BTreeMap<LocalId, SlotId> {
        &self.layout.direct_local_slots
    }

    /// All prepared slot footprints in key order.
    pub fn slot_footprints(&self) -> &BTreeMap<SlotId, Vec<StorageRoleId>> {
        &self.layout.slot_footprints
    }

    /// All prepared borrow roles in program-point order.
    pub fn borrows(&self) -> &BTreeMap<ProgramPoint, BorrowRoles> {
        &self.layout.borrows
    }

    /// All prepared storage-to-allocation mappings in role order.
    pub fn storage_allocations(&self) -> &BTreeMap<StorageRoleId, AllocationRoleId> {
        &self.layout.storage_allocations
    }

    /// All prepared loan modes in loan-role order.
    pub fn loan_modes(&self) -> &BTreeMap<LoanRoleId, RefMode> {
        &self.loan_modes
    }

    /// All slots with prepared write authority in canonical order.
    pub fn writable_slots(&self) -> &BTreeSet<SlotId> {
        &self.layout.writable_slots
    }

    /// Whether a slot was prepared as a compiler temporary.
    ///
    /// A shared-reference argument passed from a binding is a copy and leaves
    /// the caller binding as a survivor. A shared-reference argument passed
    /// from a temporary is consumed with the call and must not survive as a
    /// phantom holder.
    pub fn slot_is_temporary(&self, slot: SlotId) -> bool {
        self.layout.temporary_slots.contains(&slot)
    }

    /// Whether a slot stores a compiler callable-environment handle.
    pub fn is_callable_environment_slot(&self, slot: SlotId) -> bool {
        self.layout.callable_environment_slots.contains(&slot)
    }

    /// Whether a slot stores a box handle whose payload is indirect.
    pub fn is_box_slot(&self, slot: SlotId) -> bool {
        self.box_chain(slot).is_some()
    }

    pub(super) fn box_chain(&self, slot: SlotId) -> Option<&[TypeId]> {
        self.layout
            .box_slots
            .get(&slot)
            .or_else(|| self.foreign_schema.as_ref()?.layout.box_slots.get(&slot))
            .map(Vec::as_slice)
    }

    pub fn is_claim_slot(&self, slot: SlotId) -> bool {
        self.layout.claim_slots.contains(&slot)
            || self
                .foreign_schema
                .as_ref()
                .is_some_and(|schema| schema.layout.claim_slots.contains(&slot))
    }

    /// Whether a slot stores a generator frame, directly or behind a box.
    pub fn is_generator_frame_slot(&self, slot: SlotId) -> bool {
        self.generator_frame_slots.contains(&slot)
            || self
                .foreign_schema
                .as_ref()
                .is_some_and(|schema| schema.generator_frame_slots.contains(&slot))
    }

    /// Mark a prepared structural slot as carrying a generator frame value.
    pub fn mark_generator_frame_slot(&mut self, slot: SlotId) {
        self.generator_frame_slots.insert(slot);
    }

    /// All prepared generator frame slots.
    pub fn generator_frame_slots(&self) -> &BTreeSet<SlotId> {
        &self.generator_frame_slots
    }
}

/// Test-friendly builder for [`ContextShape`].
#[derive(Clone, Debug, Default)]
pub struct ContextShapeBuilder {
    pub(super) shape: ContextShape,
    parameters: Vec<(SlotId, Option<RefMode>)>,
}

impl ContextShapeBuilder {
    /// Create an empty shape builder.
    pub fn new() -> Self {
        Self::default()
    }

    /// Attach explicit cleanup sets to this context shape.
    pub fn cleanup_sets(mut self, cleanup_sets: CleanupSetTable) -> Self {
        self.shape.layout_mut().cleanup_sets = cleanup_sets;
        self
    }

    /// Map a place to a slot.
    pub fn place(mut self, place: PlaceId, slot: SlotId) -> Self {
        self.shape.layout_mut().place_slots.insert(place, slot);
        self
    }

    /// Record the resolved value type of a place.
    pub fn place_value_type(mut self, place: PlaceId, ty: TypeId) -> Self {
        self.shape.layout_mut().place_value_types.insert(place, ty);
        self
    }

    /// Record whether the projected value of a place is implicitly copyable.
    pub fn place_copyable(mut self, place: PlaceId, copyable: bool) -> Self {
        self.shape
            .layout_mut()
            .place_copyable
            .insert(place, copyable);
        self
    }

    /// Record a coarse element-family place and its aggregate base slot.
    pub fn element_place(mut self, place: PlaceId, base: SlotId, element_type: TypeId) -> Self {
        self.shape
            .element_places
            .insert(place, ElementPlace::new(base, element_type));
        self
    }

    /// Record an element place with a provably constant index.
    pub fn element_place_index(
        mut self,
        place: PlaceId,
        base: SlotId,
        element_type: TypeId,
        index: u64,
    ) -> Self {
        self.shape
            .element_places
            .insert(place, ElementPlace::with_index(base, element_type, index));
        self
    }

    /// Record the child slot for one constant index of an array slot.
    pub fn element_slot(mut self, base: SlotId, index: u64, slot: SlotId) -> Self {
        self.shape
            .layout_mut()
            .element_slots
            .insert((base, index), slot);
        self
    }

    /// Map a direct local to a slot.
    pub fn direct_local(mut self, local: LocalId, slot: SlotId) -> Self {
        self.shape
            .layout_mut()
            .direct_local_slots
            .insert(local, slot);
        self
    }

    /// Alias for [`ContextShapeBuilder::direct_local`].
    pub fn local(self, local: LocalId, slot: SlotId) -> Self {
        self.direct_local(local, slot)
    }

    /// Set the ordered storage footprint for a slot. The footprint is sorted
    /// and deduplicated for deterministic output.
    pub fn slot_footprint<I>(mut self, slot: SlotId, storage: I) -> Self
    where
        I: IntoIterator<Item = StorageRoleId>,
    {
        let storage: BTreeSet<StorageRoleId> = storage.into_iter().collect();
        self.shape
            .layout_mut()
            .slot_footprints
            .insert(slot, storage.into_iter().collect());
        self
    }

    /// Alias for [`ContextShapeBuilder::slot_footprint`].
    pub fn footprint<I>(self, slot: SlotId, storage: I) -> Self
    where
        I: IntoIterator<Item = StorageRoleId>,
    {
        self.slot_footprint(slot, storage)
    }

    /// Map a storage role to its allocation.
    pub fn storage_allocation(
        mut self,
        storage: StorageRoleId,
        allocation: AllocationRoleId,
    ) -> Self {
        self.shape
            .layout_mut()
            .storage_allocations
            .insert(storage, allocation);
        self
    }

    /// Bind a borrow program point to its reserved loan roles and mode.
    pub fn borrow(mut self, point: ProgramPoint, roles: BorrowRoles, mode: RefMode) -> Self {
        if roles.static_target.is_some() {
            self.shape.literal_loans.insert(roles.loan);
        }
        self.shape.loan_modes.insert(roles.loan, mode);
        let layout = self.shape.layout_mut();
        layout.borrow_modes.insert(point, mode);
        layout.borrows.insert(point, roles);
        self
    }

    /// Mark a slot copyable or noncopyable.
    pub fn copyable(mut self, slot: SlotId, copyable: bool) -> Self {
        self.shape.layout_mut().slot_copyable.insert(slot, copyable);
        self
    }

    /// Set a slot's ownership convention.
    pub fn convention(mut self, slot: SlotId, convention: OwnershipConvention) -> Self {
        self.shape
            .layout_mut()
            .slot_conventions
            .insert(slot, convention);
        self
    }

    /// Mark a slot as having prepared write authority.
    ///
    /// The entry state then guarantees `CanWrite` for the slot, and the shape
    /// remembers the authority for overwrite rules that cross a branch join.
    pub fn writable(mut self, slot: SlotId) -> Self {
        self.shape.layout_mut().writable_slots.insert(slot);
        self
    }

    /// Mark a slot as a compiler temporary.
    pub fn temporary(mut self, slot: SlotId) -> Self {
        self.shape.layout_mut().temporary_slots.insert(slot);
        self
    }

    /// Mark a slot as a compiler callable-environment handle.
    pub fn callable_environment_slot(mut self, slot: SlotId) -> Self {
        self.shape
            .layout_mut()
            .callable_environment_slots
            .insert(slot);
        self
    }

    /// Mark a slot as an indirect box handle.
    pub fn box_slot(self, slot: SlotId) -> Self {
        self.box_with_chain(slot, Vec::new())
    }

    pub(super) fn box_with_chain(mut self, slot: SlotId, chain: Vec<TypeId>) -> Self {
        self.shape.layout_mut().box_slots.insert(slot, chain);
        self
    }

    pub fn claim_slot(mut self, slot: SlotId) -> Self {
        self.shape.layout_mut().claim_slots.insert(slot);
        self
    }

    /// Mark a slot as a generator frame value.
    pub fn generator_frame_slot(mut self, slot: SlotId) -> Self {
        self.shape.generator_frame_slots.insert(slot);
        self
    }

    /// Record the prepared capture field slots for one environment base slot.
    pub fn env_field_slots<I>(mut self, slot: SlotId, fields: I) -> Self
    where
        I: IntoIterator<Item = SlotId>,
    {
        let layout = self.shape.layout_mut();
        let fields: Vec<_> = fields.into_iter().collect();
        if let Some(old) = layout.env_field_slots.remove(&slot) {
            for field in old {
                layout.capture_owners.remove(&field);
            }
        }
        layout
            .capture_owners
            .extend(fields.iter().map(|&field| (field, slot)));
        layout.env_field_slots.insert(slot, fields);
        self
    }

    /// Record a closure-body capture place and its resolved field slot.
    pub fn capture_field(
        mut self,
        place: PlaceId,
        env: SlotId,
        index: u32,
        field_slot: SlotId,
    ) -> Self {
        let layout = self.shape.layout_mut();
        layout.place_slots.insert(place, field_slot);
        layout.capture_fields.insert(place, (env, index));
        self
    }

    /// Mark the closure body environment parameter.
    pub fn env_parameter(mut self, slot: SlotId) -> Self {
        self.shape.env_parameter = Some(slot);
        self
    }

    /// Record one prepared structural field.
    ///
    /// `steps` is the full path from `base` to the new field. The immediate
    /// parent is derived from the prefix of the path, so children are appended
    /// in call order.
    pub fn field(
        mut self,
        base: SlotId,
        steps: Vec<FieldStep>,
        slot: SlotId,
        ty: Option<TypeId>,
    ) -> Self {
        let layout = self.shape.layout_mut();
        let parent = if steps.len() <= 1 {
            base
        } else {
            layout
                .field_slots
                .get(&(base, steps[..steps.len() - 1].to_vec()))
                .copied()
                .unwrap_or(base)
        };
        layout.field_slots.insert((base, steps.clone()), slot);
        layout.field_paths.insert(slot, FieldPath::new(base, steps));
        layout.field_parent.insert(slot, parent);
        let children = layout.field_children.entry(parent).or_default();
        if !children.contains(&slot) {
            children.push(slot);
        }
        if let Some(ty) = ty {
            self.shape.field_value_types.insert(slot, ty);
        }
        self
    }

    /// Override the ordered child list for one prepared field or base slot.
    pub fn field_children<I>(mut self, parent: SlotId, children: I) -> Self
    where
        I: IntoIterator<Item = SlotId>,
    {
        self.shape
            .layout_mut()
            .field_children
            .insert(parent, children.into_iter().collect());
        self
    }

    /// Add an entry-state parameter slot with its convention and reference
    /// mode.
    ///
    /// Entry parameters are full, owned, and readable. An exclusive reference
    /// parameter is also writable; a shared reference or ordinary value is not.
    pub fn parameter(
        mut self,
        slot: SlotId,
        convention: OwnershipConvention,
        mode: Option<RefMode>,
    ) -> Self {
        self.shape
            .layout_mut()
            .slot_conventions
            .insert(slot, convention);
        self.parameters.push((slot, mode));
        self
    }

    /// Add an entry-state ordinary value parameter.
    pub fn value_parameter(self, slot: SlotId) -> Self {
        self.parameter(slot, OwnershipConvention::OrdinaryValue, None)
    }

    /// Add an entry-state exclusive-reference parameter.
    pub fn exclusive_parameter(self, slot: SlotId) -> Self {
        self.parameter(
            slot,
            OwnershipConvention::Reference,
            Some(RefMode::Exclusive),
        )
    }

    /// Record the analysis kind of one intrinsic call site.
    pub fn intrinsic_kind(mut self, point: ProgramPoint, kind: IntrinsicKind) -> Self {
        self.shape.layout_mut().intrinsic_kinds.insert(point, kind);
        self
    }

    pub(crate) fn array_edit_lengths(mut self, edits: BTreeMap<ProgramPoint, u64>) -> Self {
        self.shape.layout_mut().array_edit_lengths = edits;
        self
    }

    /// Record the reserved roles at one matrix intrinsic call site.
    pub fn matrix_roles(mut self, point: ProgramPoint, roles: MatrixRoles) -> Self {
        self.shape.matrix_domain_loans.extend(&roles.domain_loans);
        // A yielded element can cross into a body without this matrix call
        // site. Preserve its exclusive grant in the shared loan schema, just
        // like an ordinary `&mut` borrow, independently of holder mutability.
        for &loan in &roles.element_loans {
            self.shape.record_loan_mode(loan, RefMode::Exclusive);
        }
        self.shape.layout_mut().matrix_roles.insert(point, roles);
        self
    }

    /// Assign a fixed group-role index to one prepared group slot.
    pub fn group_role(mut self, slot: SlotId, role: GroupRoleId) -> Self {
        self.shape.layout_mut().group_roles.insert(slot, role);
        self
    }

    /// Record the `Option::None` variant of one `take_row` result slot.
    pub fn take_none_variant(mut self, slot: SlotId, variant: VariantId) -> Self {
        self.shape
            .layout_mut()
            .take_none_variants
            .insert(slot, variant);
        self
    }

    /// Record the residual source slot of one `take_row` result slot.
    pub fn take_residual_slot(mut self, result: SlotId, residual: SlotId) -> Self {
        self.shape
            .layout_mut()
            .take_residual_slots
            .insert(result, residual);
        self
    }

    /// Record a local whose every write installs the same Boolean constant.
    pub fn branch_constant(mut self, local: LocalId, value: bool) -> Self {
        self.shape
            .layout_mut()
            .branch_constants
            .insert(local, value);
        self
    }

    /// Record a local whose every write installs the same integer constant.
    pub fn constant_local(mut self, local: LocalId, value: u64) -> Self {
        self.shape.constant_locals.insert(local, value);
        self
    }

    /// Both outputs keep exclusive authority across calls, even when the
    /// receiving binding or a field holding one half is immutable.
    pub fn split_at_roles(mut self, point: ProgramPoint, roles: SplitAtRoles) -> Self {
        self.shape
            .record_loan_mode(roles.prefix_loan, RefMode::Exclusive);
        self.shape
            .record_loan_mode(roles.suffix_loan, RefMode::Exclusive);
        self.shape.layout_mut().split_at_roles.insert(point, roles);
        self
    }

    /// Mark a tuple temporary as a split result.
    pub fn split_at_result(mut self, slot: SlotId) -> Self {
        self.shape.layout_mut().split_at_result_slots.insert(slot);
        self
    }

    /// Mark a slot as carrying a matrix value.
    pub fn matrix_slot(mut self, slot: SlotId) -> Self {
        self.shape.layout_mut().matrix_slots.insert(slot);
        self
    }

    /// Mark a slot as carrying a row-view value.
    pub fn row_view_slot(mut self, slot: SlotId) -> Self {
        self.shape.layout_mut().row_view_slots.insert(slot);
        self
    }

    /// Mark a slot as an owned `Array` handle.
    pub fn owned_array_slot(self, slot: SlotId) -> Self {
        self.array_layout(slot, 1, None, Default::default())
    }

    pub(super) fn array_layout(
        mut self,
        slot: SlotId,
        depth: u32,
        ty: Option<TypeId>,
        paths: Arc<MemberPaths>,
    ) -> Self {
        self.shape
            .layout_mut()
            .array_slots
            .insert(slot, ArraySlot { depth, ty, paths });
        self
    }

    /// Add one fixed variant-carrier observation position.
    ///
    /// Positions are appended in call order, which preparation fixes
    /// deterministically. The label vector must begin with `Inactive`.
    pub fn variant_observation<I>(mut self, local: LocalId, slot: SlotId, labels: I) -> Self
    where
        I: IntoIterator<Item = ObservationLabel>,
    {
        self.shape
            .push_observation(Some(local), slot, labels.into_iter().collect());
        self
    }

    /// Record the reserved internal self-loan roles of a generator body.
    pub fn generator_internal(mut self, roles: GeneratorInternalRoles) -> Self {
        self.shape.generator_internal = Some(roles);
        self
    }

    /// Record the prepared frame schema of a generator body.
    pub fn generator_frame(mut self, frame: GeneratorFrameSchema) -> Self {
        self.shape.generator_frame = Some(frame);
        self
    }

    /// Record the reserved yielded-loan roles of one resume site.
    pub fn resume(mut self, point: ProgramPoint, roles: ResumeRoles) -> Self {
        self.shape.resumes.insert(point, roles);
        self
    }

    /// Add one exit obligation.
    pub fn exit_obligation(mut self, obligation: ExitObligation) -> Self {
        self.shape.exit_obligations.push(obligation);
        self
    }

    /// Record the per-parameter child-clearing summary.
    pub fn parameter_clears_children<I>(mut self, flags: I) -> Self
    where
        I: IntoIterator<Item = bool>,
    {
        self.shape.layout_mut().parameter_clears_children = flags.into_iter().collect();
        self
    }

    /// Record the fixed `Ok`/`Err` variants of a `Result` return type.
    pub fn result_exit(mut self, result_exit: ResultExit) -> Self {
        self.shape.result_exit = Some(result_exit);
        self
    }
    /// Finish the immutable shape.
    pub fn build(mut self) -> ContextShape {
        let layout = self.shape.layout_mut();
        layout.composite_slots = layout
            .field_children
            .keys()
            .chain(layout.env_field_slots.keys())
            .copied()
            .collect();
        let mut must = MustSet::from_iter(self.shape.literal_facts());
        for (slot, mode) in &self.parameters {
            must.insert(MustFact::full(*slot));
            must.insert(MustFact::owns(*slot));
            must.insert(MustFact::can_read(*slot));
            if matches!(mode, Some(RefMode::Exclusive)) {
                must.insert(MustFact::can_write(*slot));
            }
            for child in self.shape.initialized_fields(*slot) {
                must.insert(MustFact::field_full(child));
                must.insert(MustFact::can_read(child));
            }
        }

        must.extend(
            self.shape
                .writable_slots()
                .iter()
                .copied()
                .map(MustFact::can_write),
        );
        self.shape.entry_state = AbstractState::single(
            self.shape.entry_partition_key(),
            BaseState::from_sets(MaySet::new(), must),
        );
        self.shape.exit_obligations.sort_unstable();
        self.shape.exit_obligations.dedup();
        self.shape
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn point(block: u32, operation: u32) -> ProgramPoint {
        ProgramPoint::new(crate::ids::BlockId::from_u32(block), operation)
    }

    #[test]
    fn storage_traversal_includes_imported_fields_and_captures() {
        let [root, field, capture, nested, other] = [1, 63, 64, 128, 1024].map(SlotId::from_u32);
        let owner = ContextShape::builder()
            .field(root, vec![FieldStep::Tuple(0)], field, None)
            .env_field_slots(field, [capture])
            .field_children(capture, [nested])
            .build();
        let mut schema = ContextShape::default();
        schema.merge_foreign_field_schema(&owner);
        let mut borrower = ContextShape::default();
        borrower.share_foreign_schema(schema.into());
        for shape in [&owner, &borrower] {
            assert_eq!(
                shape.storage_members(root),
                [root, field, capture, nested].into_iter().collect()
            );
            assert!(shape.is_in_storage_subtree(nested, root));
            assert!(shape.is_in_storage_subtree(nested, nested));
            assert!(!shape.is_in_storage_subtree(other, root));
            assert!(!shape.is_in_storage_subtree(root, nested));
        }
    }

    #[test]
    fn storage_members_include_frame_children_once() {
        let [frame, owner, child, nested] = [0, 63, 64, 127].map(SlotId::from_u32);
        let mut shape = ContextShape::builder()
            .field(owner, vec![FieldStep::Tuple(0)], child, None)
            .env_field_slots(child, [nested])
            .build();
        shape.add_frame_value_slot(
            frame,
            FrameValueSchema::new(
                BodyId::from_u32(0),
                FrameStateId::from_u32(0),
                FrameStateId::from_u32(1),
                vec![],
                vec![ObservationLabel::Inactive],
                LoanRoleId::from_u32(0),
                vec![owner, child],
                vec![],
            ),
        );
        assert_eq!(
            shape.frame_storage_subtree_slots(frame),
            [child, nested, owner]
        );
        assert_eq!(
            shape.storage_members(frame),
            [frame, owner, child, nested].into_iter().collect()
        );
        assert_eq!(shape.value_slots(frame).collect::<Vec<_>>(), [frame]);
    }

    #[test]
    fn builder_maps_places_and_builds_entry_facts() {
        let slot = SlotId::from_u32(0);
        let storage = StorageRoleId::from_u32(3);
        let shape = ContextShape::builder()
            .place(PlaceId::from_u32(1), slot)
            .direct_local(LocalId::from_u32(2), slot)
            .slot_footprint(slot, [storage, storage])
            .value_parameter(slot)
            .build();

        assert_eq!(shape.place_slot(PlaceId::from_u32(1)), Some(slot));
        assert_eq!(shape.direct_local_slot(LocalId::from_u32(2)), Some(slot));
        assert_eq!(shape.slot_footprint(slot), Some(&[storage][..]));
        let base = shape
            .entry_state()
            .get(&PartitionKey::empty())
            .expect("entry state");
        let must = base.must().expect("reachable");
        assert!(must.contains(&MustFact::full(slot)));
        assert!(must.contains(&MustFact::owns(slot)));
        assert!(must.contains(&MustFact::can_read(slot)));
        assert!(!must.contains(&MustFact::can_write(slot)));
    }

    #[test]
    fn borrow_roles_record_both_point_and_loan_modes() {
        let loan = LoanRoleId::from_u32(4);
        let roles = BorrowRoles::new(
            loan,
            AllocationRoleId::from_u32(5),
            vec![StorageRoleId::from_u32(6)],
        )
        .with_parent(LoanRoleId::from_u32(7))
        .with_restoration(RestorationContractId::new(8));
        let shape = ContextShape::builder()
            .borrow(point(0, 1), roles.clone(), RefMode::Shared)
            .build();

        assert_eq!(shape.borrow_roles(point(0, 1)), Some(&roles));
        assert_eq!(shape.borrow_mode(point(0, 1)), Some(RefMode::Shared));
        assert_eq!(shape.loan_mode(loan), Some(RefMode::Shared));
        assert!(shape.borrow_roles(point(0, 2)).is_none());
    }
}
