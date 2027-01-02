//! Checked abstract transfer rules for MIR resource operations.
//!
//! The transfer functions in this module are pure: they take an immutable
//! [`ContextShape`], the body, one program point, and an input
//! [`AbstractState`], and return either a successor state or an absorbing
//! unsafe result. They never mutate solver tables or allocate contexts.
//!
//! # Failure order
//!
//! `Bad` is the greatest element of the checked-result order: when it is set
//! there is no safe successor, and additional uncertainty cannot turn it back
//! into a success. `MayAbort` is a defined terminal observation, not unsafe
//! top. Unsupported structured features (calls and cleanup sets) are reported
//! rather than silently treated as safe or as `Bad`. Suspension and generator
//! completion produce explicit frame exits; tag switches are modeled only
//! through the fixed carrier positions prepared in the context shape.
//!
//! # Fact discipline
//!
//! State changes are written as explicit small rules. There is no generic
//! "delete anything" helper: each rule removes only the facts named by its
//! contract. `Store` also documents its strong-update assumption.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::analysis::cleanup::{ordered_cleanup_roots, validate_cleanup_set};
use crate::analysis::context::ExitLabel;
use crate::analysis::facts::{
    CardinalityClass, DependencyTarget, FamilyMemberKey, GroupMask, GroupRoleId, InitAlternative,
    MayFact, MustFact, SharedLoanSummary,
};
use crate::analysis::partitions::{ObservationLabel, PartitionKey};
use crate::analysis::shape::{
    view_snapshots, BorrowRoles, ContextShape, FieldStep, MemberKind, MemberStep,
    OwnershipConvention,
};
use crate::analysis::state::{AbstractState, BaseState, MaySet, MustSet, RoleMask};
use crate::diagnostic::{CapabilityCode as Code, CheckEvidence, CheckOutcome, Requirement};
use crate::ids::{
    BlockId, BodyId, DomainPortId, FrameStateId, GroupOriginId, ImplementationId, LoanRoleId,
    LocalId, PlaceId, ProgramPoint, SlotId, Span, StorageRoleId, TypeId,
};
use crate::mir::{
    AggregateKind, BinaryOp, BodyKind, CallArgument, CallTarget, CleanupReason, Operand,
    OperationKind, Projection, TerminatorKind, TypedBody, UnaryOp,
};
use crate::types::{prelude::IntrinsicKind, RefMode};

mod arguments;
mod assumptions;
pub(super) mod diagnostics;
mod lengths;
mod member_moves;
mod members;
mod regions;
mod sequences;

use arguments::ReferenceArgument;
pub(super) use lengths::{
    absent_member, append_position, forget_append_position, remember_position,
};
use lengths::{
    invalidate_parent_arrays, member_path_fact, member_write_path, move_array_emptiness,
    select_empty_arrays, set_array_emptiness, update_array_emptiness, weaken_array_paths,
};
pub(super) use members::{
    argument_members, empty_summary, inactive_payload, indexed_callables, MemberGrant,
};
use members::{
    copy_element_holders, copy_family_env_fields, copy_family_value_facts, copy_projected_member,
    copy_selected_member, install_array_member, member_projection, projected_append,
    transfer_erased_holder_facts, transfer_erased_holders, write_projection,
};
pub(super) use regions::separate_from;

/// The kind of operation for which the analysis lacks a transfer rule.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum UnsupportedFeature {
    /// A container's summarized elements may change external resource or dispatch facts.
    OpaqueDestructor,
    /// A call terminator.
    Call,
    /// A cleanup-set operation.
    Cleanup,
    /// A generator suspension.
    Suspend,
    /// Generator completion.
    CompleteGenerator,
    /// Callable values and closure environments.
    Callable,
    /// The checker cannot resolve the implementations at an indirect call.
    UnknownCallable,
}

impl fmt::Display for UnsupportedFeature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            UnsupportedFeature::OpaqueDestructor => f.write_str(
                "destructor effects on an external resource through summarized container elements",
            ),
            UnsupportedFeature::Call => f.write_str("call"),
            UnsupportedFeature::Cleanup => f.write_str("cleanup-set"),
            UnsupportedFeature::Suspend => f.write_str("suspend"),
            UnsupportedFeature::CompleteGenerator => f.write_str("complete-generator"),
            UnsupportedFeature::Callable => f.write_str("callable"),
            UnsupportedFeature::UnknownCallable => f.write_str("unknown callable target"),
        }
    }
}

/// One structured unsupported transfer.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnsupportedOp {
    /// The body that owns the program point.
    pub body: BodyId,
    /// The unmodeled feature.
    pub feature: UnsupportedFeature,
    /// The program point that was not transferred.
    pub point: ProgramPoint,
}

impl UnsupportedOp {
    /// Construct an unsupported-transfer report.
    pub const fn new(body: BodyId, point: ProgramPoint, feature: UnsupportedFeature) -> Self {
        Self {
            body,
            point,
            feature,
        }
    }
}

impl fmt::Display for UnsupportedOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "unsupported {} at block {} operation {}",
            self.feature, self.point.block, self.point.operation
        )
    }
}

/// Source evidence for a failed capability requirement.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FailureReason {
    pub code: Code,
    pub message: String,
    /// A source operation that established the failing obligation.
    pub origin: Option<(Span, &'static str)>,
    /// A way to satisfy this requirement, when the rule can suggest one.
    pub note: Option<&'static str>,
    /// The requirement identified at the check site. A fallback explanation
    /// without a witness cannot authorize a suggestion.
    pub evidence: Option<Box<CheckEvidence<LocalId>>>,
    /// A loan from another body, resolved by the program solver on failure.
    pub(crate) imported_loan: Option<LoanRoleId>,
}

impl FailureReason {
    pub fn new(code: Code, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            origin: None,
            note: None,
            evidence: None,
            imported_loan: None,
        }
    }

    pub(crate) fn with_check(
        mut self,
        requirement: Requirement<LocalId>,
        outcome: CheckOutcome,
    ) -> Self {
        self.evidence = Some(Box::new(CheckEvidence::new(requirement, outcome)));
        self
    }
}

/// The checked result of one non-terminating operation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CheckedStep {
    /// At least one path continues. Arithmetic can also abort.
    Continue {
        successor: AbstractState,
        may_abort: bool,
    },
    /// The operation violates a capability requirement.
    Bad(FailureReason),
    /// No transfer rule is available for this operation.
    Unsupported(UnsupportedOp),
}

impl CheckedStep {
    pub const fn is_bad(&self) -> bool {
        matches!(self, Self::Bad(_))
    }

    pub const fn is_may_abort(&self) -> bool {
        matches!(
            self,
            Self::Continue {
                may_abort: true,
                ..
            }
        )
    }

    pub fn into_successor(self) -> Option<AbstractState> {
        match self {
            Self::Continue { successor, .. } => Some(successor),
            Self::Bad(_) | Self::Unsupported(_) => None,
        }
    }
}

impl fmt::Display for CheckedStep {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Continue {
                successor,
                may_abort,
            } => write!(f, "Step{{may_abort:{may_abort}}}, successor:{successor}}}"),
            Self::Bad(_) => f.write_str("Bad"),
            Self::Unsupported(report) => report.fmt(f),
        }
    }
}

/// One generator suspension exit.
///
/// The state is the body state at the suspension point, before the yielded
/// operand is moved outward. `yielded_slot` names the prepared body slot that
/// carries the yielded value, when the operand was a local. Callers use it to
/// map the value and its captures to the caller and to check which loans
/// still depend on the frame.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FrameSuspension {
    /// The body state at the suspension point.
    pub state: AbstractState,
    /// The prepared body slot carrying the yielded value, when known.
    pub yielded_slot: Option<SlotId>,
}

impl FrameSuspension {
    /// Construct one suspension exit.
    pub const fn new(state: AbstractState, yielded_slot: Option<SlotId>) -> Self {
        Self {
            state,
            yielded_slot,
        }
    }
}

/// The checked result of one terminator.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedEdges {
    /// Continuing control-flow edges in deterministic order.
    pub edges: Vec<(BlockId, AbstractState)>,
    /// Returning exit states, split by the result alternative when known.
    pub exits: BTreeMap<ExitLabel, AbstractState>,
    /// Generator suspension exits keyed by their prepared frame state.
    pub suspensions: BTreeMap<FrameStateId, FrameSuspension>,
    /// The generator completion state, when this terminator completes a frame.
    ///
    /// With the exception of a generator `Return`, normal generator completion
    /// runs the lowered cleanup first, so this is the post-cleanup state.
    pub generator_completed: Option<AbstractState>,
    /// The absorbing unsafe result.
    pub bad: bool,
    /// The terminator may abort without a successor.
    pub may_abort: bool,
    /// The structured unsupported terminator, when present.
    pub unsupported: Option<UnsupportedOp>,
    /// The failed terminator precondition, when known.
    pub reason: Option<FailureReason>,
}

impl CheckedEdges {
    /// Successful edges.
    pub fn success(edges: Vec<(BlockId, AbstractState)>) -> Self {
        Self {
            edges,
            exits: BTreeMap::new(),
            suspensions: BTreeMap::new(),
            generator_completed: None,
            bad: false,
            may_abort: false,
            unsupported: None,
            reason: None,
        }
    }

    /// The absorbing unsafe terminator result.
    pub fn bad() -> Self {
        Self {
            bad: true,
            ..Self::success(Vec::new())
        }
    }

    fn bad_with_reason(reason: FailureReason) -> Self {
        Self {
            reason: Some(reason),
            ..Self::bad()
        }
    }

    /// A terminator with no continuing edge that may abort.
    pub fn abort() -> Self {
        Self {
            may_abort: true,
            ..Self::success(Vec::new())
        }
    }

    /// A structured unsupported terminator report.
    pub fn unsupported(report: UnsupportedOp) -> Self {
        Self {
            unsupported: Some(report),
            ..Self::success(Vec::new())
        }
    }

    /// True when this terminator result is unsafe top.
    pub const fn is_bad(&self) -> bool {
        self.bad
    }

    /// Preserve earlier `Bad`/`MayAbort` observations while composing rules.
    ///
    /// `Bad` remains absorbing and dominates every edge and the unsupported
    /// field.
    pub fn preserve(mut self, prior_bad: bool, prior_may_abort: bool) -> Self {
        if prior_bad {
            return Self::bad();
        }
        self.may_abort |= prior_may_abort;
        self
    }
}

impl fmt::Display for CheckedEdges {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.bad {
            return f.write_str("Bad");
        }
        write!(f, "Edges{{may_abort:{}", self.may_abort)?;
        if let Some(unsupported) = &self.unsupported {
            write!(f, ", unsupported:{unsupported}")?;
        }
        for (block, state) in &self.edges {
            write!(f, ", {} => {}", block.index(), state)?;
        }
        f.write_str("}")
    }
}

/// Transfer one non-terminating operation at `point`.
pub fn transfer_operation(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    input: &AbstractState,
) -> CheckedStep {
    let (step, pending) = transfer_operation_in_context(shape, body, point, input, None, None);
    // A standalone query has no worklist to supply additional inputs.
    pending.map_or(step, CheckedStep::Bad)
}

/// A missing target holds back that partition. Keep its obligation pending
/// at this point until the solver has seen all incoming alternatives.
pub(super) fn transfer_operation_in_context(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    input: &AbstractState,
    implementation: Option<ImplementationId>,
    history: Option<&super::point_states::PointStates>,
) -> (CheckedStep, Option<FailureReason>) {
    let Some(operation) = body.operation_at(point) else {
        return (
            CheckedStep::Bad(FailureReason::new(
                Code::InvalidTransfer,
                "program point has no operation",
            )),
            None,
        );
    };
    if let OperationKind::Cleanup { set, .. } = operation.kind {
        let Ok(step) = transfer_cleanup(shape, body, point, set, input, |_, state| {
            Ok::<_, std::convert::Infallible>(state)
        });
        return (step, None);
    }

    let may_abort = operation_may_abort(shape, body, &operation.kind)
        && !shape.scalar_facts().safe_arithmetic.contains(&point);
    // Group input entries by the output key they produce. Applying the base
    // transfer to each pre-join state and then merging can lose definite facts
    // because the transfer is monotone but not necessarily distributive. The
    // base transfer does not inspect tag labels, so joining compatible inputs
    // first is sound and recovers the precision of the single-state rule.
    // A one-to-one transfer can borrow its input until it writes the result.
    let mut grouped = BTreeMap::<PartitionKey, Cow<'_, BaseState>>::new();
    for (key, base) in input.iter() {
        if !matches!(base, BaseState::Reachable { .. }) {
            continue;
        }
        let key = key_after_operation(shape, body, &operation.kind, key, base);
        grouped
            .entry(key)
            .and_modify(|existing| *existing = Cow::Owned(existing.join(base)))
            .or_insert(Cow::Borrowed(base));
    }
    let mut output = AbstractState::new();
    let mut pending = None;
    for (key, base) in grouped {
        let reason =
            match apply_operation(shape, body, point, &operation.kind, &base, implementation) {
                Ok(next) => {
                    if let Some((position, tags)) =
                        indexed_item_tags(shape, body, &operation.kind, &base, &key)
                    {
                        for tag in tags {
                            output.insert_join(
                                key.with_label_at(position, ObservationLabel::Tag(tag)),
                                next.clone(),
                            );
                        }
                    } else {
                        output.insert_join(key, next);
                    }
                    continue;
                }
                Err(Rejection::PendingTarget(reason)) => {
                    pending = Some(reason);
                    continue;
                }
                Err(rejection) => rejection.explain(shape, body, || {
                    diagnostics::operation_failure(
                        shape,
                        body,
                        point,
                        &operation.kind,
                        &base,
                        history,
                    )
                }),
            };
        return (CheckedStep::Bad(reason), None);
    }
    (
        CheckedStep::Continue {
            successor: output,
            may_abort,
        },
        pending,
    )
}

fn cleanup_obligation_failure(
    shape: &ContextShape,
    body: &TypedBody,
    slot: SlotId,
    may: &MaySet,
) -> Option<FailureReason> {
    for fact in may {
        let MayFact::Outstanding(holder, obligation) = fact else {
            continue;
        };
        if !slot_is_in_subtree(shape, *holder, slot) {
            continue;
        }
        use super::facts::CompletionObligation::*;
        let (message, origin) = match obligation {
            Join(owner, point) => (
                "join this task before its handle is destroyed",
                Some((owner, point, "task spawned here")),
            ),
            Drain(owner, point) => (
                "join this task group before its handle is destroyed",
                Some((owner, point, "task group created here")),
            ),
            Child(..) => ("join all children before destroying their owner", None),
            Publish => {
                return Some(
                    FailureReason::new(
                        Code::InvalidClaim,
                        "publish this claim before its handle is destroyed",
                    )
                    .with_check(Requirement::Publication, CheckOutcome::Unproven),
                );
            }
        };
        let mut reason = FailureReason::new(Code::UnjoinedTask, message)
            .with_check(Requirement::Join, CheckOutcome::Unproven);
        if let Some((_, point, label)) = origin.filter(|(owner, ..)| **owner == body.id) {
            reason.origin = body.source_span(*point).map(|span| (span, label));
        }
        return Some(reason);
    }
    None
}

/// Whether an operation can abort without a continuing successor.
///
/// Without a type table, the transfer conservatively assumes that
/// negation may hit an integer minimum, arithmetic may overflow or divide by
/// zero, shifts may use an invalid count, and conversions may fail. Comparisons,
/// equality, and bitwise operations cannot abort.
fn operation_may_abort(shape: &ContextShape, body: &TypedBody, kind: &OperationKind) -> bool {
    match kind {
        OperationKind::Unary { op, .. } => matches!(op, UnaryOp::Neg),
        OperationKind::Binary { op, .. } => matches!(
            op,
            BinaryOp::Add
                | BinaryOp::Sub
                | BinaryOp::Mul
                | BinaryOp::Div
                | BinaryOp::Remainder
                | BinaryOp::Shl
                | BinaryOp::Shr
        ),
        OperationKind::ProofAssert { .. } | OperationKind::Convert { .. } => true,
        // Sequence indexing and subslicing define an out-of-bounds abort. The
        // analysis does not track concrete bounds, so every projected place
        // access is conservatively treated as possibly aborting.
        OperationKind::Copy {
            source,
            destination,
        }
        | OperationKind::Move {
            source,
            destination,
        } => place_index_may_abort(body, *source) || place_index_may_abort(body, *destination),
        OperationKind::CheckPlace(source) | OperationKind::Borrow { source, .. } => {
            place_index_may_abort(body, *source)
        }
        OperationKind::Drop { target, .. } => place_index_may_abort(body, *target),
        OperationKind::Cleanup { set, .. } => shape.cleanup_set(*set).is_some_and(|data| {
            data.roots
                .iter()
                .any(|root| place_index_may_abort(body, *root))
        }),
        _ => false,
    }
}

fn place_index_may_abort(body: &TypedBody, place: PlaceId) -> bool {
    body.place(place).is_some_and(|place| {
        place.iter_projections().any(|projection| match projection {
            Projection::Index(_) | Projection::IndexCursor(_) => true,
            // The omitted full range `[..]` always selects the whole sequence,
            // so a string literal or other complete view cannot be out of
            // bounds. An explicit bound can still be invalid.
            Projection::Subslice { start, end } => start.is_some() || end.is_some(),
            _ => false,
        })
    })
}

/// The compiler-known intrinsic call shapes the analysis models.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum IntrinsicCall {
    /// An unconstrained scalar result with no tracked loans.
    OpaqueValue,
    /// A model can produce a C object with thread-restricted handles.
    ModelUnknown,
    /// Concurrency operations whose observable result carries only scalar data.
    AtomicNew,
    AtomicRead,
    AtomicWrite,
    AtomicArithmetic,
    Cancel,
    CancellationState,
    TaskGroupNew,
    SharedNew,
    SharedRetain,
    SharedTryClaim,
    ClaimMut,
    SharedPublish,
    SharedRelease,
    /// Construct an empty owned array.
    Array,
    /// Read the length of a shared sequence view.
    Len,
    /// Append one element to an exclusive owned array.
    Push,
    /// Append a slice of bytes without retaining its storage.
    AppendBytes,
    /// Remove one element from an exclusive owned array.
    Remove,
    /// Clear all elements of an exclusive owned array.
    Clear,
    /// Move a value into a separate box allocation.
    Boxed,
    /// Move the payload out of a box.
    Unbox,
    /// Parse an `i64` from a byte string.
    ParseI64,
    /// Read a byte request and return a new array with no dependencies on it.
    HostExchange,
    /// Stop with a source abort and no successor.
    Abort,
    /// Construct a matrix from row-major values.
    MatrixFromValues,
    /// Borrow the full row domain from an exclusive matrix.
    MatrixRows,
    /// Read the row count of a shared row view.
    RowCount,
    /// Read the column count of a shared row view.
    ColumnCount,
    /// Split a row view into ordered prefix and suffix groups.
    SplitRows,
    /// Take the first row from an exclusive remaining view.
    TakeRow,
    /// Append consumed rows to an exclusive target view.
    AppendRows,
    /// Attempt a validated row layout conversion.
    TryRowLayout,
    /// Project one mutable matrix element through a view.
    ElementMut,
    /// Recombine two separated same-source views.
    RecombineRows,
    /// Narrow a sequence without changing its grant or access mode.
    SelectView(RefMode),
    /// Partition an exclusive sequence into two disjoint descriptors.
    SplitAt,
    /// Recombine two compatible exclusive slice views.
    RecombineSlices,
}

impl IntrinsicCall {
    /// Whether this call defines a possible abort outcome.
    const fn may_abort(self) -> bool {
        // These intrinsics have a source-abort outcome in the runtime
        // contract: allocation/bounds failures. Intrinsics that report a
        // defined `Err` value (try_row_layout, recombine_slices, parse_i64) or
        // a concrete resource error are not abort outcomes and must not be
        // marked here.
        matches!(
            self,
            IntrinsicCall::AtomicArithmetic
                | IntrinsicCall::TaskGroupNew
                | IntrinsicCall::SharedNew
                | IntrinsicCall::Push
                | IntrinsicCall::Remove
                | IntrinsicCall::MatrixFromValues
                | IntrinsicCall::MatrixRows
                | IntrinsicCall::SplitRows
                | IntrinsicCall::ElementMut
                | IntrinsicCall::SelectView(_)
                | IntrinsicCall::SplitAt
        )
    }
}

/// Transfer one checked intrinsic call.
///
/// `parse_i64` and `len` release the input loan after the call. The intrinsic
/// array operations still move whole element packages into or out of one base
/// array slot: they use the coarse aggregate, while explicit `Index` places use
/// the prepared element-family approximation (one family per base, with D10
/// per-index precision still open). Removing an element duplicates the
/// aggregated element package onto the result while leaving survivors on the
/// array.
#[allow(clippy::too_many_arguments)]
pub fn transfer_intrinsic_call(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    input: &AbstractState,
    call: IntrinsicCall,
    arguments: &[CallArgument],
    destination: PlaceId,
    continuation: BlockId,
) -> CheckedEdges {
    if matches!(call, IntrinsicCall::Abort) {
        return CheckedEdges::abort();
    }

    let mut grouped: BTreeMap<PartitionKey, BaseState> = BTreeMap::new();
    for (key, base) in input.iter() {
        if !matches!(base, BaseState::Reachable { .. }) {
            continue;
        }
        let key = key_after_intrinsic(shape, body, call, arguments, destination, key);
        grouped
            .entry(key)
            .and_modify(|existing| *existing = existing.join(base))
            .or_insert_with(|| base.clone());
    }
    let mut output = AbstractState::new();
    for (key, base) in grouped {
        let BaseState::Reachable { may, must } = base else {
            continue;
        };
        let input = (&may, &must);
        let mut may = may.clone();
        let mut must = must.clone();
        if let Err(reason) = apply_intrinsic(
            shape,
            body,
            point,
            call,
            arguments,
            destination,
            &mut may,
            &mut must,
        ) {
            return CheckedEdges::bad_with_reason(reason.explain(shape, body, || call.failure()));
        }
        if let Some(slot) = slot_for_place(shape, body, destination) {
            install_result_fields(shape, slot, &mut must);
            // Remove already installed the selected member's array guarantees.
            if call != IntrinsicCall::Remove {
                set_array_emptiness(shape, &mut must, slot, |_| call == IntrinsicCall::Array);
            }
        }
        if call == IntrinsicCall::SharedTryClaim {
            let Some(result) = slot_for_place(shape, body, destination) else {
                return CheckedEdges::bad();
            };
            let [payload] = shape.field_children(result) else {
                return CheckedEdges::bad();
            };
            let (Some(pos), Some(tag)) = (
                shape.variant_position_for_slot(result),
                shape.field_variant(*payload),
            ) else {
                return CheckedEdges::bad();
            };
            for &label in shape.variant_labels(pos) {
                if let ObservationLabel::Tag(variant) = label {
                    let mut facts = BaseState::from_sets(may.clone(), must.clone());
                    if variant != tag {
                        if let BaseState::Reachable { may, must } = &mut facts {
                            for slot in subtree_slots(shape, *payload) {
                                if !release_holder_loans(shape, may, must, slot) {
                                    return CheckedEdges::bad();
                                }
                                consume_slot_facts(may, must, slot);
                            }
                            // Preserve None even when a record or a destructor
                            // boundary no longer has the original tag position.
                            must.insert(MustFact::InactivePayload(*payload));
                        }
                    }
                    output.insert_join(key.with_label_at(pos, label), facts.normalized());
                }
            }
            continue;
        }
        if call == IntrinsicCall::TakeRow {
            if let Some(slot) = slot_for_place(shape, body, destination) {
                if let (Some(position), Some(none)) = (
                    shape.variant_position_for_slot(slot),
                    shape.take_none_variant(slot),
                ) {
                    let present = BaseState::from_sets(may, must);
                    for &label in shape.variant_labels(position) {
                        if let ObservationLabel::Tag(variant) = label {
                            let state = if variant == none {
                                refine_take_none(shape, slot, &present)
                            } else {
                                present.clone()
                            };
                            output.insert_join(
                                key.with_label_at(position, label),
                                state.normalized(),
                            );
                        }
                    }
                    continue;
                }
            }
        }
        if call == IntrinsicCall::RecombineSlices {
            if let Some(result) = slot_for_place(shape, body, destination) {
                if let Some(outcomes) =
                    sequences::outcomes(shape, result, arguments, input, &key, &may, &must)
                {
                    for (partition, state) in outcomes {
                        output.insert_join(partition, state);
                    }
                    continue;
                }
            }
        }
        let mut result = BaseState::from_sets(may, must);
        result.normalize();
        output.insert_join(key, result);
    }
    let mut edges = CheckedEdges::success(vec![(continuation, output)]);
    edges.may_abort = call.may_abort();
    edges
}

/// A task holds the outstanding grants and refers to the worker's result
/// summary. The closure itself has moved into the child execution.
#[allow(clippy::too_many_arguments)]
pub(super) fn spawn_child(
    shape: &ContextShape,
    body: &TypedBody,
    input: &AbstractState,
    point: ProgramPoint,
    source: PlaceId,
    destination: PlaceId,
    group: Option<&CallArgument>,
    child: crate::ids::ContextId,
) -> Result<AbstractState, FailureReason> {
    use super::facts::CompletionObligation::{Child, Drain, Join};
    let invalid = || {
        FailureReason::new(
            Code::InvalidTransfer,
            "cannot transfer this worker to a task",
        )
        .with_check(Requirement::Transfer, CheckOutcome::Unproven)
    };
    let work = slot_for_place(shape, body, source).ok_or_else(invalid)?;
    let captures: BTreeSet<_> = subtree_slots(shape, work).into_iter().collect();
    let slot = slot_for_place(shape, body, destination).ok_or_else(invalid)?;
    let mut next = AbstractState::new();
    for (key, base) in input.iter() {
        let BaseState::Reachable { mut may, mut must } = base.clone() else {
            continue;
        };
        let separate = regions::outside_captures(&may, &must, &captures);
        let target = place_slot(shape, body, &may, &must, destination);
        move_value(
            shape,
            body,
            point,
            (source, destination),
            target,
            &mut may,
            &mut must,
        )
        .map_err(|_| invalid())?;
        let owner = if let Some(arg) = group {
            let error = || {
                FailureReason::new(
                    Code::MissingPermission,
                    "spawn_in requires exclusive access to one live task group",
                )
                .with_check(Requirement::WritePermission, CheckOutcome::Unproven)
            };
            let explain = |cause: Rejection| cause.explain(shape, body, error);
            let reference = arguments::reference(shape, &may, &must, arg, RefMode::Exclusive)
                .map_err(explain)?;
            let group = reference.unique_target().map_err(explain)?;
            if !may
                .iter()
                .any(|f| matches!(f, MayFact::Outstanding(s, Drain(..)) if *s == group))
            {
                return Err(error());
            }
            finish_reference_argument(shape, &mut may, &mut must, &reference, RefMode::Exclusive);
            must.insert(MustFact::Enrolled(group, body.id, point));
            must.insert(MustFact::EnrolledChild(group, body.id, point, child));
            group
        } else {
            slot
        };
        // The child owns the closure and must discharge its obligations.
        // The parent keeps the grants exposed by the running child. Install
        // the handle's own completion obligations only after this transfer.
        let mut retained = Vec::new();
        may.retain(|fact| match *fact {
            MayFact::HeldBy(l, s, _) if captures.contains(&s) || s == slot => {
                retained.push(MayFact::held_by(l, owner));
                false
            }
            MayFact::Depends(s, d) if captures.contains(&s) || s == slot => {
                retained.push(MayFact::depends(owner, d));
                false
            }
            MayFact::Implementation(s, _)
            | MayFact::CapturedField(s, ..)
            | MayFact::Outstanding(s, _)
                if s == slot =>
            {
                false
            }
            _ => true,
        });
        for &capture in &captures {
            if capture != work {
                consume_slot_facts(&mut may, &mut must, capture);
                for &storage in shape.footprint(capture) {
                    must.remove(&MustFact::valid_storage(storage));
                }
            }
        }
        may.extend(retained);
        if group.is_none() {
            must.extend(
                separate
                    .into_iter()
                    .map(|other| MustFact::separate(slot, other)),
            );
            may.insert(MayFact::Outstanding(slot, Join(body.id, point)));
        }
        may.insert(MayFact::Outstanding(owner, Child(child, body.id, point)));
        next.insert_join(key.clone(), BaseState::from_sets(may, must));
    }
    Ok(next)
}

/// A spawned closure is consumed on return. A surviving task or claim must
/// already have moved to its result or another live owner at this point.
pub(super) fn drop_worker_environment(
    shape: &ContextShape,
    body: &TypedBody,
    state: &mut AbstractState,
) -> Result<(), FailureReason> {
    let Some(environment) = shape.env_parameter() else {
        return Ok(());
    };
    for base in state.values_mut() {
        let BaseState::Reachable { may, must } = base else {
            continue;
        };
        if let Some(reason) = cleanup_obligation_failure(shape, body, environment, may) {
            return Err(reason);
        }
        // The hidden environment argument is a reference. Its captures
        // belong to this worker and require the same cleanup as locals.
        for &field in shape.env_field_slots(environment) {
            drop_slot(shape, field, &BTreeSet::new(), true, true, may, must).map_err(|error| {
                error.explain(shape, body, || {
                    FailureReason::new(
                        Code::SurvivingDependency,
                        "a borrow would outlive the worker's captures",
                    )
                })
            })?;
        }
    }
    Ok(())
}

/// Finish the unique consumer after its child effects and results have been
/// mapped back. Any loans retained by a result or another holder survive.
pub(super) fn consume_completion(
    shape: &ContextShape,
    input: AbstractState,
    owner: SlotId,
) -> Option<AbstractState> {
    let mut output = AbstractState::new();
    use super::facts::CompletionObligation::{Child, Drain, Join};
    for (key, base) in input.into_entries() {
        let BaseState::Reachable { mut may, mut must } = base else {
            continue;
        };
        may.retain(|fact| {
            !matches!(fact,
            MayFact::Outstanding(s, Join(..) | Drain(..) | Child(..)) if *s == owner)
        });
        drop_slot(
            shape,
            owner,
            &BTreeSet::new(),
            true,
            true,
            &mut may,
            &mut must,
        )
        .ok()?;
        output.insert_join(key, BaseState::from_sets(may, must));
    }
    Some(output)
}

pub(super) fn install_result_fields(shape: &ContextShape, slot: SlotId, must: &mut MustSet) {
    // Only non-variant tuple/record components are installed explicitly. An
    // enum result may be any variant; the following `SwitchTag` selects the
    // executable arm, and the whole `Full` guarantee covers its payload through
    // `field_is_full`.
    if has_variant_fields(shape, slot) {
        return;
    }
    for &field in shape.field_children(slot) {
        install_field_full(must, field);
        install_field_storage(shape, must, field);
        install_result_fields(shape, field, must);
    }
}

/// An erased function signature can omit fields of a captured record.
/// The selected body exposes them again. Install only missing record or
/// tuple fields of a complete capture. Keep the caller's explicit facts,
/// including holes, and let indexing and tag tests select their payloads.
pub(super) fn expose_capture_fields(
    shape: &ContextShape,
    slot: SlotId,
    represented: &BTreeSet<SlotId>,
    must: &mut MustSet,
) {
    if has_variant_fields(shape, slot) {
        return;
    }
    for &field in shape.field_children(slot) {
        if shape.is_element_slot(field) {
            continue;
        }
        if !represented.contains(&field) {
            install_field_full(must, field);
            for &storage in shape.footprint(field) {
                must.insert(MustFact::valid_storage(storage));
            }
        }
        if must.contains(&MustFact::field_full(field)) {
            expose_capture_fields(shape, field, represented, must);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn apply_intrinsic(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    call: IntrinsicCall,
    arguments: &[CallArgument],
    destination: PlaceId,
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    match call {
        IntrinsicCall::Abort => Err(Rejection::missing_transfer()),
        IntrinsicCall::TaskGroupNew => {
            let Some(slot) = slot_for_place(shape, body, destination) else {
                return Err(Rejection::missing_transfer());
            };
            install_reserved_slot(must, slot, true);
            may.insert(MayFact::Outstanding(
                slot,
                super::facts::CompletionObligation::Drain(body.id, point),
            ));
            Ok(())
        }
        IntrinsicCall::ModelUnknown => {
            let Some(slot) = slot_for_place(shape, body, destination) else {
                return Err(Rejection::missing_transfer());
            };
            install_reserved_slot(must, slot, false);
            if let Some(contract) = shape.thread_places.get(&destination) {
                contract.introduce(slot, may);
            }
            Ok(())
        }
        IntrinsicCall::SharedNew
        | IntrinsicCall::SharedRetain
        | IntrinsicCall::SharedTryClaim
        | IntrinsicCall::ClaimMut
        | IntrinsicCall::SharedPublish
        | IntrinsicCall::SharedRelease => {
            shared_operation(shape, body, call, arguments, destination, may, must)
        }
        IntrinsicCall::OpaqueValue
        | IntrinsicCall::AtomicNew
        | IntrinsicCall::AtomicRead
        | IntrinsicCall::AtomicWrite
        | IntrinsicCall::AtomicArithmetic
        | IntrinsicCall::Cancel
        | IntrinsicCall::CancellationState => {
            for argument in arguments {
                if let Some(mode) = argument.convention.reference_mode() {
                    // These operations borrow their inputs only for the call.
                    let reference = arguments::reference(shape, may, must, argument, mode)?;
                    finish_reference_argument(shape, may, must, &reference, mode);
                } else {
                    arguments::consume(shape, argument, may, must)?;
                }
            }
            intrinsic_result(shape, body, destination, must, false)
        }
        IntrinsicCall::Array => {
            if !arguments.is_empty() {
                return Err(Rejection::missing_transfer());
            }
            intrinsic_result(shape, body, destination, must, true)
        }
        IntrinsicCall::Len => {
            let [argument] = arguments else {
                return Err(Rejection::missing_transfer());
            };
            let reference = arguments::length(shape, may, must, argument)?;
            finish_reference_argument(shape, may, must, &reference, RefMode::Shared);
            intrinsic_result(shape, body, destination, must, false)
        }
        IntrinsicCall::AppendBytes => {
            let [dst, src] = arguments else {
                return Err(Rejection::missing_transfer());
            };
            let (reference, array) = array_edit_target(shape, may, must, dst, call)?;
            let source = arguments::reference(shape, may, must, src, RefMode::Shared)?;
            let nested = nested_array(shape, may, &reference, array);
            // Bytes carry no loans. Existing indices stay valid, but the
            // length of the new suffix is unknown.
            let path = nested
                .as_ref()
                .map(|_| projected_append(shape, body, may, &reference, array))
                .unwrap_or_default();
            finish_reference_argument(shape, may, must, &source, RefMode::Shared);
            finish_reference_argument(shape, may, must, &reference, RefMode::Exclusive);
            if let Some(nested) = nested {
                nested.grow(shape, must, array, &path);
            } else {
                forget_append_position(must, array);
                must.remove(&MustFact::EmptyArray(array));
                restore_array_handle(shape, must, array);
            }
            intrinsic_result(shape, body, destination, must, false)
        }
        IntrinsicCall::Push => {
            let [dst, item] = arguments else {
                return Err(Rejection::missing_transfer());
            };
            let reference = arguments::reference(shape, may, must, dst, RefMode::Exclusive)?;
            let item = arguments::value(shape, item, must)?;
            let push = |array, may: &mut MaySet, must: &mut MustSet| {
                if array_elements_pinned(shape, may, array, &reference) {
                    return Err(diagnostics::pinned_array());
                }
                let nested = nested_array(shape, may, &reference, array);
                let path = nested
                    .as_ref()
                    .map(|_| projected_append(shape, body, may, &reference, array))
                    .unwrap_or_default();
                let index = if let Some(nested) = &nested {
                    // The insertion is in an inner array. Its index cannot
                    // identify a new member of the enclosing family.
                    nested.grow(shape, must, array, &path);
                    None
                } else {
                    // Every member, including the new one, must establish the
                    // same empty subarray guarantee.
                    for (index, path) in shape.array_paths(array).iter().enumerate() {
                        if !item
                            .and_then(|x| member_path_fact(shape, x, path))
                            .is_some_and(|fact| must.contains(&fact))
                        {
                            must.remove(&MustFact::EmptyArraysAt(array, index as u32 + 1));
                        }
                    }
                    let known = append_position(must, array);
                    forget_append_position(must, array);
                    shape.array_edit_lengths().get(&point).copied().or(known)
                };
                let element = index.and_then(|i| shape.element_child(array, i));
                if let Some(item) = item {
                    // The appended index is unknown. A hole inside the item cannot
                    // be assigned to a specific prepared element of the array.
                    if yielded_reference_escape(shape, may, item) {
                        return Err(FailureReason::new(
                            Code::GeneratorBorrow,
                            "cannot append a reference that still depends on a suspended generator",
                        )
                        .with_check(Requirement::Generator, CheckOutcome::Unproven));
                    }
                    if subtree_has_hole(shape, must, may, item) {
                        return Err(FailureReason::new(
                            Code::PartialInitialization,
                            "cannot append a partially initialized value to the array",
                        )
                        .with_check(Requirement::Initialized, CheckOutcome::Unproven));
                    }
                    install_array_member(shape, may, must, item, array, element, &path);
                } else if let Some(element) = element {
                    install_field_full(must, element);
                    install_field_storage(shape, must, element);
                }
                finish_reference_argument(shape, may, must, &reference, RefMode::Exclusive);
                if nested.is_none() {
                    must.remove(&MustFact::EmptyArray(array));
                    remember_position(shape, must, array, index.and_then(|i| i.checked_add(1)));
                    restore_array_handle(shape, must, array);
                }
                Ok(())
            };
            if let Ok(array) = reference.unique_target() {
                push(array, may, must)?;
            } else {
                // A consuming iterator can return different exclusive grants.
                // Check every edit and keep only facts true for every choice.
                let holder = reference.holder()?;
                if reference.targets.is_empty()
                    || !shape
                        .array_referents
                        .get(&holder)
                        .is_some_and(|info| info.independent)
                {
                    return Err(Rejection::unresolved(Requirement::LiveDescriptor));
                }
                let mut joined = BaseState::Unreachable;
                for &array in &reference.targets {
                    if !whole_array_grant(shape, may, holder, array) {
                        return Err(Rejection::unproven(Requirement::WritePermission));
                    }
                    let (mut possible, mut definite) = (may.clone(), must.clone());
                    push(array, &mut possible, &mut definite)?;
                    joined = joined.join(&BaseState::from_sets(possible, definite));
                }
                let BaseState::Reachable {
                    may: possible,
                    must: definite,
                } = joined
                else {
                    return Err(Rejection::missing_transfer());
                };
                *may = possible;
                *must = definite;
            }
            intrinsic_result(shape, body, destination, must, false)
        }
        IntrinsicCall::Remove => {
            let [dst, index_arg] = arguments else {
                return Err(Rejection::missing_transfer());
            };
            let (reference, array) = array_edit_target(shape, may, must, dst, call)?;
            let length = append_position(must, array)
                .or_else(|| shape.array_edit_lengths().get(&point).copied());
            let index = arguments::value(shape, index_arg, must)?;
            let index_constant = match index_arg.operand {
                Operand::Local(local) => shape.constant_local(local),
                Operand::Constant(_) => None,
            };
            // Removing a member that may already be vacant would use moved
            // storage: the shift cannot fill it. A provably different constant
            // is safe; an unknown or dynamic index conservatively conflicts
            // with every prior element consumption.
            let removed_child = index_constant.and_then(|index| shape.element_child(array, index));
            let empty_box = removed_child.is_some_and(|slot| owns_empty_box(shape, must, slot));
            let nested = nested_array(shape, may, &reference, array);
            if (nested.is_some() && subtree_has_hole(shape, must, may, array))
                || member_may_be_moved(shape, may, must, array, index_constant)
                || (!empty_box
                    && prepared_member_may_be_vacant(shape, must, may, array, index_constant))
            {
                return Err(diagnostics::missing_array_element(
                    shape, body, point, array, index_arg,
                )
                .into());
            }
            // A nested hole changes position as later elements shift. Until
            // the element package can represent that shift, keep the array.
            if shape.element_slots().iter().any(|((base, index), child)| {
                *base == array
                    && index_constant.is_none_or(|removed| *index >= removed)
                    && subtree_has_hole(shape, must, may, *child)
                    && !must.contains(&MustFact::field_vacant(*child))
            }) {
                return Err(FailureReason::new(
                    Code::PartialInitialization,
                    "cannot shift partially initialized elements during removal",
                )
                .with_check(Requirement::Initialized, CheckOutcome::Unproven)
                .into());
            }
            if let Some(index) = index {
                consume_slot_facts(may, must, index);
            }
            let result = match slot_for_place(shape, body, destination) {
                Some(result) => result,
                None => return Err(Rejection::missing_transfer()),
            };
            install_reserved_slot(must, result, false);
            set_array_emptiness(shape, must, result, |_| false);
            if let Some(nested) = nested {
                // A scalar result cannot take a sibling's loans or tasks.
                // Otherwise preserve every possible source of the result.
                if !nested.independent {
                    let mut common = must.clone();
                    copy_selected_member(shape, may, &mut common, array, result);
                    for &field in &nested.fields {
                        let mut selected = must.clone();
                        copy_selected_member(shape, may, &mut selected, field, result);
                        common.retain(|fact| selected.contains(fact));
                    }
                    *must = common;
                }
                install_result_fields(shape, result, must);
                finish_reference_argument(shape, may, must, &reference, RefMode::Exclusive);
                // Removal shifts elements, not the enclosing record's fields.
                for field in nested.fields {
                    forget_append_position(must, field);
                    clear_field_tree(shape, may, must, field);
                }
                return Ok(());
            }
            select_empty_arrays(shape, must, array, result);
            if empty_box {
                must.remove(&MustFact::full(result));
                must.remove(&MustFact::can_read(result));
                must.insert(MustFact::vacant(result));
                must.insert(MustFact::owns(result));
            }
            // Without per-element families the removed element could be any
            // member. Keep the array package for the survivors and duplicate
            // it onto the result as a conservative possible package.
            if let (Some(length), Some(index)) =
                (shape.array_edit_lengths().get(&point), index_constant)
            {
                for from in index..*length {
                    let Some(source) = shape.element_child(array, from) else {
                        return Err(Rejection::missing_transfer());
                    };
                    let target = if from == index {
                        result
                    } else {
                        let Some(prior) = shape.element_child(array, from - 1) else {
                            return Err(Rejection::missing_transfer());
                        };
                        prior
                    };
                    transfer_holder_facts(may, must, source, target);
                    transfer_env_fields(shape, source, target, may, must, true);
                }
            } else {
                copy_selected_member(shape, may, must, array, result);
                install_result_fields(shape, result, must);
            }
            finish_reference_argument(shape, may, must, &reference, RefMode::Exclusive);
            // Survivors after the removed index shift left by one; members
            // before it keep their position. When the removed index is a
            // provable constant and no unknown member was consumed (otherwise
            // the vacancy check above rejected), every recorded vacancy can be
            // remapped exactly. An unknown index or a nested element layout is
            // remapped conservatively with an unknown relocation marker.
            let remaining = length.and_then(|n| n.checked_sub(1));
            if !index_constant.is_some_and(|removed| {
                remap_removed_family(shape, must, may, array, removed, remaining)
            }) {
                let relocated = selected_element_may_be_vacant(shape, must, may, array, None)
                    || may.iter().any(|fact| match fact {
                        MayFact::FamilyMemberMoved(slot, _)
                        | MayFact::CursorMemberMoved(slot, _) => {
                            *slot == array || slot_is_in_subtree(shape, *slot, array)
                        }
                        _ => false,
                    });
                clear_field_tree(shape, may, must, array);
                clear_family_move_facts(shape, may, array);
                if relocated {
                    may.insert(MayFact::family_member_moved(
                        array,
                        FamilyMemberKey::Unknown,
                    ));
                }
            }
            forget_append_position(must, array);
            remember_position(shape, must, array, remaining);
            restore_array_handle(shape, must, array);
            Ok(())
        }
        IntrinsicCall::Clear => {
            if arguments.len() != 1 {
                return Err(Rejection::missing_transfer());
            }
            let reference =
                arguments::reference(shape, may, must, &arguments[0], RefMode::Exclusive)?;
            let array = reference.unique_target()?;
            let nested = nested_array(shape, may, &reference, array);
            if !nested.as_ref().is_some_and(|n| n.independent) {
                if let Some(mut reason) = cleanup_obligation_failure(shape, body, array, may) {
                    reason.message = format!(
                        "Clearing this array would destroy a required handle, so {}",
                        reason.message
                    );
                    return Err(reason.into());
                }
            }
            if array_elements_pinned(shape, may, array, &reference) {
                return Err(diagnostics::pinned_array().into());
            }
            if let Some(loan) = outward_frame_loan(shape, may, array) {
                return Err(FailureReason::new(Code::GeneratorBorrow, "Clearing this array would destroy a generator still borrowed by a yielded value").with_check(Requirement::Generator, CheckOutcome::Unproven)
                    .with_yielded_borrow(shape, body, may, loan).into());
            }
            if let Some(nested) = nested {
                // Each array is either empty or unchanged. No particular
                // field is known to have released its element loans.
                for field in nested.fields {
                    forget_append_position(must, field);
                }
                finish_reference_argument(shape, may, must, &reference, RefMode::Exclusive);
                return intrinsic_result(shape, body, destination, must, false);
            }
            // End loans held by the array's element package. Loans that other
            // holders still hold survive, so external survivors stay tracked.
            let members = std::iter::once(array).chain(shape.field_descendants(array));
            for holder in members.flat_map(|slot| {
                std::iter::once(slot).chain(shape.env_field_slots(slot).iter().copied())
            }) {
                if !release_holder_loans(shape, may, must, holder) {
                    return Err(Rejection::unproven(Requirement::Restoration));
                }
                if holder != array {
                    consume_slot_facts(may, must, holder);
                }
            }
            may.retain(|fact| match fact {
                MayFact::Depends(slot, _)
                | MayFact::HeldBy(_, slot, _)
                | MayFact::Cardinality(slot, _)
                | MayFact::Initialization(slot, _)
                | MayFact::CapturedField(slot, _, _)
                | MayFact::Outstanding(slot, _)
                | MayFact::Implementation(slot, _)
                | MayFact::FamilyMemberMoved(slot, _)
                | MayFact::CursorMemberMoved(slot, _) => *slot != array,
                _ => true,
            });
            finish_reference_argument(shape, may, must, &reference, RefMode::Exclusive);
            // Every element is gone; precise child facts cannot survive.
            clear_field_tree(shape, may, must, array);
            clear_family_move_facts(shape, may, array);
            set_array_emptiness(shape, must, array, |_| true);
            restore_array_handle(shape, must, array);
            intrinsic_result(shape, body, destination, must, false)
        }
        IntrinsicCall::Boxed | IntrinsicCall::Unbox => {
            if arguments.len() != 1 {
                return Err(Rejection::missing_transfer());
            }
            let source = arguments::value(shape, &arguments[0], must)?;
            let result = match slot_for_place(shape, body, destination) {
                Some(result) => result,
                None => return Err(Rejection::missing_transfer()),
            };
            if let Some(source) = source {
                // Relocating a box payload while an external or frame-internal
                // self-borrow still requires its address is not supported. A
                // generator's own reserved internal loan may move with the
                // frame; every other surviving loan blocks the unbox.
                if matches!(call, IntrinsicCall::Unbox) {
                    check_unbox_payload(shape, body, may, must, source)?;
                }
                transfer_subtree_holder_facts(shape, may, must, source, result);
                transfer_env_fields(shape, source, result, may, must, true);
                move_field_tree(shape, may, must, source, result);
                install_present_field_storage(shape, must, result);
                // Boxing and unboxing move the whole value, including any
                // per-element holes recorded on its family. Carry that history
                // to the new owner so a later read of a moved element is still
                // rejected.
                transfer_family_move_facts(may, source, result);
                if matches!(call, IntrinsicCall::Boxed) {
                    retarget_self_loans(
                        may,
                        source,
                        result,
                        shape.footprint(source),
                        shape.footprint(result),
                    );
                }
                consume_slot_facts(may, must, source);
            }
            install_reserved_slot(must, result, false);
            Ok(())
        }
        IntrinsicCall::ParseI64 | IntrinsicCall::HostExchange => {
            if arguments.len() != 1 {
                return Err(Rejection::missing_transfer());
            }
            let reference = arguments::reference(shape, may, must, &arguments[0], RefMode::Shared)?;
            finish_reference_argument(shape, may, must, &reference, RefMode::Shared);
            // The result is independent of the request. A host reply is an
            // owned array with the same permissions as an array constructor.
            intrinsic_result(
                shape,
                body,
                destination,
                must,
                call == IntrinsicCall::HostExchange,
            )
        }
        IntrinsicCall::MatrixFromValues => {
            apply_matrix_from_values(shape, body, point, arguments, destination, may, must)
        }
        IntrinsicCall::MatrixRows => {
            apply_matrix_rows(shape, body, point, arguments, destination, may, must)
        }
        IntrinsicCall::RowCount | IntrinsicCall::ColumnCount => {
            apply_row_metadata(shape, body, arguments, destination, may, must)
        }
        IntrinsicCall::SplitRows => {
            apply_split_rows(shape, body, point, arguments, destination, may, must)
        }
        IntrinsicCall::TakeRow => {
            apply_take_row(shape, body, point, arguments, destination, may, must)
        }
        IntrinsicCall::AppendRows => apply_append_rows(shape, point, arguments, may, must),
        IntrinsicCall::TryRowLayout => {
            apply_try_row_layout(shape, body, point, arguments, destination, may, must)
        }
        IntrinsicCall::ElementMut => {
            apply_element_mut(shape, body, point, arguments, destination, may, must)
        }
        IntrinsicCall::RecombineRows => {
            apply_recombine_rows(shape, body, point, arguments, destination, may, must)
                .map_err(Into::into)
        }
        IntrinsicCall::SelectView(mode) => {
            sequences::select(shape, body, mode, arguments, destination, may, must)
        }
        IntrinsicCall::SplitAt => {
            sequences::split(shape, body, point, arguments, destination, may, must)
        }
        IntrinsicCall::RecombineSlices => {
            sequences::recombine(shape, body, arguments, destination, may, must)
        }
    }
}

fn saved_borrows(may: &MaySet) -> impl Iterator<Item = (SlotId, LoanRoleId)> + '_ {
    may.iter().filter_map(|fact| match *fact {
        MayFact::Depends(frame, DependencyTarget::SavedBorrow(loan)) => Some((frame, loan)),
        _ => None,
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Relocation {
    Move,
    Unbox,
}

/// A handle move leaves the payload at its current address. Unboxing
/// relocates exactly one payload and leaves any nested handles intact.
fn relocates_frame(shape: &ContextShape, root: SlotId, frame: SlotId, op: Relocation) -> bool {
    let inline = |slot| {
        !shape.is_owned_array_slot(slot)
            && !shape.is_claim_slot(slot)
            && (!shape.is_box_slot(slot) || (slot == root && op == Relocation::Unbox))
    };
    inline(frame) && storage_subtree(shape, root, inline).contains(&frame)
}

fn saved_inline_borrow(
    shape: &ContextShape,
    may: &MaySet,
    root: SlotId,
    op: Relocation,
) -> Option<LoanRoleId> {
    saved_borrows(may)
        .find_map(|(frame, loan)| relocates_frame(shape, root, frame, op).then_some(loan))
}

/// A shared body slot can represent an independent sibling or a frame in
/// a separate allocation. Keep the conservative answer for unknown owners.
fn saved_in_stationary_frame(
    shape: &ContextShape,
    may: &MaySet,
    root: SlotId,
    loan: LoanRoleId,
    target: SlotId,
) -> bool {
    if !saved_frame_borrow(shape, may, loan, target) {
        return false;
    }
    let mut found = false;
    for (frame, saved) in saved_borrows(may) {
        if saved == loan {
            if relocates_frame(shape, root, frame, Relocation::Move) {
                return false;
            }
            found = true;
        }
    }
    found
}

/// Check that unboxing can relocate the payload without invalidating a live loan.
///
/// The generator's reserved internal self-loan can move with the frame. Any
/// other loan aimed into the payload — a yielded child, a saved self-borrow, or
/// an ordinary reference — requires a stable payload address and blocks the
/// relocation.
fn check_unbox_payload(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    source: SlotId,
) -> Result<(), FailureReason> {
    if let Some(loan) = saved_inline_borrow(shape, may, source, Relocation::Unbox) {
        return Err(FailureReason::new(
            Code::GeneratorBorrow,
            "finish the suspended generator before unboxing its borrowed frame",
        )
        .with_check(Requirement::Generator, CheckOutcome::Unproven)
        .with_loan(shape, body, loan));
    }
    let resume_loans: BTreeSet<LoanRoleId> = shape
        .resume_loans()
        .values()
        .map(|roles| roles.loan)
        .collect();
    // A structural frame loan can have several holders, one per instance.
    // Only outward loans still need checking after the saved-borrow check.
    let mut roots: BTreeSet<LoanRoleId> = std::iter::once(source)
        .chain(shape.field_descendants(source))
        .filter_map(|slot| shape.frame_value(slot).map(|schema| schema.internal))
        .collect();
    for loan in may.live_loans() {
        let mut holders = may.holders(loan);
        if shape.loan_mode(loan).is_none()
            && may.parents(loan).next().is_none()
            && holders.next() == Some(source)
            && holders.all(|holder| holder == source)
        {
            roots.insert(loan);
        }
    }
    let mut frame_owned = roots.clone();
    loop {
        let mut grew = false;
        for fact in may.iter() {
            if let MayFact::Parent(child, parent) = fact {
                if frame_owned.contains(parent)
                    && !resume_loans.contains(child)
                    && loan_has_holder(may, *child)
                    && frame_owned.insert(*child)
                {
                    grew = true;
                }
            }
        }
        if !grew {
            break;
        }
    }
    let has_frame_descendant = frame_owned
        .iter()
        .any(|loan| !roots.contains(loan) && !saved_borrows(may).any(|(_, saved)| saved == *loan));
    let completed_frame = std::iter::once(source)
        .chain(shape.field_descendants(source).iter().copied())
        .any(|slot| {
            shape.is_generator_frame_slot(slot) && must.contains(&MustFact::frame_completed(slot))
        });
    for loan in may.live_loans() {
        if shape.is_generator_internal_loan(loan) || !loan_has_holder(may, loan) {
            continue;
        }
        let targets_payload = may
            .targets(loan)
            .any(|slot| slot_is_in_subtree(shape, slot, source));
        // A call summary may retain only the address/lifetime requirement and
        // drop the concrete target. A live loan with an address or lifetime
        // requirement and no surviving target evidence still pins the
        // relocated payload allocation. A loan that still names an external
        // target (for example `Box<&mut x>` after unboxing) relocates only the
        // reference cell, not that target, so it does not block the unbox.
        let has_payload_requirement = may.iter().any(|fact| match fact {
            MayFact::NeedsAddress(candidate, _) | MayFact::NeedsLifetime(candidate, _) => {
                *candidate == loan
            }
            _ => false,
        });
        let has_any_target = may.targets(loan).next().is_some();
        if (targets_payload || (has_payload_requirement && !has_any_target))
            && !frame_owned.contains(&loan)
        {
            return Err(FailureReason::new(
                Code::SurvivingDependency,
                "cannot unbox this value while its contents may still be borrowed",
            )
            .with_check(Requirement::AddressStable, CheckOutcome::Unproven)
            .with_loan(shape, body, loan)
            .with_note("end the borrow before moving the contents out of the box"));
        }
    }
    // A suspended generator frame still has to execute its completion cleanup;
    // a saved self-borrow descendant pins the payload until the frame is
    // completed. The reserved internal self-loan itself moves with the frame.
    if has_frame_descendant && !completed_frame {
        return Err(FailureReason::new(
            Code::GeneratorBorrow,
            "finish the suspended generator before unboxing its borrowed frame",
        )
        .with_check(Requirement::Generator, CheckOutcome::Unproven));
    }
    Ok(())
}

/// Transfer a call to an intrinsic whose specific contract is not modeled yet.
///
/// The result is deliberately conservative rather than a no-op: every local
/// argument is consumed, reference-argument loans are ended with the ordinary
/// restoration rule, and the destination is installed as a fresh ordinary
/// value. This keeps an unrelated genuine `Bad` observable while the solver
/// still reports the deferred intrinsic as a structured unsupported feature
/// when no `Bad` exists.
#[allow(clippy::too_many_arguments)]
pub(crate) fn transfer_deferred_intrinsic_call(
    shape: &ContextShape,
    body: &TypedBody,
    input: &AbstractState,
    arguments: &[CallArgument],
    destination: PlaceId,
    continuation: BlockId,
) -> CheckedEdges {
    let Some(destination_slot) = slot_for_place(shape, body, destination) else {
        return CheckedEdges::bad();
    };
    let mut output = AbstractState::new();
    for (key, base) in input.iter() {
        let BaseState::Reachable { may, must } = base else {
            output.insert(key.clone(), base.clone());
            continue;
        };
        let mut may = may.clone();
        let mut must = must.clone();
        for argument in arguments {
            let Operand::Local(local) = argument.operand else {
                continue;
            };
            let Some(slot) = shape.direct_local_slot(local) else {
                return CheckedEdges::bad();
            };
            if argument.convention.reference_mode().is_some()
                && !release_holder_loans(shape, &mut may, &mut must, slot)
            {
                return CheckedEdges::bad();
            }
            consume_slot_facts(&mut may, &mut must, slot);
        }
        install_reserved_slot(&mut must, destination_slot, false);
        let key = clear_carrier_label(shape, body, destination, shape.canonical_partition_key(key));
        output.insert_join(key, BaseState::from_sets(may, must));
    }
    CheckedEdges::success(vec![(continuation, output)])
}

/// A grant to one member's array can name the enclosing family. Only
/// a grant to the handle itself permits a strong update. An erased
/// family can have no prepared fields and still own other members.
struct NestedArray {
    fields: Vec<SlotId>,
    independent: bool,
}

fn whole_array_grant(shape: &ContextShape, may: &MaySet, holder: SlotId, target: SlotId) -> bool {
    shape.is_owned_array_slot(target)
        && shape
            .array_referents
            .get(&holder)
            .is_none_or(|info| Some(info.ty) == shape.array_type(target))
        && !loans_held_by(may, holder).into_iter().any(|loan| {
            shape.selects_array_payload(loan, target)
                || indexed_member(shape, may, loan, target).is_some()
        })
}

fn nested_array(
    shape: &ContextShape,
    may: &MaySet,
    reference: &ReferenceArgument,
    target: SlotId,
) -> Option<NestedArray> {
    let holder = reference.slot?;
    let referent = shape.array_referents.get(&holder);
    if whole_array_grant(shape, may, holder, target) {
        return None;
    }
    let fields = shape
        .field_descendants(target)
        .into_iter()
        .filter(|&field| shape.is_owned_array_slot(field))
        .collect();
    Some(NestedArray {
        fields,
        independent: referent.is_some_and(|info| info.independent),
    })
}

impl NestedArray {
    /// A new inner member disproves universal emptiness at deeper levels.
    /// The enclosing length and the other members remain unchanged.
    fn grow(&self, shape: &ContextShape, must: &mut MustSet, target: SlotId, path: &[MemberStep]) {
        let prefix = path.strip_suffix(&[MemberStep::Each]).unwrap_or_default();
        weaken_array_paths(shape, must, target, prefix, None);
        for &field in &self.fields {
            set_array_emptiness(shape, must, field, |_| false);
        }
    }
}

/// A length change can move the backing array or shift its elements.
fn array_edit_target(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    argument: &CallArgument,
    call: IntrinsicCall,
) -> TransferResult<(ReferenceArgument, SlotId)> {
    let reference = arguments::access(shape, may, must, argument, RefMode::Exclusive)?;
    let array = reference.unique_target()?;
    let holder = reference.holder()?;
    // A dynamic receiver can hide the path to an inner array. Removing
    // independent data needs no precise path: the nested transfer checks
    // the whole family for holes and invalidates all possible positions.
    if members::unresolved_grant(shape, may, holder, array)
        && !(call == IntrinsicCall::Remove
            && members::independent_array_grant(shape, may, holder, array))
    {
        return Err(Rejection::unresolved(Requirement::LiveDescriptor));
    }
    if array_elements_pinned(shape, may, array, &reference) {
        return Err(diagnostics::pinned_array().into());
    }
    Ok((reference, array))
}

/// Relocating or destroying elements requires exclusive access to their storage.
fn array_elements_pinned(
    shape: &ContextShape,
    may: &MaySet,
    array: SlotId,
    reference: &ReferenceArgument,
) -> bool {
    let mut exempt_relocated: BTreeSet<LoanRoleId> = BTreeSet::new();
    if let Some(reference_slot) = reference.slot {
        exempt_relocated.extend(loans_held_by(may, reference_slot));
        include_parent_loans(may, &mut exempt_relocated);
    }
    if exempt_relocated
        .iter()
        .any(|loan| shape.is_matrix_element_loan(*loan))
    {
        return true;
    }
    if live_loan_needs_address_except(may, &subtree_footprint(shape, array), &exempt_relocated) {
        return true;
    }
    // Only a saved address or a surviving yielded item pins a suspended frame.
    may.iter().any(|fact| {
        matches!(fact,
        MayFact::Depends(slot, crate::analysis::facts::DependencyTarget::Cell(storage))
            if (*slot == array || shape.is_in_storage_subtree(*slot, array))
                && shape.frame_values().values().any(|frame| frame.child_storage.contains(storage)))
    })
}

pub(super) fn sequence_metadata_readable(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    slot: SlotId,
    holder: Option<SlotId>,
) -> bool {
    !must.contains(&MustFact::vacant(slot))
        && !access_conflicts_with_child_loan(shape, may, must, slot, holder, false)
        && (read_authorized(shape, may, must, slot, holder)
            || shape.field_children(slot).iter().any(|field| {
                shape.is_element_slot(*field)
                    && (must.contains(&MustFact::field_full(*field))
                        || must.contains(&MustFact::field_vacant(*field)))
            }))
}

/// Validate one by-value argument. Returns the slot to consume, or `None` for
/// a constant operand.
/// The provable integer value of one value argument, when preparation resolved
/// the local to a single constant.
fn constant_value_argument(shape: &ContextShape, argument: &CallArgument) -> Option<u64> {
    match argument.operand {
        Operand::Local(local) => shape.constant_local(local),
        Operand::Constant(_) => None,
    }
}

/// Remember that a covered row group was destroyed without being appended.
/// The marker is a may fact so it survives joins with the exhaustion edge.
const COVERAGE_LOSS_KEY_BASE: u64 = u64::MAX - u32::MAX as u64;

fn coverage_loss_key(port: crate::ids::DomainPortId) -> FamilyMemberKey {
    FamilyMemberKey::Constant(COVERAGE_LOSS_KEY_BASE + port.raw_u64())
}

fn coverage_loss_port(key: FamilyMemberKey) -> Option<crate::ids::DomainPortId> {
    let FamilyMemberKey::Constant(raw) = key else {
        return None;
    };
    let offset = raw.checked_sub(COVERAGE_LOSS_KEY_BASE)?;
    u32::try_from(offset)
        .ok()
        .map(crate::ids::DomainPortId::from_u32)
}

/// Release or copy one inspected reference argument.
///
/// A shared reference passed from a non-temporary binding is copied and leaves
/// the binding's loan untouched. Shared temporaries, exclusive references, and
/// values passed by move release their holder and end the loan when no other
/// holder remains, restoring target access.
fn finish_reference_argument(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &mut MustSet,
    reference: &ReferenceArgument,
    mode: RefMode,
) {
    let Some(slot) = reference.slot else {
        return;
    };
    if !matches!(mode, RefMode::Shared) || shape.slot_is_temporary(slot) {
        let _ = release_holder_loans(shape, may, must, slot);
        consume_slot_facts(may, must, slot);
    }
}

/// Storage reachable through exclusive references. Both a call and a
/// claim publication can hand off a reference to another reference.
#[derive(Default)]
pub(super) struct ExclusiveAccess {
    pub(super) grants: BTreeSet<LoanRoleId>,
    // Keep one origin for each target so a failed handoff can name it.
    pub(super) targets: BTreeMap<SlotId, LoanRoleId>,
    storage: BTreeSet<SlotId>,
}

pub(super) fn exclusive_access(
    shape: &ContextShape,
    may: &MaySet,
    loans: &BTreeSet<LoanRoleId>,
) -> ExclusiveAccess {
    let mut access = ExclusiveAccess::default();
    let mut pending: Vec<_> = loans.iter().copied().collect();
    while let Some(loan) = pending.pop() {
        if !access.grants.insert(loan) || shape.loan_mode(loan) == Some(RefMode::Shared) {
            continue;
        }
        for target in may.targets(loan) {
            access.targets.insert(target, loan);
            // Only visible fields can lend another reference. A generator
            // releases its private frame locals as it advances.
            for slot in std::iter::once(target).chain(shape.field_descendants(target)) {
                if access.storage.insert(slot)
                    && shape.slot_convention(slot)
                        == Some(super::shape::OwnershipConvention::Reference)
                {
                    pending.extend(loans_held_by(may, slot));
                }
            }
        }
    }
    access
}

/// The next claimant must receive a complete value with no outstanding
/// reborrow. Check the target storage because a child borrow can outlive
/// the intermediate reference that produced it.
fn check_published_references(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    admitted: &BTreeSet<LoanRoleId>,
) -> Result<(), FailureReason> {
    let mut access = exclusive_access(shape, may, admitted);
    if access.targets.is_empty() {
        return Ok(());
    }
    for (target, loan) in access.targets {
        if !reference_target_full(shape, must, target) {
            return Err(FailureReason::new(
                Code::PartialInitialization,
                "restore the value behind the stored reference before publishing",
            )
            .with_check(Requirement::Restoration, CheckOutcome::Unproven)
            .with_loan(shape, body, loan));
        }
    }
    include_parent_loans(may, &mut access.grants);
    for fact in may {
        let MayFact::Targets(loan, target) = *fact else {
            continue;
        };
        if access.storage.contains(&target)
            && !access.grants.contains(&loan)
            && may.contains(&MayFact::live_loan(loan))
        {
            return Err(FailureReason::new(
                Code::InvalidClaim,
                "cannot publish while a stored exclusive reference is borrowed",
            )
            .with_check(Requirement::NoConflictingLoan, CheckOutcome::Unproven)
            .with_loan(shape, body, loan));
        }
    }
    Ok(())
}

fn shared_operation(
    shape: &ContextShape,
    body: &TypedBody,
    call: IntrinsicCall,
    args: &[CallArgument],
    destination: PlaceId,
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    use super::facts::CompletionObligation;
    let [arg] = args else {
        return Err(Rejection::missing_transfer());
    };
    let Some(result) = slot_for_place(shape, body, destination) else {
        return Err(Rejection::missing_transfer());
    };
    match call {
        IntrinsicCall::SharedNew => {
            let source = arguments::value(shape, arg, must)?;
            if let Some(source) = source {
                if subtree_has_hole(shape, must, may, source) {
                    return Err(FailureReason::new(
                        Code::PartialInitialization,
                        "initialize every part of the value before sharing it",
                    )
                    .with_check(Requirement::Initialized, CheckOutcome::Unproven)
                    .into());
                }
                let slots: BTreeSet<_> = subtree_slots(shape, source).into_iter().collect();
                if may
                    .iter()
                    .any(|fact| matches!(fact, MayFact::Outstanding(s, _) if slots.contains(s)))
                {
                    return Err(FailureReason::new(Code::InvalidTransfer, "join pending tasks and publish outstanding claims before sharing this value").with_check(Requirement::Transfer, CheckOutcome::Unproven).into());
                }
                // A retained handle shares the entire package, including any
                // closures and borrowed values reachable through its payload.
                let send = super::thread::can_send(shape, may, must, source);
                // Captures use separate slots outside the structural
                // field tree. Their lenders must outlive every handle.
                transfer_subtree_holder_facts(shape, may, must, source, result);
                let mut held = Vec::new();
                may.retain(|fact| match *fact {
                    MayFact::HeldBy(loan, slot, _) if slots.contains(&slot) => {
                        held.push(MayFact::held_by(loan, result));
                        false
                    }
                    // A handle has no callable identity of its own.
                    MayFact::Implementation(slot, _) if slot == result => false,
                    _ => true,
                });
                may.extend(held);
                super::thread::Contract::shared_payload(send).replace_restrictions(result, may);
                consume_slot_facts(may, must, source);
            }
        }
        IntrinsicCall::SharedRetain | IntrinsicCall::SharedTryClaim => {
            let reference = arguments::reference(shape, may, must, arg, RefMode::Shared)?;
            let dest = if call == IntrinsicCall::SharedTryClaim {
                let [claim] = shape.field_children(result) else {
                    return Err(Rejection::missing_transfer());
                };
                *claim
            } else {
                result
            };
            let origin = reference
                .unique_target()
                .ok()
                .and_then(|slot| shared_origin(must, slot));
            set_shared_origin(must, dest, origin);
            for target in &reference.targets {
                copy_holder_facts(may, *target, dest);
            }
            finish_reference_argument(shape, may, must, &reference, RefMode::Shared);
            if call == IntrinsicCall::SharedTryClaim {
                install_field_full(must, dest);
                let [payload] = shape.field_children(dest) else {
                    return Err(Rejection::missing_transfer());
                };
                install_field_full(must, *payload);
                install_field_storage(shape, must, *payload);
                install_result_fields(shape, *payload, must);
                copy_holder_facts(may, dest, *payload);
                may.insert(MayFact::Outstanding(dest, CompletionObligation::Publish));
            }
        }
        IntrinsicCall::ClaimMut => {
            let reference = arguments::reference(shape, may, must, arg, RefMode::Exclusive)?;
            let holder = reference.holder()?;
            let claim = reference.unique_target()?;
            let [payload] = shape.field_children(claim) else {
                return Err(Rejection::missing_transfer());
            };
            let loans = loans_held_by(may, holder);
            for loan in loans {
                // The claim stays in its owner's field. Its borrow now
                // reaches separately allocated data, whose initialization
                // is checked on publication.
                may.remove(&MayFact::DropGuard(loan, super::facts::DropGuard::Field));
                may.remove(&MayFact::targets(loan, claim));
                may.insert(MayFact::targets(loan, *payload));
            }
            move_holder_facts(may, holder, result, |_| None);
            consume_slot_facts(may, must, holder);
        }
        IntrinsicCall::SharedPublish | IntrinsicCall::SharedRelease => {
            let slot = arguments::owned(shape, arg, must)?;
            if call == IntrinsicCall::SharedPublish {
                // A suspended frame can own a partially consumed iterator.
                // Its saved locals are checked in the generator body. Only
                // holes in the claim's value itself prevent publication.
                let visible = shape.value_slots(slot).collect();
                if has_hole(must, may, slot, &visible, |_| false) {
                    return Err(FailureReason::new(
                        Code::PartialInitialization,
                        "restore all moved or missing fields before publishing this claim",
                    )
                    .with_check(Requirement::Restoration, CheckOutcome::Unproven)
                    .into());
                }
                if !may.remove(&MayFact::Outstanding(slot, CompletionObligation::Publish)) {
                    return Err(FailureReason::new(
                        Code::InvalidClaim,
                        "only an outstanding claim can be published",
                    )
                    .with_check(Requirement::Publication, CheckOutcome::Unproven)
                    .into());
                }
                let [payload] = shape.field_children(slot) else {
                    return Err(Rejection::missing_transfer());
                };
                // Other retained handles can already belong to another thread.
                if !super::thread::can_send(shape, may, must, *payload) {
                    return Err(FailureReason::new(
                        Code::ThreadSafety,
                        "cannot publish a payload that does not satisfy Send",
                    )
                    .with_check(Requirement::ThreadSafety, CheckOutcome::Unproven)
                    .with_note("other threads may already hold a handle to the shared value")
                    .into());
                }
                let admitted = loans_held_by(may, slot);
                let members: BTreeSet<_> = subtree_slots(shape, *payload).into_iter().collect();
                check_published_references(shape, body, may, must, &admitted)?;
                for &child in &members {
                    if let Some(loan) = loans_held_by(may, child).into_iter().find(|&loan| {
                        let targets = loan_targets(may, &[loan]);
                        let frame_root = shape
                            .frame_value(child)
                            .is_some_and(|frame| frame.internal == loan);
                        !admitted.contains(&loan)
                            && !frame_root
                            && (targets.is_empty() || !targets.is_subset(&members))
                    }) {
                        return Err(FailureReason::new(
                            Code::InvalidClaim,
                            "cannot publish a new reference to storage outside the shared value",
                        )
                        .with_check(Requirement::Publication, CheckOutcome::Unproven)
                        .with_loan(shape, body, loan)
                        .with_note(
                            "store an owned value or use a reference already held by the group",
                        )
                        .into());
                    }
                }
                if let Some(loan) = outward_frame_loan(shape, may, *payload) {
                    return Err(FailureReason::new(
                        Code::GeneratorBorrow,
                        "cannot publish while a yielded value still borrows the generator",
                    )
                    .with_check(Requirement::Generator, CheckOutcome::Unproven)
                    .with_yielded_borrow(shape, body, may, loan)
                    .into());
                }
                // try_claim mirrors the handle's loans on the payload.
                // Retire those copies before releasing the claim itself so
                // the last holder restores access to the original lender.
                may.retain(|fact| {
                    !matches!(fact,
                        MayFact::HeldBy(loan, holder, _)
                            if admitted.contains(loan) && members.contains(holder)
                    )
                });
            }
            if let Err(error) = drop_slot(shape, slot, &BTreeSet::new(), true, true, may, must) {
                let message = if call == IntrinsicCall::SharedPublish {
                    "cannot publish while a borrow or another dependency on the payload survives"
                } else {
                    "cannot release the handle while another value depends on its storage"
                };
                return Err(error
                    .explain(shape, body, || {
                        FailureReason::new(Code::SurvivingDependency, message)
                    })
                    .into());
            }
        }
        _ => unreachable!(),
    }
    install_reserved_slot(must, result, true);
    Ok(())
}

fn intrinsic_result(
    shape: &ContextShape,
    body: &TypedBody,
    destination: PlaceId,
    must: &mut MustSet,
    writable: bool,
) -> TransferResult<()> {
    let Some(result) = slot_for_place(shape, body, destination) else {
        return Err(Rejection::missing_transfer());
    };
    install_reserved_slot(must, result, writable);
    Ok(())
}

fn shared_origins(must: &MustSet, slot: SlotId) -> impl Iterator<Item = GroupOriginId> + '_ {
    must.details()
        .range(MustFact::SharedOrigin(slot, GroupOriginId::from_u32(0))..)
        .map_while(move |fact| match *fact {
            MustFact::SharedOrigin(s, origin) if s == slot => Some(origin),
            _ => None,
        })
}

/// Only a definite origin can narrow the set of possible publications.
/// Losing this fact on a join or a dynamic array index is conservative.
pub(super) fn shared_origin(must: &MustSet, slot: SlotId) -> Option<GroupOriginId> {
    let mut origins = shared_origins(must, slot);
    let first = origins.next()?;
    origins.next().is_none().then_some(first)
}

fn set_shared_origin(must: &mut MustSet, slot: SlotId, id: Option<GroupOriginId>) {
    let prior: Vec<_> = shared_origins(must, slot).collect();
    for old in prior {
        must.remove(&MustFact::SharedOrigin(slot, old));
    }
    if let Some(id) = id {
        must.insert(MustFact::SharedOrigin(slot, id));
    }
}

fn move_shared_origin(must: &mut MustSet, source: SlotId, destination: SlotId) {
    if source != destination {
        let origin = shared_origin(must, source);
        if let Some(id) = origin {
            must.remove(&MustFact::SharedOrigin(source, id));
        }
        set_shared_origin(must, destination, origin);
    }
}

/// A dispatch selects an implementation that actually has this field.
/// A later invocation can consume it, even if it was ready at acquisition.
pub(super) fn capture_ready(may: &MaySet, must: &MustSet, field: SlotId) -> bool {
    must.contains(&MustFact::full(field))
        || must.contains(&MustFact::field_full(field))
        || (must.contains(&MustFact::CaptureReady(field))
            && !must.contains(&MustFact::vacant(field))
            && !may.contains(&MayFact::initialization(field, InitAlternative::Vacant)))
}

/// Install a definitely initialized capture in a freshly claimed payload.
pub(super) fn install_claimed_capture(shape: &ContextShape, must: &mut MustSet, slot: SlotId) {
    install_field_storage(shape, must, slot);
    install_reserved_slot(must, slot, true);
    install_result_fields(shape, slot, must);
}

fn install_reserved_slot(must: &mut MustSet, slot: SlotId, writable: bool) {
    must.remove(&MustFact::vacant(slot));
    must.insert(MustFact::full(slot));
    must.insert(MustFact::owns(slot));
    must.insert(MustFact::can_read(slot));
    if writable {
        must.insert(MustFact::can_write(slot));
    }
}

fn install_group_slot(must: &mut MustSet, slot: SlotId, port: DomainPortId, writable: bool) {
    install_reserved_slot(must, slot, writable);
    must.insert(MustFact::belongs_to(slot, port));
}

fn port_of(must: &MustSet, slot: SlotId) -> Option<DomainPortId> {
    must.details().iter().find_map(|fact| match fact {
        MustFact::BelongsTo(candidate, port) if *candidate == slot => Some(*port),
        _ => None,
    })
}

/// The current coverage mask for one source-domain port.
fn cover_mask(must: &MustSet, port: DomainPortId) -> Option<GroupMask> {
    must.details().iter().find_map(|fact| match fact {
        MustFact::Covers(candidate, groups) if *candidate == port => Some(*groups),
        _ => None,
    })
}

/// Replace the coverage fact for one port. An empty mask removes the fact.
fn set_cover(must: &mut MustSet, port: DomainPortId, groups: GroupMask) {
    must.retain_details(
        |fact| !matches!(fact, MustFact::Covers(candidate, _) if *candidate == port),
    );
    if !groups.is_empty() {
        must.insert(MustFact::covers(port, groups));
    }
}

fn mask_with_role(mut mask: GroupMask, role: GroupRoleId) -> GroupMask {
    if let Ok(next) = mask.with(role.raw()) {
        mask = next;
    }
    mask
}

fn mask_without_role(mut mask: GroupMask, role: GroupRoleId) -> GroupMask {
    mask.remove(role.raw());
    mask
}

fn add_cover_role(must: &mut MustSet, port: DomainPortId, role: GroupRoleId) {
    let mask = mask_with_role(cover_mask(must, port).unwrap_or_default(), role);
    set_cover(must, port, mask);
}

fn remove_cover_role(must: &mut MustSet, port: DomainPortId, role: GroupRoleId) {
    let Some(mask) = cover_mask(must, port) else {
        return;
    };
    set_cover(must, port, mask_without_role(mask, role));
}

/// Replace one role by the consumed outputs in a coverage mask.
fn replace_cover_role(
    must: &mut MustSet,
    port: DomainPortId,
    old: Option<GroupRoleId>,
    new: &[GroupRoleId],
) {
    let mut next = cover_mask(must, port).unwrap_or_default();
    if let Some(old) = old {
        next = mask_without_role(next, old);
    }
    for role in new {
        next = mask_with_role(next, *role);
    }
    set_cover(must, port, next);
}

/// Rename a role in every coverage mask that currently contains it.
///
/// Moving one prepared group slot into another preserves the represented
/// domain but changes the static slot that names the group. Renaming keeps the
/// mask connected without inventing a new occurrence.
fn rename_cover_role(must: &mut MustSet, old: GroupRoleId, new: GroupRoleId) {
    if old == new {
        return;
    }
    let ports: Vec<DomainPortId> = must
        .details()
        .iter()
        .filter_map(|fact| match fact {
            MustFact::Covers(port, mask) if mask.contains(old.raw()) => Some(*port),
            _ => None,
        })
        .collect();
    for port in ports {
        if let Some(mask) = cover_mask(must, port) {
            let mask = mask_with_role(mask_without_role(mask, old), new);
            set_cover(must, port, mask);
        }
    }
}

/// Keep coverage attached when a whole group value moves between slots.
fn rename_slot_group_role(
    shape: &ContextShape,
    must: &mut MustSet,
    source: SlotId,
    destination: SlotId,
) {
    if let (Some(old), Some(new)) = (shape.group_role(source), shape.group_role(destination)) {
        rename_cover_role(must, old, new);
    }
}

/// Keep coverage attached when an aggregate value moves between slots.
///
/// A structural child position that carries a matrix or row-view has its own
/// group role. Matching children by relative field steps renames each pair so
/// a coverage mask follows the value into the destination vocabulary.
fn transfer_aggregate_domain_facts(
    shape: &ContextShape,
    must: &mut MustSet,
    source: SlotId,
    destination: SlotId,
) {
    for (from, to) in
        std::iter::once((source, destination)).chain(shape.field_pairs(source, destination))
    {
        move_enrollments(must, from, to);
        transfer_domain_facts(must, from, to);
        rename_slot_group_role(shape, must, from, to);
    }
}

fn is_domain_loan(shape: &ContextShape, may: &MaySet, loan: LoanRoleId) -> bool {
    if shape.is_matrix_domain_loan(loan) {
        return true;
    }
    may.iter().any(|fact| match fact {
        MayFact::Targets(candidate, target) => *candidate == loan && shape.is_matrix_slot(*target),
        _ => false,
    })
}

fn domain_loans_held(shape: &ContextShape, may: &MaySet, holder: SlotId) -> Vec<LoanRoleId> {
    loans_held_by(may, holder)
        .into_iter()
        .filter(|&loan| is_domain_loan(shape, may, loan))
        .collect()
}

/// The matrix, not its temporary view, owns references stored in cells.
/// Without a per-cell layout, retain all possible shared grants. Do not
/// duplicate exclusive grants or discard callback environments.
fn matrix_reference_grants(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &MustSet,
    view: SlotId,
    value: SlotId,
    writing: bool,
) -> bool {
    let targets = loan_targets(may, &domain_loans_held(shape, may, view));
    let Some(&matrix) = targets.first().filter(|_| targets.len() == 1) else {
        return false;
    };
    let mut holders = Vec::new();
    for slot in shape.value_slots(value) {
        if shape.callable_position(slot).is_some() || !shape.env_field_slots(slot).is_empty() {
            return false;
        }
        if shape.slot_convention(slot) == Some(OwnershipConvention::Reference)
            || (shape.is_box_slot(slot) && shape.field_children(slot).is_empty())
        {
            holders.push(slot);
        }
    }
    if holders.is_empty() {
        return false;
    }
    let loans = if writing {
        shape
            .value_slots(value)
            .flat_map(|slot| loans_held_by(may, slot))
            .collect()
    } else {
        loans_held_by(may, matrix)
    };
    if loans.is_empty()
        || loans
            .iter()
            .any(|&loan| shape.loan_mode(loan) != Some(RefMode::Shared))
    {
        return false;
    }
    if writing {
        super::thread::summary(shape, may, must, value).introduce(matrix, may);
        may.extend(loans.into_iter().map(|loan| MayFact::held_by(loan, matrix)));
    } else {
        for loan in loans {
            for &holder in &holders {
                inherit_grant(shape, may, matrix, holder, loan);
            }
        }
    }
    true
}

fn all_loans_held(may: &MaySet, holder: SlotId) -> Vec<LoanRoleId> {
    loans_held_by(may, holder).into_iter().collect()
}

pub(super) fn loan_targets(may: &MaySet, loans: &[LoanRoleId]) -> BTreeSet<SlotId> {
    loans.iter().flat_map(|&loan| may.targets(loan)).collect()
}

fn end_loans(may: &mut MaySet, loans: &BTreeSet<LoanRoleId>) {
    if loans.is_empty() {
        return;
    }
    may.retain(|fact| !fact.ends_with_loans(loans));
}

fn install_loan_facts(
    shape: &ContextShape,
    may: &mut MaySet,
    loan: LoanRoleId,
    holder: SlotId,
    target: SlotId,
    allocation: crate::ids::AllocationRoleId,
    fallback_storage: &[StorageRoleId],
) {
    may.insert(MayFact::live_loan(loan));
    may.insert(MayFact::held_by(loan, holder));
    may.insert(MayFact::targets(loan, target));
    let footprint = shape.footprint(target);
    let storage: &[StorageRoleId] = if footprint.is_empty() {
        fallback_storage
    } else {
        footprint
    };
    for role in storage {
        may.insert(MayFact::needs_address(loan, *role));
    }
    may.insert(MayFact::needs_lifetime(loan, allocation));
}

fn transfer_domain_facts(must: &mut MustSet, source: SlotId, destination: SlotId) {
    if source == destination {
        return;
    }
    let facts: Vec<MustFact> = must.details().iter().copied().collect();
    for fact in facts {
        match fact {
            MustFact::BelongsTo(slot, port) if slot == source => {
                must.insert(MustFact::belongs_to(destination, port));
            }
            MustFact::ViewRoot(view, root) if view == source => {
                must.insert(MustFact::ViewRoot(destination, root));
            }
            MustFact::SameSource(left, right) if left == source && right != destination => {
                must.insert(MustFact::same_source(destination, right));
            }
            MustFact::SameSource(left, right) if right == source && left != destination => {
                must.insert(MustFact::same_source(destination, left));
            }
            MustFact::Separate(left, right) if left == source && right != destination => {
                must.insert(MustFact::separate(destination, right));
            }
            MustFact::Separate(left, right) if right == source && left != destination => {
                must.insert(MustFact::separate(destination, left));
            }
            _ => {}
        }
    }
    close_same_source(must);
}

fn remove_domain_slot_facts(must: &mut MustSet, slot: SlotId) {
    must.retain_details(|fact| match fact {
        MustFact::BelongsTo(candidate, _) => *candidate != slot,
        MustFact::SameSource(left, right)
        | MustFact::Separate(left, right)
        | MustFact::ViewRoot(left, right) => *left != slot && *right != slot,
        _ => true,
    });
}

fn close_same_source(must: &mut MustSet) {
    loop {
        let facts: Vec<(SlotId, SlotId)> = must
            .details()
            .iter()
            .filter_map(|fact| match fact {
                MustFact::SameSource(left, right) => Some((*left, *right)),
                _ => None,
            })
            .collect();
        let mut changed = false;
        for (left, left_partner) in &facts {
            for (right, right_partner) in &facts {
                let pair = if left == right {
                    Some((*left_partner, *right_partner))
                } else if left == right_partner {
                    Some((*left_partner, *right))
                } else if left_partner == right {
                    Some((*left, *right_partner))
                } else if left_partner == right_partner {
                    Some((*left, *right))
                } else {
                    None
                };
                if let Some((first, second)) = pair {
                    if first != second && must.insert(MustFact::same_source(first, second)) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
}

/// True when explicit `SameSource` facts connect two slots.
fn same_source_walk(must: &MustSet, left: SlotId, right: SlotId) -> bool {
    if left == right {
        return true;
    }
    let mut frontier = BTreeSet::from([left]);
    let mut seen = BTreeSet::from([left]);
    while let Some(current) = frontier.pop_first() {
        if current == right {
            return true;
        }
        for fact in must.details() {
            if let MustFact::SameSource(a, b) = fact {
                let next = if *a == current {
                    Some(*b)
                } else if *b == current {
                    Some(*a)
                } else {
                    None
                };
                if let Some(next) = next {
                    if seen.insert(next) {
                        frontier.insert(next);
                    }
                }
            }
        }
    }
    false
}

/// Source-instance evidence used when an exact coverage witness is present.
///
/// A shared fixed port alone is only an allocation-site identity; two calls to
/// the same constructor share the port but are distinct source instances. An
/// exact recombination witness additionally requires explicit `SameSource`
/// evidence or a common live domain-loan target.
fn same_source_instance(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    left: SlotId,
    right: SlotId,
) -> Result<(), CheckOutcome> {
    if same_source_walk(must, left, right) {
        return Ok(());
    }
    let left_targets = loan_targets(may, &domain_loans_held(shape, may, left));
    let right_targets = loan_targets(may, &domain_loans_held(shape, may, right));
    // A real source instance is a single live matrix target on each side.
    // Merely sharing a prepared port is not enough, and an intersecting set of
    // two or more possible targets is ambiguous evidence.
    if !left_targets.is_empty() && !right_targets.is_empty() {
        if left_targets.len() != 1 || right_targets.len() != 1 {
            return Err(CheckOutcome::Unresolved);
        }
        if left_targets == right_targets {
            return Ok(());
        }
        // Distinct local matrix owners prove a mismatch. Across a call,
        // the targets may be abstract slots with no local owner witness.
        let known_owners = left_targets
            .iter()
            .chain(&right_targets)
            .all(|&target| shape.is_matrix_slot(target) && must.contains(&MustFact::owns(target)));
        return Err(if known_owners {
            CheckOutcome::Violated
        } else {
            CheckOutcome::Unproven
        });
    }
    // An empty view may have lost its target fact. Fall back to the unique
    // present matrix instance for this prepared port, which is safe only when
    // no second live matrix could be the source.
    let present: Vec<SlotId> = shape
        .matrix_slots()
        .iter()
        .copied()
        .filter(|slot| {
            must.contains(&MustFact::full(*slot)) || must.contains(&MustFact::owns(*slot))
        })
        .collect();
    if present.len() != 1 {
        return Err(CheckOutcome::Unresolved);
    }
    let Some(port) = port_of(must, left).or_else(|| port_of(must, right)) else {
        return Err(CheckOutcome::Unproven);
    };
    (port_of(must, present[0]) == Some(port))
        .then_some(())
        .ok_or(CheckOutcome::Unproven)
}

fn same_source_group(
    _shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    left: SlotId,
    right: SlotId,
) -> bool {
    if same_source_walk(must, left, right) {
        return true;
    }
    // The same fixed source port is a coarse but sound source identity for
    // prepared matrix domains.
    if let (Some(left_port), Some(right_port)) = (port_of(must, left), port_of(must, right)) {
        if left_port == right_port {
            return true;
        }
    }
    // Coarse fallback for groups whose loans flow across call boundaries.
    let left_loans = all_loans_held(may, left);
    let right_loans = all_loans_held(may, right);
    let left_targets = loan_targets(may, &left_loans);
    let right_targets = loan_targets(may, &right_loans);
    !left_targets.is_disjoint(&right_targets)
}

fn separate_group(shape: &ContextShape, must: &MustSet, left: SlotId, right: SlotId) -> bool {
    if left != right && must.contains(&MustFact::separate(left, right)) {
        return true;
    }
    if left == right {
        return false;
    }
    // Distinct prepared row-view groups that share one source port are separate
    // by construction: split, take, append, and recombine never create two live
    // overlapping groups. This is deliberately coarse and documented; exact
    // coverage is checked at runtime.
    match (port_of(must, left), port_of(must, right)) {
        (Some(left_port), Some(right_port)) if left_port == right_port => {
            shape.is_row_view_slot(left) && shape.is_row_view_slot(right)
        }
        _ => false,
    }
}

/// Group roles that are still live for one source-domain port.
///
/// A move vacates its source slot and removes the source `BelongsTo` fact, so
/// this is the current prepared group vocabulary rather than a historical role
/// list. Used only to normalize an exact coverage witness that crossed a call
/// boundary onto the current operand roles.
fn live_group_roles(
    shape: &ContextShape,
    must: &MustSet,
    port: DomainPortId,
) -> BTreeSet<GroupRoleId> {
    let mut roles = BTreeSet::new();
    for fact in must.details() {
        let MustFact::BelongsTo(slot, candidate) = *fact else {
            continue;
        };
        if candidate != port || !shape.is_row_view_slot(slot) {
            continue;
        }
        let live = must.contains(&MustFact::full(slot))
            || must.contains(&MustFact::owns(slot))
            || must.contains(&MustFact::can_read(slot));
        if !live {
            continue;
        }
        if let Some(role) = shape.group_role(slot) {
            roles.insert(role);
        }
    }
    roles
}

/// A split's result field and its binding can use the same role. A count
/// on one holder can discharge a role only if it identifies that holder.
fn unique_group_slot(
    shape: &ContextShape,
    must: &MustSet,
    port: DomainPortId,
    role: GroupRoleId,
) -> Option<SlotId> {
    let mut slots = must.details().iter().filter_map(|fact| match *fact {
        MustFact::BelongsTo(slot, owner)
            if owner == port && shape.group_role(slot) == Some(role) =>
        {
            Some(slot)
        }
        _ => None,
    });
    let slot = slots.next()?;
    slots.next().is_none().then_some(slot)
}

fn live_targets(may: &MaySet) -> impl Iterator<Item = SlotId> + '_ {
    may.iter().filter_map(|fact| match *fact {
        MayFact::Targets(loan, target) | MayFact::Suspends(loan, target)
            if may.contains(&MayFact::live_loan(loan)) =>
        {
            Some(target)
        }
        _ => None,
    })
}

fn has_live_target_loan(may: &MaySet, slot: SlotId) -> bool {
    live_targets(may).any(|target| target == slot)
}

fn propagate_domain_field(
    shape: &ContextShape,
    may: &MaySet,
    must: &mut MustSet,
    source: SlotId,
    destination: SlotId,
) {
    if source == destination {
        return;
    }
    let ports: BTreeSet<DomainPortId> = must
        .details()
        .iter()
        .filter_map(|fact| match fact {
            MustFact::BelongsTo(slot, port) if *slot == source => Some(*port),
            _ => None,
        })
        .collect();
    let source_targets = loan_targets(may, &domain_loans_held(shape, may, source));
    let source_target = if source_targets.len() == 1 {
        source_targets.first().copied()
    } else {
        None
    };
    for port in ports {
        must.insert(MustFact::belongs_to(destination, port));
        let others: Vec<SlotId> = must
            .details()
            .iter()
            .filter_map(|fact| match fact {
                MustFact::BelongsTo(slot, candidate)
                    if *candidate == port
                        && *slot != source
                        && *slot != destination
                        && shape.is_row_view_slot(*slot)
                        && !domain_loans_held(shape, may, *slot).is_empty()
                        && sibling_has_same_target(may, source_target, *slot) =>
                {
                    Some(*slot)
                }
                _ => None,
            })
            .collect();
        for other in others {
            must.insert(MustFact::same_source(destination, other));
            must.insert(MustFact::separate(destination, other));
        }
    }
    transfer_domain_facts(must, source, destination);
}

const ROW_COUNTS: [CardinalityClass; 3] = [
    CardinalityClass::Zero,
    CardinalityClass::One,
    CardinalityClass::Many,
];

/// Retrieve the possible counts before consuming the group. An untracked
/// group can contain any number of rows. A join takes the union of may
/// facts, so omitting these alternatives could make a mixed group empty.
fn row_counts(
    may: &MaySet,
    slot: Option<SlotId>,
) -> impl Iterator<Item = CardinalityClass> + Clone {
    let mut counts = ROW_COUNTS.map(|class| {
        slot.is_some_and(|slot| may.contains(&MayFact::cardinality(slot, class)))
            .then_some(class)
    });
    if counts.iter().all(Option::is_none) {
        counts = ROW_COUNTS.map(Some);
    }
    counts.into_iter().flatten()
}

fn set_row_counts(
    may: &mut MaySet,
    slot: SlotId,
    counts: impl IntoIterator<Item = CardinalityClass>,
) {
    for class in ROW_COUNTS {
        may.remove(&MayFact::cardinality(slot, class));
    }
    may.extend(
        counts
            .into_iter()
            .map(|class| MayFact::cardinality(slot, class)),
    );
}

fn record_row_count(may: &mut MaySet, slot: SlotId, count: Option<u64>) {
    let counts: &[CardinalityClass] = match count {
        Some(0) => &[CardinalityClass::Zero],
        Some(1) => &[CardinalityClass::One],
        Some(_) => &[CardinalityClass::Many],
        None => &ROW_COUNTS,
    };
    set_row_counts(may, slot, counts.iter().copied());
}

/// A full view inherits the row count of its matrix, even with zero columns.
fn inherit_row_count(may: &mut MaySet, source: Option<SlotId>, result: SlotId) {
    let counts = row_counts(may, source);
    set_row_counts(may, result, counts);
}

/// Concatenation adds the two row counts. Any two positive counts sum
/// to at least two, even when both inputs have zero columns.
fn append_row_counts(may: &mut MaySet, target: SlotId, incoming: SlotId) {
    use CardinalityClass::{Many, Zero};
    let left = row_counts(may, Some(target));
    let right = row_counts(may, Some(incoming));
    let totals = left.flat_map(|a| {
        right.clone().map(move |b| match (a, b) {
            (Zero, count) | (count, Zero) => count,
            _ => Many,
        })
    });
    set_row_counts(may, target, totals);
}

/// A match moves the view out of a payload field. The count on the enum
/// itself does not travel with that field.
fn row_payloads(shape: &ContextShape, result: SlotId) -> impl Iterator<Item = SlotId> + '_ {
    shape
        .field_descendants(result)
        .into_iter()
        .filter(|&slot| shape.is_row_view_slot(slot))
}

fn apply_matrix_from_values(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    arguments: &[CallArgument],
    destination: PlaceId,
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    let ([rows, _, input], Some(roles), Some(result)) = (
        arguments,
        shape.matrix_roles(point),
        slot_for_place(shape, body, destination),
    ) else {
        return Err(Rejection::missing_transfer());
    };
    let values = arguments::owned(shape, input, must)?;
    // Matrix construction relocates elements. A live loan on an element or
    // slice pins the source array payload.
    let members: BTreeSet<_> = subtree_slots(shape, values).into_iter().collect();
    let borrowed = may.iter().find_map(|fact| {
        let MayFact::Targets(loan, slot) = *fact else {
            return None;
        };
        (members.contains(&slot) && may.contains(&MayFact::live_loan(loan))).then_some(loan)
    });
    if let Some(loan) =
        borrowed.or_else(|| live_address_loan(may, &subtree_footprint(shape, values)))
    {
        return Err(Rejection::Pinned(loan));
    }
    // The matrix owns the elements. Keep their loans and obligations alive
    // after their array slots disappear. Row views borrow the matrix itself.
    super::thread::summary(shape, may, must, values).introduce(result, may);
    let payload: Vec<_> = may
        .iter()
        .filter_map(|fact| match *fact {
            MayFact::HeldBy(loan, slot, prior) if members.contains(&slot) => Some(MayFact::HeldBy(
                loan,
                result,
                super::thread::retained_shared_loan(shape, values, slot, result, prior),
            )),
            MayFact::Outstanding(slot, obligation) if members.contains(&slot) => {
                Some(MayFact::Outstanding(result, obligation))
            }
            _ => None,
        })
        .collect();
    may.extend(payload);
    for argument in arguments {
        arguments::consume(shape, argument, may, must)?;
    }
    install_group_slot(must, result, roles.domain_port, true);
    let role = shape.group_role(result).unwrap_or(roles.groups.full);
    set_cover(
        must,
        roles.domain_port,
        mask_with_role(GroupMask::empty(), role),
    );
    record_row_count(may, result, constant_value_argument(shape, rows));
    close_same_source(must);
    Ok(())
}

fn add_loan_parents(
    may: &mut MaySet,
    loan: LoanRoleId,
    parents: impl IntoIterator<Item = LoanRoleId>,
) {
    for parent in parents {
        if parent != loan {
            may.insert(MayFact::parent(loan, parent));
        }
    }
}

/// The result borrows through the argument, even when that argument is a
/// temporary reborrow. Link it before release so the surviving loan inherits
/// the argument's live lenders and suspensions.
fn finish_matrix_reborrow(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &mut MustSet,
    reference: &ReferenceArgument,
    loan: LoanRoleId,
) {
    if let Some(holder) = reference.slot {
        add_loan_parents(may, loan, loans_held_by(may, holder));
    }
    finish_reference_argument(shape, may, must, reference, RefMode::Exclusive);
}

fn apply_matrix_rows(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    arguments: &[CallArgument],
    destination: PlaceId,
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    let [input] = arguments else {
        return Err(Rejection::missing_transfer());
    };
    let roles = shape
        .matrix_roles(point)
        .ok_or_else(Rejection::missing_transfer)?;
    let reference = arguments::reference(shape, may, must, input, RefMode::Exclusive)?;
    let target = reference.unique_target()?;
    let result =
        slot_for_place(shape, body, destination).ok_or_else(Rejection::missing_transfer)?;
    let loan = roles
        .domain_loans
        .first()
        .copied()
        .ok_or_else(Rejection::missing_transfer)?;
    let port = port_of(must, target).unwrap_or(roles.domain_port);
    must.insert(MustFact::belongs_to(target, port));
    // A fresh exclusive borrow starts a new partition of the whole matrix.
    may.remove(&MayFact::family_member_moved(
        target,
        coverage_loss_key(port),
    ));
    inherit_row_count(may, Some(target), result);
    install_loan_facts(
        shape,
        may,
        loan,
        result,
        target,
        roles.allocation,
        &roles.storage,
    );
    must.remove(&MustFact::can_read(target));
    must.remove(&MustFact::can_write(target));
    install_group_slot(must, result, port, true);
    let role = shape.group_role(result).unwrap_or(roles.groups.full);
    set_cover(must, port, mask_with_role(GroupMask::empty(), role));
    close_same_source(must);
    finish_matrix_reborrow(shape, may, must, &reference, loan);
    Ok(())
}

fn apply_row_metadata(
    shape: &ContextShape,
    body: &TypedBody,
    arguments: &[CallArgument],
    destination: PlaceId,
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    let [view] = arguments else {
        return Err(Rejection::missing_transfer());
    };
    let reference = arguments::reference(shape, may, must, view, RefMode::Shared)?;
    finish_reference_argument(shape, may, must, &reference, RefMode::Shared);
    intrinsic_result(shape, body, destination, must, false)
}

fn apply_split_rows(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    arguments: &[CallArgument],
    destination: PlaceId,
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    let ([view, index], Some(roles)) = (arguments, shape.matrix_roles(point)) else {
        return Err(Rejection::missing_transfer());
    };
    let input = arguments::owned(shape, view, must)?;
    let boundary = arguments::value(shape, index, must)?;
    let Some(base) = slot_for_place(shape, body, destination) else {
        return Err(Rejection::missing_transfer());
    };
    let port = port_of(must, input).unwrap_or(roles.domain_port);
    let input_role = shape.group_role(input);
    let head = shape.field_child(base, FieldStep::Tuple(0));
    let tail = shape.field_child(base, FieldStep::Tuple(1));
    let prefix_role = head
        .and_then(|head| shape.group_role(head))
        .unwrap_or(roles.groups.split_prefix);
    let suffix_role = tail
        .and_then(|tail| shape.group_role(tail))
        .unwrap_or(roles.groups.split_suffix);
    let input_empty = slot_known_empty(may, input);
    let prefix_count = constant_value_argument(shape, index);
    let existing = domain_loans_held(shape, may, input);
    let target_loans = loan_targets(may, &existing);
    let target = match target_loans.len() {
        0 => None,
        1 => target_loans.iter().next().copied(),
        _ => {
            return Err(IntrinsicCall::SplitRows
                .failure()
                .with_check(Requirement::SameSource, CheckOutcome::Unresolved)
                .with_note("the checker cannot identify a single source matrix for this view")
                .into());
        }
    };
    // Both outputs need count facts before the input is consumed. Splitting
    // at zero preserves every row in the suffix. For an empty input, any
    // successful split yields two empty groups.
    if let Some(head) = head {
        record_row_count(may, head, if input_empty { Some(0) } else { prefix_count });
    }
    if let Some(tail) = tail {
        if prefix_count == Some(0) {
            inherit_row_count(may, Some(input), tail);
        } else {
            record_row_count(may, tail, input_empty.then_some(0));
        }
    }
    consume_slot_facts(may, must, input);
    if let Some(boundary) = boundary {
        consume_slot_facts(may, must, boundary);
    }
    install_reserved_slot(must, base, true);
    match (head, tail) {
        (Some(head), Some(tail)) => {
            if head != tail {
                install_group_slot(must, head, port, true);
                install_group_slot(must, tail, port, true);
                must.insert(MustFact::same_source(head, tail));
                must.insert(MustFact::separate(head, tail));
            } else {
                install_group_slot(must, head, port, true);
            }
            for other in group_siblings(must, port, &[base, head, tail]) {
                if other != head && other != tail && sibling_has_same_target(may, target, other) {
                    must.insert(MustFact::same_source(head, other));
                    must.insert(MustFact::separate(head, other));
                }
            }
        }
        _ => install_group_slot(must, base, port, true),
    }
    let has_cover = cover_mask(must, port).is_some();
    if has_cover || input_role.is_some() {
        replace_cover_role(must, port, input_role, &[prefix_role, suffix_role]);
    }
    // Splitting changes row membership. Both halves retain the same
    // dependency on the original matrix until the last group is released.
    for loan in existing {
        may.insert(MayFact::held_by(loan, base));
        for holder in [head, tail].into_iter().flatten() {
            may.insert(MayFact::held_by(loan, holder));
        }
    }
    close_same_source(must);
    Ok(())
}

/// Whether another group's domain loans are compatible with the same live
/// matrix instance as `target`. A shared constructor port is not an instance
/// witness; groups whose loans point at a different matrix must not be joined
/// by `SameSource`.
fn sibling_has_same_target(may: &MaySet, target: Option<SlotId>, sibling: SlotId) -> bool {
    let Some(target) = target else {
        return false;
    };
    let held: Vec<LoanRoleId> = loans_held_by(may, sibling).into_iter().collect();
    let sibling_targets = loan_targets(may, &held);
    sibling == target || sibling_targets == BTreeSet::from([target])
}

/// Other live row-view groups that share one source-domain port.
fn group_siblings(must: &MustSet, port: DomainPortId, exclude: &[SlotId]) -> Vec<SlotId> {
    must.details()
        .iter()
        .filter_map(|fact| match fact {
            MustFact::BelongsTo(slot, candidate)
                if *candidate == port && !exclude.contains(slot) =>
            {
                Some(*slot)
            }
            _ => None,
        })
        .collect()
}

fn apply_take_row(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    arguments: &[CallArgument],
    destination: PlaceId,
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    let [input] = arguments else {
        return Err(Rejection::missing_transfer());
    };
    let roles = shape
        .matrix_roles(point)
        .ok_or_else(Rejection::missing_transfer)?;
    let reference = arguments::reference(shape, may, must, input, RefMode::Exclusive)?;
    let target = reference.unique_target()?;
    let result =
        slot_for_place(shape, body, destination).ok_or_else(Rejection::missing_transfer)?;
    let port = port_of(must, target).unwrap_or(roles.domain_port);
    must.insert(MustFact::belongs_to(target, port));
    let existing = domain_loans_held(shape, may, target);
    let targets = loan_targets(may, &existing);
    let Some(&matrix) = targets.first().filter(|_| targets.len() == 1) else {
        return Err(Rejection::unresolved(Requirement::SameSource));
    };
    let loan = roles
        .domain_loans
        .first()
        .copied()
        .ok_or_else(Rejection::missing_transfer)?;
    install_loan_facts(
        shape,
        may,
        loan,
        result,
        matrix,
        roles.allocation,
        &roles.storage,
    );
    // The selected row can outlive the residual view. Its loan must
    // continue to suspend the matrix through the original domain loans.
    add_loan_parents(may, loan, existing);
    install_group_slot(must, result, port, true);
    let selected_role = shape
        .group_role(result)
        .unwrap_or(roles.groups.take_selected);
    let residual_role = shape
        .group_role(target)
        .unwrap_or(roles.groups.take_residual);
    // The source group keeps its residual role; the selected occurrence is one
    // extra covered role until append folds it back into a destination.
    let mut mask = cover_mask(must, port).unwrap_or_default();
    mask = mask_with_role(mask, residual_role);
    mask = mask_with_role(mask, selected_role);
    set_cover(must, port, mask);
    for slot in std::iter::once(result).chain(row_payloads(shape, result)) {
        record_row_count(may, slot, Some(1));
    }
    // An unknown or many-row group can still have rows after a take. Only
    // the None edge proves exhaustion for every input cardinality.
    let may_remain = row_counts(may, Some(target)).any(|class| class == CardinalityClass::Many);
    record_row_count(may, target, (!may_remain).then_some(0));
    must.insert(MustFact::same_source(result, target));
    must.insert(MustFact::separate(result, target));
    close_same_source(must);
    finish_reference_argument(shape, may, must, &reference, RefMode::Exclusive);
    Ok(())
}

/// Roles of `take_row` selections that can fold into `target` without a named
/// incoming group role.
///
/// `take_row` produces an `Option<RowView<T>>`. The binding that receives
/// the payload can lack a prepared group role. The selected role still
/// lives in the coverage mask on the `take_row` result slot. Match the role
/// through the recorded residual slot and the shared source-domain loan.
fn selected_roles_for_fold(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    target: SlotId,
    incoming: SlotId,
    port: DomainPortId,
) -> Vec<GroupRoleId> {
    let Some(cover) = cover_mask(must, port) else {
        return Vec::new();
    };
    let mut roles = Vec::new();
    for (result, residual) in shape.take_residual_slots() {
        let Some(selected) = shape.group_role(*result) else {
            continue;
        };
        if !cover.contains(selected.raw()) {
            continue;
        }
        if *residual == target || *residual == incoming {
            continue;
        }
        if shape.group_role(*residual).is_none() {
            continue;
        }
        if !same_source_group(shape, may, must, target, *residual) {
            continue;
        }
        let residual_loans: Vec<LoanRoleId> = loans_held_by(may, *residual).into_iter().collect();
        let incoming_loans: Vec<LoanRoleId> = loans_held_by(may, incoming).into_iter().collect();
        let residual_targets = loan_targets(may, &residual_loans);
        let incoming_targets = loan_targets(may, &incoming_loans);
        if !residual_targets.is_disjoint(&incoming_targets) {
            roles.push(selected);
        }
    }
    roles
}

fn apply_append_rows(
    shape: &ContextShape,
    point: ProgramPoint,
    arguments: &[CallArgument],
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    let ([destination, view], Some(roles)) = (arguments, shape.matrix_roles(point)) else {
        return Err(Rejection::missing_transfer());
    };
    let reference = arguments::reference(shape, may, must, destination, RefMode::Exclusive)?;
    let target = reference.unique_target()?;
    let incoming = arguments::owned(shape, view, must)?;
    // A shared fixed port is only an allocation-site identity. Two calls to
    // the same constructor share the port but are distinct source instances;
    // appending across them would splice unrelated matrices. Require explicit
    // same-source evidence or a common live domain target.
    if let Err(outcome) = same_source_instance(shape, may, must, target, incoming) {
        return Err(FailureReason::new(
            Code::InvalidRowView,
            "`append_rows` requires both views to come from the same matrix",
        )
        .with_check(Requirement::SameSource, outcome)
        .with_note(
            "use views split from one matrix, even when two matrices have identical dimensions",
        )
        .into());
    }
    let port = port_of(must, target)
        .or_else(|| port_of(must, incoming))
        .unwrap_or(roles.domain_port);
    must.insert(MustFact::belongs_to(target, port));
    let facts: Vec<MustFact> = must.details().iter().copied().collect();
    for fact in facts {
        match fact {
            MustFact::SameSource(left, right) if left == incoming && right != target => {
                must.insert(MustFact::same_source(target, right));
            }
            MustFact::SameSource(left, right) if right == incoming && left != target => {
                must.insert(MustFact::same_source(target, left));
            }
            MustFact::Separate(left, right) if left == incoming && right != target => {
                must.insert(MustFact::separate(target, right));
            }
            MustFact::Separate(left, right) if right == incoming && left != target => {
                must.insert(MustFact::separate(target, left));
            }
            _ => {}
        }
    }
    let target_targets = loan_targets(may, &domain_loans_held(shape, may, target));
    let target_matrix = if target_targets.len() == 1 {
        target_targets.first().copied()
    } else {
        None
    };
    let others: Vec<SlotId> = must
        .details()
        .iter()
        .filter_map(|fact| match fact {
            MustFact::BelongsTo(slot, candidate)
                if *candidate == port
                    && *slot != target
                    && *slot != incoming
                    && shape.is_row_view_slot(*slot)
                    && !domain_loans_held(shape, may, *slot).is_empty()
                    && sibling_has_same_target(may, target_matrix, *slot) =>
            {
                Some(*slot)
            }
            _ => None,
        })
        .collect();
    for other in others {
        must.insert(MustFact::same_source(target, other));
        must.insert(MustFact::separate(target, other));
    }

    let target_role = shape
        .group_role(target)
        .unwrap_or(roles.groups.append_destination);
    let incoming_role = shape.group_role(incoming);
    // Recover the role of a selected row before transferring its loan.
    let incoming_in_cover = incoming_role
        .zip(cover_mask(must, port))
        .map(|(role, mask)| mask.contains(role.raw()))
        .unwrap_or(false);
    let selected_roles = if incoming_in_cover {
        Vec::new()
    } else {
        selected_roles_for_fold(shape, may, must, target, incoming, port)
    };
    // The two groups can share a matrix loan. Release only the consumed
    // holder so that sibling groups retain their grants.
    if domain_loans_held(shape, may, target).is_empty() {
        for loan in domain_loans_held(shape, may, incoming) {
            may.insert(MayFact::held_by(loan, target));
        }
    }
    if !release_holder_loans(shape, may, must, incoming) {
        return Err(Rejection::unproven(Requirement::Restoration));
    }
    append_row_counts(may, target, incoming);
    consume_slot_facts(may, must, incoming);
    // The incoming occurrence folds into the destination group. One role
    // remains for the combined group; the consumed selection role disappears.
    if cover_mask(must, port).is_some() {
        if let Some(incoming_role) = incoming_role {
            remove_cover_role(must, port, incoming_role);
        }
        for role in selected_roles {
            remove_cover_role(must, port, role);
        }
        add_cover_role(must, port, target_role);
    }
    must.remove(&MustFact::vacant(target));
    must.insert(MustFact::full(target));
    must.insert(MustFact::owns(target));
    close_same_source(must);
    finish_reference_argument(shape, may, must, &reference, RefMode::Exclusive);
    Ok(())
}

fn apply_try_row_layout(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    arguments: &[CallArgument],
    destination: PlaceId,
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    let ([view, layout], Some(roles)) = (arguments, shape.matrix_roles(point)) else {
        return Err(Rejection::missing_transfer());
    };
    let input = arguments::owned(shape, view, must)?;
    let layout = arguments::value(shape, layout, must)?;
    let Some(result) = slot_for_place(shape, body, destination) else {
        return Err(Rejection::missing_transfer());
    };
    let port = port_of(must, input).unwrap_or(roles.domain_port);
    let input_role = shape.group_role(input);
    // A successful layout renames the source occurrence into the row-view
    // payload carried by the result. Matching the payload role (not the Result
    // aggregate slot) lets the later match extraction carry coverage onto the
    // binding that receives the compacted view.
    let mut payload_role = None;
    for payload in row_payloads(shape, result) {
        inherit_row_count(may, Some(input), payload);
        payload_role = payload_role.or_else(|| shape.group_role(payload));
    }
    let result_role = payload_role
        .or_else(|| shape.group_role(result))
        .or(input_role);
    // Both outcomes retain the view and its original matrix dependencies.
    transfer_holder_facts(may, must, input, result);
    consume_slot_facts(may, must, input);
    if let Some(layout) = layout {
        consume_slot_facts(may, must, layout);
    }
    install_group_slot(must, result, port, true);
    if let (Some(input_role), Some(result_role)) = (input_role, result_role) {
        rename_cover_role(must, input_role, result_role);
    }
    close_same_source(must);
    Ok(())
}

fn apply_element_mut(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    arguments: &[CallArgument],
    destination: PlaceId,
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    let [input, _, _] = arguments else {
        return Err(Rejection::missing_transfer());
    };
    let roles = shape
        .matrix_roles(point)
        .ok_or_else(Rejection::missing_transfer)?;
    let reference = arguments::reference(shape, may, must, input, RefMode::Exclusive)?;
    let target = reference.unique_target()?;
    let result =
        slot_for_place(shape, body, destination).ok_or_else(Rejection::missing_transfer)?;
    let loan = roles
        .element_loans
        .first()
        .copied()
        .ok_or_else(Rejection::missing_transfer)?;
    for argument in &arguments[1..] {
        arguments::consume(shape, argument, may, must)?;
    }
    install_loan_facts(
        shape,
        may,
        loan,
        result,
        target,
        roles.allocation,
        &roles.storage,
    );
    // The source cell stays pinned through the retained view dependency.
    for storage in &roles.storage {
        may.insert(MayFact::needs_address(loan, *storage));
    }
    add_loan_parents(may, loan, domain_loans_held(shape, may, target));
    finish_matrix_reborrow(shape, may, must, &reference, loan);
    must.remove(&MustFact::can_read(target));
    must.remove(&MustFact::can_write(target));
    install_reserved_slot(must, result, true);
    close_same_source(must);
    Ok(())
}

/// Whether a group slot is known to contain no members.
///
/// `take_row` exhaustion marks the residual group with `Zero` and removes the
/// possible `One`/`Many` alternatives on that edge. Ordinary states without a
/// cardinality alternative are not treated as empty.
pub(super) fn slot_known_empty(may: &MaySet, slot: SlotId) -> bool {
    row_counts(may, Some(slot)).eq([CardinalityClass::Zero])
}

/// A split can produce an empty group without consuming any source rows.
/// Exhausting a cursor requires the separate proof on its None edge.
fn empty_split_group(shape: &ContextShape, may: &MaySet, slot: SlotId) -> bool {
    shape.is_row_view_slot(slot)
        && slot_known_empty(may, slot)
        && !shape.take_residual_slots().values().any(|&s| s == slot)
}

/// An observed empty view still holds its matrix loan. Do not discard
/// outstanding selections or evidence that an earlier group lost rows.
fn refine_empty_rows(may: &mut MaySet, slot: SlotId) {
    set_row_counts(may, slot, [CardinalityClass::Zero]);
}

fn apply_recombine_rows(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    arguments: &[CallArgument],
    destination: PlaceId,
    may: &mut MaySet,
    must: &mut MustSet,
) -> Result<(), FailureReason> {
    let failure = |requirement, outcome, message| {
        FailureReason::new(Code::InvalidRowView, message).with_check(requirement, outcome)
    };
    if arguments.len() != 2 {
        return Err(failure(
            Requirement::Transfer,
            CheckOutcome::Unsupported,
            "`recombine_rows` requires two row views",
        ));
    }
    let Some(roles) = shape.matrix_roles(point) else {
        return Err(failure(
            Requirement::Transfer,
            CheckOutcome::Unsupported,
            "`recombine_rows` cannot determine the source matrix of these views",
        ));
    };
    let Ok(left) = arguments::owned(shape, &arguments[0], must) else {
        return Err(failure(
            Requirement::Ownership,
            CheckOutcome::Unproven,
            "`recombine_rows` requires an initialized, owned first view",
        ));
    };
    let Ok(right) = arguments::owned(shape, &arguments[1], must) else {
        return Err(failure(
            Requirement::Ownership,
            CheckOutcome::Unproven,
            "`recombine_rows` requires an initialized, owned second view",
        ));
    };
    // A `take_row` residual that is now known empty has had some of its rows
    // consumed. Recombining it with another group cannot prove that every
    // consumed row was appended to that group; dropped selections would be
    // silently omitted from the source coverage. A split-derived empty group
    // remains recombineable because it represents an exact empty range.
    let take_residuals: BTreeSet<SlotId> = shape.take_residual_slots().values().copied().collect();
    if (take_residuals.contains(&left) && slot_known_empty(may, left))
        || (take_residuals.contains(&right) && slot_known_empty(may, right))
    {
        return Err(failure(Requirement::Coverage, CheckOutcome::Unproven,
            "`recombine_rows` cannot establish complete coverage after extracting rows with `take_row`"));
    }
    // A shared constructor port is only an allocation-site identity. Two
    // calls to the same constructor share the port but are distinct source
    // instances. Require a real instance witness: an explicit `SameSource`
    // chain or a common live domain-loan target. A fixed port, a matching
    // group-role width, or the absence of target evidence is not a witness.
    // A live element-child loan still restricts one of the views. Recombining
    // before it ends would duplicate or discard held authority.
    if has_live_target_loan(may, left) || has_live_target_loan(may, right) {
        return Err(failure(
            Requirement::NoConflictingLoan,
            CheckOutcome::Unproven,
            "`recombine_rows` requires all element borrows of both views to end first",
        ));
    }
    let Some(result) = slot_for_place(shape, body, destination) else {
        return Err(failure(
            Requirement::Transfer,
            CheckOutcome::Unsupported,
            "`recombine_rows` cannot store the combined view here",
        ));
    };
    let left_role = shape.group_role(left);
    let right_role = shape.group_role(right);
    let mut port = port_of(must, left)
        .or_else(|| port_of(must, right))
        .unwrap_or(roles.domain_port);
    // The operand slots of a moved view need not carry `BelongsTo` themselves;
    // their group roles may already be recorded only in a coverage witness.
    // Select the port whose witness names one of those roles rather than
    // silently falling back to an unrelated prepared port.
    if cover_mask(must, port).is_none() {
        if let Some(found) = must.details().iter().find_map(|fact| match fact {
            MustFact::Covers(candidate, mask)
                if left_role.is_some_and(|role| mask.contains(role.raw()))
                    || right_role.is_some_and(|role| mask.contains(role.raw())) =>
            {
                Some(*candidate)
            }
            _ => None,
        }) {
            port = found;
        }
    }
    let result_role = shape.group_role(result).unwrap_or(roles.groups.recombine);
    // When a coverage witness exists, recombination must consume the complete
    // current domain. A missing role, a duplicate role, an out-of-order member
    // set, or a released group whose role is still represented all leave the
    // union different from the witness mask. Stale role vocabulary is not a
    // source-instance witness, so it is rejected rather than renamed by width.
    let cover = cover_mask(must, port);
    if cover.is_none() {
        let operands: BTreeSet<GroupRoleId> =
            [left_role, right_role].into_iter().flatten().collect();
        let extra_nonempty = live_group_roles(shape, must, port)
            .difference(&operands)
            .any(|role| {
                unique_group_slot(shape, must, port, *role)
                    .is_none_or(|slot| !slot_known_empty(may, slot))
            });
        if extra_nonempty {
            return Err(failure(
                Requirement::Coverage,
                CheckOutcome::Unproven,
                "`recombine_rows` would omit another nonempty group of rows",
            ));
        }
    }
    // Source identity must be a real instance witness. An explicit
    // `SameSource` chain or exactly one live domain target is preferred. A
    // shared prepared port or coverage role set alone is not a witness: two
    // calls to the same constructor share the port but are distinct
    // instances. When every target/loan fact was consumed by intervening
    // calls, the remaining witness is the unique live matrix instance for
    // this domain: exactly one present owned matrix slot must also belong to
    // the same prepared source port as the operands. Any second present
    // matrix, any live matrix target, or a matrix from another port keeps the
    // choice ambiguous and is rejected. This is a documented instance
    // uniqueness argument, not a port-only match: live source instances are
    // represented by their present matrix slots, so two live instances can
    // never collapse to one witness.
    let live_matrix_targets: BTreeSet<SlotId> = may
        .iter()
        .filter_map(|fact| match fact {
            MayFact::Targets(_, target) if shape.is_matrix_slot(*target) => Some(*target),
            _ => None,
        })
        .collect();
    let present_matrices: Vec<SlotId> = shape
        .matrix_slots()
        .iter()
        .copied()
        .filter(|slot| {
            must.contains(&MustFact::full(*slot)) || must.contains(&MustFact::owns(*slot))
        })
        .collect();
    let unique_present_source = cover.is_none()
        && live_matrix_targets.is_empty()
        && present_matrices.len() == 1
        && port_of(must, present_matrices[0]) == Some(port);
    if !unique_present_source {
        same_source_instance(shape, may, must, left, right).map_err(|outcome| {
            failure(
                Requirement::SameSource,
                outcome,
                "`recombine_rows` requires both views to come from the same matrix",
            )
        })?;
    }
    // Without an exact coverage witness, two views may only be recombined when
    // they are explicitly separate groups of the same instance. With an exact
    // witness the distinct role set proves the same thing.
    if cover.is_none() && !separate_group(shape, must, left, right) {
        return Err(failure(
            Requirement::SeparateGroups,
            CheckOutcome::Unproven,
            "`recombine_rows` requires two disjoint groups of rows",
        ));
    }
    if let Some(cover) = cover {
        let (Some(left_role), Some(right_role)) = (left_role, right_role) else {
            return Err(failure(
                Requirement::Coverage,
                CheckOutcome::Unresolved,
                "`recombine_rows` cannot determine which rows these views cover",
            ));
        };
        if left_role == right_role {
            return Err(failure(
                Requirement::SeparateGroups,
                CheckOutcome::Unproven,
                "`recombine_rows` cannot use the same group of rows twice",
            ));
        }
        let mut present = GroupMask::empty();
        for (role, slot) in [(left_role, left), (right_role, right)] {
            if cover.contains(role.raw()) {
                present = mask_with_role(present, role);
            } else if !slot_known_empty(may, slot) {
                present.remove(role.raw());
            }
        }
        if present != cover {
            // Helper calls can rename a complete two-group domain onto fresh
            // argument slots while the witness still names the older roles.
            // Source identity is already established above. Accept only when
            // the live groups for this port are exactly the two operands and
            // every stale witness role names no current slot; a released live
            // group keeps the rejection.
            let live = live_group_roles(shape, must, port);
            let operands: BTreeSet<GroupRoleId> = [left_role, right_role].into_iter().collect();
            let mut live_mask = GroupMask::empty();
            for role in &live {
                live_mask = mask_with_role(live_mask, *role);
            }
            let operands_in_witness = present == live_mask;
            let stale_exact_witness = cover.len() == 2 && cover.intersect(live_mask).is_empty();
            let stale_cover_roles: Vec<GroupRoleId> = cover
                .iter()
                .filter(|raw| !live_mask.contains(*raw))
                .map(GroupRoleId::from_u32)
                .collect();
            let stale_unmapped = stale_cover_roles.iter().all(|role| {
                !must.details().iter().any(|fact| match fact {
                    MustFact::BelongsTo(slot, candidate) if *candidate == port => {
                        shape.group_role(*slot) == Some(*role)
                    }
                    _ => false,
                })
            });
            let missing_operands = operands
                .iter()
                .filter(|role| !cover.contains(role.raw()))
                .count();
            let renamed_stale_witness = live == operands
                && cover.len() == live.len()
                && stale_unmapped
                && missing_operands == stale_cover_roles.len();
            let mapped_incomplete = operands_in_witness
                && must.details().iter().any(|fact| match fact {
                    MustFact::BelongsTo(slot, candidate) if *candidate == port => {
                        shape.group_role(*slot).is_some_and(|role| {
                            !live.contains(&role)
                                && role != left_role
                                && role != right_role
                                && cover.contains(role.raw())
                        })
                    }
                    _ => false,
                });
            let extra_live: Vec<GroupRoleId> = live.difference(&operands).copied().collect();
            let empty_split_extras = !extra_live.is_empty()
                && extra_live.iter().all(|role| {
                    cover.contains(role.raw())
                        && unique_group_slot(shape, must, port, *role)
                            .is_some_and(|slot| empty_split_group(shape, may, slot))
                });
            let empty_split_recombine = operands.iter().all(|role| cover.contains(role.raw()))
                && empty_split_extras
                && !mapped_incomplete;
            if mapped_incomplete
                || !(operands_in_witness
                    || stale_exact_witness
                    || renamed_stale_witness
                    || empty_split_recombine)
            {
                return Err(failure(
                    if mapped_incomplete { Requirement::RowsRetained } else { Requirement::Coverage },
                    CheckOutcome::Unproven,
                    "`recombine_rows` requires the two views to cover every original row exactly once",
                ));
            }
        }
    }
    let left_loans = all_loans_held(may, left);
    let right_loans = all_loans_held(may, right);
    let left_targets = loan_targets(may, &left_loans);
    let right_targets = loan_targets(may, &right_loans);
    // The result may only be associated with one matrix source. A joined
    // state with several possible matrix targets cannot pick an arbitrary
    // first element: reject the ambiguous recombination.
    let mut possible_targets = left_targets.clone();
    possible_targets.extend(right_targets.iter().copied());
    let matrix = match possible_targets.len() {
        0 => None,
        1 => possible_targets.iter().next().copied(),
        _ => {
            return Err(failure(
                Requirement::SameSource,
                CheckOutcome::Unresolved,
                "`recombine_rows` cannot determine a unique source matrix for these views",
            ));
        }
    };
    // A helper can rename or erase a group role. Check the actual source
    // loans as well, including groups that no longer have a named role.
    for fact in may.iter() {
        match *fact {
            MayFact::FamilyMemberMoved(slot, key)
                if coverage_loss_port(key).is_some()
                    && (slot == left || slot == right || Some(slot) == matrix) =>
            {
                return Err(failure(
                    Requirement::RowsRetained,
                    CheckOutcome::Unproven,
                    "`recombine_rows` cannot restore rows that may have been discarded",
                ));
            }
            MayFact::HeldBy(loan, slot, _)
                if slot != left
                    && slot != right
                    && shape.is_row_view_slot(slot)
                    && shape.is_matrix_domain_loan(loan)
                    && matrix.is_some_and(|m| may.contains(&MayFact::targets(loan, m)))
                    && slot_may_hold_value(must, slot)
                    && !slot_known_empty(may, slot) =>
            {
                return Err(failure(
                    Requirement::Coverage,
                    CheckOutcome::Unproven,
                    "`recombine_rows` would omit another nonempty group of rows",
                ));
            }
            _ => {}
        }
    }
    // The combined view holds the same matrix dependencies as its inputs.
    // Other views can still share those loan roles.
    for loan in left_loans.into_iter().chain(right_loans) {
        may.insert(MayFact::held_by(loan, result));
    }
    consume_slot_facts(may, must, left);
    consume_slot_facts(may, must, right);
    install_group_slot(must, result, port, true);
    inherit_row_count(may, matrix, result);
    if cover.is_some() {
        let mask = mask_with_role(GroupMask::empty(), result_role);
        set_cover(must, port, mask);
    }
    let others: Vec<SlotId> = must
        .details()
        .iter()
        .filter_map(|fact| match fact {
            MustFact::BelongsTo(slot, candidate)
                if *candidate == port
                    && *slot != result
                    && *slot != left
                    && *slot != right
                    && shape.is_row_view_slot(*slot)
                    && !domain_loans_held(shape, may, *slot).is_empty()
                    && sibling_has_same_target(may, matrix, *slot) =>
            {
                Some(*slot)
            }
            _ => None,
        })
        .collect();
    for other in others {
        must.insert(MustFact::same_source(result, other));
        must.insert(MustFact::separate(result, other));
    }
    close_same_source(must);
    Ok(())
}

/// Move each field package to its corresponding destination. Where a
/// destination loses the layout, keep the public contract and the held loans.
fn transfer_subtree_holder_facts(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &mut MustSet,
    source: SlotId,
    destination: SlotId,
) {
    if source == destination {
        return;
    }
    if shape.field_children(destination).is_empty() {
        transfer_erased_holder_facts(shape, may, must, source, destination);
        return;
    }
    move_holder_facts(may, source, destination, |_| None);
    for &child in shape.field_children(source) {
        let target = shape
            .field_path(child)
            .and_then(|path| path.steps.last())
            .and_then(|step| shape.field_child(destination, *step));
        match target {
            Some(target) => transfer_subtree_holder_facts(shape, may, must, child, target),
            None => transfer_erased_holder_facts(shape, may, must, child, destination),
        }
    }
}

fn copy_holder_facts(may: &mut MaySet, source: SlotId, destination: SlotId) {
    if source == destination {
        return;
    }
    let copies: Vec<_> = may
        .iter()
        .filter_map(|&fact| holder_fact_at(fact, source, destination, |_| None))
        .collect();
    may.extend(copies);
}

/// An ordinary exclusive borrow must leave its target present when the loan
/// ends. A `vacant`-contract loan keeps its existing error-edge exception: the
/// restoration contract, not this ordinary drop rule, governs it.
fn ordinary_loans_restore_targets(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    ending: &BTreeSet<LoanRoleId>,
) -> bool {
    if member_moves::pending(may).any(|(_, grant, ..)| ending.contains(&grant)) {
        return false;
    }
    for loan in ending {
        if shape.loan_mode(*loan) != Some(RefMode::Exclusive) {
            continue;
        }
        let ordinary_borrow = shape
            .loan_origin(*loan)
            .and_then(|origin| shape.loan_origin_site(origin))
            .is_some_and(|site| matches!(site, crate::analysis::shape::LoanOriginSite::Borrow(_)));
        if !ordinary_borrow {
            continue;
        }
        for target in may.targets(*loan) {
            // Aggregate targets may be partially moved field by field through
            // the reference; their structural children and external-loan
            // checks already protect the remaining value. A leaf target has no
            // such residual component, so it must still be present when the
            // ordinary loan ends.
            if !shape.field_children(target).is_empty() {
                continue;
            }
            if !reference_target_present(shape, may, must, target) {
                return false;
            }
        }
    }
    true
}

/// A box handle and its payload share one prepared slot. An empty
/// payload blocks a read, but the array can still return the handle.
/// Only consumption of the element itself leaves a hole in the array.
fn record_element_vacancy(shape: &ContextShape, may: &mut MaySet, must: &MustSet, slot: SlotId) {
    let Some((array, index)) = shape.element_slot_index(slot) else {
        // The element itself still exists. Remember the missing field
        // across joins without making its siblings unavailable.
        if element_family_root(shape, slot).is_some() {
            may.insert(MayFact::field_initialization(slot, InitAlternative::Vacant));
        }
        return;
    };
    if owns_empty_box(shape, must, slot) {
        may.insert(MayFact::field_initialization(slot, InitAlternative::Vacant));
    } else {
        may.insert(MayFact::family_member_moved(
            array,
            FamilyMemberKey::Constant(index),
        ));
    }
}

fn possible_field_vacancy(shape: &ContextShape, may: &MaySet, field: SlotId) -> bool {
    may.contains(&MayFact::field_initialization(
        field,
        InitAlternative::Vacant,
    )) && element_family_root(shape, field).is_some()
}

/// A move or explicit drop can vacate a cell on just one branch.
/// Preserve that possibility when the join loses the definite vacancy.
fn record_vacancy(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &MustSet,
    place: Option<(SlotId, Option<SlotId>)>,
) {
    let Some((slot, holder)) = place else {
        return;
    };
    if must.contains(&MustFact::field_vacant(slot)) {
        record_element_vacancy(shape, may, must, slot);
    }
    // A missing guarantee alone does not mean a yielded value was consumed.
    if !shape.is_frame_local(slot) || !holder.is_some_and(|h| may.holds_yielded_loan(h)) {
        return;
    }
    if must.contains(&MustFact::field_vacant(slot)) {
        may.insert(MayFact::field_initialization(slot, InitAlternative::Vacant));
    } else if must.contains(&MustFact::vacant(slot)) {
        may.insert(MayFact::initialization(slot, InitAlternative::Vacant));
    }
}

fn unrestored_yielded_loan(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    holder: SlotId,
    ending: &BTreeSet<LoanRoleId>,
) -> Option<LoanRoleId> {
    if ending.is_empty() || !may.holds_yielded_loan(holder) {
        return None;
    }
    ending.iter().copied().find(|&loan| {
        shape.loan_mode(loan) == Some(RefMode::Exclusive)
            && may.targets(loan).any(|slot| {
                if !shape.is_frame_local(slot) {
                    return false;
                }
                // A live array handle does not prove its elements are present.
                may.iter().any(|fact| match *fact {
                    MayFact::FamilyMemberMoved(array, _) | MayFact::CursorMemberMoved(array, _) => {
                        shape.is_in_storage_subtree(array, slot)
                    }
                    MayFact::Initialization(target, InitAlternative::Vacant)
                    | MayFact::FieldInitialization(target, InitAlternative::Vacant) => {
                        target == slot && !reference_target_full(shape, must, slot)
                    }
                    _ => false,
                })
            })
    })
}

/// A child loan survives its last parent holder if another slot still
/// carries the child, including a result kept after generator completion.
pub(super) fn loans_ending_with(may: &MaySet, holder: SlotId) -> BTreeSet<LoanRoleId> {
    let directly_held = loans_held_by(may, holder);
    if directly_held.is_empty() {
        return directly_held;
    }
    let surviving: BTreeSet<_> = may
        .iter()
        .filter_map(|fact| match fact {
            MayFact::HeldBy(loan, other, _) if *other != holder => Some(*loan),
            _ => None,
        })
        .collect();
    let mut ending: BTreeSet<_> = directly_held.difference(&surviving).copied().collect();
    loop {
        let mut grew = false;
        for fact in may.iter() {
            if let MayFact::Parent(child, parent) = fact {
                if ending.contains(parent) && !surviving.contains(child) && ending.insert(*child) {
                    grew = true;
                }
            }
        }
        if !grew {
            break;
        }
    }
    ending
}

/// An escaping reborrow inherits both the exclusivity and the outer
/// scopes of its lender, even when the intermediate descriptor expires.
pub(super) fn inherited_suspensions<'a>(
    shape: &ContextShape,
    may: &'a MaySet,
    lender: LoanRoleId,
    child: LoanRoleId,
) -> impl Iterator<Item = MayFact> + 'a {
    let exclusive = shape.loan_mode(lender) == Some(RefMode::Exclusive)
        || may.contains(&MayFact::SuspendsExclusive(lender));
    exclusive
        .then_some(MayFact::SuspendsExclusive(child))
        .into_iter()
        .chain(
            may.suspensions(lender)
                .map(move |slot| MayFact::Suspends(child, slot)),
        )
}

/// A surviving reborrow still suspends the nearest live lenders after its
/// intermediate reference goes away. Follow every possible parent chain.
pub(super) fn remove_holder_facts(
    shape: &ContextShape,
    may: &mut MaySet,
    holder: SlotId,
    ending: &BTreeSet<LoanRoleId>,
) -> BTreeSet<SlotId> {
    let mut targeted = BTreeSet::new();
    let mut pending = Vec::new();
    for fact in may.iter() {
        match *fact {
            MayFact::Targets(loan, slot) | MayFact::Suspends(loan, slot)
                if ending.contains(&loan) =>
            {
                targeted.insert(slot);
            }
            MayFact::Parent(child, parent)
                if !ending.contains(&child) && ending.contains(&parent) =>
            {
                pending.push((child, parent));
            }
            _ => {}
        }
    }
    let mut seen = BTreeSet::new();
    let mut inherited = BTreeSet::new();
    while let Some((child, loan)) = pending.pop() {
        if child == loan || !seen.insert((child, loan)) {
            continue;
        }
        if !ending.contains(&loan) {
            inherited.insert(MayFact::parent(child, loan));
            continue;
        }
        inherited.extend(inherited_suspensions(shape, may, loan, child));
        pending.extend(may.parents(loan).map(|parent| (child, parent)));
    }
    may.retain(|fact| {
        !fact.ends_with_loans(ending)
            && !matches!(fact, MayFact::HeldBy(_, slot, _) | MayFact::ViewOffset(_, slot, ..) if *slot == holder)
    });
    may.extend(inherited);
    targeted
}

/// Release one slot's held loans without destroying the slot itself.
///
/// The slot stops being a holder. A loan ends only when no other holder
/// remains. A reborrow with a surviving holder remains live. Ending the last loan aimed
/// at a slot restores that slot's read and write authority.
pub(super) fn release_holder_loans(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &mut MustSet,
    holder: SlotId,
) -> bool {
    let ending = loans_ending_with(may, holder);
    if !ordinary_loans_restore_targets(shape, may, must, &ending)
        || unrestored_yielded_loan(shape, may, must, holder, &ending).is_some()
    {
        return false;
    }
    let released = regions::release_root(shape, may, must, holder);
    let mut targeted = remove_holder_facts(shape, may, holder, &ending);
    targeted.extend(released);
    restore_external_frame_holder_access(shape, may, must, &ending);

    restore_after_ending_loans(shape, may, must, &targeted);
    true
}

/// The access mode of a loan as seen through its current holder.
///
/// Prepared borrow sites always record an explicit mode. Parameter loans and
/// returned child loans may not have a prepared mode in this body, so fall back
/// to the holder's reference convention: a reference cell that is not
/// definitely exclusive (no `CanWrite`) grants only shared access. Generator
/// internal self-loans are not shared references.
pub(super) fn loan_access_mode(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    holder: SlotId,
    loan: LoanRoleId,
) -> RefMode {
    if let Some(mode) = shape.loan_mode(loan) {
        return mode;
    }
    let target_count = may
        .iter()
        .filter(|fact| matches!(fact, MayFact::Targets(candidate, _) if candidate == &loan))
        .count();
    if target_count > 1 {
        return RefMode::Exclusive;
    }
    // A child loan preserves the authority of its parent grant. Without a
    // recorded mode, do not assume the parent produced shared access.
    if may
        .iter()
        .any(|fact| matches!(fact, MayFact::Parent(child, _) if *child == loan))
    {
        return RefMode::Exclusive;
    }
    let structural_exclusive = shape.is_generator_internal_loan(loan)
        || shape
            .resume_loans()
            .values()
            .any(|roles| roles.loan == loan)
        || shape
            .matrix_roles_map()
            .values()
            .any(|roles| roles.domain_loans.contains(&loan) || roles.element_loans.contains(&loan));
    if !structural_exclusive
        && matches!(
            shape.slot_convention(holder),
            Some(crate::analysis::shape::OwnershipConvention::Reference)
        )
        && !must.contains(&MustFact::can_write(holder))
    {
        RefMode::Shared
    } else {
        RefMode::Exclusive
    }
}

/// Whether an access to `target` through `holder` is granted by a shared loan.
fn access_path_uses_shared_loan(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    target: SlotId,
    holder: Option<SlotId>,
) -> bool {
    shared_access_loan(shape, may, must, target, holder).is_some()
}

fn shared_access_loan(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    target: SlotId,
    holder: Option<SlotId>,
) -> Option<LoanRoleId> {
    let holder = holder?;
    may.iter().find_map(|fact| {
        let MayFact::HeldBy(loan, candidate, _) = fact else {
            return None;
        };
        if *candidate != holder
            || loan_access_mode(shape, may, must, holder, *loan) != RefMode::Shared
        {
            return None;
        }
        may.targets(*loan)
            .any(|slot| slot_is_in_subtree(shape, target, slot))
            .then_some(*loan)
    })
}

/// Opening a box preserves the current access path. Reading a stored
/// reference requires access to its descriptor before following its grant.
/// A reborrow of the descriptor can suspend that access separately from
/// a reborrow of the final value.
fn descriptor_access_failure(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    place: PlaceId,
    mode: RefMode,
) -> Option<FailureReason> {
    let place = body.place(place)?;
    if place.is_direct() {
        return None;
    }
    let (mut slot, start) = place_path_start(shape, place)?;
    let last = place
        .projections
        .iter()
        .rposition(|step| *step == Projection::Dereference)?;
    let mut holder = None;
    for (index, step) in place.projections[..=last].iter().enumerate().skip(start) {
        if *step != Projection::Dereference {
            slot = project_at(shape, may, place, slot, holder, index)?;
            continue;
        }
        let kind = dereference_kind(shape, place, index);
        if kind == Dereference::Reference
            && may
                .iter()
                .any(|fact| matches!(fact, MayFact::Targets(_, s) if *s == slot))
        {
            if let Some(loan) =
                conflicting_loan(shape, may, must, slot, holder, mode == RefMode::Exclusive)
            {
                return Some(
                    FailureReason::new(
                        Code::ConflictingBorrow,
                        "cannot access a stored reference while a conflicting borrow is active",
                    )
                    .with_check(Requirement::NoConflictingLoan, CheckOutcome::Unproven)
                    .with_loan(shape, body, loan),
                );
            }
        }
        if index == last {
            break;
        }
        let target = dereference_target_slot(shape, may, must, slot, kind).ok()?;
        if kind == Dereference::Reference && mode == RefMode::Exclusive {
            if let Some(loan) = shared_access_loan(shape, may, must, target, Some(slot)) {
                return Some(
                    FailureReason::new(
                        Code::MissingPermission,
                        "cannot use a stored reference exclusively through a shared borrow",
                    )
                    .with_check(Requirement::WritePermission, CheckOutcome::Violated)
                    .with_loan(shape, body, loan),
                );
            }
        }
        if kind == Dereference::Reference {
            holder = Some(slot);
        }
        slot = target;
    }
    None
}

/// Loans that authorize access through a reference holder. A prepared child
/// reference slot may not hold the loan itself when the aggregate (for example
/// a `split_at` result tuple) is the holder; walk enclosing aggregates and
/// select the child's own loan.
fn holder_loans(shape: &ContextShape, may: &MaySet, holder: SlotId) -> BTreeSet<LoanRoleId> {
    let direct = loans_held_by(may, holder);
    if !direct.is_empty() {
        return direct;
    }
    let mut current = shape.field_parent(holder);
    while let Some(parent) = current {
        let parent_loans = loans_held_by(may, parent);
        if !parent_loans.is_empty() {
            let selected = select_child_loans(shape, may, parent, holder, &parent_loans);
            if !selected.is_empty() {
                return selected;
            }
        }
        current = shape.field_parent(parent);
    }
    BTreeSet::new()
}

/// An exclusive borrow removes direct read access. Its holder can
/// still read through the loan until a child borrow suspends it.
fn read_authorized(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    target: SlotId,
    holder: Option<SlotId>,
) -> bool {
    if access_conflicts_with_child_loan(shape, may, must, target, holder, false) {
        return false;
    }
    if must.contains(&MustFact::can_read(target)) {
        return true;
    }
    let Some(holder) = holder else {
        return false;
    };
    holder_loans(shape, may, holder).into_iter().any(|loan| {
        may.targets(loan)
            .any(|slot| slot_is_in_subtree(shape, target, slot))
    })
}

/// Whether a live loan on the target itself or a descendant suspends a direct
/// or parent access path.
///
/// An access through a reference is authorized by a loan whose target is the
/// accessed slot or one of its ancestors. A loan aimed strictly inside the
/// accessed subtree is a child reborrow and wins: the parent path stays
/// suspended until that child ends. A direct access without a reference path
/// is also blocked by any overlapping loan, including an ancestor loan on the
/// whole aggregate.
fn access_conflicts_with_child_loan(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    target: SlotId,
    holder: Option<SlotId>,
    writing: bool,
) -> bool {
    conflicting_loan(shape, may, must, target, holder, writing).is_some()
}

// Keep the witness selected by the permission check available to diagnostics.
fn conflicting_loan(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    target: SlotId,
    holder: Option<SlotId>,
    writing: bool,
) -> Option<LoanRoleId> {
    let mut live = may.live_loans().peekable();
    live.peek()?;
    let mut authorizing = BTreeSet::new();
    let mut exact_access = BTreeSet::new();
    if let Some(holder) = holder {
        for loan in holder_loans(shape, may, holder) {
            if !may.contains(&MayFact::live_loan(loan)) {
                continue;
            }
            if may.contains(&MayFact::targets(loan, target)) {
                exact_access.insert(loan);
                authorizing.insert(loan);
            } else if may
                .targets(loan)
                .any(|slot| slot_is_in_subtree(shape, target, slot))
            {
                authorizing.insert(loan);
            }
        }
    }
    let can_suspend = !authorizing.is_empty() && may.has_parents();
    let frame_target = shape.is_generator_frame_slot(target);
    for loan in live {
        if authorizing.contains(&loan) {
            continue;
        }
        if !writing && shape.loan_mode(loan) == Some(RefMode::Shared) {
            // An escaping shared reborrow suspends its exclusive ancestor.
            // Other reads through the same shared view remain valid.
            if !may.contains(&MayFact::SuspendsExclusive(loan))
                || unique_grants(may, loan)
                    .take_while(|&id| shape.loan_mode(id) == Some(RefMode::Shared))
                    .any(|id| authorizing.contains(&id))
            {
                continue;
            }
        }
        // Inline generator frames of one body share static body-cell slots.
        // A loan held by another instance can refer to a shared body-cell
        // role. A loan targeting this frame root identifies it unambiguously,
        // even when another frame holds that loan.
        if frame_target
            && !may.contains(&MayFact::targets(loan, target))
            && may
                .holders(loan)
                .any(|holder| holder != target && shape.is_generator_frame_slot(holder))
        {
            continue;
        }
        // A repeated split can give distinct views the same abstract loan
        // role. Only a proof for every holder distinguishes the occurrences.
        if holder.is_some_and(|h| regions::separate_from(may, must, h, loan)) {
            continue;
        }
        // A live descendant of an authorizing reference loan suspends that
        // reference's whole authority, even when the child targets a disjoint
        // sibling. Split-half views are not in a `Parent` relation, so they do
        // not trip this check.
        if can_suspend
            && !is_split_at_output_loan(shape, loan)
            && !shape.is_generator_internal_loan(loan)
            && authorizing
                .iter()
                .any(|parent| loan_descends_from(may, loan, *parent))
        {
            return Some(loan);
        }
        for loan_target in may.suspensions(loan).chain(may.targets(loan)) {
            if loan_target == target {
                // An exact access path supersedes sibling/parent loans on the
                // same slot, but a live child reborrow still suspends that
                // exact path until the child ends.
                if exact_access.is_empty() {
                    return Some(loan);
                }
                let child_of_access = exact_access
                    .iter()
                    .any(|parent| loan_descends_from(may, loan, *parent));
                if child_of_access {
                    return Some(loan);
                }
                continue;
            }
            if saved_in_stationary_frame(shape, may, target, loan, loan_target) {
                continue;
            }
            // A descendant of the accessed target is a more specific child
            // loan. Without a reference path, an ancestor loan also blocks
            // direct access to the whole subtree.
            if slot_is_in_subtree(shape, loan_target, target)
                || (holder.is_none() && slot_is_in_subtree(shape, target, loan_target))
            {
                return Some(loan);
            }
        }
    }
    None
}

/// Follow grants only while each reborrow has a single possible parent.
pub(super) fn unique_grants(
    may: &MaySet,
    loan: LoanRoleId,
) -> impl Iterator<Item = LoanRoleId> + '_ {
    let mut seen = BTreeSet::new();
    std::iter::successors(Some(loan), |&id| {
        let mut parents = may.parents(id);
        let first = parents.next()?;
        parents.next().is_none().then_some(first)
    })
    .take_while(move |&id| seen.insert(id))
}

/// An index is meaningful only within the original storage family.
fn grant_chain(
    may: &MaySet,
    loan: LoanRoleId,
    array: SlotId,
) -> impl Iterator<Item = LoanRoleId> + '_ {
    unique_grants(may, loan).take_while(move |&id| may.contains(&MayFact::targets(id, array)))
}

/// A local can be assigned from several sources. A field reborrow only
/// describes an array member if its grant descends from an actual index.
pub(super) fn indexed_member<'a>(
    shape: &'a ContextShape,
    may: &MaySet,
    loan: LoanRoleId,
    root: SlotId,
) -> Option<&'a super::shape::IndexedReborrow> {
    let member = shape.indexed_reborrows.get(&loan)?;
    if member.through_member
        && !grant_chain(may, loan, root).skip(1).any(|id| {
            shape
                .indexed_reborrows
                .get(&id)
                .is_some_and(|g| !g.through_member)
        })
    {
        return None;
    }
    Some(member)
}

/// A helper can reborrow a selected member without spelling its index.
/// Follow only unambiguous grants on that same array. An unknown index
/// or slice starts a new coordinate system and stops the search.
pub(super) fn delegated_array_index(
    shape: &ContextShape,
    may: &MaySet,
    loan: LoanRoleId,
    array: SlotId,
) -> Option<u64> {
    let borrow = grant_chain(may, loan, array).find_map(|id| shape.array_borrow(id))?;
    borrow
        .index
        .filter(|_| borrow.container == shape.array_type(array))
}

/// Whether `loan` is a transitive child of `ancestor` through recorded
/// `Parent` edges. A reborrow passed through a call may be a grandchild of the
/// caller's surviving reference, so the suspension check must follow the whole
/// parent chain rather than only the immediate parent.
pub(super) fn loan_descends_from(may: &MaySet, loan: LoanRoleId, ancestor: LoanRoleId) -> bool {
    if loan == ancestor {
        return false;
    }
    let mut frontier = vec![loan];
    let mut seen = BTreeSet::from([loan]);
    while let Some(current) = frontier.pop() {
        for parent in may.parents(current) {
            if !seen.insert(parent) {
                continue;
            }
            if parent == ancestor {
                return true;
            }
            frontier.push(parent);
        }
    }
    false
}

/// Convert the bounds to the same coordinates as the target's vacancies.
fn subslice_excludes_holes(
    shape: &ContextShape,
    must: &MustSet,
    may: &MaySet,
    place: &crate::mir::Place,
    target: SlotId,
    holder: Option<SlotId>,
) -> bool {
    let Some((Projection::Subslice { start, end }, prefix)) = place.projections.split_last() else {
        return false;
    };
    let base = if through_view(shape, place, prefix.len()) {
        let Some(base) = holder.and_then(|holder| shape.view_offset(holder, may)) else {
            return false;
        };
        base
    } else {
        0
    };
    let lower = start.map_or(Some(0), |id| shape.constant_local(id));
    let Some(first) = lower.and_then(|lower| base.checked_add(lower)) else {
        return false;
    };
    let limit = end
        .and_then(|id| shape.constant_local(id))
        .and_then(|end| base.checked_add(end))
        .unwrap_or(u64::MAX);
    range_excludes_holes(shape, must, may, target, first, limit)
}

pub(super) fn range_excludes_holes(
    shape: &ContextShape,
    must: &MustSet,
    may: &MaySet,
    target: SlotId,
    start: u64,
    end: u64,
) -> bool {
    if end < start {
        return false;
    }
    let mut holes = Vec::new();
    for fact in may {
        match *fact {
            MayFact::FamilyMemberMoved(slot, key) if slot == target => match key {
                FamilyMemberKey::Constant(index) => holes.push(index),
                FamilyMemberKey::Dynamic(_)
                | FamilyMemberKey::Borrowed(..)
                | FamilyMemberKey::Relative(..)
                | FamilyMemberKey::Unknown => return false,
            },
            MayFact::FamilyMemberMoved(slot, _)
            | MayFact::FieldInitialization(slot, InitAlternative::Vacant)
                if slot_is_in_subtree(shape, slot, target) =>
            {
                // A nested child index is relative to its inner array. Only
                // the element index at the level of this view decides whether
                // the view exposes the hole.
                if let Some(index) = outer_element_index(shape, target, slot) {
                    holes.push(index);
                }
            }
            MayFact::CursorMemberMoved(slot, _)
                if slot == target || slot_is_in_subtree(shape, slot, target) =>
            {
                return false;
            }
            _ => {}
        }
    }
    for ((base, index), child) in shape.element_slots() {
        if *base == target && must.contains(&MustFact::field_vacant(*child)) {
            holes.push(*index);
            continue;
        }
        if slot_is_in_subtree(shape, *base, target)
            && must.contains(&MustFact::field_vacant(*child))
        {
            if let Some(index) = outer_element_index(shape, target, *child) {
                holes.push(index);
            }
        }
    }
    holes.iter().all(|index| *index < start || *index >= end)
}

/// The index of `slot` in the element family rooted at `target`.
///
/// Nested element slots use indices local to their own inner array. Walk up the
/// prepared element chain until it reaches an element child whose base is
/// exactly `target`.
fn outer_element_index(shape: &ContextShape, target: SlotId, slot: SlotId) -> Option<u64> {
    let mut current = Some(slot);
    while let Some(candidate) = current {
        if let Some((base, index)) = shape.element_slot_index(candidate) {
            if base == target {
                return Some(index);
            }
            current = Some(base);
        } else {
            current = shape.field_parent(candidate);
        }
    }
    None
}

enum GrantUse {
    Length,
    ArrayEdit,
    DelegateMember,
    PreserveMember,
}

/// A cleanup for a scalar overwrite and its immediately following
/// store form one replacement. No intermediate operation sees a hole.
fn followed_by_write(target: PlaceId, next: Option<&crate::mir::Operation>) -> bool {
    matches!(next.map(|op| &op.kind),
        Some(OperationKind::Move { destination, .. } | OperationKind::Copy { destination, .. })
            if *destination == target)
}

/// Prove field access on the original body, before treating any call
/// as a delegation. Recursive calls cannot justify their own grants.
pub(super) fn record_member_parameters(
    schema: &mut ContextShape,
    body: &TypedBody,
    prepared: &super::prepare::PreparedBodyShape,
) {
    if body.kind != BodyKind::Function {
        return;
    }
    let parameters = body
        .iter_locals()
        .filter(|(_, decl)| decl.role == crate::mir::LocalRole::Parameter);
    for (index, ((local, _), mode)) in parameters.zip(&prepared.parameter_modes).enumerate() {
        if *mode == Some(RefMode::Exclusive)
            && grant_feeds_only(&prepared.shape, body, local, None, GrantUse::DelegateMember)
        {
            schema.member_parameters.insert((body.id, index));
        }
    }
}

/// Prove that this parameter can be passed even when the array has holes.
pub(super) fn reads_only_length(shape: &ContextShape, body: &TypedBody, input: usize) -> bool {
    body.iter_locals()
        .filter(|(_, d)| d.role == crate::mir::LocalRole::Parameter)
        .nth(input)
        .is_some_and(|(local, _)| grant_feeds_only(shape, body, local, None, GrantUse::Length))
}

pub(super) fn length_only_borrow(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    destination: PlaceId,
) -> bool {
    borrow_feeds_only(shape, body, point, destination, GrantUse::Length)
}

/// Follow copies and moves of a temporary grant. Reject escapes and writes
/// through the grant other than the selected operation.
fn borrow_feeds_only(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    destination: PlaceId,
    expected: GrantUse,
) -> bool {
    let Some(destination_place) = body.place(destination) else {
        return false;
    };
    if !destination_place.projections.is_empty() {
        return false;
    }
    grant_feeds_only(shape, body, destination_place.base, Some(point), expected)
}

fn grant_feeds_only(
    shape: &ContextShape,
    body: &TypedBody,
    start: LocalId,
    origin: Option<ProgramPoint>,
    expected: GrantUse,
) -> bool {
    let direct = |place| body.place(place).filter(|p| p.is_direct()).map(|p| p.base);
    let mut pending = vec![start];
    let mut checked = BTreeSet::new();
    let mut observed = false;
    while let Some(local) = pending.pop() {
        if !checked.insert(local) {
            continue;
        }
        if local == body.return_local {
            return false;
        }
        // A loop cursor borrows the whole member before the body selects
        // a field. Follow the descriptor but judge each use by that field.
        let plain_field = |id| {
            matches!(expected, GrantUse::DelegateMember)
                && shape.independent_place(id)
                && body.place(id).is_some_and(|place| {
                    place.base == local
                        && matches!(place.projections.as_slice(),
                            [Projection::Dereference, fields @ ..] if !fields.is_empty()
                                && fields.iter().all(|p| structural_step(p).is_some()))
                })
        };
        let scalar_write = |id| {
            matches!(expected, GrantUse::PreserveMember)
                && shape.scalar_projections.contains(&id)
                && body.places[id].base == local
                && body.places[id]
                    .projections
                    .starts_with(&[Projection::Dereference])
        };
        for (block_id, block) in body.iter_blocks() {
            for (i, op) in block.operations.iter().enumerate() {
                if Some(ProgramPoint::new(block_id, i as u32)) == origin {
                    continue;
                }
                match &op.kind {
                    OperationKind::StorageLive(_) | OperationKind::StorageDead(_) => {}
                    OperationKind::Drop { target, .. } if direct(*target) == Some(local) => {}
                    OperationKind::Store {
                        destination,
                        incoming: Operand::Local(source),
                    } if *source == local => pending.push(*destination),
                    // Binding the grant writes the local descriptor. It
                    // does not replace the selected array through it.
                    OperationKind::Store { destination, .. }
                        if *destination == local && !matches!(expected, GrantUse::Length) => {}
                    OperationKind::Copy {
                        source,
                        destination,
                    }
                    | OperationKind::Move {
                        source,
                        destination,
                    } if direct(*source) == Some(local) => {
                        let Some(next) = direct(*destination) else {
                            return false;
                        };
                        pending.push(next);
                    }
                    OperationKind::Construct { fields, .. }
                        if fields.contains(&Operand::Local(local)) =>
                    {
                        return false
                    }
                    // Bounds checks read the descriptor without changing it.
                    OperationKind::CheckPlace(_)
                        if matches!(
                            expected,
                            GrantUse::DelegateMember | GrantUse::PreserveMember
                        ) => {}
                    OperationKind::Drop {
                        target,
                        reason: CleanupReason::AssignmentOverwrite,
                    } if scalar_write(*target)
                        && followed_by_write(*target, block.operations.get(i + 1)) => {}
                    OperationKind::Copy {
                        source,
                        destination,
                    }
                    | OperationKind::Move {
                        source,
                        destination,
                    } if scalar_write(*destination) && direct(*source).is_some() => {}
                    OperationKind::Copy {
                        source,
                        destination,
                    } if matches!(expected, GrantUse::PreserveMember)
                        && direct(*destination).is_some()
                        && body.place(*source).is_some_and(|p| {
                            p.base == local && p.projections.starts_with(&[Projection::Dereference])
                        }) =>
                    {
                        observed = true;
                    }
                    OperationKind::Copy { source, .. } | OperationKind::Borrow { source, .. }
                        if plain_field(*source) => {}
                    _ if assignment_destination(&op.kind).is_some_and(plain_field) => {}
                    OperationKind::Borrow {
                        source,
                        destination,
                        mode: RefMode::Shared,
                    } if matches!(expected, GrantUse::Length)
                        && body.places[*source].base == local
                        && body.places[*source].is_whole_reborrow() =>
                    {
                        let Some(next) = direct(*destination) else {
                            return false;
                        };
                        pending.push(next);
                    }
                    OperationKind::Borrow {
                        source,
                        destination,
                        ..
                    } if body.place(*source).is_some_and(|p| p.base == local) => {
                        if !matches!(expected, GrantUse::DelegateMember)
                            || !body.place(*source).is_some_and(|p| {
                                matches!(p.projections.as_slice(),
                                    [Projection::Dereference, tail @ ..] if !tail.is_empty()
                                        && tail.iter().all(|s| MemberStep::from_projection(s).is_some()))
                            })
                        {
                            return false;
                        }
                        if !slot_for_place(shape, body, *destination).is_some_and(|slot| {
                            shape.is_callable_environment_slot(slot)
                                || shape.array_referents.contains_key(&slot)
                        }) {
                            // Follow an intermediate row grant to its field uses.
                            if !shape.is_element_place(*source) {
                                return false;
                            }
                            let Some(next) = direct(*destination) else {
                                return false;
                            };
                            pending.push(next);
                        }
                        observed = true;
                    }
                    OperationKind::Move { destination, .. }
                    | OperationKind::Copy { destination, .. }
                    | OperationKind::Borrow { destination, .. }
                        if direct(*destination) == Some(local) => {}
                    _ if !matches!(expected, GrantUse::Length)
                        && operation_mentions_local(body, &op.kind, local) =>
                    {
                        return false
                    }
                    _ if operation_mentions_local(body, &op.kind, local)
                        && operation_destination_local(body, op) != Some(local) =>
                    {
                        return false
                    }
                    _ => {}
                }
            }
            if matches!(expected, GrantUse::Length) {
                let mut reads_view = false;
                crate::mir::visit_terminator_places(&block.terminator.kind, &mut |id| {
                    reads_view |= body.places[id].base == local;
                });
                if reads_view {
                    return false;
                }
            }
            match &block.terminator.kind {
                TerminatorKind::Call {
                    target, arguments, ..
                } if arguments.iter().any(|a| a.operand == Operand::Local(local)) => {
                    if let (GrantUse::DelegateMember, CallTarget::Direct(callee)) =
                        (&expected, target)
                    {
                        if arguments.iter().enumerate().all(|(i, a)| {
                            a.operand != Operand::Local(local) || shape.accepts_member(*callee, i)
                        }) {
                            continue;
                        }
                    }
                    let term = ProgramPoint::new(block_id, block.operations.len() as u32);
                    let input = match (&expected, shape.intrinsic_kind(term)) {
                        (GrantUse::Length, _) => shape.length_input(term),
                        (GrantUse::ArrayEdit, Some(IntrinsicKind::Push)) => Some(0),
                        // A coarse array edit must preserve all loans and tasks.
                        (
                            GrantUse::ArrayEdit,
                            Some(
                                IntrinsicKind::Clear
                                | IntrinsicKind::Remove
                                | IntrinsicKind::AppendBytes,
                            ),
                        ) => shape
                            .direct_local_slot(local)
                            .and_then(|slot| shape.array_referents.get(&slot))
                            .filter(|referent| referent.independent)
                            .map(|_| 0),
                        _ => None,
                    };
                    if arguments
                        .iter()
                        .enumerate()
                        .any(|(i, arg)| arg.operand == Operand::Local(local) && Some(i) != input)
                    {
                        return false;
                    }
                    observed = true;
                }
                TerminatorKind::Suspend { yielded, .. } if *yielded == Operand::Local(local) => {
                    return false
                }
                _ => {}
            }
        }
    }
    // A cursor need not use every item. No use also preserves the member.
    observed || matches!(expected, GrantUse::DelegateMember)
}

/// Whether an operation uses a local, including a projected access.
fn operation_mentions_local(body: &TypedBody, kind: &OperationKind, local: LocalId) -> bool {
    let mut used = matches!(*kind,
        OperationKind::StorageLive(id) | OperationKind::StorageDead(id)
        | OperationKind::Store { destination: id, .. } if id == local);
    crate::mir::visit_operands(kind, &mut |operand| {
        used |= operand.as_local() == Some(local)
    });
    crate::mir::visit_places(kind, &mut |id| used |= body.places[id].base == local);
    used
}

/// Whether a write to `target` is authorized directly or through an exclusive
/// reference access path held by `holder`.
fn write_authorized(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    target: SlotId,
    holder: Option<SlotId>,
) -> bool {
    if access_conflicts_with_child_loan(shape, may, must, target, holder, true) {
        return false;
    }
    if must.contains(&MustFact::can_write(target)) {
        return true;
    }
    let Some(holder) = holder else {
        return false;
    };
    for loan in holder_loans(shape, may, holder) {
        if loan_access_mode(shape, may, must, holder, loan) == RefMode::Shared {
            continue;
        }
        let targets_target = may.iter().any(|target_fact| {
            matches!(target_fact, MayFact::Targets(candidate, slot) if *candidate == loan && *slot == target)
        });
        if targets_target {
            return true;
        }
    }
    false
}

fn field_write_authorized(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    field: SlotId,
    holder: Option<SlotId>,
) -> bool {
    // A mutable local can initialize a member one field at a time. A
    // constant index and its structural suffix identify the exact storage
    // even before the element or its parent has a CanWrite fact.
    if holder.is_none()
        && element_family_root(shape, field).is_some()
        && shape
            .field_base(field)
            .is_some_and(|root| shape.slot_writable(root))
        && !access_conflicts_with_child_loan(shape, may, must, field, None, true)
    {
        return true;
    }
    let mut current = Some(field);
    while let Some(slot) = current {
        if write_authorized(shape, may, must, slot, holder) {
            return true;
        }
        current = shape.field_parent(slot);
    }
    false
}

fn intrinsic_reference_targets(may: &MaySet, must: &MustSet, slot: SlotId) -> BTreeSet<SlotId> {
    let targets = loans_held_by(may, slot)
        .into_iter()
        .flat_map(|loan| may.targets(loan))
        .collect();
    regions::targets(must, slot, targets)
}

pub(super) fn consume_slot_facts(may: &mut MaySet, must: &mut MustSet, slot: SlotId) {
    may.retain(|fact| match fact {
        MayFact::Depends(holder, _)
        | MayFact::Cardinality(holder, _)
        | MayFact::Initialization(holder, _)
        | MayFact::FieldInitialization(holder, _)
        | MayFact::CapturedField(holder, _, _)
        | MayFact::Outstanding(holder, _)
        | MayFact::Implementation(holder, _)
        | MayFact::FamilyMemberMoved(holder, _)
        | MayFact::CursorMemberMoved(holder, _) => *holder != slot,
        MayFact::HeldBy(_, holder, _) | MayFact::ViewOffset(_, holder, ..) => *holder != slot,
        _ => true,
    });
    must.consume_slot(slot);
}

/// Filter and split switch entries by the tested carrier's possible labels.
///
/// A known tag reaches only its matching target. At an unknown tag, each
/// successor observes its own variant and retains the current receiver state.
fn switch_tag_edges(
    shape: &ContextShape,
    body: &TypedBody,
    value: PlaceId,
    targets: &[(crate::ids::VariantId, BlockId)],
    input: &AbstractState,
) -> Vec<(BlockId, AbstractState)> {
    let position = direct_carrier_position(shape, body, value);
    let mut edges: BTreeMap<BlockId, AbstractState> = BTreeMap::new();
    for (key, base) in input.iter() {
        let BaseState::Reachable { may, must } = base else {
            continue;
        };
        let key = shape.canonical_partition_key(key);
        let carriers = body
            .place(value)
            .and_then(|place| possible_place_slots(shape, may, must, place))
            .unwrap_or_default();
        let carrier = carriers.first().copied().filter(|_| carriers.len() == 1);
        // A borrowed match reads the current tag if every possible referent
        // agrees. Only direct carriers retain new branch refinements.
        let borrowed = body.place(value).is_some_and(borrowed_carrier_path);
        let known = |slot| {
            if borrowed {
                if let Some(ObservationLabel::Tag(v)) = shape
                    .variant_position_for_slot(slot)
                    .map(|i| key.label_at(i))
                {
                    return Some(v);
                }
            }
            active_field_variant(shape, must, slot)
        };
        let active = match position.map(|position| key.label_at(position)) {
            Some(ObservationLabel::Tag(variant)) => Some(variant),
            _ => carriers.first().and_then(|first| {
                let tag = known(*first)?;
                carriers
                    .iter()
                    .all(|slot| known(*slot) == Some(tag))
                    .then_some(tag)
            }),
        };
        for (variant, target) in targets {
            if active.is_some_and(|known| known != *variant) {
                continue;
            }
            if active.is_none()
                && carrier.is_some_and(|slot| {
                    members::variant_absent(shape, body, may, must, value, slot, *variant)
                        || shape
                            .variant_field_slots(slot, *variant)
                            .into_iter()
                            .any(|field| must.contains(&MustFact::InactivePayload(field)))
                })
            {
                continue;
            }
            let label = ObservationLabel::Tag(*variant);
            let next_key = match position {
                Some(position) => key.with_label_at(position, label),
                None => key.clone(),
            };
            let mut state = base.clone();
            if let Some(carrier) = carrier {
                if shape.take_none_variant(carrier) == Some(*variant) {
                    state = refine_take_none(shape, carrier, base);
                }
                // A selected value can come from several array members.
                // Its tag rules out the obligations of other payloads. Do
                // not refine a shared family through an indexed observation.
                if carrier_slot(shape, body, value) == Some(carrier) {
                    for &field in shape.field_children(carrier) {
                        if shape.field_variant(field).is_some_and(|v| v != *variant) {
                            forget_absent_obligations(shape, field, &mut state);
                        }
                    }
                }
                // A resume can supply the tag without per-field facts.
                // Record the selected payload before the first binding
                // moves a field and invalidates the whole-value guarantee.
                if active_field_variant(shape, must, carrier).is_none() {
                    refine_variant_payload(shape, &mut state, carrier, *variant);
                }
            }
            edges
                .entry(*target)
                .or_default()
                .insert_join(next_key, state);
        }
    }
    edges.into_iter().collect()
}

/// A complete enum can reach a match without field facts. Its selected
/// payload includes the fields of a boxed record. Stop at nested tags,
/// claims and arrays. A tag does not determine which members they contain.
fn refine_variant_payload(
    shape: &ContextShape,
    state: &mut BaseState,
    carrier: SlotId,
    variant: crate::ids::VariantId,
) {
    let BaseState::Reachable { may, must } = state else {
        return;
    };
    let incomplete = |slot| {
        may.contains(&MayFact::initialization(slot, InitAlternative::Vacant))
            || may.contains(&MayFact::field_initialization(
                slot,
                InitAlternative::Vacant,
            ))
    };
    if !slot_initialized(shape, must, carrier) || incomplete(carrier) {
        return;
    }
    let readable = must.contains(&MustFact::can_read(carrier));
    let valid = shape
        .footprint(carrier)
        .iter()
        .all(|role| must.contains(&MustFact::valid_storage(*role)));
    let mut pending = shape.variant_field_slots(carrier, variant);
    while let Some(field) = pending.pop() {
        if must.contains(&MustFact::field_vacant(field)) || incomplete(field) {
            continue;
        }
        must.insert(MustFact::field_full(field));
        if readable {
            must.insert(MustFact::can_read(field));
        }
        if valid {
            must.extend(
                shape
                    .footprint(field)
                    .iter()
                    .copied()
                    .map(MustFact::valid_storage),
            );
        }
        if !has_variant_fields(shape, field)
            && !shape.is_claim_slot(field)
            && !shape.is_owned_array_slot(field)
        {
            pending.extend(shape.field_children(field));
        }
    }
}

/// Apply proven-empty elimination on a `take_row` exhaustion edge.
///
/// The selected occurrence does not exist on `None`, and the residual source
/// group is empty. Removing both roles from the coverage witness leaves the
/// already-routed destination groups and keeps the loop backedge normalized to
/// the same mask as the `Some` branch after its append fold.
fn refine_take_none(shape: &ContextShape, result: SlotId, base: &BaseState) -> BaseState {
    let BaseState::Reachable { may, must } = base else {
        return base.clone();
    };
    let mut may = may.clone();
    let mut must = must.clone();
    // The selected occurrence does not exist on `None`. Release the child loan
    // installed for the `take_row` result so dropping the now-empty residual
    // group below is not blocked by a phantom selected-row loan.
    let _ = release_holder_loans(shape, &mut may, &mut must, result);
    // The selected occurrence does not exist and exhaustion proves the
    // residual source group empty. Remove the selected role and the residual
    // role from the witness. If the residual group is also a routed
    // destination, recombination may later consume it as a proven-empty member.
    let mut removed = Vec::new();
    if let Some(role) = shape.group_role(result) {
        removed.push(role);
    }
    if let Some(residual) = shape.take_residual_slot(result) {
        if let Some(role) = shape.group_role(residual) {
            removed.push(role);
        }
        refine_empty_rows(&mut may, residual);
    }
    if let Some(port) = port_of(&must, result) {
        if let Some(mask) = cover_mask(&must, port) {
            let mut next = mask;
            for role in removed {
                next = mask_without_role(next, role);
            }
            set_cover(&mut must, port, next);
        }
    }
    BaseState::from_sets(may, must)
}

fn forget_absent_obligations(shape: &ContextShape, root: SlotId, state: &mut BaseState) {
    if let BaseState::Reachable { may, must } = state {
        may.retain(|fact| {
            !matches!(fact, MayFact::Outstanding(holder, _)
                | MayFact::CapturedField(holder, _, super::facts::CapturedResource::Completion(_))
                if slot_is_in_subtree(shape, *holder, root))
        });
        must.retain_details(|fact| {
            !matches!(fact, MustFact::Enrolled(holder, _, _) | MustFact::EnrolledChild(holder, ..)
                if slot_is_in_subtree(shape, *holder, root))
        });
    }
}

/// The false edge of an owned sequence guard has no unvisited members.
/// Every taken member got its own obligations at the cursor move. Only
/// forget the remaining family, never a selected or forwarded value.
/// Ordinary cleanup still releases the family's possible borrow holders.
fn exhaust_cursor(
    shape: &ContextShape,
    body: &TypedBody,
    member: PlaceId,
    state: &mut AbstractState,
) {
    let root = shape
        .direct_local_slot(body.places[member].base)
        .expect("verified cursor");
    for base in state.values_mut() {
        forget_absent_obligations(shape, root, base);
    }
}

/// Forward normalized partitions without interpreting unrelated facts.
/// A jump reads no facts. A Boolean branch examines one condition per
/// partition. An owned cursor can remove obligations and needs a full scan.
pub(super) struct Forwarded {
    pub edges: Vec<(BlockId, AbstractState)>,
    pub visits: usize,
}

pub(super) fn forward_control(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    input: &mut AbstractState,
) -> Option<Forwarded> {
    let term = body.terminator_at(point)?;
    if let Some(locals) = shape.scalar_facts().initialized.get(&point) {
        for base in input.values_mut() {
            if let BaseState::Reachable { must, .. } = base {
                install_initialized_locals(shape, must, locals);
            }
        }
    }
    let (condition, then_block, else_block) = match term.kind {
        TerminatorKind::Goto(target) => {
            return Some(Forwarded {
                edges: vec![(target, std::mem::take(input))],
                visits: 0,
            });
        }
        TerminatorKind::Branch {
            condition,
            then_block,
            else_block,
        } => (condition, then_block, else_block),
        _ => return None,
    };
    let mut visits = input.entry_count();
    let mut yes = AbstractState::new();
    let mut no = AbstractState::new();
    for (mut key, base) in std::mem::take(input).into_entries() {
        let [left, right] = branch_arms(shape, point, condition, &key, &base);
        if let Some(guard) = left {
            let mut taken = key.clone();
            taken.guards = guard;
            if right.is_none() {
                visits += yes.route(taken, base);
                continue;
            }
            // Only an unresolved condition needs a complete second copy.
            visits += base.fact_count();
            visits += yes.route(taken, base.clone());
        }
        if let Some(guard) = right {
            key.guards = guard;
            visits += no.route(key, base);
        }
    }
    if let Some(member) = term.owned_cursor() {
        visits += no.fact_count();
        exhaust_cursor(shape, body, member, &mut no);
    }
    if let Some((root, empty_when)) = shape.empty_edge(point.block) {
        let empty = if empty_when { &mut yes } else { &mut no };
        visits += empty.fact_count();
        for base in empty.values_mut() {
            if shape.is_row_view_slot(root) {
                if let BaseState::Reachable { may, .. } = base {
                    refine_empty_rows(may, root);
                }
            } else {
                forget_absent_obligations(shape, root, base);
                base.insert_must(MustFact::EmptyArray(root));
            }
        }
    }
    let edges = [(then_block, yes), (else_block, no)]
        .into_iter()
        .filter(|(_, s)| !s.is_unreachable())
        .collect();
    Some(Forwarded { edges, visits })
}

/// Transfer one terminator at `point`.
pub fn transfer_terminator(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    input: &AbstractState,
) -> CheckedEdges {
    let Some(terminator) = body.terminator_at(point) else {
        return CheckedEdges::bad();
    };

    match &terminator.kind {
        TerminatorKind::Goto(_) | TerminatorKind::Branch { .. } => {
            let forwarded = forward_control(shape, body, point, &mut input.clone())
                .expect("control terminator");
            CheckedEdges::success(forwarded.edges)
        }
        TerminatorKind::Return => {
            use super::facts::CompletionObligation::{Drain, Join};
            for fact in input.iter().filter_map(|(_, base)| base.may()).flatten() {
                let (site, message, origin) = match *fact {
                    MayFact::Outstanding(_, Join(owner, site)) if owner == body.id => (
                        site,
                        "join this task before returning from its spawning function",
                        "task spawned here",
                    ),
                    MayFact::Outstanding(_, Drain(owner, site)) if owner == body.id => (
                        site,
                        "join this task group before returning from its creating function",
                        "task group created here",
                    ),
                    _ => continue,
                };
                let mut reason = FailureReason::new(Code::UnjoinedTask, message)
                    .with_check(Requirement::Join, CheckOutcome::Unproven);
                if let Some(span) = body.source_span(site) {
                    reason = reason.with_origin(span, origin);
                }
                return CheckedEdges::bad_with_reason(reason);
            }
            if body.kind == BodyKind::Generator {
                // A generator `return` has no payload; it is the same cleanup
                // and completion transition as `CompleteGenerator`. Never
                // fabricate an ordinary return edge for a generator body.
                let mut edges = CheckedEdges::success(Vec::new());
                edges.generator_completed = Some(input.clone());
                return edges;
            }
            // A returned child reborrow keeps its caller-visible target alive.
            // The callee may not emit an explicit drop of the parameter
            // reference cell, so strengthen the returned loans here before the
            // exits are computed.
            let mut adjusted = input.clone();
            strengthen_returned_loan_addresses(shape, body, &mut adjusted);
            let input = &adjusted;
            if let Some(loan) = escaping_return_loan(shape, body, input) {
                let reason = FailureReason::new(
                    Code::SurvivingDependency,
                    "the returned reference would outlive local storage",
                )
                .with_check(Requirement::AddressStable, CheckOutcome::Unproven)
                .with_note("return an owned value or borrow from storage that outlives the call");
                return CheckedEdges::bad_with_reason(reason.with_loan(shape, body, loan));
            }
            let exits = return_exits(shape, body, input);
            for (label, state) in &exits {
                let allow_error_vacancy = matches!(label, ExitLabel::Err);
                if let Some(slot) = unrestored_parameter(state, shape, allow_error_vacancy) {
                    return CheckedEdges::bad_with_reason(diagnostics::restoration_failure(
                        shape,
                        body,
                        Some(slot),
                        *label,
                    ));
                }
            }
            let mut edges = CheckedEdges::success(Vec::new());
            edges.exits = exits;
            edges
        }
        TerminatorKind::Abort => CheckedEdges::abort(),
        TerminatorKind::Unreachable => CheckedEdges::bad(),
        TerminatorKind::Call {
            target: CallTarget::Callable(_),
            ..
        } => CheckedEdges::unsupported(UnsupportedOp::new(
            body.id,
            point,
            UnsupportedFeature::Callable,
        )),
        TerminatorKind::Call { .. } => {
            CheckedEdges::unsupported(UnsupportedOp::new(body.id, point, UnsupportedFeature::Call))
        }
        TerminatorKind::SwitchTag { value, targets } => {
            if targets.is_empty() {
                CheckedEdges::bad()
            } else {
                CheckedEdges::success(switch_tag_edges(shape, body, *value, targets, input))
            }
        }
        TerminatorKind::Suspend {
            yielded,
            state,
            continuation,
        } => suspend_edges(shape, body, point, input, *yielded, *state, *continuation),
        TerminatorKind::CompleteGenerator => {
            let mut edges = CheckedEdges::success(Vec::new());
            edges.generator_completed = Some(input.clone());
            edges
        }
    }
}

fn bool_fact(must: &MustSet, slot: SlotId) -> Option<bool> {
    [false, true]
        .into_iter()
        .find(|value| must.contains(&MustFact::BoolValue(slot, *value)))
}

/// Return the successor history for each feasible arm, true first.
pub(super) fn branch_arms(
    shape: &ContextShape,
    point: ProgramPoint,
    condition: Operand,
    key: &PartitionKey,
    base: &BaseState,
) -> [Option<crate::mir::symbolic::Guard>; 2] {
    let known = shape.known_boolean(condition).or_else(|| {
        bool_fact(
            base.must()?,
            shape.direct_local_slot(condition.as_local()?)?,
        )
    });
    let known = known.or_else(|| {
        let (array, empty_when) = shape.empty_edge(point.block)?;
        base.must()?
            .contains(&MustFact::EmptyArray(array))
            .then_some(empty_when)
    });
    [true, false].map(|taken| {
        if known.is_some_and(|value| value != taken) {
            None
        } else {
            shape
                .scalar_facts()
                .paths
                .branch(point.block, taken, key.guards)
        }
    })
}

/// Transfer one generator suspension.
///
/// The suspension exit keeps the pre-move body state so the caller can map the
/// yielded value's dependencies onto its frame and child loan. The continuation
/// edge moves the yielded operand out of the body, exactly as the runtime does,
/// so a later use of that local is a checked use-after-move.
fn suspend_edges(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    input: &AbstractState,
    yielded: Operand,
    state: FrameStateId,
    continuation: BlockId,
) -> CheckedEdges {
    let yielded_slot = match yielded {
        Operand::Local(local) => shape.direct_local_slot(local),
        Operand::Constant(_) => None,
    };
    let mut suspension = AbstractState::new();
    let mut output = AbstractState::new();
    for (key, base) in input.iter() {
        suspension.insert_join(key.clone(), base.clone());
        let BaseState::Reachable { may, must } = base else {
            output.insert_join(key.clone(), base.clone());
            continue;
        };
        let mut may = may.clone();
        let mut must = must.clone();
        if let Some(slot) =
            yielded_slot.filter(|slot| shape.is_owned_array_slot(*slot) || shape.is_box_slot(*slot))
        {
            // The caller receives the allocation. Its payload lenders remain
            // live in the frame until their holders are dropped.
            consume_slot_facts(&mut may, &mut must, slot);
        } else if let Operand::Local(local) = yielded {
            let Some(place) = direct_place_for_local(body, local) else {
                return CheckedEdges::bad();
            };
            let target = place_slot(shape, body, &may, &must, place);
            if drop_place(
                shape,
                body,
                (point, place),
                target,
                CleanupReason::ScopeExit,
                &mut may,
                &mut must,
            )
            .is_err()
            {
                return CheckedEdges::bad();
            }
        }
        output.insert_join(key.clone(), BaseState::from_sets(may, must));
    }
    let mut edges = CheckedEdges::success(vec![(continuation, output)]);
    if !suspension.is_unreachable() {
        edges
            .suspensions
            .insert(state, FrameSuspension::new(suspension, yielded_slot));
    }
    edges
}

fn direct_place_for_local(body: &TypedBody, local: LocalId) -> Option<PlaceId> {
    body.iter_places()
        .find(|(_, place)| place.base == local && place.projections.is_empty())
        .map(|(id, _)| id)
}

/// Whether a returned value carries a live reference to a non-parameter local
/// storage cell from this body. Such a lender's storage dies with the frame, so
/// the escape is rejected even when the reference is nested in a tuple, record,
/// array, box, or closure environment.
fn escaping_return_loan(
    shape: &ContextShape,
    body: &TypedBody,
    input: &AbstractState,
) -> Option<LoanRoleId> {
    let result_slot = shape.direct_local_slot(body.return_local)?;
    let result_slots: BTreeSet<SlotId> = subtree_slots(shape, result_slot).into_iter().collect();
    let mut local_roles = BTreeMap::new();
    for (local, declaration) in body.iter_locals() {
        if let Some(slot) = shape.direct_local_slot(local) {
            local_roles.insert(slot, declaration.role);
        }
    }
    for (_, base) in input.iter() {
        let BaseState::Reachable { may, .. } = base else {
            continue;
        };
        let live: BTreeSet<LoanRoleId> = may
            .iter()
            .filter_map(|fact| match fact {
                MayFact::LiveLoan(loan) => Some(*loan),
                _ => None,
            })
            .collect();
        for fact in may {
            let MayFact::HeldBy(loan, holder, _) = fact else {
                continue;
            };
            if !live.contains(loan) || !result_slots.contains(holder) {
                continue;
            }
            for target_fact in may {
                let MayFact::Targets(candidate, target) = target_fact else {
                    continue;
                };
                if *candidate != *loan {
                    continue;
                }
                let base = shape.field_base(*target).unwrap_or(*target);
                if local_roles
                    .get(&base)
                    .is_some_and(|role| *role != crate::mir::LocalRole::Parameter)
                {
                    return Some(*loan);
                }
            }
        }
    }
    None
}

/// Add address requirements for live loans carried by the returned value.
///
/// A returned `&mut (*s).a` is a child loan whose target is caller storage.
/// Even when the callee does not explicitly drop the parameter reference cell,
/// moving the caller's owner must stay blocked while that child loan lives.
fn strengthen_returned_loan_addresses(
    shape: &ContextShape,
    body: &TypedBody,
    state: &mut AbstractState,
) {
    let Some(result_slot) = shape.direct_local_slot(body.return_local) else {
        return;
    };
    let result_slots: BTreeSet<SlotId> = subtree_slots(shape, result_slot).into_iter().collect();
    let keys: Vec<PartitionKey> = state.iter().map(|(key, _)| key.clone()).collect();
    for key in keys {
        let Some(base) = state.get_mut(&key) else {
            continue;
        };
        let BaseState::Reachable { may, .. } = base else {
            continue;
        };
        super::boundary::forward_shared_returns(shape, may, result_slot);
        let returned_loans: BTreeSet<LoanRoleId> = may
            .iter()
            .filter_map(|fact| match fact {
                MayFact::HeldBy(loan, holder, _) if result_slots.contains(holder) => Some(*loan),
                _ => None,
            })
            .collect();
        if returned_loans.is_empty() {
            continue;
        }
        let targets: Vec<_> = may
            .iter()
            .filter_map(|fact| match fact {
                MayFact::Targets(loan, target) if returned_loans.contains(loan) => {
                    Some((*loan, *target))
                }
                _ => None,
            })
            .collect();
        for (loan, target) in targets {
            for storage in shape.footprint(target) {
                may.insert(MayFact::needs_address(loan, *storage));
            }
        }
    }
}

/// Split a returning state into its result alternatives.
///
/// A `Result` return local has a prepared variant position. `Ok` and `Err`
/// partitions become distinct exits. An unknown or inactive tag is duplicated
/// to both alternatives because the `Ok` contract is the stronger one and the
/// `Err` contract only relaxes the explicitly vacant parameters.
fn return_exits(
    shape: &ContextShape,
    body: &TypedBody,
    input: &AbstractState,
) -> BTreeMap<ExitLabel, AbstractState> {
    let mut exits: BTreeMap<ExitLabel, AbstractState> = BTreeMap::new();
    let Some(result_exit) = shape.result_exit() else {
        exits.insert(ExitLabel::Ordinary, input.clone());
        return exits;
    };
    let position = shape.variant_position_for_local(body.return_local);
    let mut reachable = false;
    for (key, base) in input.iter() {
        if !matches!(base, BaseState::Reachable { .. }) {
            continue;
        }
        reachable = true;
        let key = shape.canonical_partition_key(key);
        let labels: &[ExitLabel] = match position.map(|position| key.label_at(position)) {
            Some(ObservationLabel::Tag(variant)) if variant == result_exit.ok_variant => {
                &[ExitLabel::Ok]
            }
            Some(ObservationLabel::Tag(variant)) if variant == result_exit.err_variant => {
                &[ExitLabel::Err]
            }
            _ => &[ExitLabel::Ok, ExitLabel::Err],
        };
        for label in labels {
            exits
                .entry(*label)
                .or_default()
                .insert_join(key.clone(), base.clone());
        }
    }
    if !reachable {
        exits.insert(ExitLabel::Ordinary, input.clone());
    }
    exits
}

/// Check the exclusive-reference return contract for one result alternative.
///
/// An ordinary exclusive reference must leave every target it still borrows
/// definitely full on every partition. A vacant parameter has the same `Ok`
/// contract. On `Err`, the caller can also receive a vacant target or a
/// record with a known initialization state for each field. Check the same
/// condition whether the incoming loan still has a holder or has ended.
fn unrestored_parameter(
    state: &AbstractState,
    shape: &ContextShape,
    allow_error_vacancy: bool,
) -> Option<SlotId> {
    for obligation in shape.exit_obligations() {
        let allow_vacant = allow_error_vacancy && obligation.permits_error_vacancy();
        for (_, base) in state.iter() {
            let BaseState::Reachable { may, must } = base else {
                continue;
            };
            let active = loans_held_by(may, obligation.slot);
            let targets = may.iter().filter_map(|fact| match *fact {
                MayFact::Targets(loan, target)
                    if active.contains(&loan) && may.contains(&MayFact::live_loan(loan)) =>
                {
                    Some(target)
                }
                _ => None,
            });
            // A root has no caller to check a target after the reference moves.
            let original = shape.root_targets.get(&obligation.slot).copied();
            for target in targets.chain(original) {
                if reference_target_full(shape, must, target) {
                    continue;
                }
                if allow_vacant
                    && (must.contains(&MustFact::vacant(target))
                        || must.contains(&MustFact::field_vacant(target))
                        || super::boundary::fields_have_known_presence(base, shape, target))
                {
                    continue;
                }
                return Some(obligation.slot);
            }
        }
    }
    None
}

/// A definite enrollment follows the whole group. Erasing an index can
/// keep the possible children, but cannot establish this for every member.
fn move_enrollments(must: &mut MustSet, source: SlotId, destination: SlotId) {
    if source == destination {
        return;
    }
    let mut moved = Vec::new();
    must.retain_details(|fact| {
        moved.push(match *fact {
            MustFact::Enrolled(slot, body, site) if slot == source => {
                MustFact::Enrolled(destination, body, site)
            }
            MustFact::EnrolledChild(slot, body, site, child) if slot == source => {
                MustFact::EnrolledChild(destination, body, site, child)
            }
            _ => return true,
        });
        false
    });
    must.extend(moved);
}

/// Editing the backing allocation leaves the handle in its original place.
/// An array field still belongs to its enclosing aggregate.
fn restore_array_handle(shape: &ContextShape, must: &mut MustSet, array: SlotId) {
    if shape.is_field_slot(array) {
        install_field_full(must, array);
    } else {
        must.remove(&MustFact::vacant(array));
        must.insert(MustFact::full(array));
        must.insert(MustFact::owns(array));
    }
}

// Track whole scalar cells. Indexed families and aggregate summaries can denote
// several concrete values and cannot carry a definite Boolean for one member.
fn update_bool_value(
    shape: &ContextShape,
    body: &TypedBody,
    op: &OperationKind,
    input: &BaseState,
    write_target: Option<SlotId>,
    output: &mut MustSet,
) {
    let BaseState::Reachable { may, must } = input else {
        return;
    };
    let slot = |id| {
        let place = body.place(id)?;
        let resolved = if place.is_direct() {
            shape.slot_for_place(id, place)?
        } else {
            resolve_place_path_slot(shape, may, must, place)?
        };
        (place.is_direct() || shape.is_boolean_slot(resolved)).then_some(resolved)
    };
    let written_slot = |id| {
        if scalar_dereference(shape, body, id) {
            write_target.filter(|s| shape.is_boolean_slot(*s))
        } else {
            slot(id)
        }
    };
    let operand = |value: Operand| match value {
        Operand::Constant(id) => shape.boolean_literals.get(&id).copied(),
        Operand::Local(local) => shape
            .direct_local_slot(local)
            .and_then(|s| bool_fact(must, s))
            .or_else(|| shape.branch_constant(local)),
    };
    let forget = |out: &mut MustSet, s| {
        out.remove(&MustFact::BoolValue(s, true));
        out.remove(&MustFact::BoolValue(s, false));
    };
    let (dst, value) = match *op {
        OperationKind::Constant { destination, value } => (
            slot(destination),
            shape.boolean_literals.get(&value).copied(),
        ),
        OperationKind::Copy {
            destination,
            source,
        }
        | OperationKind::Move {
            destination,
            source,
        } => {
            let value = body.place(source).and_then(|place| {
                if place.is_direct() {
                    return slot(source)
                        .and_then(|s| bool_fact(must, s))
                        .or_else(|| shape.branch_constant(place.base));
                }
                let targets = possible_place_slots(shape, may, must, place)?;
                let value = bool_fact(must, *targets.first()?)?;
                targets
                    .iter()
                    .all(|&s| {
                        shape.is_boolean_slot(s) && must.contains(&MustFact::BoolValue(s, value))
                    })
                    .then_some(value)
            });
            if matches!(op, OperationKind::Move { .. }) {
                if let Some(s) = slot(source) {
                    forget(output, s);
                }
            }
            (written_slot(destination), value)
        }
        OperationKind::Store {
            destination,
            incoming,
        } => (shape.direct_local_slot(destination), operand(incoming)),
        OperationKind::Unary {
            op: UnaryOp::Not,
            argument,
            destination,
        } => (slot(destination), operand(argument).map(|v| !v)),
        OperationKind::Borrow { destination, .. }
        | OperationKind::Construct { destination, .. }
        | OperationKind::Unary { destination, .. }
        | OperationKind::Binary { destination, .. }
        | OperationKind::Convert { destination, .. } => (slot(destination), None),
        OperationKind::StorageDead(local) => (shape.direct_local_slot(local), None),
        OperationKind::Drop { target, .. } => (written_slot(target), None),
        _ => return,
    };
    if let Some(s) = dst {
        forget(output, s);
        if let Some(v) = value {
            output.insert(MustFact::BoolValue(s, v));
        }
    }
}

/// Rejected operations retain the failed check alongside the input partition.
/// Rules that have not yet identified a requirement use the ordinary explanation.
enum Rejection {
    Explain,
    Check(CheckEvidence<LocalId>),
    Pinned(LoanRoleId),
    Report(FailureReason),
    PendingTarget(FailureReason),
}

impl Rejection {
    fn explain(
        self,
        shape: &ContextShape,
        body: &TypedBody,
        fallback: impl FnOnce() -> FailureReason,
    ) -> FailureReason {
        match self {
            Self::Explain => fallback(),
            Self::Report(reason) | Self::PendingTarget(reason) => reason,
            Self::Pinned(loan) => fallback()
                .with_loan(shape, body, loan)
                .with_check(Requirement::AddressStable, CheckOutcome::Unproven),
            Self::Check(evidence) => {
                let mut reason = fallback();
                if let Requirement::Target { .. } = &evidence.requirement {
                    reason.note = Some("keep the source identifiable when selecting the slice");
                }
                if let Requirement::ElementInitialized {
                    previous: Some(previous),
                } = &evidence.requirement
                {
                    reason
                        .origin
                        .get_or_insert((*previous, "earlier index evaluated here"));
                }
                reason.evidence = Some(Box::new(evidence));
                reason
            }
        }
    }

    fn unproven(requirement: Requirement<LocalId>) -> Self {
        Self::Check(CheckEvidence::new(requirement, CheckOutcome::Unproven))
    }

    fn unresolved(requirement: Requirement<LocalId>) -> Self {
        Self::Check(CheckEvidence::new(requirement, CheckOutcome::Unresolved))
    }

    fn missing_transfer() -> Self {
        Self::Check(CheckEvidence::new(
            Requirement::Transfer,
            CheckOutcome::Unsupported,
        ))
    }

    fn unavailable(must: &MustSet, slot: SlotId) -> Self {
        if must.contains(&MustFact::vacant(slot)) || must.contains(&MustFact::field_vacant(slot)) {
            Self::violated(Requirement::Initialized)
        } else {
            Self::unproven(Requirement::Initialized)
        }
    }

    fn violated(requirement: Requirement<LocalId>) -> Self {
        Self::Check(CheckEvidence::new(requirement, CheckOutcome::Violated))
    }
}

impl From<FailureReason> for Rejection {
    fn from(reason: FailureReason) -> Self {
        Self::Report(reason)
    }
}

type TransferResult<T> = Result<T, Rejection>;

/// Access follows ownership across fields and owned containers. A borrow
/// stored in a field starts a different path when it is dereferenced.
fn drop_guard(
    shape: &ContextShape,
    body: &TypedBody,
    place: PlaceId,
    may: &MaySet,
    must: &MustSet,
) -> Option<super::facts::DropGuard> {
    use super::facts::DropGuard;
    let access = shape.drop_access.get(&place)?;
    if access.protected_field {
        return Some(DropGuard::Field);
    }
    if !access.indirect
        || !may
            .iter()
            .any(|fact| matches!(fact, MayFact::DropGuard(..)))
    {
        return None;
    }
    let holder = if access.holder_is_base {
        shape.direct_local_slot(body.place(place)?.base)
    } else {
        access
            .holder
            .and_then(|holder| place_slot(shape, body, may, must, holder).map(|(slot, _)| slot))
    };
    let loans = holder.map(|slot| holder_loans(shape, may, slot));
    may.iter()
        .filter_map(|fact| match fact {
            MayFact::DropGuard(loan, guard)
                if loans.as_ref().is_none_or(|held| held.contains(loan)) =>
            {
                Some(if access.interior {
                    DropGuard::Field
                } else {
                    *guard
                })
            }
            _ => None,
        })
        .min()
}

pub(super) fn destructor_access_failure(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    base: &BaseState,
) -> Option<&'static str> {
    let BaseState::Reachable { may, must } = base else {
        return None;
    };
    let protected_access = |place| {
        // All possible incoming states still have an explicitly vacant
        // sibling. A complete outer object has never existed at this site.
        let owner = shape
            .drop_access
            .get(&place)
            .and_then(|access| access.construction_owner)
            .and_then(|local| shape.direct_local_slot(local));
        if owner.is_some_and(|slot| {
            shape
                .field_children(slot)
                .iter()
                .any(|child| must.contains(&MustFact::field_vacant(*child)))
        }) {
            return None;
        }
        drop_guard(shape, body, place, may, must)
    };
    let op = body.operation_at(point)?;
    let removed = match &op.kind {
        OperationKind::Move { source, .. } => protected_access(*source).filter(|guard| {
            let next = ProgramPoint::new(point.block, point.operation + 1);
            *guard == super::facts::DropGuard::Receiver
                || !body
                    .operation_at(next)
                    .is_some_and(|next| op.starts_replacement(next, &body.places))
        }),
        OperationKind::Drop { target, reason } if *reason != CleanupReason::AssignmentOverwrite => {
            protected_access(*target)
        }
        _ => None,
    };
    if let Some(guard) = removed {
        return Some(match guard {
            super::facts::DropGuard::Receiver => {
                "cannot move or destroy the active destructor receiver"
            }
            super::facts::DropGuard::Field => {
                "cannot move or destroy a field of a value with a destructor"
            }
        });
    }
    let destination = assignment_destination(&op.kind);
    (destination.and_then(protected_access) == Some(super::facts::DropGuard::Receiver))
        .then_some("cannot overwrite the active destructor receiver")
}

fn assignment_destination(kind: &OperationKind) -> Option<PlaceId> {
    match kind {
        OperationKind::Copy { destination, .. }
        | OperationKind::Move { destination, .. }
        | OperationKind::Construct { destination, .. }
        | OperationKind::Constant { destination, .. }
        | OperationKind::Borrow { destination, .. }
        | OperationKind::Unary { destination, .. }
        | OperationKind::Binary { destination, .. }
        | OperationKind::Convert { destination, .. } => Some(*destination),
        OperationKind::Drop {
            target,
            reason: CleanupReason::AssignmentOverwrite,
        } => Some(*target),
        _ => None,
    }
}

/// A strong update requires a definite field slot. A temporary borrow
/// can delegate a member or edit a nested array if every use preserves
/// the other members and the grant identifies its field.
fn unresolved_member_update(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    point: ProgramPoint,
    kind: &OperationKind,
) -> bool {
    let (id, borrow) = match *kind {
        OperationKind::Drop {
            target,
            reason: CleanupReason::ExplicitDrop,
        } => {
            // A drop removes even an independent field. A member grant
            // cannot restore the enclosing row's presence after that.
            return members::unresolved_reference_update(shape, body, may, must, target, true);
        }
        OperationKind::Borrow {
            source,
            mode: RefMode::Exclusive,
            destination,
        } => {
            if slot_for_place(shape, body, destination)
                .is_some_and(|s| shape.is_callable_environment_slot(s))
            {
                return false;
            }
            (source, Some(destination))
        }
        _ => match assignment_destination(kind) {
            Some(id) => (id, None),
            None => return false,
        },
    };
    let Some(place) = body.place(id) else {
        return false;
    };
    if place.is_direct() {
        return false;
    }
    let independent = shape.independent_place(id);
    // The original exclusive grant identifies a vacant field. Its repair
    // cannot overwrite another member's callback or completion handle.
    if borrow.is_none()
        && shape.member_kind(id) == MemberKind::Projected
        && member_moves::vacant(body, may, id)
    {
        return false;
    }
    if members::unresolved_reference_update(
        shape,
        body,
        may,
        must,
        id,
        borrow.is_none() && !independent,
    ) {
        return true;
    }
    // The loan can pin the entire outer array. Replacing a value with
    // no external dependencies cannot overwrite its sibling's callback.
    // The ordinary storage, vacancy and loan checks still apply.
    if independent {
        return false;
    }
    let only =
        |expected| borrow.is_some_and(|d| borrow_feeds_only(shape, body, point, d, expected));
    if let Some((position, path)) = shape.indexed_field_path(id, place) {
        return indexed_family(shape, body, may, must, place, position).is_some_and(
            |(array, _)| {
                shape.contains_element_summary(array, &path)
                    && !(borrow.is_some()
                        && members::can_delegate_field(shape, body, may, must, id, array))
            },
        ) && (!path.is_empty() || !only(GrantUse::DelegateMember))
            && !only(GrantUse::ArrayEdit);
    }
    if !matches!(place.projections.last(), Some(Projection::Dereference)) {
        return false;
    }
    let Ok((array, holder)) = resolve_place_path(shape, may, must, place) else {
        return false;
    };
    // An exclusive argument can name the whole array. A grant on one
    // member can name that same root while selecting a different type.
    if shape
        .array_type(array)
        .is_some_and(|ty| shape.place_value_type(id) == Some(ty))
        || !shape.contains_element_summary(array, &[])
    {
        return false;
    }
    let field = (place.projections == [Projection::Dereference]
        && holder.is_some_and(|h| members::member_grant(shape, h, array)))
        || members::can_delegate_field(shape, body, may, must, id, array);
    !(field && borrow.is_some())
}

/// Reading a field still evaluates its containing index. Only follow
/// structural fields across one index. A second index or a dereference
/// after the selection can refer to a different sequence.
fn reads_empty_member(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    source: PlaceId,
) -> bool {
    let Some(place) = body.place(source) else {
        return false;
    };
    let mut indexed = false;
    for (i, step) in place.projections.iter().enumerate() {
        match step {
            Projection::Dereference if i == 0 => {}
            Projection::Field(_) | Projection::TupleField(_) => {}
            Projection::Index(_) | Projection::IndexCursor(_) if !indexed => indexed = true,
            _ => return false,
        }
    }
    indexed
        && element_family_base(shape, body, may, must, source).is_some_and(|root| {
            shape.fixed_array_length(root) == Some(0) || must.contains(&MustFact::EmptyArray(root))
        })
}

fn apply_operation(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    kind: &OperationKind,
    base: &BaseState,
    implementation: Option<ImplementationId>,
) -> TransferResult<BaseState> {
    let BaseState::Reachable { may, must } = base else {
        return Ok(BaseState::Unreachable);
    };
    if unresolved_member_update(shape, body, may, must, point, kind) {
        return Err(FailureReason::new(
            Code::InvalidTransfer,
            "cannot update a callback or completion handle through an unresolved array element",
        )
        .with_check(Requirement::Transfer, CheckOutcome::Unsupported)
        .into());
    }
    // An empty array has no readable element. A cursor cannot enter the
    // body, and an explicit index aborts at the bounds check.
    if let OperationKind::Borrow { source, .. }
    | OperationKind::Move { source, .. }
    | OperationKind::Copy { source, .. }
    | OperationKind::CheckPlace(source) = *kind
    {
        if reads_empty_member(shape, body, may, must, source) {
            return Ok(BaseState::Unreachable);
        }
    }
    // A vacant component can still be covered by a live loan of its parent.
    // Check the owned path before overwrite cleanup can discard field facts.
    let owned_field = assignment_destination(kind).and_then(|id| {
        let path = body.place(id)?;
        if path.is_direct()
            || !path.projections.iter().all(|step| {
                matches!(
                    step,
                    Projection::Field(_)
                        | Projection::TupleField(_)
                        | Projection::VariantPayload(_, _)
                )
            })
        {
            return None;
        }
        shape.slot_for_place(id, path)
    });
    if owned_field
        .is_some_and(|field| access_conflicts_with_child_loan(shape, may, must, field, None, true))
    {
        return Err(Rejection::unproven(Requirement::NoConflictingLoan));
    }
    let destination = match *kind {
        OperationKind::Copy { destination, .. } | OperationKind::Move { destination, .. } => {
            Some(destination)
        }
        OperationKind::Drop { target, .. } => Some(target),
        _ => None,
    };
    let source = match *kind {
        OperationKind::Move { source, .. } => Some((source, RefMode::Exclusive)),
        OperationKind::Borrow { source, mode, .. } => Some((source, mode)),
        OperationKind::Copy { source, .. } => Some((source, RefMode::Shared)),
        _ => None,
    };
    for (place, mode) in destination
        .map(|place| (place, RefMode::Exclusive))
        .into_iter()
        .chain(source)
    {
        if let Some(reason) = descriptor_access_failure(shape, body, may, must, place, mode) {
            return Err(reason.into());
        }
    }
    let apply =
        |target| apply_operation_to_slot(shape, body, point, kind, base, implementation, target);
    if let Some((root, holder)) = member_moves::check_access(shape, body, kind, may)? {
        return apply(Some((root, Some(holder))));
    }
    if let OperationKind::Borrow { source, mode, .. } = *kind {
        if let Some(claim) = body
            .operation_at(point)
            .and_then(|op| op.assumption(crate::mir::AssumptionKind::Target))
        {
            let (target, holder) =
                assumptions::target(shape, body, may, must, source, mode, claim)?;
            return apply(Some((target, Some(holder))));
        }
    }
    // A shared reborrow must pin every possible lender. Check each
    // choice with the original grants and join their address requirements.
    if let OperationKind::Borrow {
        source,
        mode: RefMode::Shared,
        ..
    } = *kind
    {
        if let Some((holder, targets)) = shared_projection_targets(shape, body, may, must, source) {
            let mut joined = BaseState::Unreachable;
            for target in targets {
                joined = joined.join(&apply(Some((target, Some(holder))))?);
            }
            return Ok(joined);
        }
    }
    if let Some((holder, targets)) = destination
        .and_then(|id| scalar_dereference_targets(shape, body, may, must, id, RefMode::Exclusive))
    {
        if targets.len() == 1 {
            return apply(targets.first().map(|&target| (target, Some(holder))));
        }
        // A scalar has no resource cleanup. Check each possible old value,
        // but keep its presence until the immediately following write.
        // Joining separate temporary vacancies would lose every target's
        // presence even though the same grant selects both operations.
        let paired_write = match kind {
            OperationKind::Drop {
                target,
                reason: CleanupReason::AssignmentOverwrite,
            } => followed_by_write(
                *target,
                body.block(point.block)
                    .and_then(|block| block.operations.get(point.operation as usize + 1)),
            ),
            _ => false,
        };
        // Check each possible write with all loans intact. Only effects common
        // to every choice can become guarantees about the written storage.
        let mut joined = BaseState::Unreachable;
        for target in targets {
            if access_path_uses_shared_loan(shape, may, must, target, Some(holder)) {
                return Err(Rejection::violated(Requirement::WritePermission));
            }
            if matches!(
                kind,
                OperationKind::Drop {
                    reason: CleanupReason::ExplicitDrop,
                    ..
                }
            ) && !slot_initialized(shape, must, target)
            {
                return Err(Rejection::unavailable(must, target));
            }
            joined = joined.join(&apply(Some((target, Some(holder))))?);
        }
        return Ok(if paired_write { base.clone() } else { joined });
    }
    apply(match destination {
        Some(id) => checked_place_slot(shape, body, may, must, id)?,
        None => None,
    })
}

fn apply_operation_to_slot(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    kind: &OperationKind,
    base: &BaseState,
    implementation: Option<ImplementationId>,
    access_target: Option<(SlotId, Option<SlotId>)>,
) -> TransferResult<BaseState> {
    let write_target = if matches!(kind, OperationKind::Borrow { .. }) {
        None
    } else {
        access_target
    };
    let BaseState::Reachable { may, must } = base else {
        return Ok(BaseState::Unreachable);
    };
    let input_may = may;
    let input_must = must;
    let mut may = may.clone();
    let mut must = must.clone();

    if shape.guarded_moves.contains(&point) {
        if let OperationKind::Copy { source, .. } = kind {
            if let Some(element) = shape.element_place(*source) {
                if let Some(index) = element.index {
                    may.remove(&MayFact::family_member_moved(
                        element.base,
                        FamilyMemberKey::Constant(index),
                    ));
                    if let Some(field) = shape.element_child(element.base, index) {
                        install_field_full(&mut must, field);
                    }
                }
            }
        }
    }

    let ok = match kind {
        OperationKind::StorageLive(local) => storage_live(shape, body, *local, &mut must),
        OperationKind::StorageDead(local) => storage_dead(shape, *local, &mut may, &mut must),
        OperationKind::ProofStart { .. } | OperationKind::CheckPlace(_) => true,
        OperationKind::ProofAssert { condition, .. } => {
            operand_is_readable(shape, *condition, &must)
        }
        OperationKind::Constant { destination, .. } => {
            if let Some((roles, target)) = shape
                .borrow_roles(point)
                .and_then(|roles| roles.static_target.map(|target| (roles, target)))
            {
                let Some(holder) = slot_for_place(shape, body, *destination) else {
                    return Err(Rejection::Explain);
                };
                roles.grant_external(holder, target, &mut may, &mut must);
            }
            constant(shape, body, *destination, &mut must)
        }
        OperationKind::Copy {
            source,
            destination,
        } => {
            copy(
                shape,
                body,
                point,
                (*source, *destination),
                write_target,
                &mut may,
                &mut must,
            )?;
            true
        }
        OperationKind::Move {
            source,
            destination,
        } => {
            move_value(
                shape,
                body,
                point,
                (*source, *destination),
                write_target,
                &mut may,
                &mut must,
            )?;
            if indirect_value_place(shape, body, *source) {
                record_vacancy(
                    shape,
                    &mut may,
                    &must,
                    place_slot(shape, body, input_may, input_must, *source),
                );
            }
            if let Some((slot, Some(holder))) = write_target {
                if slot != holder
                    && access_conflicts_with_child_loan(shape, &may, &must, slot, None, false)
                {
                    // The incoming value is present. Its exclusive lender still controls access.
                    must.remove(&MustFact::can_read(slot));
                    must.remove(&MustFact::can_write(slot));
                }
            }
            true
        }
        OperationKind::Borrow {
            source,
            mode,
            destination,
        } => {
            borrow(
                shape,
                body,
                point,
                *source,
                *mode,
                *destination,
                access_target,
                &mut may,
                &mut must,
            )?;
            true
        }
        OperationKind::Construct {
            kind: aggregate,
            fields,
            destination,
        } => construct(
            shape,
            body,
            aggregate,
            fields,
            *destination,
            &mut may,
            &mut must,
            implementation,
        ),
        OperationKind::Unary {
            argument,
            destination,
            ..
        } => unary(shape, body, *argument, *destination, &mut must),
        OperationKind::Binary {
            left,
            right,
            destination,
            ..
        } => binary(shape, body, *left, *right, *destination, &mut must),
        OperationKind::Convert {
            argument,
            destination,
            ..
        } => convert(shape, body, *argument, *destination, &mut must),
        OperationKind::Store {
            destination,
            incoming,
        } => {
            store(shape, body, *destination, *incoming, &mut may, &mut must)?;
            true
        }
        OperationKind::Drop { target, reason } => {
            // An overwrite first cleans the old destination value. When the
            // destination is definitely vacant there is nothing to destroy:
            // the following store installs the replacement and re-establishes
            // presence. Explicit `drop` of vacant storage is still a double
            // drop and remains rejected below.
            if matches!(reason, CleanupReason::AssignmentOverwrite) {
                if let Some((target_slot, base)) = write_target {
                    // Declaration-time vacancy has no explicit `Vacant` fact
                    // and keeps the ordinary cleanup path. Only a value that
                    // was provably moved or dropped out of this slot is safe
                    // to overwrite without destroying anything.
                    let vacant = if shape.is_field_slot(target_slot) {
                        must.contains(&MustFact::field_vacant(target_slot))
                    } else {
                        must.contains(&MustFact::vacant(target_slot))
                    };
                    // A write through a base handle whose own storage is
                    // vacant is not an empty-slot write: the access path
                    // itself is dead. Let the ordinary drop path report it.
                    let has_dereference = body.place(*target).is_some_and(|place| {
                        place
                            .iter_projections()
                            .any(|projection| matches!(projection, Projection::Dereference))
                    });
                    let moved_handle = base.is_some_and(|base| {
                        may.iter().any(|fact| {
                            matches!(
                                fact,
                                MayFact::Initialization(slot, InitAlternative::Vacant)
                                    if *slot == base
                            )
                        })
                    });
                    let base_present = base.is_none_or(|base| {
                        base != target_slot || !has_dereference || !moved_handle
                    });
                    if vacant && base_present {
                        return Ok(BaseState::from_sets(may, must));
                    }
                }
            }
            if let Some(reason) =
                ordinary_reference_restoration_reason(shape, body, *target, &may, &must)
            {
                return Err(reason.into());
            }
            // An explicit `drop` of storage that is already definitely vacant
            // is a double drop. Declaration-time vacancy has no `Vacant` fact
            // and stays an allowed no-op; a moved/dropped value is definitely
            // vacant and must not be destroyed again.
            if matches!(reason, CleanupReason::ExplicitDrop) {
                if let Some((target_slot, _)) = write_target {
                    let vacant = if shape.is_field_slot(target_slot) {
                        must.contains(&MustFact::field_vacant(target_slot))
                    } else {
                        must.contains(&MustFact::vacant(target_slot))
                    };
                    // An absent payload does not imply a vacant carrier.
                    // Only explicit vacancy is a repeated drop. A declared
                    // but uninitialized local has no such fact.
                    let retained_box = owns_empty_box(shape, &must, target_slot)
                        && !selects_box_payload(shape, body, target_slot, *target);
                    // A closure can lose the exact member path when it
                    // returns through an erased signature. A later explicit
                    // drop still needs evidence that this field survived.
                    let consumed_capture = shape.field_base(target_slot).is_some_and(|owner| {
                        shape.is_env_field(owner)
                            && may
                                .contains(&MayFact::initialization(owner, InitAlternative::Vacant))
                            && !field_is_full(shape, &must, target_slot)
                    });
                    if consumed_capture && !retained_box {
                        return Err(FailureReason::new(
                            Code::ConsumedCapture,
                            "a previous call may have consumed this captured field",
                        )
                        .with_check(Requirement::Capture, CheckOutcome::Unproven)
                        .into());
                    }
                    if vacant && !retained_box {
                        return Err(Rejection::violated(Requirement::Initialized));
                    }
                    if possible_field_vacancy(shape, &may, target_slot) && !retained_box {
                        return Err(Rejection::unproven(Requirement::Initialized));
                    }
                }
            }
            // Both an explicit drop and an overwrite of *box leave
            // the handle in place for the next payload write.
            let payload = if matches!(
                reason,
                CleanupReason::ExplicitDrop | CleanupReason::AssignmentOverwrite
            ) {
                write_target
                    .filter(|(slot, holder)| {
                        holder.is_some() && selects_box_payload(shape, body, *slot, *target)
                    })
                    .map(|(slot, _)| slot)
            } else {
                None
            };
            drop_place(
                shape,
                body,
                (point, *target),
                write_target,
                *reason,
                &mut may,
                &mut must,
            )?;
            if let Some(slot) = payload {
                retain_empty_box(shape, &mut must, slot, *target);
                if input_must.contains(&MustFact::can_write(slot)) {
                    must.insert(MustFact::can_write(slot));
                }
            }
            if *reason == CleanupReason::ExplicitDrop {
                record_vacancy(shape, &mut may, &must, write_target);
            }
            true
        }
        OperationKind::Cleanup { .. } => unreachable!("cleanup runs in dependency order"),
    };

    if ok {
        if let OperationKind::Move {
            source,
            destination,
        }
        | OperationKind::Copy {
            source,
            destination,
        } = kind
        {
            restore_written_member(shape, body, point, *destination, &mut may, &mut must);
            if let Some((root, _)) = write_target {
                // A write through an element reference has no index in
                // its syntax. The resolved child still identifies it.
                if let Some((array, index)) = shape.element_slot_index(root) {
                    if must.contains(&MustFact::field_full(root))
                        && shape.field_value_type(root) == shape.place_value_type(*destination)
                    {
                        may.remove(&MayFact::family_member_moved(
                            array,
                            FamilyMemberKey::Constant(index),
                        ));
                    }
                }
                member_moves::restore(body, &mut may, root, *destination);
                if coarse_array_member(shape, body, *destination, root) {
                    let prefix = write_projection(shape, body, &may, *destination, root);
                    members::weaken_indexed_fields(
                        shape, body, *source, root, &prefix, input_must, &mut must,
                    );
                }
            }
        }
        if let OperationKind::Construct { destination, .. }
        | OperationKind::Borrow { destination, .. }
        | OperationKind::Move { destination, .. }
        | OperationKind::Copy { destination, .. } = kind
        {
            if let Some(contract) = shape.thread_places.get(destination) {
                if let Some((slot, _)) =
                    write_target.or_else(|| place_slot(shape, body, &may, &must, *destination))
                {
                    contract.introduce(slot, &mut may);
                }
            }
        }
        update_array_emptiness(
            shape,
            body,
            kind,
            write_target.map(|(slot, _)| slot),
            input_may,
            input_must,
            &mut must,
        );
        update_bool_value(
            shape,
            body,
            kind,
            base,
            write_target.map(|(slot, _)| slot),
            &mut must,
        );
        Ok(BaseState::from_sets(may, must))
    } else {
        Err(Rejection::Explain)
    }
}

/// Direct locals and statically selected fields can carry enum observations.
/// An index or a dereference need not denote the same value on the next use.
fn carrier_slot(shape: &ContextShape, body: &TypedBody, place: PlaceId) -> Option<SlotId> {
    let path = body.place(place)?;
    if path.is_direct() {
        return shape.slot_for_place(place, path);
    }
    if shape.nested_tags.is_empty()
        || !path.projections.iter().all(|p| {
            matches!(
                p,
                Projection::Field(_) | Projection::TupleField(_) | Projection::VariantPayload(_, _)
            )
        })
    {
        return None;
    }
    let slot = shape.slot_for_place(place, path)?;
    (shape.field_value_type(slot)? == shape.place_value_type(place)?).then_some(slot)
}

fn borrowed_carrier_path(place: &crate::mir::Place) -> bool {
    place.projections.contains(&Projection::Dereference)
        && place.projections.iter().all(|p| {
            matches!(
                p,
                Projection::Dereference
                    | Projection::Field(_)
                    | Projection::TupleField(_)
                    | Projection::VariantPayload(_, _)
            )
        })
}

fn direct_carrier_position(
    shape: &ContextShape,
    body: &TypedBody,
    place: PlaceId,
) -> Option<usize> {
    shape.variant_position_for_slot(carrier_slot(shape, body, place)?)
}

fn clear_tags(shape: &ContextShape, slot: SlotId, key: &mut PartitionKey) {
    if let Some(position) = shape.variant_position_for_slot(slot) {
        key.clear_tag(position);
    }
    if let Some(fields) = shape.nested_tags.get(&slot) {
        for &(_, position) in fields {
            key.clear_tag(position);
        }
    }
}

/// Invalidate current observations of every possibly writable referent.
/// This is the fallback when the operation does not expose a precise
/// destination (e.g. an indexed alias, a resume or a destructor).
pub(super) fn clear_aliased_tags(shape: &ContextShape, base: &BaseState, key: &mut PartitionKey) {
    for fact in base.may().into_iter().flatten() {
        if let MayFact::Targets(loan, slot) = fact {
            if shape.loan_mode(*loan) != Some(RefMode::Shared) {
                clear_tags(shape, *slot, key);
            }
        }
    }
}

pub(super) fn forget_aliased_tags(shape: &ContextShape, state: AbstractState) -> AbstractState {
    if shape.variant_position_count() == 0 {
        return state;
    }
    let mut result = AbstractState::new();
    for (mut key, base) in state.into_entries() {
        clear_aliased_tags(shape, &base, &mut key);
        result.insert_join(key, base);
    }
    result
}

fn clear_carrier_label(
    shape: &ContextShape,
    body: &TypedBody,
    place: PlaceId,
    mut key: PartitionKey,
) -> PartitionKey {
    if let Some(slot) = carrier_slot(shape, body, place) {
        clear_consumed_labels(shape, slot, &mut key);
    }
    key
}

/// Moving or destroying an owner consumes the observation of each nested
/// frame too. A write through an alias only invalidates the enum tags.
fn clear_consumed_labels(shape: &ContextShape, slot: SlotId, key: &mut PartitionKey) {
    if let Some(position) = shape.variant_position_for_slot(slot) {
        key.clear_label(position);
    }
    if let Some(fields) = shape.nested_tags.get(&slot) {
        for &(_, position) in fields {
            key.clear_label(position);
        }
    }
}

/// Copy observations by the same relative field paths as the payloads. An
/// untracked source erases previous tags, including those of inactive arms.
fn transfer_labels(
    shape: &ContextShape,
    source: Option<SlotId>,
    destination: Option<SlotId>,
    consume: bool,
    mut key: PartitionKey,
) -> PartitionKey {
    if source == destination {
        return key;
    }
    let label = |key: &PartitionKey, slot: Option<SlotId>| {
        slot.and_then(|s| shape.variant_position_for_slot(s))
            .map_or(ObservationLabel::Inactive, |i| key.label_at(i))
    };
    if let Some(dst) = destination {
        if let Some(position) = shape.variant_position_for_slot(dst) {
            key = key.with_label_at(position, label(&key, source));
        }
        if let Some(fields) = shape.nested_tags.get(&dst) {
            for &(field, position) in fields {
                let from = source.and_then(|src| {
                    shape.field_slot_relative(src, &shape.relative_field_steps(dst, field)?)
                });
                key = key.with_label_at(position, label(&key, from));
            }
        }
    }
    if let Some(src) = source.filter(|_| consume) {
        clear_consumed_labels(shape, src, &mut key);
    }
    key
}

/// A borrow of an element may name its whole array in the abstract
/// state. Recover the field path within the element when copying `*item`
/// or `(*item).field`, distinguishing them from a copy of the array itself.
fn borrowed_element_projection(
    shape: &ContextShape,
    body: &TypedBody,
    source: PlaceId,
    root: SlotId,
) -> Option<Vec<FieldStep>> {
    let item = *shape.field_children(root).first()?;
    if !shape.is_element_slot(item) {
        return None;
    }
    let steps = structural_steps_after_dereference(body.place(source)?)?;
    let field = shape.field_slot_relative(item, &steps)?;
    (shape.field_value_type(field)? == shape.place_value_type(source)?).then_some(steps)
}

/// A uniform literal retains its tag across reads and cursor moves. Other
/// fixed arrays can still narrow a copy using definite active payloads.
fn indexed_item_tags(
    shape: &ContextShape,
    body: &TypedBody,
    kind: &OperationKind,
    base: &BaseState,
    key: &PartitionKey,
) -> Option<(usize, BTreeSet<crate::ids::VariantId>)> {
    let (source, destination) = match *kind {
        OperationKind::Copy {
            source,
            destination,
        }
        | OperationKind::Move {
            source,
            destination,
        } => (source, destination),
        _ => return None,
    };
    let position = direct_carrier_position(shape, body, destination)?;
    let may = base.may()?;
    let must = base.must()?;
    let (root, index) = if let Some(element) = shape.element_place(source) {
        if !matches!(
            body.place(source)?.projections.last(),
            Some(Projection::Index(_) | Projection::IndexCursor(_))
        ) {
            return None;
        }
        (
            element_family_base(shape, body, may, must, source)?,
            element.index,
        )
    } else {
        let (root, _) = place_slot(shape, body, may, must, source)?;
        if !borrowed_element_projection(shape, body, source, root)?.is_empty() {
            return None;
        }
        (root, None)
    };
    if array_slot(shape, root) {
        if let Some(i) = shape.variant_position_for_slot(root) {
            if let ObservationLabel::Tag(tag) = key.label_at(i) {
                if shape.variant_labels(i) != shape.variant_labels(position) {
                    return None;
                }
                return Some((position, BTreeSet::from([tag])));
            }
        }
    }
    if !matches!(kind, OperationKind::Copy { .. }) {
        return None;
    }
    let length = shape.fixed_array_length(root)?;
    let children = shape.field_children(root);
    if children.len() as u64 != length {
        return None;
    }
    let selected = indexed_child(shape, body, may, must, root, source, index);
    let candidates = selected
        .as_ref()
        .map(std::slice::from_ref)
        .unwrap_or(children);
    let tags = candidates
        .iter()
        .map(|c| active_field_variant(shape, must, *c))
        .collect::<Option<_>>()?;
    Some((position, tags))
}

fn indexed_child(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    root: SlotId,
    source: PlaceId,
    index: Option<u64>,
) -> Option<SlotId> {
    let index = index?;
    let offset = indexed_place_view_offset(shape, body, may, must, source)?;
    shape.element_child(root, offset.checked_add(index)?)
}

/// Update the carrier labels carried by one operation's successor key.
///
/// The base environment state and the key are separate, but a carrier tag is
/// part of the whole-environment association. Applying this function for every
/// reached entry keeps every partition's tag current, so a later switch can
/// never recover a pre-mutation receiver snapshot.
fn key_after_intrinsic(
    shape: &ContextShape,
    body: &TypedBody,
    call: IntrinsicCall,
    arguments: &[CallArgument],
    destination: PlaceId,
    key: &PartitionKey,
) -> PartitionKey {
    let mut key = clear_carrier_label(shape, body, destination, shape.canonical_partition_key(key));
    if matches!(call, IntrinsicCall::Boxed | IntrinsicCall::Unbox) {
        // The box handle represents the whole payload, including its tag,
        // nested fields and any generator frame state.
        let source = arguments
            .first()
            .and_then(|a| a.operand.as_local())
            .and_then(|local| shape.direct_local_slot(local));
        return transfer_labels(
            shape,
            source,
            slot_for_place(shape, body, destination),
            true,
            key,
        );
    }
    // Intrinsics such as push consume their value arguments too. A tag on
    // a temporary passed into a container is no longer a caller observation.
    for argument in arguments {
        if argument.convention == crate::mir::ArgumentConvention::Value {
            if let Some(slot) = argument
                .operand
                .as_local()
                .and_then(|local| shape.direct_local_slot(local))
            {
                clear_consumed_labels(shape, slot, &mut key);
            }
        }
    }
    key
}

fn array_slot(shape: &ContextShape, slot: SlotId) -> bool {
    shape.is_owned_array_slot(slot) || shape.fixed_array_length(slot).is_some()
}

/// A partial move of an inline array removes the whole-value guarantee.
/// The binding still controls its remaining cells. A whole move also
/// removes read authority and cannot use this rule.
fn partial_inline_owner(shape: &ContextShape, must: &MustSet, slot: SlotId) -> bool {
    !shape.is_owned_array_slot(slot)
        && shape.fixed_array_length(slot).is_some()
        && !shape.is_field_slot(slot)
        && !must.contains(&MustFact::full(slot))
        && !must.contains(&MustFact::vacant(slot))
        && must.contains(&MustFact::can_read(slot))
}

fn coarse_array_member(
    shape: &ContextShape,
    body: &TypedBody,
    place: PlaceId,
    root: SlotId,
) -> bool {
    array_slot(shape, root)
        && shape.field_value_type(root) != shape.place_value_type(place)
        && body.place(place).is_some_and(|p| !p.is_direct())
}

fn key_after_operation(
    shape: &ContextShape,
    body: &TypedBody,
    kind: &OperationKind,
    key: &PartitionKey,
    base: &BaseState,
) -> PartitionKey {
    let mut key = shape.canonical_partition_key(key);
    // An exclusive borrow does not change a tag. Follow the grant at the
    // actual access instead, including writes through a record field.
    let slot = |place| {
        carrier_slot(shape, body, place).or_else(|| {
            let path = body.place(place)?;
            if shape.variant_position_count() == 0 || !borrowed_carrier_path(path) {
                return None;
            }
            let slots = possible_place_slots(shape, base.may()?, base.must()?, path)?;
            let target = slots.first().copied().filter(|_| slots.len() == 1)?;
            // A write through an element grant cannot set the tag of all
            // other members even when the grant targets the family root.
            if coarse_array_member(shape, body, place, target) {
                return None;
            }
            Some(target)
        })
    };
    let written = match kind {
        OperationKind::Drop { target, .. } => Some(*target),
        _ => assignment_destination(kind),
    };
    let indexed = match kind {
        OperationKind::Borrow {
            source,
            mode: RefMode::Exclusive,
            ..
        } => Some(*source),
        _ => written,
    };
    if let Some(path) = indexed.and_then(|id| body.place(id)) {
        if let Some(i) = path.projections.iter().position(|step| {
            matches!(
                step,
                Projection::Index(_) | Projection::IndexCursor(_) | Projection::Subslice { .. }
            )
        }) {
            if let BaseState::Reachable { may, must } = base {
                if let Some((array, _)) = indexed_family(shape, body, may, must, path, i) {
                    clear_tags(shape, array, &mut key);
                }
            }
        }
    }
    if let Some(id) = written.filter(|&id| {
        body.place(id)
            .is_some_and(|p| p.projections.contains(&Projection::Dereference))
    }) {
        if let Some(target) = slot(id) {
            clear_tags(shape, target, &mut key);
        } else {
            clear_aliased_tags(shape, base, &mut key);
        }
    }
    let local = |operand: &Operand| {
        operand
            .as_local()
            .and_then(|id| shape.direct_local_slot(id))
    };
    match kind {
        OperationKind::ProofStart { .. }
        | OperationKind::ProofAssert { .. }
        | OperationKind::StorageLive(_)
        | OperationKind::CheckPlace(_) => key,
        OperationKind::StorageDead(id) => {
            transfer_labels(shape, shape.direct_local_slot(*id), None, true, key)
        }
        OperationKind::Copy {
            source,
            destination,
        } => transfer_labels(shape, slot(*source), slot(*destination), false, key),
        OperationKind::Move {
            source,
            destination,
        } => {
            // A frame in a field or an array element has its own state position.
            // A coarse indexed place can resolve to its enclosing aggregate.
            let moved = |place| {
                slot(place).or_else(|| {
                    let (slot, _) = place_slot(shape, body, base.may()?, base.must()?, place)?;
                    (shape.frame_state_position(slot).is_some()
                        && shape.field_value_type(slot)? == shape.place_value_type(place)?)
                    .then_some(slot)
                })
            };
            transfer_labels(shape, moved(*source), moved(*destination), true, key)
        }
        OperationKind::Borrow { destination, .. } => {
            clear_carrier_label(shape, body, *destination, key)
        }
        OperationKind::Construct {
            kind,
            destination,
            fields,
        } => {
            let mut key = clear_carrier_label(shape, body, *destination, key);
            let dst = slot(*destination);
            let mut children = Vec::new();
            if let Some(root) = dst {
                if let AggregateKind::Variant(variant, _) = kind {
                    if let Some(i) = shape.variant_position_for_slot(root) {
                        key = key.with_label_at(i, ObservationLabel::Tag(*variant));
                    }
                    if shape.nested_tags.contains_key(&root) {
                        children = shape.variant_field_slots(root, *variant);
                    }
                } else if matches!(
                    kind,
                    AggregateKind::Array { .. } | AggregateKind::InlineArray { .. }
                ) {
                    if let Some(i) = shape.variant_position_for_slot(root) {
                        let mut tags = fields.iter().map(|operand| {
                            shape
                                .variant_position_for_slot(local(operand)?)
                                .map(|p| key.label_at(p))
                        });
                        if let Some(Some(tag @ ObservationLabel::Tag(_))) = tags.next() {
                            if tags.all(|v| v == Some(tag)) {
                                key = key.with_label_at(i, tag);
                            }
                        }
                    }
                    if shape.nested_tags.contains_key(&root) {
                        children = shape.field_children(root).to_vec();
                    }
                } else if shape.nested_tags.contains_key(&root) {
                    children = shape.field_children(root).to_vec();
                }
            }
            for (i, operand) in fields.iter().enumerate() {
                if let Some(source) = local(operand) {
                    if let Some(&child) = children.get(i) {
                        key = transfer_labels(shape, Some(source), Some(child), false, key);
                    }
                    // The aggregate now owns each operand. Its former temporary
                    // must not multiply loop partitions with a stale tag.
                    clear_consumed_labels(shape, source, &mut key);
                }
            }
            key
        }
        OperationKind::Store {
            destination,
            incoming,
        } => transfer_labels(
            shape,
            local(incoming),
            shape.direct_local_slot(*destination),
            true,
            key,
        ),
        OperationKind::Constant { destination, .. }
        | OperationKind::Unary { destination, .. }
        | OperationKind::Binary { destination, .. }
        | OperationKind::Convert { destination, .. } => {
            clear_carrier_label(shape, body, *destination, key)
        }
        OperationKind::Drop { target, .. } => clear_carrier_label(shape, body, *target, key),
        OperationKind::Cleanup { set, .. } => {
            let mut result = key;
            if let Some(data) = shape.cleanup_set(*set) {
                for root in &data.roots {
                    result = clear_carrier_label(shape, body, *root, result);
                }
            }
            result
        }
    }
}

fn storage_live(
    shape: &ContextShape,
    body: &TypedBody,
    local: LocalId,
    must: &mut MustSet,
) -> bool {
    if let Some(slot) = shape.direct_local_slot(local) {
        if shape.destructor_records.contains_key(&slot)
            && body
                .local(local)
                .is_some_and(|decl| decl.role == crate::mir::LocalRole::Binding)
        {
            for child in shape.field_children(slot) {
                install_field_vacant(must, *child);
            }
        }
        for storage in shape.footprint(slot) {
            must.insert(MustFact::valid_storage(*storage));
        }
    }
    true
}

fn storage_dead(
    shape: &ContextShape,
    local: LocalId,
    may: &mut MaySet,
    must: &mut MustSet,
) -> bool {
    let Some(slot) = shape.direct_local_slot(local) else {
        return true;
    };
    let footprint = subtree_footprint(shape, slot);
    // Storage death invalidates the address even when holder bookkeeping is
    // incomplete. A live address requirement is evidence of a possible
    // survivor on its own; requiring a recorded holder would silently forget
    // a constraint that the may-fact already states.
    if live_address_loan(may, &footprint).is_some() {
        return false;
    }
    // Storage death also ends any child loans still held by this slot. A loan
    // survives only through another live holder.
    if !release_holder_loans(shape, may, must, slot) {
        return false;
    }
    clear_field_tree(shape, may, must, slot);
    must.remove(&MustFact::full(slot));
    must.remove(&MustFact::vacant(slot));
    must.remove(&MustFact::can_read(slot));
    must.remove(&MustFact::can_write(slot));
    for storage in footprint {
        must.remove(&MustFact::valid_storage(storage));
    }
    true
}

fn constant(
    shape: &ContextShape,
    body: &TypedBody,
    destination: PlaceId,
    must: &mut MustSet,
) -> bool {
    let Some(destination) = slot_for_place(shape, body, destination) else {
        return false;
    };
    if slot_is_field(shape, must, destination) {
        install_field_full(must, destination);
        return true;
    }
    install_owned_value(must, destination);
    true
}

fn install_initialized_locals(shape: &ContextShape, must: &mut MustSet, locals: &[LocalId]) {
    for &local in locals {
        if let Some(slot) = shape.direct_local_slot(local) {
            install_owned_value(must, slot);
        }
    }
}

fn install_owned_value(must: &mut MustSet, slot: SlotId) {
    must.remove(&MustFact::vacant(slot));
    must.insert(MustFact::full(slot));
    must.insert(MustFact::owns(slot));
    must.insert(MustFact::can_read(slot));
}

/// Preparation resolves `env.*.i` to the capture's slot. Only projections
/// after that prefix access the value, exactly as for an ordinary local.
fn value_projections<'a>(
    shape: &ContextShape,
    id: PlaceId,
    place: &'a crate::mir::Place,
) -> &'a [Projection] {
    if shape.capture_field(id).is_some() {
        &place.projections[2..]
    } else {
        &place.projections
    }
}

fn indirect_value_place(shape: &ContextShape, body: &TypedBody, id: PlaceId) -> bool {
    body.place(id).is_some_and(|place| {
        value_projections(shape, id, place).iter().any(|step| {
            matches!(
                step,
                Projection::Index(_)
                    | Projection::IndexCursor(_)
                    | Projection::Subslice { .. }
                    | Projection::Dereference
            )
        })
    })
}

fn scalar_dereference(shape: &ContextShape, body: &TypedBody, id: PlaceId) -> bool {
    shape.scalar_projections.contains(&id)
        && body.places[id].projections.last() == Some(&Projection::Dereference)
}

/// Moving a record between indexed positions can join the lenders of a
/// stored reference. A scalar read must be valid for every such lender.
fn scalar_dereference_targets(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    place: PlaceId,
    access: RefMode,
) -> Option<(SlotId, BTreeSet<SlotId>)> {
    if !scalar_dereference(shape, body, place) {
        return None;
    }
    let path = body.place(place)?;
    let (base, start) = place_path_start(shape, path)?;
    let last = path.projections.len() - 1;
    let kind = dereference_kind(shape, path, last);
    let holder = if last == start {
        base
    } else {
        // Only the final grant can be ambiguous. An index, a missing
        // descriptor or a write still needs ordinary place resolution.
        if access != RefMode::Shared
            || kind != Dereference::Reference
            || !path.projections[start..last]
                .iter()
                .all(|p| *p == Projection::Dereference || structural_step(p).is_some())
        {
            return None;
        }
        let prefix = crate::mir::Place::new(path.base, path.projections[..last].to_vec());
        resolve_place_path_slot(shape, may, must, &prefix)?
    };
    let targets =
        dereference_targets(shape, may, must, holder, kind, |_, loans| loans.clone()).ok()?;
    Some((holder, targets))
}

/// A shared reborrow can retain the full set of shared lenders. An
/// exclusive source still needs a unique parent for a reborrow.
fn shared_projection_targets(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    source: PlaceId,
) -> Option<(SlotId, BTreeSet<SlotId>)> {
    let (holder, targets) = readable_projection_targets(shape, body, may, must, source)?;
    loans_held_by(may, holder)
        .iter()
        .all(|&loan| shape.loan_mode(loan) == Some(RefMode::Shared))
        .then_some((holder, targets))
}

/// Reading a scalar from a slice does not create a new grant. A shared
/// or exclusive descriptor can be used if every possible source is
/// readable and none of the sources contains a vacancy.
fn readable_projection_targets(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    source: PlaceId,
) -> Option<(SlotId, BTreeSet<SlotId>)> {
    let path = body.place(source)?;
    let sequence = shape.shared_scalar_projections.contains(&source)
        || shape.scalar_slice_selections.contains_key(&source);
    if !sequence
        && !(shape.scalar_projections.contains(&source)
            && path.projections == [Projection::Dereference]
            && dereference_kind(shape, path, 0) == Dereference::Reference)
    {
        return None;
    }
    let holder = shape.direct_local_slot(path.base)?;
    let targets = intrinsic_reference_targets(may, must, holder);
    if targets.len() < 2
        || !must.contains(&MustFact::full(holder))
        || !must.contains(&MustFact::can_read(holder))
        || loans_held_by(may, holder).iter().any(|&loan| {
            shape.loan_mode(loan).is_none()
                || !may.contains(&MayFact::live_loan(loan))
                || !may
                    .iter()
                    .any(|f| matches!(f, MayFact::Targets(l, _) if *l == loan))
        })
    {
        return None;
    }
    if sequence
        && !targets.iter().all(|&array| {
            (array_slot(shape, array) || shape.is_literal_target(array))
                && whole_aggregate_full(shape, must, array)
                && !subtree_has_hole(shape, must, may, array)
                && read_authorized(shape, may, must, array, Some(holder))
        })
    {
        return None;
    }
    Some((holder, targets))
}

/// Reading a scalar transfers no loans to the destination. A reference with
/// several possible targets can be read when every target is readable.
fn copy_aliased_scalar(
    shape: &ContextShape,
    body: &TypedBody,
    source: PlaceId,
    destination: PlaceId,
    may: &mut MaySet,
    must: &mut MustSet,
) -> Option<bool> {
    if !body.place(destination)?.is_direct() {
        return None;
    }
    if shape.shared_scalar_projections.contains(&source)
        || shape.scalar_slice_selections.contains_key(&source)
    {
        let (_, targets) = readable_projection_targets(shape, body, may, must, source)?;
        let output = slot_for_place(shape, body, destination)?;
        for array in targets {
            copy_family_value_facts(shape, may, array, output);
        }
        return Some(constant(shape, body, destination, must));
    }
    let (holder, targets) =
        scalar_dereference_targets(shape, body, may, must, source, RefMode::Shared)?;
    if targets.len() < 2 {
        return None;
    }
    let readable = targets.iter().all(|&target| {
        if slot_is_field(shape, must, target) {
            field_is_full(shape, must, target)
                && field_read_authorized(shape, may, must, target, Some(holder))
        } else {
            must.contains(&MustFact::full(target))
                && read_authorized(shape, may, must, target, Some(holder))
        }
    });
    Some(readable && constant(shape, body, destination, must))
}

fn copy(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    (source, destination): (PlaceId, PlaceId),
    destination_slot: Option<(SlotId, Option<SlotId>)>,
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    // Copyability is a property of the projected value, not of the coarse slot
    // that stores it. A field or pointee may be copyable even when its base
    // owner (an `Array<T>`, a box handle, or a generator frame) is not. Fall
    // back to the slot classification only when preparation could not resolve
    // the projected value type.
    let source_place = source;
    let destination_place = destination;
    let destination_write_through = indirect_value_place(shape, body, destination);
    let assumed = body
        .operation_at(point)
        .is_some_and(|op| !op.assumptions.is_empty());
    if !assumed {
        if let Some(copied) = copy_aliased_scalar(shape, body, source, destination, may, must) {
            return copied
                .then_some(())
                .ok_or_else(|| Rejection::unproven(Requirement::ReadPermission));
        }
    }
    let source_slot = checked_place_slot(shape, body, may, must, source)?;
    let (Some((source, source_base)), Some((destination, destination_base))) =
        (source_slot, destination_slot)
    else {
        return Err(Rejection::unproven(Requirement::LiveDescriptor));
    };

    // A join can hide a definite assignment under complementary guards.
    // Only direct, copy-only scalars qualify. The usual read and destination
    // permission checks still apply.
    if let Some(locals) = shape.scalar_facts().initialized.get(&point) {
        install_initialized_locals(shape, must, locals);
    }
    let source_is_field = slot_is_field(shape, must, source);
    // Reading through a dereference copies the pointee value, not the
    // reference that grants access. The access loan stays with the reference
    // holder; duplicating it onto the read temporary would keep the loan alive
    // after the reference is dropped (for example `let old = *x; drop x`).
    let source_reads_through_reference = body.place(source_place).is_some_and(|place| {
        place
            .iter_projections()
            .any(|projection| matches!(projection, Projection::Dereference))
    });
    let selected =
        member_moves::covers_read(
            shape,
            body,
            (may, must),
            source_place,
            (source, source_base),
        ) || assumptions::element(shape, body, (may, must), (point, source_place), source)?;
    let family = element_family_base(shape, body, may, must, source_place);
    let source_full = if source_is_field {
        field_is_full(shape, must, source)
    } else if shape.element_place(source_place).is_some() {
        // Reading one family member does not require the whole aggregate to be
        // fully initialized: the member-conflict check above already rejected
        // any access to a recorded hole. A bounded subslice view can read a
        // present element while an unrelated sibling is vacant.
        must.contains(&MustFact::full(source))
            || must.contains(&MustFact::owns(source))
            || must.contains(&MustFact::can_read(source))
    } else if shape.field_children(source).is_empty() {
        must.contains(&MustFact::full(source))
    } else {
        whole_aggregate_full(shape, must, source)
    };
    let source_read = if source_is_field {
        field_read_authorized(shape, may, must, source, source_base)
    } else {
        read_authorized(shape, may, must, source, source_base)
    };
    if !selected
        && shape.is_element_slot(source)
        && element_family_root(shape, source).is_some_and(|array| {
            may.contains(&MayFact::family_member_moved(
                array,
                FamilyMemberKey::Unknown,
            ))
        })
    {
        return Err(Rejection::unproven(Requirement::Initialized));
    }
    if !source_full && !selected {
        return Err(Rejection::unavailable(must, source));
    }
    if !source_read || assumed {
        let comparisons = assumptions::comparisons(
            shape,
            body,
            (may, must),
            (point, source_place),
            (source, source_base),
            regions::Access::Read,
        )?;
        if !source_read && comparisons.confirmed().is_none() {
            return Err(assumptions::separation_failure(
                shape,
                body,
                may,
                must,
                (point, source_place),
                diagnostics::Access::Read,
                &comparisons.missing,
            ));
        }
    }
    let copyable = shape
        .place_copyable(source_place)
        .or_else(|| shape.field_copyable(source))
        .or_else(|| {
            // Closure captures are projected through an untyped
            // `CallableEnvironment` handle. Preparation cannot recover the
            // declared capture field types from that handle, so retain the
            // prepared capture classification instead of falling back to the
            // non-copyable environment slot. The source checker has already
            // rejected implicit copies of non-copyable captures; a real
            // reference pointee still uses its resolved place metadata above,
            // so a non-copyable pointee is never blanket-allowed here.
            shape.capture_field(source_place).map(|_| true)
        })
        .or_else(|| shape.slot_copyable(source))
        .unwrap_or(false);
    if !copyable {
        return Err(Rejection::violated(Requirement::Copyable));
    }

    if source_base.is_some()
        && shape.is_row_member(source, source_place)
        && !shape.independent_place(source_place)
    {
        if shape.member_kind(source_place) != MemberKind::Projected
            || !body.places[destination_place].is_direct()
            || !matrix_reference_grants(shape, may, must, source, destination, false)
        {
            return Err(Rejection::missing_transfer());
        }
        install_reserved_slot(must, destination, false);
        install_result_fields(shape, destination, must);
        return Ok(());
    }

    // A scalar read through a member's stored reference uses the
    // family's access grant but carries none of its holders onward.
    if scalar_dereference(shape, body, source_place)
        && coarse_array_member(shape, body, source_place, source)
        && body.places[destination_place].is_direct()
    {
        return constant(shape, body, destination_place, must)
            .then_some(())
            .ok_or(Rejection::Explain);
    }

    let destination_is_field = slot_is_field(shape, must, destination);
    if destination_write_through {
        // Writing through an element or dereference place uses the held child
        // loan as its authority. The coarse target package must not be
        // rewritten, so a suspended view keeps blocking other access. A vacant
        // dereference target is restored to Full by the write itself.
        let authorized = if destination_is_field {
            field_write_authorized(shape, may, must, destination, destination_base)
        } else {
            write_authorized(shape, may, must, destination, destination_base)
        };
        if !authorized
            && !regions::permits(
                shape,
                body,
                (may, must),
                (point, destination_place),
                (destination, destination_base),
                RefMode::Exclusive,
            )
        {
            return Err(Rejection::unproven(Requirement::WritePermission));
        }
        if shape.is_row_member(destination, destination_place)
            && !shape.independent_place(destination_place)
        {
            return (shape.member_kind(destination_place) == MemberKind::Projected
                && body.places[source_place].is_direct()
                && matrix_reference_grants(shape, may, must, destination, source, true))
            .then_some(())
            .ok_or_else(Rejection::missing_transfer);
        }
        if destination_is_field {
            install_field_full(must, destination);
            if !shape.field_children(source).is_empty()
                || !shape.field_children(destination).is_empty()
            {
                copy_field_tree(shape, may, must, source, destination);
            }
            if source_is_field {
                inherit_parent_loan(shape, may, source, destination);
            }
            refresh_ancestors_full(shape, may, must, destination);
        } else if !must.contains(&MustFact::full(destination)) {
            must.remove(&MustFact::vacant(destination));
            must.insert(MustFact::full(destination));
            must.insert(MustFact::owns(destination));
            must.insert(MustFact::can_read(destination));
        }
        return Ok(());
    }

    // A copy replaces its destination, even when the previous iteration
    // moved the temporary into another aggregate. The source may have only
    // a whole-value guarantee, so copying its known fields alone would leave
    // vacant payloads from the previous value in the destination.
    if source != destination && !shape.field_children(destination).is_empty() {
        clear_field_tree(shape, may, must, destination);
    }
    if destination_is_field {
        install_field_full(must, destination);
    } else {
        install_owned_value(must, destination);
    }

    // Ordinary copies duplicate holder facts (shared references can have
    // several holders). Reserved generator yield loans are different: copying a
    // copyable yielded scalar into an arithmetic temporary must not create a
    // second long-lived holder of the suspended child loan.
    let yield_loans: BTreeSet<LoanRoleId> = shape
        .resume_loans()
        .values()
        .map(|roles| roles.loan)
        .collect();
    let self_loans = self_loans_held_by(may, source);
    // The copied value can be a reference inside an untyped capture field.
    // The destination's solved type describes the value after all projections.
    let copied_reference = matches!(
        shape.slot_convention(destination),
        Some(crate::analysis::shape::OwnershipConvention::Reference)
    );
    // Indexing a `split_at` half names an element inside the half, but the
    // coarse family base is the half holder itself. Copying a scalar element
    // must not duplicate the half's structural output loan onto the scalar:
    // that would keep the split view alive and block dropping/recombining it.
    let source_is_element = shape.element_place(source_place).is_some();
    let whole = selects_whole_slot(shape, body, source_place, source)
        && selects_whole_slot(shape, body, destination_place, destination);
    let facts: Vec<MayFact> = may.iter().copied().collect();
    for fact in facts {
        match fact {
            MayFact::Depends(holder, target) if holder == source => {
                may.insert(MayFact::depends(destination, target));
            }
            MayFact::ViewOffset(loan, holder, scope, offset)
                if holder == source && copied_reference =>
            {
                may.insert(MayFact::ViewOffset(loan, destination, scope, offset));
            }
            MayFact::HeldBy(loan, holder, summary)
                if holder == source
                    && (!source_reads_through_reference || copied_reference)
                    && !(source_is_element
                        && (shape.independent_place(destination_place)
                            || is_split_at_output_loan(shape, loan)))
                    && (copied_reference || !yield_loans.contains(&loan))
                    && !self_loans.contains(&loan) =>
            {
                may.insert(MayFact::HeldBy(
                    loan,
                    destination,
                    summary.filter(|_| whole),
                ));
            }
            MayFact::Cardinality(slot, class) if slot == source => {
                may.insert(MayFact::cardinality(destination, class));
            }
            MayFact::Initialization(slot, alternative) if slot == source => {
                may.insert(MayFact::initialization(destination, alternative));
            }
            MayFact::FieldInitialization(slot, alternative) if slot == source => {
                may.insert(MayFact::field_initialization(destination, alternative));
            }
            MayFact::CapturedField(slot, field, resource) if slot == source => {
                may.insert(MayFact::CapturedField(destination, field, resource));
            }
            MayFact::Outstanding(slot, obligation) if slot == source => {
                may.insert(MayFact::Outstanding(destination, obligation));
            }
            MayFact::Implementation(slot, implementation) if slot == source => {
                may.insert(MayFact::implementation(destination, implementation));
            }
            _ => {}
        }
    }
    if must.contains(&MustFact::FrameCompleted(source)) {
        must.insert(MustFact::FrameCompleted(destination));
    }
    // A copy of a callable environment must retain the environment's write
    // authority: every call forms an exclusive environment borrow. Copying a
    // closure binding therefore yields a copy that can itself be called.
    if !shape.env_field_slots(source).is_empty()
        && (must.contains(&MustFact::can_write(source))
            || must.contains(&MustFact::controls_package(source)))
    {
        must.insert(MustFact::can_write(destination));
    }
    let nested = family.is_none()
        && source_is_element
        && members::copy_nested_holders(
            shape,
            body,
            may,
            must,
            &body.places[source_place],
            destination,
        );
    // A slice descriptor can live in a field of a different record.
    // The resolved family selects the elements. The remaining projections
    // select the same field in every candidate, including erased members.
    let element = shape
        .element_place(source_place)
        .filter(|_| !nested && family.is_none_or(|array| source == array));
    let path = &body.places[source_place];
    let suffix = element
        .and_then(|_| inline_index(path))
        .and_then(|i| structural_steps(&path.projections[i + 1..]));
    let granted = !nested
        && element.is_none()
        && source_base.is_some()
        && !shape.reference_paths(source).is_empty()
        && coarse_array_member(shape, body, source_place, source);
    if !nested && !granted {
        if let Some(path) = shape.element_summaries(source).and_then(|_| {
            suffix
                .as_ref()
                .map(|steps| steps.iter().copied().map(MemberStep::Field).collect())
                .or_else(|| member_projection(shape, body, source_place))
        }) {
            copy_projected_member(shape, may, must, source, destination, &path);
        } else {
            transfer_env_fields(shape, source, destination, may, must, false);
        }
    }
    if let Some(element) = element {
        let selected = indexed_child(shape, body, may, must, source, source_place, element.index);
        let member = selected.unwrap_or(source);
        copy_family_value_facts(shape, may, member, destination);
        copy_family_env_fields(shape, may, must, member, destination);
        let candidates = match &selected {
            Some(item) => std::slice::from_ref(item),
            None => {
                let start =
                    indexed_place_view_offset(shape, body, may, must, source_place).unwrap_or(0);
                members::members_from(shape, source, start)
            }
        };
        copy_element_holders(
            shape,
            may,
            must,
            candidates,
            suffix.as_deref().unwrap_or_default(),
            destination,
        );
    } else if granted {
        members::copy_borrowed_member(shape, body, may, must, source_place, source, destination);
    } else if let Some(steps) = borrowed_element_projection(shape, body, source_place, source) {
        copy_element_holders(
            shape,
            may,
            must,
            shape.field_children(source),
            &steps,
            destination,
        );
    }
    if source_is_field {
        inherit_parent_loan(shape, may, source, destination);
    }
    if !shape.field_children(source).is_empty() || !shape.field_children(destination).is_empty() {
        copy_field_tree(shape, may, must, source, destination);
    }
    if destination_is_field {
        refresh_ancestors_full(shape, may, must, destination);
    }
    if shape.element_place(source_place).is_none()
        && !coarse_array_member(shape, body, source_place, source)
    {
        copy_family_move_facts(may, source, destination);
    }
    Ok(())
}

/// Whether another field extraction from the same aggregate follows `point`.
///
/// Coarse tuple/variant destructuring keeps the source holder until the last
/// field has moved so one coarse child loan can feed every reference field.
fn has_later_field_move(body: &TypedBody, point: ProgramPoint, source: PlaceId) -> bool {
    let Some(source_place) = body.place(source) else {
        return false;
    };
    let base = source_place.base;
    for (block_id, block) in body.iter_blocks() {
        for (index, operation) in block.operations.iter().enumerate() {
            let operation_point =
                ProgramPoint::new(block_id, u32::try_from(index).unwrap_or(u32::MAX));
            if operation_point <= point {
                continue;
            }
            let OperationKind::Move {
                source: later_source,
                ..
            } = &operation.kind
            else {
                continue;
            };
            if body
                .place(*later_source)
                .is_some_and(|place| place.base == base && !place.projections.is_empty())
            {
                return true;
            }
        }
    }
    false
}

fn move_value(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    (source, destination): (PlaceId, PlaceId),
    destination_slot: Option<(SlotId, Option<SlotId>)>,
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    let destination_write_through = indirect_value_place(shape, body, destination);
    let source_place_id = source;
    let destination_place_id = destination;
    let source_element = shape.element_place(source_place_id);
    let field_index = field_projection_index(body, source);
    let src_slot = checked_place_slot(shape, body, may, must, source)?
        .or_else(|| member_moves::source(shape, body, may, must, source));
    let (Some((source, source_base)), Some((destination, destination_base))) =
        (src_slot, destination_slot)
    else {
        return Err(Rejection::unproven(Requirement::LiveDescriptor));
    };
    let selected =
        assumptions::element(shape, body, (may, must), (point, source_place_id), source)?;
    // A prepared field place with its own slot is an independent storage role,
    // not a coarse component of the base aggregate. In that case the ordinary
    // whole-slot move applies; only base-slot fields use component extraction.
    let field_index = field_index.filter(|_| {
        body.place(source_place_id)
            .and_then(|place| shape.direct_local_slot(place.base))
            == Some(source)
    });
    // Moving out of a shared reference consumes the referent through an
    // access path that only permits reads. The same applies to an element
    // selected from a shared view.
    if access_path_uses_shared_loan(shape, may, must, source, source_base) {
        return Err(Rejection::violated(Requirement::WritePermission));
    }
    let comparisons = assumptions::comparisons(
        shape,
        body,
        (may, must),
        (point, source_place_id),
        (source, source_base),
        regions::Access::Take,
    )?;
    // A move through a loan consumes its referent. Validate that grant
    // before exempting the source's own address requirements below.
    if (source_base.is_some() || !comparisons.missing.is_empty())
        && comparisons.confirmed().is_none()
        && access_conflicts_with_child_loan(shape, may, must, source, source_base, true)
    {
        return Err(assumptions::separation_failure(
            shape,
            body,
            may,
            must,
            (point, source_place_id),
            diagnostics::Access::Move,
            &comparisons.missing,
        ));
    }
    let disjoint = comparisons.into_confirmed();
    // Coarse element-family extraction: one dynamic-index move must not vacate
    // the aggregate. The handle stays owned and only one possible family
    // member is consumed. A provably constant index whose array length is known
    // resolves to a child slot instead and uses the field move below.
    //
    // An indexed place whose prefix is a dereference (`(*r)[i]`) is prepared
    // with the reference holder as its element base, while `place_slot` below
    // resolves the dereference to the caller-owned target. The family that
    // records the hole belongs to that target, so move the element relative to
    // the resolved slot rather than vacating the whole target value.
    let source_through_dereference = body.place(source_place_id).is_some_and(|place| {
        place
            .iter_projections()
            .any(|projection| matches!(projection, Projection::Dereference))
    });
    // A field of an unexpanded element belongs to that member's storage.
    // Track the member as incomplete. A dereference after the index reaches
    // a different allocation and does not consume the indexed handle.
    let terminal_element = body
        .place(source_place_id)
        .and_then(|place| place.projections.last())
        .is_some_and(|projection| {
            matches!(
                projection,
                Projection::Index(_) | Projection::IndexCursor(_)
            )
        });
    let inline_member = body.place(source_place_id).and_then(inline_index).is_some();
    if source_element.is_some_and(|element| source == element.base && inline_member)
        || (source_through_dereference
            && terminal_element
            && (source_element.is_some() || array_slot(shape, source)))
    {
        let Some((index_local, is_cursor)) = place_element_index(body, source_place_id) else {
            return Err(Rejection::Explain);
        };
        let offset = indexed_place_view_offset(shape, body, may, must, source_place_id);
        let key = member_key(
            shape,
            body,
            &body.places[source_place_id],
            index_local,
            offset,
        );
        // The prepared element base is the reference holder for a dereferenced
        // place. Resolve the prefix before the terminal index so a hole in
        // `(*p).field[i]` is recorded on the array field, not on the struct.
        let resolved_base = element_family_base(shape, body, may, must, source_place_id);
        // Without a prepared slot for a nested array, its inner index says
        // nothing about the outer member. Keep the vacancy at family scope.
        let nested = body.place(source_place_id).is_some_and(|place| {
            place
                .projections
                .iter()
                .filter(|step| matches!(step, Projection::Index(_) | Projection::IndexCursor(_)))
                .count()
                > 1
        });
        let key = if nested && resolved_base.is_none() {
            FamilyMemberKey::Dynamic(index_local)
        } else {
            key
        };
        let family_base = resolved_base.unwrap_or(source);
        let selection = MemberSelection::new(
            shape,
            &body.places[source_place_id],
            key,
            index_local,
            is_cursor,
        );
        if !selected && selection.conflicts(shape, may, must, family_base) {
            return Err(Rejection::unproven(Requirement::Initialized));
        }
        return move_element(
            shape,
            may,
            must,
            family_base,
            source_base,
            &disjoint,
            destination,
            destination_base,
            destination_place_id,
            destination_write_through,
            selection,
        );
    }
    // A move through an element reference vacates the selected member.
    // The array or row group must keep its own grants until restoration.
    if let Some(holder) = source_base.filter(|_| {
        coarse_array_member(shape, body, source_place_id, source)
            || shape.is_row_member(source, source_place_id)
    }) {
        let Some(grant) =
            member_moves::vacancy_grant(shape, body, may, must, source_place_id, source, holder)
        else {
            return Err(Rejection::unproven(Requirement::Restoration));
        };
        if member_moves::selected(shape, body, source_place_id, holder) {
            if shape.member_kind(source_place_id) == MemberKind::Opaque
                || !body.places[destination_place_id].is_direct()
            {
                return Err(Rejection::missing_transfer());
            }
            if shape.member_kind(source_place_id) == MemberKind::Projected {
                let transferred = if shape.is_row_view_slot(source) {
                    matrix_reference_grants(shape, may, must, source, destination, false)
                } else {
                    member_moves::take_resources(
                        shape,
                        body,
                        may,
                        must,
                        source_place_id,
                        source,
                        destination,
                    )
                };
                if !transferred {
                    return Err(Rejection::missing_transfer());
                }
            }
            // The owner retains the other members.
            install_reserved_slot(must, destination, false);
            install_result_fields(shape, destination, must);
            may.insert(MayFact::family_member_moved(
                source,
                FamilyMemberKey::Borrowed(grant, body.id, source_place_id),
            ));
            return Ok(());
        }
        if shape.is_row_view_slot(source) {
            return Err(Rejection::missing_transfer());
        }
    }
    // A reference to an element can still name the record's coarse slot.
    // Moving the element cannot be modeled as a move of that whole record.
    if source_base.is_some()
        && unresolved_array_owner(shape, source)
        && shape.field_value_type(source) != shape.place_value_type(source_place_id)
    {
        return Err(Rejection::missing_transfer());
    }
    // A same-slot move preserves the storage and every fact about it. The
    // source is not read before the destination is identified, so it is a
    // no-op success even when the slot is not currently full.
    if source == destination {
        return Ok(());
    }

    let whole = selects_whole_slot(shape, body, source_place_id, source)
        && selects_whole_slot(shape, body, destination_place_id, destination);

    // A cell borrows the row view's slot even when the view is a field.
    // Only a move of the view itself replaces the field's domain loan.
    let row_member =
        destination_base.is_some() && shape.is_row_member(destination, destination_place_id);
    if slot_is_field(shape, must, source)
        || (!row_member && slot_is_field(shape, must, destination))
    {
        move_field_value(
            shape,
            body,
            point,
            source,
            source_base,
            selected,
            &disjoint,
            destination,
            destination_base,
            destination_place_id,
            whole,
            may,
            must,
        )?;
        if source_base.is_some() && selects_box_payload(shape, body, source, source_place_id) {
            retain_empty_box(shape, must, source, source_place_id);
        }
        if slot_is_field(shape, must, source) {
            move_parent_loan(
                shape,
                body,
                point,
                source_place_id,
                source,
                destination,
                may,
            );
        }
        return Ok(());
    }

    // The coarse schema represents a tuple/variant aggregate by one base slot.
    // Destructuring moves several fields out of the same base in sequence, so
    // treating each field move as a whole-slot move would vacate the base after
    // the first field. Keep the base slot present and distribute the aggregate's
    // held loans by field position. This is intentionally conservative: it is
    // coarse enough to accept tuple/struct payload binding, while the concrete
    // runtime remains authoritative about per-field vacancy.
    if let Some(field_index) = field_index {
        if !must.contains(&MustFact::full(source)) {
            return Err(Rejection::unavailable(must, source));
        }
        let held: Vec<LoanRoleId> = loans_held_by(may, source).into_iter().collect();
        if held.len() == 1 && !shape.is_split_at_result(source) {
            // A compound yielded value can carry one coarse child loan while
            // destructuring several reference fields. Copy the holder to each
            // selected field. Once the last field move from this aggregate has
            // executed, drop the aggregate's own holder so a temporary tuple
            // does not keep an external lender alive forever. A split result is
            // different: its two distinct child loans must each move to exactly
            // one field.
            inherit_grant(shape, may, source, destination, held[0]);
        } else if !held.is_empty() {
            let selected = held[field_index.min(held.len() - 1)];
            inherit_grant(shape, may, source, destination, selected);
            remove_loan_holder(may, selected, source);
        }
        if !shape.is_split_at_result(source) && !has_later_field_move(body, point, source_place_id)
        {
            // The last field has left the coarse aggregate. No remaining field
            // can consume the aggregate's holder copies, so release them rather
            // than leaving a stale external lender on the temporary.
            let remaining: Vec<LoanRoleId> = loans_held_by(may, source).into_iter().collect();
            for loan in remaining {
                remove_loan_holder(may, loan, source);
            }
        }
        install_owned_value(must, destination);
        if must.contains(&MustFact::can_write(source)) {
            must.insert(MustFact::can_write(destination));
        }
        propagate_domain_field(shape, may, must, source, destination);
        return Ok(());
    }

    let source_whole_full = if shape.field_children(source).is_empty() {
        must.contains(&MustFact::full(source))
    } else {
        whole_aggregate_full(shape, must, source)
    };
    if !source_whole_full {
        return Err(Rejection::unavailable(must, source));
    }
    if !(must.contains(&MustFact::owns(source))
        || must.contains(&MustFact::controls_package(source)))
    {
        return Err(Rejection::unproven(Requirement::Ownership));
    }

    // Writing one element requires write authority on the base slot. Without
    // per-element families, a direct index write cannot bypass a suspended
    // base access; an element reached through an exclusive reference may use
    // that loan as its access path. A dereference destination is the child
    // loan target and must keep that same restricted access.
    if destination_write_through
        && !write_authorized(shape, may, must, destination, destination_base)
        && !regions::permits(
            shape,
            body,
            (may, must),
            (point, destination_place_id),
            (destination, destination_base),
            RefMode::Exclusive,
        )
    {
        // Restoring a payload that was just moved out of the same controlled
        // owner handle is a genuine empty-slot write. The destination is
        // provably vacant, the base still carries write authority, and the
        // payload allocation is live, so no existing value is destroyed and
        // the write does not relocate the payload.
        let vacant_destination = !slot_initialized(shape, must, destination);
        let controlled_base = destination_base.is_some_and(|base| {
            !matches!(
                shape.slot_convention(base),
                Some(crate::analysis::shape::OwnershipConvention::Reference)
            ) && (must.contains(&MustFact::can_write(base))
                || must.contains(&MustFact::controls_package(base)))
        });
        // A box payload lives in the separately allocated payload cell and the
        // prepared schema models it on the handle slot. Restoring a moved-out
        // payload through the same box handle is only an empty-slot write when
        // that payload allocation is still live and no live loan still names
        // the destination subtree.
        let restored_box =
            shape.is_box_slot(destination) && destination_base == Some(destination) && {
                let members: BTreeSet<SlotId> =
                    subtree_slots(shape, destination).into_iter().collect();
                !may.live_loans()
                    .any(|loan| may.targets(loan).any(|slot| members.contains(&slot)))
            };
        let storage_live = shape
            .footprint(destination)
            .iter()
            .all(|storage| must.contains(&MustFact::valid_storage(*storage)));
        if !(vacant_destination && (controlled_base || restored_box) && storage_live) {
            return Err(Rejection::unproven(Requirement::WritePermission));
        }
    }

    let footprint = relocation_footprint(shape, source);
    let mut exempt = source_base
        .map(|base| loans_held_by(may, base))
        .unwrap_or_default();
    if source_base.is_some() {
        exempt.extend(loans_targeting(may, source));
    }
    include_parent_loans(may, &mut exempt);
    // A frame's reserved internal self-loan moves with the frame. Saved
    // self-borrows and yielded child loans are not relocatable and still pin
    // the payload.
    exempt.extend(movable_self_loans(shape, may, must, source));
    // Moving an owner handle relocates the handle cell, not the separately
    // allocated payload. A loan into array elements, a matrix view, or a box
    // payload stays valid and follows the handle; a loan on the handle cell
    // itself still blocks the move.
    let payload_loans = if source_base.is_none() {
        movable_payload_loans(shape, body, may, source)
    } else {
        BTreeSet::new()
    };
    retarget_payload_loans(shape, &payload_loans, may, source, destination);
    exempt.extend(payload_loans);
    if live_loan_needs_address_except(may, &footprint, &exempt) {
        return Err(Rejection::unproven(Requirement::AddressStable));
    }

    if row_member {
        if !shape.independent_place(destination_place_id)
            && (shape.member_kind(destination_place_id) != MemberKind::Projected
                || !body.places[source_place_id].is_direct()
                || !matrix_reference_grants(shape, may, must, destination, source, true))
        {
            return Err(Rejection::missing_transfer());
        }
        for slot in shape.value_slots(source) {
            consume_slot_facts(may, must, slot);
        }
        must.insert(MustFact::vacant(source));
        return Ok(());
    }

    let carried_write = must.contains(&MustFact::can_write(source))
        || must.contains(&MustFact::controls_package(source));
    // An assignment such as a[i] = Some(&x) may only have a family slot
    // for the destination. The payload's fields do not correspond to array
    // indices. Move their holders to the family just as push does.
    let erased_item = coarse_array_member(shape, body, destination_place_id, destination);
    if !erased_item
        && must.contains(&MustFact::vacant(destination))
        && !shape.field_children(destination).is_empty()
    {
        // A whole move leaves holes for the old fields. The new value may
        // have a different variant and no corresponding payload to install.
        clear_field_tree(shape, may, must, destination);
    }
    if erased_item {
        let path = write_projection(shape, body, may, destination_place_id, destination);
        members::weak_callback_update(shape, may, must, source, destination, &path);
        let pairs = shape.projected_summary_pairs(source, shape, destination, &path);
        transfer_erased_holders(shape, may, must, source, destination, pairs);
    }
    let facts: Vec<MayFact> = may.iter().copied().collect();
    for fact in facts {
        match fact {
            MayFact::Depends(source_slot, target) if source_slot == source => {
                may.remove(&fact);
                may.insert(MayFact::depends(destination, target));
            }
            MayFact::ViewOffset(loan, holder, scope, offset) if holder == source => {
                may.remove(&fact);
                may.insert(MayFact::ViewOffset(loan, destination, scope, offset));
            }
            MayFact::HeldBy(loan, holder, covered) if holder == source => {
                may.remove(&fact);
                may.insert(MayFact::HeldBy(
                    loan,
                    destination,
                    covered.filter(|_| whole),
                ));
            }
            MayFact::Cardinality(slot, class) if slot == source => {
                may.remove(&fact);
                may.insert(MayFact::cardinality(destination, class));
            }
            MayFact::Initialization(slot, alternative) if slot == source => {
                may.remove(&fact);
                may.insert(MayFact::initialization(destination, alternative));
            }
            MayFact::CapturedField(slot, field, resource) if slot == source => {
                may.remove(&fact);
                may.insert(MayFact::CapturedField(destination, field, resource));
            }
            MayFact::Outstanding(slot, obligation) if slot == source => {
                may.remove(&fact);
                may.insert(MayFact::Outstanding(destination, obligation));
            }
            MayFact::Implementation(slot, implementation) if slot == source => {
                may.remove(&fact);
                may.insert(MayFact::implementation(destination, implementation));
            }
            _ => {}
        }
    }
    transfer_family_move_facts(may, source, destination);
    transfer_aggregate_domain_facts(shape, must, source, destination);
    remove_domain_slot_facts(must, source);
    retarget_self_loans(
        may,
        source,
        destination,
        shape.footprint(source),
        shape.footprint(destination),
    );

    move_shared_origin(must, source, destination);
    let completed = must.remove(&MustFact::FrameCompleted(source));
    must.remove(&MustFact::full(source));
    must.remove(&MustFact::CaptureReady(source));
    must.remove(&MustFact::owns(source));
    must.remove(&MustFact::can_read(source));
    let writable = must.remove(&MustFact::can_write(source));
    must.insert(MustFact::vacant(source));
    // Remember that this whole binding was moved (as opposed to a pointee
    // being moved out through it). An overwrite through a dereference must not
    // treat a moved handle as an empty-slot restore.
    if source_base.is_none() {
        may.insert(MayFact::initialization(source, InitAlternative::Vacant));
    } else if selects_box_payload(shape, body, source, source_place_id) {
        // Only the payload left. The handle still owns the allocation.
        retain_empty_box(shape, must, source, source_place_id);
        if writable {
            must.insert(MustFact::can_write(source));
        }
    }

    must.remove(&MustFact::vacant(destination));
    must.insert(MustFact::full(destination));
    must.insert(MustFact::owns(destination));
    must.insert(MustFact::can_read(destination));
    if carried_write && !destination_write_through {
        must.insert(MustFact::can_write(destination));
    }
    if completed {
        must.insert(MustFact::FrameCompleted(destination));
    }
    transfer_env_fields(shape, source, destination, may, must, true);
    if !erased_item
        && (!shape.field_children(source).is_empty()
            || !shape.field_children(destination).is_empty())
    {
        if source_base.is_some() && shape.slot_footprint(source) == Some(&[]) {
            // A projected member has no storage roles of its own. Its grant
            // proves the whole value present. Open it on the owned destination.
            install_result_fields(shape, destination, must);
        } else {
            move_field_tree(shape, may, must, source, destination);
            install_present_field_storage(shape, must, destination);
        }
    }
    if source_base.is_none() && shape.slot_is_temporary(source) {
        forget_temporary_fields(shape, must, source);
    }
    Ok(())
}

/// After a whole temporary moves, only its root storage is live. A new
/// assignment installs field storage for the next value. Keep all loan
/// requirements, including any address that must remain valid.
pub(super) fn forget_temporary_fields(shape: &ContextShape, must: &mut MustSet, root: SlotId) {
    for field in shape.value_slots(root).skip(1) {
        forget_field_storage(shape, must, field);
    }
}

fn forget_field_storage(shape: &ContextShape, must: &mut MustSet, field: SlotId) {
    must.remove(&MustFact::field_vacant(field));
    for &role in shape.footprint(field) {
        must.remove(&MustFact::valid_storage(role));
    }
}

/// Nested callbacks release their own captures during the recursive transfer.
fn forget_capture_storage(shape: &ContextShape, must: &mut MustSet, capture: SlotId) {
    forget_field_storage(shape, must, capture);
    for field in shape.field_descendants(capture) {
        forget_field_storage(shape, must, field);
    }
}

/// Preserve a selected descriptor's coordinates together with its grant.
/// A missing start in an erased array is an unknown alternative at a join.
fn inherit_grant(
    shape: &ContextShape,
    may: &mut MaySet,
    parent: SlotId,
    destination: SlotId,
    loan: LoanRoleId,
) {
    may.insert(MayFact::held_by(loan, destination));
    if shape.slot_convention(destination) != Some(OwnershipConvention::Reference) {
        return;
    }
    let mut starts: Vec<_> = view_snapshots(may, loan, parent).collect();
    if starts.is_empty() && shape.is_owned_array_slot(parent) {
        if let Some(scope) = shape.view_scope {
            starts.push((scope, None));
        }
    }
    may.extend(
        starts
            .into_iter()
            .map(|(scope, start)| MayFact::ViewOffset(loan, destination, scope, start)),
    );
}

/// When a field value is extracted from a whole aggregate whose coarse
/// representation holds exactly one child loan, the destination inherits that
/// loan. The coarse aggregate may not have propagated the holder fact into the
/// field when the value crossed a generator resume boundary.
fn inherit_parent_loan(shape: &ContextShape, may: &mut MaySet, field: SlotId, destination: SlotId) {
    if !loans_held_by(may, field).is_empty() {
        return;
    }
    let Some(immediate_parent) = shape.field_parent(field) else {
        return;
    };
    let ordinal = shape
        .field_children(immediate_parent)
        .iter()
        .position(|child| *child == field)
        .unwrap_or(0);
    let mut holder = Some(immediate_parent);
    while let Some(parent) = holder {
        let held: Vec<LoanRoleId> = loans_held_by(may, parent).into_iter().collect();
        if held.is_empty() {
            holder = shape.field_parent(parent);
            continue;
        }
        // A family with erased indices can contain several lenders.
        // Loan order does not identify a particular element.
        if shape.is_owned_array_slot(parent)
            && shape.slot_convention(destination) == Some(OwnershipConvention::Reference)
        {
            for grant in held {
                inherit_grant(shape, may, parent, destination, grant);
            }
        } else if held.len() == 1 && !shape.is_split_at_result(parent) {
            inherit_grant(shape, may, parent, destination, held[0]);
        } else {
            let selected = held[ordinal.min(held.len() - 1)];
            inherit_grant(shape, may, parent, destination, selected);
            remove_loan_holder(may, selected, parent);
        }
        return;
    }
}

/// Move a coarse parent holder onto a prepared field destination.
///
/// Prepared tuple/variant fields are independent child slots, but their parent
/// may still carry a coarse child loan copied when the aggregate was produced.
/// The last extracted field takes the parent's remaining holder with it.
fn move_parent_loan(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    source_place: PlaceId,
    source: SlotId,
    destination: SlotId,
    may: &mut MaySet,
) {
    let destination_holds = !loans_held_by(may, destination).is_empty();
    let Some(immediate_parent) = shape.field_parent(source) else {
        return;
    };
    if shape.is_split_at_result(immediate_parent) {
        return;
    }
    let ordinal = shape
        .field_children(immediate_parent)
        .iter()
        .position(|child| *child == source)
        .unwrap_or(0);
    let mut holder = Some(immediate_parent);
    while let Some(parent) = holder {
        let held: Vec<LoanRoleId> = loans_held_by(may, parent).into_iter().collect();
        if held.is_empty() {
            holder = shape.field_parent(parent);
            continue;
        }
        if shape.field_children(parent).len() == 1
            && shape.slot_convention(source)
                == Some(crate::analysis::shape::OwnershipConvention::Reference)
        {
            for loan in held {
                inherit_grant(shape, may, parent, destination, loan);
                remove_loan_holder(may, loan, parent);
            }
        } else if held.len() == 1 && !shape.is_split_at_result(parent) {
            if !destination_holds {
                inherit_grant(shape, may, parent, destination, held[0]);
            }
            if !has_later_field_move(body, point, source_place) {
                remove_loan_holder(may, held[0], parent);
            }
        } else {
            let selected = held[ordinal.min(held.len() - 1)];
            if !destination_holds {
                inherit_grant(shape, may, parent, destination, selected);
            }
            remove_loan_holder(may, selected, parent);
        }
        return;
    }
}

/// The array slot whose element family contains `slot`, when it is an element
/// child or a field nested below one.
fn element_family_root(shape: &ContextShape, slot: SlotId) -> Option<SlotId> {
    let mut current = slot;
    loop {
        if shape.is_element_slot(current) {
            return shape.field_parent(current);
        }
        let parent = shape.field_parent(current)?;
        current = parent;
    }
}

fn operation_destination_local(
    body: &TypedBody,
    operation: &crate::mir::Operation,
) -> Option<LocalId> {
    let destination = match &operation.kind {
        crate::mir::OperationKind::Copy { destination, .. }
        | crate::mir::OperationKind::Move { destination, .. }
        | crate::mir::OperationKind::Constant { destination, .. }
        | crate::mir::OperationKind::Binary { destination, .. }
        | crate::mir::OperationKind::Unary { destination, .. }
        | crate::mir::OperationKind::Convert { destination, .. }
        | crate::mir::OperationKind::Construct { destination, .. }
        | crate::mir::OperationKind::Borrow { destination, .. } => *destination,
        crate::mir::OperationKind::Store { destination, .. } => {
            return Some(*destination);
        }
        _ => return None,
    };
    body.place(destination).map(|place| place.base)
}

/// Whether a slot is `ancestor` or one of its field descendants.
fn slot_is_within(shape: &ContextShape, slot: SlotId, ancestor: SlotId) -> bool {
    let mut current = Some(slot);
    while let Some(candidate) = current {
        if candidate == ancestor {
            return true;
        }
        current = shape.field_parent(candidate);
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn move_field_value(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    source: SlotId,
    source_base: Option<SlotId>,
    selected: bool,
    disjoint: &BTreeSet<LoanRoleId>,
    destination: SlotId,
    destination_base: Option<SlotId>,
    destination_place: PlaceId,
    whole: bool,
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    if source == destination {
        return Ok(());
    }
    // Moving a field relocates its inline storage just like a whole-value move.
    // A live loan into the field or any containing aggregate pins that address
    // until it ends. The source's own held loans move with the value, and a
    // borrowed access path (a reborrow through a reference) is not external.
    let footprint = relocation_footprint(shape, source);
    let mut grants = source_base
        .map(|base| loans_held_by(may, base))
        .unwrap_or_default();
    include_parent_loans(may, &mut grants);
    grants.extend(disjoint);
    let mut ancestor = shape.field_parent(source);
    while let Some(parent) = ancestor {
        if !loans_targeting(may, parent).is_subset(&grants) {
            return Err(Rejection::unproven(Requirement::NoConflictingLoan));
        }
        ancestor = shape.field_parent(parent);
    }
    let mut exempt = source_base
        .map(|base| loans_held_by(may, base))
        .unwrap_or_default();
    if source_base.is_some() {
        exempt.extend(loans_targeting(may, source));
    }
    include_parent_loans(may, &mut exempt);
    exempt.extend(disjoint);
    exempt.extend(movable_self_loans(shape, may, must, source));
    let mut payload_loans = movable_payload_loans(shape, body, may, source);
    // A loan granting access to the source cell stays at that cell after
    // extraction. Only loans into storage owned by the value follow it.
    payload_loans.retain(|loan| !grants.contains(loan));
    if !loans_targeting(may, source)
        .iter()
        .all(|loan| grants.contains(loan) || exempt.contains(loan) || payload_loans.contains(loan))
    {
        return Err(Rejection::unproven(Requirement::NoConflictingLoan));
    }
    exempt.extend(&payload_loans);
    if live_loan_needs_address_except(may, &footprint, &exempt) {
        return Err(Rejection::unproven(Requirement::AddressStable));
    }
    if shape.is_element_slot(destination)
        && !field_write_authorized(shape, may, must, destination, destination_base)
        && !regions::permits(
            shape,
            body,
            (may, must),
            (point, destination_place),
            (destination, destination_base),
            RefMode::Exclusive,
        )
    {
        return Err(Rejection::unproven(Requirement::WritePermission));
    }
    let source_is_field = slot_is_field(shape, must, source);
    let destination_is_field = slot_is_field(shape, must, destination);

    let source_full = if source_is_field {
        if shape.field_children(source).is_empty() {
            field_is_full(shape, must, source)
        } else {
            field_aggregate_full(shape, must, source)
        }
    } else if shape.field_children(source).is_empty() {
        must.contains(&MustFact::full(source))
    } else {
        whole_aggregate_full(shape, must, source)
    };
    let one_shot_guard = source_is_field
        && !source_full
        && !must.contains(&MustFact::field_vacant(source))
        && shape.guarded_moves.contains(&point);
    if !source_full && !selected && !one_shot_guard {
        return Err(Rejection::unavailable(must, source));
    }
    if source_is_field {
        // The one-shot loop guard proves the guarded branch executes at most
        // once, so the joined header state may show the field vacant on the
        // backedge while the unique execution still observes the definite
        // pre-loop initialization.
        // A direct extraction needs ownership of the containing value.
        // The relocation checks above already cover all inline addresses.
        // Reading the entire payload would also test the loans it carries.
        let owned = source_base.is_none()
            && shape.field_base(source).is_some_and(|base| {
                must.contains(&MustFact::owns(base))
                    || must.contains(&MustFact::controls_package(base))
            });
        if !one_shot_guard
            && !owned
            && !field_read_authorized(shape, may, must, source, source_base)
        {
            return Err(Rejection::unproven(Requirement::ReadPermission));
        }
    } else if !(must.contains(&MustFact::owns(source))
        || must.contains(&MustFact::controls_package(source)))
    {
        return Err(Rejection::unproven(Requirement::Ownership));
    }
    let destination_write_through = indirect_value_place(shape, body, destination_place);
    if destination_write_through
        && !shape.is_element_slot(destination)
        && !(if destination_is_field {
            field_write_authorized(shape, may, must, destination, destination_base)
        } else {
            write_authorized(shape, may, must, destination, destination_base)
        })
        && !regions::permits(
            shape,
            body,
            (may, must),
            (point, destination_place),
            (destination, destination_base),
            RefMode::Exclusive,
        )
    {
        return Err(Rejection::unproven(Requirement::WritePermission));
    }

    // A reborrow of a slice can resolve to an array field of a caller.
    // Replacing one element does not drop or reinitialize that field.
    if coarse_array_member(shape, body, destination_place, destination) {
        if subtree_has_hole(shape, must, may, source) {
            return Err(Rejection::unproven(Requirement::Initialized));
        }
        retarget_payload_loans(shape, &payload_loans, may, source, destination);
        let path = write_projection(shape, body, may, destination_place, destination);
        install_array_member(shape, may, must, source, destination, None, &path);
        if source_is_field {
            install_field_vacant(must, source);
            mark_ancestors_partial(shape, may, must, source);
        } else {
            must.insert(MustFact::vacant(source));
        }
        return Ok(());
    }

    // Remember whole-aggregate guarantees that an overwrite cleanup may
    // temporarily remove, so the immediately following store restores them.
    let mut destination_full_ancestors = Vec::new();
    if destination_is_field {
        let mut ancestor = shape.field_parent(destination);
        while let Some(slot) = ancestor {
            if must.contains(&MustFact::full(slot)) {
                destination_full_ancestors.push(slot);
            }
            ancestor = shape.field_parent(slot);
        }
    }

    // Clean an overwritten destination field first. A whole destination local
    // is left to its own initialized value; only stale field facts are cleared.
    if destination_is_field {
        let destination_exempt = destination_base
            .map(|base| loans_held_by(may, base))
            .unwrap_or_default();
        if must.contains(&MustFact::field_full(destination)) {
            drop_field_slot(shape, destination, &destination_exempt, true, may, must)?;
        }
        clear_field_tree(shape, may, must, destination);
        must.remove(&MustFact::vacant(destination));
    } else if !shape.field_children(destination).is_empty() {
        clear_field_tree(shape, may, must, destination);
    }

    retarget_payload_loans(shape, &payload_loans, may, source, destination);
    let carried_write = must.contains(&MustFact::can_write(source))
        || must.contains(&MustFact::controls_package(source))
        || (source_is_field
            && shape.field_base(source).is_some_and(|base| {
                must.contains(&MustFact::can_write(base))
                    || must.contains(&MustFact::controls_package(base))
            }));
    let carried_completed = if source_is_field {
        false
    } else {
        must.remove(&MustFact::FrameCompleted(source))
    };
    if source_is_field {
        inherit_parent_loan(shape, may, source, destination);
        propagate_domain_field(shape, may, must, source, destination);
        if let Some(base) = shape.field_base(source) {
            propagate_domain_field(shape, may, must, base, destination);
        }
    }
    move_shared_origin(must, source, destination);
    move_holder_facts(may, source, destination, |s| s.filter(|_| whole));
    transfer_family_move_facts(may, source, destination);
    let cardinalities: Vec<MayFact> = may
        .iter()
        .copied()
        .filter(|fact| matches!(fact, MayFact::Cardinality(slot, _) if *slot == source))
        .collect();
    for fact in cardinalities {
        may.remove(&fact);
        if let MayFact::Cardinality(_, class) = fact {
            may.insert(MayFact::cardinality(destination, class));
        }
    }
    transfer_env_fields(shape, source, destination, may, must, true);
    transfer_aggregate_domain_facts(shape, must, source, destination);
    remove_domain_slot_facts(must, source);
    retarget_self_loans(
        may,
        source,
        destination,
        shape.footprint(source),
        shape.footprint(destination),
    );
    pin_moved_yielded_owner(shape, may, destination);

    if source_is_field {
        // Presence can come from the enclosing value. The move still
        // consumes this field even if it had no individual presence fact.
        install_field_vacant(must, source);
        move_field_tree(shape, may, must, source, destination);
        mark_ancestors_partial(shape, may, must, source);
    } else {
        if !shape.field_children(source).is_empty() {
            move_field_tree(shape, may, must, source, destination);
        }
        must.remove(&MustFact::full(source));
        must.remove(&MustFact::owns(source));
        must.remove(&MustFact::controls_package(source));
        must.remove(&MustFact::can_read(source));
        must.remove(&MustFact::can_write(source));
        must.insert(MustFact::vacant(source));
    }

    if destination_is_field {
        install_field_full(must, destination);
        install_field_storage(shape, must, destination);
        if carried_write {
            must.insert(MustFact::can_write(destination));
        }
        refresh_ancestors_full(shape, may, must, destination);
        for slot in destination_full_ancestors.iter().copied() {
            must.remove(&MustFact::vacant(slot));
            must.insert(MustFact::full(slot));
            may.retain(|fact| {
                !matches!(
                    fact,
                    MayFact::Initialization(candidate, InitAlternative::Vacant)
                        if *candidate == slot
                )
            });
        }
    } else {
        install_owned_value(must, destination);
        if carried_write && !destination_write_through {
            must.insert(MustFact::can_write(destination));
        }
        if carried_completed {
            must.insert(MustFact::FrameCompleted(destination));
        }
        if !shape.field_children(destination).is_empty() {
            install_present_field_storage(shape, must, destination);
        }
    }
    Ok(())
}

/// The last index that selects the value or an inline field of it.
/// A later dereference selects a different allocation.
fn inline_index(place: &crate::mir::Place) -> Option<usize> {
    let position = place.projections.iter().rposition(|step| {
        !matches!(
            step,
            Projection::Field(_) | Projection::TupleField(_) | Projection::VariantPayload(_, _)
        )
    })?;
    matches!(
        place.projections[position],
        Projection::Index(_) | Projection::IndexCursor(_)
    )
    .then_some(position)
}

/// Resolve each index in its own sequence. In `rows[0].items[1]` a
/// subslice offset on `rows` applies only to the first index.
fn project_at(
    shape: &ContextShape,
    may: &MaySet,
    place: &crate::mir::Place,
    parent: SlotId,
    holder: Option<SlotId>,
    i: usize,
) -> Option<SlotId> {
    let step = &place.projections[i];
    let (Projection::Index(index) | Projection::IndexCursor(index)) = step else {
        return project_component(shape, parent, step);
    };
    let offset = if through_view(shape, place, i) {
        shape.view_offset(holder?, may)?
    } else {
        0
    };
    let index = offset.checked_add(shape.constant_local(*index)?)?;
    shape.element_child(parent, index)
}

/// Resolve only a structural suffix after a known index. The element
/// itself keeps its family identity for whole-element moves and drops.
fn indexed_field_slot(
    shape: &ContextShape,
    may: &MaySet,
    place: &crate::mir::Place,
    array: SlotId,
    holder: Option<SlotId>,
) -> Option<SlotId> {
    let i = inline_index(place)?;
    let fields = &place.projections[i + 1..];
    if fields.is_empty() {
        return None;
    }
    let item = project_at(shape, may, place, array, holder, i)?;
    fields
        .iter()
        .try_fold(item, |slot, step| project_component(shape, slot, step))
}

/// The terminal index projection of a place and whether it is a loop cursor.
fn place_element_index(body: &TypedBody, place: PlaceId) -> Option<(LocalId, bool)> {
    let place = body.place(place)?;
    place
        .projections
        .iter()
        .rev()
        .find_map(|projection| match projection {
            Projection::Index(local) => Some((*local, false)),
            Projection::IndexCursor(local) => Some((*local, true)),
            _ => None,
        })
}

/// Use absolute coordinates whenever possible. An immutable parameter
/// supplies a stable origin even when another input views the same buffer.
fn member_key(
    shape: &ContextShape,
    body: &TypedBody,
    path: &crate::mir::Place,
    local: LocalId,
    offset: Option<u64>,
) -> FamilyMemberKey {
    let index = shape.constant_local(local);
    if let (None, Some(index), [Projection::Dereference, Projection::Index(_), ..]) =
        (offset, index, path.projections.as_slice())
    {
        if body.local(path.base).is_some_and(|decl| {
            decl.role == crate::mir::LocalRole::Parameter
                && decl.binding_mutability == crate::mir::BindingMutability::Immutable
        }) {
            if let Some(view) = shape.direct_local_slot(path.base) {
                return FamilyMemberKey::Relative(view, index);
            }
        }
    }
    FamilyMemberKey::from_index(index, local).shifted(offset)
}

/// Equal relative indices in different views identify distinct cells only
/// when the caller proved that the views are disjoint.
fn family_keys_distinct(
    shape: &ContextShape,
    must: &MustSet,
    left: FamilyMemberKey,
    right: FamilyMemberKey,
) -> bool {
    match (left, right) {
        (FamilyMemberKey::Constant(a), FamilyMemberKey::Constant(b)) => a != b,
        (FamilyMemberKey::Dynamic(index), FamilyMemberKey::Constant(position)) => shape
            .scalar_facts()
            .excluded_positions
            .contains(&(index, position)),
        (FamilyMemberKey::Relative(x, a), FamilyMemberKey::Relative(y, b)) => {
            if x == y {
                a != b
            } else {
                must.contains(&MustFact::separate(x, y))
            }
        }
        _ => false,
    }
}

/// Identify the first vacancy that can overlap this selection.
fn family_move_conflict(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    base: SlotId,
    key: FamilyMemberKey,
    cursor: LocalId,
    is_cursor: bool,
) -> Option<FamilyMemberKey> {
    may.iter().find_map(|fact| match *fact {
        MayFact::FamilyMemberMoved(slot, recorded) if slot == base => {
            let distinct = match recorded {
                FamilyMemberKey::Dynamic(previous) => shape
                    .scalar_facts()
                    .distinct_members
                    .contains(&(previous, cursor)),
                _ => family_keys_distinct(shape, must, key, recorded),
            };
            (is_cursor || !distinct).then_some(recorded)
        }
        MayFact::CursorMemberMoved(slot, recorded) if slot == base => {
            (!is_cursor || recorded != cursor).then_some(FamilyMemberKey::Unknown)
        }
        _ => None,
    })
}

/// Move family-move history from one whole aggregate slot to another.
fn transfer_family_move_facts(may: &mut MaySet, source: SlotId, destination: SlotId) {
    if source == destination {
        return;
    }
    let facts: Vec<MayFact> = may.iter().copied().collect();
    for fact in facts {
        match fact {
            MayFact::FamilyMemberMoved(slot, key) if slot == source => {
                may.remove(&fact);
                may.insert(MayFact::family_member_moved(destination, key));
            }
            MayFact::CursorMemberMoved(slot, cursor) if slot == source => {
                may.remove(&fact);
                may.insert(MayFact::cursor_member_moved(destination, cursor));
            }
            _ => {}
        }
    }
}

/// Duplicate family-move history onto a copied whole aggregate slot.
fn copy_family_move_facts(may: &mut MaySet, source: SlotId, destination: SlotId) {
    if source == destination {
        return;
    }
    let facts: Vec<MayFact> = may.iter().copied().collect();
    for fact in facts {
        match fact {
            MayFact::FamilyMemberMoved(slot, key) if slot == source => {
                may.insert(MayFact::family_member_moved(destination, key));
            }
            MayFact::CursorMemberMoved(slot, cursor) if slot == source => {
                may.insert(MayFact::cursor_member_moved(destination, cursor));
            }
            _ => {}
        }
    }
}

/// Retarget live payload loans from a moved owner onto its destination.
///
/// The heap allocation is unchanged by a handle move, so both the loan target
/// slot and its address requirement follow the handle's new storage identity.
fn retarget_payload_loans(
    shape: &ContextShape,
    loans: &BTreeSet<LoanRoleId>,
    may: &mut MaySet,
    source: SlotId,
    destination: SlotId,
) {
    for loan in loans {
        let targets: Vec<SlotId> = may
            .iter()
            .filter_map(|fact| match fact {
                MayFact::Targets(candidate, target) if *candidate == *loan => Some(*target),
                _ => None,
            })
            .collect();
        for target in targets {
            if target != source && !slot_is_in_subtree(shape, target, source) {
                continue;
            }
            // A generator frame payload keeps its inline body cells when the
            // owning Box handle moves. Do not retarget those cells onto the
            // handle's new storage identity.
            if shape
                .frame_value_owner(target)
                .is_some_and(|schema| schema.child_slots.contains(&target))
            {
                continue;
            }
            let mapped = shape
                .relative_field_steps(source, target)
                .and_then(|steps| shape.field_slot_relative(destination, &steps))
                .unwrap_or(destination);
            may.remove(&MayFact::targets(*loan, target));
            may.insert(MayFact::targets(*loan, mapped));
            for (old, new) in shape.footprint(target).iter().zip(shape.footprint(mapped)) {
                if may.remove(&MayFact::needs_address(*loan, *old)) {
                    may.insert(MayFact::needs_address(*loan, *new));
                }
            }
        }
    }
}

/// Check the address requirements before placing an owned value in new storage.
fn relocate_owned_payload(
    shape: &ContextShape,
    body: &TypedBody,
    may: &mut MaySet,
    must: &MustSet,
    source: SlotId,
    destination: SlotId,
) -> bool {
    let payload = movable_payload_loans(shape, body, may, source);
    let mut exempt = movable_self_loans(shape, may, must, source);
    exempt.extend(&payload);
    if live_loan_needs_address_except(may, &relocation_footprint(shape, source), &exempt) {
        return false;
    }
    retarget_payload_loans(shape, &payload, may, source, destination);
    true
}

/// Pin a suspended generator's internal loan to a yielded owner that is being
/// moved out of the yield destination.
///
/// The frame still holds a borrow into the yielded storage. When the caller
/// moves that owner into a new binding, the internal loan must require the new
/// binding's address so dropping it before the frame completes is rejected.
fn pin_moved_yielded_owner(shape: &ContextShape, may: &mut MaySet, destination: SlotId) {
    if !shape.is_owned_array_slot(destination) {
        return;
    }
    let mut pins: BTreeSet<LoanRoleId> = BTreeSet::new();
    for loan in may.live_loans() {
        let mut current = loan;
        let mut seen = BTreeSet::new();
        while seen.insert(current) {
            if shape.is_generator_internal_loan(current)
                && may.contains(&MayFact::live_loan(current))
            {
                if current != loan {
                    pins.insert(current);
                }
                break;
            }
            let Some(parent) = may.parents(current).next() else {
                break;
            };
            current = parent;
        }
    }
    for internal in pins {
        for storage in shape.footprint(destination) {
            may.insert(MayFact::needs_address(internal, *storage));
        }
    }
}

/// Resolve the family base slot of an indexed place through its prefix.
///
/// The terminal index is removed and the remaining path (dereferences,
/// structural fields, and further dereferences) is resolved against the
/// caller-owned target identities.
fn element_family_base(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    place: PlaceId,
) -> Option<SlotId> {
    let place = body.place(place)?;
    let position = place.projections.iter().rposition(|projection| {
        matches!(
            projection,
            Projection::Index(_) | Projection::IndexCursor(_)
        )
    })?;
    let prefix = crate::mir::Place::new(place.base, place.projections[..position].to_vec());
    let (slot, holder) = resolve_place_path(shape, may, must, &prefix).ok()?;
    Some(view_family(shape, body, may, slot, holder))
}

/// Resolve a synthetic place path to its storage slot.
fn resolve_place_path_slot(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    place: &crate::mir::Place,
) -> Option<SlotId> {
    resolve_place_path(shape, may, must, place)
        .ok()
        .map(|(target, _)| target)
}

// A missing field layout can use the enclosing slot. A vacant reference
// or a choice of several referents cannot use that fallback.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum UnresolvedPlace {
    Unknown,
    InvalidReference,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Dereference {
    Box(TypeId),
    Reference,
}

fn dereference_kind(shape: &ContextShape, place: &crate::mir::Place, index: usize) -> Dereference {
    shape
        .box_dereferences
        .get(&place.base)
        .and_then(|paths| paths.get(&place.projections[..index]))
        .copied()
        .map_or(Dereference::Reference, Dereference::Box)
}

fn resolve_place_path(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    place: &crate::mir::Place,
) -> Result<(SlotId, Option<SlotId>), UnresolvedPlace> {
    let (mut current, start) = place_path_start(shape, place).ok_or(UnresolvedPlace::Unknown)?;
    let mut holder = None;
    for (index, step) in place.projections.iter().enumerate().skip(start) {
        current = if *step == Projection::Dereference {
            let kind = dereference_kind(shape, place, index);
            // Retain a box as the base of a payload access unless an
            // enclosing reference already supplies the access path.
            if holder.is_none() || kind == Dereference::Reference {
                holder = Some(current);
            }
            dereference_target_slot(shape, may, must, current, kind)?
        } else {
            project_at(shape, may, place, current, holder, index).ok_or(UnresolvedPlace::Unknown)?
        };
    }
    Ok((current, holder))
}

fn place_path_start(shape: &ContextShape, place: &crate::mir::Place) -> Option<(SlotId, usize)> {
    let base = shape.direct_local_slot(place.base)?;
    let path = place.projections.as_slice();
    if Some(base) == shape.env_parameter() {
        if let [Projection::Dereference, Projection::TupleField(field), ..] = path {
            return Some((shape.env_field_slot(base, *field)?, 2));
        }
    }
    Some((base, 0))
}

/// A direct local or a fully resolved field path selects the complete value
/// in its slot. A coarse index or a dereference can expose only part of it.
fn selects_whole_slot(
    shape: &ContextShape,
    body: &TypedBody,
    place: PlaceId,
    slot: SlotId,
) -> bool {
    body.place(place).and_then(|place| {
        let (base, start) = place_path_start(shape, place)?;
        place.projections[start..]
            .iter()
            .try_fold(base, |parent, step| project_component(shape, parent, step))
    }) == Some(slot)
}

fn project_component(shape: &ContextShape, slot: SlotId, step: &Projection) -> Option<SlotId> {
    if let Projection::Index(local) | Projection::IndexCursor(local) = *step {
        return shape.element_child(slot, shape.constant_local(local)?);
    }
    shape.field_child(slot, structural_step(step)?)
}

/// Collect every possible slot at each projection before using a value as branch evidence.
fn possible_place_slots(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    place: &crate::mir::Place,
) -> Option<BTreeSet<SlotId>> {
    let (base, start) = place_path_start(shape, place)?;
    let mut slots = BTreeSet::from([(base, None)]);
    for (index, step) in place.projections.iter().enumerate().skip(start) {
        let mut next = BTreeSet::new();
        for (slot, holder) in slots {
            if *step == Projection::Dereference {
                let kind = dereference_kind(shape, place, index);
                let targets =
                    dereference_targets(shape, may, must, slot, kind, |_, loans| loans.clone())
                        .ok()?;
                next.extend(targets.into_iter().map(|target| (target, Some(slot))));
            } else {
                next.insert((project_at(shape, may, place, slot, holder, index)?, None));
            }
        }
        slots = next;
    }
    Some(slots.into_iter().map(|(slot, _)| slot).collect())
}

/// Resolve a dereference only when its loans identify a unique target slot.
fn dereference_target_slot(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    holder: SlotId,
    kind: Dereference,
) -> Result<SlotId, UnresolvedPlace> {
    let targets = dereference_targets(shape, may, must, holder, kind, |parent, loans| {
        select_child_loans(shape, may, parent, holder, loans)
    })?;
    if targets.len() > 1 {
        return Err(UnresolvedPlace::InvalidReference);
    }
    targets.first().copied().ok_or(UnresolvedPlace::Unknown)
}

fn dereference_targets(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    holder: SlotId,
    kind: Dereference,
    parent_grants: impl Fn(SlotId, &BTreeSet<LoanRoleId>) -> BTreeSet<LoanRoleId>,
) -> Result<BTreeSet<SlotId>, UnresolvedPlace> {
    if let Dereference::Box(owner) = kind {
        // Opening a box selects its own payload. Only another dereference
        // may follow the reference stored there to its external lender.
        return box_handle_present(shape, must, holder, owner)
            .then(|| BTreeSet::from([holder]))
            .ok_or(UnresolvedPlace::InvalidReference);
    }
    // A surviving loan describes a possible referent. It cannot establish
    // that the descriptor itself survived every path to this dereference.
    if shape.slot_convention(holder) == Some(OwnershipConvention::Reference)
        && !slot_initialized(shape, must, holder)
        && !field_is_full(shape, must, holder)
    {
        return Err(UnresolvedPlace::InvalidReference);
    }
    let mut loans = loans_targeting_holder_with_answers(shape, may, holder);
    if loans.is_empty() {
        // Prepared tuple/record reference fields are separate child slots, but
        // the coarse aggregate may still be the holder of the child loans (for
        // example the two outputs of `split_at`). Walk enclosing prepared
        // aggregates and select the child loan by its field ordinal.
        let mut current = shape.field_parent(holder);
        while let Some(parent) = current {
            let parent_loans = loans_held_by(may, parent);
            if !parent_loans.is_empty() {
                loans = parent_grants(parent, &parent_loans);
                if !loans.is_empty() {
                    break;
                }
            }
            current = shape.field_parent(parent);
        }
    }
    let mut targets = BTreeSet::new();
    for fact in may {
        if let MayFact::Targets(loan, target) = fact {
            if loans.contains(loan) {
                targets.insert(*target);
            }
        }
    }
    if targets.is_empty()
        && !shape.is_box_slot(holder)
        && matches!(
            shape.slot_convention(holder),
            Some(crate::analysis::shape::OwnershipConvention::OrdinaryValue)
        )
    {
        targets.insert(holder);
    }
    (!targets.is_empty())
        .then(|| regions::targets(must, holder, targets))
        .ok_or(UnresolvedPlace::Unknown)
}

/// Loans held directly by a holder that have at least one target.
fn loans_targeting_holder_with_answers(
    _shape: &ContextShape,
    may: &MaySet,
    holder: SlotId,
) -> BTreeSet<LoanRoleId> {
    loans_held_by(may, holder)
        .into_iter()
        .filter(|loan| {
            may.iter()
                .any(|fact| matches!(fact, MayFact::Targets(candidate, _) if candidate == loan))
        })
        .collect()
}

/// Select the loans an enclosing aggregate assigns to one prepared child.
fn select_child_loans(
    shape: &ContextShape,
    may: &MaySet,
    parent: SlotId,
    child: SlotId,
    parent_loans: &BTreeSet<LoanRoleId>,
) -> BTreeSet<LoanRoleId> {
    let ordinal = shape
        .field_children(parent)
        .iter()
        .position(|candidate| *candidate == child)
        .unwrap_or(0);
    if shape.is_split_at_result(parent) {
        for roles in shape.split_at_roles_map().values() {
            let selected = match ordinal {
                0 => roles.prefix_loan,
                _ => roles.suffix_loan,
            };
            if parent_loans.contains(&selected) {
                return BTreeSet::from([selected]);
            }
        }
    }
    if parent_loans.len() > 1 {
        if let Some(selected) = parent_loans.iter().nth(ordinal.min(parent_loans.len() - 1)) {
            return BTreeSet::from([*selected]);
        }
    }
    let _ = may;
    parent_loans.clone()
}

/// Whether an accessed element place may name a member already consumed by an
/// overlapping family move or a relocation marker.
///
/// A different index local alone cannot prove that two selections differ.
/// Check each recorded vacancy against the selected place.
fn selected_vacancy(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    place: PlaceId,
    resolved: SlotId,
) -> Option<FamilyMemberKey> {
    if let Some(prior) = place_family_conflict(shape, body, may, must, place) {
        return Some(prior);
    }
    // A reference into a prepared element has no subscript at the use
    // site. A join can keep the parent present but lose one of its fields.
    if !must.contains(&MustFact::field_vacant(resolved))
        && possible_field_vacancy(shape, may, resolved)
    {
        return Some(FamilyMemberKey::Unknown);
    }
    let element = shape.element_place(place)?;
    // The terminal index of an unexpanded nested sequence has no
    // meaning in the outer family. The prefix walk checked the outer
    // selection and its prepared children in their own coordinates.
    if body.places[place]
        .projections
        .iter()
        .filter(|p| matches!(p, Projection::Index(_) | Projection::IndexCursor(_)))
        .nth(1)
        .is_some()
    {
        return None;
    }
    let (index_local, is_cursor) = place_element_index(body, place)?;
    let offset = indexed_place_view_offset(shape, body, may, must, place);
    let key = member_key(shape, body, &body.places[place], index_local, offset);
    // The prepared element base is the reference/environment holder for a
    // dereferenced place, while the actual family is owned by the resolved
    // target. Check both identities so a hole recorded through `(*p.a)[i]` is
    // still visible when the same path is read later.
    let family = element_family_base(shape, body, may, must, place).unwrap_or(resolved);
    let bases = [element.base, family];
    bases
        .into_iter()
        .find_map(|base| family_move_conflict(shape, may, must, base, key, index_local, is_cursor))
}

/// The address and lifetime requirements of a slice of `(*p).a` stay
/// on the record. An indexed vacancy, however, belongs to the array `a`.
fn sliced_array_field(
    shape: &ContextShape,
    target: SlotId,
    place: &crate::mir::Place,
) -> Option<SlotId> {
    let [Projection::Dereference, field, Projection::Subslice { .. }] =
        place.projections.as_slice()
    else {
        return None;
    };
    let step = match field {
        Projection::Field(id) => FieldStep::Field(*id),
        Projection::TupleField(i) => FieldStep::Tuple(*i),
        _ => return None,
    };
    let field = shape.field_child(target, step)?;
    shape.is_owned_array_slot(field).then_some(field)
}

fn unresolved_array_owner(shape: &ContextShape, slot: SlotId) -> bool {
    !shape.is_owned_array_slot(slot)
        && shape
            .field_children(slot)
            .iter()
            .any(|&field| shape.is_owned_array_slot(field))
}

fn local_borrow_source(
    shape: &ContextShape,
    body: &TypedBody,
    loan: LoanRoleId,
) -> Option<PlaceId> {
    local_borrow_site(shape, body, loan).map(|(_, source)| source)
}

fn local_borrow_site(
    shape: &ContextShape,
    body: &TypedBody,
    loan: LoanRoleId,
) -> Option<(ProgramPoint, PlaceId)> {
    let crate::analysis::shape::LoanOriginSite::Borrow(point) =
        shape.loan_origin_site(shape.loan_origin(loan)?)?
    else {
        return None;
    };
    // Imported loans use points in the caller's body. A coincident
    // block and instruction number here cannot recover their projection.
    if shape.borrow_roles(*point)?.loan != loan {
        return None;
    }
    match body.operation_at(*point)?.kind {
        OperationKind::Borrow { source, .. } => Some((*point, source)),
        _ => None,
    }
}

fn view_family(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    target: SlotId,
    holder: Option<SlotId>,
) -> SlotId {
    let Some(holder) = holder else { return target };
    if !unresolved_array_owner(shape, target) {
        return target;
    }
    let loans = loans_held_by(may, holder);
    if loans.len() != 1 {
        return target;
    }
    loans
        .first()
        .and_then(|&loan| local_borrow_source(shape, body, loan))
        .and_then(|source| sliced_array_field(shape, target, body.place(source)?))
        .unwrap_or(target)
}

/// Only a reference descriptor can change the coordinate origin. A box
/// opens its own array, even when the array holds loans of other slices.
fn through_view(shape: &ContextShape, place: &crate::mir::Place, position: usize) -> bool {
    position > 0
        && place.projections[position - 1] == Projection::Dereference
        && dereference_kind(shape, place, position - 1) == Dereference::Reference
}

/// Resolve the indexed family and the reference holder that supplies its view.
fn indexed_family(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    place: &crate::mir::Place,
    position: usize,
) -> Option<(SlotId, Option<SlotId>)> {
    let prefix = crate::mir::Place::new(place.base, place.projections[..position].to_vec());
    let (slot, holder) = resolve_place_path(shape, may, must, &prefix).ok()?;
    if shape.slot_convention(slot) == Some(crate::analysis::shape::OwnershipConvention::Reference) {
        let target = match dereference_target_slot(shape, may, must, slot, Dereference::Reference) {
            Ok(target) => target,
            Err(UnresolvedPlace::Unknown) => slot,
            Err(UnresolvedPlace::InvalidReference) => return None,
        };
        return Some((
            view_family(shape, body, may, target, Some(slot)),
            Some(slot),
        ));
    }
    // A view offset applies to the sequence immediately behind the reference.
    // A subsequent field or index starts a different sequence.
    let view = holder.filter(|_| through_view(shape, place, position));
    Some((view_family(shape, body, may, slot, view), view))
}

fn indexed_place_view_offset(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    place: PlaceId,
) -> Option<u64> {
    let place = body.place(place)?;
    let position = place
        .projections
        .iter()
        .rposition(|step| matches!(step, Projection::Index(_) | Projection::IndexCursor(_)))?;
    let (_, holder) = indexed_family(shape, body, may, must, place, position)?;
    holder.map_or(Some(0), |slot| shape.view_offset(slot, may))
}

/// Whether accessing this place reaches a family member already consumed by a
/// move or drop. Every index prefix is checked, so a hole in `a[1]` is visible
/// when a nested access such as `a[1][0]` is read later.
fn place_family_conflict(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    place: PlaceId,
) -> Option<FamilyMemberKey> {
    let place_data = body.place(place)?;
    for (position, projection) in place_data.projections.iter().enumerate() {
        let (index_local, is_cursor) = match projection {
            Projection::Index(local) => (*local, false),
            Projection::IndexCursor(local) => (*local, true),
            _ => continue,
        };
        let Some((base, holder)) = indexed_family(shape, body, may, must, place_data, position)
        else {
            continue;
        };
        if holder.is_some()
            && unresolved_array_owner(shape, base)
            && subtree_has_hole(shape, must, may, base)
        {
            return Some(FamilyMemberKey::Unknown);
        }
        let offset = holder.map_or(Some(0), |slot| shape.view_offset(slot, may));
        let key = member_key(shape, body, place_data, index_local, offset);
        if let Some(prior) =
            family_move_conflict(shape, may, must, base, key, index_local, is_cursor)
        {
            return Some(prior);
        }
        if !is_cursor
            && prepared_access_conflicts(
                shape,
                may,
                must,
                base,
                key,
                &place_data.projections[position + 1..],
            )
        {
            return Some(FamilyMemberKey::Unknown);
        }
    }
    None
}

/// A dynamic subscript can select any prepared element. Check only the
/// requested field path in each candidate. A hole in one sibling does
/// not prevent a read of another field that is present in every element.
fn prepared_access_conflicts(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    array: SlotId,
    key: FamilyMemberKey,
    path: &[Projection],
) -> bool {
    shape.element_slots().iter().any(|(&(base, i), &item)| {
        if base != array || family_keys_distinct(shape, must, key, FamilyMemberKey::Constant(i)) {
            return false;
        }
        if must.contains(&MustFact::field_vacant(item))
            || may.contains(&MayFact::field_initialization(
                item,
                InitAlternative::Vacant,
            ))
        {
            return true;
        }
        if shape.field_children(item).is_empty()
            || (!may.contains(&MayFact::initialization(item, InitAlternative::Vacant))
                && !subtree_has_hole(shape, must, may, item))
        {
            return false;
        }
        let mut slot = item;
        for (position, step) in path.iter().enumerate() {
            if let Projection::Index(id) | Projection::IndexCursor(id) = step {
                let index = shape.constant_local(*id);
                return member_may_be_moved(shape, may, must, slot, index)
                    || prepared_access_conflicts(
                        shape,
                        may,
                        must,
                        slot,
                        FamilyMemberKey::from_index(index, *id),
                        &path[position + 1..],
                    );
            }
            let Some(field) = project_component(shape, slot, step) else {
                break;
            };
            if !field_is_full(shape, must, field) {
                return true;
            }
            slot = field;
        }
        !field_aggregate_full(shape, must, slot) || subtree_has_hole(shape, must, may, slot)
    })
}

/// Whether a loan is one of the reserved output loans of a `split_at` site.
pub(super) fn is_split_at_output_loan(shape: &ContextShape, loan: LoanRoleId) -> bool {
    shape
        .split_at_roles_map()
        .values()
        .any(|roles| roles.prefix_loan == loan || roles.suffix_loan == loan)
}

fn subtree_has_hole(shape: &ContextShape, must: &MustSet, may: &MaySet, root: SlotId) -> bool {
    subtree_has_hole_except(shape, must, may, root, |_| false)
}

fn subtree_has_hole_except(
    shape: &ContextShape,
    must: &MustSet,
    may: &MaySet,
    root: SlotId,
    disjoint: impl Fn(FamilyMemberKey) -> bool,
) -> bool {
    let members = shape.storage_members(root);
    has_hole(must, may, root, &members, disjoint)
}

fn has_hole(
    must: &MustSet,
    may: &MaySet,
    root: SlotId,
    members: &RoleMask<SlotId>,
    disjoint: impl Fn(FamilyMemberKey) -> bool,
) -> bool {
    must.has_vacant_field(members)
        || may.iter().any(|fact| match fact {
            MayFact::FamilyMemberMoved(slot, key) => {
                members.contains(*slot) && !(*slot == root && disjoint(*key))
            }
            MayFact::CursorMemberMoved(slot, _)
            | MayFact::FieldInitialization(slot, InitAlternative::Vacant) => {
                members.contains(*slot)
            }
            _ => false,
        })
}

/// Remap element-family and prepared-child state after removing one provably
/// constant index.
///
/// Returns `false` when the layout has nested prepared children, in which case
/// the caller falls back to the coarse unknown-relocation marker.
fn remap_removed_family(
    shape: &ContextShape,
    must: &mut MustSet,
    may: &mut MaySet,
    array: SlotId,
    removed: u64,
    remaining: Option<u64>,
) -> bool {
    let children: Vec<(u64, SlotId)> = shape
        .element_slots()
        .iter()
        .filter_map(|((base, index), child)| (*base == array).then_some((*index, *child)))
        .collect();
    if children
        .iter()
        .any(|(_, child)| !shape.field_children(*child).is_empty())
    {
        return false;
    }
    // A prepared child denotes an index, independent of the current length.
    // On the continuing (in-bounds) path its new value comes from index + 1.
    // A push can supply that value beyond the last prepared child.
    for (index, destination) in children {
        if index < removed {
            continue;
        }
        if remaining.is_some_and(|n| index >= n) {
            consume_slot_facts(may, must, destination);
            continue;
        }
        let successor = index.checked_add(1);
        let source = successor.and_then(|index| shape.element_child(array, index));
        let empty_box = source.is_some_and(|child| owns_empty_box(shape, must, child));
        let initialization = source.map(|child| {
            (
                must.contains(&MustFact::field_full(child)),
                must.contains(&MustFact::field_vacant(child)),
            )
        });
        match initialization {
            Some((_, true)) => install_field_vacant(must, destination),
            Some((true, _)) => install_field_full(must, destination),
            _ if !selected_element_may_be_vacant(shape, must, may, array, successor) => {
                install_field_full(must, destination);
            }
            _ => {
                must.remove(&MustFact::field_full(destination));
                must.remove(&MustFact::field_vacant(destination));
            }
        }
        if empty_box {
            must.insert(MustFact::owns(destination));
            record_element_vacancy(shape, may, must, destination);
        }
    }
    // Remap the consumed constant member keys: keys after the removed index
    // shift down by one; keys before it keep their position.
    let facts: Vec<MayFact> = may
        .iter()
        .copied()
        .filter(|fact| match fact {
            MayFact::FamilyMemberMoved(slot, _) | MayFact::CursorMemberMoved(slot, _) => {
                *slot == array
            }
            _ => false,
        })
        .collect();
    for fact in facts {
        may.remove(&fact);
        let remapped = match fact {
            MayFact::FamilyMemberMoved(slot, FamilyMemberKey::Constant(index)) => {
                let index = if index > removed { index - 1 } else { index };
                MayFact::family_member_moved(slot, FamilyMemberKey::Constant(index))
            }
            other => other,
        };
        may.insert(remapped);
    }
    true
}

fn member_may_be_moved(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    array: SlotId,
    index: Option<u64>,
) -> bool {
    let selected = index.map_or(FamilyMemberKey::Unknown, FamilyMemberKey::Constant);
    may.iter().any(|fact| match *fact {
        MayFact::FamilyMemberMoved(slot, key) => {
            slot == array && !family_keys_distinct(shape, must, selected, key)
        }
        MayFact::CursorMemberMoved(slot, _) => slot == array,
        _ => false,
    })
}

fn prepared_member_may_be_vacant(
    shape: &ContextShape,
    must: &MustSet,
    may: &MaySet,
    array: SlotId,
    index: Option<u64>,
) -> bool {
    shape.element_slots().iter().any(|((base, member), child)| {
        *base == array
            && index.is_none_or(|selected| selected == *member)
            && (must.contains(&MustFact::field_vacant(*child))
                || may.contains(&MayFact::field_initialization(
                    *child,
                    InitAlternative::Vacant,
                )))
    })
}

/// Whether an index can select a vacant member of the array.
fn selected_element_may_be_vacant(
    shape: &ContextShape,
    must: &MustSet,
    may: &MaySet,
    array: SlotId,
    index: Option<u64>,
) -> bool {
    member_may_be_moved(shape, may, must, array, index)
        || prepared_member_may_be_vacant(shape, must, may, array, index)
}

/// A repair must use the same family and view-relative index as the original
/// extraction. The prepared place's base can be a reference holder instead
/// of the array itself, for example in `(*record).members[i]`.
fn restore_written_member(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    destination: PlaceId,
    may: &mut MaySet,
    must: &mut MustSet,
) {
    let Some(path) = body.place(destination) else {
        return;
    };
    let Some(position) = inline_index(path) else {
        return;
    };
    let Projection::Index(index) = &path.projections[position] else {
        return;
    };
    let prefix = &path.projections[..position];
    let fields = &path.projections[position + 1..];
    let Some((array, view)) = indexed_family(shape, body, may, must, path, prefix.len()) else {
        return;
    };
    let offset = view.map_or(Some(0), |slot| shape.view_offset(slot, may));
    let key = member_key(shape, body, path, *index, offset);
    // An element reference can retain the outer array as its target.
    // An inner index cannot identify one of that array's positions.
    let whole_member = fields.is_empty()
        && !shape
            .sequence_element(array)
            .zip(shape.place_value_type(destination))
            .is_some_and(|(member, written)| member != written);
    if whole_member && !matches!(key, FamilyMemberKey::Constant(_)) {
        // A write at an unknown index may have filled a prepared cell.
        // Keep its possible vacancy. Neither emptiness nor presence is
        // now certain. An absent position remains outside the array.
        for &item in shape.field_children(array) {
            if must.contains(&MustFact::field_vacant(item)) && !absent_member(shape, must, item) {
                record_element_vacancy(shape, may, must, item);
                must.remove(&MustFact::field_vacant(item));
            }
        }
    }
    match key {
        key @ (FamilyMemberKey::Constant(_) | FamilyMemberKey::Relative(..)) if whole_member => {
            may.remove(&MayFact::family_member_moved(array, key));
            return;
        }
        FamilyMemberKey::Dynamic(_) => {}
        _ => return,
    }
    // A straight-line write can also repair a move through the same immutable
    // index. Compare the definitions of the two MIR index temporaries. A
    // layout-changing call ends the basic block.
    if !prefix
        .strip_prefix(&[Projection::Dereference])
        .unwrap_or(prefix)
        .iter()
        .all(|p| {
            matches!(
                p,
                Projection::Field(_) | Projection::TupleField(_) | Projection::Index(_)
            )
        })
    {
        return;
    }
    let Some(block) = body.block(point.block) else {
        return;
    };
    let ops = &block.operations[..point.operation as usize];
    let binding = |index: LocalId, before: usize| {
        let op = ops[..before]
            .iter()
            .rev()
            .find(|op| operation_destination_local(body, op) == Some(index))?;
        let OperationKind::Copy { source, .. } = op.kind else {
            return None;
        };
        let place = body.place(source)?;
        (place.is_direct() && !body.local(place.base)?.binding_mutability.is_mutable())
            .then_some(place.base)
    };
    let Some(index_binding) = binding(*index, ops.len()) else {
        return;
    };
    for (position, op) in ops.iter().enumerate().rev() {
        if operation_destination_local(body, op) == Some(path.base) {
            return;
        }
        let source = match op.kind {
            OperationKind::Move { source, .. } => source,
            OperationKind::Drop {
                target,
                reason: CleanupReason::ExplicitDrop,
            } => target,
            _ => continue,
        };
        let Some(prior) = body.place(source) else {
            continue;
        };
        if prior.base != path.base {
            continue;
        }
        let Some(selected) = inline_index(prior) else {
            return;
        };
        let Projection::Index(previous) = &prior.projections[selected] else {
            return;
        };
        // A field write cannot restore an entire absent member or a sibling.
        // A nested outer index must denote the same array on both accesses.
        let same_array = selected == prefix.len()
            && prefix
                .iter()
                .zip(&prior.projections)
                .all(|(now, old)| match (now, old) {
                    (Projection::Index(a), Projection::Index(b)) => shape
                        .constant_local(*a)
                        .is_some_and(|i| shape.constant_local(*b) == Some(i)),
                    _ => now == old,
                });
        let same_field = fields.is_empty() || fields == &prior.projections[selected + 1..];
        if same_array && same_field && binding(*previous, position) == Some(index_binding) {
            may.remove(&MayFact::family_member_moved(
                array,
                FamilyMemberKey::Dynamic(*previous),
            ));
        }
        return;
    }
}

fn clear_family_move_facts(shape: &ContextShape, may: &mut MaySet, root: SlotId) {
    let mut slots = BTreeSet::new();
    slots.insert(root);
    let mut parent = shape.field_parent(root);
    while let Some(current) = parent {
        slots.insert(current);
        parent = shape.field_parent(current);
    }
    slots.extend(shape.field_descendants(root));
    may.retain(|fact| match fact {
        MayFact::FamilyMemberMoved(slot, _) | MayFact::CursorMemberMoved(slot, _) => {
            !slots.contains(slot)
        }
        _ => true,
    });
}

/// A move or drop requires the array storage and control of the selected
/// value. The caller checks the selected position separately.
fn member_owner_present(
    shape: &ContextShape,
    must: &MustSet,
    array: SlotId,
    holder: Option<SlotId>,
) -> bool {
    if slot_is_field(shape, must, array) {
        return field_is_full(shape, must, array);
    }
    (slot_initialized(shape, must, array)
        && (must.contains(&MustFact::owns(array))
            || must.contains(&MustFact::controls_package(array))))
        || (holder.is_none() && partial_inline_owner(shape, must, array))
}

/// Taking one member must exclude other readers as well as writers. An
/// immutable binding can still give up an owned member. A reference needs
/// its exclusive grant. A disjoint selection preserves every other grant.
fn can_take_member(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    array: SlotId,
    holder: Option<SlotId>,
) -> bool {
    if holder.is_none() && access_conflicts_with_child_loan(shape, may, must, array, None, true) {
        return false;
    }
    if slot_is_field(shape, must, array) {
        return field_read_authorized(shape, may, must, array, holder);
    }
    read_authorized(shape, may, must, array, holder)
        && (holder.is_none() || write_authorized(shape, may, must, array, holder))
}

/// Move one coarse element-family member into a destination.
///
/// The base aggregate keeps its ownership and access authority. The
/// destination receives the element package and its
/// copied dependencies. Possible family cardinality loss is recorded as `Zero`
/// and `One` alternatives, but the base itself remains usable. This path is for
/// dynamic or unknown-length indices. The first ordinary dynamic move records
/// its member key; a later ordinary dynamic move is rejected unless its key is
/// provably distinct. Sequence cursor moves carry a fixed cursor role and may
/// repeat across a loop backedge. Constant indices over a known-length array
/// use prepared child slots instead.
#[allow(clippy::too_many_arguments)]
fn move_element(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &mut MustSet,
    source: SlotId,
    source_base: Option<SlotId>,
    disjoint: &BTreeSet<LoanRoleId>,
    destination: SlotId,
    destination_base: Option<SlotId>,
    destination_place: PlaceId,
    destination_write_through: bool,
    selection: MemberSelection,
) -> TransferResult<()> {
    // Same-family element-to-element movement (for example `a[0] = move a[1]`)
    // keeps the base exactly as it is.
    if source == destination {
        return must
            .contains(&MustFact::full(source))
            .then_some(())
            .ok_or_else(|| Rejection::unavailable(must, source));
    }
    if source_base.is_some() && access_path_uses_shared_loan(shape, may, must, source, source_base)
    {
        return Err(Rejection::violated(Requirement::WritePermission));
    }

    if !member_owner_present(shape, must, source, source_base)
        || (disjoint.is_empty() && !can_take_member(shape, may, must, source, source_base))
    {
        return Err(Rejection::unproven(Requirement::Ownership));
    }
    // A slice whose source field cannot be resolved cannot safely record
    // a vacancy on the containing record: this would conflate siblings.
    if source_base.is_some() && unresolved_array_owner(shape, source) {
        return Err(Rejection::missing_transfer());
    }
    let footprint = subtree_footprint(shape, source);
    let mut exempt = source_base
        .map(|holder| loans_held_by(may, holder))
        .unwrap_or_default();
    include_parent_loans(may, &mut exempt);
    exempt.extend(disjoint);
    if live_loan_needs_address_except(may, &footprint, &exempt) {
        return Err(Rejection::unproven(Requirement::AddressStable));
    }

    let destination_element = shape.element_place(destination_place);
    let destination_child = shape.is_element_slot(destination);
    if destination_child {
        // A constant-index destination is one prepared child of a known-length
        // array. The overwrite lowering drops it first, so it need not already
        // be full; the array itself must still grant write authority.
        let array = shape.field_parent(destination);
        if !array.is_some_and(|array| write_authorized(shape, may, must, array, destination_base)) {
            return Err(Rejection::unproven(Requirement::WritePermission));
        }
    } else if destination_element.is_some() {
        // Writing one coarse family member keeps its base aggregate present.
        // Do not install a fresh base package; only the element package is
        // replaced.
        if !must.contains(&MustFact::full(destination))
            || !write_authorized(shape, may, must, destination, destination_base)
        {
            return Err(Rejection::unproven(Requirement::WritePermission));
        }
    } else if destination_write_through
        && !write_authorized(shape, may, must, destination, destination_base)
    {
        return Err(Rejection::unproven(Requirement::WritePermission));
    }

    // The element package copies possible dependencies and holder facts from
    // the aggregate representation. It does not transfer ownership of the base
    // slot itself.
    copy_selected_member(shape, may, must, source, destination);

    if destination_child {
        install_field_full(must, destination);
        install_field_storage(shape, must, destination);
        refresh_ancestors_full(shape, may, must, destination);
    } else if destination_element.is_none() {
        install_owned_value(must, destination);
        install_result_fields(shape, destination, must);
    }

    // The selection cannot make a partial source whole again.
    selection.vacate(shape, may, must, source);
    Ok(())
}

/// An evaluated member can name one index in several possible views.
/// A move and an explicit drop leave the same set of possible vacancies.
struct MemberSelection {
    key: FamilyMemberKey,
    index: LocalId,
    cursor: bool,
    view: Option<SlotId>,
}

impl MemberSelection {
    fn new(
        shape: &ContextShape,
        place: &crate::mir::Place,
        key: FamilyMemberKey,
        index: LocalId,
        cursor: bool,
    ) -> Self {
        let view = match place.projections.as_slice() {
            [Projection::Dereference, Projection::Index(_)] if through_view(shape, place, 1) => {
                shape.direct_local_slot(place.base)
            }
            _ => None,
        };
        Self {
            key,
            index,
            cursor,
            view,
        }
    }

    fn conflicts(&self, shape: &ContextShape, may: &MaySet, must: &MustSet, array: SlotId) -> bool {
        family_move_conflict(shape, may, must, array, self.key, self.index, self.cursor).is_some()
    }

    /// Every origin must be known. Otherwise one index could still denote
    /// any element in the array. Never use a set of candidates for a write.
    fn candidates(&self, shape: &ContextShape, may: &MaySet) -> Option<BTreeSet<u64>> {
        if self.key != FamilyMemberKey::Unknown {
            return None;
        }
        let index = shape.constant_local(self.index)?;
        shape
            .view_offsets(self.view?, may)?
            .into_iter()
            .map(|origin| origin.checked_add(index))
            .collect()
    }

    fn vacate(self, shape: &ContextShape, may: &mut MaySet, must: &mut MustSet, array: SlotId) {
        may.insert(MayFact::cardinality(array, CardinalityClass::Zero));
        may.insert(MayFact::cardinality(array, CardinalityClass::One));
        may.insert(MayFact::initialization(array, InitAlternative::Vacant));
        if self.cursor {
            may.insert(MayFact::cursor_member_moved(array, self.index));
        } else if let Some(indices) = self.candidates(shape, may) {
            for index in indices {
                may.insert(MayFact::family_member_moved(
                    array,
                    FamilyMemberKey::Constant(index),
                ));
            }
        } else {
            may.insert(MayFact::family_member_moved(array, self.key));
            if !matches!(self.key, FamilyMemberKey::Constant(_))
                && shape.is_owned_array_slot(array)
                && !shape.field_children(array).is_empty()
            {
                // An unresolved index can consume any prepared element.
                // Keep the handle and all possible holder facts.
                mark_aggregate_partial(shape, must, array);
                for child in shape.field_descendants(array) {
                    must.remove(&MustFact::field_full(child));
                    must.remove(&MustFact::can_read(child));
                }
            }
        }
    }
}

fn field_borrow_authorized(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    target: SlotId,
    field: usize,
) -> bool {
    let initialized = if slot_is_field(shape, must, target) {
        field_is_full(shape, must, target)
    } else {
        must.contains(&MustFact::full(target)) && must.contains(&MustFact::owns(target))
    };
    if !initialized {
        return false;
    }
    let mut saw_field = false;
    for fact in may {
        let MayFact::LiveLoan(loan) = fact else {
            continue;
        };
        let targets_target = may.iter().any(|target_fact| {
            matches!(target_fact, MayFact::Targets(candidate, slot) if candidate == loan && *slot == target)
        });
        if !targets_target {
            continue;
        }
        match shape.loan_field(*loan) {
            Some(other) if other != field => saw_field = true,
            _ => return false,
        }
    }
    saw_field || must.contains(&MustFact::can_write(target))
}

/// A reference saved inside a frame pins its storage, but permits borrowing
/// the containing record to resume it. A lent-out item has an outside holder.
fn saved_frame_borrow(
    shape: &ContextShape,
    may: &MaySet,
    loan: LoanRoleId,
    target: SlotId,
) -> bool {
    let Some(frame) = shape.frame_value_owner(target) else {
        return false;
    };
    if !frame.child_slots.contains(&target) || !may.contains(&MayFact::parent(loan, frame.internal))
    {
        return false;
    }
    let mut held_inside = false;
    for fact in may {
        if let MayFact::HeldBy(candidate, holder, _) = fact {
            if *candidate == loan {
                if !frame.child_slots.contains(holder) {
                    return false;
                }
                held_inside = true;
            }
        }
    }
    held_inside
}

/// A parent can delegate disjoint fields to different child references.
/// Reads and writes through that parent stay suspended while a child is live.
fn field_borrow_permission(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    target: SlotId,
    holder: Option<SlotId>,
    mode: RefMode,
) -> Option<bool> {
    let grants = if let Some(holder) = holder {
        if !shape.is_field_slot(target) {
            return None;
        }
        let mut grants = holder_loans(shape, may, holder);
        // Delegating a field requires a grant on a strict ancestor.
        // A borrow through a view of the field itself uses the ordinary
        // reborrow rules, including the separation proved by split_at.
        if !may.iter().any(|fact| {
            matches!(fact, MayFact::Targets(loan, parent)
                if *parent != target && grants.contains(loan) && slot_is_in_subtree(shape, target, *parent))
        }) {
            return None;
        }
        include_parent_loans(may, &mut grants);
        grants
    } else if !shape.field_children(target).is_empty()
        && must.contains(&MustFact::can_write(target))
        && shape
            .frame_values()
            .keys()
            .any(|&frame| shape.is_field_slot(frame) && slot_is_in_subtree(shape, frame, target))
    {
        BTreeSet::new()
    } else {
        return None;
    };
    // A field reborrow through a yielded item uses the enclosing frame's
    // grant. Only the marker on this holder identifies that frame instance.
    let through_frame = |frame| {
        grants
            .iter()
            .any(|&marker| may.contains(&MayFact::depends(frame, DependencyTarget::Loan(marker))))
    };
    Some(!may.iter().any(|fact| match fact {
        MayFact::Targets(loan, other) | MayFact::Suspends(loan, other)
            if !grants.contains(loan) && may.contains(&MayFact::live_loan(*loan)) =>
        {
            (mode == RefMode::Exclusive
                || shape.loan_mode(*loan) != Some(RefMode::Shared)
                || may.contains(&MayFact::SuspendsExclusive(*loan)))
                && ((slot_is_in_subtree(shape, target, *other) && !through_frame(*other))
                    || (slot_is_in_subtree(shape, *other, target)
                        && !saved_frame_borrow(shape, may, *loan, *other)))
                // Both halves of a split name the same sequence role. Their
                // holders still prove disjoint access to nested fields.
                && !holder.is_some_and(|h| regions::separate_from(may, must, h, *loan))
        }
        _ => false,
    }))
}

/// A field of a projected value can be delegated if the value has no
/// external dependencies. A nested array can also carry its own field
/// path to a helper, provided that one indexed grant identifies its owner.
fn can_delegate_member(
    shape: &ContextShape,
    may: &MaySet,
    holder: SlotId,
    root: SlotId,
    child: LoanRoleId,
) -> bool {
    let grants = loans_held_by(may, holder);
    if grants.len() == 1
        && shape.indexed_reborrows.get(&child).is_some_and(|field| {
            field.through_member
                && (field.independent || shape.array_referents.contains_key(&field.holder))
        })
        && grants
            .first()
            .is_some_and(|&id| indexed_member(shape, may, id, root).is_some())
    {
        return true;
    }
    !grants.is_empty()
        && grants.iter().all(|&grant| {
            grant_chain(may, grant, root)
                .find_map(|id| indexed_member(shape, may, id, root))
                .is_some_and(|p| p.independent)
        })
}

#[allow(clippy::too_many_arguments)]
fn borrow(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    source: PlaceId,
    mode: RefMode,
    destination: PlaceId,
    selected: Option<(SlotId, Option<SlotId>)>,
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    let Some(roles) = shape.borrow_roles(point).cloned() else {
        return Err(Rejection::Explain);
    };
    let destination_place = destination;
    let guard = drop_guard(shape, body, source, may, must);
    let resolved = match selected {
        Some(path) => Some(path),
        None => checked_place_slot(shape, body, may, must, source)?,
    };
    let borrowed = resolved.or_else(|| {
        // A field of an unknown member has no individual storage slot.
        // A shared read can pin the owner. A length change can use the
        // same grant if the operation preserves sibling resources.
        let place = body.place(source)?;
        let [Projection::Dereference, tail @ ..] = place.projections.as_slice() else {
            return None;
        };
        if tail.is_empty() || structural_steps_after_dereference(place).is_none() {
            return None;
        }
        let holder = shape.direct_local_slot(place.base)?;
        let target =
            dereference_target_slot(shape, may, must, holder, dereference_kind(shape, place, 0))
                .ok()?;
        if mode == RefMode::Exclusive {
            if !shape.is_owned_array_slot(target) || subtree_has_hole(shape, must, may, target) {
                return None;
            }
            let call = slot_for_place(shape, body, destination)
                .is_some_and(|slot| shape.is_callable_environment_slot(slot));
            if !can_delegate_member(shape, may, holder, target, roles.loan)
                && !members::can_delegate_field(shape, body, may, must, source, target)
                && !call
                && !borrow_feeds_only(shape, body, point, destination, GrantUse::ArrayEdit)
            {
                return None;
            }
        }
        // A matrix element has no separate field slots. A shared projection
        // of plain data can pin the row group for the lifetime of the read.
        if mode == RefMode::Shared
            && shape.is_row_view_slot(target)
            && shape.independent_place(source)
            && reference_target_full(shape, must, target)
            && !subtree_has_hole(shape, must, may, target)
        {
            return Some((target, Some(holder)));
        }
        // A slice of a record field pins the entire record, so the loan's
        // target need not itself be the array. Its origin still identifies
        // an element borrow. Retain the original target and access grant.
        if !shape.is_owned_array_slot(target) {
            let loans = loans_held_by(may, holder);
            if loans.is_empty()
                || !loans.into_iter().all(|loan| {
                    local_borrow_source(shape, body, loan)
                        .is_some_and(|source| shape.is_element_place(source))
                })
            {
                return None;
            }
        }
        Some((target, Some(holder)))
    });
    let (target, source_base) = borrowed
        .ok_or_else(|| assumptions::unresolved_selection(shape, body, may, must, source, mode))?;
    let (destination, _) = place_slot(shape, body, may, must, destination)
        .ok_or_else(|| Rejection::unproven(Requirement::LiveDescriptor))?;
    // The access base selects storage after a dereference. Only a
    // reference grants reborrow authority. A box by itself owns the
    // payload and must obey the same loan checks as a direct access.
    let dereferenced = source_base.is_some();
    let source_base = source_base.filter(|&base| base != target || !shape.is_box_slot(base));
    // A new exclusive access may not be carved out of a shared reference.
    // The shared loan is the only access path to the target, and it cannot be
    // strengthened into mutation authority.
    if matches!(mode, RefMode::Exclusive)
        && access_path_uses_shared_loan(shape, may, must, target, source_base)
    {
        return Err(Rejection::violated(Requirement::WritePermission));
    }

    // Presence is a guarantee, not merely a possible cardinality fact. Using a
    // must fact keeps the precondition monotone: a less precise input cannot
    // gain the guarantee and turn a failed borrow into a successful one.
    // Every callable call forms an exclusive environment borrow. For a
    // vacant or moved callable the call itself is the authoritative failure
    // site (it distinguishes a vacant callable from an unknown one); let the
    // borrow through so the call terminator can report the resource error
    // instead of masking it as an unsupported callable environment.
    let environment_destination = shape.is_callable_environment_slot(destination);
    let target_is_field = slot_is_field(shape, must, target);
    // The internal capability permits resuming through saved self-borrows,
    // but cannot override a borrow of the frame itself (e.g. by an adapter).
    // Reborrowing through the current holder still delegates its authority.
    if shape.is_generator_frame_slot(target) {
        let mut grants = source_base
            .map(|holder| holder_loans(shape, may, holder))
            .unwrap_or_default();
        include_parent_loans(may, &mut grants);
        if loans_targeting(may, target).iter().any(|loan| {
            !grants.contains(loan)
                && !shape.is_generator_internal_loan(*loan)
                && may.contains(&MayFact::live_loan(*loan))
                && (mode == RefMode::Exclusive
                    || shape.loan_mode(*loan) != Some(RefMode::Shared)
                    || may.contains(&MayFact::SuspendsExclusive(*loan)))
        }) {
            return Err(Rejection::unproven(Requirement::Generator));
        }
    }
    let scalar_reborrow = shape.scalar_projections.contains(&source)
        && member_moves::covers_read(shape, body, (may, must), source, (target, source_base));
    let element_present =
        scalar_reborrow || assumptions::element(shape, body, (may, must), (point, source), target)?;
    let comparisons = assumptions::comparisons(
        shape,
        body,
        (may, must),
        (point, source),
        (target, source_base),
        mode.into(),
    )?;
    let siblings = comparisons.confirmed();
    if target_is_field && source_base.is_none() {
        let mut region = Some(target);
        while let Some(slot) = region {
            if loans_targeting(may, slot).iter().any(|loan| {
                mode == RefMode::Exclusive
                    || shape.loan_mode(*loan) == Some(RefMode::Exclusive)
                    || may.contains(&MayFact::SuspendsExclusive(*loan))
            }) && siblings.is_none()
            {
                return Err(assumptions::separation_failure(
                    shape,
                    body,
                    may,
                    must,
                    (point, source),
                    diagnostics::Access::Borrow(mode),
                    &comparisons.missing,
                ));
            }
            region = shape.field_parent(slot);
        }
    }
    // A length query needs a live descriptor even if some elements are missing.
    let members = subtree_slots(shape, target);
    let has_holes = members
        .iter()
        .any(|&slot| selected_element_may_be_vacant(shape, must, may, slot, None));
    let bounded_view_avoids_holes = has_holes
        && body.place(source).is_some_and(|place| {
            subslice_excludes_holes(shape, must, may, place, target, source_base)
        });
    let missing_capture = !environment_destination
        && members.iter().any(|&member| {
            shape.env_field_slots(member).iter().any(|&capture| {
                may.contains(&MayFact::initialization(capture, InitAlternative::Vacant))
            })
        });
    let length_only =
        (has_holes || missing_capture) && length_only_borrow(shape, body, point, destination_place);
    if missing_capture && !length_only {
        return Err(Rejection::unproven(Requirement::Capture));
    }
    let length_only_present = has_holes
        && length_only
        && sequence_metadata_readable(shape, may, must, target, source_base);
    let target_full = if target_is_field {
        if shape.field_children(target).is_empty() {
            field_is_full(shape, must, target)
        } else {
            field_aggregate_full(shape, must, target)
        }
    } else if shape.field_children(target).is_empty() {
        must.contains(&MustFact::full(target))
    } else {
        whole_aggregate_full(shape, must, target)
    };
    let bounded_target_present = bounded_view_avoids_holes
        && !must.contains(&MustFact::vacant(target))
        && (slot_initialized(shape, must, target)
            || must.contains(&MustFact::owns(target))
            || must.contains(&MustFact::can_read(target)));
    let array_handle_present = mode == RefMode::Exclusive
        && shape.is_owned_array_slot(target)
        && slot_initialized(shape, must, target);
    if !target_full
        && !element_present
        && !environment_destination
        && !bounded_target_present
        && !length_only_present
        && !array_handle_present
    {
        return Err(Rejection::unproven(Requirement::Initialized));
    }
    // A shared whole-array or aggregate view exposes every member, including a
    // hole left by an earlier element move. A later read through that view
    // could observe the vacant member, so forming the read view is only sound
    // when no member below the target is already known vacant. Exclusive
    // borrows used by push/remove/clear must remain allowed: those intrinsics
    // preserve or explicitly manage holes.
    let exposes_holes = matches!(mode, RefMode::Shared)
        || body.place(source).is_some_and(|place| {
            place
                .iter_projections()
                .any(|projection| matches!(projection, Projection::Subslice { .. }))
        });
    if exposes_holes && has_holes && !element_present && !bounded_view_avoids_holes && !length_only
    {
        return Err(Rejection::unproven(Requirement::Initialized));
    }

    let (storage, allocation) = if dereferenced {
        let lender = if shape.is_element_slot(target) {
            shape.field_parent(target).unwrap_or(target)
        } else {
            target
        };
        let allocation = shape
            .footprint(lender)
            .first()
            .and_then(|role| shape.storage_allocation(*role))
            .unwrap_or(roles.allocation);
        (shape.footprint(target).to_vec(), allocation)
    } else {
        (borrow_storage(shape, target, &roles), roles.allocation)
    };
    // A returned aggregate can carry a whole-value guarantee without
    // individual field facts. A loan crosses a call with just its target.
    // Record the selected field and its storage before that boundary.
    if target_is_field
        && (target_full || element_present)
        && !must.contains(&MustFact::field_full(target))
    {
        let live = |owner| {
            !shape.footprint(owner).is_empty()
                && shape
                    .footprint(owner)
                    .iter()
                    .all(|&role| must.contains(&MustFact::valid_storage(role)))
        };
        let full_owner = shape.field_path(target).is_some_and(|path| {
            path.variant().is_none()
                && must.contains(&MustFact::full(path.base))
                && live(path.base)
                && !subtree_has_hole(shape, must, may, path.base)
        });
        let live_element =
            shape.is_element_slot(target) && shape.field_parent(target).is_some_and(live);
        if full_owner || live_element {
            must.extend(
                shape
                    .footprint(target)
                    .iter()
                    .copied()
                    .map(MustFact::valid_storage),
            );
        }
        if live_element
            && element_present
            && !may.contains(&MayFact::field_initialization(
                target,
                InitAlternative::Vacant,
            ))
        {
            // The grant must carry an initialized target across a call.
            // Keep every possible family vacancy for later indexed accesses.
            must.insert(MustFact::field_full(target));
        }
        if full_owner && mode == RefMode::Shared {
            must.insert(MustFact::field_full(target));
            // A collected array can hold the complete set of its elements'
            // grants on the parent. Keep every possible shared lender on
            // the selected reference too. The array retains its own grants.
            if shape.is_element_slot(target)
                && shape.slot_convention(target)
                    == Some(crate::analysis::OwnershipConvention::Reference)
            {
                if let Some(array) = shape.field_parent(target) {
                    let loans = loans_held_by(may, array);
                    may.extend(loans.into_iter().map(|loan| MayFact::held_by(loan, target)));
                }
            }
        }
    }
    if storage
        .iter()
        .any(|&role| !must.contains(&MustFact::valid_storage(role)))
    {
        return Err(Rejection::unproven(Requirement::LiveDescriptor));
    }

    // A reborrow through an existing reference uses that reference's loan as
    // its access path. Forming `&mut` already removed the target's direct
    // write authority, so a direct `CanWrite` check would reject the required
    // `&mut *reference` reborrow used by generator iteration.
    let field = roles.field;
    let authorized = field_borrow_permission(shape, may, must, target, source_base, mode)
        .unwrap_or_else(|| match mode {
            RefMode::Shared => {
                (if target_is_field {
                    field_read_authorized(shape, may, must, target, source_base)
                } else {
                    read_authorized(shape, may, must, target, source_base)
                }) || field
                    .is_some_and(|field| field_borrow_authorized(shape, may, must, target, field))
            }
            RefMode::Exclusive => {
                // A suspended generator keeps its persistent internal self-loan.
                // A direct exclusive borrow of the frame resumes through that
                // retained loan even though the outward yielded child has already
                // removed direct write authority. Distinct record/tuple fields of
                // one coarse aggregate can coexist.
                (if target_is_field {
                    field_write_authorized(shape, may, must, target, source_base)
                } else {
                    write_authorized(shape, may, must, target, source_base)
                }) || has_self_loan(may, target)
                    || has_persistent_frame_loan(shape, may, target)
                    || shape.field_base(target).is_some_and(|base| {
                        must.contains(&MustFact::can_write(base))
                            || must.contains(&MustFact::controls_package(base))
                    })
                    || field.is_some_and(|field| {
                        field_borrow_authorized(shape, may, must, target, field)
                    })
            }
        });
    if !authorized
        && !environment_destination
        && !(mode == RefMode::Shared && length_only_present)
        && siblings.is_none()
    {
        return Err(assumptions::separation_failure(
            shape,
            body,
            may,
            must,
            (point, source),
            diagnostics::Access::Borrow(mode),
            &comparisons.missing,
        ));
    }

    if source_base.is_some()
        || siblings.is_some()
        || body.place(source).is_some_and(|place| {
            matches!(
                place.projections.as_slice(),
                [
                    Projection::Dereference,
                    Projection::Index(_) | Projection::Subslice { .. }
                ] | [Projection::Index(_) | Projection::Subslice { .. }]
            )
        })
    {
        regions::record(shape, may, must, source_base, destination, siblings);
        if source_base.is_some_and(|base| must.contains(&MustFact::ViewRoot(base, target))) {
            must.insert(MustFact::ViewRoot(destination, target));
        }
    }
    shape.capture_view_start(roles.loan, destination, source_base, may);
    let path = if members::member_grant(shape, destination, target) {
        Some(
            members::selected_path(shape, body, may, must, source, target)
                .unwrap_or_else(|| write_projection(shape, body, may, source, target)),
        )
    } else {
        members::resource_path(shape, body, may, must, source, target)
    };
    if let Some(path) = path {
        let number = shape
            .grant_paths(target)
            .position(|candidate| candidate == path)
            .filter(|_| {
                source_base
                    .is_none_or(|holder| holder == target || loans_held_by(may, holder).len() == 1)
            });
        let key = shape
            .array_layout_type(target)
            .zip(number.map(|i| i as u32));
        may.insert(MayFact::MemberPath(roles.loan, key));
    }
    may.insert(MayFact::live_loan(roles.loan));
    if let Some(guard) = guard {
        may.insert(MayFact::DropGuard(roles.loan, guard));
    }
    may.insert(MayFact::held_by(roles.loan, destination));
    may.insert(MayFact::targets(roles.loan, target));
    for storage in &storage {
        may.insert(MayFact::needs_address(roles.loan, *storage));
    }
    may.insert(MayFact::needs_lifetime(roles.loan, allocation));
    if let Some(parent) = roles.parent {
        may.insert(MayFact::parent(roles.loan, parent));
    } else if let Some(holder) = source_base {
        // After a join the same descriptor can hold grants from several
        // call sites. Every possible lender is suspended by the reborrow.
        let mut parents = loans_held_by(may, holder);
        parents.retain(|loan| {
            may.iter().any(|fact| {
                matches!(fact, MayFact::Targets(id, root)
                    if id == loan && slot_is_in_subtree(shape, target, *root))
            })
        });
        add_loan_parents(may, roles.loan, parents);
    }
    // Reborrowing an item keeps its frame suspended after the original
    // descriptor's last use. The resume marker has no target of its own.
    if let Some(holder) = source_base {
        for marker in loans_held_by(may, holder) {
            if may.iter().any(|fact| matches!(fact,
                MayFact::Depends(_, super::facts::DependencyTarget::Loan(loan)) if *loan == marker
            )) {
                may.insert(MayFact::held_by(marker, destination));
            }
        }
    }
    if let Some(restoration) = roles.restoration {
        may.insert(MayFact::restore_on_end(roles.loan, restoration));
    }

    // A borrow of one prepared element child suspends that child. The parent
    // array is suspended at family granularity too: sibling moves remain
    // conservative until the element loan ends, while the child slot still
    // carries the precise access facts.
    let element_parent = shape
        .is_element_slot(target)
        .then(|| shape.field_parent(target))
        .flatten();
    if environment_destination {
        // The hidden argument borrows the whole environment, including
        // callbacks inside a captured record.
        for capture in shape.value_slots(target).skip(1) {
            must.remove(&MustFact::can_read(capture));
            must.remove(&MustFact::can_write(capture));
        }
    }
    let fields = shape.field_descendants(target);
    if mode == RefMode::Exclusive {
        // A projected element can stand for many concrete entries.
        // Whole fields keep their known lengths until an actual edit.
        invalidate_parent_arrays(shape, must, target, None);
        // Only a whole row can defer invalidation to its field borrows.
        // An indexed field is already such a borrow, even when a helper
        // receives it directly and changes only its children.
        let indexed = shape.is_element_place(source);
        // A field projection on a reference may designate an ordinary
        // array field. Only a grant rooted at an index erases its length.
        let projection = indexed_member(shape, may, roles.loan, target);
        let field = array_slot(shape, target) && projection.is_some_and(|p| p.through_member);
        let delegates = indexed
            && projection.is_some_and(|p| p.path.is_empty())
            && !shape.array_paths(target).is_empty()
            && borrow_feeds_only(
                shape,
                body,
                point,
                destination_place,
                GrantUse::DelegateMember,
            );
        if field || (indexed && !delegates) {
            if let Some(path) = members::selected_path(shape, body, may, must, source, target) {
                weaken_array_paths(shape, must, target, &path, None);
            } else {
                set_array_emptiness(shape, must, target, |_| false);
            }
            for &child in &fields {
                set_array_emptiness(shape, must, child, |_| false);
            }
        }
    }
    // A whole-value loan covers the prepared fields as well as the root.
    // Access through the reference remains available through its loan.
    for slot in std::iter::once(target).chain(fields).chain(element_parent) {
        must.remove(&MustFact::can_write(slot));
        if mode == RefMode::Exclusive {
            must.remove(&MustFact::can_read(slot));
        }
    }

    must.remove(&MustFact::vacant(destination));
    must.insert(MustFact::full(destination));
    must.insert(MustFact::owns(destination));
    must.insert(MustFact::can_read(destination));
    if matches!(mode, RefMode::Exclusive) {
        must.insert(MustFact::can_write(destination));
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn construct(
    shape: &ContextShape,
    body: &TypedBody,
    kind: &AggregateKind,
    fields: &[Operand],
    destination: PlaceId,
    may: &mut MaySet,
    must: &mut MustSet,
    implementation: Option<ImplementationId>,
) -> bool {
    if let AggregateKind::ClosureEnvironment { .. } = kind {
        return construct_closure_environment(
            shape,
            body,
            fields,
            destination,
            may,
            must,
            implementation,
        );
    }
    let Some(destination) = slot_for_place(shape, body, destination) else {
        return false;
    };
    if !shape.field_children(destination).is_empty() {
        return construct_aggregate_fields(shape, body, kind, fields, destination, may, must);
    }

    let mut field_slots = Vec::new();
    for field in fields {
        if let Some(local) = field.as_local() {
            let Some(slot) = shape.direct_local_slot(local) else {
                return false;
            };
            if !must.contains(&MustFact::full(slot)) {
                return false;
            }
            if !relocate_owned_payload(shape, body, may, must, slot, destination) {
                return false;
            }
            field_slots.push(slot);
        }
    }

    must.remove(&MustFact::vacant(destination));
    must.insert(MustFact::full(destination));
    must.insert(MustFact::owns(destination));
    must.insert(MustFact::can_read(destination));
    must.insert(MustFact::can_write(destination));

    if matches!(
        kind,
        AggregateKind::Array { .. } | AggregateKind::InlineArray { .. }
    ) {
        members::empty_summary(shape, must, destination);
    }
    // Without per-element families, an array's elements are represented by
    // one base slot. Moving each field package into the aggregate transfers
    // its dependencies and any loans it holds to that slot.
    for field_slot in field_slots {
        if field_slot != destination {
            transfer_erased_holder_facts(shape, may, must, field_slot, destination);
            transfer_domain_facts(must, field_slot, destination);
            transfer_env_fields(shape, field_slot, destination, may, must, true);
            retarget_self_loans(
                may,
                field_slot,
                destination,
                shape.footprint(field_slot),
                shape.footprint(destination),
            );
            consume_slot_facts(may, must, field_slot);
            must.insert(MustFact::vacant(field_slot));
        }
    }
    true
}

/// Construct a record, tuple, or active enum variant with per-field facts.
fn construct_aggregate_fields(
    shape: &ContextShape,
    body: &TypedBody,
    kind: &AggregateKind,
    fields: &[Operand],
    destination: SlotId,
    may: &mut MaySet,
    must: &mut MustSet,
) -> bool {
    let children = match kind {
        AggregateKind::Variant(variant, _) => shape.variant_field_slots(destination, *variant),
        // A later push can reserve more positions than the literal fills.
        // Only the initial prefix receives values from this operation.
        AggregateKind::Array { .. } => shape
            .field_children(destination)
            .iter()
            .take(fields.len())
            .copied()
            .collect(),
        AggregateKind::Record(_) | AggregateKind::Tuple(_) | AggregateKind::InlineArray { .. } => {
            shape.field_children(destination).to_vec()
        }
        _ => return false,
    };
    if children.len() != fields.len() {
        return false;
    }
    clear_field_tree(shape, may, must, destination);
    // Record excluded payloads at every relevant depth. A join can lose
    // the outer tag and still exclude the same inner variant on both paths.
    if let AggregateKind::Variant(tag, _) = kind {
        for &field in shape.field_children(destination) {
            if shape.resource_payloads.contains(&field) && shape.field_variant(field) != Some(*tag)
            {
                must.insert(MustFact::InactivePayload(field));
                for nested in shape.field_descendants(field) {
                    if shape.resource_payloads.contains(&nested) {
                        must.insert(MustFact::InactivePayload(nested));
                    }
                }
            }
        }
    }
    must.remove(&MustFact::vacant(destination));
    for (operand, child) in fields.iter().zip(children.iter().copied()) {
        match *operand {
            Operand::Constant(_) => install_field_full(must, child),
            Operand::Local(local) => {
                let Some(source) = shape.direct_local_slot(local) else {
                    return false;
                };
                if !must.contains(&MustFact::full(source)) {
                    return false;
                }
                if yielded_reference_escape(shape, may, source)
                    || !relocate_owned_payload(shape, body, may, must, source, child)
                {
                    return false;
                }
                // The family still carries implementations when every closure
                // has an empty environment and the array length is erased.
                if !shape.env_field_slots(destination).is_empty() {
                    copy_holder_facts(may, source, destination);
                    transfer_env_fields(shape, source, destination, may, must, false);
                } else if shape.env_fields().contains_key(&destination) {
                    copy_family_value_facts(shape, may, source, destination);
                }
                transfer_holder_facts(may, must, source, child);
                transfer_aggregate_domain_facts(shape, must, source, child);
                transfer_env_fields(shape, source, child, may, must, true);
                move_field_tree(shape, may, must, source, child);
                move_array_emptiness(shape, must, source, child);
                retarget_self_loans(
                    may,
                    source,
                    child,
                    shape.footprint(source),
                    shape.footprint(child),
                );
                install_field_full(must, child);
                consume_slot_facts(may, must, source);
                must.insert(MustFact::vacant(source));
            }
        }
    }

    install_active_storage(shape, must, destination);
    must.insert(MustFact::full(destination));
    must.insert(MustFact::owns(destination));
    must.insert(MustFact::can_read(destination));
    must.insert(MustFact::can_write(destination));
    true
}

/// Only the selected variant has an addressable payload. For large arrays
/// of enums this avoids storing a fact for every inactive alternative at
/// every program point. Keep the full layout if the tag is unknown.
fn install_active_storage(shape: &ContextShape, must: &mut MustSet, root: SlotId) {
    for storage in shape.footprint(root) {
        must.insert(MustFact::valid_storage(*storage));
    }
    let active = active_field_variant(shape, must, root);
    for &child in shape.field_children(root) {
        if active.is_none() || shape.field_variant(child) == active {
            install_active_storage(shape, must, child);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn construct_closure_environment(
    shape: &ContextShape,
    body: &TypedBody,
    fields: &[Operand],
    destination: PlaceId,
    may: &mut MaySet,
    must: &mut MustSet,
    implementation: Option<ImplementationId>,
) -> bool {
    let Some(implementation) = implementation else {
        return false;
    };
    let Some(destination) = slot_for_place(shape, body, destination) else {
        return false;
    };
    let field_slots = shape.env_field_slots(destination);
    if fields.len() > field_slots.len() {
        return false;
    }

    for (index, field) in fields.iter().enumerate() {
        let field_slot = field_slots[index];
        install_field_storage(shape, must, field_slot);
        match *field {
            Operand::Constant(_) => {
                install_reserved_slot(must, field_slot, true);
            }
            Operand::Local(local) => {
                let Some(source) = shape.direct_local_slot(local) else {
                    return false;
                };
                if source == field_slot {
                    install_reserved_slot(must, field_slot, true);
                    continue;
                }
                if !must.contains(&MustFact::full(source)) {
                    return false;
                }
                // A capture is an individually tracked loan holder. Moving
                // the closure into a task transfers its loans to the handle.
                if !environment_fits(shape, source, field_slot, may, must)
                    || !relocate_owned_payload(shape, body, may, must, source, field_slot)
                {
                    return false;
                }
                if shape.slot_convention(source) == Some(OwnershipConvention::Reference) {
                    regions::inherit(must, source, field_slot);
                }
                if shape.field_children(field_slot).is_empty() {
                    // The position holds this one capture, even when its
                    // nested fields have to share a summary.
                    move_shared_origin(must, source, field_slot);
                    transfer_erased_holder_facts(shape, may, must, source, field_slot);
                } else {
                    transfer_holder_facts(may, must, source, field_slot);
                    move_field_tree(shape, may, must, source, field_slot);
                }
                transfer_env_fields(shape, source, field_slot, may, must, true);
                consume_slot_facts(may, must, source);
                must.insert(MustFact::vacant(source));
                install_reserved_slot(must, field_slot, true);
            }
        }
    }

    for &slot in field_slots.iter().take(fields.len()) {
        must.insert(MustFact::CaptureReady(slot));
    }
    for field_slot in field_slots.iter().skip(fields.len()) {
        must.remove(&MustFact::full(*field_slot));
        must.remove(&MustFact::owns(*field_slot));
        must.remove(&MustFact::can_read(*field_slot));
        must.remove(&MustFact::can_write(*field_slot));
        must.insert(MustFact::vacant(*field_slot));
    }

    must.remove(&MustFact::vacant(destination));
    must.insert(MustFact::full(destination));
    must.insert(MustFact::owns(destination));
    must.insert(MustFact::can_read(destination));
    must.insert(MustFact::can_write(destination));
    may.insert(MayFact::implementation(destination, implementation));
    true
}

/// Check that a prepared operand can be read.
///
/// Constants are already prepared values with no slot state. A local operand
/// must be definitely full and readable.
fn operand_is_readable(shape: &ContextShape, operand: Operand, must: &MustSet) -> bool {
    match operand {
        Operand::Local(local) => match shape.direct_local_slot(local) {
            Some(slot) => {
                must.contains(&MustFact::full(slot)) && must.contains(&MustFact::can_read(slot))
            }
            None => false,
        },
        Operand::Constant(_) => true,
    }
}

/// Install the value produced by a numeric operation into its destination.
///
/// The lowering clears a reused temporary immediately before the write, so the
/// destination only needs valid storage here. Writing produces a full, owned,
/// readable, writable value.
fn numeric_destination(
    shape: &ContextShape,
    body: &TypedBody,
    destination: PlaceId,
    must: &mut MustSet,
) -> bool {
    let Some(destination) = slot_for_place(shape, body, destination) else {
        return false;
    };
    must.remove(&MustFact::vacant(destination));
    must.insert(MustFact::full(destination));
    must.insert(MustFact::owns(destination));
    must.insert(MustFact::can_read(destination));
    must.insert(MustFact::can_write(destination));
    true
}

fn unary(
    shape: &ContextShape,
    body: &TypedBody,
    argument: Operand,
    destination: PlaceId,
    must: &mut MustSet,
) -> bool {
    if !operand_is_readable(shape, argument, must) {
        return false;
    }
    numeric_destination(shape, body, destination, must)
}

fn binary(
    shape: &ContextShape,
    body: &TypedBody,
    left: Operand,
    right: Operand,
    destination: PlaceId,
    must: &mut MustSet,
) -> bool {
    if !operand_is_readable(shape, left, must) || !operand_is_readable(shape, right, must) {
        return false;
    }
    numeric_destination(shape, body, destination, must)
}

fn convert(
    shape: &ContextShape,
    body: &TypedBody,
    argument: Operand,
    destination: PlaceId,
    must: &mut MustSet,
) -> bool {
    if !operand_is_readable(shape, argument, must) {
        return false;
    }
    numeric_destination(shape, body, destination, must)
}

/// Store an incoming prepared value into a destination.
///
/// Lowering emits `Store` directly over an initialized binding or a
/// reused temporary, so an existing value is cleaned as part of the write. A
/// full destination therefore requires prepared write authority instead of a
/// separate cleanup operation. The strong-update rule rewrites only this
/// selected slot; it is not applied to unknown family members.
fn store(
    shape: &ContextShape,
    body: &TypedBody,
    destination: LocalId,
    incoming: Operand,
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    let Some(destination) = shape.direct_local_slot(destination) else {
        return Err(Rejection::Explain);
    };

    for storage in shape.footprint(destination) {
        if !must.contains(&MustFact::valid_storage(*storage)) {
            return Err(Rejection::unproven(Requirement::LiveDescriptor));
        }
    }

    let source = match incoming {
        Operand::Local(local) => match shape.direct_local_slot(local) {
            Some(slot) => Some(slot),
            None => return Err(Rejection::Explain),
        },
        Operand::Constant(_) => None,
    };

    // A store to the same slot is a runtime move-to-self: the value is taken
    // and immediately put back. Preserve the state exactly.
    if source == Some(destination) {
        return Ok(());
    }

    let writable =
        must.contains(&MustFact::can_write(destination)) || shape.slot_writable(destination);
    if must.contains(&MustFact::full(destination)) && !writable {
        return Err(Rejection::unproven(Requirement::WritePermission));
    }

    // Even a partial value can still hold references and unjoined tasks.
    // Check these before replacing the destination with the incoming value.
    let exempt = BTreeSet::new();
    drop_field_children(shape, destination, &exempt, true, may, must)?;
    drop_slot(shape, destination, &exempt, true, false, may, must)?;
    must.remove(&MustFact::vacant(destination));
    let aggregate = !shape.field_children(destination).is_empty()
        || source.is_some_and(|slot| !shape.field_children(slot).is_empty());
    let mut empty_box = false;
    if let Some(source) = source {
        empty_box = !aggregate && owns_empty_box(shape, must, source);
        if !empty_box && !whole_aggregate_full(shape, must, source) {
            return Err(Rejection::unavailable(must, source));
        }
        if !empty_box && !must.contains(&MustFact::can_read(source)) {
            return Err(Rejection::unproven(Requirement::ReadPermission));
        }
        if aggregate {
            clear_field_tree(shape, may, must, destination);
            if yielded_reference_escape(shape, may, source) {
                return Err(Rejection::unproven(Requirement::Generator));
            }
        }
        if !relocate_owned_payload(shape, body, may, must, source, destination) {
            return Err(Rejection::unproven(Requirement::AddressStable));
        }

        let carried_write = must.contains(&MustFact::can_write(source))
            || must.contains(&MustFact::controls_package(source));
        let carried_completed = must.remove(&MustFact::FrameCompleted(source));
        transfer_holder_facts(may, must, source, destination);
        transfer_family_move_facts(may, source, destination);
        transfer_env_fields(shape, source, destination, may, must, true);
        transfer_aggregate_domain_facts(shape, must, source, destination);
        remove_domain_slot_facts(must, source);
        retarget_self_loans(
            may,
            source,
            destination,
            shape.footprint(source),
            shape.footprint(destination),
        );
        if aggregate {
            move_field_tree(shape, may, must, source, destination);
            install_present_field_storage(shape, must, destination);
        }

        must.remove(&MustFact::full(source));
        must.remove(&MustFact::owns(source));
        must.remove(&MustFact::controls_package(source));
        must.remove(&MustFact::can_read(source));
        must.remove(&MustFact::can_write(source));
        must.insert(MustFact::vacant(source));

        if carried_write {
            must.insert(MustFact::can_write(destination));
        }
        if carried_completed {
            must.insert(MustFact::FrameCompleted(destination));
        }
    } else if aggregate {
        // A constant operand cannot supply a field tree.
        return Err(Rejection::missing_transfer());
    }

    must.insert(MustFact::owns(destination));
    if empty_box {
        must.insert(MustFact::vacant(destination));
    } else {
        must.insert(MustFact::full(destination));
        must.insert(MustFact::can_read(destination));
    }
    if writable {
        must.insert(MustFact::can_write(destination));
    }
    Ok(())
}

/// Retarget a self-loan (the generator internal loan) when its frame value is
/// moved inline to a new slot. The loan remains self-held at the destination and
/// its address requirement follows the destination footprint.
fn retarget_self_loans(
    may: &mut MaySet,
    source: SlotId,
    destination: SlotId,
    source_storage: &[StorageRoleId],
    destination_storage: &[StorageRoleId],
) {
    if source == destination {
        return;
    }
    let self_loans: Vec<LoanRoleId> = may
        .iter()
        .filter_map(|fact| match fact {
            MayFact::HeldBy(loan, holder, _)
                if *holder == destination
                    && may.iter().any(|target| {
                        matches!(target, MayFact::Targets(candidate, slot) if candidate == loan && *slot == source)
                    }) =>
            {
                Some(*loan)
            }
            _ => None,
        })
        .collect();
    for loan in self_loans {
        may.remove(&MayFact::targets(loan, source));
        may.insert(MayFact::targets(loan, destination));
        for (index, storage) in source_storage.iter().enumerate() {
            if may.remove(&MayFact::needs_address(loan, *storage)) {
                if let Some(replacement) = destination_storage.get(index) {
                    may.insert(MayFact::needs_address(loan, *replacement));
                }
            }
        }
    }
}

/// Move the holder facts and any proven shared origin with a value.
fn transfer_holder_facts(
    may: &mut MaySet,
    must: &mut MustSet,
    source: SlotId,
    destination: SlotId,
) {
    move_shared_origin(must, source, destination);
    move_holder_facts(may, source, destination, std::convert::identity);
}

fn move_holder_facts(
    may: &mut MaySet,
    source: SlotId,
    destination: SlotId,
    loan_summary: impl Fn(Option<SharedLoanSummary>) -> Option<SharedLoanSummary>,
) {
    let moved: Vec<_> = may
        .iter()
        .filter_map(|&fact| {
            let next = holder_fact_at(fact, source, destination, &loan_summary)?;
            Some((fact, next))
        })
        .collect();
    for (old, new) in moved {
        may.remove(&old);
        may.insert(new);
    }
}

fn holder_fact_at(
    fact: MayFact,
    source: SlotId,
    destination: SlotId,
    loan_summary: impl Fn(Option<SharedLoanSummary>) -> Option<SharedLoanSummary>,
) -> Option<MayFact> {
    match fact {
        MayFact::Depends(slot, target) if slot == source => {
            Some(MayFact::depends(destination, target))
        }
        MayFact::ViewOffset(loan, holder, scope, offset) if holder == source => {
            Some(MayFact::ViewOffset(loan, destination, scope, offset))
        }
        MayFact::HeldBy(loan, holder, covered) if holder == source => {
            Some(MayFact::HeldBy(loan, destination, loan_summary(covered)))
        }
        MayFact::Cardinality(slot, class) if slot == source => {
            Some(MayFact::cardinality(destination, class))
        }
        MayFact::Initialization(slot, alternative) if slot == source => {
            Some(MayFact::initialization(destination, alternative))
        }
        MayFact::FieldInitialization(slot, alternative) if slot == source => {
            Some(MayFact::field_initialization(destination, alternative))
        }
        MayFact::CapturedField(slot, field, resource) if slot == source => {
            Some(MayFact::CapturedField(destination, field, resource))
        }
        MayFact::Outstanding(slot, obligation) if slot == source => {
            Some(MayFact::Outstanding(destination, obligation))
        }
        MayFact::Implementation(slot, implementation) if slot == source => {
            Some(MayFact::implementation(destination, implementation))
        }
        _ => None,
    }
}

/// Check an ordinary exclusive-reference parameter's restoration contract
/// before its loan ends.
///
/// A `vacant` argument may leave the forwarded component vacant on an inner
/// `Err`, but the enclosing ordinary reference still requires its target to be
/// full when the reference is dropped or the function returns. Explicitly
/// restoring the target before the return satisfies the obligation; returning
/// through `?` without a repair does not.
fn ordinary_reference_restoration_reason(
    shape: &ContextShape,
    body: &TypedBody,
    place: PlaceId,
    may: &MaySet,
    must: &MustSet,
) -> Option<FailureReason> {
    let place_data = body.place(place)?;
    if !place_data.projections.is_empty() {
        return None;
    }
    let slot = shape.slot_for_place(place, place_data)?;
    shape
        .exit_obligations()
        .iter()
        .find(|obligation| obligation.slot == slot && !obligation.permits_error_vacancy())?;
    for loan in loans_held_by(may, slot) {
        let exclusive = shape.loan_mode(loan) == Some(RefMode::Exclusive);
        if !exclusive && shape.loan_mode(loan).is_some() {
            continue;
        }
        for target in may.targets(loan) {
            if reference_target_full(shape, must, target) {
                continue;
            }
            let mut reason = FailureReason::new(Code::VacancyViolation, "ordinary exclusive-reference parameter leaves its borrowed target vacant. You must restore the target before returning").with_check(Requirement::Restoration, CheckOutcome::Unproven);
            if let Some(local) = body.local(place_data.base) {
                reason = reason.with_origin(
                    local.source.primary,
                    "this parameter requires a fully initialized target on return",
                );
            }
            return Some(reason);
        }
    }
    None
}

/// Whether a borrowed target still has a present value when the loan ends.
///
/// A partially moved aggregate is still present and can be cleaned up; a
/// vacated scalar or wholly moved field cannot satisfy the ordinary
/// restoration obligation.
fn reference_target_present(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    target: SlotId,
) -> bool {
    if slot_is_field(shape, must, target) {
        if must.contains(&MustFact::field_full(target)) {
            return true;
        }
        if must.contains(&MustFact::field_vacant(target)) {
            return false;
        }
        if let Some((array, index)) = shape.element_slot_index(target) {
            // A dynamic move of a disjoint sibling can erase every
            // prepared child's full bit. The live loan protected this
            // element. A move through it records the exact vacancy.
            if slot_initialized(shape, must, array)
                && !may.contains(&MayFact::family_member_moved(
                    array,
                    FamilyMemberKey::Constant(index),
                ))
                && !may.contains(&MayFact::field_initialization(
                    target,
                    InitAlternative::Vacant,
                ))
            {
                return true;
            }
        }
        return shape
            .field_base(target)
            .is_some_and(|base| reference_target_present(shape, may, must, base));
    }
    if must.contains(&MustFact::vacant(target)) {
        return false;
    }
    if must.contains(&MustFact::full(target)) {
        return true;
    }
    may.iter().any(|fact| {
        matches!(
            fact,
            MayFact::Initialization(slot, InitAlternative::Full) if *slot == target
        )
    }) || shape
        .field_descendants(target)
        .iter()
        .any(|field| must.contains(&MustFact::field_full(*field)))
}

fn reference_target_full(shape: &ContextShape, must: &MustSet, target: SlotId) -> bool {
    if slot_is_field(shape, must, target) {
        if shape.field_children(target).is_empty() {
            field_is_full(shape, must, target)
        } else {
            field_aggregate_full(shape, must, target)
        }
    } else if shape.field_children(target).is_empty() {
        must.contains(&MustFact::full(target))
    } else {
        whole_aggregate_full(shape, must, target)
            || (!must.contains(&MustFact::vacant(target))
                && all_required_fields_full(shape, must, target))
    }
}

/// Run each hook immediately before destroying its root. A later hook
/// can then access storage whose last borrower was an earlier root.
/// The order belongs to the incoming partition, as it does at runtime.
pub(super) fn transfer_cleanup<E>(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    set: crate::ids::CleanupSetId,
    input: &AbstractState,
    mut before_drop: impl FnMut(PlaceId, AbstractState) -> Result<AbstractState, E>,
) -> Result<CheckedStep, E> {
    if shape.cleanup_set(set).is_none() {
        return Ok(CheckedStep::Unsupported(UnsupportedOp::new(
            body.id,
            point,
            UnsupportedFeature::Cleanup,
        )));
    }
    let data = match validate_cleanup_set(shape, body, set) {
        Ok(data) => data,
        Err(error) => {
            return Ok(CheckedStep::Bad(FailureReason::new(
                Code::InvalidTransfer,
                error.to_string(),
            )))
        }
    };
    let kind = &body.operation_at(point).expect("verified cleanup").kind;
    let mut output = AbstractState::new();
    for (key, base) in input.iter() {
        let Some(may) = base.may() else { continue };
        let order = match ordered_cleanup_roots(shape, data, may) {
            Ok(order) => order,
            Err(super::cleanup::CleanupSetError::UnsupportedCycle { .. }) => {
                return Ok(CheckedStep::Bad(FailureReason::new(
                    Code::SurvivingDependency,
                    "cannot end this scope because its values borrow each other in a cycle",
                )));
            }
            Err(other) => {
                return Ok(CheckedStep::Bad(FailureReason::new(
                    Code::InvalidTransfer,
                    other.to_string(),
                )))
            }
        };
        let mut partition = AbstractState::single(key.clone(), base.clone());
        for root in order {
            partition = before_drop(root, partition)?;
            for state in partition.values_mut() {
                let BaseState::Reachable { may, must } = state else {
                    continue;
                };
                let target = place_slot(shape, body, may, must, root);
                if let Err(error) = drop_place(
                    shape,
                    body,
                    (point, root),
                    target,
                    CleanupReason::ScopeExit,
                    may,
                    must,
                ) {
                    return Ok(CheckedStep::Bad(error.explain(shape, body, || {
                        diagnostics::cleanup_failure(shape, body, root, target, may, must)
                    })));
                }
            }
        }
        for (key, base) in partition.iter() {
            output.insert_join(
                key_after_operation(shape, body, kind, key, base),
                base.clone().normalized(),
            );
        }
    }
    Ok(CheckedStep::Continue {
        successor: output,
        may_abort: operation_may_abort(shape, body, kind),
    })
}

/// A suspended frame may not be destroyed while a yielded child loan still
/// has a holder outside the frame, even when the yielded item points at an
/// external buffer rather than the frame's own inline payload. Ending the
/// frame ends the loan and would leave that outward item dangling.
fn outward_frame_loan(shape: &ContextShape, may: &MaySet, target: SlotId) -> Option<LoanRoleId> {
    let members: BTreeSet<SlotId> = subtree_slots(shape, target).into_iter().collect();
    let mut internals: BTreeSet<LoanRoleId> = BTreeSet::new();
    let mut frame_allocations: BTreeSet<crate::ids::AllocationRoleId> = BTreeSet::new();
    for (slot, schema) in shape.frame_values() {
        if members.contains(slot) || shape.is_in_storage_subtree(*slot, target) {
            internals.insert(schema.internal);
            for storage in &schema.child_storage {
                if let Some(allocation) = shape.storage_allocation(*storage) {
                    frame_allocations.insert(allocation);
                }
            }
            for storage in shape.footprint(*slot) {
                if let Some(allocation) = shape.storage_allocation(*storage) {
                    frame_allocations.insert(allocation);
                }
            }
        }
    }
    if internals.is_empty() {
        return None;
    }
    let mut owned = internals.clone();
    loop {
        let mut grew = false;
        for fact in may {
            if let MayFact::Parent(child, parent) = fact {
                if owned.contains(parent) && owned.insert(*child) {
                    grew = true;
                }
            }
        }
        if !grew {
            break;
        }
    }
    may.live_loans().find(|loan| {
        if internals.contains(loan) {
            return false;
        }
        let targets_frame_allocation = may.iter().any(|fact| match fact {
            MayFact::NeedsLifetime(candidate, allocation) => {
                *candidate == *loan && frame_allocations.contains(allocation)
            }
            _ => false,
        });
        if !targets_frame_allocation {
            if !owned.contains(loan) {
                return false;
            }
            // The internal loan belongs to the body. An explicit resume
            // marker identifies the frame instance that owns the child.
            let mut owners = may.yielding_frames(*loan).peekable();
            if owners.peek().is_some()
                && owners.all(|frame| {
                    shape
                        .frame_value(frame)
                        .is_some_and(|schema| internals.contains(&schema.internal))
                        && !members.contains(&frame)
                        && !shape.is_in_storage_subtree(frame, target)
                })
            {
                return false;
            }
        }
        may.holders(*loan).any(|holder| {
            !members.contains(&holder) && !shape.is_in_storage_subtree(holder, target)
        })
    })
}

/// Rebase surviving child loans that depend on a dying descriptor.
///
/// A function may return `&mut *r` (directly or in an aggregate) while the
/// parameter reference cell `r` itself is dropped. The child loan refers to
/// the caller's referent, not to `r`'s cell, so its address requirement must
/// follow the parent loan's referent instead of pinning the dying cell.
fn rebase_returned_child_loans(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &MustSet,
    target: SlotId,
) {
    let parents = loans_held_by(may, target);
    if parents.is_empty() {
        return;
    }
    let members = subtree_slots(shape, target);
    let target_members: BTreeSet<SlotId> = members.iter().copied().collect();
    let destroyed_storage: BTreeSet<_> = storage_footprint(shape, target, members)
        .into_iter()
        .collect();
    let children: Vec<_> = may
        .live_loans()
        .filter(|&child| may.parents(child).any(|parent| parents.contains(&parent)))
        .collect();
    for child in children {
        let held_outside = may.holders(child).any(|holder| {
            !target_members.contains(&holder) && slot_initialized(shape, must, holder)
        });
        if !held_outside {
            continue;
        }
        let targets = loan_targets(may, &[child]);
        // A field loan already protects its owner against relocation. It
        // must not also pin disjoint siblings. Retain independent address
        // requirements, e.g. the claim that controls a shared payload.
        let mut addresses = BTreeSet::new();
        for parent in may.parents(child).filter(|p| parents.contains(p)) {
            for role in may.addresses(parent) {
                if destroyed_storage.contains(&role) {
                    continue;
                }
                let whole_owner = may.targets(parent).any(|owner| {
                    shape.footprint(owner).contains(&role)
                        && !targets.is_empty()
                        && targets
                            .iter()
                            .all(|&slot| slot != owner && slot_is_in_subtree(shape, slot, owner))
                });
                if !whole_owner {
                    addresses.insert(role);
                }
            }
        }
        addresses.extend(
            targets
                .into_iter()
                .flat_map(|slot| shape.footprint(slot).iter().copied())
                .filter(|role| !destroyed_storage.contains(role)),
        );
        if addresses.is_empty() {
            continue;
        }
        for storage in &destroyed_storage {
            may.remove(&MayFact::needs_address(child, *storage));
        }
        for storage in addresses {
            may.insert(MayFact::needs_address(child, storage));
        }
    }
}

fn drop_place(
    shape: &ContextShape,
    body: &TypedBody,
    (point, target): (ProgramPoint, PlaceId),
    resolved: Option<(SlotId, Option<SlotId>)>,
    reason: CleanupReason,
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    let overwrite = reason == CleanupReason::AssignmentOverwrite;
    let clear_replaced = overwrite || reason == CleanupReason::ExplicitDrop;
    let rebase_children = matches!(
        reason,
        CleanupReason::Return | CleanupReason::Temporary | CleanupReason::LastUse
    );
    let projected_element = indirect_value_place(shape, body, target);
    let target_place_id = target;
    let compound_field = field_projection_index(body, target).is_some();
    let Some((target, base)) = resolved else {
        if overwrite {
            return Err(assumptions::unresolved_selection(
                shape,
                body,
                may,
                must,
                target,
                RefMode::Exclusive,
            ));
        }
        return Err(Rejection::unproven(Requirement::LiveDescriptor));
    };
    // The hidden receiver is a reference to the caller's environment. Its
    // return cleanup ends the invocation, while the captures stay in place.
    if shape.env_parameter() == Some(target) && base.is_none() {
        consume_slot_facts(may, must, target);
        must.insert(MustFact::vacant(target));
        return Ok(());
    }
    // Dropping or overwriting through a shared reference destroys or mutates
    // the referent through a read-only access path.
    if access_path_uses_shared_loan(shape, may, must, target, base) {
        return Err(Rejection::violated(Requirement::WritePermission));
    }
    if slot_initialized(shape, must, target) && outward_frame_loan(shape, may, target).is_some() {
        return Err(Rejection::unproven(Requirement::Generator));
    }
    if projected_element
        && shape.is_element_slot(target)
        && shape.frame_value(target).is_some()
        && slot_initialized(shape, must, target)
        && !release_frame_children(shape, target, may, must)
    {
        return Err(Rejection::unproven(Requirement::Restoration));
    }
    let mut access_exempt = base
        .map(|base| loans_held_by(may, base))
        .unwrap_or_default();
    if projected_element {
        // A write-through destination replaces the old value at the end of
        // its own access path; loans targeting that same subtree are the path
        // being written through, not unrelated external survivors.
        for loan in may.live_loans() {
            if may.targets(loan).any(|slot| {
                slot_is_in_subtree(shape, slot, target) || slot_is_in_subtree(shape, target, slot)
            }) {
                access_exempt.insert(loan);
            }
        }
        // The access path may itself be a reborrow of a parent loan. Writing
        // through the child is still part of the parent's grant, so the whole
        // parent chain is exempt from the external-survivor check.
        loop {
            let mut grew = false;
            for fact in may.iter() {
                if let MayFact::Parent(child, parent) = fact {
                    if access_exempt.contains(child) && access_exempt.insert(*parent) {
                        grew = true;
                    }
                }
            }
            if !grew {
                break;
            }
        }
    }
    let terminal_projection = body
        .place(target_place_id)
        .and_then(|place| place.projections.last().cloned());
    let terminal_is_dereference = matches!(terminal_projection, Some(Projection::Dereference));
    // Like a move, an explicit drop through an element reference leaves
    // a hole on that grant. A direct subscript uses its own index below.
    let borrowed_member = shape.is_row_member(target, target_place_id)
        || (coarse_array_member(shape, body, target_place_id, target)
            && inline_index(&body.places[target_place_id]).is_none());
    if reason == CleanupReason::ExplicitDrop && borrowed_member {
        if let Some(holder) = base {
            if shape.member_kind(target_place_id) == MemberKind::Opaque
                || !member_moves::selected(shape, body, target_place_id, holder)
            {
                return Err(Rejection::missing_transfer());
            }
            let Some(grant) = member_moves::vacancy_grant(
                shape,
                body,
                may,
                must,
                target_place_id,
                target,
                holder,
            ) else {
                return Err(Rejection::unproven(Requirement::Restoration));
            };
            may.insert(MayFact::family_member_moved(
                target,
                FamilyMemberKey::Borrowed(grant, body.id, target_place_id),
            ));
            return Ok(());
        }
    }
    if !overwrite
        && terminal_is_dereference
        && unresolved_array_owner(shape, target)
        && shape.field_value_type(target) != shape.place_value_type(target_place_id)
    {
        return Err(Rejection::missing_transfer());
    }
    let terminal_is_index = matches!(
        terminal_projection,
        Some(Projection::Index(_) | Projection::IndexCursor(_))
    );
    // A field without a prepared slot leaves the selected member incomplete.
    // The field selector alone does not make the write a whole-owner access.
    let dropped_member_field = !overwrite
        && !terminal_is_index
        && body.place(target_place_id).and_then(inline_index).is_some()
        && element_family_base(shape, body, may, must, target_place_id)
            .is_none_or(|array| target == array || !slot_is_in_subtree(shape, target, array));
    // An unresolved member write checks the family's access rights without
    // dropping the array slot. It can still destroy the selected handle.
    if (terminal_is_index || terminal_is_dereference || dropped_member_field)
        && !shape.independent_place(target_place_id)
        && coarse_array_member(shape, body, target_place_id, target)
    {
        if let Some(reason) = cleanup_obligation_failure(shape, body, target, may) {
            return Err(reason.into());
        }
    }
    // An inner array can be a prepared element of its parent while
    // serving as the family for an unprepared index of its own.
    if projected_element
        && (terminal_is_index || dropped_member_field)
        && (!shape.is_element_slot(target)
            || coarse_array_member(shape, body, target_place_id, target))
    {
        // A dynamic (or unexpanded constant) index names one coarse element of
        // an array family. Dropping it must record the consumed member so a
        // later access to the same or an overlapping member is rejected. It
        // must not destroy the whole array.
        let Some(place_data) = body.place(target_place_id) else {
            return Err(Rejection::Explain);
        };
        let Some(position) = place_data
            .projections
            .iter()
            .rposition(|p| matches!(p, Projection::Index(_) | Projection::IndexCursor(_)))
        else {
            return Err(Rejection::Explain);
        };
        let Some((array, view_holder)) =
            indexed_family(shape, body, may, must, place_data, position)
        else {
            // The outer array can belong to the caller. An overwrite of
            // plain data uses that array's grant without vacating its rows.
            if !overwrite || subtree_has_hole(shape, must, may, target) {
                return Err(Rejection::unproven(Requirement::Initialized));
            }
            if shape.is_owned_array_slot(target) && shape.independent_place(target_place_id) {
                return (reference_target_full(shape, must, target)
                    && field_write_authorized(shape, may, must, target, base))
                .then_some(())
                .ok_or_else(|| Rejection::unproven(Requirement::WritePermission));
            }
            if !shape.is_element_family_base(target)
                || !whole_aggregate_full(shape, must, target)
                || !write_authorized(shape, may, must, target, base)
            {
                return Err(Rejection::unproven(Requirement::WritePermission));
            }
            // The exact vacant child is unknown until the paired write.
            // Keep the owner's write authority and discard initialization
            // guarantees that depend on which row the index selected.
            mark_aggregate_partial(shape, must, target);
            for child in shape.field_descendants(target) {
                must.remove(&MustFact::field_full(child));
                must.remove(&MustFact::can_read(child));
                must.remove(&MustFact::can_write(child));
            }
            return Ok(());
        };
        // Indexing a view is authorized by its own holder. For an owned
        // array field reached through `(*r).items[i]`, the family is the
        // field, but the exclusive loan is held by `r`, not the record.
        let holder = view_holder.or(base);
        if overwrite {
            // The lowering drops the old element immediately before writing a
            // replacement. Do not record a hole: the following write installs
            // the element again.
            if field_write_authorized(shape, may, must, array, holder) {
                return Ok(());
            }
            return assumptions::require_disjoint_write(
                shape,
                body,
                (may, must),
                (point, target_place_id),
                (array, holder),
            );
        }
        if view_holder.is_some() && unresolved_array_owner(shape, array) {
            return Err(Rejection::missing_transfer());
        }
        if !member_owner_present(shape, must, array, holder)
            || (!can_take_member(shape, may, must, array, holder)
                && !regions::permits(
                    shape,
                    body,
                    (may, must),
                    (point, target_place_id),
                    (array, holder),
                    regions::Access::Take,
                ))
        {
            return Err(Rejection::unproven(Requirement::Ownership));
        }
        let Some((index_local, is_cursor)) = place_element_index(body, target_place_id) else {
            return Err(Rejection::Explain);
        };
        let offset = view_holder.map_or(Some(0), |slot| shape.view_offset(slot, may));
        let key = member_key(shape, body, place_data, index_local, offset);
        let selection = MemberSelection::new(shape, place_data, key, index_local, is_cursor);
        if selection.conflicts(shape, may, must, array) {
            return Err(Rejection::unproven(Requirement::Initialized));
        }
        selection.vacate(shape, may, must, array);
        return Ok(());
    }
    if slot_is_field(shape, must, target) {
        if !projected_element {
            return drop_field_slot(shape, target, &BTreeSet::new(), clear_replaced, may, must);
        }
        if !field_write_authorized(shape, may, must, target, base) {
            let site = (point, target_place_id);
            if overwrite {
                assumptions::require_disjoint_write(
                    shape,
                    body,
                    (may, must),
                    site,
                    (target, base),
                )?;
            } else if !regions::permits(
                shape,
                body,
                (may, must),
                site,
                (target, base),
                regions::Access::Take,
            ) {
                return Err(Rejection::unproven(Requirement::WritePermission));
            }
        }
        // A member reference can pin the entire array or row view field.
        // Replacing the member leaves the field and its other grants intact.
        if overwrite
            && (coarse_array_member(shape, body, target_place_id, target)
                || shape.is_row_member(target, target_place_id))
        {
            return Ok(());
        }
        return drop_field_slot(shape, target, &access_exempt, clear_replaced, may, must);
    }
    let compound_field = compound_field
        && body
            .place(target_place_id)
            .and_then(|place| shape.direct_local_slot(place.base))
            == Some(target);
    if compound_field && !projected_element {
        // Dropping one record/tuple/variant field does not destroy the coarse
        // aggregate slot. The field store installs the replacement and other
        // fields keep their facts and loans.
        return Ok(());
    }
    if projected_element && (!terminal_is_dereference || overwrite) {
        if !write_authorized(shape, may, must, target, base) {
            return Err(Rejection::unproven(Requirement::WritePermission));
        }
        // A projected field does not destroy the obligations of its siblings.
        // Unresolved fields with their own obligations fail in apply_operation.
        if !terminal_is_dereference {
            return Ok(());
        }
        // A box and its payload share a slot. Replacing the payload must
        // discharge the old value's obligations even when the handle stays.
        // For a coarse member, keep the family present and check any
        // obligation that the selected member might carry.
        let whole_value = shape.is_box_slot(target)
            || (base != Some(target)
                && slot_value_type(shape, body, target)
                    .is_some_and(|ty| Some(ty) == shape.place_value_type(target_place_id)));
        if !whole_value {
            if !shape.independent_place(target_place_id) {
                if let Some(reason) = cleanup_obligation_failure(shape, body, target, may) {
                    return Err(reason.into());
                }
            }
            return Ok(());
        }
    }
    // A whole dereference (`drop *r`) destroys the referent itself. Falling
    // through to the ordinary whole-slot drop records the vacancy for the
    // caller instead of merely checking write authority.

    let mut exempt = base
        .map(|base| loans_held_by(may, base))
        .unwrap_or_default();
    include_parent_loans(may, &mut exempt);
    let is_reference = matches!(
        shape.slot_convention(target),
        Some(crate::analysis::shape::OwnershipConvention::Reference)
    );
    if !is_reference {
        drop_field_children(shape, target, &exempt, clear_replaced, may, must)?;
    }
    if rebase_children && is_reference {
        // Some return paths drop the parameter before the Return terminator.
        // Forward the result while the incoming grant still has a holder.
        if reason == CleanupReason::Return {
            if let Some(result) = shape.direct_local_slot(body.return_local) {
                super::boundary::forward_shared_returns(shape, may, result);
            }
        }
        rebase_returned_child_loans(shape, may, must, target);
    }
    drop_slot(
        shape,
        target,
        &exempt,
        clear_replaced,
        !overwrite,
        may,
        must,
    )
}

/// Repeated construction through an erased signature can nest an environment
/// beyond its prepared schema. Never discard a live capture at that boundary.
fn environment_fits(
    shape: &ContextShape,
    source: SlotId,
    destination: SlotId,
    may: &MaySet,
    must: &MustSet,
) -> bool {
    let fields = shape.env_field_slots(source);
    let available = shape.env_field_slots(destination);
    if fields.len() > available.len() {
        // An empty array satisfies every member's initialization guarantee.
        // Only an actual callable can occupy the corresponding environment.
        let missing = &fields[available.len()..];
        let omitted = |slot| {
            missing
                .iter()
                .any(|&root| shape.is_in_storage_subtree(slot, root))
        };
        if may.iter().any(|fact| match *fact {
            MayFact::Implementation(owner, _) if owner == source => missing
                .iter()
                .any(|&slot| slot_initialized(shape, must, slot)),
            MayFact::Implementation(slot, _) => omitted(slot),
            _ => fact.retained_holder().is_some_and(omitted),
        }) {
            return false;
        }
    }
    fields
        .iter()
        .zip(available)
        .all(|(&field, &child)| environment_fits(shape, field, child, may, must))
}

/// A local coercion to an erased signature can hide a capture's fields
/// before the callable crosses a function boundary. Preserve the same
/// resource paths as the boundary projection.
fn transfer_erased_capture(
    shape: &ContextShape,
    source: SlotId,
    destination: SlotId,
    may: &mut MaySet,
    must: &mut MustSet,
    vacate_source: bool,
) {
    let mut projected = Vec::new();
    for &fact in may.iter() {
        let Some((field, resource)) = fact.captured_resource() else {
            continue;
        };
        if shape.field_base(field) != Some(source) {
            continue;
        }
        projected.push(MayFact::CapturedField(destination, field, resource));
        if !vacate_source {
            projected.extend(holder_fact_at(fact, field, destination, |prior| {
                super::thread::retained_shared_loan(shape, source, field, destination, prior)
            }));
        }
    }
    if vacate_source {
        transfer_erased_holder_facts(shape, may, must, source, destination);
    } else {
        super::thread::summary(shape, may, must, source).introduce(destination, may);
    }
    may.extend(projected);
}

/// A yield moves the value into the caller's Some payload. Match each
/// implementation and its captures by the same paths as an ordinary return.
pub(super) fn move_yielded_value(
    generator: &ContextShape,
    source: SlotId,
    caller: &ContextShape,
    payload: SlotId,
    may: &mut MaySet,
    must: &mut MustSet,
) {
    let pairs = super::boundary::value_pairs(generator, source, caller, payload);
    // Several array members can share one destination. Exclude a variant
    // only if every source excludes it, before moving any ancestor.
    let mut inactive = BTreeMap::new();
    for &(from, to) in &pairs {
        if caller.summary_owner(to).is_some() {
            *inactive.entry(to).or_insert(true) &= inactive_payload(generator, must, from);
        }
    }
    for (from, to) in pairs {
        if generator.is_env_field(from) {
            move_capture(may, must, from, to);
        } else {
            if must.remove(&MustFact::InactivePayload(from)) {
                must.insert(MustFact::InactivePayload(to));
            }
            transfer_holder_facts(may, must, from, to);
        }
    }
    for (slot, absent) in inactive {
        if absent {
            must.insert(MustFact::InactivePayload(slot));
        } else {
            must.remove(&MustFact::InactivePayload(slot));
        }
    }
}

/// Keep obligations and loans on the nearest represented owner. A hidden
/// field cannot confer its implementation or access rights on that owner.
fn retain_erased_resources(
    shape: &ContextShape,
    missing: &[SlotId],
    destination: SlotId,
    may: &mut MaySet,
    vacate_source: bool,
) {
    let retained: Vec<_> = may
        .iter()
        .filter_map(|&fact| {
            let holder = fact.retained_holder()?;
            if !missing
                .iter()
                .any(|&root| shape.is_in_storage_subtree(holder, root))
            {
                return None;
            }
            let moved = holder_fact_at(fact, holder, destination, |_| None)?;
            Some((fact, moved))
        })
        .collect();
    for (old, new) in retained {
        if vacate_source {
            may.remove(&old);
        }
        may.insert(new);
    }
}

/// An erased signature can reserve positions that this callable never
/// uses. At a join they satisfy readiness, but confer no storage access.
pub(super) fn mark_unused_captures(
    from: &ContextShape,
    source: SlotId,
    to: &ContextShape,
    destination: SlotId,
    must: &mut MustSet,
) {
    if from.slot_is_temporary(source)
        && from.env_fields().contains_key(&source)
        && to.summary_owner(destination).is_none()
    {
        let used = from.env_field_slots(source).len();
        for &extra in to.env_field_slots(destination).iter().skip(used) {
            must.extend(to.value_slots(extra).map(MustFact::CaptureReady));
        }
    }
}

fn transfer_env_fields(
    shape: &ContextShape,
    source: SlotId,
    destination: SlotId,
    may: &mut MaySet,
    must: &mut MustSet,
    vacate_source: bool,
) {
    if source == destination {
        return;
    }
    let source_fields = shape.env_field_slots(source).to_vec();
    let destination_fields = shape.env_field_slots(destination).to_vec();
    if source_fields.len() > destination_fields.len() {
        retain_erased_resources(
            shape,
            &source_fields[destination_fields.len()..],
            destination,
            may,
            vacate_source,
        );
    }
    mark_unused_captures(shape, source, shape, destination, must);
    if source_fields.is_empty() || destination_fields.is_empty() {
        return;
    }
    for (source_field, destination_field) in source_fields
        .iter()
        .copied()
        .zip(destination_fields.iter().copied())
    {
        if source_field == destination_field {
            continue;
        }
        transfer_env_fields(
            shape,
            source_field,
            destination_field,
            may,
            must,
            vacate_source,
        );
        if !shape.field_children(source_field).is_empty()
            && shape.field_children(destination_field).is_empty()
        {
            transfer_erased_capture(
                shape,
                source_field,
                destination_field,
                may,
                must,
                vacate_source,
            );
        }
        if vacate_source {
            move_field_tree(shape, may, must, source_field, destination_field);
            // Moving the owner clears its environment. Marking its fields
            // vacant would poison a later closure with fewer captures.
            move_capture(may, must, source_field, destination_field);
            forget_capture_storage(shape, must, source_field);
        } else {
            copy_field_tree(shape, may, must, source_field, destination_field);
            copy_holder_facts(may, source_field, destination_field);
            copy_capture_state(must, source_field, destination_field);
        }
        // Selection can visit several callbacks. A later initialized
        // capture cannot repair an earlier candidate's vacancy.
        if may.contains(&MayFact::initialization(
            destination_field,
            InitAlternative::Vacant,
        )) {
            must.remove(&MustFact::full(destination_field));
            must.remove(&MustFact::CaptureReady(destination_field));
        }
        // The erased signature reserves every possible continuation. Only
        // an actual capture has storage. Readiness alone can mean absence.
        if must.contains(&MustFact::full(destination_field)) {
            for &storage in shape.footprint(destination_field) {
                must.insert(MustFact::valid_storage(storage));
            }
            install_present_field_storage(shape, must, destination_field);
        }
    }
}

fn copy_capture_state(must: &mut MustSet, source: SlotId, destination: SlotId) {
    if must.contains(&MustFact::full(source)) || must.contains(&MustFact::CaptureReady(source)) {
        must.insert(MustFact::CaptureReady(destination));
    } else {
        must.remove(&MustFact::CaptureReady(destination));
    }
    if must.contains(&MustFact::InactivePayload(source)) {
        must.insert(MustFact::InactivePayload(destination));
    } else {
        must.remove(&MustFact::InactivePayload(destination));
    }
    let full = must.contains(&MustFact::full(source));
    let completed = must.contains(&MustFact::FrameCompleted(source));
    let owns = must.contains(&MustFact::owns(source));
    let controls = must.contains(&MustFact::controls_package(source));
    let read = must.contains(&MustFact::can_read(source));
    let write = must.contains(&MustFact::can_write(source));
    let vacant = must.contains(&MustFact::vacant(source));

    if full {
        must.insert(MustFact::full(destination));
        must.remove(&MustFact::vacant(destination));
    }
    if completed {
        must.insert(MustFact::FrameCompleted(destination));
    }
    if owns {
        must.insert(MustFact::owns(destination));
    }
    if controls {
        must.insert(MustFact::controls_package(destination));
    }
    if read {
        must.insert(MustFact::can_read(destination));
    }
    if write {
        must.insert(MustFact::can_write(destination));
    }
    if vacant && !full {
        must.remove(&MustFact::full(destination));
        must.insert(MustFact::vacant(destination));
    }
}

fn move_capture(may: &mut MaySet, must: &mut MustSet, source: SlotId, destination: SlotId) {
    transfer_holder_facts(may, must, source, destination);
    move_enrollments(must, source, destination);
    copy_capture_state(must, source, destination);
    consume_slot_facts(may, must, source);
}

/// Restoring a frame that uses only an external lender is safe between yields.
/// When a yielded child loan ends, its parent internal loan no longer needs an
/// inline address if it carries no target or address requirement. Give the
/// frame's holder (for example an array element or inline frame slot) back its
/// direct access so array growth and movement remain usable.
fn restore_external_frame_holder_access(
    shape: &ContextShape,
    may: &MaySet,
    must: &mut MustSet,
    ending: &BTreeSet<LoanRoleId>,
) {
    for child in ending {
        for fact in may {
            let MayFact::Parent(candidate, parent) = fact else {
                continue;
            };
            if candidate != child || !shape.is_generator_internal_loan(*parent) {
                continue;
            }
            let constrained = may.iter().any(|other| match other {
                MayFact::Targets(loan, _) | MayFact::NeedsAddress(loan, _) => loan == parent,
                _ => false,
            });
            if constrained {
                continue;
            }
            for held in may {
                let MayFact::HeldBy(loan, holder, _) = held else {
                    continue;
                };
                if loan == parent && slot_initialized(shape, must, *holder) {
                    must.insert(MustFact::can_read(*holder));
                    must.insert(MustFact::can_write(*holder));
                }
            }
        }
    }
}

/// Restore read/write authority after a set of loans ended.
///
/// An ended element loan restores its child slot and, when no other live loan
/// targets that array's element family, the parent array's authority as well.
pub(super) fn restore_after_ending_loans(
    shape: &ContextShape,
    may: &MaySet,
    must: &mut MustSet,
    targeted: &BTreeSet<SlotId>,
) {
    let covered = |slot| live_targets(may).any(|root| slot_is_within(shape, slot, root));
    for slot in targeted {
        if !covered(*slot) {
            must.insert(MustFact::can_read(*slot));
            if !shape.is_literal_target(*slot) {
                must.insert(MustFact::can_write(*slot));
            }
            for child in shape.field_descendants(*slot) {
                if must.contains(&MustFact::field_full(child)) && !covered(child) {
                    must.insert(MustFact::can_read(child));
                }
            }
        }
        // A projected field or variant payload can outlive the original
        // element loan. Restore the handle when its last descendant ends.
        let claim = shape
            .field_parent(*slot)
            .filter(|&p| shape.is_claim_slot(p));
        let arrays = std::iter::successors(element_family_root(shape, *slot), |&array| {
            element_family_root(shape, array)
        });
        for parent in claim.into_iter().chain(arrays) {
            if !covered(parent)
                && !live_targets(may).any(|target| slot_is_within(shape, target, parent))
            {
                must.insert(MustFact::can_read(parent));
                must.insert(MustFact::can_write(parent));
            }
        }
    }
}

fn release_frame_children(
    shape: &ContextShape,
    target: SlotId,
    may: &mut MaySet,
    must: &mut MustSet,
) -> bool {
    shape
        .frame_child_slots(target)
        .iter()
        .all(|child| release_holder_loans(shape, may, must, *child))
}

fn drop_slot(
    shape: &ContextShape,
    target: SlotId,
    exempt_loans: &BTreeSet<LoanRoleId>,
    clear_replaced: bool,
    prune_frame_facts: bool,
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    let children = subtree_slots(shape, target);
    if let Some(obligation) = may.iter().find_map(|fact| match fact {
        MayFact::Outstanding(holder, obligation) if children.contains(holder) => Some(obligation),
        _ => None,
    }) {
        return Err(Rejection::unproven(match obligation {
            super::facts::CompletionObligation::Publish => Requirement::Publication,
            _ => Requirement::Join,
        }));
    }
    let target_initialized = slot_initialized(shape, must, target);
    // A residual can move before it is dropped. Follow the domain loan
    // rather than the local that originally received the view.
    for loan in loans_held_by(may, target) {
        let selection = shape.is_selected_row_loan(loan);
        let view = target_initialized
            && shape.is_row_view_slot(target)
            && shape.is_matrix_domain_loan(loan);
        if (!selection && !view) || slot_known_empty(may, target) {
            continue;
        }
        for matrix in loan_targets(may, &[loan]) {
            if let Some(port) = port_of(must, matrix).or_else(|| port_of(must, target)) {
                let marker = MayFact::family_member_moved(matrix, coverage_loss_key(port));
                let surviving = may.iter().any(|fact| {
                    matches!(*fact,
                        MayFact::HeldBy(other, slot, _) if slot != target
                            && shape.is_matrix_domain_loan(other)
                            && may.contains(&MayFact::targets(other, matrix))
                            && slot_may_hold_value(must, slot)
                    )
                });
                if !surviving && shape.is_matrix_slot(matrix) {
                    may.remove(&marker);
                    continue;
                }
                may.insert(marker);
                // A selected row can escape in an aggregate. Its siblings
                // must carry the loss into calls without the matrix slot.
                if selection {
                    for sibling in group_siblings(must, port, &[target, matrix]) {
                        if sibling_has_same_target(may, Some(matrix), sibling) {
                            may.insert(MayFact::family_member_moved(
                                sibling,
                                coverage_loss_key(port),
                            ));
                        }
                    }
                }
            }
        }
    }
    if shape.slot_convention(target) != Some(crate::analysis::shape::OwnershipConvention::Reference)
    {
        for &field in shape.env_field_slots(target) {
            // A captured record can itself own callbacks and references.
            // Release its fields before removing the capture's holder facts.
            drop_field_children(shape, field, exempt_loans, clear_replaced, may, must)?;
            drop_slot(shape, field, exempt_loans, clear_replaced, false, may, must)?;
            forget_capture_storage(shape, must, field);
        }
    }
    // A generator frame stores its locals inline. Destroying the frame destroys
    // those holders too, so external loans held by frame-resident locals end
    // before the whole-frame survivor check. The persistent internal loan and
    // any saved self-borrow are handled by the ordinary descendant rules below.
    if target_initialized && !release_frame_children(shape, target, may, must) {
        return Err(Rejection::unproven(Requirement::Generator));
    }
    let destroyed_region: BTreeSet<_> = children.iter().copied().collect();
    let destroyed = storage_footprint(shape, target, children);

    // A join can lose the full guarantee while retaining a possible holder.
    // Only definite absence rules out the loan on every incoming path.
    let holder_present =
        |holder| slot_may_hold_value(must, shape.summary_owner(holder).unwrap_or(holder));
    if target_initialized {
        let dead_loans = may
            .live_loans()
            .filter(|&loan| {
                !may.holders(loan).any(holder_present)
                    && (may
                        .targets(loan)
                        .any(|slot| destroyed_region.contains(&slot))
                        || may
                            .addresses(loan)
                            .any(|storage| destroyed.contains(&storage)))
            })
            .collect();
        end_loans(may, &dead_loans);
    }

    if shape.is_row_view_slot(target) {
        // Generator children can carry yielded loans that crossed several
        // suspended frames. Once the view itself is being destroyed, any such
        // loan that is not a matrix element child and not a prepared local
        // borrow can no longer be used and is ended with the view.
        let stale = may
            .live_loans()
            .filter(|&loan| {
                !shape.is_matrix_element_loan(loan)
                    && shape.loan_mode(loan).is_none()
                    && may.contains(&MayFact::targets(loan, target))
            })
            .collect();
        end_loans(may, &stale);
    }

    // An external live loan whose address requirement covers the destroyed
    // footprint blocks the drop. A loan held inside the dropped value is an
    // internal dependency and may be ended by the cleanup. Loans that grant
    // the current dereference are the access path, not an external blocker.
    for loan in may.live_loans() {
        if exempt_loans.contains(&loan) {
            continue;
        }
        // Only an initialized value owns the full footprint. In particular,
        // two frame slots can share the same prepared generator body slots.
        // A direct loan on the slot or a field also protects a vacant target.
        let invalidated = if target_initialized {
            may.targets(loan)
                .any(|slot| destroyed_region.contains(&slot) && shape.is_field_slot(slot))
                || may
                    .addresses(loan)
                    .any(|storage| destroyed.contains(&storage))
        } else {
            may.targets(loan).any(|slot| {
                slot_is_within(shape, slot, target) || slot_is_within(shape, target, slot)
            })
        };
        if !invalidated {
            continue;
        }
        let target_frame = shape.is_generator_frame_slot(target);
        // A borrowed caller slot can retain a loan created in this activation.
        // Its owner outlives this cleanup just like any other external holder.
        let external_holder = may.holders(loan).any(|holder| {
            holder_present(holder)
                && !(target_frame
                    && holder != target
                    && !may.contains(&MayFact::targets(loan, target))
                    && shape.is_generator_frame_slot(holder))
                && !holder_inside(shape, target, holder, &destroyed)
        });
        if external_holder {
            return Err(Rejection::Pinned(loan));
        }
    }

    if !release_holder_loans(shape, may, must, target) {
        return Err(Rejection::unproven(Requirement::Restoration));
    }
    // A sibling may keep the same internal loan role alive. The address
    // of the destroyed frame must not constrain a replacement in this slot.
    if let Some(frame) = shape.frame_value(target) {
        for &role in shape.frame_storage_roles(target) {
            may.remove(&MayFact::needs_address(frame.internal, role));
        }
    }

    // Destroying the value invalidates the finite non-loan observations about
    // the target and its prepared structural subtree. Stale cardinality,
    // initialization, implementation, and family-move facts on a replacement
    // value would otherwise survive the store into this slot.
    // Only suspended frames have storage outside the value's own slots.
    let value_slots;
    let destroyed_slots = if shape.frame_values().is_empty() {
        &destroyed_region
    } else {
        value_slots = shape.value_slots(target).collect::<BTreeSet<_>>();
        &value_slots
    };
    for slot in destroyed_slots {
        if shape.is_matrix_slot(*slot) {
            remove_domain_slot_facts(must, *slot);
        }
        let Some(role) = shape.group_role(*slot) else {
            continue;
        };
        let Some(port) = port_of(must, *slot) else {
            continue;
        };
        // Dropping a proven-empty group preserves coverage by the remaining
        // roles. Keep a nonempty or ambiguous role as evidence of a gap.
        if unique_group_slot(shape, must, port, role) == Some(*slot)
            && (cover_mask(must, port) == Some(mask_with_role(GroupMask::empty(), role))
                || (slot_initialized(shape, must, *slot) && empty_split_group(shape, may, *slot)))
        {
            remove_cover_role(must, port, role);
            remove_domain_slot_facts(must, *slot);
        }
    }
    must.retain_details(|fact| {
        !matches!(fact, MustFact::SameSource(left, right) | MustFact::Separate(left, right) | MustFact::ViewRoot(left, right)
        if destroyed_slots.contains(left) || destroyed_slots.contains(right))
    });
    if clear_replaced {
        may.retain(|fact| match fact {
            MayFact::Depends(slot, _)
            | MayFact::Cardinality(slot, _)
            | MayFact::Initialization(slot, _)
            | MayFact::FieldInitialization(slot, _)
            | MayFact::CapturedField(slot, _, _)
            | MayFact::Outstanding(slot, _)
            | MayFact::Implementation(slot, _)
            | MayFact::FamilyMemberMoved(slot, _)
            | MayFact::CursorMemberMoved(slot, _) => !destroyed_slots.contains(slot),
            MayFact::HeldBy(_, holder, _) | MayFact::ViewOffset(_, holder, ..) => {
                !destroyed_slots.contains(holder)
            }
            _ => true,
        });
    } else if shape.callable_locals.contains_key(&target) {
        // Scope cleanup also ends the implementation used as a partition label.
        may.retain(|fact| !matches!(fact, MayFact::Implementation(slot, _) if *slot == target));
    }
    // A destroyed frame's inline body facts are no longer valid. Prune them
    // only for an actual destruction (not an overwrite placeholder) and only
    // when no other live frame instance of the same body can still use the
    // static storage roles.
    if prune_frame_facts && target_initialized && shape.frame_value(target).is_some() {
        let other_live_frame = shape
            .frame_values()
            .keys()
            .any(|slot| *slot != target && slot_initialized(shape, must, *slot));
        if !other_live_frame {
            let slots: BTreeSet<SlotId> = shape
                .frame_storage_subtree_slots(target)
                .into_iter()
                .collect();
            let storages: BTreeSet<StorageRoleId> =
                shape.frame_storage_subtree(target).into_iter().collect();
            must.drop_values(&slots, Some(&storages));
        }
    }
    must.drop_values(destroyed_slots, None);
    // Once a value or holder is destroyed, no surviving fact may name a loan
    // whose holders are all gone. This also removes dependencies on destroyed
    // cells and on loans that no longer exist, so a later check cannot be
    // authorized or blocked by a dead object.
    if target_initialized && !may.is_empty() {
        let destroyed_storage = destroyed_region
            .iter()
            .flat_map(|slot| shape.footprint(*slot).iter().copied())
            .collect();
        prune_destroyed_loan_facts(shape, may, &destroyed_region, &destroyed_storage);
    }
    // An array summary has no independently occupied cell. The array
    // handle alone records whether its storage contains a value.
    if shape.summary_owner(target).is_none() {
        must.insert(MustFact::vacant(target));
    }
    Ok(())
}

/// Remove loan and dependency facts that the destroyed region invalidated.
///
/// A loan is stale when it has no live marker or when every holder lies in the
/// destroyed region. Its `LiveLoan`/`HeldBy`/`Targets`/`NeedsAddress`/
/// `NeedsLifetime`/`Parent`/`RestoreOnEnd` facts are removed together, and a
/// `Depends` fact is removed when it names a destroyed slot, cell, allocation,
/// or a loan that is no longer live. This keeps later movement and drop checks
/// from observing authority that the destruction already consumed.
fn prune_destroyed_loan_facts(
    shape: &ContextShape,
    may: &mut MaySet,
    destroyed_slots: &BTreeSet<SlotId>,
    destroyed_storage: &BTreeSet<StorageRoleId>,
) {
    let live: RoleMask<_> = may.live_loans().collect();
    let surviving: RoleMask<_> = may
        .iter()
        .filter_map(|fact| match *fact {
            MayFact::HeldBy(loan, holder, _)
                if !destroyed_slots.contains(&holder) && live.contains(loan) =>
            {
                Some(loan)
            }
            _ => None,
        })
        .collect();
    let destroyed_allocations: BTreeSet<crate::ids::AllocationRoleId> = destroyed_storage
        .iter()
        .filter_map(|storage| shape.storage_allocation(*storage))
        .collect();
    may.retain(|fact| match *fact {
        MayFact::LiveLoan(loan)
        | MayFact::HeldBy(loan, _, _)
        | MayFact::Targets(loan, _)
        | MayFact::NeedsAddress(loan, _)
        | MayFact::NeedsLifetime(loan, _)
        | MayFact::SuspendsExclusive(loan)
        | MayFact::Suspends(loan, _)
        | MayFact::MemberPath(loan, _)
        | MayFact::ViewOffset(loan, ..)
        | MayFact::DropGuard(loan, _)
        | MayFact::RestoreOnEnd(loan, _) => surviving.contains(loan),
        MayFact::Parent(child, parent) => surviving.contains(child) && surviving.contains(parent),
        MayFact::Depends(slot, target) => {
            if destroyed_slots.contains(&slot) {
                return false;
            }
            match target {
                crate::analysis::facts::DependencyTarget::Loan(loan) => surviving.contains(loan),
                crate::analysis::facts::DependencyTarget::Cell(storage) => {
                    !destroyed_storage.contains(&storage)
                }
                crate::analysis::facts::DependencyTarget::Allocation(allocation) => {
                    !destroyed_allocations.contains(&allocation)
                }
                DependencyTarget::SavedBorrow(_)
                | DependencyTarget::FrameCallback(..)
                | crate::analysis::facts::DependencyTarget::Input(_)
                | crate::analysis::facts::DependencyTarget::CurrentThread
                | crate::analysis::facts::DependencyTarget::ThreadLocalSharing => true,
            }
        }
        _ => true,
    });
}

fn slot_for_place(shape: &ContextShape, body: &TypedBody, place: PlaceId) -> Option<SlotId> {
    let place_data = body.place(place)?;
    shape.slot_for_place(place, place_data)
}

type PlaceSlot = (SlotId, Option<SlotId>);

/// Resolve a place to the slot its *value* lives in.
///
/// Dereferencing a box selects its payload in the same slot. Dereferencing
/// a reference selects its unique loan target. The optional second result
/// identifies the holder that authorizes the access.
pub(super) fn place_slot(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    place: PlaceId,
) -> Option<PlaceSlot> {
    checked_place_slot(shape, body, may, must, place)
        .ok()
        .flatten()
}

/// A missing projection can still have a transfer on the whole family.
/// A missing containing array prevents even a write to an inner cell.
fn checked_place_slot(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    place: PlaceId,
) -> TransferResult<Option<PlaceSlot>> {
    let Some(place_data) = body.place(place) else {
        return Ok(None);
    };
    // A repair resolves its destination through the grant. Other lookups
    // (including destructor selection) cannot see a value at this path.
    if place_data.projections.first() == Some(&Projection::Dereference)
        && member_moves::vacant(body, may, place)
    {
        return Ok(None);
    }
    let mut final_family = None;
    let mut enclosing_family = None;
    // Indexing reads each containing handle, including on an overwrite.
    // The selected element itself can be vacant and accept a replacement.
    for (position, step) in place_data.projections.iter().enumerate() {
        if matches!(
            step,
            Projection::Index(_) | Projection::IndexCursor(_) | Projection::Subslice { .. }
        ) {
            let prefix = crate::mir::Place::new(
                place_data.base,
                place_data.projections[..position].to_vec(),
            );
            let slot = match resolve_place_path(shape, may, must, &prefix) {
                Ok((slot, holder)) => {
                    if place_data.projections[position + 1..].iter().all(|step| {
                        matches!(
                            step,
                            Projection::Field(_)
                                | Projection::TupleField(_)
                                | Projection::VariantPayload(..)
                        )
                    }) {
                        final_family = Some((slot, holder));
                    } else if array_slot(shape, slot)
                        && place_data.projections[position + 1..]
                            .iter()
                            .all(|p| MemberStep::from_projection(p).is_some())
                    {
                        // A dynamic row can hide the inner array. Preserve
                        // the nearest resolved array and its original grant.
                        enclosing_family = Some((slot, holder));
                    }
                    slot
                }
                Err(UnresolvedPlace::InvalidReference) => return Ok(None),
                Err(UnresolvedPlace::Unknown) => continue,
            };
            if shape.slot_convention(slot)
                == Some(crate::analysis::shape::OwnershipConvention::Reference)
                && dereference_target_slot(shape, may, must, slot, Dereference::Reference)
                    == Err(UnresolvedPlace::InvalidReference)
            {
                return Ok(None);
            }
            if shape.is_owned_array_slot(slot)
                && !slot_initialized(shape, must, slot)
                && !(shape.is_field_slot(slot) && field_is_full(shape, must, slot))
            {
                if shape.is_field_slot(slot) {
                    let outcome = if must.contains(&MustFact::field_vacant(slot)) {
                        CheckOutcome::Violated
                    } else {
                        CheckOutcome::Unproven
                    };
                    return Err(FailureReason::new(
                        Code::PartialInitialization,
                        "cannot index an array that may have been moved or dropped",
                    )
                    .with_check(Requirement::Initialized, outcome)
                    .with_declaration(body, place)
                    .with_note("restore the containing array before indexing it")
                    .into());
                }
                return Ok(None);
            }
        }
    }
    Ok(projected_slot(
        shape,
        body,
        (may, must),
        place,
        final_family,
        enclosing_family,
    ))
}

fn projected_slot(
    shape: &ContextShape,
    body: &TypedBody,
    (may, must): (&MaySet, &MustSet),
    place: PlaceId,
    final_family: Option<PlaceSlot>,
    enclosing_family: Option<PlaceSlot>,
) -> Option<PlaceSlot> {
    let place_data = &body.places[place];
    let base = shape.slot_for_place(place, place_data)?;
    let projections = value_projections(shape, place, place_data);
    // A stored reference starts another access path. Resolve through the
    // intermediate field to its loan before checking the final projection.
    if projections
        .windows(2)
        .any(|pair| pair[1] == Projection::Dereference && pair[0] != Projection::Dereference)
    {
        match resolve_place_path(shape, may, must, place_data) {
            Ok(resolved) => return Some(resolved),
            Err(UnresolvedPlace::InvalidReference) => return None,
            // A slice or dynamic index refers to the final sequence.
            // Its grant comes from the stored reference descriptor.
            Err(UnresolvedPlace::Unknown) if final_family.is_some() => return final_family,
            Err(UnresolvedPlace::Unknown) => {}
        }
    }
    let Some(first) = projections
        .iter()
        .position(|step| *step == Projection::Dereference)
    else {
        return Some((base, None));
    };
    let mut holder = base;
    let mut target = base;
    let mut tail = &projections[first..];
    while let [Projection::Dereference, rest @ ..] = tail {
        let index = place_data.projections.len() - tail.len();
        let kind = dereference_kind(shape, place_data, index);
        let next = dereference_target_slot(shape, may, must, target, kind).ok()?;
        // An inner reference has its own grant. A box keeps its owner's
        // slot for the payload, so it preserves the outer grant.
        if kind == Dereference::Reference {
            holder = target;
        }
        target = next;
        tail = rest;
    }
    let Some(steps) = structural_steps(tail) else {
        // A constant member of a borrowed array can have its own prepared
        // fields. Preserve the holder's authority and the selected field's
        // identity for reads, moves, drops and subsequent repairs.
        if let Some((array, grant)) = final_family {
            if let Some(field) = indexed_field_slot(shape, may, place_data, array, grant) {
                return Some((field, grant));
            }
        }
        // The family owns the member facts for both inline and heap arrays.
        // Keep siblings outside the selected family.
        if let Some((array, grant)) = final_family.or(enclosing_family) {
            if array_slot(shape, array) && slot_is_in_subtree(shape, array, target) {
                return Some((array, grant));
            }
        }
        return Some((target, Some(holder)));
    };
    if let Some(resolved) = shape.field_slot_relative(target, &steps) {
        return Some((resolved, Some(holder)));
    }
    if !steps.is_empty() && array_slot(shape, target) {
        let member = members::indexed_grant(shape, body, may, must, holder)
            .filter(|(_, root, _)| *root == target)
            .and_then(|(_, _, known)| known);
        if let Some(field) = member.and_then(|item| shape.field_slot_relative(item, &steps)) {
            return Some((field, Some(holder)));
        }
    }
    // Matrix elements are modeled at row-view granularity, so an element type's
    // declared fields have no prepared child slots. A copyable field read
    // through such a reference can safely use the coarse target: the value is
    // copied out, the access loan remains on the reference holder, and no
    // structural mutation is implied.
    if !steps.is_empty() && shape.place_copyable(place) == Some(true) {
        return Some((target, Some(holder)));
    }
    // An owned field can also use the enclosing array's grant. Its type
    // must exclude resources that need a separate field identity.
    if !steps.is_empty()
        && array_slot(shape, target)
        && shape.independent_place(place)
        && reference_target_full(shape, must, target)
        && !subtree_has_hole(shape, must, may, target)
    {
        return Some((target, Some(holder)));
    }
    None
}

fn structural_steps_after_dereference(place: &crate::mir::Place) -> Option<Vec<FieldStep>> {
    let position = place
        .projections
        .iter()
        .position(|projection| matches!(projection, Projection::Dereference))?;
    structural_steps(&place.projections[position + 1..])
}

fn structural_steps(path: &[Projection]) -> Option<Vec<FieldStep>> {
    path.iter().map(structural_step).collect()
}

fn structural_step(projection: &Projection) -> Option<FieldStep> {
    match *projection {
        Projection::Field(field) => Some(FieldStep::Field(field)),
        Projection::TupleField(index) => Some(FieldStep::Tuple(index)),
        Projection::VariantPayload(variant, index) => {
            Some(FieldStep::VariantPayload(variant, index))
        }
        _ => None,
    }
}

fn slot_value_type(shape: &ContextShape, body: &TypedBody, target: SlotId) -> Option<TypeId> {
    shape.field_value_type(target).or_else(|| {
        shape.direct_locals().iter().find_map(|(local, slot)| {
            (*slot == target)
                .then(|| body.local_type(*local).copied())
                .flatten()
        })
    })
}

fn selects_box_payload(
    shape: &ContextShape,
    body: &TypedBody,
    target: SlotId,
    place: PlaceId,
) -> bool {
    shape.is_box_slot(target)
        && slot_value_type(shape, body, target)
            .zip(shape.place_value_type(place))
            .is_some_and(|(owner, selected)| owner != selected)
}

fn borrow_storage(shape: &ContextShape, target: SlotId, roles: &BorrowRoles) -> Vec<StorageRoleId> {
    if roles.storage.is_empty() {
        shape.footprint(target).to_vec()
    } else {
        roles.storage.clone()
    }
}

fn field_projection_index(body: &TypedBody, place: PlaceId) -> Option<usize> {
    let place = body.place(place)?;
    // A chain of aggregate selectors (record fields, tuple fields, and variant
    // payloads) names one component of the base slot's coarse aggregate. A
    // dereference or index projection instead names storage reached through a
    // reference or an element family, so it keeps the ordinary whole-slot
    // transfer semantics. The terminal component selects the transferred
    // field. Nested payloads such as `Result::Err((restored, error))` produce
    // `[VariantPayload(_, _), TupleField(_)]` and must be treated like a direct
    // field extraction rather than vacating the whole base after the first
    // component.
    let (last, prefix) = place.projections.split_last()?;
    if !prefix.iter().all(|projection| {
        matches!(
            projection,
            Projection::Field(_) | Projection::TupleField(_) | Projection::VariantPayload(_, _)
        )
    }) {
        return None;
    }
    match last {
        Projection::Field(field) => Some(field.raw_u64() as usize),
        Projection::TupleField(index) | Projection::VariantPayload(_, index) => {
            Some(*index as usize)
        }
        _ => None,
    }
}

/// Whether a slot's immediate children are variant payload fields.
fn has_variant_fields(shape: &ContextShape, slot: SlotId) -> bool {
    shape.field_children(slot).iter().any(|child| {
        shape
            .field_path(*child)
            .and_then(|path| path.steps.last())
            .is_some_and(|step| step.variant().is_some())
    })
}

/// The active variant of an aggregate, inferred from definite field facts.
fn active_field_variant(
    shape: &ContextShape,
    must: &MustSet,
    slot: SlotId,
) -> Option<crate::ids::VariantId> {
    let mut active = None;
    for child in shape.field_children(slot) {
        let Some(variant) = shape
            .field_path(*child)
            .and_then(|path| path.steps.last())
            .and_then(|step| step.variant())
        else {
            continue;
        };
        if !must.contains(&MustFact::field_full(*child)) {
            continue;
        }
        match active {
            None => active = Some(variant),
            Some(existing) if existing == variant => {}
            Some(_) => return None,
        }
    }
    active
}

/// The immediate field children required by the currently active shape.
fn required_field_children(shape: &ContextShape, must: &MustSet, slot: SlotId) -> Vec<SlotId> {
    let children = shape.field_children(slot).to_vec();
    // A caller can have prepared more members than a callee left in the
    // array. Restore only the live prefix. A hole in that prefix still fails.
    if shape.is_owned_array_slot(slot) {
        if let Some(length) = append_position(must, slot) {
            return children
                .into_iter()
                .filter(|&child| {
                    shape
                        .element_slot_index(child)
                        .is_none_or(|(_, i)| i < length)
                })
                .collect();
        }
    }
    if !has_variant_fields(shape, slot) {
        return children;
    }
    let Some(active) = active_field_variant(shape, must, slot) else {
        return Vec::new();
    };
    children
        .into_iter()
        .filter(|child| {
            shape
                .field_path(*child)
                .and_then(|path| path.steps.last())
                .and_then(|step| step.variant())
                == Some(active)
        })
        .collect()
}

/// Whether a variant carrier with no selected payload evidence is itself
/// definitely present.
///
/// A unit variant has no payload fields, so no field fact can name its active
/// variant. When the carrier is definitely present and carries no payload
/// facts at all, there are no missing payload fields to require. A carrier
/// with payload facts is handled by [`required_field_children`] instead; an
/// unresolved payload variant still has no complete active field set and stays
/// unknown.
fn carrier_self_present(shape: &ContextShape, must: &MustSet, slot: SlotId) -> bool {
    if shape.is_field_slot(slot) || must.contains(&MustFact::field_full(slot)) {
        field_is_full(shape, must, slot)
    } else {
        must.contains(&MustFact::full(slot))
    }
}

/// Whether every required child field (recursively) is definitely full.
fn all_required_fields_full(shape: &ContextShape, must: &MustSet, slot: SlotId) -> bool {
    if shape.field_children(slot).is_empty() {
        return true;
    }
    let required = required_field_children(shape, must, slot);
    if required.is_empty() && has_variant_fields(shape, slot) {
        let has_field_facts = shape.field_descendants(slot).iter().any(|child| {
            must.contains(&MustFact::field_full(*child))
                || must.contains(&MustFact::field_vacant(*child))
        });
        if has_field_facts {
            // Payload fields exist but none is definitely full: the active
            // variant is unresolved or a known payload was partially moved.
            return false;
        }
        // No payload evidence at all. A present carrier is then a unit variant
        // (or a coarse whole payload package) with no missing child fields.
        return carrier_self_present(shape, must, slot);
    }
    required.iter().all(|child| {
        field_is_full(shape, must, *child) && all_required_fields_full(shape, must, *child)
    })
}

/// Whether a whole aggregate slot is definitely full.
///
/// The explicit whole `Full` guarantee remains the primary fact. A shaped
/// aggregate additionally requires every required child field. An enum with no
/// field evidence keeps the explicit whole guarantee: entry parameters may be
/// any variant and are represented by the whole package alone.
fn whole_aggregate_full(shape: &ContextShape, must: &MustSet, slot: SlotId) -> bool {
    if shape.field_children(slot).is_empty() {
        return must.contains(&MustFact::full(slot));
    }
    let descendants = shape.field_descendants(slot);
    if descendants
        .iter()
        .any(|field| must.contains(&MustFact::field_vacant(*field)))
    {
        return false;
    }
    if !must.contains(&MustFact::full(slot)) {
        // A matched enum keeps the active variant payload authoritative even
        // when a write through a reborrowed payload temporarily dropped the
        // whole-slot guarantee. An explicit vacant field still rejects.
        return has_variant_fields(shape, slot)
            && descendants
                .iter()
                .any(|field| must.contains(&MustFact::field_full(*field)));
    }
    if has_variant_fields(shape, slot) && active_field_variant(shape, must, slot).is_none() {
        return true;
    }
    let has_field_facts = descendants
        .iter()
        .any(|field| must.contains(&MustFact::field_full(*field)));
    if !has_field_facts {
        // A whole aggregate may cross a generic or call boundary with only its
        // package facts. The explicit whole `Full` guarantee is authoritative
        // until per-field facts are introduced.
        return true;
    }
    all_required_fields_full(shape, must, slot)
}

/// Whether a whole aggregate field value is definitely full.
pub(super) fn field_aggregate_full(shape: &ContextShape, must: &MustSet, field: SlotId) -> bool {
    if !field_is_full(shape, must, field) {
        return false;
    }
    let descendants = shape.field_descendants(field);
    let has_child_facts = descendants.iter().any(|child| {
        must.contains(&MustFact::field_full(*child))
            || must.contains(&MustFact::field_vacant(*child))
    });
    !has_child_facts || all_required_fields_full(shape, must, field)
}

/// Whether a slot is a field slot in this shape or is known to be one from a
/// caller aggregate that crossed a reference boundary.
fn slot_is_field(shape: &ContextShape, must: &MustSet, slot: SlotId) -> bool {
    shape.is_field_slot(slot)
        || must.contains(&MustFact::field_full(slot))
        || must.contains(&MustFact::field_vacant(slot))
}

fn retain_empty_box(shape: &ContextShape, must: &mut MustSet, slot: SlotId, payload: PlaceId) {
    must.insert(MustFact::owns(slot));
    if let Some(ty) = shape.place_value_type(payload) {
        must.insert(MustFact::VacantPayload(slot, ty));
    }
}

/// The outer handle survives a payload move. A nested handle survives
/// only when the vacancy lies strictly below it in the same box chain.
fn box_handle_present(shape: &ContextShape, must: &MustSet, slot: SlotId, owner: TypeId) -> bool {
    if slot_initialized(shape, must, slot) || field_is_full(shape, must, slot) {
        return true;
    }
    if !must.contains(&MustFact::owns(slot)) {
        return false;
    }
    let Some(chain) = shape.box_chain(slot) else {
        return false;
    };
    match chain.iter().position(|&ty| ty == owner) {
        Some(0) => true,
        Some(index) => chain[index + 1..]
            .iter()
            .any(|&ty| must.contains(&MustFact::VacantPayload(slot, ty))),
        None => false,
    }
}

fn owns_empty_box(shape: &ContextShape, must: &MustSet, slot: SlotId) -> bool {
    shape.is_box_slot(slot)
        && must.contains(&MustFact::owns(slot))
        && (must.contains(&MustFact::vacant(slot)) || must.contains(&MustFact::field_vacant(slot)))
}

fn slot_initialized(shape: &ContextShape, must: &MustSet, slot: SlotId) -> bool {
    if shape.is_owned_array_slot(slot)
        && must.contains(&MustFact::owns(slot))
        && !must.contains(&MustFact::vacant(slot))
    {
        return true;
    }
    if slot_is_field(shape, must, slot) {
        must.contains(&MustFact::field_full(slot))
    } else {
        must.contains(&MustFact::full(slot))
    }
}

pub(super) fn slot_may_hold_value(must: &MustSet, slot: SlotId) -> bool {
    !must.contains(&MustFact::vacant(slot))
        && !must.contains(&MustFact::field_vacant(slot))
        && !must.contains(&MustFact::InactivePayload(slot))
}

pub(super) fn slot_owns(shape: &ContextShape, must: &MustSet, slot: SlotId) -> bool {
    // An exclusive argument can control a nested record without owning its
    // enclosing object. Its authority covers that record's descendants.
    std::iter::successors(Some(slot), |&field| shape.field_parent(field)).any(|owner| {
        must.contains(&MustFact::owns(owner)) || must.contains(&MustFact::controls_package(owner))
    })
}

/// Whether a field value is definitely present.
///
/// A concrete `FieldFull` is authoritative. When a whole enum or intrinsic
/// aggregate crosses a boundary without per-variant field facts, an explicit
/// whole `Full` guarantee stands in for the selected variant's payload. A
/// partially moved aggregate has already lost its whole `Full` guarantee, so
/// the fallback cannot re-admit a field that was moved out.
fn field_is_full(shape: &ContextShape, must: &MustSet, field: SlotId) -> bool {
    if must.contains(&MustFact::field_full(field)) {
        return true;
    }
    // An initialized array handle cannot confer presence on a prepared
    // position past the end of a shortened allocation.
    if must.contains(&MustFact::field_vacant(field)) || absent_member(shape, must, field) {
        return false;
    }
    if let Some(parent) = shape.field_parent(field) {
        // A parent aggregate that already carries per-field facts is partially
        // tracked. A child with no fact of its own is then unknown, not
        // implicitly full: assuming it full would let a join of a moved child
        // and an intact sibling re-admit moved storage. Only a parent without
        // any per-child evidence may stand in for its whole subtree (the
        // coarse boundary-crossing package case).
        let parent_has_field_facts = shape.field_descendants(parent).iter().any(|descendant| {
            must.contains(&MustFact::field_full(*descendant))
                || must.contains(&MustFact::field_vacant(*descendant))
        });
        if shape.is_field_slot(parent) && !parent_has_field_facts {
            return field_is_full(shape, must, parent);
        }
    }
    shape
        .field_base(field)
        .is_some_and(|base| must.contains(&MustFact::full(base)))
}

fn field_read_authorized(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    field: SlotId,
    holder: Option<SlotId>,
) -> bool {
    read_authorized(shape, may, must, field, holder)
        || shape
            .field_base(field)
            .is_some_and(|base| read_authorized(shape, may, must, base, holder))
}

fn install_field_storage(shape: &ContextShape, must: &mut MustSet, root: SlotId) {
    for field in std::iter::once(root).chain(shape.field_descendants(root)) {
        for storage in shape.footprint(field) {
            must.insert(MustFact::valid_storage(*storage));
        }
    }
}

fn install_present_field_storage(shape: &ContextShape, must: &mut MustSet, root: SlotId) {
    for field in shape.field_descendants(root) {
        if must.contains(&MustFact::field_full(field)) {
            for storage in shape.footprint(field) {
                must.insert(MustFact::valid_storage(*storage));
            }
        }
    }
}

fn mark_field_present(must: &mut MustSet, field: SlotId) {
    must.remove(&MustFact::InactivePayload(field));
    must.remove(&MustFact::field_vacant(field));
    must.insert(MustFact::field_full(field));
}

fn install_field_full(must: &mut MustSet, field: SlotId) {
    mark_field_present(must, field);
    must.insert(MustFact::can_read(field));
}

fn install_field_vacant(must: &mut MustSet, field: SlotId) {
    set_shared_origin(must, field, None);
    must.remove(&MustFact::InactivePayload(field));
    must.remove(&MustFact::field_full(field));
    must.remove(&MustFact::owns(field));
    must.remove(&MustFact::can_read(field));
    must.remove(&MustFact::can_write(field));
    must.insert(MustFact::field_vacant(field));
}

/// Remove every field-initialization fact in a subtree.
pub(super) fn clear_field_tree(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &mut MustSet,
    root: SlotId,
) {
    let descendants: BTreeSet<SlotId> = shape.field_descendants(root).into_iter().collect();
    for field in &descendants {
        set_array_emptiness(shape, must, *field, |_| false);
        set_shared_origin(must, *field, None);
        must.remove(&MustFact::InactivePayload(*field));
        must.remove(&MustFact::field_full(*field));
        must.remove(&MustFact::field_vacant(*field));
        must.remove(&MustFact::can_read(*field));
        must.remove(&MustFact::can_write(*field));
    }
    // A nested aggregate is also a carrier. A partial move records
    // Initialization on each ancestor, including these field slots.
    may.retain(|fact| {
        !matches!(fact, MayFact::FieldInitialization(slot, _) | MayFact::Initialization(slot, _)
            if descendants.contains(slot))
    });
}

fn copy_field_tree(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &mut MustSet,
    source: SlotId,
    destination: SlotId,
) {
    for (source_field, destination_field) in shape.field_pairs(source, destination) {
        if source_field == destination_field {
            continue;
        }
        if must.contains(&MustFact::InactivePayload(source_field)) {
            must.insert(MustFact::InactivePayload(destination_field));
        }
        copy_holder_facts(may, source_field, destination_field);
        copy_family_move_facts(may, source_field, destination_field);
        transfer_env_fields(shape, source_field, destination_field, may, must, false);
        if must.contains(&MustFact::field_full(source_field)) {
            install_field_full(must, destination_field);
            if must.contains(&MustFact::can_write(source_field)) {
                must.insert(MustFact::can_write(destination_field));
            }
        } else if must.contains(&MustFact::field_vacant(source_field)) {
            install_field_vacant(must, destination_field);
        }
    }
}

fn move_field_tree(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &mut MustSet,
    source: SlotId,
    destination: SlotId,
) {
    // Start with no possible tags only when the loop below projects every
    // index. A box can have summary slots but hold its loans on the handle.
    // Such a move gives no evidence that a particular payload is absent.
    let children = shape.field_children(source);
    let project_members = shape.is_owned_array_slot(destination);
    if !children.is_empty()
        && project_members
        && shape.element_summaries(destination).is_some()
        && shape
            .fixed_array_length(source)
            .or_else(|| append_position(must, source))
            == Some(children.len() as u64)
    {
        members::exclude_payloads(shape, must, destination);
    }
    for &source_field in children {
        let Some(step) = shape
            .field_path(source_field)
            .and_then(|path| path.steps.last())
        else {
            continue;
        };
        let Some(destination_field) = shape.field_child(destination, *step) else {
            // A straight-line prefix can have precise member slots even
            // after a loop made the final array length unknown. A move
            // must bring that prefix along with the unindexed suffix.
            if step.element().is_some() && project_members {
                transfer_erased_holder_facts(shape, may, must, source_field, destination);
                transfer_env_fields(shape, source_field, destination, may, must, true);
                install_field_vacant(must, source_field);
            } else if shape.is_env_field(shape.field_base(destination).unwrap_or(destination)) {
                retain_erased_resources(shape, &[source_field], destination, may, true);
            }
            continue;
        };
        if source_field == destination_field {
            continue;
        }
        if must.remove(&MustFact::InactivePayload(source_field)) {
            must.insert(MustFact::InactivePayload(destination_field));
        }
        transfer_holder_facts(may, must, source_field, destination_field);
        transfer_family_move_facts(may, source_field, destination_field);
        transfer_env_fields(shape, source_field, destination_field, may, must, true);
        let full = must.contains(&MustFact::field_full(source_field));
        let write = must.contains(&MustFact::can_write(source_field));
        if full {
            install_field_full(must, destination_field);
            if write {
                must.insert(MustFact::can_write(destination_field));
            }
            install_field_vacant(must, source_field);
            remove_domain_slot_facts(must, source_field);
        } else if must.contains(&MustFact::field_vacant(source_field)) {
            install_field_vacant(must, destination_field);
        }
        move_field_tree(shape, may, must, source_field, destination_field);
        move_array_emptiness(shape, must, source_field, destination_field);
    }
}

/// Moving part of a payload leaves its allocation handle in place.
/// Arrays also retain read access to ranges outside the vacancy.
fn mark_aggregate_partial(shape: &ContextShape, must: &mut MustSet, slot: SlotId) {
    must.remove(&MustFact::full(slot));
    must.remove(&MustFact::CaptureReady(slot));
    if !shape.is_owned_array_slot(slot) && !shape.is_box_slot(slot) {
        must.remove(&MustFact::owns(slot));
    }
    if !array_slot(shape, slot) {
        must.remove(&MustFact::can_read(slot));
    }
}

/// Mark every ancestor of a field as no longer whole-full.
pub(super) fn mark_ancestors_partial(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &mut MustSet,
    field: SlotId,
) {
    let mut current = shape.field_parent(field);
    while let Some(parent) = current {
        if !shape.field_children(parent).is_empty() {
            // A call-returned aggregate may carry only the whole-slot `Full`
            // guarantee. When one component is then vacated, the untouched
            // siblings are still known present. Materialize that skeleton
            // before dropping the parent's whole guarantee. A parent that
            // already has per-field facts is partially tracked, so its silent
            // children stay unknown.
            let was_full = must.contains(&MustFact::full(parent));
            let has_other_field_facts = shape.field_descendants(parent).iter().any(|child| {
                if slot_is_within(shape, *child, field) || slot_is_within(shape, field, *child) {
                    return false;
                }
                must.contains(&MustFact::field_full(*child))
                    || must.contains(&MustFact::field_vacant(*child))
            });
            if was_full && !has_other_field_facts && !has_variant_fields(shape, parent) {
                for child in shape.field_descendants(parent) {
                    if slot_is_within(shape, child, field) || slot_is_within(shape, field, child) {
                        continue;
                    }
                    if !must.contains(&MustFact::field_full(child))
                        && !must.contains(&MustFact::field_vacant(child))
                    {
                        install_field_full(must, child);
                    }
                }
            }
            mark_aggregate_partial(shape, must, parent);
            may.insert(MayFact::initialization(parent, InitAlternative::Vacant));
        }
        current = shape.field_parent(parent);
    }
}

/// Recompute whole-full guarantees after a field is installed.
fn refresh_ancestors_full(
    shape: &ContextShape,
    may: &mut MaySet,
    must: &mut MustSet,
    field: SlotId,
) {
    let mut current = shape.field_parent(field);
    while let Some(parent) = current {
        if !shape.field_children(parent).is_empty() {
            if all_required_fields_full(shape, must, parent) {
                if !shape.is_field_slot(parent) {
                    must.remove(&MustFact::vacant(parent));
                    must.insert(MustFact::full(parent));
                    must.insert(MustFact::owns(parent));
                } else if !shape.is_owned_array_slot(parent)
                    && !shape.is_box_slot(parent)
                    && !has_variant_fields(shape, parent)
                {
                    // The children define the entire inline value. They
                    // cannot construct an allocation handle or an enum tag.
                    mark_field_present(must, parent);
                    for &storage in shape.footprint(parent) {
                        must.insert(MustFact::valid_storage(storage));
                    }
                }
                // A repaired record can be read independently of a still-vacant
                // sibling. Restoring a child does not end an outstanding loan.
                let borrowed = live_targets(may).any(|target| {
                    slot_is_within(shape, parent, target)
                        || (shape.is_element_slot(target)
                            && shape.field_parent(target) == Some(parent))
                });
                if !borrowed && slot_initialized(shape, must, parent) {
                    must.insert(MustFact::can_read(parent));
                    if shape.writable_slots().contains(&parent)
                        && !must.contains(&MustFact::can_write(parent))
                        && !access_conflicts_with_child_loan(shape, may, must, parent, None, true)
                    {
                        must.insert(MustFact::can_write(parent));
                    }
                }
                may.remove(&MayFact::initialization(parent, InitAlternative::Vacant));
            } else {
                must.remove(&MustFact::full(parent));
                may.insert(MayFact::initialization(parent, InitAlternative::Vacant));
            }
        }
        current = shape.field_parent(parent);
    }
}

/// Drop one field and its present descendants.
fn drop_field_slot(
    shape: &ContextShape,
    field: SlotId,
    exempt: &BTreeSet<LoanRoleId>,
    clear_replaced: bool,
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    drop_field_children(shape, field, exempt, clear_replaced, may, must)?;
    if slot_may_hold_value(must, field) {
        drop_slot(shape, field, exempt, clear_replaced, false, may, must)?;
    }
    must.remove(&MustFact::vacant(field));
    install_field_vacant(must, field);
    mark_ancestors_partial(shape, may, must, field);
    Ok(())
}

/// Drop the present fields of a whole aggregate before the base value.
/// The grant used to replace *r authorizes the same cleanup in its fields.
fn drop_field_children(
    shape: &ContextShape,
    slot: SlotId,
    exempt: &BTreeSet<LoanRoleId>,
    clear_replaced: bool,
    may: &mut MaySet,
    must: &mut MustSet,
) -> TransferResult<()> {
    for field in shape.field_descendants_postorder(slot) {
        if must.contains(&MustFact::field_full(field)) {
            drop_slot(shape, field, exempt, clear_replaced, false, may, must)?;
            must.remove(&MustFact::vacant(field));
            install_field_vacant(must, field);
        } else if may
            .iter()
            .any(|fact| matches!(fact, MayFact::HeldBy(_, holder, _) if *holder == field))
            && !release_holder_loans(shape, may, must, field)
        {
            // An unknown variant can hold a reference on some incoming paths.
            // Destroying its owner releases the field on all of them.
            return Err(Rejection::unproven(Requirement::Restoration));
        }
    }
    Ok(())
}

/// Extend a loan set with every live parent loan in its grant chain.
pub(super) fn include_parent_loans(may: &MaySet, loans: &mut BTreeSet<LoanRoleId>) {
    let mut pending: Vec<_> = loans.iter().copied().collect();
    while let Some(child) = pending.pop() {
        for parent in may.parents(child) {
            if loans.insert(parent) {
                pending.push(parent);
            }
        }
    }
}

/// Whether the frame's persistent internal loan authorizes another resume.
///
/// The internal loan need not target the frame root: a frame with no internal
/// self-borrow has no address requirement. It is still the retained receiver
/// capability that permits `resume(&mut frame)` after a suspension.
fn has_persistent_frame_loan(shape: &ContextShape, may: &MaySet, slot: SlotId) -> bool {
    let schema = shape
        .frame_value(slot)
        .or_else(|| shape.frame_value_owner(slot));
    if let Some(schema) = schema {
        if may.contains(&MayFact::live_loan(schema.internal))
            && may.iter().any(|fact| {
                matches!(
                    fact,
                    MayFact::HeldBy(loan, holder, _)
                        if *loan == schema.internal && *holder == slot
                )
            })
        {
            return true;
        }
    }
    // A frame stored in an owned-array element keeps the reserved internal
    // loan directly on the array/base or element slot. The prepared schema
    // lookup above only names a direct frame local, so also recognize the
    // frame capability by its loan origin.
    may.iter().any(|fact| {
        matches!(
            fact,
            MayFact::HeldBy(loan, holder, _)
                if *holder == slot
                    && shape.is_generator_internal_loan(*loan)
                    && may.contains(&MayFact::live_loan(*loan))
        )
    })
}

fn has_self_loan(may: &MaySet, slot: SlotId) -> bool {
    may.iter().any(|fact| match fact {
        MayFact::HeldBy(loan, holder, _) if *holder == slot => may.iter().any(|target| {
            matches!(target, MayFact::Targets(candidate, target) if candidate == loan && *target == slot)
        }),
        _ => false,
    })
}

pub(super) fn remove_loan_holder(may: &mut MaySet, loan: LoanRoleId, holder: SlotId) {
    let starts: Vec<_> = view_snapshots(may, loan, holder).collect();
    for (scope, start) in starts {
        may.remove(&MayFact::ViewOffset(loan, holder, scope, start));
    }
    let first = MayFact::held_by(loan, holder);
    while let Some(fact @ MayFact::HeldBy(l, h, _)) = may.range(first..).next().copied() {
        if (l, h) != (loan, holder) {
            break;
        }
        may.remove(&fact);
    }
}

pub(super) fn loans_held_by(may: &MaySet, slot: SlotId) -> BTreeSet<LoanRoleId> {
    may.iter()
        .filter_map(|fact| match fact {
            MayFact::HeldBy(loan, holder, _) if *holder == slot => Some(*loan),
            _ => None,
        })
        .collect()
}

fn loans_targeting(may: &MaySet, slot: SlotId) -> BTreeSet<LoanRoleId> {
    may.iter()
        .filter_map(|fact| match fact {
            MayFact::Targets(loan, target) | MayFact::Suspends(loan, target) if *target == slot => {
                Some(*loan)
            }
            _ => None,
        })
        .collect()
}

fn self_loans_held_by(may: &MaySet, slot: SlotId) -> BTreeSet<LoanRoleId> {
    let held = loans_held_by(may, slot);
    held.into_iter()
        .filter(|loan| {
            may.iter().any(|fact| {
                matches!(fact, MayFact::Targets(candidate, target) if candidate == loan && *target == slot)
            })
        })
        .collect()
}

/// Whether a reference value carries a live loan into a generator frame and
/// is being stored into an aggregate container. Such a yielded item would
/// outlive the suspended frame if the container survives.
fn yielded_reference_escape(shape: &ContextShape, may: &MaySet, source: SlotId) -> bool {
    if !matches!(
        shape.slot_convention(source),
        Some(crate::analysis::shape::OwnershipConvention::Reference)
    ) {
        return false;
    }
    for fact in may {
        let MayFact::HeldBy(loan, holder, _) = fact else {
            continue;
        };
        if *holder == source
            && may.contains(&MayFact::live_loan(*loan))
            && may.targets(*loan).any(|target| {
                shape
                    .generator_frame_slots()
                    .iter()
                    .any(|&frame| target != frame && slot_is_in_subtree(shape, target, frame))
            })
        {
            return true;
        }
    }
    false
}

/// A prepared slot can represent the handle and the payload it owns.
/// Compare the final borrowed type with the type of that handle. An index
/// or dereference before the field selector can belong to an outer owner.
fn selects_handle_payload(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    loan: LoanRoleId,
    slot: SlotId,
) -> bool {
    if let Some(source) = local_borrow_source(shape, body, loan) {
        let owner = shape
            .array_type(slot)
            .or_else(|| shape.box_chain(slot)?.first().copied())
            .or_else(|| slot_value_type(shape, body, slot));
        if let Some((owner, selected)) = owner.zip(shape.place_value_type(source)) {
            return owner != selected;
        }
    }
    // A returned grant can lack a local borrow site and a known index.
    // Check every current holder before ruling out the handle address.
    let mut holders = may
        .iter()
        .filter_map(|fact| match *fact {
            MayFact::HeldBy(id, holder, _) if id == loan => Some(holder),
            _ => None,
        })
        .peekable();
    if holders.peek().is_some()
        && holders.all(|holder| shape.non_handle_references.contains(&holder))
    {
        return true;
    }
    shape.selects_array_payload(loan, slot)
        || is_split_at_output_loan(shape, loan)
        || shape
            .loan_origin(loan)
            .and_then(|origin| shape.loan_origin_site(origin))
            .is_some_and(|site| {
                matches!(
                    site,
                    crate::analysis::shape::LoanOriginSite::MatrixRole { .. }
                )
            })
}

/// Transfer loans that follow separately allocated storage. Every possible
/// target inside the moved value must be behind a handle. A loan of the
/// handle cell itself still pins the source, including in nested records.
fn movable_payload_loans(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    root: SlotId,
) -> BTreeSet<LoanRoleId> {
    let members: BTreeSet<_> = subtree_slots(shape, root).into_iter().collect();
    let handle = |slot| shape.is_box_slot(slot) || shape.is_owned_array_slot(slot);
    if !members.iter().copied().any(handle) {
        return BTreeSet::new();
    }
    let inline: BTreeSet<_> = storage_subtree(shape, root, |slot| !handle(slot))
        .into_iter()
        .collect();
    may.live_loans()
        .filter(|&loan| {
            let mut follows = false;
            for target in may.targets(loan) {
                if !members.contains(&target) {
                    continue;
                }
                if inline.contains(&target)
                    && !(handle(target) && selects_handle_payload(shape, body, may, loan, target))
                {
                    return false;
                }
                follows = true;
            }
            follows
        })
        .collect()
}

/// Whether a value subtree contains a generator frame or frame payload.
///
/// An aggregate that merely has write authority is not the same as a plain
/// pending value: moving it relocates any suspended frame stored inline, so the
/// frame-specific external/internal loan rules still apply.
fn subtree_contains_generator_frame(shape: &ContextShape, root: SlotId) -> bool {
    subtree_slots(shape, root).into_iter().any(|slot| {
        shape.is_generator_frame_slot(slot)
            || shape.frame_value(slot).is_some()
            || shape.frame_value_owner(slot).is_some()
    })
}

/// Self-held loans that a pending value construction or store may carry.
/// A frame that still has direct write authority has not been suspended
/// externally yet, so its internal and saved self-borrows all move together.
fn movable_self_loans(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    slot: SlotId,
) -> BTreeSet<LoanRoleId> {
    if shape.is_box_slot(slot) {
        // Moving the handle does not relocate the payload, so generator
        // internal, yielded, and saved self-borrow loans travel with it. An
        // ordinary source borrow of the payload still pins the handle.
        let mut exempt = self_loans_held_by(may, slot);
        let mut frame_owned: BTreeSet<LoanRoleId> = may
            .live_loans()
            .filter(|loan| shape.is_generator_internal_loan(*loan))
            .collect();
        loop {
            let mut grew = false;
            for fact in may {
                if let MayFact::Parent(child, parent) = fact {
                    if frame_owned.contains(parent)
                        && may.contains(&MayFact::live_loan(*child))
                        && frame_owned.insert(*child)
                    {
                        grew = true;
                    }
                }
            }
            if !grew {
                break;
            }
        }
        let handle_storage = shape.footprint(slot);
        for loan in may.live_loans() {
            if frame_owned.contains(&loan) {
                exempt.insert(loan);
                continue;
            }
            if !may.contains(&MayFact::targets(loan, slot)) {
                // The loan is aimed at payload storage or an external lender.
                // Moving the handle relocates only the handle cell, so the
                // loan stays valid unless it requires the handle storage
                // itself to remain put.
                if !may
                    .addresses(loan)
                    .any(|storage| handle_storage.contains(&storage))
                {
                    exempt.insert(loan);
                }
                continue;
            }
            let ordinary_borrow = shape
                .loan_origin(loan)
                .and_then(|origin| shape.loan_origin_site(origin))
                .is_some_and(|site| {
                    matches!(site, crate::analysis::shape::LoanOriginSite::Borrow(_))
                });
            if !ordinary_borrow {
                exempt.insert(loan);
            }
        }
        exempt
    } else if must.contains(&MustFact::frame_completed(slot))
        || (!subtree_contains_generator_frame(shape, slot)
            && !(shape.is_generator_frame_slot(slot)
                || shape.frame_value(slot).is_some()
                || shape.frame_value_owner(slot).is_some())
            && must.contains(&MustFact::can_write(slot)))
    {
        self_loans_held_by(may, slot)
    } else {
        // A suspended inline frame keeps its internal and saved self-borrows
        // as address requirements: moving the frame would relocate its
        // payload. Loans aimed outside the frame are external lenders. They
        // stay tied to their caller storage even when a reborrow through a
        // frame-resident reference records a local holder address, so they do
        // not pin the frame's inline cells.
        let mut exempt = BTreeSet::new();
        let mut internal_children: BTreeMap<LoanRoleId, BTreeSet<LoanRoleId>> = BTreeMap::new();
        for fact in may {
            if let MayFact::Parent(child, parent) = fact {
                internal_children.entry(*parent).or_default().insert(*child);
            }
        }
        for loan in may.live_loans() {
            let mut has_target = false;
            let mut targets_frame = false;
            let mut pending = vec![loan];
            let mut seen = BTreeSet::new();
            while let Some(candidate) = pending.pop() {
                if !seen.insert(candidate) {
                    continue;
                }
                for fact in may {
                    if let MayFact::Targets(target_loan, target) = fact {
                        if *target_loan == candidate {
                            has_target = true;
                            if *target == slot || shape.is_in_storage_subtree(*target, slot) {
                                // The reserved internal loan targets the frame
                                // value itself so it can be retargeted when the
                                // frame moves. That structural self-target is
                                // not a saved child self-borrow.
                                let structural_frame_target = candidate == loan
                                    && shape.is_generator_internal_loan(loan)
                                    && (shape.is_generator_frame_slot(*target)
                                        || shape.frame_value(*target).is_some());
                                if !structural_frame_target
                                    && !saved_in_stationary_frame(
                                        shape, may, slot, candidate, *target,
                                    )
                                {
                                    targets_frame = true;
                                }
                            }
                        }
                    }
                }
                if let Some(children) = internal_children.get(&candidate) {
                    pending.extend(children.iter().copied());
                }
            }
            if shape.is_generator_internal_loan(loan) {
                // A sibling can finish and release the shared body-local
                // child loan while this instance still needs its address.
                let pinned = shape.frame_values().iter().any(|(&frame, schema)| {
                    schema.internal == loan
                        && !shape.is_box_slot(frame)
                        && shape.is_in_storage_subtree(frame, slot)
                        && shape
                            .frame_storage_roles(frame)
                            .iter()
                            .any(|&role| may.contains(&MayFact::needs_address(loan, role)))
                });
                if !targets_frame && !pinned {
                    exempt.insert(loan);
                }
            } else if has_target && !targets_frame {
                exempt.insert(loan);
            }
        }
        exempt
    }
}

/// Whether `candidate` is `root` or one of its prepared field/element or
/// closure-environment descendants.
fn slot_is_in_subtree(shape: &ContextShape, candidate: SlotId, root: SlotId) -> bool {
    shape.is_in_storage_subtree(candidate, root)
}

/// Every prepared slot in a value's storage subtree.
pub(super) fn subtree_slots(shape: &ContextShape, root: SlotId) -> Vec<SlotId> {
    storage_subtree(shape, root, |_| true)
}

fn storage_subtree(
    shape: &ContextShape,
    root: SlotId,
    descend: impl Fn(SlotId) -> bool,
) -> Vec<SlotId> {
    if shape.storage_leaf(root) {
        return vec![root];
    }
    let mut output = Vec::new();
    let mut stack = vec![root];
    let mut seen = RoleMask::default();
    while let Some(slot) = stack.pop() {
        if !seen.insert(slot) {
            continue;
        }
        output.push(slot);
        if !descend(slot) || shape.storage_leaf(slot) {
            continue;
        }
        stack.extend(shape.field_children(slot));
        stack.extend(shape.env_field_slots(slot));
        // The frame schema lists every prepared cell, including fields and
        // array elements. Visit those through their owner so a traversal
        // that stops at a handle cannot reach its payload by a second edge.
        for &child in shape.frame_child_slots(slot) {
            if shape.field_parent(child).is_none() {
                stack.push(child);
            }
        }
    }
    output
}

/// The storage footprint of a whole value subtree, including prepared child
/// fields, constant-index elements, box payload fields, and capture fields.
fn subtree_footprint(shape: &ContextShape, root: SlotId) -> Vec<StorageRoleId> {
    storage_footprint(shape, root, subtree_slots(shape, root))
}

fn storage_footprint(shape: &ContextShape, root: SlotId, slots: Vec<SlotId>) -> Vec<StorageRoleId> {
    // Include ancestor storage but keep disjoint sibling fields out.
    let ancestors =
        std::iter::successors(shape.field_parent(root), |&slot| shape.field_parent(slot));
    let mut seen = RoleMask::default();
    slots
        .into_iter()
        .chain(ancestors)
        .flat_map(|slot| shape.footprint(slot).iter().copied())
        .filter(|&s| seen.insert(s))
        .collect()
}

fn relocation_footprint(shape: &ContextShape, root: SlotId) -> Vec<StorageRoleId> {
    if shape.is_owned_array_slot(root) {
        return shape.footprint(root).to_vec();
    }
    // Moving a claim transfers its controller handle. Its payload and any
    // self-references inside it remain in the same resource group.
    let inline_slots = storage_subtree(shape, root, |slot| !shape.is_claim_slot(slot));
    storage_footprint(shape, root, inline_slots)
}

/// Find a live loan that requires an address in `roles`.
///
/// Unlike the relocation checks, storage death cannot use the absence of a
/// holder as evidence: the address constraint itself is a possible survivor.
fn live_address_loan(may: &MaySet, roles: &[StorageRoleId]) -> Option<LoanRoleId> {
    if roles.is_empty() {
        return None;
    }
    may.iter().find_map(|fact| match *fact {
        MayFact::NeedsAddress(loan, storage) => {
            (roles.contains(&storage) && may.contains(&MayFact::live_loan(loan))).then_some(loan)
        }
        _ => None,
    })
}

fn live_loan_needs_address_except(
    may: &MaySet,
    roles: &[StorageRoleId],
    exempt: &BTreeSet<LoanRoleId>,
) -> bool {
    if roles.is_empty() {
        return false;
    }
    may.iter().any(|fact| match *fact {
        MayFact::NeedsAddress(loan, storage) => {
            roles.contains(&storage)
                && !exempt.contains(&loan)
                && may.contains(&MayFact::live_loan(loan))
                && loan_has_holder(may, loan)
        }
        _ => false,
    })
}

/// Whether a live loan still has a holder. A stale live marker left after its
/// last holder was consumed cannot pin any address.
pub(super) fn loan_has_holder(may: &MaySet, loan: LoanRoleId) -> bool {
    may.holders(loan).next().is_some()
}

fn holder_inside(
    shape: &ContextShape,
    target: SlotId,
    holder: SlotId,
    destroyed: &[StorageRoleId],
) -> bool {
    holder == target
        || shape
            .footprint(holder)
            .iter()
            .any(|storage| destroyed.contains(storage))
}

/// A convenient edge map builder used by tests and callers that join edges.
pub fn join_edges(edges: &[(BlockId, AbstractState)]) -> BTreeMap<BlockId, AbstractState> {
    let mut joined: BTreeMap<BlockId, AbstractState> = BTreeMap::new();
    for (block, state) in edges {
        joined
            .entry(*block)
            .and_modify(|existing| *existing = existing.join(state))
            .or_insert_with(|| state.clone());
    }
    joined
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ambiguous_field_dereference_cannot_fall_back_to_the_outer_slot() {
        use crate::analysis::{prepare_body_shape, RoleAllocator};

        let program = crate::driver::compile_source(
            "nested_dereference.lang",
            "struct Record { flag: &bool; }
             fn read(outer: &Record, record: Record, a: bool, b: bool) -> bool { *(*outer).flag }",
        )
        .unwrap();
        let body = &program.bodies[0];
        let prepared = prepare_body_shape(
            body,
            &program.types,
            &program.definitions,
            &mut RoleAllocator::new(),
        )
        .unwrap();
        let shape = &prepared.shape;
        let [outer, record, a, b] = prepared.parameter_slots[..] else {
            panic!("expected four parameters")
        };
        let field = shape.field_children(record)[0];
        let (place, _) = body
            .iter_places()
            .find(|(_, p)| {
                matches!(
                    p.projections.as_slice(),
                    [
                        Projection::Dereference,
                        Projection::Field(_),
                        Projection::Dereference
                    ]
                )
            })
            .unwrap();
        let outer_loan = LoanRoleId::from_u32(0);
        let field_loan = LoanRoleId::from_u32(1);
        let mut must = MustSet::from([MustFact::full(a), MustFact::full(b)]);
        let mut may = MaySet::from([
            MayFact::held_by(outer_loan, outer),
            MayFact::targets(outer_loan, record),
            MayFact::held_by(field_loan, field),
            MayFact::targets(field_loan, a),
        ]);

        // A surviving loan alone cannot establish either reference.
        assert_eq!(place_slot(shape, body, &may, &must, place), None);
        must.insert(MustFact::full(outer));
        assert_eq!(place_slot(shape, body, &may, &must, place), None);
        must.insert(MustFact::field_full(field));
        assert_eq!(
            place_slot(shape, body, &may, &must, place),
            Some((a, Some(field)))
        );
        may.insert(MayFact::targets(field_loan, b));
        assert_eq!(place_slot(shape, body, &may, &must, place), None);
    }

    #[test]
    fn bad_dominates_preserved_may_abort() {
        let step = CheckedStep::Bad(FailureReason::new(
            Code::InvalidTransfer,
            "invalid operation",
        ));
        assert!(step.is_bad());
        assert!(!step.is_may_abort());
        assert!(step.into_successor().is_none());

        let edges = CheckedEdges::abort().preserve(true, true);
        assert_eq!(edges, CheckedEdges::bad());
    }

    #[test]
    fn unsupported_reports_are_structured_not_bad() {
        let point = ProgramPoint::new(BlockId::from_u32(0), 1);
        let unsupported = UnsupportedOp::new(BodyId::from_u32(2), point, UnsupportedFeature::Call);
        let edges = CheckedEdges::unsupported(unsupported.clone());
        assert!(!edges.is_bad());
        assert_eq!(edges.unsupported, Some(unsupported));
    }

    #[test]
    fn join_edges_is_deterministic_and_pointwise() {
        let a = BlockId::from_u32(0);
        let b = BlockId::from_u32(1);
        let state = AbstractState::new();
        let joined = join_edges(&[(b, state.clone()), (a, state.clone()), (a, state)]);
        assert_eq!(joined.keys().copied().collect::<Vec<_>>(), vec![a, b]);
        assert!(joined.values().all(AbstractState::is_unreachable));
    }
}
