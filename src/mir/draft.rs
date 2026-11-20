//! Draft MIR produced by source lowering.
//!
//! A draft body keeps every type-dependent fact as a [`TypeTerm`] and every
//! still-unresolved, type-directed operation as an [`UnresolvedOp`]. Finalization
//! consumes a draft body and replaces requests with concrete [`OperationKind`]
//! values. No AST node is retained here: a draft body contains only IDs, spans,
//! type terms, constants, and operations.
//!
//! The program keeps per-body inference results so finalization can materialize
//! locals and requests without rerunning source desugaring. Requests are keyed by
//! [`RequestKey`] and the unresolved operation sites are keyed by their
//! deterministic [`ProgramPoint`].

use std::collections::BTreeMap;

use crate::ids::{
    BlockId, BodyId, CleanupSetId, DefId, FrameStateId, PlaceId, ProgramPoint, ScopeId,
    SignatureId, SourceRef, SymbolId,
};
use crate::mir::body::{
    BasicBlock, Body, LocalDecl, OperationKind, ScopeData, SignatureTable, Terminator,
};
use crate::mir::{ConstantPool, Place};
use crate::support::Arena;
use crate::types::infer::{InferenceResult, RequestKey, TypeTerm};

/// One source-located draft operation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DraftOperation {
    /// The source construct that produced this operation.
    pub source: SourceRef,
    /// Either an already-concrete operation or a compact unresolved request.
    pub kind: DraftOpKind,
}

impl DraftOperation {
    /// Construct a draft operation from an already-concrete operation.
    pub const fn concrete(source: SourceRef, kind: OperationKind) -> Self {
        Self {
            source,
            kind: DraftOpKind::Concrete(kind),
        }
    }

    /// Construct a draft operation from an unresolved request.
    pub const fn unresolved(source: SourceRef, request: UnresolvedOp) -> Self {
        Self {
            source,
            kind: DraftOpKind::Unresolved(request),
        }
    }

    /// True when finalization must replace this operation.
    pub const fn is_unresolved(&self) -> bool {
        matches!(self.kind, DraftOpKind::Unresolved(_))
    }

    /// Borrow the concrete operation kind, when this operation is final.
    pub const fn as_concrete(&self) -> Option<&OperationKind> {
        match &self.kind {
            DraftOpKind::Concrete(kind) => Some(kind),
            DraftOpKind::Unresolved(_) => None,
        }
    }

    /// Borrow the unresolved request, when this operation needs finalization.
    pub const fn as_unresolved(&self) -> Option<&UnresolvedOp> {
        match &self.kind {
            DraftOpKind::Concrete(_) => None,
            DraftOpKind::Unresolved(request) => Some(request),
        }
    }
}

/// The payload of a draft operation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DraftOpKind {
    /// A concrete operation that needs no type-directed replacement.
    Concrete(OperationKind),
    /// A compact request whose concrete form depends on solved types.
    Unresolved(UnresolvedOp),
}

/// A small, finalizable request left by lowering.
///
/// These requests deliberately carry type terms rather than prepared type IDs.
/// `ReadPlace` lets finalization choose between `Copy` and `Move` and reject a
/// non-copyable implicit read. The additional aggregate request is used for tuple
/// construction when an element type is still a variable.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnresolvedOp {
    /// Read a place, choosing `Copy` or `Move` after the place type is known.
    ReadPlace {
        /// The place being read.
        place: PlaceId,
        /// The temporary that receives the read value.
        destination: PlaceId,
        /// The type of the value read from the place.
        result_ty: TypeTerm,
    },
    /// Select a named field once the base type and field identity are known.
    PlaceProjection {
        /// The place whose field is selected.
        base: PlaceId,
        /// Position of the projection in the final place path.
        index: u32,
        /// The written field name.
        field: SymbolId,
        /// The type of the base place.
        base_ty: TypeTerm,
        /// The type of the selected field.
        result_ty: TypeTerm,
    },
    /// Build an array literal, choosing `Array<T>` or `[T; N]` after solving.
    ArrayLiteral {
        /// The element type.
        element_ty: TypeTerm,
        /// Number of elements.
        length: usize,
        /// Prepared element operands in written order.
        fields: Vec<crate::mir::Operand>,
        /// The temporary that receives the array.
        destination: PlaceId,
        /// The array type.
        result_ty: TypeTerm,
    },
    /// Build a tuple when at least one component type is still unresolved.
    TupleConstruct {
        /// Component types in written order.
        elements: Vec<TypeTerm>,
        /// Prepared component operands in written order.
        fields: Vec<crate::mir::Operand>,
        /// The temporary that receives the tuple.
        destination: PlaceId,
        /// The tuple type.
        result_ty: TypeTerm,
    },
    /// Materialize the integer step value `1` of a range-bound type.
    ///
    /// A range loop advances its internal index by one of the same integer
    /// type as its bounds. Lowering does not know that concrete type until
    /// inference solves, so the constant is materialized during finalization.
    RangeStep {
        /// The temporary that receives the step value.
        destination: PlaceId,
        /// The integer bound type.
        result_ty: TypeTerm,
    },
    /// Materialize an integer literal whose expected type is still unresolved.
    ///
    /// Range bounds share one bound type supplied by the other bound or by the
    /// body. Deferring the constant lets finalization encode its bits at the
    /// solved integer width instead of guessing a default width during
    /// lowering.
    IntegerLiteral {
        /// The literal is negative.
        negative: bool,
        /// The literal magnitude before sign application.
        magnitude: u128,
        /// The temporary that receives the literal.
        destination: PlaceId,
        /// The literal's integer type.
        result_ty: TypeTerm,
    },
    /// Materialize a floating literal whose expected type is still unresolved.
    FloatLiteral {
        /// The literal value encoded as `f64` bits.
        value_bits: u64,
        /// The temporary that receives the literal.
        destination: PlaceId,
        /// The literal's floating type.
        result_ty: TypeTerm,
    },
}

impl UnresolvedOp {
    /// The type of the value produced by this request.
    pub const fn result_ty(&self) -> &TypeTerm {
        match self {
            UnresolvedOp::ReadPlace { result_ty, .. }
            | UnresolvedOp::PlaceProjection { result_ty, .. }
            | UnresolvedOp::ArrayLiteral { result_ty, .. }
            | UnresolvedOp::TupleConstruct { result_ty, .. }
            | UnresolvedOp::RangeStep { result_ty, .. }
            | UnresolvedOp::IntegerLiteral { result_ty, .. }
            | UnresolvedOp::FloatLiteral { result_ty, .. } => result_ty,
        }
    }

    /// The destination place, when the request materializes a value.
    pub const fn destination(&self) -> Option<PlaceId> {
        match self {
            UnresolvedOp::ReadPlace { destination, .. }
            | UnresolvedOp::ArrayLiteral { destination, .. }
            | UnresolvedOp::TupleConstruct { destination, .. }
            | UnresolvedOp::RangeStep { destination, .. }
            | UnresolvedOp::IntegerLiteral { destination, .. }
            | UnresolvedOp::FloatLiteral { destination, .. } => Some(*destination),
            UnresolvedOp::PlaceProjection { .. } => None,
        }
    }
}

/// A draft body with type terms in locals and unresolved operations.
pub type DraftBody = Body<TypeTerm, DraftOperation>;

/// Generator frame states recorded while lowering one generator body.
///
/// The vector is indexed by `FrameStateId` raw value. Index 0 is always the
/// constructor entry state. Each static `yield` allocates one state, and the
/// completed state is appended on the first completion path. Frame preparation
/// turns this draft metadata into a typed [`crate::mir::FrameLayout`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DraftGenerator {
    /// The constructor entry state.
    pub constructor_entry: FrameStateId,
    /// The state installed after generator completion.
    pub completed_state: FrameStateId,
    /// States in deterministic allocation order.
    pub states: Vec<DraftFrameState>,
}

impl DraftGenerator {
    /// Resolve one state by its deterministic index.
    pub fn state(&self, id: FrameStateId) -> Option<&DraftFrameState> {
        self.states.get(id.index())
    }
}

/// One draft frame state before types are materialized.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DraftFrameState {
    /// The block to resume at, or `None` for initial/completed states.
    pub resume_block: Option<BlockId>,
    /// Active lexical scopes in deterministic root-to-leaf order.
    pub active_scopes: Vec<ScopeId>,
    /// The cleanup set that owns suspension-time cleanup.
    pub cleanup_set: CleanupSetId,
}

impl DraftFrameState {
    /// Construct a draft frame state.
    pub fn new(
        resume_block: Option<BlockId>,
        active_scopes: Vec<ScopeId>,
        cleanup_set: CleanupSetId,
    ) -> Self {
        Self {
            resume_block,
            active_scopes,
            cleanup_set,
        }
    }
}

/// Inference and request metadata for one lowered body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BodyRequests {
    /// The body these results belong to.
    pub body: BodyId,
    /// The enclosing function and its closures share their solved constraints.
    pub inference: std::sync::Arc<InferenceResult>,
    /// Unresolved operation sites mapped to their inference request keys.
    pub sites: BTreeMap<ProgramPoint, RequestKey>,
    /// Call terminator sites mapped to their generic type arguments.
    ///
    /// The key names the draft terminator point. Finalization materializes the
    /// terms and installs the resulting `TypeId`s into the call terminator. A
    /// non-generic call has no entry and keeps an empty type argument vector.
    pub call_type_args: BTreeMap<ProgramPoint, Vec<TypeTerm>>,
    /// Frame states for a generator body; `None` for every other body kind.
    pub generator: Option<DraftGenerator>,
}

impl BodyRequests {
    /// True when inference produced no errors and no incomplete result.
    pub fn is_ok(&self) -> bool {
        self.inference.is_ok()
    }

    /// Look up the request key for one unresolved operation site.
    pub fn request_at(&self, point: ProgramPoint) -> Option<RequestKey> {
        self.sites.get(&point).copied()
    }

    /// Resolve a request key to its solved request, when it made progress.
    pub fn resolved(&self, key: RequestKey) -> Option<&crate::types::infer::ResolvedRequest> {
        self.inference.resolved_requests.get(&key)
    }
}

/// A projected assignment destination evaluated before its right-hand side.
#[derive(Debug, Clone, Copy)]
pub struct SavedAssignment {
    pub body: BodyId,
    pub place: PlaceId,
    pub rhs: crate::ids::Span,
}

/// A complete lowered program.
#[derive(Debug, Clone, Default)]
pub struct DraftProgram {
    pub saved_assignments: Vec<SavedAssignment>,
    /// Bodies in deterministic source-declaration order.
    pub bodies: Vec<DraftBody>,
    /// Signatures allocated for every source `fn` and `gen`.
    pub signatures: SignatureTable,
    /// Constants interned by lowering.
    pub constants: ConstantPool,
    /// Per-body inference results and unresolved request sites.
    pub requests: Vec<BodyRequests>,
    /// Deterministic declaration-to-signature map.
    pub signature_of: BTreeMap<DefId, SignatureId>,
    /// Deterministic declaration-to-body map.
    pub body_of: BTreeMap<DefId, BodyId>,
}

impl DraftProgram {
    /// Resolve a body by identity.
    pub fn body(&self, id: BodyId) -> Option<&DraftBody> {
        self.bodies.iter().find(|body| body.id == id)
    }

    /// Resolve the inference metadata for a body.
    pub fn body_requests(&self, id: BodyId) -> Option<&BodyRequests> {
        self.requests.iter().find(|requests| requests.body == id)
    }

    /// True when every body has complete inference.
    pub fn inference_is_ok(&self) -> bool {
        self.requests.iter().all(BodyRequests::is_ok)
    }
}

impl DraftBody {
    /// Iterate unresolved operations with their deterministic program points.
    pub fn iter_unresolved(&self) -> impl Iterator<Item = (ProgramPoint, &UnresolvedOp)> + '_ {
        self.blocks.iter().flat_map(|(block_id, block)| {
            block
                .operations
                .iter()
                .enumerate()
                .filter_map(move |(index, operation)| {
                    let index = u32::try_from(index).ok()?;
                    operation
                        .as_unresolved()
                        .map(|request| (ProgramPoint::new(block_id, index), request))
                })
        })
    }

    /// Count operations in a block.
    pub fn operations_in(&self, block: BlockId) -> usize {
        self.block(block).map_or(0, |block| block.operations.len())
    }
}

/// Convenience constructor for a draft block with a source-located terminator.
pub fn draft_block(terminator: Terminator) -> BasicBlock<DraftOperation> {
    BasicBlock::new(terminator)
}

/// Convenience constructor for a draft local declaration.
pub fn draft_local(
    ty: TypeTerm,
    source: SourceRef,
    scope: crate::ids::ScopeId,
    role: crate::mir::LocalRole,
    binding_mutability: crate::mir::BindingMutability,
) -> LocalDecl<TypeTerm> {
    LocalDecl::new(ty, source, scope, role, binding_mutability)
}

/// Convenience constructor for a draft scope.
pub fn draft_scope(parent: Option<crate::ids::ScopeId>) -> ScopeData {
    ScopeData::new(parent, None)
}

/// Convenience constructor for an empty draft arena of places.
pub fn empty_places() -> Arena<PlaceId, Place> {
    Arena::new()
}
