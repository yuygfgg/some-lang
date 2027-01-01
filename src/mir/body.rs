//! Typed non-SSA MIR bodies, operations, terminators, and signatures.
//!
//! Draft and typed MIR share `Body<Ty, Op>`. A typed body stores resolved
//! `TypeId` values and `Operation` instructions.
//!
//! Every operation and terminator carries a `SourceRef`. A block always has
//! exactly one terminator; the last valid `ProgramPoint` in a block has
//! `operation == operations.len()` and names that terminator.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

pub use crate::frontend::assumption::AssumptionKind;
pub use crate::frontend::ast::ProofKind;
use crate::ids::{
    BlockId, BodyId, CallSiteId, CleanupSetId, ConstantId, FrameStateId, GenericParamId,
    IdOverflow, IntrinsicId, LocalId, PlaceId, ProofSiteId, ScopeId, SignatureId, SourceRef, Span,
    TypeDefId, TypeId, VariantId,
};
use crate::support::Arena;
use crate::types::{FloatType, IntType, ParameterContract, RefMode, TypeKind};

use super::frames::FrameLayouts;
use super::place::{Operand, Place, Projection};

/// What kind of executable body this is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BodyKind {
    /// An ordinary function body.
    Function,
    /// A generator body that can suspend and resume.
    Generator,
    /// A closure body with a hidden environment port.
    Closure,
    /// A compiler-known intrinsic implementation.
    Intrinsic,
}

/// Signature category. It shares the body-kind vocabulary.
pub type SignatureKind = BodyKind;

/// The storage role assigned to a local at lowering time.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LocalRole {
    /// A written parameter or the hidden environment port.
    Parameter,
    /// A source binding.
    Binding,
    /// A compiler temporary.
    Temporary,
    /// The body's return carrier.
    Return,
    /// A callable environment aggregate.
    Environment,
    /// A generator frame local.
    Frame,
}

/// Binding mutability recorded by resolution.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BindingMutability {
    /// The binding cannot be assigned after initialization.
    Immutable,
    /// Source assignments are forbidden. Interface dispatch can temporarily
    /// reborrow the erased reference stored in this binding.
    Reborrowable,
    /// The binding can be assigned after initialization.
    Mutable,
    /// The binding is mutable but may currently be vacant.
    VacantMutable,
}

impl BindingMutability {
    /// True when assignment through the binding is permitted.
    pub const fn is_mutable(self) -> bool {
        matches!(
            self,
            BindingMutability::Mutable | BindingMutability::VacantMutable
        )
    }
}

/// One declared local. Local IDs are scoped to their owning body.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LocalDecl<Ty> {
    /// The resolved local type.
    pub ty: Ty,
    /// The source location that introduced the local.
    pub source: SourceRef,
    /// The lexical scope that owns the local.
    pub scope: ScopeId,
    /// The storage role.
    pub role: LocalRole,
    /// Binding mutability recorded by the frontend.
    pub binding_mutability: BindingMutability,
}

impl<Ty> LocalDecl<Ty> {
    /// Construct a local declaration.
    pub fn new(
        ty: Ty,
        source: SourceRef,
        scope: ScopeId,
        role: LocalRole,
        binding_mutability: BindingMutability,
    ) -> Self {
        Self {
            ty,
            source,
            scope,
            role,
            binding_mutability,
        }
    }
}

/// Lexical scope metadata. Cleanup sets are assigned by later preparation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ScopeData {
    /// The enclosing scope, if any.
    pub parent: Option<ScopeId>,
    /// The cleanup set associated with this scope.
    pub cleanup_set: Option<CleanupSetId>,
}

impl ScopeData {
    /// Construct scope metadata.
    pub const fn new(parent: Option<ScopeId>, cleanup_set: Option<CleanupSetId>) -> Self {
        Self {
            parent,
            cleanup_set,
        }
    }
}

/// A block of operations followed by exactly one terminator.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BasicBlock<Op> {
    /// Operations in evaluation order.
    pub operations: Vec<Op>,
    /// The single terminating control-flow instruction.
    pub terminator: Terminator,
}

impl<Op> BasicBlock<Op> {
    /// Construct a block with the given terminator and no operations.
    pub fn new(terminator: Terminator) -> Self {
        Self {
            operations: Vec::new(),
            terminator,
        }
    }

    /// Construct a block with explicit operations and terminator.
    pub fn with_operations(operations: Vec<Op>, terminator: Terminator) -> Self {
        Self {
            operations,
            terminator,
        }
    }
}

/// An explicit local claim on one operation. Naming a binding here
/// introduces no operand and does not extend any loan.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Assumption {
    pub kind: AssumptionKind,
    /// Distinct bindings in source order. A target names one owner.
    /// An initialization claim only refers to the selected element.
    pub anchors: Box<[LocalId]>,
    /// The source range of the entire assumption expression.
    pub span: Span,
}

/// A source-located MIR operation.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Operation {
    /// The source construct that produced this operation.
    pub source: SourceRef,
    /// The operation payload.
    pub kind: OperationKind,
    /// Claims on this access, from the innermost call to the outermost.
    pub assumptions: Box<[Assumption]>,
}

impl Operation {
    /// Construct a source-located operation.
    pub fn new(source: SourceRef, kind: OperationKind) -> Self {
        Self {
            source,
            kind,
            assumptions: Box::default(),
        }
    }

    /// Each kind can occur at most once on a verified access.
    pub fn assumption(&self, kind: AssumptionKind) -> Option<&Assumption> {
        self.assumptions.iter().find(|claim| claim.kind == kind)
    }

    /// A replacement evacuates *slot to a fresh result and immediately
    /// refills *slot from a distinct, already evaluated local. The two
    /// moves share one place ID. No call, cleanup or branch can intervene.
    pub(crate) fn starts_replacement(&self, next: &Self, places: &Arena<PlaceId, Place>) -> bool {
        let OperationKind::Move {
            source: slot,
            destination: result,
        } = self.kind
        else {
            return false;
        };
        let OperationKind::Move {
            source: value,
            destination,
        } = next.kind
        else {
            return false;
        };
        if slot != destination {
            return false;
        }
        let (Some(target), Some(value), Some(result)) =
            (places.get(slot), places.get(value), places.get(result))
        else {
            return false;
        };
        target.projections == [Projection::Dereference]
            && value.is_direct()
            && result.is_direct()
            && value.base != result.base
            && value.base != target.base
            && result.base != target.base
    }
}

/// An operation in a typed basic block.
///
/// There are deliberately no unresolved or draft variants in this type.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OperationKind {
    /// Start evaluating a condition or mark a reach site. The body-local
    /// ID stays stable when cleanup inserts operations or reorders blocks.
    ProofStart { site: ProofSiteId, kind: ProofKind },
    /// Read the result of the assertion exactly once. A false value stops execution.
    ProofAssert {
        site: ProofSiteId,
        condition: Operand,
    },
    /// Begin the storage lifetime of a local.
    StorageLive(LocalId),
    /// End the storage lifetime of a local.
    StorageDead(LocalId),
    /// Evaluate a projection for its bounds and address checks, without reading its value.
    CheckPlace(PlaceId),
    /// Install a constant into a destination place.
    Constant {
        value: ConstantId,
        destination: PlaceId,
    },
    /// Copy a projected place into a destination place.
    Copy {
        source: PlaceId,
        destination: PlaceId,
    },
    /// Move a projected place into a destination place.
    Move {
        source: PlaceId,
        destination: PlaceId,
    },
    /// Create a reference to a projected place.
    Borrow {
        source: PlaceId,
        mode: RefMode,
        destination: PlaceId,
    },
    /// Construct an aggregate from prepared operands.
    Construct {
        kind: AggregateKind,
        fields: Vec<Operand>,
        destination: PlaceId,
    },
    /// Apply a unary numeric or Boolean operator.
    Unary {
        op: UnaryOp,
        argument: Operand,
        destination: PlaceId,
    },
    /// Apply a binary numeric, bitwise, shift, or comparison operator.
    Binary {
        op: BinaryOp,
        left: Operand,
        right: Operand,
        destination: PlaceId,
    },
    /// Convert a numeric value to a concrete numeric type.
    Convert {
        argument: Operand,
        target: NumericType,
        destination: PlaceId,
    },
    /// Install an incoming operand into a local after old-value cleanup.
    Store {
        destination: LocalId,
        incoming: Operand,
    },
    /// Destroy the initialized components of one place.
    Drop {
        target: PlaceId,
        reason: CleanupReason,
    },
    /// Execute a prepared cleanup set.
    Cleanup {
        set: CleanupSetId,
        reason: CleanupReason,
    },
}

/// The aggregate shapes that `Construct` can build.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AggregateKind {
    /// A tuple with the given component types.
    Tuple(Vec<TypeId>),
    /// An inline array with a fixed element type and length.
    InlineArray { element: TypeId, length: u64 },
    /// An owned growable `Array<T>` value with the given element type.
    Array { element: TypeId },
    /// A source record definition.
    Record(TypeDefId),
    /// One variant and its payload arity.
    Variant(VariantId, u32),
    /// A closure environment aggregate owned by one closure body.
    ///
    /// The fields are the capture values in explicit-then-implicit environment
    /// order. The body identity is the closure that projects those fields
    /// through its hidden environment parameter.
    ClosureEnvironment { body: BodyId },
    /// A boxed value with the given payload type.
    Box(TypeId),
}

/// Unary operators admitted by the source language.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UnaryOp {
    /// Boolean negation `!`.
    Not,
    /// Integer bitwise negation `~`.
    BitNot,
    /// Arithmetic negation `-`.
    Neg,
    /// Unary plus `+`.
    Plus,
}

/// Binary operators admitted by the source language.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BinaryOp {
    /// Addition `+`.
    Add,
    /// Subtraction `-`.
    Sub,
    /// Multiplication `*`.
    Mul,
    /// Division `/`.
    Div,
    /// Remainder `%`.
    Remainder,
    /// Bitwise and `&`.
    BitAnd,
    /// Bitwise exclusive or `^`.
    BitXor,
    /// Bitwise or `|`.
    BitOr,
    /// Left shift `<<`.
    Shl,
    /// Right shift `>>`.
    Shr,
    /// Equality `==`.
    Eq,
    /// Inequality `!=`.
    Ne,
    /// Less than `<`.
    Lt,
    /// Less than or equal `<=`.
    Le,
    /// Greater than `>`.
    Gt,
    /// Greater than or equal `>=`.
    Ge,
}

impl BinaryOp {
    pub(crate) const fn is_equality(self) -> bool {
        matches!(self, Self::Eq | Self::Ne)
    }

    pub(crate) const fn is_comparison(self) -> bool {
        self.is_equality() || matches!(self, Self::Lt | Self::Le | Self::Gt | Self::Ge)
    }

    pub(crate) const fn requires_integers(self) -> bool {
        matches!(
            self,
            Self::Remainder | Self::BitAnd | Self::BitXor | Self::BitOr | Self::Shl | Self::Shr
        )
    }
}

/// One concrete primitive numeric type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NumericType {
    /// A concrete integer type.
    Integer(IntType),
    /// A concrete floating type.
    Float(FloatType),
}

impl NumericType {
    /// The resolved type shape this numeric type denotes.
    pub const fn type_kind(self) -> TypeKind {
        match self {
            NumericType::Integer(ty) => TypeKind::Integer(ty),
            NumericType::Float(ty) => TypeKind::Float(ty),
        }
    }
}

impl From<IntType> for NumericType {
    fn from(value: IntType) -> Self {
        Self::Integer(value)
    }
}

impl From<FloatType> for NumericType {
    fn from(value: FloatType) -> Self {
        Self::Float(value)
    }
}

impl fmt::Display for NumericType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NumericType::Integer(ty) => write!(f, "{ty:?}"),
            NumericType::Float(ty) => write!(f, "{ty:?}"),
        }
    }
}

/// Why cleanup or destruction is being requested.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CleanupReason {
    /// The owning scope is ending.
    ScopeExit,
    /// Assignment is replacing an old initialized value.
    AssignmentOverwrite,
    /// A source explicit drop.
    ExplicitDrop,
    /// A `break` exit.
    Break,
    /// A `continue` exit.
    Continue,
    /// An ordinary return.
    Return,
    /// The error edge of `?`.
    ErrorReturn,
    /// A temporary is ending.
    Temporary,
    /// No path uses the references held in this local before replacing it.
    LastUse,
}

/// One explicit cleanup set prepared from typed MIR scopes and frame states.
///
/// Roots are ordered deterministically in declaration order. Runtime and
/// analysis derive a dependency-valid execution order from the live state; the
/// declaration order is only the deterministic tie breaker for independent
/// roots. `survivors` names result carriers that are never destroyed by this
/// set, most importantly the ordinary return local.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CleanupSet {
    /// The deterministic program-wide identity.
    pub id: CleanupSetId,
    /// The owning body.
    pub body: BodyId,
    /// The lexical scope that owns this set, when the set is scope-based.
    pub scope: Option<ScopeId>,
    /// The suspension state that dispatches this set, when it is frame-based.
    pub frame_state: Option<FrameStateId>,
    /// The lexical scope boundaries represented by this set.
    pub scope_boundaries: Vec<ScopeId>,
    /// Root places whose initialized components are destroyed.
    pub roots: Vec<PlaceId>,
    /// Result carriers that survive this cleanup.
    pub survivors: Vec<PlaceId>,
}

impl CleanupSet {
    /// Create an empty cleanup set for one body.
    pub const fn new(id: CleanupSetId, body: BodyId) -> Self {
        Self {
            id,
            body,
            scope: None,
            frame_state: None,
            scope_boundaries: Vec::new(),
            roots: Vec::new(),
            survivors: Vec::new(),
        }
    }

    /// Attach the owning lexical scope.
    pub fn with_scope(mut self, scope: ScopeId) -> Self {
        self.scope = Some(scope);
        if !self.scope_boundaries.contains(&scope) {
            self.scope_boundaries.push(scope);
        }
        self
    }

    /// Attach the suspension state that dispatches this cleanup set.
    pub const fn with_frame_state(mut self, state: FrameStateId) -> Self {
        self.frame_state = Some(state);
        self
    }

    /// Replace the root places.
    pub fn with_roots(mut self, roots: Vec<PlaceId>) -> Self {
        self.roots = roots;
        self
    }

    /// Replace the surviving result carriers.
    pub fn with_survivors(mut self, survivors: Vec<PlaceId>) -> Self {
        self.survivors = survivors;
        self
    }

    /// Replace the represented scope boundaries.
    pub fn with_scope_boundaries(mut self, boundaries: Vec<ScopeId>) -> Self {
        self.scope_boundaries = boundaries;
        self
    }

    /// True when this place is an explicit survivor.
    pub fn is_survivor(&self, place: PlaceId) -> bool {
        self.survivors.contains(&place)
    }
}

/// Deterministic table of explicit cleanup sets.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CleanupSetTable {
    entries: BTreeMap<CleanupSetId, CleanupSet>,
}

impl CleanupSetTable {
    /// Create an empty table.
    pub const fn new() -> Self {
        Self {
            entries: BTreeMap::new(),
        }
    }

    /// Insert or replace one set. Returns the previous entry.
    pub fn insert(&mut self, set: CleanupSet) -> Option<CleanupSet> {
        self.entries.insert(set.id, set)
    }

    pub(super) fn add_scoped_root(&mut self, body: BodyId, scope: ScopeId, place: PlaceId) {
        for set in self.entries.values_mut() {
            if set.body == body
                && (set.scope == Some(scope) || set.scope_boundaries.contains(&scope))
            {
                set.roots.push(place);
            }
        }
    }

    /// Resolve one cleanup set.
    pub fn get(&self, id: CleanupSetId) -> Option<&CleanupSet> {
        self.entries.get(&id)
    }

    /// True when a cleanup set is present.
    pub fn contains(&self, id: CleanupSetId) -> bool {
        self.entries.contains_key(&id)
    }

    /// Iterate cleanup sets in identity order.
    pub fn iter(&self) -> impl Iterator<Item = (CleanupSetId, &CleanupSet)> + '_ {
        self.entries.iter().map(|(id, set)| (*id, set))
    }

    /// Number of stored cleanup sets.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// True when the table is empty.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Merge another table. Existing identities win so construction stays
    /// deterministic even if a caller supplies a partial table.
    pub fn extend(&mut self, other: CleanupSetTable) {
        for (id, set) in other.entries {
            self.entries.entry(id).or_insert(set);
        }
    }
}

/// Build the deterministic explicit cleanup table from typed MIR scopes and
/// prepared frame states.
///
/// Scope sets use every direct local owned by that scope as a root. The return
/// carrier is a survivor and is excluded from every root list. A `Cleanup`
/// operation that names an otherwise unknown set receives an empty set so the
/// structural verifier can still check the identity; a source-lowered program
/// never produces such a set.
pub fn build_cleanup_sets<'a>(
    bodies: impl IntoIterator<Item = &'a TypedBody>,
    frame_layouts: &FrameLayouts,
) -> CleanupSetTable {
    let mut ordered: Vec<&TypedBody> = bodies.into_iter().collect();
    ordered.sort_by_key(|body| body.id);
    let mut table = CleanupSetTable::new();

    for body in &ordered {
        let direct: BTreeMap<LocalId, PlaceId> = body
            .iter_places()
            .filter(|(_, place)| place.projections.is_empty())
            .map(|(place, data)| (data.base, place))
            .collect();
        let survivors: Vec<PlaceId> = direct
            .get(&body.return_local)
            .copied()
            .into_iter()
            .collect();

        for (scope, data) in body.iter_scopes() {
            let Some(id) = data.cleanup_set else {
                continue;
            };
            let roots: Vec<PlaceId> = body
                .iter_locals()
                .filter(|(local, declaration)| {
                    *local != body.return_local && declaration.scope == scope
                })
                .filter_map(|(local, _)| direct.get(&local).copied())
                .collect();
            let set = CleanupSet::new(id, body.id)
                .with_scope(scope)
                .with_roots(roots)
                .with_survivors(survivors.clone());
            table.entries.entry(id).or_insert(set);
        }

        for (_, block) in body.iter_blocks() {
            for operation in &block.operations {
                if let OperationKind::Cleanup { set, .. } = &operation.kind {
                    table
                        .entries
                        .entry(*set)
                        .or_insert_with(|| CleanupSet::new(*set, body.id));
                }
            }
        }
    }

    for (body_id, layout) in frame_layouts.iter() {
        let Some(body) = ordered.iter().find(|body| body.id == *body_id) else {
            continue;
        };
        let direct: BTreeMap<LocalId, PlaceId> = body
            .iter_places()
            .filter(|(_, place)| place.projections.is_empty())
            .map(|(place, data)| (data.base, place))
            .collect();
        let survivors: Vec<PlaceId> = direct
            .get(&body.return_local)
            .copied()
            .into_iter()
            .collect();
        for (index, state) in layout.states.iter().enumerate() {
            if table.entries.contains_key(&state.cleanup_set) {
                continue;
            }
            let active: BTreeSet<ScopeId> = state.active_scopes.iter().copied().collect();
            let roots: Vec<PlaceId> = body
                .iter_locals()
                .filter(|(local, declaration)| {
                    *local != body.return_local && active.contains(&declaration.scope)
                })
                .filter_map(|(local, _)| direct.get(&local).copied())
                .collect();
            let frame_state = FrameStateId::from_u32(u32::try_from(index).unwrap_or(u32::MAX));
            let set = CleanupSet::new(state.cleanup_set, *body_id)
                .with_frame_state(frame_state)
                .with_roots(roots)
                .with_survivors(survivors.clone())
                .with_scope_boundaries(state.active_scopes.clone());
            table.entries.entry(state.cleanup_set).or_insert(set);
        }
    }

    table
}

/// A source-located terminator.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Terminator {
    /// The source construct that produced this terminator.
    pub source: SourceRef,
    /// The terminator payload.
    pub kind: TerminatorKind,
    /// An owned sequence guard whose false edge exhausts its private cursor.
    /// A `break` may reach the same block without exhausting this sequence.
    owned_cursor: Option<PlaceId>,
}

impl Terminator {
    /// Construct a source-located terminator.
    pub const fn new(source: SourceRef, kind: TerminatorKind) -> Self {
        Self {
            source,
            kind,
            owned_cursor: None,
        }
    }

    /// Mark the range check emitted by sequence lowering. The true edge
    /// moves this element before any user code can run.
    pub(super) fn with_owned_cursor(mut self, member: PlaceId) -> Self {
        self.owned_cursor = Some(member);
        self
    }

    /// The member taken on the true edge of an owned sequence guard.
    pub fn owned_cursor(&self) -> Option<PlaceId> {
        self.owned_cursor
    }
}

/// The control transfer that ends a typed basic block.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TerminatorKind {
    /// Unconditional jump.
    Goto(BlockId),
    /// Boolean branch.
    Branch {
        condition: Operand,
        then_block: BlockId,
        else_block: BlockId,
    },
    /// Enum tag switch. Targets are in written order.
    SwitchTag {
        value: PlaceId,
        targets: Vec<(VariantId, BlockId)>,
    },
    /// Call a direct body, callable place, generator operation, or intrinsic.
    ///
    /// `type_arguments` records the instantiated generic arguments in callee
    /// declaration order. It is empty for a non-generic callee. Capability analysis
    /// transports the result through a local. A field assignment uses a separate
    /// checked move on the continuation edge (see `call_results`).
    Call {
        site: CallSiteId,
        target: CallTarget,
        arguments: Vec<CallArgument>,
        destination: PlaceId,
        continuation: BlockId,
        type_arguments: Vec<TypeId>,
    },
    /// Ordinary return through the body's return local.
    Return,
    /// Suspend a generator at a prepared frame state.
    Suspend {
        yielded: Operand,
        state: FrameStateId,
        continuation: BlockId,
    },
    /// Mark a generator complete.
    CompleteGenerator,
    /// Source-level abort. No cleanup edge is taken.
    Abort,
    /// A structural assertion that control cannot reach this point.
    Unreachable,
}

/// What a call terminator invokes.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CallTarget {
    /// A known ordinary body.
    Direct(BodyId),
    /// A callable value read from a place.
    Callable(PlaceId),
    /// A generator constructor body.
    GeneratorConstructor(BodyId),
    /// Resume a generator frame stored in a place.
    GeneratorResume { frame: PlaceId },
    /// A compiler-known intrinsic registry entry.
    Intrinsic(IntrinsicId),
    /// Start the owned zero-argument callable in a child execution.
    Spawn,
    /// Start a void child whose completion belongs to the group.
    SpawnIn,
    /// Consume a task and continue with its completed result.
    Join,
}

/// How one argument is passed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ArgumentConvention {
    /// Pass the operand by value.
    Value,
    /// Pass a vacancy marker through a parameter that permits it.
    Vacant,
    /// Pass a shared or exclusive reference.
    Reference(RefMode),
    /// Pass a callable environment package through the hidden port.
    CallableEnvironment,
}

impl ArgumentConvention {
    /// True when this argument is the explicit vacancy marker.
    pub const fn is_vacant(self) -> bool {
        matches!(self, ArgumentConvention::Vacant)
    }

    /// Return the reference mode, when this is a reference argument.
    pub const fn reference_mode(self) -> Option<RefMode> {
        match self {
            ArgumentConvention::Reference(mode) => Some(mode),
            _ => None,
        }
    }
}

/// One prepared call argument and its passing convention.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CallArgument {
    /// The prepared value or vacancy marker.
    pub operand: Operand,
    /// The passing convention.
    pub convention: ArgumentConvention,
}

impl CallArgument {
    /// Construct a by-value argument.
    pub const fn value(operand: Operand) -> Self {
        Self {
            operand,
            convention: ArgumentConvention::Value,
        }
    }

    /// Construct a reference argument.
    pub const fn reference(operand: Operand, mode: RefMode) -> Self {
        Self {
            operand,
            convention: ArgumentConvention::Reference(mode),
        }
    }

    /// Construct the vacancy marker argument.
    pub const fn vacant(operand: Operand) -> Self {
        Self {
            operand,
            convention: ArgumentConvention::Vacant,
        }
    }

    /// Construct a hidden callable-environment argument.
    pub const fn callable_environment(operand: Operand) -> Self {
        Self {
            operand,
            convention: ArgumentConvention::CallableEnvironment,
        }
    }
}

/// One typed MIR body. Local, place, block, and scope IDs are body-scoped.
#[derive(Debug, Clone)]
pub struct Body<Ty, Op> {
    /// Globally unique body identity.
    pub id: BodyId,
    /// The signature that describes this body's interface.
    pub signature: SignatureId,
    /// The body category.
    pub kind: BodyKind,
    /// Declared locals in allocation order.
    pub locals: Arena<LocalId, LocalDecl<Ty>>,
    /// Places in allocation order.
    pub places: Arena<PlaceId, Place>,
    /// Basic blocks in allocation order.
    pub blocks: Arena<BlockId, BasicBlock<Op>>,
    /// Lexical scopes in allocation order.
    pub scopes: Arena<ScopeId, ScopeData>,
    /// The first block to execute.
    pub entry: BlockId,
    /// The local that carries an ordinary return value.
    pub return_local: LocalId,
}

/// A typed MIR body with resolved `TypeId` locals and concrete operations.
pub type TypedBody = Body<TypeId, Operation>;

impl TypedBody {
    /// Source location for an instruction or its block terminator.
    pub fn source_span(&self, point: crate::ids::ProgramPoint) -> Option<crate::ids::Span> {
        Some(match self.point_ref(point)? {
            PointRef::Operation(op) => op.source.primary,
            PointRef::Terminator(term) => term.source.primary,
        })
    }
}

/// A reference to either an operation or a block terminator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PointRef<'a, Op> {
    /// A non-terminating operation at the point.
    Operation(&'a Op),
    /// The block terminator at the point.
    Terminator(&'a Terminator),
}

impl<'a, Op> PointRef<'a, Op> {
    /// Return the operation when the point is not a terminator.
    pub const fn as_operation(self) -> Option<&'a Op> {
        match self {
            PointRef::Operation(operation) => Some(operation),
            PointRef::Terminator(_) => None,
        }
    }

    /// Return the terminator when the point is the terminator.
    pub const fn as_terminator(self) -> Option<&'a Terminator> {
        match self {
            PointRef::Operation(_) => None,
            PointRef::Terminator(terminator) => Some(terminator),
        }
    }
}

impl<Ty, Op> Body<Ty, Op> {
    /// Resolve a local declaration.
    pub fn local(&self, id: LocalId) -> Option<&LocalDecl<Ty>> {
        self.locals.get(id)
    }

    /// Resolve a local's declared type.
    pub fn local_type(&self, id: LocalId) -> Option<&Ty> {
        self.local(id).map(|decl| &decl.ty)
    }

    /// Resolve a place.
    pub fn place(&self, id: PlaceId) -> Option<&Place> {
        self.places.get(id)
    }

    /// Resolve a basic block.
    pub fn block(&self, id: BlockId) -> Option<&BasicBlock<Op>> {
        self.blocks.get(id)
    }

    /// Resolve scope metadata.
    pub fn scope(&self, id: ScopeId) -> Option<&ScopeData> {
        self.scopes.get(id)
    }

    /// The entry block, when it exists.
    pub fn entry_block(&self) -> Option<&BasicBlock<Op>> {
        self.block(self.entry)
    }

    /// Iterate over locals in allocation order.
    pub fn iter_locals(&self) -> impl Iterator<Item = (LocalId, &LocalDecl<Ty>)> + '_ {
        self.locals.iter()
    }

    /// Iterate over places in allocation order.
    pub fn iter_places(&self) -> impl Iterator<Item = (PlaceId, &Place)> + '_ {
        self.places.iter()
    }

    /// Iterate over blocks in allocation order.
    pub fn iter_blocks(&self) -> impl Iterator<Item = (BlockId, &BasicBlock<Op>)> + '_ {
        self.blocks.iter()
    }

    /// Iterate over scopes in allocation order.
    pub fn iter_scopes(&self) -> impl Iterator<Item = (ScopeId, &ScopeData)> + '_ {
        self.scopes.iter()
    }

    /// Number of operations in a block, when the block exists.
    pub fn operation_count(&self, block: BlockId) -> Option<u32> {
        let block = self.block(block)?;
        u32::try_from(block.operations.len()).ok()
    }

    /// The program point that names a block's terminator.
    pub fn terminator_point(&self, block: BlockId) -> Option<crate::ids::ProgramPoint> {
        let count = self.operation_count(block)?;
        Some(crate::ids::ProgramPoint::terminator(block, count))
    }

    /// Validate and return a program point for `(block, operation)`.
    ///
    /// `operation == block.operations.len()` names the terminator.
    pub fn point(&self, block: BlockId, operation: u32) -> Option<crate::ids::ProgramPoint> {
        let count = self.operation_count(block)?;
        if operation <= count {
            Some(crate::ids::ProgramPoint::new(block, operation))
        } else {
            None
        }
    }

    /// Resolve a program point to an operation or terminator reference.
    pub fn point_ref(&self, point: crate::ids::ProgramPoint) -> Option<PointRef<'_, Op>> {
        let block = self.block(point.block)?;
        let operation = point.operation as usize;
        if operation > block.operations.len() {
            return None;
        }
        if operation == block.operations.len() {
            Some(PointRef::Terminator(&block.terminator))
        } else {
            Some(PointRef::Operation(block.operations.get(operation)?))
        }
    }

    /// Resolve a non-terminator program point.
    pub fn operation_at(&self, point: crate::ids::ProgramPoint) -> Option<&Op> {
        self.point_ref(point)?.as_operation()
    }

    /// Resolve a terminator program point.
    pub fn terminator_at(&self, point: crate::ids::ProgramPoint) -> Option<&Terminator> {
        self.point_ref(point)?.as_terminator()
    }
}

/// A declared callable signature.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Signature {
    /// Written parameters in declaration order.
    pub parameters: Vec<ParameterContract>,
    /// The result type. For a generator this remains the declared result.
    pub result: TypeId,
    /// The signature category.
    pub kind: SignatureKind,
    /// Generic parameters in declaration order.
    pub generic_params: Vec<GenericParamId>,
    /// The declared yielded type for generators.
    pub yielded: Option<TypeId>,
}

impl Signature {
    /// Construct a signature.
    pub fn new(
        parameters: Vec<ParameterContract>,
        result: TypeId,
        kind: SignatureKind,
        generic_params: Vec<GenericParamId>,
        yielded: Option<TypeId>,
    ) -> Self {
        Self {
            parameters,
            result,
            kind,
            generic_params,
            yielded,
        }
    }

    /// Construct a non-generic signature without a yielded type.
    pub fn simple(parameters: Vec<ParameterContract>, result: TypeId, kind: SignatureKind) -> Self {
        Self::new(parameters, result, kind, Vec::new(), None)
    }

    /// Number of written parameters.
    pub fn parameter_count(&self) -> usize {
        self.parameters.len()
    }

    /// Resolve one parameter contract.
    pub fn parameter(&self, index: usize) -> Option<&ParameterContract> {
        self.parameters.get(index)
    }

    /// True when this signature describes a generator.
    pub const fn is_generator(&self) -> bool {
        matches!(self.kind, BodyKind::Generator)
    }
}

/// Dense signature storage indexed by `SignatureId`.
pub type Signatures = Arena<SignatureId, Signature>;

/// Owns the signature table for one compilation.
#[derive(Debug, Clone, Default)]
pub struct SignatureTable {
    signatures: Signatures,
}

impl SignatureTable {
    /// Create an empty signature table.
    pub fn new() -> Self {
        Self {
            signatures: Signatures::new(),
        }
    }

    /// Store a signature and return its fresh ID.
    pub fn alloc(&mut self, signature: Signature) -> Result<SignatureId, IdOverflow> {
        self.signatures.alloc(signature)
    }

    /// Resolve a signature.
    pub fn get(&self, id: SignatureId) -> Option<&Signature> {
        self.signatures.get(id)
    }

    /// The number of stored signatures.
    pub fn len(&self) -> usize {
        self.signatures.len()
    }

    /// True when no signature is stored.
    pub fn is_empty(&self) -> bool {
        self.signatures.is_empty()
    }

    /// Iterate signatures in allocation order.
    pub fn iter(&self) -> impl Iterator<Item = (SignatureId, &Signature)> + '_ {
        self.signatures.iter()
    }

    /// Borrow the underlying signature arena.
    pub fn arena(&self) -> &Signatures {
        &self.signatures
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::{ProgramPoint, Span};

    fn source() -> SourceRef {
        SourceRef::new(Span::synthetic())
    }

    fn local<Ty: Clone>(ty: Ty, scope: ScopeId) -> LocalDecl<Ty> {
        LocalDecl::new(
            ty,
            source(),
            scope,
            LocalRole::Binding,
            BindingMutability::Immutable,
        )
    }

    #[test]
    fn program_points_distinguish_operations_and_terminators() {
        let mut locals = Arena::new();
        let ret = locals
            .alloc(local(TypeId::from_u32(0), ScopeId::from_u32(0)))
            .unwrap();
        let mut blocks = Arena::new();
        let block = blocks
            .alloc(BasicBlock::with_operations(
                vec![
                    Operation::new(source(), OperationKind::StorageLive(ret)),
                    Operation::new(source(), OperationKind::StorageDead(ret)),
                ],
                Terminator::new(source(), TerminatorKind::Return),
            ))
            .unwrap();
        let mut scopes = Arena::new();
        scopes.alloc(ScopeData::new(None, None)).unwrap();
        let body = TypedBody {
            id: BodyId::from_u32(0),
            signature: SignatureId::from_u32(0),
            kind: BodyKind::Function,
            locals,
            places: Arena::new(),
            blocks,
            scopes,
            entry: block,
            return_local: ret,
        };

        assert_eq!(body.operation_count(block), Some(2));
        assert_eq!(
            body.terminator_point(block),
            Some(ProgramPoint::new(block, 2))
        );
        assert!(matches!(
            body.point_ref(ProgramPoint::new(block, 0)),
            Some(PointRef::Operation(_))
        ));
        assert!(matches!(
            body.point_ref(ProgramPoint::new(block, 2)),
            Some(PointRef::Terminator(_))
        ));
        assert!(body.point_ref(ProgramPoint::new(block, 3)).is_none());
        assert!(body.operation_at(ProgramPoint::new(block, 2)).is_none());
        assert!(body.terminator_at(ProgramPoint::new(block, 2)).is_some());
        assert!(body.point(block, 3).is_none());
        assert_eq!(body.point(block, 2), Some(ProgramPoint::new(block, 2)));
    }

    #[test]
    fn signature_table_assigns_deterministic_ids() {
        let mut table = SignatureTable::new();
        let first = table
            .alloc(Signature::simple(
                Vec::new(),
                TypeId::from_u32(0),
                BodyKind::Function,
            ))
            .unwrap();
        let second = table
            .alloc(Signature::simple(
                Vec::new(),
                TypeId::from_u32(0),
                BodyKind::Generator,
            ))
            .unwrap();

        assert_eq!(first, SignatureId::from_u32(0));
        assert_eq!(second, SignatureId::from_u32(1));
        assert!(!table.get(first).unwrap().is_generator());
        assert!(table.get(second).unwrap().is_generator());
        assert_eq!(table.len(), 2);
        assert!(!table.is_empty());
    }
}
