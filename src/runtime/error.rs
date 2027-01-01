//! Structured interpreter errors, abort reasons, and limits.

use std::fmt;

use crate::ids::{ProgramPoint, Span};
use crate::mir::AssumptionKind;

use super::value::ObservedValue;

/// A deliberate resource failure detected by the concrete model.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ResourceErrorKind {
    /// The evaluated operands contradict a local unsafe claim.
    FalseAssumption {
        /// The relation that the source author promised.
        kind: AssumptionKind,
        /// The claim itself, including its anchor.
        span: Span,
    },
    /// The place names storage that was never initialized.
    UninitializedUse,
    /// The place names a value that was already moved out.
    UseAfterMove,
    /// The place names storage whose lifetime has ended.
    StaleReference,
    /// A reference target allocation has been released.
    DeadAllocation,
    /// A reference's authorizing loan no longer exists.
    DanglingLoan,
    /// The operation conflicts with an active loan.
    LoanConflict,
    /// A move or overwrite would relocate a borrowed address.
    MoveBlockedByLoan,
    /// An exclusive authority requirement failed.
    ExclusiveConflict,
    /// A shared authority requirement failed.
    SharedConflict,
    /// A parent loan is suspended by a live child.
    SuspendedAuthority,
    /// The source is still required by a surviving external holder.
    ExternalSurvivor,
    /// The destination already contains a value where vacancy was required.
    DestinationOccupied,
    /// The operation references an invalid runtime identity.
    InvalidIdentity,
    /// A token or relationship invariant failed.
    PermissionInvariant,
    /// A deterministic identity or capacity domain was exhausted.
    ResourceLimit,
}

impl ResourceErrorKind {
    /// A stable short description.
    pub const fn message(self) -> &'static str {
        match self {
            ResourceErrorKind::FalseAssumption { .. } => "false unsafe assumption",
            ResourceErrorKind::UninitializedUse => "use of uninitialized storage",
            ResourceErrorKind::UseAfterMove => "use of moved storage",
            ResourceErrorKind::StaleReference => "use of stale reference",
            ResourceErrorKind::DeadAllocation => "reference into released allocation",
            ResourceErrorKind::DanglingLoan => "reference with missing loan",
            ResourceErrorKind::LoanConflict => "conflicting loan",
            ResourceErrorKind::MoveBlockedByLoan => "move blocked by live address requirement",
            ResourceErrorKind::ExclusiveConflict => "exclusive access conflict",
            ResourceErrorKind::SharedConflict => "shared access conflict",
            ResourceErrorKind::SuspendedAuthority => {
                "parent authority is suspended by a child loan"
            }
            ResourceErrorKind::ExternalSurvivor => "surviving external holder blocks invalidation",
            ResourceErrorKind::DestinationOccupied => "destination is already initialized",
            ResourceErrorKind::InvalidIdentity => "invalid concrete identity",
            ResourceErrorKind::PermissionInvariant => "permission invariant violated",
            ResourceErrorKind::ResourceLimit => "runtime resource capacity exhausted",
        }
    }
}

/// A resource violation with a stable kind, message, and optional point.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResourceError {
    /// The failure category.
    pub kind: ResourceErrorKind,
    /// A deterministic human-readable detail.
    pub message: String,
    /// The point at which the failure was detected.
    pub point: Option<ProgramPoint>,
}

impl ResourceError {
    /// Construct a resource error without an attached point.
    pub fn new(kind: ResourceErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
            point: None,
        }
    }

    /// Attach a program point when one is not already present.
    pub fn with_point(mut self, point: ProgramPoint) -> Self {
        if self.point.is_none() {
            self.point = Some(point);
        }
        self
    }

    /// Attach a program point unconditionally.
    pub fn at(mut self, point: ProgramPoint) -> Self {
        self.point = Some(point);
        self
    }
}

impl fmt::Display for ResourceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.kind.message(), self.message)
    }
}

impl std::error::Error for ResourceError {}

/// Malformed runtime input rather than a deliberate resource failure.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RuntimeErrorKind {
    /// Building, starting, or communicating with a foreign execution host failed.
    ForeignHost,
    /// An execution-local compiler service rejected the request.
    HostService,
    /// The requested body is not in the runtime program.
    UnknownBody,
    /// A local identity is outside the owning activation's local table.
    UnknownLocal,
    /// A place identity is not declared by the body.
    UnknownPlace,
    /// A projection is invalid for the current runtime value.
    InvalidProjection,
    /// A type layout is missing or inconsistent.
    InvalidLayout,
    /// An operand type is wrong for the operation.
    TypeMismatch,
    /// The constant identity is absent from the constant pool.
    UnknownConstant,
    /// An activation or cell identity was not produced by this machine.
    InvalidIdentity,
    /// The operation's specified behavior is not implemented yet.
    Unsupported,
    /// A deterministic identity or capacity domain was exhausted.
    ResourceLimit,
    /// A storage operation would exceed an execution budget.
    Limit(ExecutionLimit),
}

impl RuntimeErrorKind {
    /// A stable short description.
    pub const fn message(self) -> &'static str {
        match self {
            RuntimeErrorKind::ForeignHost => "foreign host error",
            RuntimeErrorKind::HostService => "host service request failed",
            RuntimeErrorKind::UnknownBody => "unknown body",
            RuntimeErrorKind::UnknownLocal => "unknown local",
            RuntimeErrorKind::UnknownPlace => "unknown place",
            RuntimeErrorKind::InvalidProjection => "invalid projection",
            RuntimeErrorKind::InvalidLayout => "invalid runtime layout",
            RuntimeErrorKind::TypeMismatch => "operand type mismatch",
            RuntimeErrorKind::UnknownConstant => "unknown constant",
            RuntimeErrorKind::InvalidIdentity => "invalid runtime identity",
            RuntimeErrorKind::Unsupported => "unsupported operation",
            RuntimeErrorKind::ResourceLimit => "runtime resource capacity exhausted",
            RuntimeErrorKind::Limit(limit) => limit.message(),
        }
    }
}

/// A malformed-program error. This is not a source-language outcome.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeError {
    /// The failure category.
    pub kind: RuntimeErrorKind,
    /// A deterministic detail message.
    pub message: String,
    /// The point at which the failure was detected.
    pub point: Option<ProgramPoint>,
}

impl RuntimeError {
    /// Construct a runtime error without an attached point.
    pub fn new(kind: RuntimeErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
            point: None,
        }
    }

    /// Attach a program point when one is not already present.
    pub fn with_point(mut self, point: ProgramPoint) -> Self {
        if self.point.is_none() {
            self.point = Some(point);
        }
        self
    }
}

impl fmt::Display for RuntimeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.kind.message(), self.message)
    }
}

impl std::error::Error for RuntimeError {}

/// The source-level reason an execution aborted.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AbortReasonKind {
    /// An explicit `Abort` terminator.
    SourceAbort,
    /// A checked proof assertion evaluated to false.
    ProofAssertion,
    /// Checked integer arithmetic overflowed.
    ArithmeticOverflow,
    /// Integer division or remainder by zero.
    DivisionByZero,
    /// A shift count was invalid.
    InvalidShift,
    /// A numeric `as` conversion was invalid.
    ConversionFailure,
    /// An array or slice index was out of bounds.
    BoundsFailure,
    /// An allocation could not be represented.
    AllocationFailure,
}

impl AbortReasonKind {
    /// A stable short description.
    pub const fn message(self) -> &'static str {
        match self {
            AbortReasonKind::SourceAbort => "source abort",
            AbortReasonKind::ProofAssertion => "proof assertion failed",
            AbortReasonKind::ArithmeticOverflow => "integer overflow",
            AbortReasonKind::DivisionByZero => "division by zero",
            AbortReasonKind::InvalidShift => "invalid shift count",
            AbortReasonKind::ConversionFailure => "conversion out of range",
            AbortReasonKind::BoundsFailure => "index out of bounds",
            AbortReasonKind::AllocationFailure => "allocation failure",
        }
    }
}

/// A source abort with its category and detail.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AbortReason {
    /// The source-level category.
    pub kind: AbortReasonKind,
    /// A deterministic detail message.
    pub message: String,
}

impl AbortReason {
    /// Construct an abort reason.
    pub fn new(kind: AbortReasonKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
        }
    }
}

impl fmt::Display for AbortReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.kind.message())?;
        if !self.message.is_empty() && self.message != self.kind.message() {
            write!(f, ": {}", self.message)?;
        }
        Ok(())
    }
}

/// Identifies the MIR feature involved in an unsupported execution path.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UnsupportedFeature {
    /// A prepared cleanup set.
    CleanupSet,
    /// Generator suspension.
    Suspend,
    /// Generator completion.
    CompleteGenerator,
    /// Generator construction or resumption.
    GeneratorResume,
    /// A prepared generator frame layout is unavailable.
    GeneratorFrameLayout,
    /// The prelude `Option` metadata needed for a resume result is unavailable.
    GeneratorOption,
    /// Compiler-known intrinsic dispatch.
    Intrinsic,
    /// Entering a C binding requires the native backend.
    ForeignCall,
    /// An unsupported call argument convention.
    CallArgument,
    /// An unsupported constant form.
    Constant,
    /// An unsupported body kind.
    BodyKind,
}

impl UnsupportedFeature {
    /// A stable short description.
    pub const fn message(self) -> &'static str {
        match self {
            UnsupportedFeature::CleanupSet => "prepared cleanup sets are not implemented",
            UnsupportedFeature::Suspend => "generator suspension is not implemented",
            UnsupportedFeature::CompleteGenerator => "generator completion is not implemented",
            UnsupportedFeature::GeneratorResume => "generator resume is not implemented",
            UnsupportedFeature::GeneratorFrameLayout => {
                "a prepared generator frame layout is not available"
            }
            UnsupportedFeature::GeneratorOption => {
                "generator resume needs prelude Option variant metadata"
            }
            UnsupportedFeature::Intrinsic => "intrinsic dispatch is not implemented",
            UnsupportedFeature::ForeignCall => {
                "a C call requires a checked program with a host binding"
            }
            UnsupportedFeature::CallArgument => "this call argument convention is not implemented",
            UnsupportedFeature::Constant => "this constant form is not implemented",
            UnsupportedFeature::BodyKind => "this body kind is not implemented",
        }
    }
}

/// One execution limit category.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExecutionLimit {
    /// The execution's wall-clock deadline was reached.
    Deadline,
    /// The instruction budget was exhausted.
    Instructions,
    /// The activation budget was exhausted.
    Activations,
    /// The cell budget was exhausted.
    Cells,
    /// Too many cell records would be held at once.
    RetainedCells,
    /// A deterministic runtime identity domain was exhausted.
    Identities,
    /// A deterministic runtime capacity allocation was exhausted.
    Capacity,
}

impl ExecutionLimit {
    /// A stable short description.
    pub const fn message(self) -> &'static str {
        match self {
            ExecutionLimit::Deadline => "execution deadline reached",
            ExecutionLimit::Instructions => "instruction limit reached",
            ExecutionLimit::Activations => "activation limit reached",
            ExecutionLimit::Cells => "cell limit reached",
            ExecutionLimit::RetainedCells => "retained cell limit reached",
            ExecutionLimit::Identities => "runtime identity limit reached",
            ExecutionLimit::Capacity => "runtime capacity limit reached",
        }
    }
}

/// Execution budgets. Unset budgets are unlimited.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExecutionLimits {
    /// Maximum operations plus terminators to execute.
    pub max_instructions: Option<u64>,
    /// Maximum simultaneous activations.
    pub max_activations: Option<u64>,
    /// Maximum allocated cells over the whole execution.
    pub max_cells: Option<u64>,
}

impl ExecutionLimits {
    /// No explicit limits.
    pub const fn unlimited() -> Self {
        Self {
            max_instructions: None,
            max_activations: None,
            max_cells: None,
        }
    }

    /// A limit on executed MIR points.
    pub const fn with_instruction_limit(limit: u64) -> Self {
        Self {
            max_instructions: Some(limit),
            max_activations: None,
            max_cells: None,
        }
    }
}

impl Default for ExecutionLimits {
    fn default() -> Self {
        Self::unlimited()
    }
}

/// The complete public execution result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExecutionOutcome {
    /// All unfinished tasks are waiting for a join. No source cleanup ran.
    Stalled {
        /// The final join instruction.
        point: ProgramPoint,
        /// Bytes emitted before all tasks blocked.
        output: Vec<u8>,
    },
    /// The entry body returned a value.
    Returned {
        /// A cloneable snapshot of the returned value.
        value: ObservedValue,
        /// Bytes emitted by the machine.
        output: Vec<u8>,
    },
    /// The source aborted. No source cleanup ran.
    Aborted {
        /// The abort category and detail.
        reason: AbortReason,
        /// The span of the aborting operation.
        span: Span,
        /// Active call sites in the aborting task, innermost first.
        callers: Vec<Span>,
        /// Bytes emitted before the abort.
        output: Vec<u8>,
    },
    /// The concrete resource model detected an invalid operation.
    ResourceViolation {
        /// The structured violation.
        violation: ResourceError,
        /// The trace identity at the failure.
        trace: super::trace::TraceId,
        /// Bytes emitted before the failure.
        output: Vec<u8>,
    },
    /// An execution budget was exhausted. No source cleanup ran.
    Incomplete {
        /// The exhausted budget.
        limit: ExecutionLimit,
        /// The point at which execution stopped.
        point: ProgramPoint,
        /// Bytes emitted before stopping.
        output: Vec<u8>,
    },
    /// A development-only unsupported MIR feature was reached.
    Unsupported {
        /// The unsupported feature.
        feature: UnsupportedFeature,
        /// The point at which it was reached.
        point: ProgramPoint,
        /// The trace identity at the failure.
        trace: super::trace::TraceId,
        /// Bytes emitted before stopping.
        output: Vec<u8>,
    },
    /// The supplied MIR was malformed for the interpreter.
    RuntimeError {
        /// The structured error.
        error: RuntimeError,
        /// The trace identity at the failure.
        trace: super::trace::TraceId,
        /// Bytes emitted before stopping.
        output: Vec<u8>,
    },
}
