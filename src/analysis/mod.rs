//! Abstract capability analysis: facts, queries, transfers, and tabulation.
//!
//! M1 provides the base abstract-domain core:
//!
//! - [`facts`] contains the typed may/must atomic vocabulary.
//! - [`partitions`] defines finite observation keys.
//! - [`state`] defines base and partitioned abstract states with order, join,
//!   normalization, and consistency validation.
//! - [`query`] contains pure evidence-returning semantic queries.
//! - [`limits`] contains analysis budgets and structured incompleteness errors.
//! - [`shape`] contains the immutable prepared context shape.
//! - [`transfer`] contains checked abstract transfer rules for the M1 MIR
//!   resource subset.
//! - [`solver`] contains the deterministic one-body worklist.
//! - [`prepare`] allocates globally unique prepared body shapes and generic
//!   instantiations.
//! - [`context`] contains the immutable context/waiters tables.
//! - [`boundary`] contains pure call-entry and call-exit mappings.
//!
//! Family and high-level frame rules are later milestones.

pub mod boundary;
pub mod cleanup;
pub mod context;
pub mod facts;
mod guarded_moves;
mod integer_ranges;
pub mod limits;
pub mod partitions;
pub mod point_states;
pub mod prepare;
pub mod query;
pub mod shape;
pub mod solver;
pub mod specialization;
pub mod state;
pub mod transfer;

pub use boundary::{
    apply_callable_exit, apply_exit, enter_call, enter_call_with_suspended,
    enter_callable_call_with_suspended, CallBoundaryError, CallBoundaryFeature, CallMapping,
};
pub use cleanup::{ordered_cleanup_roots, root_region, validate_cleanup_set, CleanupSetError};
pub use context::{
    table_counts, ContextData, ContextKey, ContextTable, ExitLabel, TableCounts, Waiter,
    WaiterTable,
};
pub use facts::{
    CardinalityClass, DependencyTarget, FamilyMemberKey, GroupMask, GroupMaskIndexError,
    GroupRoleId, InitAlternative, MayFact, MustFact, RestorationContractId, GROUP_MASK_BITS,
    GROUP_MASK_WORDS,
};
pub use limits::{AnalysisIncomplete, AnalysisLimits, LimitCounts, LimitKind};
pub use partitions::{ObservationLabel, PartitionKey};
pub use prepare::{
    canonicalize_type_args, prepare_body_shape, type_args_equal, BodyRoleAllocator, PrepareError,
    PreparedBodyShape, PreparedBodyShapeTable, RoleAllocator,
};
pub use query::{
    check_exit_obligations, check_exit_obligations_with_vacancy, definitely_field_full,
    definitely_field_vacant, definitely_full, definitely_vacant, frame_completed, has_access,
    has_package_control, has_present_occurrence, may_overlap, surviving_address_requirements,
    surviving_lifetime_requirements, AccessKind, AddressRequirement, ExitObligation,
    ExitObligationFailure, ExitObligationKind, FactCheck, FactEvidence, LifetimeRequirement,
    MissingObligation, MissingReason, Overlap, OverlapEvidence, Presence, PresenceEvidence,
};
pub use shape::{
    BorrowRoles, ContextShape, ContextShapeBuilder, FieldPath, FieldStep, FrameValueSchema,
    GeneratorFrameSchema, GeneratorInternalRoles, MatrixRoles, OwnershipConvention, ResultExit,
    ResumeRoles, VariantObservation,
};
pub use solver::{
    analyze_body, analyze_program, AnalysisError, AnalysisFailure, BodyAnalysis, ProgramAnalysis,
    WorkItem,
};
pub use specialization::{
    check_inline_layout, prepare_specializations, PreparationError, SpecializationError,
    SpecializationLimits, SpecializationState, SpecializationTable, TypeSummary,
};
pub use state::{AbstractState, BaseState, ConsistencyError};
pub use transfer::{
    join_edges, transfer_operation, transfer_terminator, CheckedEdges, CheckedStep,
    FrameSuspension, UnsupportedFeature, UnsupportedOp,
};
