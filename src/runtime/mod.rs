//! Concrete interpreter: storage, values, loans, numeric rules, and execution.
//!
//! The concrete model is independent of `analysis`. It executes typed non-SSA
//! MIR directly and performs its own initialization, relocation, loan, and
//! permission checks. Deliberate invalid MIR produces structured resource
//! violations instead of panicking.

pub mod domains;
pub mod error;
#[cfg(unix)]
pub(crate) mod host;
pub mod loans;
pub mod machine;
pub mod matrix;
pub mod numeric;
pub mod program;
pub mod storage;
pub mod sync;
pub mod trace;
pub mod value;

pub use crate::types::prelude::IntrinsicKind;
pub use domains::{DomainInstance, DomainStore};
pub use error::{
    AbortReason, AbortReasonKind, ExecutionLimit, ExecutionLimits, ExecutionOutcome, ResourceError,
    ResourceErrorKind, RuntimeError, RuntimeErrorKind, UnsupportedFeature,
};
pub use loans::{
    ConcreteFootprint, Controller, LoanInstance, LoanStore, PermissionStore, RestorationObligation,
};
pub use machine::{Activation, EntryValue, HostServices, Machine, ReturnContinuation};
pub use matrix::{
    recombine_membership, validate_stride, LayoutError, LayoutErrorCategory, MatrixDependency,
    MatrixValue, RecombinationError, RowLayoutValue, RowViewValue,
};
pub use numeric::{FloatValue, IntegerValue, NumericError, NumericValue};
pub use program::{
    FieldLayout, OptionLayout, ParseI64Layout, RecordLayout, ResultLayout, RowLayoutLayout,
    RuntimeLayouts, RuntimePrelude, RuntimeProgram, VariantLayout,
};
pub use storage::{Allocation, AllocationKind, Cell, CellState, Storage};
pub use trace::{TraceEvent, TraceEventKind, TraceId, TraceSink};
pub use value::{
    AggregateShape, AggregateValue, ArrayHandle, BoxHandle, ObservedValue, ReferenceTarget,
    ReferenceValue, RuntimeValue, ValueOccurrenceId,
};
