//! Concrete-to-abstract correspondence checks.
//!
//! [`observe()`] projects a concrete [`crate::runtime::Machine`] state into the
//! finite [`MayObs`]/[`MustObs`] vocabulary. [`correspondence`] checks that a
//! concrete observation is covered by the abstract state at a selected
//! reachable partition. The implementation never calls an abstract transfer to
//! predict facts.

pub mod correspondence;
pub mod observe;

pub use correspondence::{
    check_correspondence, check_observation, CorrespondenceReport, Mismatch, MismatchKind,
};
pub use observe::{
    observe, observe_parts, observe_with, CellObservation, ConcreteObservation, LoanObservation,
    MayObs, MustObs, ObservationConfig, RoleInterpretation,
};
