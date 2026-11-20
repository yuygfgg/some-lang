//! Pure evidence-returning queries over abstract states.
//!
//! Queries never mutate state. A guarantee requires the corresponding must fact
//! in every reachable partition. An empty (unreachable) state is handled
//! vacuously for fact guarantees; presence and overlap queries report
//! [`MissingReason::Unreachable`] because they do not describe a continuation.
//!
//! Absence of `MayAlias` is never used as a separation proof. Only an explicit
//! `Separate` must fact proves disjointness.

use std::collections::BTreeSet;
use std::fmt;

use crate::ids::{AllocationRoleId, BoundaryPortId, LoanRoleId, SlotId, StorageRoleId};

use super::facts::{MayFact, MustFact};
use super::partitions::PartitionKey;
use super::state::{AbstractState, BaseState};

/// A typed reason that a query did not establish its guarantee.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum MissingReason {
    /// The queried state has no reachable partition.
    Unreachable,
    /// A reachable partition lacks the required must fact.
    MissingMustFact {
        /// The partition that lacks the fact.
        partition: PartitionKey,
        /// The required fact.
        fact: MustFact,
    },
    /// No cardinality facts describe the slot.
    MissingCardinality {
        /// The queried slot.
        slot: SlotId,
    },
    /// Reachable partitions disagree about presence or provide no facts.
    AmbiguousCardinality {
        /// The queried slot.
        slot: SlotId,
    },
    /// Neither a separation guarantee nor a possible alias is available.
    NoSeparationOrAlias {
        /// First storage role in canonical order.
        left: StorageRoleId,
        /// Second storage role in canonical order.
        right: StorageRoleId,
    },
}

impl fmt::Display for MissingReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MissingReason::Unreachable => f.write_str("state is unreachable"),
            MissingReason::MissingMustFact { partition, fact } => {
                write!(f, "partition {partition} does not guarantee {fact}")
            }
            MissingReason::MissingCardinality { slot } => {
                write!(f, "no cardinality facts describe {slot}")
            }
            MissingReason::AmbiguousCardinality { slot } => {
                write!(f, "cardinality facts for {slot} do not agree")
            }
            MissingReason::NoSeparationOrAlias { left, right } => {
                write!(f, "no separation or alias evidence for {left} and {right}")
            }
        }
    }
}

/// Evidence for a guaranteed must fact.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FactEvidence {
    /// The guaranteed fact.
    pub fact: MustFact,
    /// Partitions in which the fact was verified, in key order.
    pub partitions: BTreeSet<PartitionKey>,
}

impl FactEvidence {
    /// True when the state was unreachable and the guarantee is vacuous.
    pub fn is_vacuous(&self) -> bool {
        self.partitions.is_empty()
    }
}

/// The result of a definite fact query.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FactCheck {
    /// The fact holds in every reachable partition.
    Guaranteed(FactEvidence),
    /// A reachable partition does not guarantee the fact.
    Missing(MissingReason),
}

impl FactCheck {
    /// True for [`FactCheck::Guaranteed`].
    pub fn is_guaranteed(&self) -> bool {
        matches!(self, Self::Guaranteed(_))
    }

    /// Borrow the missing reason, if any.
    pub fn missing(&self) -> Option<&MissingReason> {
        match self {
            Self::Guaranteed(_) => None,
            Self::Missing(reason) => Some(reason),
        }
    }

    /// Borrow the evidence, if guaranteed.
    pub fn evidence(&self) -> Option<&FactEvidence> {
        match self {
            Self::Guaranteed(evidence) => Some(evidence),
            Self::Missing(_) => None,
        }
    }
}

/// Definite initialization query.
pub fn definitely_full(state: &AbstractState, slot: SlotId) -> FactCheck {
    check_must_fact(state, MustFact::Full(slot))
}

/// Definite vacancy query. This only succeeds from an explicit `Vacant`
/// guarantee; missing `Full` is not vacancy.
pub fn definitely_vacant(state: &AbstractState, slot: SlotId) -> FactCheck {
    check_must_fact(state, MustFact::Vacant(slot))
}

/// Definite field-initialization query for a prepared aggregate field slot.
pub fn definitely_field_full(state: &AbstractState, field: SlotId) -> FactCheck {
    check_must_fact(state, MustFact::FieldFull(field))
}

/// Definite field-vacancy query. Missing `FieldFull` is not field vacancy.
pub fn definitely_field_vacant(state: &AbstractState, field: SlotId) -> FactCheck {
    check_must_fact(state, MustFact::FieldVacant(field))
}

/// Query whether a generator frame slot has definitely reached completion.
///
/// A completed frame resumes to `Option::None`; absence of this fact does not
/// prove that the frame is suspended.
pub fn frame_completed(state: &AbstractState, slot: SlotId) -> FactCheck {
    check_must_fact(state, MustFact::FrameCompleted(slot))
}

/// Access kinds that require distinct must facts.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum AccessKind {
    /// Read access.
    Read,
    /// Write access.
    Write,
    /// Resource ownership.
    Own,
    /// Package control.
    Control,
}

impl AccessKind {
    /// The must fact required for this access kind.
    pub const fn required_fact(self, slot: SlotId) -> MustFact {
        match self {
            AccessKind::Read => MustFact::CanRead(slot),
            AccessKind::Write => MustFact::CanWrite(slot),
            AccessKind::Own => MustFact::Owns(slot),
            AccessKind::Control => MustFact::ControlsPackage(slot),
        }
    }
}

impl fmt::Display for AccessKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AccessKind::Read => f.write_str("Read"),
            AccessKind::Write => f.write_str("Write"),
            AccessKind::Own => f.write_str("Own"),
            AccessKind::Control => f.write_str("Control"),
        }
    }
}

/// Check that every reachable partition guarantees the requested access.
pub fn has_access(state: &AbstractState, slot: SlotId, access: AccessKind) -> FactCheck {
    check_must_fact(state, access.required_fact(slot))
}

/// Check guaranteed package control.
pub fn has_package_control(state: &AbstractState, slot: SlotId) -> FactCheck {
    check_must_fact(state, MustFact::ControlsPackage(slot))
}

/// Evidence for a presence or absence conclusion.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PresenceEvidence {
    /// The queried slot.
    pub slot: SlotId,
    /// Partitions supporting the conclusion, in key order.
    pub partitions: BTreeSet<PartitionKey>,
}

/// The result of a presence query.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Presence {
    /// Every reachable partition has a `One` or `Many` cardinality.
    Present(PresenceEvidence),
    /// Every reachable partition has only `Zero` cardinality facts.
    Absent(PresenceEvidence),
    /// Cardinality facts are absent, mixed, or ambiguous.
    Unknown(MissingReason),
}

/// Determine presence from cardinality may facts.
///
/// Per partition, a `One` or `Many` fact means present, and `Zero` alone means
/// absent. No cardinality facts mean unknown. A partition with both present and
/// zero alternatives counts as present because a present occurrence is possible,
/// but differing conclusions across partitions make the global result unknown.
pub fn has_present_occurrence(state: &AbstractState, slot: SlotId) -> Presence {
    let mut present = BTreeSet::new();
    let mut absent = BTreeSet::new();
    let mut unknown = false;
    let mut reachable = false;

    for (partition, base) in state.iter() {
        let BaseState::Reachable { may, .. } = base else {
            continue;
        };
        reachable = true;

        let mut partition_present = false;
        let mut partition_zero = false;
        for fact in may {
            if let MayFact::Cardinality(candidate, class) = fact {
                if *candidate != slot {
                    continue;
                }
                match class {
                    super::facts::CardinalityClass::Zero => partition_zero = true,
                    super::facts::CardinalityClass::One | super::facts::CardinalityClass::Many => {
                        partition_present = true
                    }
                }
            }
        }

        if partition_present {
            present.insert(partition.clone());
        } else if partition_zero {
            absent.insert(partition.clone());
        } else {
            unknown = true;
        }
    }

    if !reachable {
        return Presence::Unknown(MissingReason::Unreachable);
    }
    if !unknown && absent.is_empty() {
        return Presence::Present(PresenceEvidence {
            slot,
            partitions: present,
        });
    }
    if !unknown && present.is_empty() {
        return Presence::Absent(PresenceEvidence {
            slot,
            partitions: absent,
        });
    }
    if !unknown {
        return Presence::Unknown(MissingReason::AmbiguousCardinality { slot });
    }
    Presence::Unknown(MissingReason::MissingCardinality { slot })
}

/// Evidence for an overlap conclusion.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OverlapEvidence {
    /// First storage role in canonical order.
    pub left: StorageRoleId,
    /// Second storage role in canonical order.
    pub right: StorageRoleId,
    /// Partitions supporting the conclusion, in key order.
    pub partitions: BTreeSet<PartitionKey>,
}

/// The result of an overlap query.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Overlap {
    /// Every reachable partition guarantees `Separate`.
    ProvenDisjoint(OverlapEvidence),
    /// At least one reachable partition permits `MayAlias`.
    Possible(OverlapEvidence),
    /// Neither separation nor a possible alias is available.
    Unknown(MissingReason),
}

/// Determine whether two storage roles may overlap.
///
/// Only explicit may `MayAlias` facts establish a possible overlap. There is
/// currently no storage-level separation fact, so the absence of `MayAlias` is
/// never a separation proof: slot `Separate` facts live in a different
/// allocator domain and must not be reinterpreted as storage role indices.
pub fn may_overlap(state: &AbstractState, left: StorageRoleId, right: StorageRoleId) -> Overlap {
    let (left, right) = if left <= right {
        (left, right)
    } else {
        (right, left)
    };
    let alias = MayFact::MayAlias(left, right);

    let mut possible = BTreeSet::new();
    let mut reachable = false;

    for (partition, base) in state.iter() {
        let BaseState::Reachable { may, .. } = base else {
            continue;
        };
        reachable = true;
        if may.contains(&alias) {
            possible.insert(partition.clone());
        }
    }

    if !reachable {
        return Overlap::Unknown(MissingReason::Unreachable);
    }
    if !possible.is_empty() {
        return Overlap::Possible(OverlapEvidence {
            left,
            right,
            partitions: possible,
        });
    }
    Overlap::Unknown(MissingReason::NoSeparationOrAlias { left, right })
}

/// A surviving address requirement as `(loan, storage)`.
pub type AddressRequirement = (LoanRoleId, StorageRoleId);

/// A surviving allocation-lifetime requirement as `(loan, allocation)`.
pub type LifetimeRequirement = (LoanRoleId, AllocationRoleId);

/// Select live-loan address requirements that mention a moved storage role.
///
/// The result is the union over reachable partitions, in deterministic tuple
/// order.
pub fn surviving_address_requirements(
    state: &AbstractState,
    moved: &[StorageRoleId],
) -> BTreeSet<AddressRequirement> {
    let moved: BTreeSet<StorageRoleId> = moved.iter().copied().collect();
    let mut result = BTreeSet::new();

    for (_, base) in state.iter() {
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
            if let MayFact::NeedsAddress(loan, storage) = fact {
                if live.contains(loan) && moved.contains(storage) {
                    result.insert((*loan, *storage));
                }
            }
        }
    }

    result
}

/// Select live-loan lifetime requirements that mention a destroyed allocation.
///
/// The result is the union over reachable partitions, in deterministic tuple
/// order.
pub fn surviving_lifetime_requirements(
    state: &AbstractState,
    destroyed: &[AllocationRoleId],
) -> BTreeSet<LifetimeRequirement> {
    let destroyed: BTreeSet<AllocationRoleId> = destroyed.iter().copied().collect();
    let mut result = BTreeSet::new();

    for (_, base) in state.iter() {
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
            if let MayFact::NeedsLifetime(loan, allocation) = fact {
                if live.contains(loan) && destroyed.contains(allocation) {
                    result.insert((*loan, *allocation));
                }
            }
        }
    }

    result
}

/// How strongly an exclusive-reference parameter constrains its target.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum ExitObligationKind {
    /// An ordinary `&mut` target: the target must be full on every returning
    /// partition, including the error partition.
    Ordinary,
    /// An explicit `vacant &mut` target: `Ok` requires the target to be full,
    /// while `Err` may leave it vacant.
    Vacant,
}

impl fmt::Display for ExitObligationKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ExitObligationKind::Ordinary => f.write_str("ordinary"),
            ExitObligationKind::Vacant => f.write_str("vacant"),
        }
    }
}

/// One checked exit obligation for a boundary port's reference target.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct ExitObligation {
    /// The boundary port that owns the obligation.
    pub port: BoundaryPortId,
    /// The parameter slot that carries the reference.
    pub slot: SlotId,
    /// The exit contract for the referenced target.
    pub kind: ExitObligationKind,
}

impl ExitObligation {
    /// Construct an ordinary exclusive-reference exit obligation.
    pub const fn new(port: BoundaryPortId, slot: SlotId) -> Self {
        Self {
            port,
            slot,
            kind: ExitObligationKind::Ordinary,
        }
    }

    /// Construct an explicit-vacancy exit obligation.
    pub const fn vacant(port: BoundaryPortId, slot: SlotId) -> Self {
        Self {
            port,
            slot,
            kind: ExitObligationKind::Vacant,
        }
    }

    /// Set the obligation kind.
    pub const fn with_kind(mut self, kind: ExitObligationKind) -> Self {
        self.kind = kind;
        self
    }

    /// True when this obligation permits a vacant target on the error edge.
    pub const fn permits_error_vacancy(self) -> bool {
        matches!(self.kind, ExitObligationKind::Vacant)
    }
}

/// One missing exit obligation with its evidence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MissingObligation {
    /// The obligation that failed.
    pub obligation: ExitObligation,
    /// The typed reason.
    pub reason: MissingReason,
}

/// All missing exit obligations, in deterministic order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExitObligationFailure {
    /// Missing obligations.
    pub missing: Vec<MissingObligation>,
}

impl fmt::Display for ExitObligationFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} exit obligation(s) missing", self.missing.len())?;
        for missing in &self.missing {
            write!(
                f,
                "; port {} slot {}: {}",
                missing.obligation.port, missing.obligation.slot, missing.reason
            )?;
        }
        Ok(())
    }
}

impl std::error::Error for ExitObligationFailure {}

/// Check that every required slot is definitely full in every reachable
/// partition.
///
/// Obligations are canonicalized into deterministic order before checking. An
/// unreachable state has no continuing exit, so it satisfies the check
/// vacuously. This is the strict contract used for ordinary and `Ok` exits.
pub fn check_exit_obligations(
    state: &AbstractState,
    required: &[ExitObligation],
) -> Result<(), ExitObligationFailure> {
    check_exit_obligations_with_vacancy(state, required, false)
}

/// Check exit obligations with an explicit error-vacancy allowance.
///
/// When `allow_error_vacancy` is true, a [`ExitObligationKind::Vacant`]
/// obligation accepts either a definite `Full` or a definite `Vacant` target.
/// Ordinary obligations still require `Full`, so forwarding through an
/// ordinary reference cannot erase its own restoration contract.
pub fn check_exit_obligations_with_vacancy(
    state: &AbstractState,
    required: &[ExitObligation],
    allow_error_vacancy: bool,
) -> Result<(), ExitObligationFailure> {
    let required: BTreeSet<ExitObligation> = required.iter().copied().collect();
    let mut missing = Vec::new();

    for obligation in required {
        let allow_vacant = allow_error_vacancy && obligation.permits_error_vacancy();
        let full = MustFact::Full(obligation.slot);
        let vacant = MustFact::Vacant(obligation.slot);
        for (partition, base) in state.iter() {
            let BaseState::Reachable { must, .. } = base else {
                continue;
            };
            if must.contains(&full) {
                continue;
            }
            if allow_vacant && must.contains(&vacant) {
                continue;
            }
            let fact = if allow_vacant { vacant } else { full };
            missing.push(MissingObligation {
                obligation,
                reason: MissingReason::MissingMustFact {
                    partition: partition.clone(),
                    fact,
                },
            });
        }
    }

    if missing.is_empty() {
        Ok(())
    } else {
        Err(ExitObligationFailure { missing })
    }
}

fn check_must_fact(state: &AbstractState, fact: MustFact) -> FactCheck {
    let mut partitions = BTreeSet::new();

    for (partition, base) in state.iter() {
        let BaseState::Reachable { must, .. } = base else {
            continue;
        };
        if must.contains(&fact) {
            partitions.insert(partition.clone());
        } else {
            return FactCheck::Missing(MissingReason::MissingMustFact {
                partition: partition.clone(),
                fact,
            });
        }
    }

    FactCheck::Guaranteed(FactEvidence { fact, partitions })
}
