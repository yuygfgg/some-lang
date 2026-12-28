//! Concrete/abstract correspondence checking.
//!
//! Given one concrete observation, an abstract state, and concrete labels, the
//! check selects a reachable partition and requires:
//!
//! ```text
//! MayObs(concrete) is a subset of abstract.may
//! abstract.must   is a subset of MustObs(concrete)
//! ```
//!
//! Every mismatch is returned as structured, deterministically ordered
//! evidence. The check never invokes an abstract transfer.

use std::collections::BTreeSet;

use crate::analysis::facts::MustFact;
use crate::analysis::partitions::{ObservationLabel, PartitionKey};
use crate::analysis::state::{AbstractState, BaseState};

use super::observe::ConcreteObservation;

/// One structured correspondence failure.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum MismatchKind {
    /// The abstract state has no reachable partition at all.
    AbstractUnreachable,
    /// A parked package or active controller disagrees with its lifetime or protocol state.
    InvalidSharedPackage { payload: crate::ids::CellId },
    /// A live concrete loan has no corresponding prepared role.
    UnmappedLiveLoan {
        instance: crate::ids::LoanInstanceId,
    },
    /// The concrete labels do not select a reachable abstract partition.
    PartitionMissing {
        /// The concrete selection.
        selected: PartitionKey,
        /// The abstract partitions that are reachable, in canonical order.
        reachable: BTreeSet<PartitionKey>,
    },
    /// A concrete possible fact is absent from the abstract may set.
    MayNotCovered {
        /// The uncovered fact.
        fact: crate::analysis::facts::MayFact,
    },
    /// An abstract guaranteed fact is not true of the concrete state.
    MustNotSupported {
        /// The unsupported fact.
        fact: crate::analysis::facts::MustFact,
    },
}

/// One mismatch with its selected partition.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct Mismatch {
    /// The candidate partition that failed the check.
    pub partition: PartitionKey,
    /// The structured reason.
    pub kind: MismatchKind,
}

/// The result of one correspondence check.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CorrespondenceReport {
    /// The covering partition, or the observed labels when no partition matches.
    pub selected: PartitionKey,
    /// Mismatches in canonical order.
    pub mismatches: Vec<Mismatch>,
}

impl CorrespondenceReport {
    /// True when the observation is covered by the selected partition.
    pub fn is_ok(&self) -> bool {
        self.mismatches.is_empty()
    }

    /// The number of uncovered may facts.
    pub fn may_mismatch_count(&self) -> usize {
        self.mismatches
            .iter()
            .filter(|mismatch| matches!(mismatch.kind, MismatchKind::MayNotCovered { .. }))
            .count()
    }

    /// The number of unsupported must facts.
    pub fn must_mismatch_count(&self) -> usize {
        self.mismatches
            .iter()
            .filter(|mismatch| matches!(mismatch.kind, MismatchKind::MustNotSupported { .. }))
            .count()
    }
}

/// Check a concrete observation against an abstract state using its own labels.
pub fn check_observation(
    observation: &ConcreteObservation,
    state: &AbstractState,
) -> CorrespondenceReport {
    // A uniform element tag is an optional refinement. An array without
    // this refinement can happen to contain only one variant at runtime.
    // Whenever the analysis distinguishes tags, require the concrete tag.
    let mut labels = observation.labels.clone();
    for (position, label) in labels.iter_mut().enumerate() {
        if observation.array_positions.contains(&position)
            && state
                .iter()
                .all(|(key, _)| key.label_at(position) == ObservationLabel::Inactive)
        {
            *label = ObservationLabel::Inactive;
        }
    }
    check_correspondence(observation, state, &labels)
}

/// Require one reachable partition with the observed labels to cover all facts.
pub fn check_correspondence(
    observation: &ConcreteObservation,
    state: &AbstractState,
    labels: &[ObservationLabel],
) -> CorrespondenceReport {
    let mut report = select_partition(observation, state, labels);
    for (&payload, group) in &observation.packages {
        if !group.payload_live || group.controllers.len() != usize::from(group.claimed) {
            report.mismatches.push(Mismatch {
                partition: report.selected.clone(),
                kind: MismatchKind::InvalidSharedPackage { payload },
            });
        }
    }
    for loan in observation.loans.values().filter(|loan| {
        loan.live
            && loan.role.is_none()
            && !loan
                .task_environment
                .is_some_and(|owner| observation.tasks.contains_key(&owner))
    }) {
        report.mismatches.push(Mismatch {
            partition: report.selected.clone(),
            kind: MismatchKind::UnmappedLiveLoan {
                instance: loan.instance,
            },
        });
    }
    report.mismatches.sort();
    report.mismatches.dedup();
    report
}

/// Branch histories have no runtime label. Check each history separately so
/// facts from mutually exclusive paths cannot satisfy one observation.
fn select_partition(
    observation: &ConcreteObservation,
    state: &AbstractState,
    labels: &[ObservationLabel],
) -> CorrespondenceReport {
    let mut mismatches = Vec::new();
    for (key, base) in state.iter().filter(|(key, _)| key.labels() == labels) {
        let BaseState::Reachable { may, must } = base else {
            continue;
        };
        let start = mismatches.len();
        for fact in observation.may.iter() {
            if !may.contains(fact) && !implied_observation(fact, may, must) {
                mismatches.push(Mismatch {
                    partition: key.clone(),
                    kind: MismatchKind::MayNotCovered { fact: *fact },
                });
            }
        }
        for fact in must {
            // The concrete group records spawn sites, not solver contexts.
            let observed = match *fact {
                MustFact::EnrolledChild(slot, body, site, _) => {
                    MustFact::Enrolled(slot, body, site)
                }
                other => other,
            };
            if !observation.must.contains(&observed) {
                mismatches.push(Mismatch {
                    partition: key.clone(),
                    kind: MismatchKind::MustNotSupported { fact: *fact },
                });
            }
        }
        if mismatches.len() == start {
            return CorrespondenceReport {
                selected: key.clone(),
                mismatches: Vec::new(),
            };
        }
    }

    let selected = PartitionKey::from_positional(labels.iter().copied());
    if mismatches.is_empty() {
        let reachable: BTreeSet<PartitionKey> = state
            .iter()
            .filter_map(|(key, base)| (!base.is_unreachable()).then_some(key.clone()))
            .collect();
        let kind = if reachable.is_empty() {
            MismatchKind::AbstractUnreachable
        } else {
            MismatchKind::PartitionMissing {
                selected: selected.clone(),
                reachable,
            }
        };
        mismatches.push(Mismatch {
            partition: selected.clone(),
            kind,
        });
    }
    CorrespondenceReport {
        selected,
        mismatches,
    }
}

/// Concrete holders record a loan and a slot. The static thread restrictions
/// on an erased holder have no runtime identity. Definite initialization also
/// implies the corresponding possible initialization and cardinality.
fn implied_observation(
    fact: &crate::analysis::facts::MayFact,
    may: &BTreeSet<crate::analysis::facts::MayFact>,
    must: &BTreeSet<crate::analysis::facts::MustFact>,
) -> bool {
    use crate::analysis::facts::{CardinalityClass, InitAlternative, MayFact, MustFact};
    match *fact {
        MayFact::HeldBy(loan, slot, None) => may.iter().any(|candidate| {
            matches!(*candidate, MayFact::HeldBy(id, owner, _) if id == loan && owner == slot)
        }),
        MayFact::Initialization(slot, InitAlternative::Full) => {
            must.contains(&MustFact::Full(slot))
        }
        MayFact::Initialization(slot, InitAlternative::Vacant) => {
            must.contains(&MustFact::Vacant(slot))
        }
        MayFact::FieldInitialization(slot, InitAlternative::Full) => {
            must.contains(&MustFact::FieldFull(slot))
        }
        MayFact::FieldInitialization(slot, InitAlternative::Vacant) => {
            must.contains(&MustFact::FieldVacant(slot))
        }
        MayFact::Cardinality(slot, CardinalityClass::One) => {
            must.contains(&MustFact::Full(slot)) || must.contains(&MustFact::FieldFull(slot))
        }
        MayFact::Cardinality(slot, CardinalityClass::Zero) => {
            must.contains(&MustFact::Vacant(slot)) || must.contains(&MustFact::FieldVacant(slot))
        }
        _ => false,
    }
}
