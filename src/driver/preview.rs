//! Replay one proposed capability fact without changing the compiled program.
//! A successful replay never certifies the programmer's claim.

use super::*;
use crate::diagnostic::{CheckEvidence, CheckOutcome, Requirement};
use crate::ids::LocalId;
use crate::mir::Assumption;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum PreviewResult {
    Accepted,
    OtherErrors(usize),
    /// A presence check can expose a second question at the same
    /// selection. Only a new replay of both claims can justify an edit.
    NeedsSeparation(Vec<LocalId>),
    Unavailable,
}

/// Bound extra work on a failing build, including when a projection has
/// many possible lenders. Each replay also obeys the original analysis limits.
const MAX_REPLAYS: usize = 8;

pub(super) struct Preview<'a> {
    program: &'a CompiledProgram,
    root: BodyId,
    limits: &'a AnalysisLimits,
    bodies: &'a BTreeMap<BodyId, TypedBody>,
    prepared: &'a PreparedBodyShapeTable,
    remaining: usize,
}

impl<'a> Preview<'a> {
    pub(super) fn new(
        program: &'a CompiledProgram,
        root: BodyId,
        limits: &'a AnalysisLimits,
        bodies: &'a BTreeMap<BodyId, TypedBody>,
        prepared: &'a PreparedBodyShapeTable,
    ) -> Self {
        Self {
            program,
            root,
            limits,
            bodies,
            prepared,
            remaining: MAX_REPLAYS,
        }
    }

    /// Offer target alternatives as a complete set. Do not use the remaining
    /// budget on a partial comparison that the driver cannot show.
    pub(super) fn can_check(&self, count: usize) -> bool {
        count <= self.remaining
    }

    pub(super) fn check(
        &mut self,
        body: BodyId,
        point: ProgramPoint,
        claims: &[Assumption],
    ) -> PreviewResult {
        let Some(remaining) = self.remaining.checked_sub(1) else {
            return PreviewResult::Unavailable;
        };
        self.remaining = remaining;
        // A claim changes a single transfer. It cannot change typing,
        // evaluation order, specialization, or automatic symbolic proofs.
        let mut bodies = self.bodies.clone();
        let Some(owner) = bodies.get_mut(&body) else {
            return PreviewResult::Unavailable;
        };
        let Some(op) = owner
            .blocks
            .get_mut(point.block)
            .and_then(|block| block.operations.get_mut(point.operation as usize))
        else {
            return PreviewResult::Unavailable;
        };
        // A manual edit wraps the innermost access. Existing claims
        // remain in their original order after the new checks.
        if claims.iter().any(|claim| op.source.primary != claim.span) {
            return PreviewResult::Unavailable;
        }
        op.assumptions = claims
            .iter()
            .chain(op.assumptions.iter())
            .cloned()
            .collect();
        if Assumption::validate_all(
            &op.assumptions,
            &op.kind,
            &owner.locals,
            &owner.places,
            Some(&self.program.types),
            Some(&self.program.definitions),
        )
        .is_err()
        {
            return PreviewResult::Unavailable;
        }
        // Run the solver directly. Rendering diagnostics here would start
        // another preview and could change the caller's diagnostic budget.
        let Ok(report) = analyze_program_with_constants(
            self.root,
            &bodies,
            &mut self.prepared.clone(),
            &mut self.program.types.clone(),
            &self.program.definitions,
            &self.program.constants,
            self.limits,
        ) else {
            return PreviewResult::Unavailable;
        };
        let mut reached = false;
        let mut failures = BTreeSet::new();
        let mut missing = BTreeSet::new();
        for (_, context) in report.contexts.iter() {
            let owner = context.key().body;
            if owner == body && context.nodes.contains_key(&point) {
                reached = true;
                if context.bad_points.contains(&point) {
                    let Some(reasons) = context.bad_reasons.get(&point).filter(|r| !r.is_empty())
                    else {
                        return PreviewResult::Unavailable;
                    };
                    for reason in reasons {
                        let Some(CheckEvidence {
                            requirement: Requirement::Disjoint { anchors },
                            outcome: CheckOutcome::Unproven,
                        }) = reason.evidence.as_deref()
                        else {
                            return PreviewResult::Unavailable;
                        };
                        missing.extend(anchors.iter().copied());
                    }
                }
            }
            failures.extend(context.bad_reasons.keys().map(|&at| (owner, at)));
        }
        if !missing.is_empty() {
            return PreviewResult::NeedsSeparation(missing.into_iter().collect());
        }
        match (reached, report.bad, failures.len()) {
            (true, false, 0) => PreviewResult::Accepted,
            (true, true, n) if n > 0 => PreviewResult::OtherErrors(n),
            _ => PreviewResult::Unavailable,
        }
    }
}
