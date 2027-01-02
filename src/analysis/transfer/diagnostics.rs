//! Explain a rejected transfer using the failing input partition. Diagnostic
//! evidence is never part of a state, a join, or a transfer precondition.

use super::*;
use crate::analysis::facts::DependencyTarget;
use crate::analysis::point_states::PointStates;
use crate::analysis::shape::LoanOriginSite;
use crate::mir::{LocalRole, Place};

impl FailureReason {
    pub(crate) fn with_note(mut self, note: &'static str) -> Self {
        self.note = Some(note);
        self
    }

    pub(crate) fn with_loan(
        mut self,
        shape: &ContextShape,
        body: &TypedBody,
        loan: LoanRoleId,
    ) -> Self {
        self.origin = loan_origin(shape, body, loan);
        self.imported_loan = self.origin.is_none().then_some(loan);
        self
    }

    /// Destroying the frame ends the lender of a yielded reborrow. The
    /// resume marker identifies the frame instance, while the same item
    /// carries the actual borrow with its source location in the generator.
    /// A reborrow of caller storage has no lifetime dependency on the
    /// descriptor in the frame, so follow the parent loans instead.
    pub(super) fn with_yielded_borrow(
        self,
        shape: &ContextShape,
        body: &TypedBody,
        may: &MaySet,
        outward: LoanRoleId,
    ) -> Self {
        let Some((&frame, schema)) = shape.frame_values().iter().find(|(frame, _)| {
            may.contains(&MayFact::depends(**frame, DependencyTarget::Loan(outward)))
        }) else {
            return self.with_loan(shape, body, outward);
        };
        let mut lenders = loans_held_by(may, frame);
        lenders.remove(&schema.internal);
        for fact in may {
            let MayFact::HeldBy(marker, holder, _) = *fact else {
                continue;
            };
            if marker != outward {
                continue;
            }
            for child in loans_held_by(may, holder) {
                if child != outward
                    && may.contains(&MayFact::live_loan(child))
                    && lenders
                        .iter()
                        .any(|&loan| loan_descends_from(may, child, loan))
                {
                    return self.with_loan(shape, body, child);
                }
            }
        }
        self.with_loan(shape, body, outward)
    }

    pub(crate) fn with_origin(mut self, span: Span, label: &'static str) -> Self {
        self.origin = Some((span, label));
        self
    }

    pub(crate) fn with_declaration(mut self, body: &TypedBody, id: PlaceId) -> Self {
        self.origin = body.place(id).and_then(|p| declaration(body, p.base));
        self
    }
}

fn declaration(body: &TypedBody, local: LocalId) -> Option<(Span, &'static str)> {
    let decl = body.local(local)?;
    let label = match decl.role {
        LocalRole::Parameter => "parameter declared here",
        LocalRole::Binding => "binding declared here",
        _ => return None,
    };
    Some((decl.source.primary, label))
}

pub(crate) fn loan_origin(
    shape: &ContextShape,
    body: &TypedBody,
    loan: LoanRoleId,
) -> Option<(Span, &'static str)> {
    let site = shape.loan_origin_site(shape.loan_origin(loan)?)?;
    let (point, label) = match *site {
        LoanOriginSite::Borrow(point) => (point, "conflicting borrow starts here"),
        LoanOriginSite::Resume(point) => (point, "this resume produced the borrowed value"),
        LoanOriginSite::SplitAtPrefix(point) | LoanOriginSite::SplitAtSuffix(point) => {
            (point, "the borrowed slice was split here")
        }
        LoanOriginSite::MatrixRole { point, .. } => (point, "matrix storage borrowed here"),
        LoanOriginSite::GeneratorInternal(_) => return None,
    };
    Some((body.source_span(point)?, label))
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum Access {
    Read,
    Move,
    Borrow(RefMode),
    Write,
    Drop,
    EndScope,
}

impl Access {
    fn verb(self) -> &'static str {
        match self {
            Self::Read => "read",
            Self::Move => "move",
            Self::Borrow(RefMode::Shared) => "borrow",
            Self::Borrow(RefMode::Exclusive) => "exclusively borrow",
            Self::Write => "assign to",
            Self::Drop => "drop",
            Self::EndScope => "destroy",
        }
    }

    fn writing(self) -> bool {
        !matches!(self, Self::Read | Self::Borrow(RefMode::Shared))
    }
}

pub(super) fn borrow_conflict(
    shape: &ContextShape,
    body: &TypedBody,
    loan: LoanRoleId,
    access: Access,
) -> FailureReason {
    let previous = shape.loan_mode(loan);
    let message = match (access, previous) {
        (Access::Borrow(RefMode::Exclusive), Some(RefMode::Exclusive)) => {
            "cannot borrow this value exclusively a second time"
        }
        (Access::Borrow(RefMode::Exclusive), Some(RefMode::Shared)) => {
            "cannot borrow this value exclusively while a shared borrow may be active"
        }
        (Access::Borrow(RefMode::Shared), Some(RefMode::Exclusive)) => {
            "cannot borrow this value for reading while an exclusive borrow may be active"
        }
        (Access::Borrow(_), _) => {
            "cannot borrow this value while an overlapping borrow may be active"
        }
        (Access::Read, Some(RefMode::Exclusive)) => {
            "this value is not readable while it is exclusively borrowed"
        }
        (Access::Read, _) => "this value is not readable while a conflicting borrow may be active",
        (Access::Move, _) => "cannot move this value while a conflicting borrow may be active",
        (Access::Write, _) => {
            "this value is not writable while its storage is required by a borrow"
        }
        (Access::Drop, _) => "cannot drop this value while it is still borrowed",
        (Access::EndScope, _) => "a reference may outlive the local storage it borrows",
    };
    let note = if access == Access::EndScope {
        "keep the borrowed value alive for as long as the reference is used, or transfer ownership of the value"
    } else {
        "end the conflicting borrow first, for example by limiting its scope or dropping the reference and any copies"
    };
    let code = match access {
        Access::Drop | Access::EndScope => Code::SurvivingDependency,
        _ => Code::ConflictingBorrow,
    };
    FailureReason::new(code, message)
        .with_loan(shape, body, loan)
        .with_note(note)
}

#[derive(Clone, Copy)]
enum Consumption {
    Move,
    Drop,
}

impl Consumption {
    fn code(self) -> Code {
        match self {
            Self::Move => Code::UseAfterMove,
            Self::Drop => Code::UseAfterDrop,
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::Move => "value moved here",
            Self::Drop => "value dropped here",
        }
    }
}

/// A snapshot of the actual index identifies the operation even when
/// the earlier access used a different, offset slice of the owner.
pub(super) fn vacancy_origin(
    body: &TypedBody,
    point: ProgramPoint,
) -> Option<(Span, &'static str)> {
    let kind = match body.operation_at(point)?.kind {
        OperationKind::Move { .. } => Consumption::Move,
        OperationKind::Drop {
            reason: CleanupReason::ExplicitDrop,
            ..
        } => Consumption::Drop,
        _ => return None,
    };
    Some((body.source_span(point)?, kind.label()))
}

/// Follow reached predecessors back to a move or explicit drop, stopping at
/// a definition on each path. MIR evaluation gives each index a new local, so
/// compare known index values as well as identical projection steps.
fn prior_consumption(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    place: &Place,
    history: Option<&PointStates>,
) -> Option<(ProgramPoint, Consumption)> {
    let overlaps = |id| {
        body.place(id).is_some_and(|candidate| {
            candidate.base == place.base
                && candidate
                    .projections
                    .iter()
                    .zip(&place.projections)
                    .all(|(a, b)| match (a, b) {
                        (Projection::Index(i), Projection::Index(j)) => shape
                            .constant_local(*i)
                            .zip(shape.constant_local(*j))
                            .is_none_or(|(i, j)| i == j),
                        (Projection::Index(i), Projection::Subslice { start, end }) => {
                            shape.constant_local(*i).is_none_or(|i| {
                                start
                                    .and_then(|l| shape.constant_local(l))
                                    .is_none_or(|lo| lo <= i)
                                    && end
                                        .and_then(|l| shape.constant_local(l))
                                        .is_none_or(|hi| i < hi)
                            })
                        }
                        _ => a == b,
                    })
        })
    };
    let mut pending = vec![point];
    let mut visited = BTreeSet::new();
    let mut predecessors = None;
    'path: while let Some(end) = pending.pop() {
        if !visited.insert(end) {
            continue;
        }
        let block = body.block(end.block)?;
        if let TerminatorKind::Call { destination, .. } = block.terminator.kind {
            if end != point && overlaps(destination) {
                continue;
            }
        }
        let ops = block.operations.get(..end.operation as usize)?;
        for (index, op) in ops.iter().enumerate().rev() {
            let consumed = match op.kind {
                OperationKind::Move { source, .. } if overlaps(source) => Consumption::Move,
                OperationKind::Drop {
                    target,
                    reason: CleanupReason::ExplicitDrop,
                } if overlaps(target) => Consumption::Drop,
                OperationKind::StorageLive(local)
                | OperationKind::StorageDead(local)
                | OperationKind::Store {
                    destination: local, ..
                } if local == place.base => continue 'path,
                _ if assignment_destination(&op.kind).is_some_and(overlaps) => continue 'path,
                _ => continue,
            };
            return Some((ProgramPoint::new(end.block, index as u32), consumed));
        }
        let history = history?;
        let predecessors = predecessors.get_or_insert_with(|| {
            let mut incoming = BTreeMap::<BlockId, Vec<ProgramPoint>>::new();
            for (id, block) in body.iter_blocks() {
                let Some(end) = body.terminator_point(id) else {
                    continue;
                };
                if history.contains_key(&end) {
                    for successor in crate::mir::successors(&block.terminator.kind) {
                        incoming.entry(successor).or_default().push(end);
                    }
                }
            }
            incoming
        });
        pending.extend(predecessors.remove(&end.block).unwrap_or_default());
    }
    None
}

struct Explanation<'a> {
    shape: &'a ContextShape,
    body: &'a TypedBody,
    point: ProgramPoint,
    may: &'a MaySet,
    must: &'a MustSet,
    history: Option<&'a PointStates>,
}

impl Explanation<'_> {
    fn unavailable(
        &self,
        id: PlaceId,
        access: Access,
        slot: SlotId,
        element: bool,
    ) -> FailureReason {
        let place = &self.body.places[id];
        let witness = self
            .shape
            .scalar_facts()
            .vacant_elements
            .get(&(self.point, id))
            .and_then(|&(at, _)| vacancy_origin(self.body, at));
        let prior = prior_consumption(self.shape, self.body, self.point, place, self.history);
        let vacant = self.must.contains(&MustFact::vacant(slot))
            || self.must.contains(&MustFact::field_vacant(slot));
        let partial = !vacant && subtree_has_hole(self.shape, self.must, self.may, slot);
        let (code, why, note) = if let Some((_, kind)) = prior.filter(|(p, _)| *p == self.point) {
            (
                kind.code(),
                "it may have been consumed in an earlier loop iteration",
                "move the operation outside the loop or restore the value before the next iteration",
            )
        } else if element {
            (
                Code::PartialInitialization,
                "an array element may have been moved or dropped",
                "restore the missing element or use an index or range known to exclude it",
            )
        } else if partial {
            (
                Code::PartialInitialization,
                "one or more fields may be uninitialized",
                "restore all moved or missing fields before using the whole value",
            )
        } else if vacant || prior.is_some() {
            let why = match (vacant, prior.map(|(_, kind)| kind)) {
                (true, Some(Consumption::Move)) => "it has already been moved",
                (true, Some(Consumption::Drop)) => "it has already been dropped",
                (_, Some(Consumption::Move)) => "it may have been moved on a path to this use",
                (_, Some(Consumption::Drop)) => "it may have been dropped on a path to this use",
                _ => "it is uninitialized or has been moved or dropped",
            };
            (
                prior.map_or(Code::UninitializedValue, |(_, kind)| kind.code()),
                why,
                "use the value before it is consumed or reinitialize it before this use",
            )
        } else {
            (
                Code::UninitializedValue,
                "it may be uninitialized",
                "initialize the value on every path before this use",
            )
        };
        let message = if access == Access::Move {
            format!("move requires an initialized value, but {why}")
        } else {
            format!("cannot {} this value because {why}", access.verb())
        };
        FailureReason {
            code,
            message,
            origin: witness
                .or_else(|| {
                    prior.and_then(|(point, kind)| {
                        Some((self.body.source_span(point)?, kind.label()))
                    })
                })
                .or_else(|| declaration(self.body, place.base)),
            note: Some(note),
            evidence: None,
            imported_loan: None,
        }
    }

    fn place_failure(&self, id: PlaceId, access: Access) -> Option<FailureReason> {
        let Self {
            shape,
            body,
            may,
            must,
            ..
        } = *self;
        let place = body.place(id)?;
        let base = shape.direct_local_slot(place.base)?;
        let resolved = place_slot(shape, body, may, must, id);
        let Some((slot, holder)) = resolved else {
            if !slot_initialized(shape, must, base) {
                return Some(self.unavailable(id, access, base, false));
            }
            return Some(FailureReason {
                code: Code::MissingPermission,
                message: format!("cannot {} this value because the reference or index does not identify a unique live target", access.verb()),
                origin: declaration(body, place.base),
                note: Some("use the value inside the branch where its target is known"),
                evidence: None,
                imported_loan: None,
            });
        };
        if access.writing() {
            if let Some(loan) = shared_access_loan(shape, may, must, slot, holder) {
                let action = if access == Access::Write {
                    "assign"
                } else {
                    access.verb()
                };
                let mut reason = FailureReason::new(Code::MissingPermission, format!(
                    "cannot {action} through a shared reference"
                )).with_note("use an exclusive reference (`&mut`) to modify the target, or take ownership to consume it");
                reason.origin = loan_origin(shape, body, loan)
                    .map(|(span, _)| (span, "shared borrow starts here"))
                    .or_else(|| declaration(body, place.base));
                return Some(reason);
            }
        }
        if !matches!(access, Access::Write | Access::EndScope) {
            let exposes_elements = matches!(access, Access::Borrow(RefMode::Shared))
                || (matches!(access, Access::Borrow(RefMode::Exclusive))
                    && place
                        .iter_projections()
                        .any(|p| matches!(p, Projection::Subslice { .. })));
            let element = selected_vacancy(shape, body, may, must, id, slot).is_some()
                || (exposes_elements
                    && selected_element_may_be_vacant(shape, must, may, slot, None)
                    && !subslice_excludes_holes(shape, must, may, place, slot, holder));
            let full = if matches!(access, Access::Borrow(RefMode::Exclusive))
                && shape.is_owned_array_slot(slot)
                && !exposes_elements
            {
                slot_initialized(shape, must, slot)
            } else if slot_is_field(shape, must, slot) {
                field_aggregate_full(shape, must, slot)
            } else {
                whole_aggregate_full(shape, must, slot)
            };
            if element
                || (!full && access != Access::Drop)
                || must.contains(&MustFact::vacant(slot))
                || must.contains(&MustFact::field_vacant(slot))
            {
                return Some(self.unavailable(id, access, slot, element));
            }
        }
        if access == Access::Move {
            if let Some(loan) = saved_inline_borrow(shape, may, slot, Relocation::Move) {
                return Some(borrow_conflict(shape, body, loan, access));
            }
        }
        if let Some(loan) = conflicting_loan(shape, may, must, slot, holder, access.writing()) {
            return Some(borrow_conflict(shape, body, loan, access));
        }
        None
    }
}

pub(super) fn cleanup_failure(
    shape: &ContextShape,
    body: &TypedBody,
    root: PlaceId,
    target: Option<(SlotId, Option<SlotId>)>,
    may: &MaySet,
    must: &MustSet,
) -> FailureReason {
    if let Some((slot, holder)) = target {
        if member_moves::pending(may).any(|(_, grant, scope, path)| {
            scope == body.id
                && shape.direct_local_slot(body.places[path].base) == Some(slot)
                && loans_held_by(may, slot).contains(&grant)
        }) {
            return FailureReason::new(
                Code::VacancyViolation,
                "the borrowed member still has a moved field at the end of this scope",
            )
            .with_check(Requirement::Restoration, CheckOutcome::Unproven)
            .with_declaration(body, root)
            .with_note("restore the field through the same reference on every path");
        }
        if let Some(reason) = cleanup_obligation_failure(shape, body, slot, may) {
            return reason;
        }
        if let Some(reason) = frame_drop_failure(shape, body, may, must, slot) {
            return reason;
        }
        if let Some(loan) = conflicting_loan(shape, may, must, slot, holder, true) {
            return borrow_conflict(shape, body, loan, Access::EndScope)
                .with_check(Requirement::NoConflictingLoan, CheckOutcome::Unproven);
        }
    }
    FailureReason {
        code: Code::SurvivingDependency,
        message: "cannot destroy a value while an external borrow survives".into(),
        origin: body.place(root).and_then(|p| declaration(body, p.base)),
        note: Some("end the borrow before leaving this scope"),
        evidence: None,
        imported_loan: None,
    }
}

fn frame_drop_failure(
    shape: &ContextShape,
    body: &TypedBody,
    may: &MaySet,
    must: &MustSet,
    slot: SlotId,
) -> Option<FailureReason> {
    let ending = loans_ending_with(may, slot);
    if let Some(loan) = unrestored_yielded_loan(shape, may, must, slot, &ending) {
        return Some(
            FailureReason::new(
                Code::VacancyViolation,
                "the yielded reference leaves a generator value uninitialized",
            )
            .with_check(Requirement::Restoration, CheckOutcome::Unproven)
            .with_loan(shape, body, loan)
            .with_note("restore the value through the reference before the borrow ends"),
        );
    }
    let loan = outward_frame_loan(shape, may, slot)?;
    Some(
        FailureReason::new(
            Code::GeneratorBorrow,
            "cannot destroy a generator while a yielded value still borrows its frame",
        )
        .with_check(Requirement::Generator, CheckOutcome::Unproven)
        .with_yielded_borrow(shape, body, may, loan)
        .with_note(
            "drop the yielded value and any references to it before destroying the generator",
        ),
    )
}

pub(super) fn operation_failure(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    kind: &OperationKind,
    base: &BaseState,
    history: Option<&PointStates>,
) -> FailureReason {
    let BaseState::Reachable { may, must } = base else {
        unreachable!()
    };
    let explain = Explanation {
        shape,
        body,
        point,
        may,
        must,
        history,
    };
    let place = |id, access| explain.place_failure(id, access);
    match *kind {
        OperationKind::Copy {
            source,
            destination,
        }
        | OperationKind::Move {
            source,
            destination,
        } => {
            let moving = matches!(kind, OperationKind::Move { .. });
            place(source, if moving { Access::Move } else { Access::Read })
                .or_else(|| place(destination, Access::Write))
                .unwrap_or_else(|| {
                    if moving {
                        FailureReason::new(Code::InvalidTransfer, "moving this value requires ownership and must preserve outstanding references")
                    } else {
                        FailureReason::new(Code::MissingPermission, "cannot copy this value without read access to every component")
                    }
                })
        }
        OperationKind::Borrow { source, mode, .. } => place(source, Access::Borrow(mode))
            .unwrap_or_else(|| match mode {
                RefMode::Shared => {
                    FailureReason::new(Code::MissingPermission, "cannot borrow this value for reading until all of its parts are readable")
                }
                RefMode::Exclusive => {
                    FailureReason::new(Code::MissingPermission, "cannot borrow this value exclusively without write access to the entire target")
                }
            }),
        OperationKind::Store {
            destination,
            incoming,
        } => {
            if let Some(slot) = shape.direct_local_slot(destination) {
                if let Some(reason) = cleanup_obligation_failure(shape, body, slot, may) {
                    return reason;
                }
                if let Some(loan) = conflicting_loan(shape, may, must, slot, None, true) {
                    return borrow_conflict(shape, body, loan, Access::Write);
                }
            }
            incoming
                .as_local()
                .and_then(|local| direct_place_for_local(body, local))
                .and_then(|id| place(id, Access::Move))
                .unwrap_or_else(|| {
                    FailureReason::new(Code::InvalidTransfer, "assignment must preserve references to the old and incoming values")
                })
        }
        OperationKind::Drop { target, reason } => {
            let resolved = place_slot(shape, body, may, must, target);
            let access = match reason {
                CleanupReason::AssignmentOverwrite => Access::Write,
                CleanupReason::ExplicitDrop => Access::Drop,
                _ => return cleanup_failure(shape, body, target, resolved, may, must),
            };
            resolved
                .and_then(|(slot, _)| cleanup_obligation_failure(shape, body, slot, may))
                .or_else(|| frame_drop_failure(shape, body, may, must, resolved?.0))
                .or_else(|| place(target, access))
                .unwrap_or_else(|| {
                    FailureReason::new(Code::SurvivingDependency, format!(
                        "cannot {} this value while its storage is required by another value",
                        access.verb()
                    ))
                })
        }
        OperationKind::StorageDead(local) => {
            let target = shape.direct_local_slot(local);
            if let Some(loan) =
                target.and_then(|slot| conflicting_loan(shape, may, must, slot, None, true))
            {
                return borrow_conflict(shape, body, loan, Access::EndScope);
            }
            FailureReason {
                code: Code::SurvivingDependency,
                message: "a reference may outlive the storage of this local".into(),
                origin: declaration(body, local),
                note: None,
                evidence: None,
                imported_loan: None,
            }
        }
        OperationKind::Construct {
            ref fields,
            ref kind,
            ..
        } => {
            for field in fields {
                if let Some(id) = field
                    .as_local()
                    .and_then(|l| direct_place_for_local(body, l))
                {
                    if let Some(reason) = place(id, Access::Move) {
                        return reason;
                    }
                }
            }
            match kind {
                AggregateKind::ClosureEnvironment { .. } => {
                    FailureReason::new(Code::SurvivingDependency, "cannot capture a value whose references would become invalid in the closure")
                }
                _ => FailureReason::new(Code::InvalidTransfer, "cannot construct this value because a component cannot be transferred safely"),
            }
        }
        OperationKind::ProofAssert { .. }
        | OperationKind::Unary { .. }
        | OperationKind::Binary { .. }
        | OperationKind::Convert { .. } => {
            FailureReason::new(Code::UninitializedValue, "the operand must be initialized and readable before evaluating this expression")
        }
        OperationKind::ProofStart { .. }
        | OperationKind::CheckPlace(_)
        | OperationKind::StorageLive(_)
        | OperationKind::Constant { .. }
        | OperationKind::Cleanup { .. } => FailureReason::new(Code::MissingPermission, "cannot establish live storage for this value"),
    }
}

pub(super) fn pinned_array() -> FailureReason {
    FailureReason::new(
        Code::ConflictingBorrow,
        "cannot change the array while its elements must stay at their current addresses",
    )
    .with_check(Requirement::AddressStable, CheckOutcome::Unproven)
    .with_note("end references to the elements and any outstanding yielded views first")
}

pub(super) fn missing_array_element(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    array: SlotId,
    index: &CallArgument,
) -> FailureReason {
    let mut reason = FailureReason::new(
        Code::PartialInitialization,
        "cannot remove an array element that may have been moved or dropped",
    )
    .with_check(Requirement::Initialized, CheckOutcome::Unproven)
    .with_note("restore the missing element or remove a different, provably initialized index");
    let base = shape
        .direct_locals()
        .iter()
        .find_map(|(&local, &slot)| (slot == array).then_some(local));
    if let (Some(base), Some(index)) = (base, index.operand.as_local()) {
        let place = Place::new(base, vec![Projection::Index(index)]);
        reason.origin = prior_consumption(shape, body, point, &place, None)
            .and_then(|(from, kind)| Some((body.source_span(from)?, kind.label())));
    }
    reason
}

impl IntrinsicCall {
    /// The source-level contract when a more specific rule has no witness.
    pub(crate) fn failure(self) -> FailureReason {
        use IntrinsicCall::*;
        match self {
            Push => FailureReason::new(Code::MissingPermission, "`push` needs exclusive access to one array and an initialized value to append"),
            AppendBytes => FailureReason::new(Code::MissingPermission, "appending bytes requires exclusive access to the destination and a readable source slice"),
            Remove => FailureReason::new(Code::MissingPermission, "`remove` needs exclusive access to one array and an initialized index"),
            Clear => FailureReason::new(Code::MissingPermission, "Clearing an array requires exclusive access and must leave no references to destroyed elements"),
            Len => FailureReason::new(Code::MissingPermission, "`len` requires a readable sequence"),
            Array => FailureReason::new(Code::InvalidTransfer, "cannot initialize the new array here"),
            Boxed => FailureReason::new(Code::InvalidTransfer, "cannot move an uninitialized or borrowed value into a box"),
            Unbox => FailureReason::new(Code::InvalidTransfer, "cannot unbox this value unless the payload is initialized and can move without invalidating references"),
            MatrixFromValues => FailureReason::new(Code::ConflictingBorrow, "cannot move the array into a matrix while its elements may still be borrowed")
                .with_note("end element and slice borrows before moving the elements into matrix storage"),
            MatrixRows => FailureReason::new(Code::MissingPermission, "`matrix_rows` needs exclusive access to one initialized matrix"),
            RowCount | ColumnCount => FailureReason::new(Code::MissingPermission, "cannot read the dimensions of an unavailable row view"),
            SplitRows => FailureReason::new(Code::InvalidRowView, "`split_rows` requires an owned row view with no outstanding element borrows"),
            TakeRow => FailureReason::new(Code::MissingPermission, "`take_row` needs exclusive access to the remaining rows"),
            AppendRows => FailureReason::new(Code::InvalidRowView, "`append_rows` requires exclusive access to the destination and rows from the same matrix"),
            TryRowLayout => FailureReason::new(Code::InvalidRowView, "`try_row_layout` needs an owned row view and an initialized layout"),
            ElementMut => FailureReason::new(Code::MissingPermission, "`element_mut` requires exclusive access to the row view and initialized indices"),
            RecombineRows => FailureReason::new(Code::InvalidRowView, "`recombine_rows` requires two disjoint views covering the same matrix"),
            SelectView(_) => FailureReason::new(Code::MissingPermission, "selecting a sequence view requires a live borrow and initialized bounds"),
            SplitAt => FailureReason::new(Code::MissingPermission, "splitting requires an exclusive sequence with one known source and no outstanding child borrows"),
            RecombineSlices => FailureReason::new(Code::InvalidTransfer, "`recombine_slices` needs two independently owned slice views with no outstanding borrows"),
            TaskGroupNew => FailureReason::new(Code::InvalidTransfer, "cannot create a task group here"),
            SharedNew => FailureReason::new(Code::InvalidTransfer, "sharing requires an initialized value that can be moved into the group"),
            SharedRetain | SharedTryClaim => FailureReason::new(Code::MissingPermission, "this operation requires a readable shared handle"),
            ClaimMut => FailureReason::new(Code::InvalidClaim, "`claim_mut` requires exclusive access to a single live claim"),
            SharedPublish => FailureReason::new(Code::InvalidClaim, "publishing requires an initialized, owned claim"),
            SharedRelease => FailureReason::new(Code::SurvivingDependency, "cannot release this handle while other references depend on its storage"),
            ParseI64 | HostExchange => FailureReason::new(Code::MissingPermission, "the input bytes must remain readable throughout this call"),
            AtomicNew | AtomicRead | AtomicWrite | AtomicArithmetic => FailureReason::new(Code::MissingPermission, "this atomic operation requires an initialized value and access to its storage"),
            Cancel | CancellationState => FailureReason::new(Code::MissingPermission, "this operation requires a live, accessible task handle"),
            OpaqueValue | ModelUnknown | Abort => FailureReason::new(Code::InvalidTransfer, "cannot transfer the arguments or store the result of this call"),
        }
    }
}

pub(crate) fn callable_failure(
    shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    callable: PlaceId,
    history: Option<&PointStates>,
    evidence: CheckEvidence<LocalId>,
) -> FailureReason {
    let place = &body.places[callable];
    let reason = if let Some((span, kind)) = prior_consumption(shape, body, point, place, history)
        .and_then(|(from, kind)| Some((body.source_span(from)?, kind)))
    {
        FailureReason::new(
            kind.code(),
            "cannot call a function value that may have been moved or dropped",
        )
        .with_origin(span, kind.label())
        .with_note("call the function before consuming it or call it through its new owner")
    } else {
        FailureReason::new(
            Code::UninitializedValue,
            "this function value must be initialized and owned before it can be called",
        )
        .with_declaration(body, callable)
    };
    reason.with_check(evidence.requirement, evidence.outcome)
}

pub(crate) fn restoration_failure(
    shape: &ContextShape,
    body: &TypedBody,
    parameter: Option<SlotId>,
    label: ExitLabel,
) -> FailureReason {
    let mut reason = FailureReason::new(Code::VacancyViolation, "the function returned without restoring the borrowed target")
        .with_check(Requirement::Restoration, CheckOutcome::Unproven)
        .with_note(match label {
            ExitLabel::Err => "restore the borrowed value on the `Err` path too, unless the parameter and argument both permit vacancy",
            ExitLabel::Ok => "restore every borrowed value before returning `Ok`, including those passed as `vacant`",
            ExitLabel::Ordinary => "assign a replacement to the borrowed target on every path that returns",
        });
    if let Some(slot) = parameter {
        reason.origin = shape
            .direct_locals()
            .iter()
            .find_map(|(&local, &candidate)| {
                (candidate == slot)
                    .then(|| declaration(body, local))
                    .flatten()
            });
    }
    reason
}

pub(crate) fn call_failure(
    shape: &ContextShape,
    body: &TypedBody,
    input: &AbstractState,
    arguments: &[CallArgument],
    error: crate::analysis::CallBoundaryError,
) -> FailureReason {
    use crate::analysis::CallBoundaryFeature::*;
    let mut visible_arguments = arguments
        .iter()
        .filter(|a| a.convention != crate::mir::ArgumentConvention::CallableEnvironment);
    let boundary_failure = |requirement, outcome| {
        FailureReason::new(Code::InvalidTransfer, error.feature.to_string())
            .with_check(requirement, outcome)
    };
    let (slot, code, requirement, outcome) = match error.feature {
        MissingVacancyOptIn { index } | VacancyNotPermitted { index } => {
            let mut reason = if matches!(error.feature, MissingVacancyOptIn { .. }) {
                FailureReason::new(Code::VacancyViolation, format!("argument {} must be marked `vacant` because the function may leave it uninitialized on error", index + 1))
                    .with_note("use `vacant &mut value` and restore the value on the error path before using it again")
            } else {
                FailureReason::new(Code::VacancyViolation, format!("argument {} is marked `vacant` but this parameter requires restoration on every return", index + 1))
                    .with_note("remove the `vacant` marker from this argument")
            };
            if let Some(local) = visible_arguments
                .nth(index)
                .and_then(|arg| arg.operand.as_local())
                .and_then(|id| body.local(id))
            {
                reason = reason.with_origin(local.source.primary, "argument supplied here");
            }
            return reason.with_check(Requirement::VacancyContract, CheckOutcome::Violated);
        }
        BorrowedCallable { loan } => {
            return borrow_conflict(shape, body, loan, Access::Borrow(RefMode::Exclusive))
                .with_check(Requirement::NoConflictingLoan, CheckOutcome::Unproven);
        }
        MissingFull { slot } => (
            slot,
            Code::UninitializedValue,
            Requirement::Initialized,
            CheckOutcome::Unproven,
        ),
        MissingAuthority { slot } => (
            slot,
            Code::InvalidTransfer,
            Requirement::Ownership,
            CheckOutcome::Unproven,
        ),
        MissingReferenceTarget { slot } => (
            slot,
            Code::MissingPermission,
            Requirement::LiveDescriptor,
            CheckOutcome::Unresolved,
        ),
        MissingRead { slot } => (
            slot,
            Code::MissingPermission,
            Requirement::ReadPermission,
            CheckOutcome::Unproven,
        ),
        MissingWrite { slot } => (
            slot,
            Code::MissingPermission,
            Requirement::WritePermission,
            CheckOutcome::Unproven,
        ),
        ArityMismatch { .. } | TypeArgumentArityMismatch { .. } => {
            return boundary_failure(Requirement::CallSignature, CheckOutcome::Violated);
        }
        UnknownLocal { .. } | UnknownPlace { .. } => {
            return boundary_failure(Requirement::Transfer, CheckOutcome::Unresolved);
        }
        AmbiguousCallableTarget => {
            return boundary_failure(Requirement::Capture, CheckOutcome::Unresolved);
        }
        UnsupportedConstant { .. }
        | UnsupportedCallableEnvironment
        | UnsupportedCallPoint
        | UnreachableCaller => {
            return boundary_failure(Requirement::Transfer, CheckOutcome::Unsupported);
        }
    };
    for (index, argument) in visible_arguments.enumerate() {
        let Some(local) = argument.operand.as_local() else {
            continue;
        };
        let Some(holder) = shape.direct_local_slot(local) else {
            continue;
        };
        if holder != slot
            && !crate::analysis::boundary::reference_targets(input, holder).contains(&slot)
        {
            continue;
        }
        let problem = match error.feature {
            MissingFull { .. } if slot != holder => "refers to a value that may be uninitialized",
            MissingFull { .. } => "may be uninitialized or partially moved",
            MissingAuthority { .. } => {
                "cannot be transferred while another value still requires its storage"
            }
            MissingReferenceTarget { .. } => "does not refer to a live value",
            MissingRead { .. } => "requires read access to its target",
            MissingWrite { .. } => "requires exclusive access to its target",
            _ => unreachable!(),
        };
        let mut reason = FailureReason::new(code, format!("argument {} {problem}", index + 1));
        if let Some(decl) = body.local(local) {
            reason = reason.with_origin(decl.source.primary, "argument supplied here");
        }
        if matches!(error.feature, MissingFull { .. }) {
            reason =
                reason.with_note("initialize the entire value before passing it to this function");
        }
        return reason.with_check(requirement, outcome);
    }
    FailureReason::new(code, error.feature.to_string()).with_check(requirement, outcome)
}
