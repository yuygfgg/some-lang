//! Interprocedural call-entry and exit mapping.
//!
//! Boundary mapping is pure: it transforms abstract states and records the
//! parameter/role relation in a [`CallMapping`]. It never mutates solver tables.
//! The implementation starts from the complete relevant connected component
//! and only removes facts that belong to prepared callee-local roles or that
//! the callee exit replaces.

pub(super) mod read_only;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::analysis::context::ExitLabel;
use crate::analysis::facts::{
    CapturedResource, CompletionObligation, DependencyTarget, FamilyMemberKey, GroupMask,
    GroupRoleId, InitAlternative, MayFact, MustFact,
};
use crate::analysis::prepare::PreparedBodyShape;
use crate::analysis::query::{
    definitely_full, has_access, AccessKind, ExitObligationKind, FactCheck,
};
use crate::analysis::shape::{ContextShape, ViewStart};
use crate::analysis::state::{AbstractState, BaseState, MaySet, MustSet, RoleMask};
use crate::ids::{
    AllocationRoleId, BoundaryPortId, ConstantId, DomainPortId, LoanRoleId, LocalId, PlaceId,
    ProgramPoint, SlotId, Span, StorageRoleId, TypeId,
};
use crate::mir::{ArgumentConvention, CallArgument, Operand, TerminatorKind, TypedBody};
use crate::types::RefMode;

/// How the caller and callee boundary roles correspond.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallMapping {
    /// Reborrow roles projected onto external ancestors at a recursive entry.
    pub entry_loan_aliases: BTreeMap<LoanRoleId, LoanRoleId>,
    /// Grants that remain in the suspended activation during the call.
    pub suspended_ancestors: BTreeSet<LoanRoleId>,
    /// Caller argument slot to callee parameter slot, in argument order.
    pub parameter_pairs: Vec<(SlotId, SlotId)>,
    /// Caller reference targets reached by each argument, aligned with
    /// `parameter_pairs`. An empty set marks a non-reference argument.
    pub argument_targets: Vec<BTreeSet<SlotId>>,
    /// Caller storage roles imported into the callee boundary.
    pub shared_storage: BTreeSet<StorageRoleId>,
    /// Caller loan roles imported into the callee boundary.
    pub shared_loans: BTreeSet<LoanRoleId>,
    /// Declared reference mode for each imported caller loan role. The callee
    /// context shape must know that a shared parameter's loan is shared before
    /// any write through its referent is authorized.
    pub shared_loan_modes: BTreeMap<LoanRoleId, RefMode>,
    /// Caller argument slots that were passed by a local operand.
    pub argument_slots: Vec<SlotId>,
    /// Caller argument slots consumed by the call because they were not
    /// surviving shared-reference bindings. Their holder facts must not be
    /// resurrected from a callee summary on exit.
    pub consumed_argument_slots: BTreeSet<SlotId>,
    /// Callee return slot.
    pub callee_return_slot: SlotId,
    /// Caller destination slot.
    pub caller_destination_slot: SlotId,
    /// Callee slots that must be removed on exit.
    pub callee_local_roles: BTreeSet<SlotId>,
    /// Callee storage roles that must be removed on exit.
    pub callee_local_storage: BTreeSet<StorageRoleId>,
    /// Callee loan roles that must be removed unless reachable from the result.
    pub callee_local_loans: BTreeSet<LoanRoleId>,
    /// Callee allocation roles that must be removed on exit.
    pub callee_local_allocations: BTreeSet<AllocationRoleId>,
    /// Caller target slots reachable through incoming loans.
    pub shared_targets: BTreeSet<SlotId>,
    /// Isolated element slots mapped to the incoming exclusive loan and its
    /// enclosing array. The caller keeps the array's original storage roles.
    pub projected_members: BTreeMap<SlotId, (LoanRoleId, SlotId)>,
    /// Offsets still to add to the callee's member facts on return.
    pub target_offsets: BTreeMap<SlotId, Option<u64>>,
    /// Absolute ranges of shared slice loans carried into this activation.
    pub shared_slices: BTreeMap<LoanRoleId, (u64, u64)>,
    /// Shared views that cannot read the missing elements of a partial array.
    pub partial_shared_views: BTreeSet<SlotId>,
    /// Caller targets passed through an explicit `vacant` argument.
    pub vacant_targets: BTreeSet<SlotId>,
    /// Caller targets passed through an ordinary reference argument.
    pub ordinary_targets: BTreeSet<SlotId>,
    /// Callee-to-caller group-role relation for the return position.
    pub return_group_relations: Vec<(GroupRoleId, GroupRoleId)>,
    /// Caller group roles imported from each source port when entering.
    ///
    /// On exit these roles are the ones the callee took over. They are removed
    /// from the caller's surviving coverage mask before the returned roles are
    /// added, so groups that were never passed to the callee survive unchanged.
    pub imported_cover_roles: BTreeMap<DomainPortId, BTreeSet<u32>>,
}

impl CallMapping {
    /// A read-only call can use a formal lender inside the callee. Keep
    /// the concrete lender and its grant on the return edge.
    pub(super) fn shared_origin(&self) -> Option<(SlotId, LoanRoleId)> {
        if self.shared_targets.len() != 1
            || self.shared_loans.len() != 1
            || !self.shared_slices.is_empty()
        {
            return None;
        }
        let grant = *self.shared_loans.first()?;
        let target = *self.shared_targets.first()?;
        (self.shared_loan_modes.get(&grant) == Some(&RefMode::Shared)).then_some((target, grant))
    }

    pub(super) fn borrowed_targets(&self) -> impl Iterator<Item = SlotId> + '_ {
        self.shared_targets
            .difference(&self.callee_local_roles)
            .chain(self.projected_members.keys())
            .copied()
    }

    /// Unlike an ordinary call, spawn has no return destination for the
    /// child's result. Bind the result to the actual joiner's layout.
    pub(super) fn for_join(
        child: &ContextShape,
        entry: &AbstractState,
        returned: SlotId,
        caller: &ContextShape,
        destination: SlotId,
    ) -> Self {
        let (
            callee_local_roles,
            callee_local_storage,
            callee_local_loans,
            callee_local_allocations,
        ) = callee_role_sets(child, [returned]);
        let mut mapping = Self {
            callee_local_roles,
            callee_local_storage,
            callee_local_loans,
            callee_local_allocations,
            callee_return_slot: returned,
            caller_destination_slot: destination,
            return_group_relations: role_relation_from_slots(
                child,
                caller,
                value_pairs(child, returned, caller, destination),
            ),
            ..Self::default()
        };
        for (_, base) in entry.iter() {
            if let Some(may) = base.may() {
                mapping.import_captures(child, may);
            }
        }
        mapping
            .shared_targets
            .retain(|slot| !mapping.callee_local_roles.contains(slot));
        mapping
    }

    fn import_captures(&mut self, shape: &ContextShape, may: &MaySet) {
        for &fact in may {
            match fact {
                // A captured reborrow can reach a parent loan whose holder
                // stayed in the spawning task. Keep that holder's target
                // when the child releases the reborrow.
                MayFact::Parent(_, parent) if !super::transfer::loan_has_holder(may, parent) => {
                    self.suspended_ancestors.insert(parent);
                }
                MayFact::LiveLoan(loan) => {
                    self.shared_loans.insert(loan);
                }
                MayFact::Targets(loan, target) => {
                    let Some(mode) = shape.loan_mode(loan) else {
                        continue;
                    };
                    self.shared_loan_modes.insert(loan, mode);
                    if mode == RefMode::Exclusive {
                        self.shared_targets.insert(target);
                    }
                }
                _ => {}
            }
        }
    }

    /// A borrowed enum keeps its caller slot. Unit variants have no payload
    /// facts, so a callee inspecting `&Option<&T>` needs the caller's tag too.
    /// Include indirect references and fields of borrowed records. On return
    /// only writable targets need their caller observations replaced.
    pub(super) fn borrowed_tags(
        &self,
        caller: &ContextShape,
        entry: &AbstractState,
        writable: bool,
    ) -> BTreeSet<SlotId> {
        let mut slots = BTreeSet::new();
        if caller.variant_position_count() == 0 {
            return slots;
        }
        for (_, base) in entry.iter() {
            for fact in base.may().into_iter().flatten() {
                if let MayFact::Targets(loan, target) = fact {
                    if writable
                        && self
                            .shared_loan_modes
                            .get(loan)
                            .copied()
                            .or_else(|| caller.loan_mode(*loan))
                            == Some(RefMode::Shared)
                    {
                        continue;
                    }
                    if caller.variant_position_for_slot(*target).is_some()
                        && caller.frame_state_position(*target).is_none()
                    {
                        slots.insert(*target);
                    }
                    if let Some(nested) = caller.nested_tags.get(target) {
                        slots.extend(nested.iter().filter_map(|&(slot, _)| {
                            caller.frame_state_position(slot).is_none().then_some(slot)
                        }));
                    }
                }
            }
        }
        slots
    }

    /// Borrowed frames keep their caller slot IDs, including those inside
    /// borrowed records. Observation positions are local to each context.
    pub(super) fn borrowed_frames<'a>(
        &'a self,
        caller: &'a ContextShape,
    ) -> impl Iterator<Item = SlotId> + 'a {
        caller.frame_values().keys().copied().filter(|&slot| {
            std::iter::successors(Some(slot), |&field| caller.field_parent(field))
                .any(|root| self.shared_targets.contains(&root))
        })
    }
}

impl Default for CallMapping {
    fn default() -> Self {
        Self {
            entry_loan_aliases: BTreeMap::new(),
            suspended_ancestors: BTreeSet::new(),
            parameter_pairs: Vec::new(),
            argument_targets: Vec::new(),
            shared_storage: BTreeSet::new(),
            shared_loans: BTreeSet::new(),
            shared_loan_modes: BTreeMap::new(),
            argument_slots: Vec::new(),
            consumed_argument_slots: BTreeSet::new(),
            callee_return_slot: SlotId::from_u32(0),
            caller_destination_slot: SlotId::from_u32(0),
            callee_local_roles: BTreeSet::new(),
            callee_local_storage: BTreeSet::new(),
            callee_local_loans: BTreeSet::new(),
            callee_local_allocations: BTreeSet::new(),
            shared_targets: BTreeSet::new(),
            projected_members: BTreeMap::new(),
            target_offsets: BTreeMap::new(),
            shared_slices: BTreeMap::new(),
            partial_shared_views: BTreeSet::new(),
            vacant_targets: BTreeSet::new(),
            ordinary_targets: BTreeSet::new(),
            return_group_relations: Vec::new(),
            imported_cover_roles: BTreeMap::new(),
        }
    }
}

/// Collect a sorted, deduplicated group-role relation from a structural slot
/// correspondence. Each pair is `(first slot, second slot)` and produces a
/// `(first role, second role)` relation.
fn role_relation_from_slots(
    first_shape: &ContextShape,
    second_shape: &ContextShape,
    pairs: impl IntoIterator<Item = (SlotId, SlotId)>,
) -> Vec<(GroupRoleId, GroupRoleId)> {
    let mut relation = BTreeSet::new();
    for (first, second) in pairs {
        if let (Some(first), Some(second)) = (
            first_shape.group_role(first),
            second_shape.group_role(second),
        ) {
            relation.insert((first, second));
        }
    }
    relation.into_iter().collect()
}

/// Translate a coverage mask through a role relation.
///
/// The relation is a set of pairs, so several `from` roles may collapse into a
/// single `to` role (many-to-one fold) and one `from` role may expand into
/// several `to` roles (one-to-many family return). Unrelated roles are dropped
/// because the receiving body has no slot that names them.
fn translate_group_mask(mask: GroupMask, relation: &[(GroupRoleId, GroupRoleId)]) -> GroupMask {
    let mut translated = GroupMask::empty();
    for (from, to) in relation {
        if mask.contains(from.raw()) {
            if let Ok(next) = translated.with(to.raw()) {
                translated = next;
            }
        }
    }
    translated
}

/// The caller roles that a coverage mask contributes to a relation.
fn imported_group_roles(mask: GroupMask, relation: &[(GroupRoleId, GroupRoleId)]) -> BTreeSet<u32> {
    relation
        .iter()
        .filter_map(|(from, _)| mask.contains(from.raw()).then_some(from.raw()))
        .collect()
}

fn cover_mask_in(base: &BaseState, port: DomainPortId) -> Option<GroupMask> {
    let BaseState::Reachable { must, .. } = base else {
        return None;
    };
    must.details().iter().find_map(|fact| match fact {
        MustFact::Covers(candidate, groups) if *candidate == port => Some(*groups),
        _ => None,
    })
}

fn set_cover_in(base: &mut BaseState, port: DomainPortId, groups: GroupMask) {
    let BaseState::Reachable { must, .. } = base else {
        return;
    };
    must.retain_details(
        |fact| !matches!(fact, MustFact::Covers(candidate, _) if *candidate == port),
    );
    if !groups.is_empty() {
        must.insert(MustFact::covers(port, groups));
    }
}

/// A structured call-boundary failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallBoundaryError {
    /// Source span of the call site, when available.
    pub span: Span,
    /// The failed boundary feature.
    pub feature: CallBoundaryFeature,
}

impl CallBoundaryError {
    /// Construct a boundary error with the call-site span.
    pub const fn new(span: Span, feature: CallBoundaryFeature) -> Self {
        Self { span, feature }
    }
}

impl fmt::Display for CallBoundaryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "call boundary error: {}", self.feature)
    }
}

impl std::error::Error for CallBoundaryError {}

/// The structured reason a call boundary failed.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum CallBoundaryFeature {
    /// The argument count does not match the callee parameter count.
    ArityMismatch {
        /// Expected argument count.
        expected: usize,
        /// Supplied argument count.
        found: usize,
    },
    /// The call type arguments do not match the callee's generic parameters.
    TypeArgumentArityMismatch {
        /// Expected type-argument count.
        expected: usize,
        /// Supplied type-argument count.
        found: usize,
    },
    /// The argument slot is not definitely full.
    MissingFull {
        /// The argument slot.
        slot: SlotId,
    },
    /// The argument slot lacks ownership or package-control authority.
    MissingAuthority {
        /// The argument slot.
        slot: SlotId,
    },
    /// A `vacant` marker was supplied for a parameter without the contract.
    VacancyNotPermitted {
        /// Parameter index.
        index: usize,
    },
    /// A vacancy-permitting parameter was called without the caller opt-in.
    MissingVacancyOptIn {
        /// Parameter index.
        index: usize,
    },
    /// A local operand does not map to a prepared caller slot.
    UnknownLocal {
        /// The caller local.
        local: LocalId,
    },
    /// A destination place does not map to a prepared caller slot.
    UnknownPlace {
        /// The caller place.
        place: PlaceId,
    },
    /// A reference argument has no incoming loan target in the caller state.
    MissingReferenceTarget {
        /// The reference argument slot.
        slot: SlotId,
    },
    /// A reference target is not definitely readable.
    MissingRead {
        /// The target slot.
        slot: SlotId,
    },
    /// An exclusive reference target is not definitely writable.
    MissingWrite {
        /// The target slot.
        slot: SlotId,
    },
    /// A constant was used with a passing convention it cannot represent.
    UnsupportedConstant {
        /// The constant operand.
        constant: ConstantId,
        /// The rejected convention.
        convention: ArgumentConvention,
    },
    /// The hidden callable-environment argument is malformed.
    UnsupportedCallableEnvironment,
    /// The callable environment reference targets more than one value.
    AmbiguousCallableTarget,
    /// A live access path outside the invocation still borrows its receiver.
    BorrowedCallable { loan: LoanRoleId },
    /// The call point is not a `Call` terminator or is otherwise unusable.
    UnsupportedCallPoint,
    /// The caller state has no reachable partition at the call.
    UnreachableCaller,
}

impl fmt::Display for CallBoundaryFeature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CallBoundaryFeature::ArityMismatch { expected, found } => {
                write!(f, "expected {expected} argument(s), found {found}")
            }
            CallBoundaryFeature::TypeArgumentArityMismatch { expected, found } => {
                write!(f, "expected {expected} type argument(s), found {found}")
            }
            CallBoundaryFeature::MissingFull { .. } => {
                f.write_str("the argument may be uninitialized")
            }
            CallBoundaryFeature::MissingAuthority { .. } => {
                f.write_str("the caller lacks permission to transfer the argument")
            }
            CallBoundaryFeature::VacancyNotPermitted { index } => {
                write!(
                    f,
                    "argument {index} is marked vacant but the parameter does not permit vacancy"
                )
            }
            CallBoundaryFeature::MissingVacancyOptIn { index } => {
                write!(
                    f,
                    "parameter {index} permits error vacancy but the argument is not marked vacant"
                )
            }
            CallBoundaryFeature::UnknownLocal { .. } => {
                f.write_str("the argument storage cannot be resolved")
            }
            CallBoundaryFeature::UnknownPlace { .. } => {
                f.write_str("the result storage cannot be resolved")
            }
            CallBoundaryFeature::MissingReferenceTarget { .. } => {
                f.write_str("the reference has no available target")
            }
            CallBoundaryFeature::MissingRead { .. } => {
                f.write_str("the reference target may not be readable")
            }
            CallBoundaryFeature::MissingWrite { .. } => {
                f.write_str("the reference target may not be writable")
            }
            CallBoundaryFeature::UnsupportedConstant { .. } => {
                f.write_str("the parameter requires a storage location")
            }
            CallBoundaryFeature::UnsupportedCallableEnvironment => {
                f.write_str("hidden callable-environment argument is malformed")
            }
            CallBoundaryFeature::AmbiguousCallableTarget => {
                f.write_str("callable environment reference targets multiple values")
            }
            CallBoundaryFeature::BorrowedCallable { .. } => {
                f.write_str("cannot call a function while its environment is borrowed")
            }
            CallBoundaryFeature::UnsupportedCallPoint => {
                f.write_str("program point does not name a supported call terminator")
            }
            CallBoundaryFeature::UnreachableCaller => {
                f.write_str("caller state has no reachable partition")
            }
        }
    }
}

/// Boundary reachability follows only the roles named by a fact. Domain
/// coverage has its own group relation and never connects two components.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Role {
    Slot(SlotId),
    Loan(LoanRoleId),
    Storage(StorageRoleId),
    Allocation(AllocationRoleId),
}

fn may_roles(fact: &MayFact) -> impl Iterator<Item = Role> {
    use Role::*;
    let (first, second) = match *fact {
        MayFact::Depends(slot, target) => (
            Slot(slot),
            match target {
                DependencyTarget::Cell(id) => Some(Storage(id)),
                DependencyTarget::Allocation(id) => Some(Allocation(id)),
                DependencyTarget::Loan(id) => Some(Loan(id)),
                DependencyTarget::SavedBorrow(_)
                | DependencyTarget::FrameCallback(..)
                | DependencyTarget::Input(_)
                | DependencyTarget::CurrentThread
                | DependencyTarget::ThreadLocalSharing => None,
            },
        ),
        MayFact::LiveLoan(loan)
        | MayFact::SuspendsExclusive(loan)
        | MayFact::MemberPath(loan, _)
        | MayFact::DropGuard(loan, _)
        | MayFact::RestoreOnEnd(loan, _) => (Loan(loan), None),
        MayFact::HeldBy(loan, slot, _)
        | MayFact::ViewOffset(loan, slot, ..)
        | MayFact::Suspends(loan, slot)
        | MayFact::Targets(loan, slot) => (Loan(loan), Some(Slot(slot))),
        MayFact::Parent(child, parent) => (Loan(child), Some(Loan(parent))),
        MayFact::NeedsAddress(loan, storage) => (Loan(loan), Some(Storage(storage))),
        MayFact::NeedsLifetime(loan, allocation) => (Loan(loan), Some(Allocation(allocation))),
        MayFact::MayAlias(left, right) => (Storage(left), Some(Storage(right))),
        MayFact::Cardinality(slot, _)
        | MayFact::Initialization(slot, _)
        | MayFact::FieldInitialization(slot, _)
        | MayFact::CapturedField(slot, _, _)
        | MayFact::Outstanding(slot, _)
        | MayFact::Implementation(slot, _)
        | MayFact::FamilyMemberMoved(slot, _)
        | MayFact::CursorMemberMoved(slot, _) => (Slot(slot), None),
    };
    std::iter::once(first).chain(second)
}

fn must_roles(fact: &MustFact) -> impl Iterator<Item = Role> {
    use Role::*;
    let roles = match *fact {
        MustFact::ValidStorage(storage) => [Some(Storage(storage)), None],
        MustFact::Full(slot)
        | MustFact::EmptyArray(slot)
        | MustFact::AppendPosition(slot, _)
        | MustFact::EmptyArraysAt(slot, _)
        | MustFact::InactivePayload(slot)
        | MustFact::Enrolled(slot, _, _)
        | MustFact::EnrolledChild(slot, ..)
        | MustFact::BoolValue(slot, _)
        | MustFact::Vacant(slot)
        | MustFact::VacantPayload(slot, _)
        | MustFact::FieldFull(slot)
        | MustFact::FieldVacant(slot)
        | MustFact::CaptureReady(slot)
        | MustFact::SharedOrigin(slot, _)
        | MustFact::FrameCompleted(slot)
        | MustFact::Owns(slot)
        | MustFact::ControlsPackage(slot)
        | MustFact::CanRead(slot)
        | MustFact::CanWrite(slot)
        | MustFact::BelongsTo(slot, _) => [Some(Slot(slot)), None],
        MustFact::Separate(left, right)
        | MustFact::SameSource(left, right)
        | MustFact::ViewRoot(left, right) => [Some(Slot(left)), Some(Slot(right))],
        MustFact::Covers(_, _) => [None, None],
    };
    roles.into_iter().flatten()
}

#[derive(Default)]
struct Roles {
    slots: BTreeSet<SlotId>,
    loans: BTreeSet<LoanRoleId>,
    storage: BTreeSet<StorageRoleId>,
    allocations: BTreeSet<AllocationRoleId>,
}

impl Roles {
    fn len(&self) -> usize {
        self.slots.len() + self.loans.len() + self.storage.len() + self.allocations.len()
    }

    fn for_slots(shape: &ContextShape, slots: impl IntoIterator<Item = SlotId>) -> Self {
        let slots: BTreeSet<_> = slots.into_iter().collect();
        let storage: BTreeSet<_> = slots
            .iter()
            .flat_map(|slot| shape.footprint(*slot))
            .copied()
            .collect();
        let allocations = storage
            .iter()
            .filter_map(|role| shape.storage_allocation(*role))
            .collect();
        Self {
            slots,
            storage,
            allocations,
            ..Self::default()
        }
    }

    fn contains(&self, role: Role) -> bool {
        match role {
            Role::Slot(id) => self.slots.contains(&id),
            Role::Loan(id) => self.loans.contains(&id),
            Role::Storage(id) => self.storage.contains(&id),
            Role::Allocation(id) => self.allocations.contains(&id),
        }
    }

    fn include(&mut self, role: Role, pending: &mut Vec<SlotId>) {
        match role {
            Role::Slot(id) => {
                if self.slots.insert(id) {
                    pending.push(id);
                }
            }
            Role::Loan(id) => {
                self.loans.insert(id);
            }
            Role::Storage(id) => {
                self.storage.insert(id);
            }
            Role::Allocation(id) => {
                self.allocations.insert(id);
            }
        }
    }
}

/// The same locals must be isolated on every path. Any possible
/// reference to a slot, its storage or its allocation prevents projection.
#[derive(Clone, Debug, Default)]
pub(super) struct Dependencies {
    slots: RoleMask<SlotId>,
    storage: RoleMask<StorageRoleId>,
    allocations: RoleMask<AllocationRoleId>,
    pub(super) stale_loans: bool,
}

impl Dependencies {
    pub(super) fn collect(state: &AbstractState) -> (Self, usize) {
        let mut result = Self::default();
        let mut visits = 0;
        for (_, base) in state.iter() {
            let Some(may) = base.may() else { continue };
            visits += may.len();
            // A different partition can hold the same loan. Only a live
            // marker and a holder on this path prevent global pruning.
            let mut live = RoleMask::default();
            let mut held = RoleMask::default();
            let mut required = RoleMask::default();
            for fact in may.iter().filter(|f| Self::tracks(f)) {
                for role in may_roles(fact) {
                    match role {
                        Role::Slot(slot) => result.slots.insert(slot),
                        Role::Storage(storage) => result.storage.insert(storage),
                        Role::Allocation(allocation) => result.allocations.insert(allocation),
                        Role::Loan(loan) => match fact {
                            MayFact::LiveLoan(_) => live.insert(loan),
                            MayFact::HeldBy(..) => held.insert(loan),
                            _ => required.insert(loan),
                        },
                    };
                }
            }
            result.stale_loans |= live != held || !required.is_subset(&live);
        }
        (result, visits)
    }

    pub(super) fn tracks(fact: &MayFact) -> bool {
        !matches!(
            fact,
            MayFact::Initialization(..) | MayFact::FieldInitialization(..)
        )
    }

    fn touches(&self, shape: &ContextShape, slot: SlotId) -> bool {
        self.slots.contains(slot)
            || shape.footprint(slot).iter().any(|&storage| {
                self.storage.contains(storage)
                    || shape
                        .storage_allocation(storage)
                        .is_some_and(|a| self.allocations.contains(a))
            })
    }

    pub(super) fn isolated(&self, shape: &ContextShape, slots: &[SlotId], must: &MustSet) -> bool {
        if slots.iter().any(|&slot| {
            self.touches(shape, slot)
                || super::transfer::append_position(must, slot).is_some()
                || (1..shape.array_path_count(slot))
                    .any(|d| must.contains(&MustFact::EmptyArraysAt(slot, d)))
                || must.contains(&MustFact::FrameCompleted(slot))
                || must.contains(&MustFact::ControlsPackage(slot))
        }) {
            return false;
        }
        // The relational facts form the suffix of MustFact.
        let zero = SlotId::from_u32(0);
        must.details()
            .range(MustFact::Separate(zero, zero)..)
            .next()
            .is_none()
    }
}

#[derive(Default)]
struct Component {
    may: MaySet,
    must: MustSet,
}

/// Facts connected to an implicitly borrowed receiver and its input targets.
/// Slot and loan identities are global, as for ordinary reference parameters.
pub(super) fn receiver_component(
    base: &BaseState,
    shape: &ContextShape,
    roots: &BTreeSet<SlotId>,
) -> BaseState {
    let (component, _) = collect_component(base, shape, None, roots, &BTreeSet::new());
    BaseState::from_sets(component.may, component.must)
}

/// A surviving holder needs the original grant even if a call removed
/// the last copy of that grant from its receiver.
pub(super) fn loan_extent(fact: &MayFact) -> Option<LoanRoleId> {
    match *fact {
        MayFact::LiveLoan(loan)
        | MayFact::Targets(loan, _)
        | MayFact::NeedsAddress(loan, _)
        | MayFact::NeedsLifetime(loan, _) => Some(loan),
        _ => None,
    }
}

fn collect_component(
    base: &BaseState,
    shape: &ContextShape,
    fallback: Option<&ContextShape>,
    seed_slots: &BTreeSet<SlotId>,
    seed_loans: &BTreeSet<LoanRoleId>,
) -> (Component, Roles) {
    collect_boundary(base, shape, fallback, seed_slots, seed_loans, false)
}

fn collect_boundary(
    base: &BaseState,
    shape: &ContextShape,
    fallback: Option<&ContextShape>,
    seed_slots: &BTreeSet<SlotId>,
    seed_loans: &BTreeSet<LoanRoleId>,
    captured: bool,
) -> (Component, Roles) {
    let BaseState::Reachable { may, must } = base else {
        return Default::default();
    };
    let mut selected = MaySet::new();
    let mut roles = Roles {
        slots: seed_slots.clone(),
        loans: seed_loans.clone(),
        ..Roles::default()
    };
    let mut pending: Vec<_> = seed_slots.iter().copied().collect();

    loop {
        // Expand each selected slot once. Suspended locals belong to the
        // active frame schema, even if the caller supplies structural fields.
        while let Some(slot) = pending.pop() {
            for layout in std::iter::once(shape).chain(fallback) {
                roles.storage.extend(layout.footprint(slot));
                for &child in layout
                    .field_children(slot)
                    .iter()
                    .chain(layout.env_field_slots(slot))
                {
                    roles.include(Role::Slot(child), &mut pending);
                }
            }
            for &child in shape.frame_child_slots(slot) {
                roles.include(Role::Slot(child), &mut pending);
            }
        }
        let before = roles.len();
        for fact in may {
            // Follow child captures towards their lenders. A walk in the
            // other direction would import unrelated holders, including
            // sibling tasks borrowing the same value at a repeated spawn.
            // Frame and literal roles can be shared even in ordinary calls.
            match *fact {
                MayFact::HeldBy(loan, holder, _) | MayFact::ViewOffset(loan, holder, ..)
                    if !roles.slots.contains(&holder)
                        && (captured
                            || shape.is_generator_internal_loan(loan)
                            || shape.is_literal_loan(loan)) =>
                {
                    continue
                }
                MayFact::Targets(loan, _)
                | MayFact::Suspends(loan, _)
                | MayFact::NeedsAddress(loan, _)
                | MayFact::NeedsLifetime(loan, _)
                    if !roles.loans.contains(&loan)
                        && (captured || shape.is_literal_loan(loan)) =>
                {
                    continue
                }
                MayFact::Parent(loan, _) if captured && !roles.loans.contains(&loan) => continue,
                MayFact::Depends(holder, _) if captured && !roles.slots.contains(&holder) => {
                    continue
                }
                _ => {}
            }
            if may_roles(fact).any(|r| roles.contains(r)) && selected.insert(*fact) {
                for r in may_roles(fact) {
                    roles.include(r, &mut pending);
                }
            }
        }
        // Follow membership in the same ownership domain. Separation is
        // evidence about two reachable values, not an ownership edge.
        // Following it could import a sibling task from a suspended caller.
        if !captured {
            for &fact in must.details() {
                if let MustFact::SameSource(a, b) = fact {
                    if roles.slots.contains(&a) || roles.slots.contains(&b) {
                        roles.include(Role::Slot(a), &mut pending);
                        roles.include(Role::Slot(b), &mut pending);
                    }
                }
            }
        }
        if roles.len() == before {
            break;
        }
    }

    // Every role can now be projected once, including the fields of slots
    // discovered through a chain of loans.
    let must = must.project(&roles.slots, &roles.storage, |fact| {
        !matches!(fact, MustFact::Covers(..)) && must_roles(fact).all(|r| roles.contains(r))
    });
    (
        Component {
            may: selected,
            must,
        },
        roles,
    )
}

fn rename_loan(fact: MayFact, roles: &BTreeMap<LoanRoleId, LoanRoleId>) -> MayFact {
    let role = |r| roles.get(&r).copied().unwrap_or(r);
    match fact {
        MayFact::LiveLoan(l) => MayFact::LiveLoan(role(l)),
        MayFact::SuspendsExclusive(l) => MayFact::SuspendsExclusive(role(l)),
        MayFact::MemberPath(l, path) => MayFact::MemberPath(role(l), path),
        MayFact::ViewOffset(l, holder, scope, offset) => {
            MayFact::ViewOffset(role(l), holder, scope, offset)
        }
        MayFact::DropGuard(l, kind) => MayFact::DropGuard(role(l), kind),
        MayFact::HeldBy(l, s, ty) => MayFact::HeldBy(role(l), s, ty),
        MayFact::CapturedField(slot, field, CapturedResource::Loan(l)) => {
            MayFact::CapturedField(slot, field, CapturedResource::Loan(role(l)))
        }
        MayFact::Targets(l, s) => MayFact::Targets(role(l), s),
        MayFact::Suspends(l, s) => MayFact::Suspends(role(l), s),
        MayFact::Parent(c, p) => MayFact::Parent(role(c), role(p)),
        MayFact::NeedsAddress(l, s) => MayFact::NeedsAddress(role(l), s),
        MayFact::NeedsLifetime(l, a) => MayFact::NeedsLifetime(role(l), a),
        MayFact::RestoreOnEnd(l, r) => MayFact::RestoreOnEnd(role(l), r),
        MayFact::Depends(s, DependencyTarget::Loan(l)) => {
            MayFact::Depends(s, DependencyTarget::Loan(role(l)))
        }
        other => other,
    }
}

/// The same positional mapping transports arguments, return values and
/// captured fields. External roles retain their original identities.
#[derive(Default)]
struct ValueMap {
    slots: BTreeMap<SlotId, SlotId>,
    storage: BTreeMap<StorageRoleId, StorageRoleId>,
    allocations: BTreeMap<AllocationRoleId, AllocationRoleId>,
}

impl ValueMap {
    fn between(
        source: &ContextShape,
        from: SlotId,
        destination: &ContextShape,
        to: SlotId,
    ) -> Self {
        let mut map = Self::default();
        map.slots.insert(from, to);
        // The calling convention supplies the storage of the root.
        for (left, right) in value_pairs(source, from, destination, to)
            .into_iter()
            .skip(1)
        {
            map.slots.insert(left, right);
            for (&a, &b) in source
                .footprint(left)
                .iter()
                .zip(destination.footprint(right))
            {
                map.storage.insert(a, b);
                if let (Some(x), Some(y)) = (
                    source.storage_allocation(a),
                    destination.storage_allocation(b),
                ) {
                    map.allocations.insert(x, y);
                }
            }
        }
        map
    }

    fn maps(&self, role: Role) -> bool {
        match role {
            Role::Slot(id) => self.slots.contains_key(&id),
            Role::Storage(id) => self.storage.contains_key(&id),
            Role::Allocation(id) => self.allocations.contains_key(&id),
            Role::Loan(_) => false,
        }
    }

    fn rename(
        &self,
        shape: &ContextShape,
        receiving: &ContextShape,
        component: Component,
    ) -> Component {
        let mut may = MaySet::new();
        for fact in component.may {
            if let MayFact::Depends(slot, restriction) = fact {
                if self.erased_member(shape, slot).is_some_and(|(root, _)| {
                    super::thread::covered_restriction(shape, slot, root, restriction)
                }) {
                    continue;
                }
            }
            // summarize_unmapped_fields attaches the complete member's
            // public thread restrictions to the receiving array. Its
            // private representation can have stricter requirements.
            if matches!(fact, MayFact::Depends(slot,
                DependencyTarget::CurrentThread | DependencyTarget::ThreadLocalSharing)
                if self.projected_member(shape, slot).is_some())
            {
                continue;
            }
            may.insert(self.rename_may(shape, fact));
            // A generic factory can return a closure whose signature hides
            // a record. The receiver retains the loan or obligation now and
            // can reopen its field at dispatch using the source layout.
            let Some((field, resource)) = fact.captured_resource() else {
                continue;
            };
            if let Some((parent, capture)) = self.erased_member(shape, field) {
                if shape.is_env_field(parent) {
                    may.insert(MayFact::CapturedField(capture, field, resource));
                }
            }
        }
        let mut must: MustSet = component
            .must
            .iter()
            .filter_map(|fact| {
                let mapped = self.rename_must(fact);
                // Path numbers are local to an array layout. An erased
                // capture can associate different types with one position.
                if let (MustFact::EmptyArraysAt(from, index), MustFact::EmptyArraysAt(to, _)) =
                    (fact, mapped)
                {
                    let index = index as usize - 1;
                    if shape.array_paths(from).get(index)?
                        != receiving.array_paths(to).get(index)?
                    {
                        return None;
                    }
                }
                Some(mapped)
            })
            .collect();
        // Several precise indices can map to one parameter field. The
        // receiving summary excludes a payload only if every index does.
        let mut inactive = BTreeMap::new();
        for (&source, &destination) in &self.slots {
            // A named function has no captures to map. Its parameter can
            // still reserve positions for other implementations.
            if receiving.positional_captures(destination) {
                super::transfer::mark_unused_captures(
                    shape,
                    source,
                    receiving,
                    destination,
                    &mut must,
                );
            }
            // A concrete empty array has no member slots. Its receiving
            // layout can have summaries that need the empty guarantee.
            if component.must.contains(&MustFact::EmptyArray(source))
                && receiving.is_owned_array_slot(destination)
            {
                super::transfer::empty_summary(receiving, &mut must, destination);
            }
            if self.projected_member(shape, source).is_some() {
                *inactive.entry(destination).or_insert(true) &=
                    super::transfer::inactive_payload(shape, &component.must, source);
            }
        }
        // A single index cannot grant access, initialization or a known
        // value to every member. Only the intersection above survives.
        if !inactive.is_empty() {
            must.retain(|fact| {
                !must_roles(fact)
                    .any(|role| matches!(role, Role::Slot(s) if inactive.contains_key(&s)))
            });
        }
        for (field, absent) in inactive {
            if absent {
                must.insert(MustFact::InactivePayload(field));
            }
        }
        Component { may, must }
    }

    /// Array indices and generic capture fields can lose their layout at
    /// a call. Keep loans and obligations on the enclosing value. Only the
    /// original field owns its initialization, storage and access rights.
    fn erased_member(&self, shape: &ContextShape, holder: SlotId) -> Option<(SlotId, SlotId)> {
        let mut slot = holder;
        while !self.slots.contains_key(&slot) {
            let parent = shape
                .member_parent(slot)
                .or_else(|| shape.capture_owner(slot))?;
            if let Some(&family) = self.slots.get(&parent) {
                if shape.is_element_slot(slot)
                    || shape.is_env_field(slot)
                    || shape.is_env_field(parent)
                {
                    return Some((parent, family));
                }
            }
            slot = parent;
        }
        None
    }

    /// A field can have its own receiving summary even though its containing
    /// array element lost its index. Keep the public contract of the complete
    /// member on that field, just as for a local append.
    fn projected_member(&self, shape: &ContextShape, holder: SlotId) -> Option<(SlotId, SlotId)> {
        let summary = *self.slots.get(&holder)?;
        // An enclosing variant payload can have its own summary. Continue
        // through it to the index that was erased at this boundary.
        let mut field = holder;
        while let Some(parent) = shape.member_parent(field) {
            if shape.is_element_slot(field)
                && !self.slots.contains_key(&field)
                && self.slots.contains_key(&parent)
                && shape.is_owned_array_slot(parent)
            {
                return Some((parent, summary));
            }
            field = parent;
        }
        None
    }

    fn rename_may(&self, shape: &ContextShape, fact: MayFact) -> MayFact {
        let rename_slot = |slot: SlotId| self.slots.get(&slot).copied().unwrap_or(slot);
        let rename_holder = |slot| {
            self.erased_member(shape, slot)
                .map_or_else(|| rename_slot(slot), |(_, family)| family)
        };
        let rename_storage = |role: StorageRoleId| self.storage.get(&role).copied().unwrap_or(role);
        let rename_allocation =
            |role: AllocationRoleId| self.allocations.get(&role).copied().unwrap_or(role);
        let rename_target = |target: DependencyTarget| match target {
            DependencyTarget::Cell(role) => DependencyTarget::Cell(rename_storage(role)),
            DependencyTarget::Allocation(role) => {
                DependencyTarget::Allocation(rename_allocation(role))
            }
            other => other,
        };
        match fact {
            MayFact::Depends(slot, target) => {
                MayFact::depends(rename_holder(slot), rename_target(target))
            }
            MayFact::HeldBy(loan, slot, covered) => match self
                .erased_member(shape, slot)
                .or_else(|| self.projected_member(shape, slot))
            {
                Some((parent, family)) => MayFact::HeldBy(
                    loan,
                    family,
                    super::thread::retained_shared_loan(shape, parent, slot, parent, covered),
                ),
                None => MayFact::HeldBy(loan, rename_slot(slot), covered),
            },
            MayFact::ViewOffset(loan, holder, scope, offset) => {
                MayFact::ViewOffset(loan, rename_holder(holder), scope, offset)
            }
            MayFact::Targets(loan, slot) => MayFact::targets(loan, rename_slot(slot)),
            MayFact::Suspends(loan, slot) => MayFact::Suspends(loan, rename_slot(slot)),
            MayFact::NeedsAddress(loan, role) => MayFact::needs_address(loan, rename_storage(role)),
            MayFact::NeedsLifetime(loan, role) => {
                MayFact::needs_lifetime(loan, rename_allocation(role))
            }
            MayFact::Cardinality(slot, class) => MayFact::cardinality(rename_slot(slot), class),
            MayFact::Initialization(slot, alternative) => {
                MayFact::initialization(rename_slot(slot), alternative)
            }
            MayFact::FieldInitialization(slot, alternative) => {
                MayFact::field_initialization(rename_slot(slot), alternative)
            }
            MayFact::MayAlias(left, right) => {
                MayFact::may_alias(rename_storage(left), rename_storage(right))
            }
            MayFact::CapturedField(slot, field, resource) => {
                MayFact::CapturedField(rename_holder(slot), field, resource)
            }
            MayFact::Outstanding(slot, obligation) => {
                MayFact::Outstanding(rename_holder(slot), obligation)
            }
            MayFact::Implementation(slot, implementation) => {
                MayFact::implementation(rename_slot(slot), implementation)
            }
            MayFact::FamilyMemberMoved(slot, key) => {
                MayFact::family_member_moved(rename_slot(slot), key.outside_body())
            }
            MayFact::CursorMemberMoved(slot, cursor) => {
                MayFact::cursor_member_moved(rename_slot(slot), cursor)
            }
            other => other,
        }
    }

    fn rename_must(&self, fact: MustFact) -> MustFact {
        let rename_slot = |slot: SlotId| self.slots.get(&slot).copied().unwrap_or(slot);
        let rename_storage = |role: StorageRoleId| self.storage.get(&role).copied().unwrap_or(role);
        match fact {
            MustFact::ValidStorage(role) => MustFact::valid_storage(rename_storage(role)),
            MustFact::Full(slot) => MustFact::full(rename_slot(slot)),
            MustFact::EmptyArray(slot) => MustFact::EmptyArray(rename_slot(slot)),
            MustFact::AppendPosition(slot, i) => MustFact::AppendPosition(rename_slot(slot), i),
            MustFact::EmptyArraysAt(slot, d) => MustFact::EmptyArraysAt(rename_slot(slot), d),
            MustFact::InactivePayload(slot) => MustFact::InactivePayload(rename_slot(slot)),
            MustFact::Enrolled(slot, body, site) => {
                MustFact::Enrolled(rename_slot(slot), body, site)
            }
            MustFact::EnrolledChild(slot, body, site, child) => {
                MustFact::EnrolledChild(rename_slot(slot), body, site, child)
            }
            MustFact::BoolValue(slot, value) => MustFact::BoolValue(rename_slot(slot), value),
            MustFact::Vacant(slot) => MustFact::vacant(rename_slot(slot)),
            MustFact::VacantPayload(slot, ty) => MustFact::VacantPayload(rename_slot(slot), ty),
            MustFact::FieldFull(slot) => MustFact::field_full(rename_slot(slot)),
            MustFact::FieldVacant(slot) => MustFact::field_vacant(rename_slot(slot)),
            MustFact::CaptureReady(slot) => MustFact::CaptureReady(rename_slot(slot)),
            MustFact::SharedOrigin(slot, id) => MustFact::SharedOrigin(rename_slot(slot), id),
            MustFact::FrameCompleted(slot) => MustFact::frame_completed(rename_slot(slot)),
            MustFact::Owns(slot) => MustFact::owns(rename_slot(slot)),
            MustFact::ControlsPackage(slot) => MustFact::controls_package(rename_slot(slot)),
            MustFact::CanRead(slot) => MustFact::can_read(rename_slot(slot)),
            MustFact::CanWrite(slot) => MustFact::can_write(rename_slot(slot)),
            MustFact::Separate(left, right) => {
                MustFact::separate(rename_slot(left), rename_slot(right))
            }
            MustFact::BelongsTo(slot, port) => MustFact::belongs_to(rename_slot(slot), port),
            MustFact::SameSource(left, right) => {
                MustFact::same_source(rename_slot(left), rename_slot(right))
            }
            MustFact::ViewRoot(view, root) => {
                MustFact::ViewRoot(rename_slot(view), rename_slot(root))
            }
            other => other,
        }
    }
}

fn remove_roles(state: &mut AbstractState, remove: impl Fn(Role) -> bool) {
    // Deleting facts cannot introduce a conflict or change a partition key.
    for base in state.values_mut() {
        if let BaseState::Reachable { may, must } = base {
            may.retain(|fact| !may_roles(fact).any(&remove));
            must.retain(|fact| !must_roles(fact).any(&remove));
        }
    }
}

/// A returned child must suspend every possible surviving lender, even
/// when the argument came from different reborrows on incoming paths.
fn surviving_loan_ancestors(
    loan: LoanRoleId,
    ended_parents: &BTreeMap<LoanRoleId, BTreeSet<LoanRoleId>>,
) -> BTreeSet<LoanRoleId> {
    let mut pending = vec![loan];
    let mut seen = BTreeSet::new();
    let mut surviving = BTreeSet::new();
    while let Some(current) = pending.pop() {
        if !seen.insert(current) {
            continue;
        }
        if let Some(parents) = ended_parents.get(&current) {
            pending.extend(parents);
        } else {
            surviving.insert(current);
        }
    }
    surviving
}

/// Remove local facts from a returned value. Retain the parent of a
/// surviving reborrow even when the intermediate loan has ended.
fn filter_component(
    component: Component,
    mapping: &CallMapping,
    return_loans: &BTreeSet<LoanRoleId>,
    ended_parents: &BTreeMap<LoanRoleId, BTreeSet<LoanRoleId>>,
    preserve: &Roles,
) -> Component {
    let removed = |role| {
        !preserve.contains(role)
            && match role {
                Role::Slot(slot) => mapping.callee_local_roles.contains(&slot),
                Role::Storage(storage) => mapping.callee_local_storage.contains(&storage),
                Role::Allocation(allocation) => {
                    mapping.callee_local_allocations.contains(&allocation)
                }
                Role::Loan(_) => false,
            }
    };
    let local_loans = mapping
        .callee_local_loans
        .difference(return_loans)
        .copied()
        .collect();
    let mut may = MaySet::new();
    for fact in component.may {
        if let MayFact::Parent(child, parent) = fact {
            if ended_parents.contains_key(&parent) {
                for ancestor in surviving_loan_ancestors(parent, ended_parents) {
                    let link = MayFact::parent(child, ancestor);
                    if child != ancestor && !fact_mentions_loans(&link, &local_loans) {
                        may.insert(link);
                    }
                }
                continue;
            }
        }
        if !may_roles(&fact).any(removed) && !fact_mentions_loans(&fact, &local_loans) {
            may.insert(fact);
        }
    }
    let mut must = component.must;
    must.retain(|fact| !must_roles(fact).any(removed));
    Component { may, must }
}

fn insert_component(
    state: &mut AbstractState,
    key: &crate::analysis::partitions::PartitionKey,
    component: &Component,
) {
    let target = state.entry_or_insert_reachable(key);
    if let BaseState::Reachable { may, must } = target {
        may.extend(&component.may);
        must.extend(component.must.iter());
        target.normalize();
    }
}

fn span_at(body: &TypedBody, point: ProgramPoint) -> Span {
    body.point_ref(point)
        .map(|point| match point {
            crate::mir::PointRef::Operation(operation) => operation.source.primary,
            crate::mir::PointRef::Terminator(terminator) => terminator.source.primary,
        })
        .unwrap_or_else(Span::synthetic)
}

fn call_destination(body: &TypedBody, point: ProgramPoint) -> Option<PlaceId> {
    match body.terminator_at(point)?.kind {
        TerminatorKind::Call { destination, .. } => Some(destination),
        _ => None,
    }
}

pub(super) fn reference_targets(state: &AbstractState, slot: SlotId) -> BTreeSet<SlotId> {
    let mut loans = BTreeSet::new();
    let mut targets = BTreeSet::new();
    for (_, base) in state.iter() {
        let Some(may) = base.may() else {
            continue;
        };
        for fact in may {
            if let MayFact::HeldBy(loan, holder, _) = fact {
                if *holder == slot {
                    loans.insert(*loan);
                }
            }
        }
    }
    for (_, base) in state.iter() {
        let Some(may) = base.may() else {
            continue;
        };
        for fact in may {
            if let MayFact::Targets(loan, target) = fact {
                if loans.contains(loan) {
                    targets.insert(*target);
                }
            }
        }
    }
    targets
}

/// Identify the reference fields and referents a partition passes to a
/// call. Their presence can vary even when the selected function is fixed.
pub(super) fn argument_bindings(
    shape: &ContextShape,
    base: &BaseState,
    holders: &BTreeSet<SlotId>,
) -> Vec<MayFact> {
    let mut bindings = Vec::new();
    if let Some(may) = base.may().filter(|_| !holders.is_empty()) {
        let mut loans = BTreeSet::new();
        for fact in may {
            if let MayFact::HeldBy(loan, holder, _) = fact {
                if holders.contains(holder) {
                    loans.insert(*loan);
                    bindings.push(*fact);
                }
            }
        }
        // Follow the same grants as the call's restoration check. An argument
        // can point to the same enum in two partitions but borrow a different
        // value through each variant.
        let grants = super::transfer::exclusive_access(shape, may, &loans).grants;
        bindings.extend(
            may.iter()
                .filter(|f| matches!(f, MayFact::Targets(loan, _) if grants.contains(loan))),
        );
    }
    bindings
}

/// Each call uses one referent. A shared temporary can hold alternative
/// loans. An indexed grant can select one member of a known
/// array. Preserve the original address and lifetime requirements in both
/// cases. Split one argument at a time to avoid a Cartesian product.
pub(super) fn argument_choices<'a>(
    shape: &ContextShape,
    body: &TypedBody,
    input: &'a AbstractState,
    arguments: &[CallArgument],
) -> Option<impl Iterator<Item = AbstractState> + 'a> {
    enum Choice {
        Shared(SlotId, LoanRoleId),
        Member(super::transfer::MemberGrant),
    }

    let choices = arguments.iter().find_map(|argument| {
        let slot = shape.direct_local_slot(argument.operand.as_local()?)?;
        if !shape.slot_is_temporary(slot) {
            return None;
        }
        if !shape.element_places().is_empty() {
            let mut plans = input.iter().map(|(_, base)| {
                super::transfer::argument_members(shape, body, base, slot, argument.convention)
            });
            if let Some(Some(plan)) = plans.next() {
                if plans.all(|p| p.as_ref() == Some(&plan)) {
                    return Some(plan.into_iter().map(Choice::Member).collect::<Vec<_>>());
                }
            }
        }
        if argument.convention.reference_mode() != Some(RefMode::Shared) {
            return None;
        }
        let mut loans = BTreeSet::new();
        for (_, base) in input.iter() {
            let held = super::transfer::loans_held_by(base.may()?, slot);
            if held.is_empty() {
                return None;
            }
            loans.extend(held);
        }
        if loans.len() < 2
            || loans
                .iter()
                .any(|&loan| shape.loan_mode(loan) != Some(RefMode::Shared))
            || reference_targets(input, slot).len() < 2
        {
            return None;
        }
        Some(
            loans
                .into_iter()
                .map(|loan| Choice::Shared(slot, loan))
                .collect(),
        )
    })?;
    Some(choices.into_iter().map(move |choice| {
        AbstractState::from_entries(input.iter().filter_map(|(key, base)| {
            let BaseState::Reachable { may, must } = base else {
                return None;
            };
            let mut narrowed = may.clone();
            match choice {
                Choice::Shared(slot, selected) => {
                    let mut present = false;
                    narrowed.retain(|fact| match fact {
                        MayFact::HeldBy(loan, holder, _) if *holder == slot => {
                            present |= *loan == selected;
                            *loan == selected
                        }
                        _ => true,
                    });
                    if !present {
                        return None;
                    }
                }
                Choice::Member(grant) => grant.select(&mut narrowed),
            }
            Some((key.clone(), BaseState::from_sets(narrowed, must.clone())))
        }))
    }))
}

/// True when `slot` holds an exclusive loan that targets `target`.
fn exclusive_reference_target(state: &AbstractState, slot: SlotId, target: SlotId) -> bool {
    let mut exclusive_loans = BTreeSet::new();
    for (_, base) in state.iter() {
        let Some(may) = base.may() else {
            continue;
        };
        for fact in may {
            if let MayFact::HeldBy(loan, holder, _) = fact {
                if *holder == slot {
                    exclusive_loans.insert(*loan);
                }
            }
        }
    }
    if exclusive_loans.is_empty() {
        return false;
    }
    state.iter().any(|(_, base)| {
        base.may().is_some_and(|may| {
            may.iter()
                .any(|fact| matches!(fact, MayFact::Targets(loan, slot) if exclusive_loans.contains(loan) && *slot == target))
        })
    })
}

fn guaranteed(check: FactCheck) -> bool {
    check.is_guaranteed()
}

fn target_definitely_full(shape: &ContextShape, state: &AbstractState, slot: SlotId) -> bool {
    if shape.is_field_slot(slot) {
        guaranteed(super::query::definitely_field_full(state, slot))
    } else {
        guaranteed(definitely_full(state, slot))
    }
}

fn callee_role_sets(
    shape: &ContextShape,
    roots: impl IntoIterator<Item = SlotId>,
) -> (
    BTreeSet<SlotId>,
    BTreeSet<StorageRoleId>,
    BTreeSet<LoanRoleId>,
    BTreeSet<AllocationRoleId>,
) {
    let slots: BTreeSet<SlotId> = shape
        .direct_locals()
        .values()
        .copied()
        .chain(roots)
        .flat_map(|root| super::transfer::subtree_slots(shape, root))
        .collect();
    let mut storage: BTreeSet<StorageRoleId> = shape
        .slot_footprints()
        .values()
        .flatten()
        .copied()
        .collect();
    let mut allocations: BTreeSet<AllocationRoleId> =
        shape.storage_allocations().values().copied().collect();
    let mut loans = BTreeSet::new();
    for roles in shape.borrows().values() {
        loans.insert(roles.loan);
        storage.extend(roles.storage.iter().copied());
        allocations.insert(roles.allocation);
    }
    for roles in shape.matrix_roles_map().values() {
        loans.extend(roles.domain_loans.iter().copied());
        loans.extend(roles.element_loans.iter().copied());
        storage.extend(roles.storage.iter().copied());
        allocations.insert(roles.allocation);
    }
    for roles in shape.split_at_roles_map().values() {
        loans.insert(roles.prefix_loan);
        loans.insert(roles.suffix_loan);
        allocations.insert(roles.allocation);
    }
    // The prepared role for a literal names program-lifetime storage.
    for literal in shape
        .borrows()
        .values()
        .filter(|roles| roles.static_target.is_some())
    {
        for role in &literal.storage {
            storage.remove(role);
        }
        allocations.remove(&literal.allocation);
    }
    (slots, storage, loans, allocations)
}

/// Whether one prepared parameter carries the explicit vacancy contract.
fn parameter_permits_vacancy(callee: &PreparedBodyShape, index: usize) -> bool {
    let port = BoundaryPortId::from_u32(u32::try_from(index).unwrap_or(u32::MAX));
    callee
        .shape
        .exit_obligations()
        .iter()
        .any(|obligation| obligation.port == port && obligation.kind == ExitObligationKind::Vacant)
}

/// Drop loans that are held only by a caller role outside the value being
/// passed. A by-value argument does not import a separate caller reference that
/// merely targets it; a reference field inside the moved value is held by a
/// descendant slot and therefore stays in the component.
fn prune_external_value_loans(
    component: &mut Component,
    loans: &mut BTreeSet<LoanRoleId>,
    caller_shape: &ContextShape,
    argument: SlotId,
) -> bool {
    let allowed: BTreeSet<_> = super::transfer::subtree_slots(caller_shape, argument)
        .into_iter()
        .collect();
    let mut external = BTreeSet::new();
    for fact in &component.may {
        if let MayFact::HeldBy(loan, holder, _) = fact {
            if allowed.contains(holder) {
                continue;
            }
            let held_inside = component.may.iter().any(|candidate| {
                matches!(candidate, MayFact::HeldBy(candidate_loan, holder, _)
                    if candidate_loan == loan && allowed.contains(holder))
            });
            let targets_argument = component.may.iter().any(|candidate| {
                matches!(candidate, MayFact::Targets(candidate_loan, target)
                    if candidate_loan == loan && *target == argument)
            });
            if !held_inside && component.may.iter().any(|fact| matches!(fact,
                MayFact::Targets(candidate, target) if *candidate == *loan
                    && allowed.contains(target)
                    && (caller_shape.is_owned_array_slot(argument) || caller_shape.is_box_slot(argument))
            )) {
                return false;
            }
            if !held_inside && targets_argument {
                external.insert(*loan);
            }
        }
    }
    if external.is_empty() {
        return true;
    }
    component
        .may
        .retain(|fact| !fact_mentions_loans(fact, &external));
    loans.retain(|loan| !external.contains(loan));
    true
}

/// Collecting a shared loan also finds other references to the same target.
/// Recursive calls and sibling generator frames reuse local slot IDs.
/// Keep the older activation's locals out of the new entry. Remember its
/// grants so dropping the callee's copy cannot release them.
fn suspend_shared_holders(
    component: &mut Component,
    shape: &ContextShape,
    callee: &PreparedBodyShape,
    argument: &ValueMap,
    suspended: &mut BTreeSet<LoanRoleId>,
) -> bool {
    // A frame can also hold unrelated exclusive grants and its internal loan.
    let mut hidden = BTreeSet::new();
    let tasks: BTreeSet<_> = component
        .may
        .iter()
        .filter_map(|fact| match *fact {
            MayFact::Outstanding(slot, super::facts::CompletionObligation::Join(owner, _))
                if owner == callee.body =>
            {
                Some(slot)
            }
            _ => None,
        })
        .collect();
    for fact in &component.may {
        if let MayFact::HeldBy(loan, holder, _) = fact {
            // The other half of a split can lead back to the caller's task
            // through their common lender. Only the caller owns that handle.
            if tasks.contains(holder)
                && !argument.slots.contains_key(holder)
                && super::transfer::is_split_at_output_loan(shape, *loan)
            {
                hidden.insert((*holder, *loan));
            }
            if !argument.slots.contains_key(holder)
                && shape.loan_mode(*loan) == Some(RefMode::Shared)
                && (shape.slot_convention(*holder)
                    == Some(super::shape::OwnershipConvention::Reference)
                    || shape
                        .frame_value(*holder)
                        .is_some_and(|frame| frame.body == callee.body))
            {
                hidden.insert((*holder, *loan));
            }
        }
    }
    if hidden.is_empty() {
        return false;
    }
    for fact in &component.may {
        if let MayFact::Targets(_, target) = fact {
            hidden.retain(|&(slot, _)| !shape.is_in_storage_subtree(slot, *target));
        }
    }
    component.may.retain(|fact| match *fact {
        MayFact::HeldBy(loan, holder, _) | MayFact::ViewOffset(loan, holder, ..)
            if hidden.contains(&(holder, loan)) =>
        {
            suspended.insert(loan);
            false
        }
        _ => true,
    });
    !hidden.is_empty()
}

/// An indexed reborrow pins an entire array but transfers one element. An
/// unknown index cannot select a particular field's dependencies or holes.
/// Only project an array whose members have no such facts to distribute.
fn member_projections(
    shape: &ContextShape,
    base: &BaseState,
    root: SlotId,
    parameters: &[SlotId],
) -> Option<BTreeMap<SlotId, (LoanRoleId, SlotId)>> {
    let (may, must) = (base.may()?, base.must()?);
    if !must.contains(&MustFact::full(root)) && !must.contains(&MustFact::field_full(root)) {
        return None;
    }
    let members = super::transfer::subtree_slots(shape, root);
    let inside = |role| matches!(role, Role::Slot(slot) if members.contains(&slot));
    if may.iter().any(|fact| {
        !matches!(fact, MayFact::Targets(_, slot) if *slot == root) && may_roles(fact).any(inside)
    }) || must.iter().any(|fact| {
        // A grant on one member cannot change the outer array's length.
        if matches!(fact, MustFact::AppendPosition(slot, _) if slot == root) {
            return false;
        }
        !matches!(
            fact,
            MustFact::Full(_)
                | MustFact::FieldFull(_)
                | MustFact::Owns(_)
                | MustFact::ControlsPackage(_)
                | MustFact::CanRead(_)
                | MustFact::CanWrite(_)
        ) && must_roles(&fact).any(inside)
    }) {
        return None;
    }

    let unique_grant = |holder| {
        let grants = super::transfer::loans_held_by(may, holder);
        grants.first().copied().filter(|_| grants.len() == 1)
    };
    let mut result = BTreeMap::new();
    for &parameter in parameters {
        let grant = unique_grant(parameter)?;
        // A read-only argument keeps the original lender. Every mutable
        // argument must be separate from all other arguments on this root,
        // including readers that precede it in the call.
        if shape.loan_mode(grant) == Some(RefMode::Shared) {
            continue;
        }
        let projection = super::transfer::indexed_member(shape, may, grant, root)?;
        let member = projection.member;
        let reserved = |role| matches!(role, Role::Slot(s) if s == member);
        if !projection.independent
            || !may.targets(grant).eq([root])
            || result.contains_key(&member)
            || parameters.iter().any(|&other| {
                other != parameter && !must.contains(&MustFact::separate(parameter, other))
            })
            || must.iter().any(|fact| must_roles(&fact).any(reserved))
            || may.iter().any(|fact| may_roles(fact).any(reserved))
        {
            return None;
        }
        result.insert(member, (grant, root));
    }
    Some(result)
}

/// Give each proven disjoint member its own initialization state. Keep
/// address and lifetime requirements on the original grants. Every caller
/// partition must agree on the grant-to-slot mapping used for the return.
fn project_disjoint_members(
    entry: &mut AbstractState,
    caller: &ContextShape,
    parameters: &[(SlotId, SlotId)],
    targets: &[BTreeSet<SlotId>],
) -> BTreeMap<SlotId, (LoanRoleId, SlotId)> {
    let mut projected = BTreeMap::new();
    if caller.indexed_reborrows.is_empty() {
        return projected;
    }
    let mut groups = BTreeMap::<SlotId, Vec<SlotId>>::new();
    for ((_, parameter), roots) in parameters.iter().zip(targets) {
        for root in roots {
            groups.entry(*root).or_default().push(*parameter);
        }
    }
    for (root, group) in groups {
        if !(caller.is_owned_array_slot(root) || caller.fixed_array_length(root).is_some()) {
            continue;
        }
        let mut plans = entry
            .iter()
            .map(|(_, base)| member_projections(caller, base, root, &group));
        let Some(Some(plan)) = plans.next() else {
            continue;
        };
        if plans.all(|other| other.as_ref() == Some(&plan)) {
            projected.extend(plan);
        }
    }
    if !projected.is_empty() {
        for key in entry.entries().keys().cloned().collect::<Vec<_>>() {
            if let Some(BaseState::Reachable { may, must }) = entry.get_mut(&key) {
                for (&member, &(loan, root)) in &projected {
                    may.remove(&MayFact::targets(loan, root));
                    may.insert(MayFact::targets(loan, member));
                    // The call recorded offsets against the enclosing array.
                    // A projected member is a complete value with its own
                    // origin, even if its row index was unknown.
                    may.retain(|fact| !matches!(fact, MayFact::ViewOffset(id, ..) if *id == loan));
                    must.insert(MustFact::full(member));
                    must.insert(MustFact::owns(member));
                    super::transfer::install_result_fields(caller, member, must);
                }
            }
        }
    }
    projected
}

/// Moving one element records possible counts and a vacancy on the array.
/// A repair clears the member marker. The counts and the array's vacancy
/// alternative can remain even when the handle is definitely present.
fn projected_array_summary(
    shape: &ContextShape,
    projected: &Roles,
    must: &MustSet,
    fact: &MayFact,
) -> bool {
    let slot = match *fact {
        MayFact::Cardinality(slot, _) | MayFact::Initialization(slot, InitAlternative::Vacant) => {
            slot
        }
        _ => return false,
    };
    projected.slots.contains(&slot)
        && shape.is_owned_array_slot(slot)
        && if shape.is_field_slot(slot) {
            must.contains(&MustFact::field_full(slot))
        } else {
            must.contains(&MustFact::full(slot))
        }
}

/// Projected values must be restored and free of untracked dependencies on
/// every exit. Only the original loan may continue to name the member.
pub(super) fn unrestored_member(
    exit: &AbstractState,
    mapping: &CallMapping,
    caller: &ContextShape,
) -> Option<SlotId> {
    for (&member, &(grant, root)) in &mapping.projected_members {
        let roles = Roles::for_slots(caller, caller.value_slots(member));
        for (_, base) in exit.iter() {
            let BaseState::Reachable { may, must } = base else {
                continue;
            };
            if !must.contains(&MustFact::full(member))
                || may.iter().any(|fact| {
                    *fact != MayFact::targets(grant, member)
                        && may_roles(fact).any(|role| roles.contains(role))
                        && !projected_array_summary(caller, &roles, must, fact)
                })
            {
                return Some(root);
            }
        }
    }
    None
}

/// Enter a direct call and produce the callee entry state plus its inverse map.
///
/// The caller state is transformed partition by partition. Every argument's
/// connected boundary component is copied, with only the mapped argument slot
/// renamed to the formal parameter slot. All other role IDs are shared verbatim.
#[allow(clippy::too_many_arguments)]
pub fn enter_call(
    caller_state: &AbstractState,
    caller_shape: &ContextShape,
    callee: &PreparedBodyShape,
    body: &TypedBody,
    point: ProgramPoint,
    arguments: &[CallArgument],
    type_args: &[TypeId],
) -> Result<(AbstractState, CallMapping), CallBoundaryError> {
    let (callee_entry, _caller_suspended, mapping) = enter_call_with_suspended(
        caller_state,
        caller_shape,
        callee,
        body,
        point,
        arguments,
        type_args,
    )?;
    Ok((callee_entry, mapping))
}

/// Enter a direct call and return the callee entry state, the suspended caller
/// state, and the inverse mapping.
///
/// The suspended caller state has each argument slot's value and held-loan
/// facts removed while unrelated target access and restoration obligations stay
/// in place. The solver registers this state in a waiter and later replaces the
/// affected component with [`apply_exit`].
#[allow(clippy::too_many_arguments)]
pub fn enter_call_with_suspended(
    caller_state: &AbstractState,
    caller_shape: &ContextShape,
    callee: &PreparedBodyShape,
    body: &TypedBody,
    point: ProgramPoint,
    arguments: &[CallArgument],
    type_args: &[TypeId],
) -> Result<(AbstractState, AbstractState, CallMapping), CallBoundaryError> {
    let span = span_at(body, point);
    if arguments.len() != callee.parameter_slots.len() {
        return Err(CallBoundaryError::new(
            span,
            CallBoundaryFeature::ArityMismatch {
                expected: callee.parameter_slots.len(),
                found: arguments.len(),
            },
        ));
    }
    if type_args.len() != callee.generic_params.len() {
        return Err(CallBoundaryError::new(
            span,
            CallBoundaryFeature::TypeArgumentArityMismatch {
                expected: callee.generic_params.len(),
                found: type_args.len(),
            },
        ));
    }
    let destination = call_destination(body, point)
        .ok_or_else(|| CallBoundaryError::new(span, CallBoundaryFeature::UnsupportedCallPoint))?;
    let destination_slot = body
        .place(destination)
        .and_then(|place| caller_shape.slot_for_place(destination, place))
        .ok_or_else(|| {
            CallBoundaryError::new(
                span,
                CallBoundaryFeature::UnknownPlace { place: destination },
            )
        })?;
    if caller_state.is_unreachable() {
        return Err(CallBoundaryError::new(
            span,
            CallBoundaryFeature::UnreachableCaller,
        ));
    }

    let (callee_slots, callee_storage, callee_loans, callee_allocations) = callee_role_sets(
        &callee.shape,
        callee
            .parameter_slots
            .iter()
            .copied()
            .chain([callee.return_slot]),
    );
    let mut parameter_pairs = Vec::new();
    let mut argument_targets = Vec::new();
    let mut argument_slots = Vec::new();
    let mut consumed_argument_slots: BTreeSet<SlotId> = BTreeSet::new();
    let mut shared_storage = BTreeSet::new();
    let mut shared_loans = BTreeSet::new();
    let mut shared_loan_modes: BTreeMap<LoanRoleId, RefMode> = BTreeMap::new();
    let mut entry_loan_aliases = BTreeMap::new();
    let mut suspended_ancestors = BTreeSet::new();
    let mut shared_targets = BTreeSet::new();
    let mut target_offsets: BTreeMap<SlotId, Option<u64>> = BTreeMap::new();
    let mut vacant_targets = BTreeSet::new();
    let mut ordinary_targets = BTreeSet::new();
    let mut shared_slices = BTreeMap::new();
    let mut partial_shared_views = BTreeSet::new();
    let mut caller_group_relations: BTreeSet<(GroupRoleId, GroupRoleId)> = BTreeSet::new();
    let mut argument_ports: BTreeSet<DomainPortId> = BTreeSet::new();
    let mut reference_cover_roles: BTreeMap<DomainPortId, BTreeSet<u32>> = BTreeMap::new();
    let mut callee_entry = AbstractState::new();
    let mut caller_suspended = caller_state.clone();
    let keys: Vec<_> = caller_state.iter().map(|(key, _)| key.clone()).collect();
    // Retain the caller's observations here. The exit transfer invalidates
    // only observations on targets to which the callee had write access.
    for key in &keys {
        callee_entry.insert_reachable(key.clone());
        if let Some(BaseState::Reachable { must, .. }) = callee_entry.get_mut(key) {
            must.extend(callee.shape.literal_facts());
        }
    }

    for (index, argument) in arguments.iter().enumerate() {
        let parameter = callee.parameter_slots[index];
        let parameter_writable = callee.shape.slot_writable(parameter);
        let parameter_mode = callee.parameter_modes[index].or_else(|| {
            match callee.shape.slot_convention(parameter) {
                Some(crate::analysis::shape::OwnershipConvention::Reference) => {
                    Some(RefMode::Shared)
                }
                _ => None,
            }
        });
        let convention_mode = argument.convention.reference_mode().or(parameter_mode);
        let permits_vacancy = parameter_permits_vacancy(callee, index);
        if argument.convention.is_vacant() && !permits_vacancy {
            return Err(CallBoundaryError::new(
                span,
                CallBoundaryFeature::VacancyNotPermitted { index },
            ));
        }
        if !argument.convention.is_vacant() && permits_vacancy {
            return Err(CallBoundaryError::new(
                span,
                CallBoundaryFeature::MissingVacancyOptIn { index },
            ));
        }
        let reference_mode = argument.convention.reference_mode().or_else(|| {
            argument
                .convention
                .is_vacant()
                .then_some(parameter_mode)
                .flatten()
        });

        let mut seed = BTreeSet::new();
        seed.insert(MustFact::full(parameter));
        seed.insert(MustFact::owns(parameter));
        seed.insert(MustFact::can_read(parameter));
        if parameter_writable || matches!(convention_mode, Some(RefMode::Exclusive)) {
            seed.insert(MustFact::can_write(parameter));
        }
        for key in &keys {
            callee_entry.insert_reachable(key.clone());
            if let Some(base) = callee_entry.get_mut(key) {
                for fact in &seed {
                    base.insert_must(*fact);
                }
                // The caller proved the whole argument full. A coarse caller
                // path may not have propagated every child field fact, so seed
                // the callee's declared inline fields from the callee shape.
                for field in callee.shape.field_descendants(parameter) {
                    // Only the active variant has payload storage. The argument
                    // component below supplies presence for its active payload.
                    if callee
                        .shape
                        .field_path(field)
                        .is_some_and(|path| path.steps.iter().any(|step| step.variant().is_some()))
                    {
                        continue;
                    }
                    base.insert_must(MustFact::field_full(field));
                    base.insert_must(MustFact::can_read(field));
                    for storage in callee.shape.footprint(field) {
                        base.insert_must(MustFact::valid_storage(*storage));
                    }
                }
            }
        }

        let operand = argument.operand;
        let local = match operand {
            Operand::Constant(constant) => {
                if argument.convention.reference_mode().is_some() {
                    return Err(CallBoundaryError::new(
                        span,
                        CallBoundaryFeature::UnsupportedConstant {
                            constant,
                            convention: argument.convention,
                        },
                    ));
                }
                continue;
            }
            Operand::Local(local) => local,
        };
        let argument_slot = caller_shape.direct_local_slot(local).ok_or_else(|| {
            CallBoundaryError::new(span, CallBoundaryFeature::UnknownLocal { local })
        })?;

        if !guaranteed(definitely_full(caller_state, argument_slot)) {
            return Err(CallBoundaryError::new(
                span,
                CallBoundaryFeature::MissingFull {
                    slot: argument_slot,
                },
            ));
        }
        if !guaranteed(has_access(caller_state, argument_slot, AccessKind::Own))
            && !guaranteed(has_access(caller_state, argument_slot, AccessKind::Control))
        {
            return Err(CallBoundaryError::new(
                span,
                CallBoundaryFeature::MissingAuthority {
                    slot: argument_slot,
                },
            ));
        }

        let mut targets = reference_targets(caller_state, argument_slot);
        let mut partial_views = BTreeSet::new();
        if let Some(mode) = reference_mode {
            if targets.is_empty() && matches!(mode, RefMode::Exclusive) {
                return Err(CallBoundaryError::new(
                    span,
                    CallBoundaryFeature::MissingReferenceTarget {
                        slot: argument_slot,
                    },
                ));
            }
            for target in &targets {
                if !target_definitely_full(caller_shape, caller_state, *target) {
                    let ranges = (mode == RefMode::Shared)
                        .then(|| {
                            partial_view_ranges(
                                caller_shape,
                                caller_state,
                                argument_slot,
                                *target,
                                caller_shape.length_input(point) == Some(index),
                            )
                        })
                        .flatten();
                    if let Some(ranges) = ranges {
                        shared_slices.extend(ranges);
                        partial_views.insert(*target);
                    } else {
                        return Err(CallBoundaryError::new(
                            span,
                            CallBoundaryFeature::MissingFull { slot: *target },
                        ));
                    }
                }
                match mode {
                    RefMode::Shared => {
                        if !guaranteed(has_access(caller_state, *target, AccessKind::Read))
                            && !exclusive_reference_target(caller_state, argument_slot, *target)
                        {
                            return Err(CallBoundaryError::new(
                                span,
                                CallBoundaryFeature::MissingRead { slot: *target },
                            ));
                        }
                    }
                    RefMode::Exclusive => {
                        // An exclusive reference argument holds the target's
                        // write authority itself: forming `&mut x` removed the
                        // caller's direct `CanWrite(x)`. The incoming loan is
                        // the capability being passed, so requiring direct
                        // target write access here would reject every valid
                        // `&mut` argument. The loan and target-full checks above
                        // already establish the capability.
                        if !guaranteed(has_access(caller_state, *target, AccessKind::Write))
                            && !exclusive_reference_target(caller_state, argument_slot, *target)
                        {
                            return Err(CallBoundaryError::new(
                                span,
                                CallBoundaryFeature::MissingWrite { slot: *target },
                            ));
                        }
                    }
                }
            }
        } else {
            targets = caller_shape
                .field_descendants(argument_slot)
                .into_iter()
                .filter(|field| {
                    caller_shape.slot_convention(*field)
                        == Some(super::shape::OwnershipConvention::Reference)
                })
                .flat_map(|field| reference_targets(caller_state, field))
                .collect();
        }

        // Check indirect referents on return too. A vacancy annotation
        // applies only to the direct target of the parameter.
        if reference_mode == Some(RefMode::Exclusive) {
            for (_, base) in caller_state.iter() {
                let Some(may) = base.may() else { continue };
                let loans = super::transfer::loans_held_by(may, argument_slot);
                let access = super::transfer::exclusive_access(caller_shape, may, &loans);
                for target in access.targets.into_keys().filter(|s| !targets.contains(s)) {
                    shared_targets.insert(target);
                    ordinary_targets.insert(target);
                }
            }
        }

        parameter_pairs.push((argument_slot, parameter));
        argument_targets.push(targets.clone());
        argument_slots.push(argument_slot);
        shared_targets.extend(targets.iter().copied());
        // Prepared members retain the caller's slot numbers. Resolve their
        // subscripts in that same coordinate system, including reads of
        // stored loans. An erased family only needs translation on return.
        let last_index = targets
            .iter()
            .filter_map(|&target| caller_shape.field_children(target).last())
            .filter_map(|&last| caller_shape.element_slot_index(last))
            .map(|(_, index)| index)
            .max();
        let indexed = reference_mode.is_some() && last_index.is_some();
        let mut start = None;
        if indexed || reference_mode == Some(RefMode::Exclusive) {
            start = super::shape::common_view_offset(
                caller_state
                    .iter()
                    .filter_map(|(_, base)| base.may())
                    .map(|may| caller_shape.view_offset(argument_slot, may)),
            );
            let offset = if indexed { Some(0) } else { start };
            for target in &targets {
                target_offsets
                    .entry(*target)
                    .and_modify(|previous| {
                        if *previous != offset {
                            *previous = None;
                        }
                    })
                    .or_insert(offset);
            }
        }
        if argument.convention.is_vacant() {
            vacant_targets.extend(targets.iter().copied());
        } else {
            ordinary_targets.extend(targets.difference(&partial_views).copied());
        }
        partial_shared_views.extend(partial_views);
        let values = ValueMap::between(caller_shape, argument_slot, &callee.shape, parameter);

        // Structural argument positions establish the caller/callee group-role
        // relation. Many caller groups may fold into one callee family role and
        // one caller role may be witnessed at several callee positions, so the
        // relation is kept as a sorted set of pairs rather than a bijection.
        caller_group_relations.extend(role_relation_from_slots(
            caller_shape,
            &callee.shape,
            values
                .slots
                .iter()
                .map(|(caller, callee)| (*caller, *callee)),
        ));
        // Many-to-one fold: a caller argument may carry several prepared
        // groups while the callee formal is a single family slot. Fold the
        // caller groups that have no structural callee counterpart into the
        // parameter's own group role.
        if let Some(family) = callee.shape.group_role(parameter) {
            let mapped: BTreeSet<GroupRoleId> = caller_group_relations
                .iter()
                .map(|(caller, _)| *caller)
                .collect();
            let mut folded = Vec::new();
            for caller_slot in values.slots.keys() {
                if let Some(role) = caller_shape.group_role(*caller_slot) {
                    if !mapped.contains(&role) {
                        folded.push((role, family));
                    }
                }
            }
            caller_group_relations.extend(folded);
        }

        for key in &keys {
            let Some(base) = caller_state.get(key) else {
                continue;
            };
            let seed_slots: BTreeSet<SlotId> = std::iter::once(argument_slot).collect();
            let seed_loans: BTreeSet<LoanRoleId> = BTreeSet::new();
            let (mut component, mut roles) =
                collect_component(base, caller_shape, None, &seed_slots, &seed_loans);
            // Matrix coverage requires one domain for every possible choice
            // of a parameter. Keep scalar parameters abstract in these bodies.
            if !callee.shape.matrix_roles_map().is_empty() {
                component.must.retain_details(
                    |fact| !matches!(fact, MustFact::BoolValue(slot, _) if *slot == argument_slot),
                );
            }
            if reference_mode.is_none()
                && !prune_external_value_loans(
                    &mut component,
                    &mut roles.loans,
                    caller_shape,
                    argument_slot,
                )
            {
                return Err(CallBoundaryError::new(
                    span,
                    CallBoundaryFeature::MissingAuthority {
                        slot: argument_slot,
                    },
                ));
            }
            // Joining a task passed by value can replace a captured
            // reference. Only follow grants on the transferred handles,
            // not those of other tasks connected by a shared lender.
            if reference_mode.is_none() {
                for fact in &component.may {
                    let MayFact::Outstanding(holder, CompletionObligation::Child(..)) = *fact
                    else {
                        continue;
                    };
                    if !values.slots.contains_key(&holder) {
                        continue;
                    }
                    let grants = super::transfer::loans_held_by(&component.may, holder);
                    let writes =
                        super::transfer::exclusive_access(caller_shape, &component.may, &grants);
                    for (target, loan) in writes.targets {
                        if caller_shape.loan_mode(loan) == Some(RefMode::Exclusive) {
                            shared_targets.insert(target);
                            ordinary_targets.insert(target);
                            shared_loan_modes.insert(loan, RefMode::Exclusive);
                        }
                    }
                }
            }
            let mut entry_rename = BTreeMap::new();
            if reference_mode == Some(RefMode::Exclusive) {
                let incoming: Vec<_> = component
                    .may
                    .iter()
                    .filter_map(|fact| match fact {
                        MayFact::HeldBy(loan, holder, _) if *holder == argument_slot => Some(*loan),
                        _ => None,
                    })
                    .collect();
                if let [child] = incoming.as_slice() {
                    let mut ancestors = BTreeSet::new();
                    let mut root = *child;
                    while let Some(parent) = component.may.iter().find_map(|fact| match fact {
                        MayFact::Parent(c, p) if *c == root => Some(*p),
                        _ => None,
                    }) {
                        if parent == *child || !ancestors.insert(parent) {
                            break;
                        }
                        root = parent;
                    }
                    let overlaps_activation = component.may.iter().any(|fact| {
                        matches!(fact,
                        MayFact::HeldBy(l, h, _) if ancestors.contains(l) && callee_slots.contains(h))
                    });
                    if overlaps_activation && !callee_loans.contains(&root) {
                        // The parent holders belong to earlier activations. The
                        // callee sees the grant passed through this argument.
                        let requirements: Vec<_> = component
                            .may
                            .iter()
                            .filter_map(|fact| match fact {
                                MayFact::NeedsAddress(loan, role) if *loan == root => {
                                    Some(MayFact::needs_address(*child, *role))
                                }
                                MayFact::NeedsLifetime(loan, role) if *loan == root => {
                                    Some(MayFact::needs_lifetime(*child, *role))
                                }
                                _ => None,
                            })
                            .collect();
                        component
                            .may
                            .retain(|f| !fact_mentions_loans(f, &ancestors)
                                && !matches!(f, MayFact::NeedsAddress(loan, _) | MayFact::NeedsLifetime(loan, _) if loan == child));
                        component.may.extend(requirements);
                        // Recompute reachability after removing the parent
                        // chain. Its local holders belong to the suspended call.
                        (component, roles) = collect_component(
                            &BaseState::from_sets(component.may, component.must),
                            caller_shape,
                            None,
                            &seed_slots,
                            &seed_loans,
                        );
                        suspended_ancestors.extend(ancestors);
                        entry_rename.insert(*child, root);
                        entry_loan_aliases.insert(root, *child);
                        shared_loan_modes.insert(root, RefMode::Exclusive);
                    }
                }
            }
            for fact in component.must.details() {
                if let MustFact::BelongsTo(_, port) = fact {
                    argument_ports.insert(*port);
                }
            }
            // A reference argument transfers a referent whose group role lives
            // in the caller vocabulary. The callee may re-derive a view of it,
            // so the role is recorded for exit bookkeeping even when there is
            // no callee slot that structurally names the same group.
            if reference_mode.is_some() {
                for fact in component.must.details() {
                    if let MustFact::BelongsTo(slot, port) = fact {
                        if let Some(role) = caller_shape.group_role(*slot) {
                            reference_cover_roles
                                .entry(*port)
                                .or_default()
                                .insert(role.raw());
                        }
                    }
                }
            }
            // A moved callable can carry the same exclusive field grant
            // through a helper before the environment is opened.
            if reference_mode == Some(RefMode::Exclusive) {
                for &target in &targets {
                    retain_field_control(&mut component, base, caller_shape, target);
                }
            } else if reference_mode.is_none() {
                let grants = component
                    .may
                    .iter()
                    .filter_map(|fact| match *fact {
                        MayFact::HeldBy(loan, holder, _)
                            if values.slots.contains_key(&holder)
                                && caller_shape.loan_mode(loan) == Some(RefMode::Exclusive) =>
                        {
                            Some(loan)
                        }
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                for target in super::transfer::loan_targets(&component.may, &grants) {
                    retain_field_control(&mut component, base, caller_shape, target);
                }
            }
            // A caller binding can hold either a local or the incoming
            // reference. Follow the selected argument again after suspending
            // that binding, so the other path cannot pin a fresh local.
            if !roles.slots.is_disjoint(&callee_slots)
                && suspend_shared_holders(
                    &mut component,
                    caller_shape,
                    callee,
                    &values,
                    &mut suspended_ancestors,
                )
            {
                (component, roles) = collect_component(
                    &BaseState::from_sets(component.may, component.must),
                    caller_shape,
                    None,
                    &seed_slots,
                    &seed_loans,
                );
            }
            shared_storage.extend(roles.storage);
            shared_loans.extend(roles.loans);
            if let Some(mode) = reference_mode {
                // A connected component can reach other arguments through
                // stored references. Only the argument's own grants have
                // its mode. Preserve the modes of unrelated loans.
                for fact in &component.may {
                    if let MayFact::HeldBy(loan, holder, _) = fact {
                        if *holder == argument_slot {
                            shared_loan_modes.insert(*loan, mode);
                        } else if let Some(known) = caller_shape.loan_mode(*loan) {
                            shared_loan_modes.entry(*loan).or_insert(known);
                        }
                    }
                }
            }
            let mut renamed = values.rename(caller_shape, &callee.shape, component);
            summarize_unmapped_fields(caller_shape, base, &values.slots, &mut renamed.may);
            if !entry_rename.is_empty() {
                renamed.may = renamed
                    .may
                    .into_iter()
                    .map(|f| rename_loan(f, &entry_rename))
                    .collect();
            }
            if let Some(last) = last_index.filter(|_| reference_mode.is_some()) {
                // A recursive suffix can advance past every prepared slot.
                // Keep one unknown origin for the rest of that sequence.
                let origin = start.filter(|&i| i <= last);
                renamed.may.retain(|fact| {
                    !matches!(fact, MayFact::ViewOffset(_, holder, ..) if *holder == parameter)
                });
                for loan in super::transfer::loans_held_by(&renamed.may, parameter) {
                    renamed
                        .may
                        .insert(MayFact::ViewOffset(loan, parameter, callee.body, origin));
                }
            }
            insert_component(&mut callee_entry, key, &renamed);
        }

        // A shared reference passed from a caller binding is copied: the
        // binding survives the call. A shared reference passed from a
        // compiler temporary is consumed with the call and must not survive as
        // a phantom holder. Exclusive references and ordinary values are moved
        // out of the caller in both cases.
        let shared_binding = matches!(argument.convention.reference_mode(), Some(RefMode::Shared))
            && !caller_shape.slot_is_temporary(argument_slot);
        if !shared_binding {
            let mut remove_slots: BTreeSet<SlotId> =
                super::transfer::subtree_slots(caller_shape, argument_slot)
                    .into_iter()
                    .collect();
            if reference_mode.is_none() {
                remove_slots.extend(caller_shape.frame_storage_subtree_slots(argument_slot));
            }
            consumed_argument_slots.extend(remove_slots.iter().copied());
            if caller_shape.slot_is_temporary(argument_slot) {
                for base in caller_suspended.values_mut() {
                    if let BaseState::Reachable { must, .. } = base {
                        super::transfer::forget_temporary_fields(caller_shape, must, argument_slot);
                    }
                }
            }
            remove_roles(
                &mut caller_suspended,
                |role| matches!(role, Role::Slot(id) if remove_slots.contains(&id)),
            );
        }
    }

    let caller_group_relations: Vec<(GroupRoleId, GroupRoleId)> =
        caller_group_relations.into_iter().collect();
    // Import complete coverage for every argument package port. The mask is
    // translated into the callee's own group-role vocabulary; roles that were
    // not provided by an argument are left out because the callee has no slot
    // that names them. The caller roles actually handed over are remembered so
    // the exit mapping can replace exactly that part of the caller's mask.
    let mut imported_cover_roles: BTreeMap<DomainPortId, BTreeSet<u32>> = BTreeMap::new();
    for port in &argument_ports {
        for key in &keys {
            let Some(base) = caller_state.get(key) else {
                continue;
            };
            let Some(mask) = cover_mask_in(base, *port) else {
                continue;
            };
            let mut imported = imported_group_roles(mask, &caller_group_relations);
            if let Some(roles) = reference_cover_roles.get(port) {
                for role in roles {
                    if mask.contains(*role) {
                        imported.insert(*role);
                    }
                }
            }
            if imported.is_empty() {
                continue;
            }
            imported_cover_roles
                .entry(*port)
                .or_default()
                .extend(imported);
            let translated = translate_group_mask(mask, &caller_group_relations);
            if translated.is_empty() {
                continue;
            }
            callee_entry.insert_reachable(key.clone());
            if let Some(target) = callee_entry.get_mut(key) {
                set_cover_in(target, *port, translated);
            }
        }
    }

    // The return relation maps the callee's returned groups back onto the
    // caller destination aggregate, including returned closure environments.
    let return_group_relations = role_relation_from_slots(
        &callee.shape,
        caller_shape,
        value_pairs(
            &callee.shape,
            callee.return_slot,
            caller_shape,
            destination_slot,
        ),
    );

    let argument_storage: BTreeSet<StorageRoleId> = argument_slots
        .iter()
        .flat_map(|slot| caller_shape.footprint(*slot).iter().copied())
        .collect();
    // Components are renamed one argument at a time. Connected arguments
    // can reintroduce each other's old holders. A generator saves the entry
    // directly into its frame, so discard those holders before suspension.
    for base in callee_entry.values_mut() {
        if let BaseState::Reachable { may, must } = base {
            may.retain(|fact| {
                !matches!(fact, MayFact::HeldBy(_, holder, _) | MayFact::ViewOffset(_, holder, ..)
                    if consumed_argument_slots.contains(holder) && !callee_slots.contains(holder))
            });
            for storage in &argument_storage {
                must.remove(&MustFact::valid_storage(*storage));
            }
        }
    }

    caller_suspended.normalize();
    callee_entry.normalize();
    let keep_write: BTreeSet<SlotId> = callee
        .parameter_slots
        .iter()
        .copied()
        .enumerate()
        .filter(|(index, slot)| {
            callee.shape.slot_writable(*slot)
                || callee.shape.is_row_view_slot(*slot)
                || matches!(
                    callee.parameter_modes.get(*index),
                    Some(Some(RefMode::Exclusive))
                )
        })
        .map(|(_, slot)| slot)
        .collect();
    let parameter_slots: BTreeSet<SlotId> = callee.parameter_slots.iter().copied().collect();
    for key in callee_entry.entries().keys().cloned().collect::<Vec<_>>() {
        if let Some(BaseState::Reachable { must, .. }) = callee_entry.get_mut(&key) {
            for slot in parameter_slots.difference(&keep_write) {
                must.remove(&MustFact::can_write(*slot));
            }
        }
    }
    // Each component was renamed independently. Translate both holders
    // of a separation proof together, even if their parent views died.
    for (index, &(left, a)) in parameter_pairs.iter().enumerate() {
        for &(right, b) in &parameter_pairs[..index] {
            if left != right && exit_guarantees(caller_state, MustFact::separate(left, right)) {
                for base in callee_entry.values_mut() {
                    base.insert_must(MustFact::separate(a, b));
                }
            }
        }
    }
    // A result that can borrow an element needs the original address,
    // even for a reborrow of a field within that element.
    let projected_members = if callee.shape.independent_result {
        project_disjoint_members(
            &mut callee_entry,
            caller_shape,
            &parameter_pairs,
            &argument_targets,
        )
    } else {
        BTreeMap::new()
    };
    callee_entry.normalize();
    Ok((
        callee_entry,
        caller_suspended,
        CallMapping {
            entry_loan_aliases,
            suspended_ancestors,
            parameter_pairs,
            argument_targets,
            shared_storage,
            shared_loans,
            shared_loan_modes,
            argument_slots,
            consumed_argument_slots,
            callee_return_slot: callee.return_slot,
            caller_destination_slot: destination_slot,
            callee_local_roles: callee_slots,
            callee_local_storage: callee_storage,
            callee_local_loans: callee_loans,
            callee_local_allocations: callee_allocations,
            shared_targets,
            projected_members,
            target_offsets,
            shared_slices,
            partial_shared_views,
            vacant_targets,
            ordinary_targets,
            return_group_relations,
            imported_cover_roles,
        },
    ))
}

// Only the loan's own facts end with the loan. A Depends edge describes
// the holder's dependencies and is handled when that holder is removed.
fn fact_mentions_loans(fact: &MayFact, loans: &BTreeSet<LoanRoleId>) -> bool {
    !matches!(fact, MayFact::Depends(..))
        && may_roles(fact).any(|role| matches!(role, Role::Loan(id) if loans.contains(&id)))
}

/// Enter a callable call. The first argument is the hidden exclusive reference
/// to the callable value; the remaining arguments are ordinary explicit
/// parameters of the dispatched closure body.
#[allow(clippy::too_many_arguments)]
pub fn enter_callable_call_with_suspended(
    caller_state: &AbstractState,
    caller_shape: &ContextShape,
    callee: &PreparedBodyShape,
    body: &TypedBody,
    point: ProgramPoint,
    callable_place: PlaceId,
    arguments: &[CallArgument],
    type_args: &[TypeId],
) -> Result<(AbstractState, AbstractState, CallMapping, SlotId), CallBoundaryError> {
    let environment = callable_environment(
        caller_state,
        caller_shape,
        body,
        point,
        callable_place,
        arguments,
    )?;
    enter_selected_callable(
        caller_state,
        caller_shape,
        callee,
        body,
        point,
        environment,
        None,
        arguments,
        type_args,
    )
}

#[derive(Clone, Copy)]
pub(super) struct CallableEnvironment {
    holder: SlotId,
    pub(super) target: SlotId,
}

/// Both dispatch and environment transfer must use the callable behind
/// the hidden borrow. A reference holder can have a different slot.
pub(super) fn callable_environment(
    caller_state: &AbstractState,
    caller_shape: &ContextShape,
    body: &TypedBody,
    point: ProgramPoint,
    callable_place: PlaceId,
    arguments: &[CallArgument],
) -> Result<CallableEnvironment, CallBoundaryError> {
    let span = span_at(body, point);
    let environment = arguments
        .first()
        .filter(|arg| arg.convention == ArgumentConvention::CallableEnvironment)
        .ok_or_else(|| {
            CallBoundaryError::new(span, CallBoundaryFeature::UnsupportedCallableEnvironment)
        })?;
    let environment_local = match environment.operand {
        Operand::Local(local) => local,
        Operand::Constant(constant) => {
            return Err(CallBoundaryError::new(
                span,
                CallBoundaryFeature::UnsupportedConstant {
                    constant,
                    convention: environment.convention,
                },
            ))
        }
    };
    let environment_slot = caller_shape
        .direct_local_slot(environment_local)
        .ok_or_else(|| {
            CallBoundaryError::new(
                span,
                CallBoundaryFeature::UnknownLocal {
                    local: environment_local,
                },
            )
        })?;
    let targets = reference_targets(caller_state, environment_slot);
    let target = match targets.len() {
        0 => body
            .place(callable_place)
            .and_then(|place| caller_shape.slot_for_place(callable_place, place))
            .ok_or_else(|| {
                CallBoundaryError::new(
                    span,
                    CallBoundaryFeature::UnknownPlace {
                        place: callable_place,
                    },
                )
            })?,
        1 => *targets.first().unwrap(),
        _ => {
            return Err(CallBoundaryError::new(
                span,
                CallBoundaryFeature::AmbiguousCallableTarget,
            ))
        }
    };
    Ok(CallableEnvironment {
        holder: environment_slot,
        target,
    })
}

/// An index can borrow the whole array while the dispatched closure lives
/// in one of its element fields. Validate the grant before narrowing it.
#[allow(clippy::too_many_arguments)]
pub(super) fn enter_selected_callable(
    caller_state: &AbstractState,
    caller_shape: &ContextShape,
    callee: &PreparedBodyShape,
    body: &TypedBody,
    point: ProgramPoint,
    environment: CallableEnvironment,
    selected: Option<SlotId>,
    arguments: &[CallArgument],
    type_args: &[TypeId],
) -> Result<(AbstractState, AbstractState, CallMapping, SlotId), CallBoundaryError> {
    let span = span_at(body, point);
    if arguments.is_empty() || arguments.len() != callee.parameter_slots.len() + 1 {
        return Err(CallBoundaryError::new(
            span,
            CallBoundaryFeature::ArityMismatch {
                expected: callee.parameter_slots.len() + 1,
                found: arguments.len(),
            },
        ));
    }
    if selected.is_some_and(|slot| !caller_shape.is_in_storage_subtree(slot, environment.target)) {
        return Err(CallBoundaryError::new(
            span,
            CallBoundaryFeature::AmbiguousCallableTarget,
        ));
    }
    enter_environment_call(
        caller_state,
        caller_shape,
        callee,
        body,
        point,
        selected.unwrap_or(environment.target),
        Some(environment.holder),
        &arguments[1..],
        type_args,
    )
}

/// An exclusive grant can name a field without importing its enclosing owner.
fn retain_field_control(
    component: &mut Component,
    base: &BaseState,
    shape: &ContextShape,
    target: SlotId,
) {
    if component.must.contains(&MustFact::field_full(target))
        && base
            .must()
            .is_some_and(|must| super::transfer::slot_owns(shape, must, target))
    {
        component.must.insert(MustFact::controls_package(target));
    }
}

/// A spawned worker owns its callable. An ordinary indirect call borrows it.
#[allow(clippy::too_many_arguments)]
pub(super) fn enter_environment_call(
    caller_state: &AbstractState,
    caller_shape: &ContextShape,
    callee: &PreparedBodyShape,
    body: &TypedBody,
    point: ProgramPoint,
    callable_slot: SlotId,
    environment_holder: Option<SlotId>,
    arguments: &[CallArgument],
    type_args: &[TypeId],
) -> Result<(AbstractState, AbstractState, CallMapping, SlotId), CallBoundaryError> {
    let span = span_at(body, point);
    let callee_environment = callee.shape.env_parameter().ok_or_else(|| {
        CallBoundaryError::new(span, CallBoundaryFeature::UnsupportedCallableEnvironment)
    })?;

    // Only the hidden environment loan and its ancestors authorize this
    // call. Calling through &mut f must not conflict with its own parent.
    for (_, base) in caller_state.iter() {
        let BaseState::Reachable { may, must } = base else {
            continue;
        };
        let mut grants = environment_holder
            .map(|holder| super::transfer::loans_held_by(may, holder))
            .unwrap_or_default();
        super::transfer::include_parent_loans(may, &mut grants);
        for fact in may {
            let MayFact::Targets(loan, target) = *fact else {
                continue;
            };
            if !grants.contains(&loan)
                && may.contains(&MayFact::live_loan(loan))
                && !environment_holder
                    .is_some_and(|h| super::transfer::separate_from(may, must, h, loan))
                && (caller_shape.is_in_storage_subtree(callable_slot, target)
                    || caller_shape.is_in_storage_subtree(target, callable_slot))
            {
                return Err(CallBoundaryError::new(
                    span,
                    CallBoundaryFeature::BorrowedCallable { loan },
                ));
            }
        }
    }

    let (mut callee_entry, mut caller_suspended, mut mapping) = enter_call_with_suspended(
        caller_state,
        caller_shape,
        callee,
        body,
        point,
        arguments,
        type_args,
    )?;

    // The hidden environment argument is an exclusive reference. Its loan is
    // consumed by the call and must end when the callee returns. The reference
    // holder itself is a compiler temporary and does not survive.
    let environment_loans: BTreeSet<LoanRoleId> = caller_state
        .iter()
        .filter_map(|(_, base)| base.may())
        .flat_map(|may| may.iter())
        .filter_map(|fact| match fact {
            MayFact::HeldBy(loan, holder, _) if Some(*holder) == environment_holder => Some(*loan),
            _ => None,
        })
        .collect();
    mapping
        .shared_loans
        .extend(environment_loans.iter().copied());
    if let Some(holder) = environment_holder {
        remove_roles(
            &mut caller_suspended,
            |role| matches!(role, Role::Slot(id) if id == holder),
        );
    }

    let caller_fields = caller_shape.env_field_slots(callable_slot);
    let callee_fields = callee.shape.env_field_slots(callee_environment);
    let loan_free_capture = |slot| {
        callee_fields.contains(&slot)
            && callee
                .shape
                .field_value_type(slot)
                .is_some_and(|ty| callee.shape.independent_type(ty))
    };
    let values = ValueMap::between(
        caller_shape,
        callable_slot,
        &callee.shape,
        callee_environment,
    );
    let represented = values.slots.values().copied().collect::<BTreeSet<_>>();

    let keys: Vec<_> = caller_state.iter().map(|(key, _)| key.clone()).collect();
    for key in &keys {
        callee_entry.insert_reachable(key.clone());
        if let Some(base) = callee_entry.get_mut(key) {
            for fact in [
                MustFact::full(callee_environment),
                MustFact::owns(callee_environment),
                MustFact::can_read(callee_environment),
                MustFact::can_write(callee_environment),
            ] {
                base.insert_must(fact);
            }
        }
        let Some(base) = caller_state.get(key) else {
            continue;
        };
        let seed_slots: BTreeSet<SlotId> = std::iter::once(callable_slot).collect();
        let owns_environment = environment_holder.is_none();
        let (mut component, _) = collect_boundary(
            base,
            caller_shape,
            None,
            &seed_slots,
            &BTreeSet::new(),
            owns_environment,
        );
        if owns_environment {
            mapping.import_captures(caller_shape, &component.may);
        } else {
            // A closure can replace fields through a captured reference.
            // Only follow grants held in the environment. The connected
            // component can also include unrelated callers of the same target.
            let captures = component
                .may
                .iter()
                .filter_map(|fact| match *fact {
                    MayFact::HeldBy(loan, holder, _)
                        if values.slots.contains_key(&holder)
                            && caller_shape.loan_mode(loan) == Some(RefMode::Exclusive) =>
                    {
                        Some(loan)
                    }
                    _ => None,
                })
                .collect();
            let writes = super::transfer::exclusive_access(caller_shape, &component.may, &captures);
            for (target, loan) in writes.targets {
                retain_field_control(&mut component, base, caller_shape, target);
                mapping.shared_targets.insert(target);
                mapping.shared_loans.insert(loan);
                mapping.shared_loan_modes.insert(loan, RefMode::Exclusive);
            }
        }
        // The hidden environment reference loan is consumed by the call. It is
        // not part of the capture package passed to the closure body; leaving
        // it in the callee entry would make the exit think the callee retained
        // the loan and keep the callable borrowed forever.
        // The environment borrow can be a reborrow through a reference
        // to the callable. Its ancestors stay suspended in the caller.
        let mut grants = environment_loans.clone();
        super::transfer::include_parent_loans(&component.may, &mut grants);
        component
            .may
            .retain(|fact| !fact_mentions_loans(fact, &grants));
        let mut renamed = values.rename(caller_shape, &callee.shape, component);
        // Erased callbacks share capture positions. A selected body can
        // store a Box<i64> where another stores &i64. Moving the box cannot
        // move the other callback's loan. Keep all other holders intact.
        renamed.may.retain(|fact| match *fact {
            MayFact::HeldBy(_, slot, _)
            | MayFact::ViewOffset(_, slot, ..)
            | MayFact::CapturedField(slot, _, CapturedResource::Loan(_)) => {
                !loan_free_capture(slot)
            }
            _ => true,
        });
        insert_component(&mut callee_entry, key, &renamed);
        // A callable's capture fields are initialized by construction. The
        // package collection above may keep the caller observation as a field
        // fact, so seed the corresponding callee capture fields directly when
        // the caller proves them present. A genuinely vacant capture has no
        // such fact and remains unavailable to the callee.
        if let Some(BaseState::Reachable {
            may: caller_may,
            must: caller_must,
        }) = caller_state.get(key)
        {
            for (caller_field, callee_field) in caller_fields
                .iter()
                .copied()
                .zip(callee_fields.iter().copied())
            {
                if !super::transfer::capture_ready(caller_may, caller_must, caller_field) {
                    continue;
                }
                if let Some(BaseState::Reachable { must, .. }) = callee_entry.get_mut(key) {
                    // A join with an empty callback array can retain readiness
                    // without a live storage role. Dispatch selects a real
                    // closure. Only this initialized capture now has a cell.
                    for role in callee.shape.footprint(callee_field) {
                        must.insert(MustFact::valid_storage(*role));
                    }
                    must.insert(MustFact::full(callee_field));
                    must.insert(MustFact::owns(callee_field));
                    must.insert(MustFact::can_read(callee_field));
                    // The hidden exclusive argument grants access to each present capture.
                    must.insert(MustFact::can_write(callee_field));
                    super::transfer::expose_capture_fields(
                        &callee.shape,
                        callee_field,
                        &represented,
                        must,
                    );
                }
            }
        }
    }
    callee_entry.normalize();
    caller_suspended.normalize();
    Ok((callee_entry, caller_suspended, mapping, callable_slot))
}

/// Match an entire value across a call. Captures are positional children
/// outside the structural field tree and can themselves contain closures.
pub(super) fn value_pairs(
    source: &ContextShape,
    source_root: SlotId,
    destination: &ContextShape,
    destination_root: SlotId,
) -> Vec<(SlotId, SlotId)> {
    let mut result = field_pairs_between(source, source_root, destination, destination_root);
    let mut index = 0;
    while let Some(&(left, right)) = result.get(index) {
        for (&a, &b) in source
            .env_field_slots(left)
            .iter()
            .zip(destination.env_field_slots(right))
        {
            collect_field_pairs_between(source, a, destination, b, &mut result);
        }
        index += 1;
    }
    result
}

/// A call can erase prepared array indices. Retain the public restrictions
/// of each unmapped subtree on its nearest mapped ancestor.
fn summarize_unmapped_fields(
    shape: &ContextShape,
    base: &BaseState,
    mapping: &BTreeMap<SlotId, SlotId>,
    output: &mut MaySet,
) {
    let BaseState::Reachable { may, must } = base else {
        return;
    };
    for (&source, &target) in mapping {
        for &field in shape.field_children(source) {
            if !mapping.contains_key(&field) {
                super::thread::summary(shape, may, must, field).introduce(target, output);
            }
        }
    }
}

/// Match the structural field slots below two aggregate roots, which may come
/// from different prepared shapes.
fn field_pairs_between(
    source_shape: &ContextShape,
    source_root: SlotId,
    destination_shape: &ContextShape,
    destination_root: SlotId,
) -> Vec<(SlotId, SlotId)> {
    let mut result = Vec::new();
    collect_field_pairs_between(
        source_shape,
        source_root,
        destination_shape,
        destination_root,
        &mut result,
    );
    result
}

/// Match enum, callable and frame observations using the same field and capture layout as the
/// values that contain them. Observation positions belong to one context.
pub(super) fn observation_pairs(
    source: &ContextShape,
    destination: &ContextShape,
    roots: impl IntoIterator<Item = (SlotId, SlotId)>,
) -> Vec<(usize, usize)> {
    let mut pairs = Vec::new();
    for (left, right) in roots {
        for (left, right) in value_pairs(source, left, destination, right) {
            if let (Some(a), Some(b)) = (
                source.callable_position(left),
                destination.callable_position(right),
            ) {
                pairs.push((a, b));
            } else if let (Some(a), Some(b)) =
                (source.frame_value(left), destination.frame_value(right))
            {
                if a.body == b.body {
                    pairs.push((a.position, b.position));
                }
            } else if let (Some(a), Some(b)) = (
                source.variant_position_for_slot(left),
                destination.variant_position_for_slot(right),
            ) {
                let labels = source.variant_labels(a);
                if labels
                    .iter()
                    .any(|l| matches!(l, super::partitions::ObservationLabel::Tag(_)))
                    && labels == destination.variant_labels(b)
                {
                    pairs.push((a, b));
                }
            }
        }
    }
    pairs
}

fn collect_field_pairs_between(
    source_shape: &ContextShape,
    source: SlotId,
    destination_shape: &ContextShape,
    destination: SlotId,
    result: &mut Vec<(SlotId, SlotId)>,
) {
    result.push((source, destination));
    for child in source_shape.field_children(source) {
        if source_shape.is_element_slot(*child)
            && destination_shape.element_summaries(destination).is_some()
        {
            result.extend(source_shape.element_summary_pairs(
                *child,
                destination_shape,
                destination,
            ));
            continue;
        }
        let Some(steps) = source_shape.relative_field_steps(source, *child) else {
            continue;
        };
        let mut destination_child = destination;
        let mut found = true;
        for step in steps {
            match destination_shape.field_child(destination_child, step) {
                Some(child) => destination_child = child,
                None => {
                    found = false;
                    break;
                }
            }
        }
        if found {
            collect_field_pairs_between(
                source_shape,
                *child,
                destination_shape,
                destination_child,
                result,
            );
        }
    }
}

/// Apply a callable callee exit and map its environment fields back onto the
/// caller's callable value.
pub fn apply_callable_exit(
    callee_exit: &AbstractState,
    callee: &PreparedBodyShape,
    mapping: &CallMapping,
    caller_suspended: &AbstractState,
    caller_shape: &ContextShape,
    caller_callable_slot: SlotId,
    label: ExitLabel,
) -> AbstractState {
    apply_return(
        callee_exit,
        callee.into(),
        mapping,
        caller_suspended,
        caller_shape,
        Some(caller_callable_slot),
        label,
    )
}

/// Only the body identity and its active layout survive the call. The
/// parameter mapping already describes the particular activation.
#[derive(Clone, Copy)]
pub(super) struct Callee<'a> {
    pub body: crate::ids::BodyId,
    pub shape: &'a ContextShape,
}

impl<'a> From<&'a PreparedBodyShape> for Callee<'a> {
    fn from(body: &'a PreparedBodyShape) -> Self {
        Self {
            body: body.body,
            shape: &body.shape,
        }
    }
}

pub(super) fn apply_return(
    callee_exit: &AbstractState,
    callee: Callee<'_>,
    mapping: &CallMapping,
    caller_suspended: &AbstractState,
    caller_shape: &ContextShape,
    callable: Option<SlotId>,
    label: ExitLabel,
) -> AbstractState {
    let mut result = return_value(
        callee_exit,
        callee,
        mapping,
        caller_suspended,
        caller_shape,
        label,
    );
    let Some(caller_callable_slot) = callable else {
        return result;
    };
    let Some(callee_environment) = callee.shape.env_parameter() else {
        return result;
    };
    let mut fields = ValueMap::between(
        callee.shape,
        callee_environment,
        caller_shape,
        caller_callable_slot,
    );
    // The caller retains the callable itself. Only its captures are replaced.
    fields.slots.remove(&callee_environment);
    if fields.slots.is_empty() {
        return result;
    }
    // Replace all mapped captures, including nested ones. A different
    // implementation may own other fields in the caller's wider layout.
    let replaced = Roles::for_slots(caller_shape, fields.slots.values().copied());

    // Captured frames own their suspended locals. These use generator-body
    // roles in both contexts, so their slot and storage identities are stable.
    let frame_locals: BTreeSet<_> = fields
        .slots
        .keys()
        .flat_map(|slot| callee.shape.frame_child_slots(*slot).iter().copied())
        .collect();
    for slot in &frame_locals {
        fields.slots.insert(*slot, *slot);
        for storage in callee.shape.footprint(*slot) {
            fields.storage.insert(*storage, *storage);
            if let Some(allocation) = callee.shape.storage_allocation(*storage) {
                fields.allocations.insert(allocation, allocation);
            }
        }
    }
    // A full field can now hold a different reference. Install its exit
    // holders instead of restoring the old ones based on fullness alone.
    remove_roles(&mut result, |role| replaced.contains(role));

    for (key, base) in callee_exit.iter() {
        let Some(may) = base.may() else {
            continue;
        };
        let Some(must) = base.must() else {
            continue;
        };
        result.insert_reachable(key.clone());
        let Some(target) = result.get_mut(key) else {
            continue;
        };
        // A consumed capture leaves the enclosing record incomplete.
        // Keep this possibility through joins with non-consuming calls.
        for slot in callee.shape.env_field_slots(callee_environment) {
            if !must.contains(&MustFact::full(*slot))
                && !must.contains(&MustFact::field_full(*slot))
            {
                if let Some(&capture) = fields.slots.get(slot) {
                    target.insert_may(MayFact::initialization(capture, InitAlternative::Vacant));
                }
            }
        }
        let capture_loans = may
            .iter()
            .filter_map(|fact| match fact {
                MayFact::HeldBy(loan, holder, _) if fields.slots.contains_key(holder) => {
                    Some(*loan)
                }
                _ => None,
            })
            .collect();
        for fact in may {
            if may_roles(fact).any(|role| fields.maps(role)) {
                target.insert_may(fields.rename_may(callee.shape, *fact));
            } else if !matches!(fact, MayFact::HeldBy(..))
                && fact_mentions_loans(fact, &capture_loans)
            {
                // Targets and loan requirements may refer to external storage.
                // Unmapped holders are local to the callee or already in the caller.
                target.insert_may(*fact);
            }
        }
        for fact in must.iter() {
            if must_roles(&fact).any(|role| fields.maps(role)) {
                target.insert_must(fields.rename_must(fact));
            }
        }
    }
    for (key, exit) in callee_exit.iter() {
        let Some(before) = caller_suspended.get(key).and_then(BaseState::may) else {
            continue;
        };
        let Some(after) = exit.may() else { continue };
        let Some(BaseState::Reachable { may, must }) = result.get_mut(key) else {
            continue;
        };
        // Replacing the capture fields removed the holder. The loan can end
        // only when the callee ended it and no remaining caller holder or
        // child needs it. Its external target then regains access.
        let ended: BTreeSet<_> = before.iter().filter_map(|fact| match fact {
            MayFact::HeldBy(loan, holder, _) if replaced.slots.contains(holder)
                && !after.contains(&MayFact::live_loan(*loan))
                && !may.iter().any(|f| matches!(f, MayFact::HeldBy(l, _, _) | MayFact::Parent(_, l) if l == loan)) => Some(*loan),
            _ => None,
        }).collect();
        if !ended.is_empty() {
            let targets = before
                .iter()
                .filter_map(|fact| match fact {
                    MayFact::Targets(loan, target) if ended.contains(loan) => Some(*target),
                    _ => None,
                })
                .collect();
            may.retain(|fact| !fact_mentions_loans(fact, &ended));
            super::transfer::restore_after_ending_loans(caller_shape, may, must, &targets);
        }
    }
    result.normalize();
    result
}

/// Whether a loan has a holder that survives the callee return.
///
/// Holders in `removed` are callee locals that do not flow into the result and
/// are destroyed by the return boundary. A loan with only such holders ends at
/// the call even though the callee summary still contains its parameter local.
fn loan_retained_outside(base: &BaseState, loan: LoanRoleId, removed: &BTreeSet<SlotId>) -> bool {
    let BaseState::Reachable { may, .. } = base else {
        return false;
    };
    may.iter().any(|fact| {
        matches!(fact, MayFact::HeldBy(candidate, holder, _) if *candidate == loan && !removed.contains(holder))
    })
}

fn state_holds_loan(
    state: &AbstractState,
    loan: LoanRoleId,
    excluded_holders: &BTreeSet<SlotId>,
) -> bool {
    state
        .iter()
        .any(|(_, base)| loan_retained_outside(base, loan, excluded_holders))
}

/// Apply a callee exit to one suspended caller.
///
/// The pre-call destination component is replaced, not unioned. Incoming loans
/// that the callee ended restore target access when no other live loan targets
/// the same slot. Loans reachable from the callee result are retained; other
/// callee-local roles are removed. Callee `Bad` status is intentionally not
/// handled here; the caller propagates status independently.
fn preserved_domain_component(
    caller_shape: &ContextShape,
    caller_suspended: &AbstractState,
    targets: &BTreeSet<SlotId>,
) -> Component {
    let mut component = Component::default();
    for (_, base) in caller_suspended.iter() {
        let BaseState::Reachable { may, must } = base else {
            continue;
        };
        // Domain views and suspended frames keep grants outside their
        // structural fields. Ordinary writable references can be replaced.
        let views = targets
            .iter()
            .copied()
            .filter(|&slot| {
                caller_shape.is_generator_frame_slot(slot)
                    || must
                        .details()
                        .iter()
                        .any(|f| matches!(f, MustFact::BelongsTo(s, _) if *s == slot))
            })
            .collect::<BTreeSet<_>>();
        let mut loans = BTreeSet::new();
        for fact in may {
            if let MayFact::HeldBy(loan, holder, _) = fact {
                if views.contains(holder) {
                    let targets_elsewhere = may.iter().any(|target| {
                        matches!(target, MayFact::Targets(candidate, slot) if candidate == loan && !targets.contains(slot))
                    });
                    if targets_elsewhere {
                        loans.insert(*loan);
                    }
                }
            }
        }
        for fact in may {
            let include = match fact {
                MayFact::LiveLoan(loan)
                | MayFact::Targets(loan, _)
                | MayFact::NeedsAddress(loan, _)
                | MayFact::NeedsLifetime(loan, _) => loans.contains(loan),
                MayFact::Parent(child, parent) => loans.contains(child) || loans.contains(parent),
                MayFact::HeldBy(loan, holder, _) => loans.contains(loan) || views.contains(holder),
                _ => false,
            };
            if include {
                component.may.insert(*fact);
            }
        }
        let target_ports: BTreeSet<DomainPortId> = must
            .details()
            .iter()
            .filter_map(|fact| match fact {
                MustFact::BelongsTo(slot, port) if targets.contains(slot) => Some(*port),
                _ => None,
            })
            .collect();
        for fact in must.details() {
            let include = match fact {
                MustFact::BelongsTo(slot, _) if targets.contains(slot) => true,
                MustFact::SameSource(left, right) => {
                    targets.contains(left) || targets.contains(right)
                }
                MustFact::Separate(left, right) => {
                    targets.contains(left) || targets.contains(right)
                }
                MustFact::Covers(port, _) => target_ports.contains(port),
                _ => false,
            };
            if include {
                component.must.insert(*fact);
            }
        }
    }
    component
}

/// Record the lender and storage requirements of each returned reborrow.
/// A field keeps its own target as well as the lender's access constraint.
/// An array projection can require a new target in caller coordinates.
fn returned_lender_targets(
    callee_exit: &AbstractState,
    callee: Callee<'_>,
    mapping: &CallMapping,
    caller_shape: &ContextShape,
) -> BTreeMap<
    LoanRoleId,
    (
        LoanRoleId,
        SlotId,
        BTreeSet<StorageRoleId>,
        BTreeSet<AllocationRoleId>,
    ),
> {
    if mapping.shared_loans.is_empty() {
        return BTreeMap::new();
    }
    let return_slots: BTreeSet<_> =
        super::transfer::subtree_slots(callee.shape, mapping.callee_return_slot)
            .into_iter()
            .collect();
    let mut retargeted = BTreeMap::new();
    for (_, base) in callee_exit.iter() {
        let BaseState::Reachable { may, .. } = base else {
            continue;
        };
        // A forwarded grant already has its caller's target. Widening it to
        // an ancestor would also change every copy still held by the caller.
        // Only a new result loan can inherit the argument's target here.
        let returned_loans: BTreeSet<LoanRoleId> = may
            .iter()
            .filter_map(|fact| match fact {
                MayFact::HeldBy(loan, holder, _)
                    if return_slots.contains(holder) && !mapping.shared_loans.contains(loan) =>
                {
                    Some(*loan)
                }
                _ => None,
            })
            .collect();
        let returned_targets: BTreeSet<(LoanRoleId, SlotId)> = may
            .iter()
            .filter_map(|fact| match fact {
                MayFact::Targets(loan, target) if returned_loans.contains(loan) => {
                    Some((*loan, *target))
                }
                _ => None,
            })
            .collect();
        for lender in &mapping.shared_loans {
            let lender_targets: Vec<SlotId> = may
                .iter()
                .filter_map(|fact| match fact {
                    MayFact::Targets(loan, target) if loan == lender => Some(*target),
                    _ => None,
                })
                .collect();
            for (returned, returned_target) in &returned_targets {
                // A forwarded frame can keep the original loan while its
                // yielded child is still held by the caller. Their targets
                // coincide, but reversing that existing parent edge would
                // make them suspend each other.
                if super::transfer::loan_descends_from(may, *lender, *returned) {
                    continue;
                }
                let Some(lender_target) = lender_targets.iter().copied().find(|lender_target| {
                    caller_shape.is_in_storage_subtree(*returned_target, *lender_target)
                }) else {
                    continue;
                };
                let storage: BTreeSet<StorageRoleId> = may
                    .iter()
                    .filter_map(|fact| match fact {
                        MayFact::NeedsAddress(loan, storage) if loan == lender => Some(*storage),
                        _ => None,
                    })
                    .collect();
                let allocations: BTreeSet<AllocationRoleId> = may
                    .iter()
                    .filter_map(|fact| match fact {
                        MayFact::NeedsLifetime(loan, allocation) if loan == lender => {
                            Some(*allocation)
                        }
                        _ => None,
                    })
                    .collect();
                let target = if caller_shape.is_owned_array_slot(lender_target) {
                    // Keep an element already resolved by an inner call. A
                    // reborrow of that member can cross several return edges.
                    caller_shape
                        .element_slot_index(*returned_target)
                        .filter(|(owner, _)| *owner == lender_target)
                        .map(|(_, index)| index)
                        .or_else(|| {
                            super::transfer::delegated_array_index(
                                caller_shape,
                                may,
                                *returned,
                                lender_target,
                            )
                        })
                        .and_then(|index| caller_shape.element_child(lender_target, index))
                        .unwrap_or(lender_target)
                } else {
                    lender_target
                };
                let grant = retargeted
                    .entry(*returned)
                    .or_insert_with(|| (*lender, target, storage.clone(), allocations.clone()));
                // A reused callee role can select different members on
                // different paths. Only a unanimous selection is precise.
                if grant.1 != target && caller_shape.is_owned_array_slot(lender_target) {
                    grant.1 = lender_target;
                }
            }
        }
    }
    retargeted
}

/// Forward a shared reborrow on the caller's original grant. This works
/// for references nested in the result as well as for a single reference.
/// A distinct caller must not inherit the previous caller's borrow site.
pub(super) fn forward_shared_returns(shape: &ContextShape, may: &mut MaySet, result: SlotId) {
    let mut aliases = BTreeMap::new();
    let target = |loan| {
        let mut targets = may.iter().filter_map(|fact| match *fact {
            MayFact::Targets(l, slot) if l == loan => Some(slot),
            _ => None,
        });
        let first = targets.next()?;
        targets.next().is_none().then_some(first)
    };
    for fact in may.iter() {
        let MayFact::Parent(child, parent) = *fact else {
            continue;
        };
        // Only local shared reborrows can reuse an incoming grant.
        // A shifted slice must keep its origin for later index checks.
        // Literal bytes cannot have vacancies. Reuse their permanent
        // grant so another call at this site cannot pin an unrelated array.
        if shape.loan_origin(child).is_none()
            || shape.loan_origin(parent).is_some()
            || shape.loan_mode(child) != Some(RefMode::Shared)
            || shape.loan_mode(parent) != Some(RefMode::Shared)
            || shape.array_borrow(child).and_then(|b| b.index).is_some()
            || (!shape.is_literal_loan(parent)
                && !matches!(
                    shape.view_starts.get(&child),
                    None | Some(ViewStart::Absolute(0) | ViewStart::Relative(0))
                ))
            || may.contains(&MayFact::SuspendsExclusive(child))
            || may.contains(&MayFact::SuspendsExclusive(parent))
            || may
                .iter()
                .any(|f| matches!(f, MayFact::Parent(c, p) if *c == child && *p != parent))
        {
            continue;
        }
        let (Some(field), Some(owner)) = (target(child), target(parent)) else {
            continue;
        };
        if shape.is_in_storage_subtree(field, owner)
            && may.iter().any(|f| {
                matches!(f, MayFact::HeldBy(l, slot, _)
                if *l == child && shape.is_in_storage_subtree(*slot, result))
            })
        {
            aliases.insert(child, parent);
        }
    }
    if !aliases.is_empty() {
        // Keep the original lender as the single target of the grant.
        *may = may
            .iter()
            .filter(|f| {
                !matches!(f, MayFact::Parent(child, _) | MayFact::Targets(child, _) | MayFact::ViewOffset(child, ..)
                if aliases.contains_key(child))
            })
            .map(|f| rename_loan(*f, &aliases))
            .collect();
    }
}

pub fn apply_exit(
    callee_exit: &AbstractState,
    callee: &PreparedBodyShape,
    mapping: &CallMapping,
    caller_suspended: &AbstractState,
    caller_shape: &ContextShape,
) -> AbstractState {
    apply_exit_labeled(
        callee_exit,
        callee,
        mapping,
        caller_suspended,
        caller_shape,
        ExitLabel::Ordinary,
    )
}

/// Apply one labelled callee exit to a suspended caller.
///
/// On `Err`, only the targets that came from explicit `vacant` arguments may
/// adopt the callee-reported vacancy. Targets also reached by an ordinary
/// reference keep their ordinary `Full` requirement. Other independently
/// existing caller obligations are left in place.
pub fn apply_exit_labeled(
    callee_exit: &AbstractState,
    callee: &PreparedBodyShape,
    mapping: &CallMapping,
    caller_suspended: &AbstractState,
    caller_shape: &ContextShape,
    label: ExitLabel,
) -> AbstractState {
    return_value(
        callee_exit,
        callee.into(),
        mapping,
        caller_suspended,
        caller_shape,
        label,
    )
}

fn return_value(
    callee_exit: &AbstractState,
    callee: Callee<'_>,
    mapping: &CallMapping,
    caller_suspended: &AbstractState,
    caller_shape: &ContextShape,
    label: ExitLabel,
) -> AbstractState {
    let mut result = caller_suspended.clone();
    for (key, _) in caller_suspended.iter() {
        if let Some(BaseState::Reachable { may, must }) = result.get_mut(key) {
            // A loan imported with an aggregate can reach past the immediate
            // parameter target (for example through a stored &mut bool).
            let targets = may
                .iter()
                .filter_map(|fact| match fact {
                    MayFact::Targets(loan, target) if mapping.shared_loans.contains(loan) => {
                        Some(*target)
                    }
                    _ => None,
                })
                .collect::<BTreeSet<_>>();
            must.retain_details(|fact| {
                !matches!(fact, MustFact::BoolValue(slot, _)
                if mapping.shared_targets.contains(slot) || targets.contains(slot))
            });
        }
    }
    let translated;
    let needs_translation =
        !mapping.entry_loan_aliases.is_empty() || !mapping.projected_members.is_empty();
    let callee_exit = if !needs_translation {
        callee_exit
    } else {
        let restore = |fact| {
            let fact = rename_loan(fact, &mapping.entry_loan_aliases);
            if let MayFact::Targets(loan, member) = fact {
                if let Some(&(_, root)) = mapping.projected_members.get(&member) {
                    return MayFact::targets(loan, root);
                }
            }
            fact
        };
        let projected = Roles::for_slots(
            caller_shape,
            mapping
                .projected_members
                .keys()
                .flat_map(|&slot| caller_shape.value_slots(slot)),
        );
        let mut state = AbstractState::new();
        for (key, base) in callee_exit.iter() {
            let base = match base {
                BaseState::Reachable { may, must } => BaseState::from_sets(
                    may.iter()
                        .filter(|f| !projected_array_summary(caller_shape, &projected, must, f))
                        .copied()
                        .map(restore)
                        .collect(),
                    must.iter()
                        .filter(|f| !must_roles(f).any(|role| projected.contains(role)))
                        .collect(),
                ),
                BaseState::Unreachable => BaseState::Unreachable,
            };
            state.insert(key.clone(), base);
        }
        translated = state;
        &translated
    };
    let preserved_domain =
        preserved_domain_component(caller_shape, caller_suspended, &mapping.shared_targets);
    // An incoming loan ends at the call only when the callee no longer retains
    // it *and* the caller has no surviving holder of its own. A shared
    // reference is copied into the argument temporary, so dropping the callee's
    // parameter copy must not end the caller's original loan.
    // A callee parameter holder is destroyed when the call returns. Only a
    // holder that survives in the return subtree (or that already lives
    // outside the callee's local storage) keeps an incoming loan alive. Without
    // this distinction an ordinary `fn f(a: &mut T, b: &mut U)` helper leaves
    // its argument loans on the caller's dead temporary slots and poisons every
    // later borrow of the targets.
    let callee_preserved: BTreeSet<SlotId> =
        super::transfer::subtree_slots(callee.shape, mapping.callee_return_slot)
            .into_iter()
            .collect();
    let mut callee_removed: BTreeSet<SlotId> = mapping
        .callee_local_roles
        .difference(&callee_preserved)
        .copied()
        .collect();
    // The caller's argument temporaries are consumed by the call. Their
    // holder facts may be echoed in the callee summary under the original
    // caller slot identity; they must not count as surviving retention.
    callee_removed.extend(mapping.argument_slots.iter().copied());
    callee_removed.extend(&mapping.consumed_argument_slots);
    // A call can replace any holder in the referent. Include the capture
    // slots and member summaries of arrays whose indices were erased.
    let target_slots: BTreeSet<_> = mapping
        .shared_targets
        .iter()
        .flat_map(|&target| super::transfer::subtree_slots(caller_shape, target))
        .collect();
    let returned_lender_targets =
        returned_lender_targets(callee_exit, callee, mapping, caller_shape);
    let ended: BTreeSet<LoanRoleId> = mapping
        .shared_loans
        .iter()
        .copied()
        .filter(|loan| {
            !callee_exit
                .iter()
                .any(|(_, base)| loan_retained_outside(base, *loan, &callee_removed))
                && !state_holds_loan(
                    caller_suspended,
                    *loan,
                    // A generator's internal loan is shared by every frame
                    // of its body. A field holder of that role is replaced
                    // by the frame transition, not by an ordinary store.
                    if caller_shape.is_generator_internal_loan(*loan) {
                        &mapping.shared_targets
                    } else {
                        &target_slots
                    },
                )
        })
        .collect();
    let retained_loans: BTreeSet<LoanRoleId> =
        mapping.shared_loans.difference(&ended).copied().collect();
    let mut returned_targets: BTreeSet<SlotId> = BTreeSet::new();
    for (_, base) in result.iter().chain(callee_exit.iter()) {
        let BaseState::Reachable { may, must } = base else {
            continue;
        };
        // A callee can replace a handle that holds no loans. Transfer
        // the slot even if only the old handle had a known origin.
        for fact in must.details() {
            if let MustFact::SharedOrigin(slot, _) = fact {
                if target_slots.contains(slot) && !callee_removed.contains(slot) {
                    returned_targets.insert(*slot);
                }
            }
        }
        for fact in may {
            if let MayFact::Targets(loan, target) = fact {
                if retained_loans.contains(loan) {
                    returned_targets.insert(*target);
                }
            }
        }
    }

    // An Err can leave a vacant argument partially initialized even when
    // its loan ends. Return the whole subtree so the callee's field facts
    // replace the caller's pre-call state.
    let vacancy_targets = match label {
        ExitLabel::Err => mapping
            .vacant_targets
            .difference(&mapping.ordinary_targets)
            .copied()
            .collect::<Vec<_>>(),
        _ => Vec::new(),
    };
    returned_targets.extend(&vacancy_targets);

    let mut ended_parents: BTreeMap<LoanRoleId, BTreeSet<LoanRoleId>> = BTreeMap::new();
    let mut ended_targets: BTreeMap<LoanRoleId, BTreeSet<SlotId>> = BTreeMap::new();
    let mut released = BTreeSet::new();
    for (_, base) in result.iter() {
        let BaseState::Reachable { may, .. } = base else {
            continue;
        };
        for fact in may {
            match *fact {
                MayFact::Parent(child, parent) if ended.contains(&child) => {
                    ended_parents.entry(child).or_default().insert(parent);
                }
                MayFact::Targets(loan, target) if ended.contains(&loan) => {
                    ended_targets.entry(loan).or_default().insert(target);
                }
                // A returned field loan can also suspend its enclosing
                // owner. Release that access without replacing its fields.
                MayFact::Suspends(loan, owner) if ended.contains(&loan) => {
                    released.insert(owner);
                }
                // Moving a resource out can leave an empty variant. Import
                // its former holder to remove the stale obligation or loan.
                // Ending a loan already removes every holder of that loan.
                MayFact::HeldBy(loan, ..) if ended.contains(&loan) => {}
                MayFact::HeldBy(_, holder, _) | MayFact::Outstanding(holder, _)
                    if target_slots.contains(&holder) && !callee_removed.contains(&holder) =>
                {
                    returned_targets.insert(holder);
                }
                _ => {}
            }
        }
    }

    let mut merged: BTreeMap<crate::analysis::partitions::PartitionKey, Component> =
        BTreeMap::new();
    let mut boundary_slots = BTreeSet::new();
    let mut boundary_storage = BTreeSet::new();
    let mut boundary_allocations = BTreeSet::new();

    for (key, base) in callee_exit.iter() {
        let mut seed_slots: BTreeSet<SlotId> =
            std::iter::once(mapping.callee_return_slot).collect();
        seed_slots.extend(&returned_targets);
        // The write grant ends at this call, but the stored value escapes.
        // Include a callable's implementation even when it holds no loans.
        let mut stored_loans = BTreeSet::new();
        for fact in base.may().into_iter().flatten() {
            let holder = match *fact {
                MayFact::HeldBy(_, holder, _)
                | MayFact::Outstanding(holder, _)
                | MayFact::CapturedField(holder, ..)
                | MayFact::Depends(holder, _)
                | MayFact::Implementation(holder, _) => holder,
                _ => continue,
            };
            if target_slots.contains(&holder) && !callee_removed.contains(&holder) {
                seed_slots.insert(holder);
                if let MayFact::HeldBy(loan, _, _) = *fact {
                    stored_loans.insert(loan);
                }
            }
        }
        // Completion can release every loan of a borrowed frame. Its updated
        // state must still replace the caller's pre-call suspension.
        seed_slots.extend(mapping.borrowed_frames(caller_shape));
        let (component, roles) = collect_component(
            base,
            callee.shape,
            Some(caller_shape),
            &seed_slots,
            &retained_loans,
        );
        let return_seed: BTreeSet<SlotId> = std::iter::once(mapping.callee_return_slot).collect();
        let (_, returned) = collect_component(
            base,
            callee.shape,
            Some(caller_shape),
            &return_seed,
            &BTreeSet::new(),
        );
        let mut return_loans = returned.loans;
        return_loans.extend(stored_loans);
        let values = ValueMap::between(
            callee.shape,
            mapping.callee_return_slot,
            caller_shape,
            mapping.caller_destination_slot,
        );
        let mut renamed = values.rename(callee.shape, caller_shape, component);
        summarize_unmapped_fields(callee.shape, base, &values.slots, &mut renamed.may);
        let mut preserve = Roles::for_slots(
            caller_shape,
            super::transfer::subtree_slots(caller_shape, mapping.caller_destination_slot)
                .into_iter()
                .chain(mapping.shared_targets.iter().copied()),
        );
        // A returned view keeps its domain allocation alive across the call.
        // The allocation role belongs to the creation site in the callee.
        for roles in callee.shape.matrix_roles_map().values() {
            if roles
                .domain_loans
                .iter()
                .chain(&roles.element_loans)
                .any(|loan| return_loans.contains(loan))
            {
                preserve.allocations.insert(roles.allocation);
            }
        }
        let mut filtered =
            filter_component(renamed, mapping, &return_loans, &ended_parents, &preserve);
        translate_view_coordinates(&mut filtered, mapping, callee.body, caller_shape);
        boundary_slots.extend(
            roles
                .slots
                .iter()
                .copied()
                .filter(|slot| !mapping.callee_local_roles.contains(slot)),
        );
        boundary_storage.extend(
            roles
                .storage
                .iter()
                .copied()
                .filter(|role| !mapping.callee_local_storage.contains(role)),
        );
        boundary_allocations.extend(
            roles
                .allocations
                .iter()
                .copied()
                .filter(|role| !mapping.callee_local_allocations.contains(role)),
        );
        merged.insert(key.clone(), filtered);
    }

    // Only slots that the call actually replaces are removed from the
    // suspended caller: the destination subtree and the shared reference
    // targets. A callee summary can mention unrelated caller bindings that
    // were imported merely because they hold a loan into the returned frame;
    // removing those bindings would lose their independent presence facts.
    let mut remove_slots: BTreeSet<SlotId> = boundary_slots
        .intersection(&target_slots)
        .copied()
        .collect();
    remove_slots.extend(caller_shape.value_slots(mapping.caller_destination_slot));
    // An immutable pool is never replaced by a call. Independent literals
    // outside the argument graph still point to the same storage.
    if let Some((slot, storage, allocation)) = caller_shape.literal_pool {
        remove_slots.remove(&slot);
        boundary_storage.remove(&storage);
        boundary_allocations.remove(&allocation);
    }
    // A shared input can connect unrelated holders to the returned value.
    // Their storage and address requirements still belong to the caller.
    let replaced = Roles::for_slots(caller_shape, remove_slots);
    // Retained incoming loans keep the caller's surviving holder facts. Only
    // ended loans are removed below; replacing them wholesale here would drop
    // a caller binding that was passed by shared-reference copy.
    remove_roles(&mut result, |role| match role {
        Role::Slot(id) => replaced.slots.contains(&id),
        Role::Storage(id) => replaced.storage.contains(&id) && boundary_storage.contains(&id),
        Role::Allocation(id) => {
            replaced.allocations.contains(&id) && boundary_allocations.contains(&id)
        }
        Role::Loan(id) => ended.contains(&id),
    });

    for (key, component) in merged {
        insert_component(&mut result, &key, &component);
    }
    // The callee summary can still mention an incoming loan under a caller
    // temporary holder after the callee-local roles are filtered. An ended
    // loan must not be re-imported by that merge.
    remove_roles(
        &mut result,
        |role| matches!(role, Role::Loan(id) if ended.contains(&id)),
    );
    let keys: Vec<_> = result.iter().map(|(key, _)| key.clone()).collect();
    for key in keys {
        insert_component(&mut result, &key, &preserved_domain);
        if let (Some(original), Some(after)) = (
            caller_suspended.get(&key).and_then(BaseState::may),
            result.get_mut(&key),
        ) {
            // A surviving holder keeps its original loan even if the
            // callee reused that borrow site or released another handle.
            // Exclude holders whose value the call replaced.
            let retained_grants: BTreeSet<_> = after
                .may()
                .into_iter()
                .flatten()
                .filter_map(|fact| {
                    let MayFact::HeldBy(loan, holder, _) = *fact else {
                        return None;
                    };
                    // A sibling split loan can share the replaced lender
                    // without having entered the child at all.
                    ((retained_loans.contains(&loan)
                        && (mapping.callee_local_loans.contains(&loan)
                            || caller_shape.thread_contract(holder).is_shared_handle())
                        || super::transfer::is_split_at_output_loan(caller_shape, loan))
                        && !replaced.slots.contains(&holder)
                        && original.contains(fact))
                    .then_some(loan)
                })
                .collect();
            for fact in original {
                if loan_extent(fact).is_some_and(|loan| retained_grants.contains(&loan)) {
                    after.insert_may(*fact);
                }
                if fact_mentions_loans(fact, &mapping.suspended_ancestors)
                    && !matches!(fact, MayFact::Parent(child, _) if ended.contains(child))
                {
                    after.insert_may(*fact);
                }
            }
        }
    }

    for (loan, targets) in ended_targets {
        let mode = caller_shape
            .loan_mode(loan)
            .or_else(|| callee.shape.loan_mode(loan))
            .or_else(|| {
                (caller_shape.is_matrix_element_loan(loan)
                    || callee.shape.is_matrix_element_loan(loan))
                .then_some(RefMode::Exclusive)
            });
        for target in targets {
            if matches!(mode, Some(RefMode::Exclusive)) {
                let clobbers_children =
                    mapping
                        .parameter_pairs
                        .iter()
                        .enumerate()
                        .any(|(index, (argument, _))| {
                            callee
                                .shape
                                .parameter_clears_children()
                                .get(index)
                                .copied()
                                .unwrap_or(false)
                                && (*argument == target
                                    || mapping.shared_targets.contains(&target)
                                    || reference_targets(caller_suspended, *argument)
                                        .contains(&target))
                        });
                transport_exclusive_target_fields(
                    callee_exit,
                    callee,
                    mapping,
                    &mut result,
                    caller_shape,
                    target,
                    clobbers_children,
                );
            }
            released.insert(target);
        }
    }
    // A temporary reference consumed by the callee releases the same
    // permissions as a local drop, including those of full nested fields.
    for base in result.values_mut() {
        if let BaseState::Reachable { may, must } = base {
            super::transfer::restore_after_ending_loans(caller_shape, may, must, &released);
        }
    }

    for target in vacancy_targets {
        for base in result.values_mut() {
            let BaseState::Reachable { may, must } = base else {
                continue;
            };
            // The loan ended, but a missing value grants no direct access.
            if must.contains(&MustFact::vacant(target))
                || must.contains(&MustFact::field_vacant(target))
            {
                must.remove(&MustFact::can_read(target));
                must.remove(&MustFact::can_write(target));
            }
            // The enclosing aggregate lies outside the returned subtree.
            if caller_shape.is_field_slot(target)
                && !super::transfer::field_aggregate_full(caller_shape, must, target)
            {
                super::transfer::mark_ancestors_partial(caller_shape, may, must, target);
            }
        }
    }

    // Transport coverage back through the same relation. Only the roles that
    // still belong to the returned component are exported: a callee may hold
    // additional live groups, but they are callee-local and must not reappear
    // in the caller. The caller's surviving mask loses exactly the roles the
    // callee took over and gains the translated returned roles, so a group the
    // caller never passed keeps blocking recombination.
    let mut return_relation = mapping.return_group_relations.clone();
    let returned_callee_roles: BTreeSet<_> = callee_preserved
        .iter()
        .filter_map(|slot| callee.shape.group_role(*slot))
        .collect();
    // Family fold on the return side: several callee groups may correspond to
    // one caller destination role.
    if let Some(destination_role) = caller_shape.group_role(mapping.caller_destination_slot) {
        let mapped: BTreeSet<GroupRoleId> =
            return_relation.iter().map(|(callee, _)| *callee).collect();
        let mut folded = Vec::new();
        for role in &returned_callee_roles {
            if !mapped.contains(role) {
                folded.push((*role, destination_role));
            }
        }
        return_relation.extend(folded);
    }
    let mut returned_callee_mask = GroupMask::empty();
    for role in &returned_callee_roles {
        if let Ok(next) = returned_callee_mask.with(role.raw()) {
            returned_callee_mask = next;
        }
    }
    let mut returned_covers: BTreeMap<DomainPortId, (GroupMask, bool)> = BTreeMap::new();
    for (_, base) in callee_exit.iter() {
        let BaseState::Reachable { must, .. } = base else {
            continue;
        };
        for fact in must.details() {
            let MustFact::Covers(port, mask) = *fact else {
                continue;
            };
            let filtered = mask.intersect(returned_callee_mask);
            if filtered.is_empty() {
                continue;
            }
            // Any covered role the callee did not return keeps a live group
            // that the caller cannot name. The caller's original coverage
            // requirement is then preserved so a recombination of only the
            // returned groups stays rejected, matching the intra-body rule for
            // a released-but-unexhausted group.
            let leftover = mask.intersect(returned_callee_mask) != mask;
            let translated = translate_group_mask(filtered, &return_relation);
            returned_covers
                .entry(port)
                .and_modify(|(existing, any_leftover)| {
                    *existing = existing.union(translated);
                    *any_leftover |= leftover;
                })
                .or_insert((translated, leftover));
        }
    }
    if !returned_covers.is_empty() {
        let keys: Vec<_> = result.iter().map(|(key, _)| key.clone()).collect();
        for (port, (translated, leftover)) in returned_covers {
            let imported = mapping
                .imported_cover_roles
                .get(&port)
                .cloned()
                .unwrap_or_default();
            for key in &keys {
                if let Some(base) = result.get_mut(key) {
                    let mut next = cover_mask_in(base, port).unwrap_or_default();
                    if !leftover {
                        for role in &imported {
                            next.remove(*role);
                        }
                    }
                    next = next.union(translated);
                    set_cover_in(base, port, next);
                }
            }
        }
    }

    // A consumed argument temporary may be echoed in the callee summary under
    // its original caller-slot identity. That echo must not resurrect a
    // holder that the call already destroyed; otherwise a shared reference
    // copied into two temporaries would keep its loan alive after both
    // temporaries ended, blocking the lender after the surviving binding was
    // dropped.
    if !mapping.consumed_argument_slots.is_empty() {
        let keys: Vec<_> = result.iter().map(|(key, _)| key.clone()).collect();
        for key in keys {
            if let Some(BaseState::Reachable { may, .. }) = result.get_mut(&key) {
                may.retain(|fact| {
                    !matches!(fact, MayFact::HeldBy(_, holder, _)
                        if mapping.consumed_argument_slots.contains(holder))
                });
            }
        }
    }
    // A returned reborrow of a record field keeps its precise referent.
    // Use the enclosing argument only to block conflicting accesses. For
    // example, get(&mut row).items must still resolve relative to the
    // record returned by get while direct access to row stays suspended.
    if !returned_lender_targets.is_empty() {
        let keys: Vec<_> = result.iter().map(|(key, _)| key.clone()).collect();
        for key in keys {
            if let Some(BaseState::Reachable { may, .. }) = result.get_mut(&key) {
                for (child, (lender, target, storage, allocations)) in &returned_lender_targets {
                    let old_targets: Vec<SlotId> = may
                        .iter()
                        .filter_map(|fact| match fact {
                            MayFact::Targets(loan, slot) if loan == child => Some(*slot),
                            _ => None,
                        })
                        .collect();
                    if caller_shape.loan_mode(*lender) == Some(RefMode::Exclusive)
                        && callee.shape.loan_mode(*child) == Some(RefMode::Exclusive)
                        && !caller_shape.is_owned_array_slot(*target)
                        && old_targets
                            .iter()
                            .any(|s| caller_shape.relative_field_steps(*target, *s).is_some())
                    {
                        may.insert(MayFact::Suspends(*child, *target));
                    } else {
                        for slot in old_targets {
                            may.remove(&MayFact::targets(*child, slot));
                        }
                        may.insert(MayFact::targets(*child, *target));
                    }
                    for before in caller_suspended.iter().filter_map(|(_, state)| state.may()) {
                        may.extend(super::transfer::inherited_suspensions(
                            caller_shape,
                            before,
                            *lender,
                            *child,
                        ));
                    }
                    for storage in storage {
                        may.insert(MayFact::needs_address(*child, *storage));
                    }
                    for allocation in allocations {
                        may.insert(MayFact::needs_lifetime(*child, *allocation));
                    }
                    if ended.contains(lender) {
                        may.remove(&MayFact::parent(*child, *lender));
                    }
                    // The callee can return an element reborrow through a
                    // slice. An existing chain already suspends that slice.
                    // Adding it as a second parent would hide which grant
                    // can delegate disjoint fields of the selected element.
                    for parent in surviving_loan_ancestors(*lender, &ended_parents) {
                        if !ended.contains(&parent)
                            && !super::transfer::unique_grants(may, *child).any(|id| id == parent)
                        {
                            may.insert(MayFact::parent(*child, parent));
                        }
                    }
                }
            }
        }
    }
    result.normalize();
    result
}

/// A callee's element facts cannot describe the caller's absolute positions
/// when the view begins at a nonzero or unknown offset.
fn shifted_children(
    offsets: &BTreeMap<SlotId, Option<u64>>,
    caller_shape: &ContextShape,
) -> BTreeSet<SlotId> {
    let mut view_children: BTreeSet<SlotId> = BTreeSet::new();
    for (root, offset) in offsets {
        if *offset == Some(0) {
            continue;
        }
        view_children.extend(
            caller_shape
                .element_slots()
                .iter()
                .filter_map(|((base, _), child)| (*base == *root).then_some(*child)),
        );
    }
    view_children
}

/// A subscript in the callee uses the start of its view as zero. For
/// nested arrays, shift the outer position and keep the inner subscript.
/// If the caller has no slot for the selected row, mark that row incomplete.
fn caller_member(
    shape: &ContextShape,
    offsets: &BTreeMap<SlotId, Option<u64>>,
    family: SlotId,
    key: FamilyMemberKey,
) -> (SlotId, FamilyMemberKey) {
    let key = key.outside_body();
    if let Some(&offset) = offsets.get(&family) {
        return (family, key.shifted(offset));
    }
    let mut member = family;
    while let Some(parent) = shape.field_parent(member) {
        if let (Some(&offset), Some((_, index))) =
            (offsets.get(&parent), shape.element_slot_index(member))
        {
            let outer = FamilyMemberKey::Constant(index).shifted(offset);
            if let FamilyMemberKey::Constant(index) = outer {
                let row = shape.element_child(parent, index);
                let nested = row.and_then(|slot| {
                    if member == family {
                        return Some(slot);
                    }
                    let path = shape.relative_field_steps(member, family)?;
                    shape.field_slot_relative(slot, &path)
                });
                if let Some(slot) = nested {
                    return (slot, key);
                }
            }
            return (parent, outer);
        }
        member = parent;
    }
    (family, key)
}

/// A new reborrow can outlive its callee. Translate its snapshot once,
/// just like a vacancy in the same sequence. A shared role can name an
/// earlier result as well as the returned descriptor. Translate only the
/// descriptor in the callee's coordinates. Recursive origins stay unknown.
fn translate_view_coordinates(
    component: &mut Component,
    mapping: &CallMapping,
    callee: crate::ids::BodyId,
    caller_shape: &ContextShape,
) {
    let offsets = &mapping.target_offsets;
    if offsets.is_empty() {
        return;
    }
    let view_children = shifted_children(offsets, caller_shape);
    let shifted: MaySet = component
        .may
        .iter()
        .copied()
        .filter(|fact| {
            !matches!(fact,
                MayFact::FieldInitialization(slot, _) if view_children.contains(slot))
        })
        .map(|fact| match fact {
            MayFact::ViewOffset(loan, holder, scope, start)
                if scope == callee
                    && (!mapping.shared_loans.contains(&loan)
                        || holder == mapping.caller_destination_slot) =>
            {
                let Some(caller) = caller_shape.view_scope else {
                    return fact;
                };
                let targets = super::transfer::loan_targets(&component.may, &[loan]);
                let origin = targets
                    .first()
                    .filter(|_| {
                        caller != callee
                            && (!caller_shape.view_starts.contains_key(&loan)
                                || holder == mapping.caller_destination_slot)
                            && targets.len() == 1
                    })
                    .and_then(|target| offsets.get(target))
                    .copied()
                    .flatten();
                let adjusted = origin
                    .zip(start)
                    .and_then(|(base, lower)| base.checked_add(lower));
                MayFact::ViewOffset(loan, holder, caller, adjusted)
            }
            MayFact::FamilyMemberMoved(slot, key) => {
                let (slot, key) = caller_member(caller_shape, offsets, slot, key);
                MayFact::family_member_moved(slot, key)
            }
            other => other,
        })
        .collect();
    component.may = shifted;
    component.must.retain(|fact| match fact {
        MustFact::FieldFull(slot) | MustFact::FieldVacant(slot) => !view_children.contains(slot),
        _ => true,
    });
}

/// Check a shared view of a partial array in every partition. A length
/// query reads only the descriptor and needs no element range.
fn partial_view_ranges(
    shape: &ContextShape,
    state: &AbstractState,
    holder: SlotId,
    target: SlotId,
    length_only: bool,
) -> Option<BTreeMap<LoanRoleId, (u64, u64)>> {
    let mut ranges = BTreeMap::new();
    for (_, base) in state.iter() {
        let BaseState::Reachable { may, must } = base else {
            continue;
        };
        if length_only {
            if !super::transfer::sequence_metadata_readable(shape, may, must, target, Some(holder))
            {
                return None;
            }
            continue;
        }
        let mut covered = false;
        for fact in may {
            let MayFact::HeldBy(loan, slot, _) = fact else {
                continue;
            };
            if *slot != holder || !may.contains(&MayFact::targets(*loan, target)) {
                continue;
            }
            let range = shape.shared_slice_range(*loan, target)?;
            if !super::transfer::range_excludes_holes(shape, must, may, target, range.0, range.1) {
                return None;
            }
            ranges.insert(*loan, range);
            covered = true;
        }
        if !covered {
            return None;
        }
    }
    Some(ranges)
}

/// A callee can reset or extend a caller's array. The next insertion is
/// precise only when every returning partition agrees on its position.
fn transport_append_position(
    exit: &AbstractState,
    result: &mut AbstractState,
    shape: &ContextShape,
    target: SlotId,
) {
    if !shape.is_owned_array_slot(target) {
        return;
    }
    let mut exits = exit.iter().filter_map(|(_, base)| base.must());
    let position = exits
        .next()
        .and_then(|must| super::transfer::append_position(must, target))
        .filter(|&i| exits.all(|must| super::transfer::append_position(must, target) == Some(i)));
    for base in result.values_mut() {
        if let BaseState::Reachable { must, .. } = base {
            super::transfer::forget_append_position(must, target);
            super::transfer::remember_position(shape, must, target, position);
        }
    }
}

/// Replace caller child/element facts with the callee's post-call subtree
/// state for one exclusive reference target.
///
/// A reference target is a shared slot identity across the boundary: the
/// callee's `Targets` facts name the same caller slot, not a renamed callee
/// parameter. Its declared descendants therefore also keep their caller slot
/// identities. The callee entry seeds those descendants as full, so anything
/// no longer definitely full after the call was moved out or destroyed by the
/// callee (including a length-changing intrinsic). Such descendants are
/// possibly vacant. A missing guarantee does not prove a definite vacancy.
fn transport_exclusive_target_fields(
    callee_exit: &AbstractState,
    callee: Callee<'_>,
    mapping: &CallMapping,
    result: &mut AbstractState,
    caller_shape: &ContextShape,
    caller_root: SlotId,
    clobbers_children: bool,
) {
    transport_append_position(callee_exit, result, caller_shape, caller_root);
    // Only the elements of a growable array can disappear after clear.
    // A missing payload fact in a sibling enum can simply mean a unit
    // variant. Treating it as a moved field would invalidate the record.
    let mut caller_slots = BTreeSet::new();
    let mut resized = BTreeSet::new();
    let mut stack = vec![(caller_root, false)];
    while let Some((slot, element)) = stack.pop() {
        if !caller_slots.insert(slot) {
            continue;
        }
        if element {
            resized.insert(slot);
        }
        let affected = element || (clobbers_children && caller_shape.is_owned_array_slot(slot));
        stack.extend(
            caller_shape
                .field_children(slot)
                .iter()
                .map(|&child| (child, affected)),
        );
    }

    // Map the caller target subtree onto the callee parameter subtree through
    // the same structural relation used on entry. The callee's facts are in
    // its own slot vocabulary; comparing caller slot ids directly would never
    // see a moved nested child.
    let mut caller_to_callee: BTreeMap<SlotId, SlotId> = BTreeMap::new();
    for (index, (argument, parameter)) in mapping.parameter_pairs.iter().enumerate() {
        let targets = mapping.argument_targets.get(index);
        let names_root = targets.is_some_and(|targets| targets.contains(&caller_root))
            || *argument == caller_root;
        if !names_root {
            continue;
        }
        let pairs = field_pairs_between(caller_shape, caller_root, callee.shape, *parameter);
        for (caller_field, callee_field) in pairs {
            caller_to_callee.entry(caller_field).or_insert(callee_field);
        }
    }

    // A family move or a possible vacancy can change a descendant. Facts in
    // a callee exit may mention either
    // that mapped callee slot or a caller target slot that crossed the boundary
    // as part of the referent component; both vocabulary domains are
    // authoritative here.
    let mut caller_changed: BTreeSet<SlotId> = BTreeSet::new();
    for (_, base) in callee_exit.iter() {
        let BaseState::Reachable {
            may: callee_may, ..
        } = base
        else {
            continue;
        };
        for fact in callee_may {
            let changed = match *fact {
                MayFact::FamilyMemberMoved(slot, _)
                | MayFact::CursorMemberMoved(slot, _)
                | MayFact::FieldInitialization(slot, InitAlternative::Vacant) => slot,
                _ => continue,
            };
            if caller_slots.contains(&changed) {
                caller_changed.insert(changed);
            }
            for (caller, callee_slot) in &caller_to_callee {
                if *callee_slot == changed {
                    caller_changed.insert(*caller);
                }
            }
        }
    }
    let subtree_changed = |root: SlotId| {
        caller_changed.iter().any(|slot| {
            *slot == root
                || caller_shape.field_parent(*slot) == Some(root)
                || caller_shape.field_base(*slot) == Some(root)
        })
    };
    // A second helper can fill a prepared position left vacant by clear.
    // A definite vacancy can likewise replace an initialized caller field.
    // Require an explicit guarantee before changing either fact.
    let changed_presence = || {
        caller_slots.iter().any(|&slot| {
            [MustFact::field_full(slot), MustFact::field_vacant(slot)]
                .into_iter()
                .any(|fact| exit_guarantees(callee_exit, fact) && !exit_guarantees(result, fact))
        })
    };
    if resized.is_empty() && caller_changed.is_empty() && !changed_presence() {
        return;
    }

    let mut full: BTreeSet<SlotId> = BTreeSet::new();
    let mut vacant: BTreeSet<SlotId> = BTreeSet::new();
    let mut may: MaySet = MaySet::new();
    let mut moved_children: BTreeSet<SlotId> = BTreeSet::new();
    let mut unknown_children: BTreeSet<SlotId> = BTreeSet::new();
    let view_children = shifted_children(&mapping.target_offsets, caller_shape);
    for slot in &caller_slots {
        let positional = view_children.contains(slot);
        let mapped = caller_to_callee.get(slot).copied();
        // An unmapped child must not silently inherit a stale caller fact.
        // Preserve it only when the nearest mapped ancestor is unchanged: the
        // callee still guarantees that whole field full and recorded no
        // family-level mutation below it. Otherwise the child is
        // conservatively treated as not provably present.
        if !positional && mapped.is_none() {
            if *slot == caller_root {
                continue;
            }
            // Reference parameters can move on to another call. The original
            // referent, not the consumed parameter binding, then carries the
            // child's presence guarantee.
            let known_parent = std::iter::successors(caller_shape.field_parent(*slot), |&parent| {
                caller_shape.field_parent(parent)
            })
            .find(|&parent| {
                caller_to_callee.contains_key(&parent)
                    || exit_guarantees(callee_exit, MustFact::field_full(parent))
            });
            let preserved = known_parent.is_some_and(|parent| {
                let mapped = caller_to_callee.get(&parent).copied().unwrap_or(parent);
                !subtree_changed(parent)
                    && [parent, mapped].into_iter().any(|id| {
                        exit_guarantees(callee_exit, MustFact::field_full(id))
                            || exit_guarantees(callee_exit, MustFact::full(id))
                    })
            });
            if !preserved {
                unknown_children.insert(*slot);
            }
            // The caller slot itself may still carry direct field facts from
            // the boundary component even without a structural callee slot.
        }

        let mut fact_keys: BTreeSet<SlotId> = BTreeSet::new();
        if let Some(callee_slot) = mapped {
            fact_keys.insert(callee_slot);
        }
        fact_keys.insert(*slot);
        if !positional
            && fact_keys
                .iter()
                .any(|key| exit_guarantees(callee_exit, MustFact::field_full(*key)))
        {
            full.insert(*slot);
        } else if !positional
            && fact_keys
                .iter()
                .any(|key| exit_guarantees(callee_exit, MustFact::field_vacant(*key)))
        {
            vacant.insert(*slot);
        }
        for (_, base) in callee_exit.iter() {
            let BaseState::Reachable {
                may: callee_may, ..
            } = base
            else {
                continue;
            };
            for fact in callee_may {
                let key = match fact {
                    MayFact::FieldInitialization(candidate, _)
                    | MayFact::FamilyMemberMoved(candidate, _)
                    | MayFact::CursorMemberMoved(candidate, _)
                        if fact_keys.contains(candidate) =>
                    {
                        *candidate
                    }
                    _ => continue,
                };
                match *fact {
                    MayFact::FieldInitialization(_, alternative) if !positional => {
                        may.insert(MayFact::field_initialization(*slot, alternative));
                        if alternative == InitAlternative::Vacant && !full.contains(slot) {
                            moved_children.insert(*slot);
                        }
                    }
                    MayFact::FamilyMemberMoved(_, key) => {
                        let (family, shifted) =
                            caller_member(caller_shape, &mapping.target_offsets, *slot, key);
                        may.insert(MayFact::family_member_moved(family, shifted));
                        match shifted {
                            FamilyMemberKey::Constant(index) => {
                                if let Some(child) = caller_shape.element_child(family, index) {
                                    moved_children.insert(child);
                                }
                            }
                            FamilyMemberKey::Dynamic(_)
                            | FamilyMemberKey::Borrowed(..)
                            | FamilyMemberKey::Relative(..)
                            | FamilyMemberKey::Unknown => {
                                moved_children.extend(
                                    caller_shape.element_slots().iter().filter_map(
                                        |((base, _), child)| (*base == family).then_some(*child),
                                    ),
                                );
                            }
                        }
                    }
                    MayFact::CursorMemberMoved(_, cursor) => {
                        may.insert(MayFact::cursor_member_moved(*slot, cursor));
                        moved_children.extend(
                            caller_shape
                                .element_slots()
                                .iter()
                                .filter_map(|((base, _), child)| {
                                    (*base == *slot).then_some(*child)
                                }),
                        );
                    }
                    _ => {}
                }
                let _ = key;
            }
        }
    }
    // A read-only or field-only helper may leave no per-child facts because
    // the referent is not a callee local. In that case the caller's subtree is
    // unchanged. A length-changing clear needs the conservative vacancy pass
    // even without per-child facts.
    if resized.is_empty()
        && full.is_empty()
        && vacant.is_empty()
        && may.is_empty()
        && unknown_children.is_empty()
    {
        return;
    }
    let mut replaced: BTreeSet<SlotId> = full
        .iter()
        .chain(vacant.iter())
        .chain(moved_children.iter())
        .chain(unknown_children.iter())
        .copied()
        .collect();
    replaced.extend(resized);
    if replaced.is_empty() && may.is_empty() {
        return;
    }
    for base in result.values_mut() {
        let BaseState::Reachable {
            may: alternatives,
            must,
        } = base
        else {
            continue;
        };
        alternatives.retain(|fact| match fact {
            MayFact::FieldInitialization(slot, _)
            | MayFact::FamilyMemberMoved(slot, _)
            | MayFact::CursorMemberMoved(slot, _) => {
                *slot != caller_root && !replaced.contains(slot)
            }
            _ => true,
        });
        // Preserve initialized siblings before invalidating the whole
        // value. A moved family member need not name a unique vacant cell.
        for &slot in &moved_children {
            super::transfer::mark_ancestors_partial(caller_shape, alternatives, must, slot);
        }
        for &slot in &replaced {
            must.remove(&MustFact::field_full(slot));
            must.remove(&MustFact::field_vacant(slot));
            must.remove(&MustFact::can_read(slot));
            must.remove(&MustFact::can_write(slot));
            if super::transfer::absent_member(caller_shape, must, slot) {
                continue;
            }
            if full.contains(&slot) && !moved_children.contains(&slot) {
                must.insert(MustFact::field_full(slot));
                must.insert(MustFact::can_read(slot));
            } else if vacant.contains(&slot) {
                must.insert(MustFact::field_vacant(slot));
            } else if !moved_children.contains(&slot) {
                // The cell can be absent after a resize or live on some
                // paths. Neither case proves that a vacant cell exists.
                alternatives.insert(MayFact::field_initialization(slot, InitAlternative::Vacant));
                alternatives.insert(MayFact::field_initialization(slot, InitAlternative::Full));
            }
        }
        alternatives.extend(&may);
        base.normalize();
    }
}

pub(super) fn fields_have_known_presence(
    base: &BaseState,
    caller_shape: &ContextShape,
    target: SlotId,
) -> bool {
    let Some(must) = base.must() else {
        return false;
    };
    let fields = caller_shape.field_descendants(target);
    !must.contains(&MustFact::vacant(target))
        && fields
            .iter()
            .any(|field| must.contains(&MustFact::field_full(*field)))
        && fields.iter().all(|field| {
            must.contains(&MustFact::field_full(*field))
                || must.contains(&MustFact::field_vacant(*field))
        })
}

/// Whether every reachable partition in an exit state guarantees `fact`.
fn exit_guarantees(state: &AbstractState, fact: MustFact) -> bool {
    let mut reachable = false;
    for (_, base) in state.iter() {
        let BaseState::Reachable { must, .. } = base else {
            continue;
        };
        reachable = true;
        if !must.contains(&fact) {
            return false;
        }
    }
    reachable
}
