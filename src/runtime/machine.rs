//! The concrete MIR interpreter.
//!
//! Execution uses an explicit activation vector. No source call or cleanup is
//! implemented with recursive host calls. The interpreter consumes typed MIR
//! directly. The driver can skip independent ownership checks after static
//! analysis. Execution budgets and language-level failures always apply.

mod destruction;
#[cfg(unix)]
mod foreign;
mod services;
mod tasks;
pub use services::HostServices;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use std::time::Instant;
pub use tasks::TaskState;
use tasks::Tasks;

use crate::ids::{
    ActivationId, AllocationId, BlockId, BodyId, CellId, DomainInstanceId, DomainOriginId,
    FrameStateId, GroupInstanceId, IdCounter, IntrinsicId, LoanInstanceId, LoanOriginId, LocalId,
    PlaceId, ProgramPoint, ScopeId, Span, TypeId,
};
use crate::mir::{
    AggregateKind, ArgumentConvention, BinaryOp, CallTarget, CleanupReason, CleanupSet, Constant,
    ConstantId, Operation, OperationKind, Place, Projection, Terminator, TerminatorKind, TypedBody,
    UnaryOp,
};
use crate::types::prelude::IntrinsicKind;
use crate::types::{IntType, RefMode, TypeInterner, TypeKind, TypeSubstitution};

use super::domains::DomainStore;
use super::error::{
    AbortReason, AbortReasonKind, ExecutionLimit, ExecutionLimits, ExecutionOutcome, ResourceError,
    ResourceErrorKind, RuntimeError, RuntimeErrorKind, UnsupportedFeature,
};
use super::loans::{
    ConcreteFootprint, Controller, LoanOutput, LoanStore, LoanTarget, PermissionStore,
    RestorationObligation,
};
use super::matrix::{
    recombine_membership, validate_stride, LayoutError, LayoutErrorCategory, MatrixDependency,
    MatrixValue, RecombinationError, RowLayoutValue, RowViewValue,
};
use super::numeric::{self, FloatValue, IntTypeExt, IntegerValue, NumericError, NumericValue};
use super::program::{ParseI64Layout, ResultLayout, RuntimeProgram};
use super::storage::{AllocationKind, CellState, Storage};
use super::trace::{TraceEvent, TraceSink};
mod synchronization;
use super::value::{
    AggregateShape, AggregateValue, ArrayHandle, BoxHandle, ObservedValue, OutwardLoan,
    ReferenceTarget, ReferenceValue, RuntimeValue, SliceSource, ValueOccurrenceId,
};

/// One interpreter activation.
#[derive(Debug, Clone)]
pub struct Activation {
    /// The non-reused activation identity.
    pub id: ActivationId,
    /// Layout selected independently for concrete observations.
    pub(crate) observed_layout: usize,
    /// The executing body.
    pub body: BodyId,
    /// Enclosing or declared parameters bound to concrete runtime types.
    pub bindings: TypeSubstitution,
    /// Root local cells indexed by `LocalId`.
    pub locals: Vec<CellId>,
    /// The next operation or terminator in this activation.
    pub point: ProgramPoint,
    /// Where a normal return continues.
    pub return_to: Option<ReturnContinuation>,
    /// The frame cell for a generator activation.
    pub frame: Option<CellId>,
    pending_cleanup: Option<Vec<destruction::Work>>,
    drop_receiver: Option<CellId>,
}

/// A saved caller continuation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReturnContinuation {
    /// The caller activation identity.
    pub caller: ActivationId,
    /// The caller destination place.
    pub destination: PlaceId,
    /// The caller continuation point.
    pub continuation: ProgramPoint,
}

#[derive(Debug)]
enum InterpreterError {
    Stalled,
    Resource(ResourceError),
    Runtime(RuntimeError),
    Unsupported(UnsupportedFeature),
    Abort { reason: AbortReason, span: Span },
    Limit(ExecutionLimit),
}

impl From<ResourceError> for InterpreterError {
    fn from(value: ResourceError) -> Self {
        if value.kind == ResourceErrorKind::ResourceLimit {
            Self::Limit(ExecutionLimit::Identities)
        } else {
            Self::Resource(value)
        }
    }
}

impl From<RuntimeError> for InterpreterError {
    fn from(value: RuntimeError) -> Self {
        match value.kind {
            RuntimeErrorKind::ResourceLimit => Self::Limit(ExecutionLimit::Identities),
            RuntimeErrorKind::Limit(limit) => Self::Limit(limit),
            _ => Self::Runtime(value),
        }
    }
}

type ExecResult<T> = Result<T, InterpreterError>;

enum Step {
    Continue,
    Returned(ObservedValue),
}

struct PlaceRef {
    ty: TypeId,
    cell: CellId,
    allocation: AllocationId,
    footprint: BTreeSet<CellId>,
    authority: BTreeSet<LoanInstanceId>,
    /// A shared descriptor on the path forbids exclusive access even
    /// after a later dereference changes the active loan.
    read_only: bool,
    sequence: Option<SequenceRef>,
    /// True for a direct compiler temporary destination.
    temporary: bool,
}

impl PlaceRef {
    fn require_writable(&self) -> ExecResult<()> {
        if self.read_only {
            return Err(ResourceError::new(
                ResourceErrorKind::SharedConflict,
                "cannot use a reference exclusively through a shared borrow",
            )
            .into());
        }
        Ok(())
    }
}

/// An ordered contiguous sequence range resolved from an array or slice.
#[derive(Debug, Clone)]
struct SequenceRef {
    /// The backing allocation that holds the element cells.
    allocation: AllocationId,
    /// Element cells in index order.
    cells: Vec<CellId>,
    source: SliceSource,
    /// The declared element type.
    element_ty: TypeId,
    /// A stable cell that names the sequence when it is empty.
    handle_cell: CellId,
}

/// A copied array handle description used while mutating a backing store.
struct ArraySnapshot {
    allocation: AllocationId,
    elements: Vec<CellId>,
    element_ty: TypeId,
    capacity: u64,
}

/// A cloned generator frame header used while the storage value is borrowed.
#[derive(Debug, Clone)]
struct FrameSnapshot {
    bindings: TypeSubstitution,
    body: BodyId,
    state: FrameStateId,
    locals: Vec<CellId>,
    completed: bool,
    active_scopes: Vec<ScopeId>,
    outward_loans: Vec<OutwardLoan>,
    allocation: AllocationId,
}

/// A copied row-view descriptor used while mutating its owning cell.
#[derive(Debug, Clone)]
struct RowViewSnapshot {
    source: DomainInstanceId,
    permission: GroupInstanceId,
    source_rows: u64,
    columns: u64,
    element_ty: TypeId,
    layout: RowLayoutValue,
    indices: Vec<u64>,
    dependencies: Vec<Arc<MatrixDependency>>,
}

/// A copied matrix header used while constructing a row view.
#[derive(Debug, Clone)]
struct MatrixSnapshot {
    source: DomainInstanceId,
    allocation: AllocationId,
    rows: u64,
    columns: u64,
    elements: Vec<CellId>,
    element_ty: TypeId,
}

/// Resolved dense matrix storage for a concrete source domain.
///
/// Matrix elements never move while any row view retains the source. The
/// registry maps a source-domain instance to the fixed backing allocation so an
/// element projection can name the exact source cell without copying the
/// matrix or re-running any classifier.
#[derive(Debug, Clone)]
struct MatrixLocation {
    allocation: AllocationId,
    elements: Vec<CellId>,
    rows: u64,
    columns: u64,
    element_ty: TypeId,
}

/// Static and concrete metadata for one element-mut child loan.
#[derive(Debug, Clone, Copy)]
struct SourceCellLoan {
    cell: CellId,
    source: DomainInstanceId,
    source_origin: DomainOriginId,
    row: u64,
    column: u64,
    source_row: u64,
    origin: LoanOriginId,
}

/// A validated slice recombination plan derived from two exclusive views.
struct SliceRecombinePlan {
    source: SliceSource,
    cells: Vec<CellId>,
}

/// A reference argument unpacked for an intrinsic.
struct TakenReference {
    target_cell: CellId,
    target_allocation: AllocationId,
    authority: BTreeSet<LoanInstanceId>,
    loans: Vec<LoanInstanceId>,
    holder: ValueOccurrenceId,
    elements: Option<Vec<CellId>>,
    source: Option<super::value::SliceSource>,
    length: Option<u64>,
    element_ty: Option<TypeId>,
    mode: RefMode,
}

#[derive(Debug, Clone)]
struct ProgramConstant {
    allocation: AllocationId,
    cell: CellId,
    elements: Vec<CellId>,
}

/// The complete concrete machine.
pub struct Machine<'a> {
    program: &'a RuntimeProgram,
    /// Independently check the static analysis against concrete execution.
    resource_checks: bool,
    services: Option<&'a mut dyn HostServices>,
    deadline: Option<Instant>,
    types: TypeInterner,
    /// Concrete storage.
    pub storage: Storage,
    /// Ownership and delegation tokens.
    pub permissions: PermissionStore,
    /// Concrete loans.
    pub loans: LoanStore,
    /// Source-domain instances.
    pub domains: DomainStore,
    /// Explicit activation stack.
    pub activations: Vec<Activation>,
    tasks: Tasks,
    #[cfg(unix)]
    foreign: foreign::ForeignExecution,
    /// Deterministic trace.
    pub trace: TraceSink,
    /// Execution budgets.
    pub limits: ExecutionLimits,
    next_activation: IdCounter<ActivationId>,
    next_occurrence: IdCounter<ValueOccurrenceId>,
    next_group: IdCounter<GroupInstanceId>,
    next_domain_origin: IdCounter<DomainOriginId>,
    byte_constants: BTreeMap<ConstantId, ProgramConstant>,
    matrix_locations: BTreeMap<DomainInstanceId, MatrixLocation>,
    source_cell_loans: BTreeMap<LoanInstanceId, SourceCellLoan>,
    /// Empty split views own a descriptor until their last descendant loan ends.
    slice_descriptors: BTreeMap<LoanInstanceId, CellId>,
    /// Incoming values held across user calls that destroy a Store destination.
    staged_stores: BTreeMap<ActivationId, RuntimeValue>,
    instructions: u64,
    observing: bool,
}

impl<'a> Machine<'a> {
    /// Only the driver can opt out, after checking the entire root.
    pub(crate) fn for_checked_program(
        program: &'a RuntimeProgram,
        limits: ExecutionLimits,
        resource_checks: bool,
    ) -> Self {
        let mut machine = Self::without_trace(program, limits);
        machine.resource_checks = resource_checks;
        machine
    }

    /// Execute without retaining a diagnostic trace.
    pub fn without_trace(program: &'a RuntimeProgram, limits: ExecutionLimits) -> Self {
        let mut machine = Self::new(program, limits);
        machine.trace = TraceSink::disabled();
        machine
    }

    /// Create a machine over a runtime program.
    pub fn new(program: &'a RuntimeProgram, limits: ExecutionLimits) -> Self {
        Self {
            program,
            resource_checks: true,
            services: None,
            deadline: None,
            types: program.types.clone(),
            storage: Storage::new(),
            permissions: PermissionStore::new(),
            loans: LoanStore::new(),
            domains: DomainStore::new(),
            activations: Vec::new(),
            tasks: Tasks::default(),
            #[cfg(unix)]
            foreign: Default::default(),
            trace: TraceSink::new(),
            limits,
            next_activation: IdCounter::new(),
            next_occurrence: IdCounter::new(),
            next_group: IdCounter::new(),
            next_domain_origin: IdCounter::new(),
            byte_constants: BTreeMap::new(),
            matrix_locations: BTreeMap::new(),
            source_cell_loans: BTreeMap::new(),
            slice_descriptors: BTreeMap::new(),
            staged_stores: BTreeMap::new(),
            instructions: 0,
            observing: false,
        }
    }

    /// Supply compiler services for this machine only.
    pub fn attach_services(&mut self, services: &'a mut dyn HostServices) {
        self.services = Some(services);
    }

    /// The driver passes the same deadline to the foreign host, if present.
    pub fn set_deadline(&mut self, deadline: Instant) {
        self.deadline = Some(deadline);
    }

    /// Execute one body. This is the explicit interpreter test entry.
    ///
    /// The name records the plan's separated test path: structural verification
    /// is a separate step and this entry intentionally executes deliberately
    /// invalid MIR so resource violations can be tested.
    pub fn execute_verified(&mut self, entry: BodyId) -> ExecutionOutcome {
        self.execute(entry)
    }

    /// Execute one body and produce a complete outcome.
    ///
    /// The final activation and storage remain available for inspection until
    /// the next execution. Each execution has its own budget and trace.
    pub fn execute(&mut self, entry: BodyId) -> ExecutionOutcome {
        self.execute_internal(entry, false, &mut |_| None)
    }

    /// Execute one body, invoking a read-only boundary hook before every step.
    ///
    /// The hook observes the machine at the current program point without
    /// changing execution. It is intended for concrete/abstract correspondence
    /// tests; normal execution uses [`Machine::execute`].
    pub fn execute_with_boundary<F>(&mut self, entry: BodyId, mut boundary: F) -> ExecutionOutcome
    where
        F: FnMut(&Machine<'a>),
    {
        self.execute_internal(entry, true, &mut |machine| {
            boundary(machine);
            None
        })
    }

    /// Run with a test scheduler. Return a runnable task identity to select
    /// its next instruction, or `None` to use the round-robin choice.
    pub fn execute_with_scheduler<F>(&mut self, entry: BodyId, mut select: F) -> ExecutionOutcome
    where
        F: FnMut(&Machine<'a>) -> Option<ActivationId>,
    {
        self.execute_internal(entry, true, &mut select)
    }

    fn execute_internal<F>(
        &mut self,
        entry: BodyId,
        observing: bool,
        boundary: &mut F,
    ) -> ExecutionOutcome
    where
        F: FnMut(&Machine<'a>) -> Option<ActivationId>,
    {
        if self.tasks.current.is_some() {
            let mut next = if self.trace.is_enabled() {
                Self::new(self.program, self.limits)
            } else {
                Self::without_trace(self.program, self.limits)
            };
            next.services = self.services.take();
            next.deadline = self.deadline;
            next.resource_checks = self.resource_checks;
            next.storage.max_retained_cells = self.storage.max_retained_cells;
            *self = next;
        }
        self.observing = observing;
        self.storage.max_cells = self.limits.max_cells.unwrap_or(u64::MAX);
        if let Some(limit) = self.limits.max_instructions {
            if limit == 0 {
                let point = ProgramPoint::new(BlockId::from_u32(0), 0);
                return self.outcome_incomplete(ExecutionLimit::Instructions, point);
            }
        }
        let activation = match self
            .body_bindings(entry, &[])
            .and_then(|bindings| self.make_activation(entry, bindings))
        {
            Ok(activation) => activation,
            Err(error) => {
                return self.outcome_error(error, ProgramPoint::new(BlockId::from_u32(0), 0))
            }
        };
        self.tasks.start_root(activation.id);
        self.activations.push(activation);
        loop {
            if self.deadline.is_some_and(|end| Instant::now() >= end) {
                return self.outcome_incomplete(ExecutionLimit::Deadline, self.current_point());
            }
            if let Some(limit) = self.limits.max_instructions {
                if self.instructions >= limit {
                    let point = self.current_point();
                    return self.outcome_incomplete(ExecutionLimit::Instructions, point);
                }
            }
            if let Some(selected) = boundary(self) {
                if let Err(error) = self.tasks.select(selected, &mut self.activations) {
                    return self.outcome_error(error, self.current_point());
                }
            }
            self.instructions += 1;
            match self.step() {
                Ok(Step::Continue) => {
                    if let Err(error) = self.schedule_after_step() {
                        return self.outcome_error(error, self.current_point());
                    }
                }
                Ok(Step::Returned(value)) => {
                    return ExecutionOutcome::Returned {
                        value,
                        output: Vec::new(),
                    };
                }
                Err(error) => {
                    let point = self.current_point();
                    return self.outcome_error(error, point);
                }
            }
        }
    }

    fn schedule_after_step(&mut self) -> ExecResult<()> {
        #[cfg(unix)]
        if self.foreign.host.is_some() {
            return self.schedule_foreign();
        }
        self.tasks.schedule(&mut self.activations)
    }

    /// Access the runtime program.
    pub fn program(&self) -> &'a RuntimeProgram {
        self.program
    }

    /// Type table for concrete cells, including instances created during execution.
    pub fn types(&self) -> &TypeInterner {
        &self.types
    }

    /// Access the concrete storage.
    pub fn storage(&self) -> &Storage {
        &self.storage
    }

    /// Access the concrete loans.
    pub fn loans(&self) -> &LoanStore {
        &self.loans
    }

    /// Access permission tokens.
    pub fn permissions(&self) -> &PermissionStore {
        &self.permissions
    }

    /// Access source-domain instances.
    pub fn domains(&self) -> &DomainStore {
        &self.domains
    }

    /// Access the activation stack.
    pub fn activations(&self) -> &[Activation] {
        &self.activations
    }

    /// Access the deterministic trace.
    pub fn trace(&self) -> &TraceSink {
        &self.trace
    }

    /// Number of operations plus terminators executed so far.
    pub fn instruction_count(&self) -> u64 {
        self.instructions
    }

    fn current_point(&self) -> ProgramPoint {
        self.activations
            .last()
            .map(|activation| activation.point)
            .unwrap_or_else(|| ProgramPoint::new(BlockId::from_u32(0), 0))
    }

    // Choose the first layout whose previous activation does not own
    // any argument referent. Only the observation hook needs this mapping.
    fn push_call(&mut self, mut callee: Activation) {
        if self.observing && self.activations.iter().any(|a| a.body == callee.body) {
            let targets: BTreeSet<_> = callee
                .locals
                .iter()
                .flat_map(|&cell| self.storage.access_footprint(cell))
                .filter_map(|cell| match self.storage.value(cell) {
                    Ok(RuntimeValue::Reference(r)) => {
                        Some(r.source.as_ref().map_or(r.target.cell, |s| s.slot))
                    }
                    _ => None,
                })
                .collect();
            let occupied: BTreeSet<_> = self
                .activations
                .iter()
                .filter(|a| {
                    a.body == callee.body
                        && a.locals
                            .iter()
                            .any(|&cell| !self.storage.access_footprint(cell).is_disjoint(&targets))
                })
                .map(|a| a.observed_layout)
                .collect();
            while occupied.contains(&callee.observed_layout) {
                callee.observed_layout += 1;
            }
        }
        self.activations.push(callee);
    }

    fn record_loan_site(&mut self, loan: LoanInstanceId, output: LoanOutput) {
        let activation = self.activations.last().expect("executing MIR instruction");
        self.loans
            .set_site(loan, activation.body, activation.point, output);
        if activation.observed_layout != 0 {
            self.loans
                .origin_layouts
                .insert(loan, activation.observed_layout);
        }
    }

    fn body_bindings(&self, body_id: BodyId, arguments: &[TypeId]) -> ExecResult<TypeSubstitution> {
        let signature = self
            .program
            .body(body_id)
            .and_then(|body| self.program.signatures.get(body.signature))
            .ok_or_else(|| {
                RuntimeError::new(
                    RuntimeErrorKind::UnknownBody,
                    format!("missing signature for body {body_id}"),
                )
            })?;
        if signature.generic_params.len() != arguments.len() {
            return Err(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                format!("wrong type argument count for body {body_id}"),
            )
            .into());
        }
        Ok(TypeSubstitution::from_pairs(
            signature
                .generic_params
                .iter()
                .copied()
                .zip(arguments.iter().copied()),
        ))
    }

    fn has_binding(&self, body: BodyId) -> bool {
        #[cfg(unix)]
        {
            self.foreign
                .host
                .as_ref()
                .is_some_and(|h| h.bindings.contains_key(&body))
        }
        #[cfg(not(unix))]
        {
            let _ = body;
            false
        }
    }

    fn make_activation(
        &mut self,
        body_id: BodyId,
        bindings: TypeSubstitution,
    ) -> ExecResult<Activation> {
        if self.program.is_foreign_body(body_id) && !self.has_binding(body_id) {
            return Err(InterpreterError::Unsupported(
                UnsupportedFeature::ForeignCall,
            ));
        }
        if let Some(limit) = self.limits.max_activations {
            if (self.activations.len() + self.tasks.parked_activations()) as u64 >= limit {
                return Err(InterpreterError::Limit(ExecutionLimit::Activations));
            }
        }
        let program = self.program;
        let body = program.body(body_id).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::UnknownBody,
                format!("body {body_id} is not in the runtime program"),
            ))
        })?;

        let id = self.next_activation.alloc().map_err(|error| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::ResourceLimit,
                error.to_string(),
            ))
        })?;

        let mut locals: Vec<CellId> = Vec::new();
        for (local, decl) in body.iter_locals() {
            let index = local.index();
            while locals.len() <= index {
                locals.push(CellId::from_u64(u64::MAX));
            }
            let ty = self.types.substitute(decl.ty, &bindings);
            let cell = self.storage.allocate_root(ty)?;
            let allocation = self
                .storage
                .cell(cell)
                .map(|value| value.allocation)
                .ok_or_else(|| {
                    InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::InvalidIdentity,
                        "fresh cell disappeared",
                    ))
                })?;
            self.trace.push(TraceEvent::Allocation {
                allocation,
                cell,
                ty,
            });
            locals[index] = cell;
        }

        Ok(Activation {
            id,
            observed_layout: 0,
            body: body_id,
            bindings,
            locals,
            point: ProgramPoint::new(body.entry, 0),
            return_to: None,
            frame: None,
            pending_cleanup: None,
            drop_receiver: None,
        })
    }

    fn step(&mut self) -> ExecResult<Step> {
        let index = self.activations.len().checked_sub(1).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidIdentity,
                "no active execution",
            ))
        })?;
        let body_id = self.activations[index].body;
        let point = self.activations[index].point;
        let program = self.program;
        let body = program.body(body_id).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::UnknownBody,
                format!("body {body_id} is not in the runtime program"),
            ))
        })?;
        #[cfg(unix)]
        if self.program.is_foreign_body(body_id) {
            return self.foreign_step(index, body);
        }
        let point_ref = body.point_ref(point).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidIdentity,
                format!("point {point:?} is not in body {body_id}"),
            ))
        })?;
        if self.program.has_destructors() && self.prepare_user_cleanup(index, body, &point_ref)? {
            return Ok(Step::Continue);
        }
        match point_ref {
            crate::mir::PointRef::Operation(operation) => {
                self.execute_operation(index, body, operation)?;
                if let Some(activation) = self.activations.get_mut(index) {
                    activation.point.operation += 1;
                }
                Ok(Step::Continue)
            }
            crate::mir::PointRef::Terminator(terminator) => {
                self.execute_terminator(index, body, terminator)
            }
        }
    }

    fn execute_operation(
        &mut self,
        index: usize,
        body: &TypedBody,
        operation: &Operation,
    ) -> ExecResult<()> {
        match &operation.kind {
            OperationKind::StorageLive(local) => {
                let cell = self.local_cell(index, *local)?;
                self.storage.mark_live(cell)?;
                self.trace.push(TraceEvent::StorageLive { cell });
                Ok(())
            }
            OperationKind::StorageDead(local) => {
                let cell = self.local_cell(index, *local)?;
                if self.storage.is_live(cell) {
                    self.cleanup_cell(
                        cell,
                        CleanupReason::ScopeExit,
                        true,
                        true,
                        &BTreeSet::new(),
                        operation.source.primary,
                    )?;
                }
                self.storage.mark_dead(cell);
                self.permissions.release_owner(cell);
                self.trace.push(TraceEvent::StorageDead { cell });
                Ok(())
            }
            OperationKind::CheckPlace(place) => {
                self.resolve_place(body, index, *place)?;
                Ok(())
            }
            OperationKind::Constant { value, destination } => {
                let value = self.constant_value(*value)?;
                let destination = self.resolve_place(body, index, *destination)?;
                self.install_simple(&destination, value, operation.source.primary)
            }
            OperationKind::Copy {
                source,
                destination,
            } => {
                let source = self.resolve_place(body, index, *source)?;
                let destination_ref = self.resolve_place(body, index, *destination)?;
                self.copy_place(&source, &destination_ref, operation.source.primary)
            }
            OperationKind::Move {
                source,
                destination,
            } => {
                let source_place = *source;
                let source = self.resolve_place(body, index, source_place)?;
                let destination_ref = self.resolve_place(body, index, *destination)?;
                self.move_place(&source, &destination_ref, operation.source.primary)?;
                self.vacate_emptied_aggregate(index, body, source_place)
            }
            OperationKind::Borrow {
                source,
                mode,
                destination,
            } => {
                let source = self.resolve_place(body, index, *source)?;
                let destination_ref = self.resolve_place(body, index, *destination)?;
                self.borrow_place(&source, *mode, &destination_ref, operation.source.primary)
            }
            OperationKind::Construct {
                kind,
                fields,
                destination,
            } => {
                let destination_ref = self.resolve_place(body, index, *destination)?;
                self.construct(
                    index,
                    kind,
                    fields,
                    &destination_ref,
                    operation.source.primary,
                )
            }
            OperationKind::Unary {
                op,
                argument,
                destination,
            } => {
                let value = self.unary_value(index, *op, *argument, operation.source.primary)?;
                let destination_ref = self.resolve_place(body, index, *destination)?;
                self.install_simple(&destination_ref, value, operation.source.primary)
            }
            OperationKind::Binary {
                op,
                left,
                right,
                destination,
            } => {
                let value =
                    self.binary_value(index, *op, *left, *right, operation.source.primary)?;
                let destination_ref = self.resolve_place(body, index, *destination)?;
                self.install_simple(&destination_ref, value, operation.source.primary)
            }
            OperationKind::Convert {
                argument,
                target,
                destination,
            } => {
                let value =
                    self.convert_value(index, *argument, *target, operation.source.primary)?;
                let destination_ref = self.resolve_place(body, index, *destination)?;
                self.install_simple(&destination_ref, value, operation.source.primary)
            }
            OperationKind::Store {
                destination,
                incoming,
            } => self.store(
                index,
                body,
                *destination,
                *incoming,
                operation.source.primary,
            ),
            OperationKind::Drop { target, reason } => {
                let target = self.resolve_place(body, index, *target)?;
                target.require_writable()?;
                if self.storage.is_live(target.cell)
                    && matches!(
                        self.storage.cell(target.cell).map(|cell| &cell.state),
                        Some(CellState::Present(_))
                    )
                {
                    if !target.authority.is_empty() {
                        self.check_access(target.cell, true, &target.authority)?;
                    }
                    let authorized = self.loans.ancestor_closure(&target.authority);
                    self.cleanup_cell(
                        target.cell,
                        *reason,
                        false,
                        false,
                        &authorized,
                        operation.source.primary,
                    )?;
                }
                Ok(())
            }
            OperationKind::Cleanup { set, reason } => {
                self.execute_cleanup_set(index, body, *set, *reason, operation.source.primary)
            }
        }
    }

    /// Execute one explicit cleanup set over the region formed by its roots.
    ///
    /// All internal loans are ended once against the union of the roots so a
    /// holder in one root cannot be mistaken for an external survivor of
    /// another root. Roots then run in dependency-valid order on the explicit
    /// cleanup task stack. A source abort never reaches this operation, so it
    /// performs no cleanup.
    fn execute_cleanup_set(
        &mut self,
        index: usize,
        body: &TypedBody,
        set: crate::ids::CleanupSetId,
        reason: CleanupReason,
        span: Span,
    ) -> ExecResult<()> {
        let Some(data) = self.program.cleanup_set(set) else {
            return Err(InterpreterError::Unsupported(
                UnsupportedFeature::CleanupSet,
            ));
        };
        if data.body != body.id {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidIdentity,
                format!(
                    "cleanup set {set} belongs to body {}, not {}",
                    data.body, body.id
                ),
            )));
        }

        let mut cells = Vec::with_capacity(data.roots.len());
        let mut authority = BTreeSet::new();
        for place in &data.roots {
            let target = self.resolve_place(body, index, *place)?;
            cells.push(target.cell);
            if self.resource_checks {
                authority.extend(target.authority);
            }
        }
        if cells.is_empty() {
            return Ok(());
        }

        if self.resource_checks {
            authority = self.loans.ancestor_closure(&authority);
            self.end_cleanup_loans(&cells, &authority, false)?;
            let order = self.cleanup_root_order(data, &cells)?;
            cells = order.into_iter().map(|i| cells[i]).collect();
        } else {
            // User destructors have already run in dependency order. Structural
            // cleanup releases references as it visits them in reverse order.
            cells.reverse();
        }
        for cell in cells {
            // Leave the compiler-assigned slots live for the next iteration.
            if self.storage.cell(cell).is_some_and(|c| c.is_present()) {
                self.cleanup_cell(cell, reason, false, false, &authority, span)?;
            }
        }
        self.debug_validate_optional();
        Ok(())
    }

    /// Check the entire region before ending its outgoing loans. A single
    /// cell, a cleanup set and a suspended frame all use the same rule.
    fn end_cleanup_loans(
        &mut self,
        roots: &[CellId],
        authorized: &BTreeSet<LoanInstanceId>,
        allow_external_survivor: bool,
    ) -> ExecResult<()> {
        if !self.resource_checks {
            return Ok(());
        }
        let Some((&first, rest)) = roots.split_first() else {
            return Ok(());
        };
        let mut cells = self.storage.cells_in_tree(first);
        let mut holders = self.storage.reference_holders(first);
        for &root in rest {
            cells.extend(self.storage.cells_in_tree(root));
            holders.extend(self.storage.reference_holders(root));
        }
        holders.extend(self.storage.region_row_view_dependency_holders(&cells));
        match self
            .loans
            .end_internal_loans_allowing(&cells, &holders, authorized, &mut self.trace)
        {
            Ok(ended) => {
                for loan in ended {
                    self.revoke_loan(loan);
                }
            }
            Err(_) if allow_external_survivor => {}
            Err(error) => return Err(error.with_point(self.current_point()).into()),
        }
        Ok(())
    }

    fn cleanup_root_order(
        &self,
        data: &CleanupSet,
        root_cells: &[CellId],
    ) -> ExecResult<Vec<usize>> {
        self.dependency_order(root_cells).ok_or_else(|| {
            InterpreterError::Resource(
                ResourceError::new(
                    ResourceErrorKind::ExternalSurvivor,
                    format!(
                        "cleanup set {} has no verified dependency-valid destruction order",
                        data.id
                    ),
                )
                .with_point(self.current_point()),
            )
        })
    }

    fn dependency_order(&self, root_cells: &[CellId]) -> Option<Vec<usize>> {
        let regions: Vec<_> = root_cells
            .iter()
            .map(|cell| self.storage.cells_in_tree(*cell))
            .collect();
        let root_by_cell: BTreeMap<_, _> = root_cells
            .iter()
            .copied()
            .enumerate()
            .map(|(index, cell)| (cell, index))
            .collect();
        let mut first_root = BTreeMap::new();
        let mut holder_roots: BTreeMap<ValueOccurrenceId, usize> = BTreeMap::new();
        for (index, cell) in root_cells.iter().enumerate() {
            for holder in self.storage.reference_holders(*cell) {
                holder_roots.entry(holder).or_insert(index);
            }
        }
        let mut edges: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
        for index in 0..root_cells.len() {
            edges.entry(index).or_default();
        }
        for (parent, region) in regions.iter().enumerate() {
            for cell in region {
                first_root.entry(*cell).or_insert(parent);
                if let Some(&child) = root_by_cell
                    .get(cell)
                    .filter(|&&child| !regions[child].contains(&root_cells[parent]))
                {
                    edges.entry(child).or_default().insert(parent);
                }
            }
        }
        for (_, loan) in self.loans.iter() {
            if !loan.is_live() {
                continue;
            }
            let target_root = loan
                .target
                .cells()
                .iter()
                .filter_map(|cell| first_root.get(cell).copied())
                .min();
            let Some(target_root) = target_root else {
                continue;
            };
            for holder in &loan.holders {
                let Some(&holder_root) = holder_roots.get(holder) else {
                    continue;
                };
                if holder_root != target_root {
                    edges.entry(holder_root).or_default().insert(target_root);
                }
            }
        }

        let mut indegree = vec![0_usize; root_cells.len()];
        for targets in edges.values() {
            for target in targets {
                indegree[*target] = indegree[*target].saturating_add(1);
            }
        }
        let mut ready: BTreeSet<usize> = indegree
            .iter()
            .enumerate()
            .filter_map(|(index, degree)| (*degree == 0).then_some(index))
            .collect();
        let mut order = Vec::with_capacity(root_cells.len());
        while let Some(index) = ready.iter().next_back().copied() {
            ready.remove(&index);
            order.push(index);
            if let Some(targets) = edges.get(&index) {
                for target in targets {
                    indegree[*target] = indegree[*target].saturating_sub(1);
                    if indegree[*target] == 0 {
                        ready.insert(*target);
                    }
                }
            }
        }
        (order.len() == root_cells.len()).then_some(order)
    }

    fn execute_terminator(
        &mut self,
        index: usize,
        body: &TypedBody,
        terminator: &Terminator,
    ) -> ExecResult<Step> {
        match &terminator.kind {
            TerminatorKind::Goto(target) => {
                self.activations[index].point = ProgramPoint::new(*target, 0);
                Ok(Step::Continue)
            }
            TerminatorKind::Branch {
                condition,
                then_block,
                else_block,
            } => {
                let condition = self.operand_bool(index, *condition)?;
                let target = if condition { *then_block } else { *else_block };
                self.activations[index].point = ProgramPoint::new(target, 0);
                Ok(Step::Continue)
            }
            TerminatorKind::SwitchTag { value, targets } => {
                let place = self.resolve_place(body, index, *value)?;
                let active = match self.storage.value(place.cell)? {
                    RuntimeValue::Aggregate(aggregate) => aggregate.shape.variant(),
                    _ => None,
                };
                let Some(active) = active else {
                    return Err(InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::InvalidProjection,
                        format!(
                            "switch value in cell {} is not an active variant",
                            place.cell
                        ),
                    )));
                };
                let target = targets
                    .iter()
                    .find(|(variant, _)| *variant == active)
                    .map(|(_, block)| *block)
                    .ok_or_else(|| {
                        InterpreterError::Runtime(RuntimeError::new(
                            RuntimeErrorKind::InvalidProjection,
                            format!("switch has no target for variant {active}"),
                        ))
                    })?;
                self.activations[index].point = ProgramPoint::new(target, 0);
                Ok(Step::Continue)
            }
            TerminatorKind::Call {
                target,
                arguments,
                destination,
                continuation,
                type_arguments,
                site: _site,
                ..
            } => {
                self.execute_call(
                    index,
                    body,
                    target,
                    arguments,
                    *destination,
                    *continuation,
                    type_arguments,
                    terminator.source.primary,
                )?;
                #[cfg(unix)]
                if self
                    .foreign
                    .host
                    .as_ref()
                    .is_some_and(|host| host.task_calls.may_park(body.id, *_site, target))
                    && (self.foreign.callbacks.is_empty()
                        || !self
                            .activations
                            .iter()
                            .any(|frame| self.foreign.callbacks.contains_key(&frame.id)))
                {
                    self.tasks.spend_budget();
                }
                Ok(Step::Continue)
            }
            TerminatorKind::Return => {
                if self.activations[index].frame.is_some() {
                    self.complete_generator(index, body, terminator.source.primary)
                } else {
                    self.execute_return(index)
                }
            }
            TerminatorKind::Suspend {
                yielded,
                state,
                continuation,
            } => {
                if self.activations[index].frame.is_some() {
                    self.suspend_generator(
                        index,
                        body,
                        *yielded,
                        *state,
                        *continuation,
                        terminator.source.primary,
                    )
                } else {
                    Err(InterpreterError::Unsupported(UnsupportedFeature::Suspend))
                }
            }
            TerminatorKind::CompleteGenerator => {
                if self.activations[index].frame.is_some() {
                    self.complete_generator(index, body, terminator.source.primary)
                } else {
                    Err(InterpreterError::Unsupported(
                        UnsupportedFeature::CompleteGenerator,
                    ))
                }
            }
            TerminatorKind::Abort => Err(InterpreterError::Abort {
                reason: AbortReason::new(AbortReasonKind::SourceAbort, "source abort"),
                span: terminator.source.primary,
            }),
            TerminatorKind::Unreachable => Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::Unsupported,
                "control reached an Unreachable terminator",
            ))),
        }
    }

    fn local_cell(&self, index: usize, local: LocalId) -> ExecResult<CellId> {
        let cell = self
            .activations
            .get(index)
            .and_then(|activation| activation.locals.get(local.index()))
            .copied()
            .filter(|cell| *cell != CellId::from_u64(u64::MAX))
            .ok_or_else(|| {
                InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::UnknownLocal,
                    format!("local {local} is not in activation {index}"),
                ))
            })?;
        Ok(cell)
    }

    fn resolve_place(
        &mut self,
        body: &TypedBody,
        index: usize,
        place_id: PlaceId,
    ) -> ExecResult<PlaceRef> {
        let place = body.place(place_id).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::UnknownPlace,
                format!("place {place_id} is not declared"),
            ))
        })?;
        self.resolve_place_value(body, index, place)
    }

    fn follow_reference(
        &self,
        cell: CellId,
        reference: &ReferenceValue,
        authority: &mut BTreeSet<LoanInstanceId>,
    ) -> ExecResult<()> {
        self.validate_reference(reference)?;
        // An enclosing borrow authorizes reading the descriptor. The
        // descriptor's own loans govern access to its referent. Retaining
        // both would pin the outer record for every returned subslice.
        if !authority.is_empty() {
            self.check_access(cell, false, authority)?;
            authority.clear();
        }
        authority.extend(reference.loans.iter().copied());
        Ok(())
    }

    fn resolve_place_value(
        &mut self,
        body: &TypedBody,
        index: usize,
        place: &Place,
    ) -> ExecResult<PlaceRef> {
        let mut cell = self.local_cell(index, place.base)?;
        let span = body
            .source_span(self.activations[index].point)
            .unwrap_or_else(Span::synthetic);
        let temporary = place.projections.is_empty()
            && body
                .local(place.base)
                .map(|declaration| declaration.role == crate::mir::LocalRole::Temporary)
                .unwrap_or(false);
        let mut authority = BTreeSet::new();
        let mut read_only = false;
        let mut sequence: Option<SequenceRef> = None;

        for projection in &place.projections {
            // A slice already names the element cells. Its representative
            // cell may be vacant between an overwrite drop and its store.
            if sequence.is_none()
                && matches!(
                    projection,
                    Projection::Field(_)
                        | Projection::TupleField(_)
                        | Projection::Index(_)
                        | Projection::IndexCursor(_)
                        | Projection::Subslice { .. }
                )
            {
                self.ensure_aggregate_skeleton(cell, &authority)?;
            }
            let next = match projection {
                Projection::Field(field) => match self.storage.value(cell)? {
                    RuntimeValue::Aggregate(aggregate) => {
                        let position =
                            aggregate.shape.record_field_index(*field).ok_or_else(|| {
                                InterpreterError::Runtime(RuntimeError::new(
                                    RuntimeErrorKind::InvalidProjection,
                                    format!("field {field} is not in the aggregate layout"),
                                ))
                            })?;
                        aggregate.components.get(position).copied().ok_or_else(|| {
                            InterpreterError::Runtime(RuntimeError::new(
                                RuntimeErrorKind::InvalidLayout,
                                format!("field {field} has no component cell"),
                            ))
                        })?
                    }
                    _ => {
                        return Err(InterpreterError::Runtime(RuntimeError::new(
                            RuntimeErrorKind::InvalidProjection,
                            format!("field projection on non-record cell {cell}"),
                        )))
                    }
                },
                Projection::TupleField(position) => match self.storage.value(cell)? {
                    RuntimeValue::Aggregate(aggregate) => aggregate
                        .components
                        .get(*position as usize)
                        .copied()
                        .ok_or_else(|| {
                            InterpreterError::Runtime(RuntimeError::new(
                                RuntimeErrorKind::InvalidProjection,
                                format!("tuple index {position} is out of range"),
                            ))
                        })?,
                    RuntimeValue::Closure { fields, .. } => {
                        fields.get(*position as usize).copied().ok_or_else(|| {
                            InterpreterError::Runtime(RuntimeError::new(
                                RuntimeErrorKind::InvalidProjection,
                                format!("closure capture index {position} is out of range"),
                            ))
                        })?
                    }
                    _ => {
                        return Err(InterpreterError::Runtime(RuntimeError::new(
                            RuntimeErrorKind::InvalidProjection,
                            format!("tuple projection on non-aggregate cell {cell}"),
                        )))
                    }
                },
                Projection::VariantPayload(variant, position) => match self.storage.value(cell)? {
                    RuntimeValue::Aggregate(aggregate)
                        if aggregate.shape.variant() == Some(*variant) =>
                    {
                        aggregate
                            .components
                            .get(*position as usize)
                            .copied()
                            .ok_or_else(|| {
                                InterpreterError::Runtime(RuntimeError::new(
                                    RuntimeErrorKind::InvalidProjection,
                                    format!("variant payload {position} is out of range"),
                                ))
                            })?
                    }
                    _ => {
                        return Err(InterpreterError::Runtime(RuntimeError::new(
                            RuntimeErrorKind::InvalidProjection,
                            "active variant does not match payload projection".to_string(),
                        )))
                    }
                },
                Projection::Dereference => match self.storage.value(cell)? {
                    RuntimeValue::Reference(reference) => {
                        self.follow_reference(cell, reference, &mut authority)?;
                        read_only |= reference.mode == RefMode::Shared;
                        sequence = if reference.elements.is_some() {
                            let element_ty = self.sequence_element_type(reference)?;
                            reference.elements.as_ref().map(|elements| SequenceRef {
                                allocation: reference.target.allocation,
                                cells: elements.clone(),
                                source: reference.source.clone().unwrap_or_else(|| {
                                    SliceSource::whole(reference.target.cell, elements)
                                }),
                                element_ty,
                                handle_cell: reference.target.cell,
                            })
                        } else {
                            None
                        };
                        reference.target.cell
                    }
                    RuntimeValue::Box(handle) => {
                        if !self.storage.is_live(handle.payload) {
                            return Err(InterpreterError::Resource(ResourceError::new(
                                ResourceErrorKind::StaleReference,
                                format!("box payload cell {} is no longer live", handle.payload),
                            )));
                        }
                        sequence = None;
                        handle.payload
                    }
                    _ => {
                        return Err(InterpreterError::Runtime(RuntimeError::new(
                            RuntimeErrorKind::InvalidProjection,
                            format!("dereference projection on non-reference cell {cell}"),
                        )))
                    }
                },
                Projection::Index(local) | Projection::IndexCursor(local) => {
                    if let Some(source) = sequence.take() {
                        let length = source.cells.len();
                        let position = self.sequence_index(index, *local, length, span)?;
                        source.cells.get(position).copied().ok_or_else(|| {
                            InterpreterError::Runtime(RuntimeError::new(
                                RuntimeErrorKind::InvalidProjection,
                                "array element cell is missing",
                            ))
                        })?
                    } else {
                        if let RuntimeValue::Reference(reference) = self.storage.value(cell)? {
                            if reference.elements.is_some() {
                                self.follow_reference(cell, reference, &mut authority)?;
                                read_only |= reference.mode == RefMode::Shared;
                            }
                        }
                        let length = self.index_cells_at(cell, span)?.len();
                        let position = self.sequence_index(index, *local, length, span)?;
                        self.index_cells_at(cell, span)?
                            .get(position)
                            .copied()
                            .ok_or_else(|| {
                                InterpreterError::Runtime(RuntimeError::new(
                                    RuntimeErrorKind::InvalidProjection,
                                    "array element cell is missing",
                                ))
                            })?
                    }
                }
                Projection::Subslice { start, end } => {
                    let source = match sequence.take() {
                        Some(sequence) => sequence,
                        None => {
                            if let RuntimeValue::Reference(reference) = self.storage.value(cell)? {
                                self.follow_reference(cell, reference, &mut authority)?;
                                read_only |= reference.mode == RefMode::Shared;
                            }
                            self.sequence_at(cell, span)?
                        }
                    };
                    let length = source.cells.len();
                    let start_position = self.sequence_bound(index, *start, 0, span)?;
                    let end_position = self.sequence_bound(index, *end, length, span)?;
                    if start_position > end_position || end_position > length {
                        return Err(InterpreterError::Abort {
                            reason: AbortReason::new(
                                AbortReasonKind::BoundsFailure,
                                format!(
                                    "slice range {start_position}..{end_position} is outside length {length}"
                                ),
                            ),
                            span,
                        });
                    }
                    let cells = source.cells[start_position..end_position].to_vec();
                    let next_cell = cells.first().copied().unwrap_or(source.handle_cell);
                    sequence = Some(SequenceRef {
                        allocation: source.allocation,
                        cells,
                        source: SliceSource {
                            start: source.source.start + start_position,
                            ..source.source
                        },
                        element_ty: source.element_ty,
                        handle_cell: source.handle_cell,
                    });
                    next_cell
                }
            };
            cell = next;
        }

        let Some(entry) = self.storage.cell(cell) else {
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::InvalidIdentity,
                format!("cell {cell} does not exist"),
            )));
        };
        let allocation = sequence
            .as_ref()
            .map(|sequence| sequence.allocation)
            .unwrap_or(entry.allocation);
        let footprint = match &sequence {
            _ if !self.resource_checks => BTreeSet::new(),
            Some(sequence) => {
                let mut footprint = BTreeSet::new();
                for element in &sequence.cells {
                    footprint.extend(self.storage.inline_footprint(*element));
                }
                footprint
            }
            None => self.storage.inline_footprint(cell),
        };
        Ok(PlaceRef {
            ty: entry.ty,
            cell,
            allocation,
            footprint,
            authority,
            read_only: self.resource_checks && read_only,
            sequence,
            temporary,
        })
    }

    fn layout_bindings(&self, ty: TypeId) -> ExecResult<TypeSubstitution> {
        let Some(TypeKind::Nominal {
            definition,
            arguments,
        }) = self.types.get(ty)
        else {
            return Err(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                "expected a nominal aggregate type",
            )
            .into());
        };
        let parameters = self.program.layouts.parameters(*definition);
        if parameters.len() != arguments.len() {
            return Err(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                format!("wrong number of layout parameters for {definition}"),
            )
            .into());
        }
        Ok(TypeSubstitution::from_pairs(
            parameters.iter().copied().zip(arguments.iter().copied()),
        ))
    }

    fn record_shape(
        &mut self,
        layout: &super::program::RecordLayout,
        ty: TypeId,
    ) -> ExecResult<AggregateShape> {
        let bindings = self.layout_bindings(ty)?;
        Ok(AggregateShape::Record {
            definition: layout.definition,
            fields: layout
                .fields
                .iter()
                .map(|field| (field.field, self.types.substitute(field.ty, &bindings)))
                .collect(),
        })
    }

    /// Materialize a vacant aggregate local's component skeleton on first use.
    ///
    /// Lowering permits component-wise initialization of `let @r: R;` without
    /// a whole-aggregate construct. The concrete value must therefore exist
    /// before a field or inline-index projection can name a component. Every
    /// component starts vacant; dropping or moving the aggregate later only
    /// touches components that actually hold a value.
    fn ensure_aggregate_skeleton(
        &mut self,
        cell: CellId,
        authority: &BTreeSet<LoanInstanceId>,
    ) -> ExecResult<()> {
        if !self.storage.is_live(cell) {
            return Ok(());
        }
        let Some(entry) = self.storage.cell(cell) else {
            return Ok(());
        };
        if entry.is_present() {
            return Ok(());
        }
        let ty = entry.ty;
        let allocation = entry.allocation;
        let shape = match self.types.get(ty) {
            Some(TypeKind::Tuple(element_types)) => AggregateShape::Tuple {
                element_types: element_types.clone(),
            },
            Some(TypeKind::InlineArray { element, length }) => AggregateShape::InlineArray {
                element: *element,
                length: *length,
            },
            Some(TypeKind::Nominal {
                definition,
                arguments: _,
            }) => match self.program.layouts.record(*definition) {
                Some(layout) => self.record_shape(layout, ty)?,
                None => return Ok(()),
            },
            _ => return Ok(()),
        };
        self.check_access(cell, true, authority)?;
        let component_types = shape
            .component_types()
            .map_err(|_| InterpreterError::Limit(ExecutionLimit::Capacity))?;
        let mut components = Vec::new();
        components
            .try_reserve_exact(component_types.len())
            .map_err(|_| InterpreterError::Limit(ExecutionLimit::Capacity))?;
        for component_ty in component_types {
            let component = self.storage.allocate_cell(allocation, component_ty, true)?;
            self.trace.push(TraceEvent::Allocation {
                allocation,
                cell: component,
                ty: component_ty,
            });
            components.push(component);
        }
        self.storage
            .put(
                cell,
                RuntimeValue::Aggregate(AggregateValue { shape, components }),
            )
            .map_err(InterpreterError::Resource)?;
        self.extend_authorized_targets(cell, authority);
        self.trace.push(TraceEvent::CellWrite { cell });
        Ok(())
    }

    fn follow_box(&self, mut cell: CellId) -> ExecResult<CellId> {
        loop {
            match self.storage.value(cell)? {
                RuntimeValue::Box(handle) => {
                    if !self.storage.is_live(handle.payload) {
                        return Err(InterpreterError::Resource(ResourceError::new(
                            ResourceErrorKind::StaleReference,
                            format!("box payload cell {} is no longer live", handle.payload),
                        )));
                    }
                    cell = handle.payload;
                }
                _ => return Ok(cell),
            }
        }
    }

    fn index_cells_at(&self, cell: CellId, span: Span) -> ExecResult<&[CellId]> {
        let base = self.follow_box(cell)?;
        match self.storage.value(base)? {
            RuntimeValue::Array(handle) => Ok(&handle.elements),
            RuntimeValue::Aggregate(aggregate) => Ok(&aggregate.components),
            RuntimeValue::Reference(reference) if reference.elements.is_some() => {
                Ok(reference.elements.as_deref().unwrap_or_default())
            }
            _ => Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidProjection,
                format!("index projection on non-array cell {base} at {span:?}"),
            ))),
        }
    }

    fn sequence_at(&self, cell: CellId, span: Span) -> ExecResult<SequenceRef> {
        let base = self.follow_box(cell)?;
        let allocation = self
            .storage
            .cell(base)
            .map(|entry| entry.allocation)
            .ok_or_else(|| {
                InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::InvalidIdentity,
                    format!("cell {base} does not exist"),
                ))
            })?;
        match self.storage.value(base)? {
            RuntimeValue::Array(handle) => Ok(SequenceRef {
                allocation: handle.allocation,
                cells: handle.elements.clone(),
                source: SliceSource::whole(base, &handle.elements),
                element_ty: handle.element_ty,
                handle_cell: base,
            }),
            RuntimeValue::Aggregate(aggregate) => match &aggregate.shape {
                AggregateShape::InlineArray { element, .. } => Ok(SequenceRef {
                    allocation,
                    cells: aggregate.components.clone(),
                    source: SliceSource::whole(base, &aggregate.components),
                    element_ty: *element,
                    handle_cell: base,
                }),
                _ => Err(InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::InvalidProjection,
                    format!("subslice projection on non-sequence cell {base} at {span:?}"),
                ))),
            },
            RuntimeValue::Reference(reference) if reference.elements.is_some() => {
                let elements = reference.elements.clone().unwrap_or_default();
                let source = reference
                    .source
                    .clone()
                    .unwrap_or_else(|| SliceSource::whole(reference.target.cell, &elements));
                let element_ty = self.sequence_element_type(reference)?;
                Ok(SequenceRef {
                    allocation: reference.target.allocation,
                    cells: elements,
                    source,
                    element_ty,
                    handle_cell: reference.target.cell,
                })
            }
            _ => Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidProjection,
                format!("subslice projection on non-sequence cell {base} at {span:?}"),
            ))),
        }
    }

    fn sequence_element_type(&self, reference: &ReferenceValue) -> ExecResult<TypeId> {
        reference
            .element_ty
            .or_else(|| {
                self.storage
                    .cell(reference.target.cell)
                    .map(|entry| entry.ty)
            })
            .ok_or_else(|| {
                InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::InvalidLayout,
                    format!(
                        "sequence reference for cell {} has no element type",
                        reference.target.cell
                    ),
                ))
            })
    }

    fn sequence_index(
        &mut self,
        index: usize,
        local: LocalId,
        length: usize,
        span: Span,
    ) -> ExecResult<usize> {
        let index_cell = self.local_cell(index, local)?;
        let numeric = self.read_numeric_cell(index_cell, &BTreeSet::new())?;
        let value = match numeric {
            NumericValue::Integer(value) => value,
            _ => {
                return Err(InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::TypeMismatch,
                    "index operand is not an integer",
                )))
            }
        };
        if value.ty().is_signed() && value.as_i128() < 0 {
            return Err(InterpreterError::Abort {
                reason: AbortReason::new(AbortReasonKind::BoundsFailure, "negative index"),
                span,
            });
        }
        let position = usize::try_from(value.as_u128()).map_err(|_| InterpreterError::Abort {
            reason: AbortReason::new(AbortReasonKind::BoundsFailure, "index exceeds target size"),
            span,
        })?;
        if position >= length {
            return Err(InterpreterError::Abort {
                reason: AbortReason::new(
                    AbortReasonKind::BoundsFailure,
                    format!("index {position} is outside length {length}"),
                ),
                span,
            });
        }
        Ok(position)
    }

    fn sequence_bound(
        &mut self,
        index: usize,
        bound: Option<LocalId>,
        default: usize,
        span: Span,
    ) -> ExecResult<usize> {
        let Some(local) = bound else {
            return Ok(default);
        };
        let cell = self.local_cell(index, local)?;
        let numeric = self.read_numeric_cell(cell, &BTreeSet::new())?;
        let value = match numeric {
            NumericValue::Integer(value) => value,
            _ => {
                return Err(InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::TypeMismatch,
                    "slice bound is not an integer",
                )))
            }
        };
        if value.ty().is_signed() && value.as_i128() < 0 {
            return Err(InterpreterError::Abort {
                reason: AbortReason::new(AbortReasonKind::BoundsFailure, "negative slice bound"),
                span,
            });
        }
        usize::try_from(value.as_u128()).map_err(|_| InterpreterError::Abort {
            reason: AbortReason::new(
                AbortReasonKind::BoundsFailure,
                "slice bound exceeds target size",
            ),
            span,
        })
    }

    fn read_numeric_cell(
        &mut self,
        cell: CellId,
        authority: &BTreeSet<LoanInstanceId>,
    ) -> ExecResult<NumericValue> {
        self.check_access(cell, false, authority)?;
        let value = self.storage.value(cell)?;
        self.trace.push(TraceEvent::CellRead { cell });
        value.numeric().ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                format!("cell {cell} does not hold a numeric value"),
            ))
        })
    }

    fn check_access(
        &self,
        cell: CellId,
        write: bool,
        authority: &BTreeSet<LoanInstanceId>,
    ) -> ExecResult<()> {
        if !self.resource_checks {
            return Ok(());
        }
        let footprint = self.storage.inline_footprint(cell);
        self.loans
            .check_access(&footprint, write, authority)
            .map_err(InterpreterError::Resource)
    }

    fn operand_numeric(
        &mut self,
        index: usize,
        operand: crate::mir::Operand,
    ) -> ExecResult<NumericValue> {
        match operand {
            crate::mir::Operand::Constant(constant) => {
                let value = self.constant_value(constant)?;
                value.numeric().ok_or_else(|| {
                    InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::TypeMismatch,
                        "constant operand is not numeric",
                    ))
                })
            }
            crate::mir::Operand::Local(local) => {
                let cell = self.local_cell(index, local)?;
                self.read_numeric_cell(cell, &BTreeSet::new())
            }
        }
    }

    fn operand_bool(&mut self, index: usize, operand: crate::mir::Operand) -> ExecResult<bool> {
        match operand {
            crate::mir::Operand::Constant(constant) => {
                let value = self.constant_value(constant)?;
                match value {
                    RuntimeValue::Bool(value) => Ok(value),
                    _ => Err(InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::TypeMismatch,
                        "constant operand is not Boolean",
                    ))),
                }
            }
            crate::mir::Operand::Local(local) => {
                let cell = self.local_cell(index, local)?;
                self.check_access(cell, false, &BTreeSet::new())?;
                let value = self.storage.value(cell)?;
                self.trace.push(TraceEvent::CellRead { cell });
                match value {
                    RuntimeValue::Bool(value) => Ok(*value),
                    _ => Err(InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::TypeMismatch,
                        format!("cell {cell} does not hold a Boolean"),
                    ))),
                }
            }
        }
    }

    fn unary_value(
        &mut self,
        index: usize,
        op: UnaryOp,
        argument: crate::mir::Operand,
        span: Span,
    ) -> ExecResult<RuntimeValue> {
        if op == UnaryOp::Not {
            let value = self.operand_bool(index, argument)?;
            return Ok(RuntimeValue::Bool(!value));
        }
        let value = self.operand_numeric(index, argument)?;
        numeric::unary(op, value)
            .map(numeric_to_runtime)
            .map_err(|error| numeric_abort(error, span))
    }

    fn binary_value(
        &mut self,
        index: usize,
        op: BinaryOp,
        left: crate::mir::Operand,
        right: crate::mir::Operand,
        span: Span,
    ) -> ExecResult<RuntimeValue> {
        if matches!(
            op,
            BinaryOp::Eq | BinaryOp::Ne | BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge
        ) {
            let left_value = self.operand_numeric(index, left)?;
            let right_value = self.operand_numeric(index, right)?;
            return numeric::compare(op, left_value, right_value)
                .map(RuntimeValue::Bool)
                .map_err(|error| numeric_abort(error, span));
        }
        let left_value = self.operand_numeric(index, left)?;
        let right_value = self.operand_numeric(index, right)?;
        numeric::binary(op, left_value, right_value)
            .map(numeric_to_runtime)
            .map_err(|error| numeric_abort(error, span))
    }

    fn convert_value(
        &mut self,
        index: usize,
        argument: crate::mir::Operand,
        target: crate::mir::NumericType,
        span: Span,
    ) -> ExecResult<RuntimeValue> {
        let value = self.operand_numeric(index, argument)?;
        numeric::convert(value, target)
            .map(numeric_to_runtime)
            .map_err(|error| numeric_abort(error, span))
    }

    fn constant_value(&mut self, id: ConstantId) -> ExecResult<RuntimeValue> {
        let constant = self.program.constants.get(id).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::UnknownConstant,
                format!("constant {id} is not in the pool"),
            ))
        })?;
        match constant {
            Constant::Int { ty, bits } => {
                let ty = match self.types.get(*ty) {
                    Some(TypeKind::Integer(ty)) => *ty,
                    _ => {
                        return Err(InterpreterError::Runtime(RuntimeError::new(
                            RuntimeErrorKind::TypeMismatch,
                            format!("integer constant {id} has a non-integer type"),
                        )))
                    }
                };
                Ok(RuntimeValue::Integer(IntegerValue::from_bits(ty, *bits)))
            }
            Constant::Bool(value) => Ok(RuntimeValue::Bool(*value)),
            Constant::Float32Bits(bits) => {
                Ok(RuntimeValue::Float(FloatValue::from_f32_bits(*bits)))
            }
            Constant::Float64Bits(bits) => {
                Ok(RuntimeValue::Float(FloatValue::from_f64_bits(*bits)))
            }
            Constant::Unit => Ok(RuntimeValue::Unit),
            Constant::ByteString { .. } => {
                let bytes = self
                    .program
                    .constants
                    .bytes(id)
                    .ok_or_else(|| {
                        InterpreterError::Runtime(RuntimeError::new(
                            RuntimeErrorKind::UnknownConstant,
                            format!("byte-string storage for constant {id} is missing"),
                        ))
                    })?
                    .to_vec();
                self.byte_string_reference(id, &bytes)
                    .map(RuntimeValue::Reference)
            }
        }
    }

    pub(crate) fn byte_constant_cell(&self, id: ConstantId) -> Option<CellId> {
        self.byte_constants.get(&id).map(|constant| constant.cell)
    }

    fn byte_string_reference(
        &mut self,
        id: ConstantId,
        bytes: &[u8],
    ) -> ExecResult<ReferenceValue> {
        let constant = match self.byte_constants.get(&id) {
            Some(constant) => constant.clone(),
            None => {
                let allocation = self
                    .storage
                    .allocate_allocation(AllocationKind::Local, None)?;
                let ty = self.u8_type_id()?;
                let cell = self.storage.allocate_cell(allocation, ty, true)?;
                self.storage
                    .put(cell, RuntimeValue::Bytes(bytes.to_vec()))
                    .map_err(InterpreterError::Resource)?;
                self.trace.push(TraceEvent::Allocation {
                    allocation,
                    cell,
                    ty,
                });
                let elements = self.allocate_bytes(allocation, bytes)?;
                let constant = ProgramConstant {
                    allocation,
                    cell,
                    elements,
                };
                self.byte_constants.insert(id, constant.clone());
                constant
            }
        };
        let holder = self.next_occurrence.alloc().map_err(|error| {
            InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::ResourceLimit,
                error.to_string(),
            ))
        })?;
        let mut footprint = BTreeSet::new();
        footprint.insert(constant.cell);
        Ok(ReferenceValue {
            target: ReferenceTarget::new(constant.cell, constant.allocation, footprint),
            mode: RefMode::Shared,
            loans: Vec::new(),
            holder,
            elements: Some(constant.elements.clone()),
            source: Some(SliceSource::whole(constant.cell, &constant.elements)),
            length: Some(constant.elements.len() as u64),
            element_ty: Some(self.u8_type_id()?),
        })
    }

    /// Charge bytes before allocating the backing cells. A large literal or
    /// service response can otherwise exceed the budget in a single MIR step.
    fn allocate_bytes(
        &mut self,
        allocation: AllocationId,
        bytes: &[u8],
    ) -> ExecResult<Vec<CellId>> {
        self.storage.check_cell_capacity(bytes.len())?;
        let ty = self.u8_type_id()?;
        let mut elements = Vec::new();
        elements
            .try_reserve_exact(bytes.len())
            .map_err(|_| InterpreterError::Limit(ExecutionLimit::Capacity))?;
        for byte in bytes {
            let cell = self.storage.allocate_cell(allocation, ty, true)?;
            self.storage.put(
                cell,
                RuntimeValue::Integer(IntegerValue::from_u128(IntType::U8, u128::from(*byte))),
            )?;
            self.trace.push(TraceEvent::Allocation {
                allocation,
                cell,
                ty,
            });
            elements.push(cell);
        }
        Ok(elements)
    }

    fn u8_type_id(&self) -> ExecResult<TypeId> {
        let Some(id) = self.program.prelude().u8_type else {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                "runtime prelude is missing the exact interned u8 type",
            )));
        };
        match self.types.get(id) {
            Some(TypeKind::Integer(IntType::U8)) => Ok(id),
            _ => Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                format!("runtime prelude u8 identity {id} is not an interned u8 type"),
            ))),
        }
    }

    fn ensure_vacant(&mut self, destination: &PlaceRef) -> ExecResult<()> {
        destination.require_writable()?;
        if !self.storage.is_live(destination.cell) {
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::StaleReference,
                format!("destination cell {} is not live", destination.cell),
            )));
        }
        let occupied = self
            .storage
            .cell(destination.cell)
            .map(|cell| cell.is_present())
            .unwrap_or(false);
        if occupied {
            if destination.temporary {
                // Lowering can reuse a compiler temporary as a loop-local call
                // destination without inserting an explicit overwrite drop.
                // Its previous value is compiler-owned, so discard it before
                // installing the new result. Source bindings never take this
                // path and keep the structured occupied-destination error.
                self.cleanup_cell(
                    destination.cell,
                    CleanupReason::AssignmentOverwrite,
                    false,
                    false,
                    &BTreeSet::new(),
                    Span::synthetic(),
                )?;
            } else {
                return Err(InterpreterError::Resource(ResourceError::new(
                    ResourceErrorKind::DestinationOccupied,
                    format!(
                        "destination cell {} already holds a value",
                        destination.cell
                    ),
                )));
            }
        }
        if !self.resource_checks {
            return Ok(());
        }
        if self
            .storage
            .cell(destination.cell)
            .map(|cell| cell.is_present())
            .unwrap_or(false)
        {
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::DestinationOccupied,
                format!(
                    "destination cell {} still holds a value after cleanup",
                    destination.cell
                ),
            )));
        }
        self.loans
            .check_access(&destination.footprint, true, &destination.authority)
            .map_err(InterpreterError::Resource)
    }

    /// Canonicalize a same-width integer value to the destination cell's
    /// declared integer type.
    ///
    /// Unsuffixed literals can reach the MIR as `i64` even when an aggregate
    /// field or local is declared `usize`. Both are 64-bit integers, so the
    /// canonical bits are unchanged; only the concrete type tag needs to match
    /// the cell. Wider/narrower mismatches are left intact so the numeric layer
    /// still reports a real conversion failure.
    fn adapt_integer_to_cell(&self, cell: CellId, value: RuntimeValue) -> RuntimeValue {
        let Some(target) =
            self.storage
                .cell(cell)
                .and_then(|entry| match self.types.get(entry.ty) {
                    Some(TypeKind::Integer(ty)) => Some(*ty),
                    _ => None,
                })
        else {
            return value;
        };
        let RuntimeValue::Integer(integer) = &value else {
            return value;
        };
        if integer.ty() == target || integer.ty().width() != target.width() {
            return value;
        }
        RuntimeValue::Integer(integer.reinterpret(target))
    }

    fn install_simple(
        &mut self,
        destination: &PlaceRef,
        value: RuntimeValue,
        span: Span,
    ) -> ExecResult<()> {
        self.ensure_vacant(destination)
            .map_err(|error| attach_resource_point(error, span))?;
        let value = self.adapt_integer_to_cell(destination.cell, value);
        self.storage
            .put(destination.cell, value)
            .map_err(InterpreterError::Resource)?;
        self.extend_authorized_targets(destination.cell, &destination.authority);
        self.note_source_cell_write(destination)?;
        self.trace.push(TraceEvent::CellWrite {
            cell: destination.cell,
        });
        self.debug_validate()?;
        Ok(())
    }

    /// Drop transport-level cells from every loan that authorized a move.
    ///
    /// A reference names a place, not a frozen snapshot of its contents. When
    /// the place is moved out, the transported components no longer live at
    /// the referenced target, so loans through that place must stop covering
    /// them. This lets the moved value be dropped or borrowed without a bogus
    /// external-survivor conflict.
    fn shrink_authorized_targets(
        &mut self,
        authority: &BTreeSet<LoanInstanceId>,
        access: &BTreeSet<CellId>,
        address: &BTreeSet<CellId>,
    ) {
        if authority.is_empty() {
            return;
        }
        for loan in self.loans.ancestor_closure(authority) {
            self.loans.remove_target_cells(loan, access);
            self.loans.remove_address_cells(loan, address);
        }
    }

    /// Extend every loan that authorizes a place to cover a newly installed
    /// value's components at that place.
    fn extend_authorized_targets(&mut self, cell: CellId, authority: &BTreeSet<LoanInstanceId>) {
        if !self.resource_checks || authority.is_empty() {
            return;
        }
        let mut access = self.storage.access_footprint(cell);
        access.remove(&cell);
        let mut address = self.storage.inline_footprint(cell);
        address.remove(&cell);
        for loan in self.loans.ancestor_closure(authority) {
            self.loans.add_target_cells(loan, &access);
            // The inline components require a stable address only if their
            // containing cell does. A loan of an array handle covers its
            // elements for access while allowing their allocation to grow.
            if self
                .loans
                .get(loan)
                .is_some_and(|grant| grant.address_requirements.contains(&cell))
            {
                self.loans.add_address_cells(loan, &address);
            }
            self.permissions.extend_delegation(loan, &access);
        }
    }

    fn relocation_conflicts(
        &self,
        cells: impl IntoIterator<Item = CellId>,
    ) -> (BTreeSet<CellId>, Vec<LoanInstanceId>) {
        if !self.resource_checks {
            return Default::default();
        }
        let region = cells
            .into_iter()
            .flat_map(|cell| self.storage.relocation_footprint(cell))
            .collect();
        let blocked = self.loans.loans_blocking_relocation(&region);
        (region, blocked)
    }

    fn move_place(
        &mut self,
        source: &PlaceRef,
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        source.require_writable()?;
        if source.cell == destination.cell {
            return Ok(());
        }
        if self.resource_checks
            && self
                .activations
                .iter()
                .any(|frame| frame.drop_receiver == Some(source.cell))
        {
            return Err(ResourceError::new(
                ResourceErrorKind::MoveBlockedByLoan,
                "cannot move an active destructor receiver",
            )
            .into());
        }
        self.ensure_vacant(destination)?;
        if !source.authority.is_empty() {
            // Moving a value out through a reference is a write to the
            // referent. Shared authority cannot transfer the value, and an
            // exclusive authority must not be suspended by a live child.
            self.check_access(source.cell, true, &source.authority)?;
        }
        let (relocation, mut blocked) = self.relocation_conflicts(source.footprint.iter().copied());
        if !blocked.is_empty() {
            let authorized = self.loans.ancestor_closure(&source.authority);
            blocked.retain(|loan| !authorized.contains(loan));
        }
        if !blocked.is_empty() {
            return Err(InterpreterError::Resource(
                ResourceError::new(
                    ResourceErrorKind::MoveBlockedByLoan,
                    format!(
                        "move of cell {} is blocked by loans {:?}",
                        source.cell, blocked
                    ),
                )
                .with_point(self.current_point()),
            ));
        }
        // Only a move through a reference can detach cells from loan targets.
        let vacated = (self.resource_checks && !source.authority.is_empty()).then(|| {
            let mut access = self.storage.access_footprint(source.cell);
            access.remove(&source.cell);
            let mut address = source.footprint.clone();
            address.remove(&source.cell);
            (access, address)
        });
        let value = self.take_and_relocate(source.cell, destination.allocation)?;
        let value = self.adapt_integer_to_cell(destination.cell, value);
        self.storage
            .put(destination.cell, value)
            .map_err(InterpreterError::Resource)?;
        if let Some((access, address)) = vacated {
            self.shrink_authorized_targets(&source.authority, &access, &address);
        }
        self.extend_authorized_targets(destination.cell, &destination.authority);
        self.note_source_cell_write(destination)?;
        // Moving the payload out through `*box` vacates the payload cell but
        // keeps its allocation alive: the Box handle still owns the slot and a
        // later store may restore the payload through it. The allocation ends
        // only when the handle itself is dropped or consumed by `unbox`.
        self.trace.push(TraceEvent::Move {
            from: source.cell,
            to: destination.cell,
            cells: relocation.iter().copied().collect(),
        });
        self.trace.push(TraceEvent::Relocation {
            cells: relocation.iter().copied().collect(),
        });
        let _ = span;
        self.debug_validate()?;
        Ok(())
    }

    fn vacate_emptied_aggregate(
        &mut self,
        index: usize,
        body: &TypedBody,
        place_id: PlaceId,
    ) -> ExecResult<()> {
        let Some(place) = body.place(place_id) else {
            return Ok(());
        };
        if place.projections.is_empty()
            || !matches!(
                place.projections.last(),
                Some(Projection::Field(_))
                    | Some(Projection::TupleField(_))
                    | Some(Projection::VariantPayload(_, _))
            )
        {
            return Ok(());
        }
        let base_cell = self.local_cell(index, place.base)?;
        let empty = match self.storage.value(base_cell) {
            Ok(RuntimeValue::Aggregate(aggregate))
                if matches!(aggregate.shape, AggregateShape::Tuple { .. }) =>
            {
                aggregate.components.iter().all(|component| {
                    !self
                        .storage
                        .cell(*component)
                        .is_some_and(|cell| cell.is_present())
                })
            }
            _ => false,
        };
        if empty {
            if let Some(RuntimeValue::Aggregate(aggregate)) = self.storage.clear(base_cell) {
                for component in aggregate.components {
                    self.storage.release_cell(component);
                }
            }
            self.trace.push(TraceEvent::CellWrite { cell: base_cell });
        }
        Ok(())
    }

    fn copy_place(
        &mut self,
        source: &PlaceRef,
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        self.ensure_vacant(destination)?;
        self.check_access(source.cell, false, &source.authority)?;
        let value = self.copy_value(source.cell, destination.allocation)?;
        let value = self.adapt_integer_to_cell(destination.cell, value);
        self.storage
            .put(destination.cell, value)
            .map_err(InterpreterError::Resource)?;
        self.note_source_cell_write(destination)?;
        self.trace.push(TraceEvent::CellRead { cell: source.cell });
        self.trace.push(TraceEvent::CellWrite {
            cell: destination.cell,
        });
        let _ = span;
        self.debug_validate()?;
        Ok(())
    }

    /// Destruction order and the recoverable child-loan failure of
    /// recombine_slices are observable. Keep these links even when we do
    /// not need concrete access, relocation or delegation checks.
    fn reference_dependency(
        &mut self,
        target: CellId,
        mode: RefMode,
        holder: ValueOccurrenceId,
        parents: &BTreeSet<LoanInstanceId>,
    ) -> ExecResult<LoanInstanceId> {
        Ok(self.loans.create(
            loan_origin(self.current_point()),
            mode,
            ConcreteFootprint::from_cells([target]),
            parents.clone(),
            holder,
            Vec::new(),
        )?)
    }

    fn borrow_place(
        &mut self,
        source: &PlaceRef,
        mode: RefMode,
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        self.ensure_vacant(destination)?;
        let (target_cell, target_allocation, elements, slice_source, length, element_ty) =
            if let Some(sequence) = &source.sequence {
                let target_cell = sequence
                    .cells
                    .first()
                    .copied()
                    .unwrap_or(sequence.handle_cell);
                let target_allocation = if sequence.cells.is_empty() {
                    self.storage
                        .cell(sequence.handle_cell)
                        .map(|entry| entry.allocation)
                        .unwrap_or(sequence.allocation)
                } else {
                    sequence.allocation
                };
                (
                    target_cell,
                    target_allocation,
                    Some(sequence.cells.clone()),
                    Some(sequence.source.clone()),
                    Some(sequence.cells.len() as u64),
                    Some(sequence.element_ty),
                )
            } else {
                (source.cell, source.allocation, None, None, None, None)
            };
        let holder = self.next_occurrence.alloc().map_err(|error| {
            InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::ResourceLimit,
                error.to_string(),
            ))
        })?;
        let (footprint, loans) = if self.resource_checks {
            let (footprint, loan) = self.checked_borrow(source, mode, target_allocation, holder)?;
            (footprint, vec![loan])
        } else if self.program.has_destructors()
            || (mode == RefMode::Exclusive && elements.is_some())
            || !source.authority.is_empty()
        {
            let loan = self.reference_dependency(target_cell, mode, holder, &source.authority)?;
            (Arc::default(), vec![loan])
        } else {
            (Arc::default(), Vec::new())
        };
        let reference = RuntimeValue::Reference(ReferenceValue {
            target: ReferenceTarget::new(target_cell, target_allocation, footprint),
            mode,
            loans,
            holder,
            elements,
            source: slice_source,
            length,
            element_ty,
        });
        self.storage
            .put(destination.cell, reference)
            .map_err(InterpreterError::Resource)?;
        self.trace.push(TraceEvent::CellWrite {
            cell: destination.cell,
        });
        let _ = span;
        self.debug_validate()?;
        Ok(())
    }

    fn checked_borrow(
        &mut self,
        source: &PlaceRef,
        mode: RefMode,
        target_allocation: AllocationId,
        holder: ValueOccurrenceId,
    ) -> ExecResult<(Arc<BTreeSet<CellId>>, LoanInstanceId)> {
        if mode == RefMode::Exclusive {
            source.require_writable()?;
        }
        let mut address_requirements = BTreeSet::new();
        let region = if let Some(sequence) = &source.sequence {
            let mut target_cells = BTreeSet::new();
            for cell in &sequence.cells {
                // A region view may cover a partially moved array. Vacant
                // member cells stay part of the region and its address
                // requirements, but only present members contribute an
                // access footprint; reading or moving a vacant member
                // through the resulting view still fails at the access
                // point.
                if self
                    .storage
                    .cell(*cell)
                    .map(|entry| entry.is_present())
                    .unwrap_or(false)
                {
                    target_cells.extend(self.storage.access_footprint(*cell));
                }
                address_requirements.extend(self.storage.inline_footprint(*cell));
            }
            if target_cells.is_empty() {
                // A zero-length sequence still needs a live descriptor and a
                // non-empty loan target. The handle cell names the view
                // without requiring any element address.
                target_cells.insert(sequence.handle_cell);
            }
            self.storage.region_for_cells(target_cells)
        } else {
            for cell in &source.footprint {
                self.storage.value(*cell).map_err(|_| {
                    InterpreterError::Resource(ResourceError::new(
                        ResourceErrorKind::UninitializedUse,
                        format!("cannot borrow uninitialized cell {cell}"),
                    ))
                })?;
            }
            address_requirements = source.footprint.clone();
            self.storage.borrow_region(source.cell)
        };
        let target_cells = region.cells;
        self.loans
            .check_borrow(&target_cells, mode, &source.authority)
            .map_err(InterpreterError::Resource)?;
        let target = LoanTarget {
            access: ConcreteFootprint::shared(target_cells.clone()),
            address_requirements,
        };
        let origin = loan_origin(self.current_point());
        let restoration = source
            .authority
            .iter()
            .map(|parent| RestorationObligation {
                parent: *parent,
                cells: target_cells.clone(),
            })
            .collect::<Vec<_>>();
        let loan = self.loans.create_for_target(
            origin,
            mode,
            target,
            source.authority.clone(),
            holder,
            restoration,
        )?;
        self.record_loan_site(loan, LoanOutput::Borrow);
        if source.sequence.is_some()
            || matches!(self.storage.value(source.cell), Ok(RuntimeValue::Array(_)))
            || matches!(
                self.types.get(source.ty),
                Some(TypeKind::InlineArray { .. })
            )
        {
            self.loans.mark_sequence(loan);
        }
        let mut lifetimes = region.allocations;
        if !lifetimes.contains(&target_allocation) {
            Arc::make_mut(&mut lifetimes).insert(target_allocation);
        }
        self.loans.set_lifetime_requirements(loan, lifetimes);
        let controller = source
            .authority
            .iter()
            .next()
            .map(|parent| Controller::Parent(*parent))
            .unwrap_or_else(|| {
                Controller::Root(
                    source
                        .sequence
                        .as_ref()
                        .map_or(source.cell, |s| s.handle_cell),
                )
            });
        self.permissions
            .grant_shared(loan, mode, controller, target_cells.clone());
        if self.trace.is_enabled() {
            self.trace.push(TraceEvent::BorrowCreated {
                loan,
                mode,
                cells: target_cells.iter().copied().collect(),
                parents: source.authority.iter().copied().collect(),
            });
        }
        Ok((target_cells, loan))
    }

    fn store(
        &mut self,
        index: usize,
        _body: &TypedBody,
        destination: LocalId,
        incoming: crate::mir::Operand,
        span: Span,
    ) -> ExecResult<()> {
        let cell = self.local_cell(index, destination)?;
        let value = match self.staged_stores.remove(&self.activations[index].id) {
            Some(value) => value,
            None => self.take_store_input(index, cell, incoming, span)?,
        };
        if self
            .storage
            .cell(cell)
            .is_some_and(|entry| entry.is_present())
        {
            self.cleanup_cell(
                cell,
                CleanupReason::AssignmentOverwrite,
                false,
                false,
                &BTreeSet::new(),
                span,
            )?;
        }
        self.check_access(cell, true, &BTreeSet::new())?;
        let value = self.adapt_integer_to_cell(cell, value);
        self.storage.put(cell, value)?;
        self.trace.push(TraceEvent::CellWrite { cell });
        self.debug_validate()
    }

    fn take_store_input(
        &mut self,
        index: usize,
        cell: CellId,
        incoming: crate::mir::Operand,
        span: Span,
    ) -> ExecResult<RuntimeValue> {
        let allocation = self
            .storage
            .cell(cell)
            .map(|entry| entry.allocation)
            .ok_or_else(|| {
                InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::InvalidIdentity,
                    format!("destination cell {cell} does not exist"),
                ))
            })?;
        let value = self.take_operand_value(index, incoming, allocation, span)?;
        if !self.storage.is_live(cell) {
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::StaleReference,
                format!("store destination cell {cell} is not live"),
            )));
        }
        Ok(value)
    }

    fn construct(
        &mut self,
        index: usize,
        kind: &AggregateKind,
        fields: &[crate::mir::Operand],
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        self.ensure_vacant(destination)?;
        match kind {
            AggregateKind::Tuple(types) => {
                if fields.len() != types.len() {
                    return Err(InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::TypeMismatch,
                        format!(
                            "tuple construction has {} field(s) but {} type(s)",
                            fields.len(),
                            types.len()
                        ),
                    )));
                }
                let shape = AggregateShape::Tuple {
                    element_types: types
                        .iter()
                        .map(|ty| {
                            self.types
                                .substitute(*ty, &self.activations[index].bindings)
                        })
                        .collect(),
                };
                self.construct_aggregate(shape, fields, index, destination, span)
            }
            AggregateKind::Record(definition) => {
                let layout = self.program.layouts.record(*definition).ok_or_else(|| {
                    InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::InvalidLayout,
                        format!("record {definition} has no runtime layout"),
                    ))
                })?;
                if fields.len() != layout.fields.len() {
                    return Err(InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::TypeMismatch,
                        format!(
                            "record {definition} expects {} field(s), got {}",
                            layout.fields.len(),
                            fields.len()
                        ),
                    )));
                }
                let shape = self.record_shape(layout, destination.ty)?;
                self.construct_aggregate(shape, fields, index, destination, span)
            }
            AggregateKind::Variant(variant, arity) => {
                let layout = self.program.layouts.variant(*variant).ok_or_else(|| {
                    InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::InvalidLayout,
                        format!("variant {variant} has no runtime layout"),
                    ))
                })?;
                if fields.len() != *arity as usize || layout.payload.len() != *arity as usize {
                    return Err(InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::TypeMismatch,
                        format!("variant {variant} payload arity does not match"),
                    )));
                }
                let bindings = self.layout_bindings(destination.ty)?;
                let shape = AggregateShape::Variant {
                    variant: *variant,
                    payload_types: layout
                        .payload
                        .iter()
                        .map(|ty| self.types.substitute(*ty, &bindings))
                        .collect(),
                };
                self.construct_aggregate(shape, fields, index, destination, span)
            }
            AggregateKind::InlineArray { element, length } => {
                if fields.len() as u64 != *length {
                    return Err(InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::TypeMismatch,
                        format!(
                            "inline array expects {length} element(s), got {}",
                            fields.len()
                        ),
                    )));
                }
                let element = self
                    .types
                    .substitute(*element, &self.activations[index].bindings);
                let shape = AggregateShape::InlineArray {
                    element,
                    length: *length,
                };
                self.construct_aggregate(shape, fields, index, destination, span)
            }
            AggregateKind::Box(payload_ty) => {
                if fields.len() != 1 {
                    return Err(InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::TypeMismatch,
                        "box construction expects exactly one field",
                    )));
                }
                let payload_ty = self
                    .types
                    .substitute(*payload_ty, &self.activations[index].bindings);
                let payload_allocation = self
                    .storage
                    .allocate_allocation(AllocationKind::BoxPayload, Some(destination.cell))?;
                let payload_cell =
                    self.storage
                        .allocate_cell(payload_allocation, payload_ty, true)?;
                self.trace.push(TraceEvent::Allocation {
                    allocation: payload_allocation,
                    cell: payload_cell,
                    ty: payload_ty,
                });
                let value = self.take_operand_value(index, fields[0], payload_allocation, span)?;
                if self
                    .storage
                    .cell(payload_cell)
                    .map(|entry| entry.is_present())
                    .unwrap_or(false)
                {
                    return Err(InterpreterError::Resource(ResourceError::new(
                        ResourceErrorKind::DestinationOccupied,
                        format!("box payload cell {payload_cell} is initialized twice"),
                    )));
                }
                self.storage
                    .put(payload_cell, value)
                    .map_err(InterpreterError::Resource)?;
                self.storage
                    .put(
                        destination.cell,
                        RuntimeValue::Box(BoxHandle {
                            allocation: payload_allocation,
                            payload: payload_cell,
                            payload_ty,
                        }),
                    )
                    .map_err(InterpreterError::Resource)?;
                self.trace.push(TraceEvent::CellWrite {
                    cell: destination.cell,
                });
                self.debug_validate()?;
                Ok(())
            }
            AggregateKind::Array { element } => {
                let element = self
                    .types
                    .substitute(*element, &self.activations[index].bindings);
                let allocation = self
                    .storage
                    .allocate_allocation(AllocationKind::ArrayBacking, Some(destination.cell))?;
                let mut elements = Vec::with_capacity(fields.len());
                for field in fields {
                    let value = self.take_operand_value(index, *field, allocation, span)?;
                    let cell = self.storage.allocate_cell(allocation, element, true)?;
                    self.trace.push(TraceEvent::Allocation {
                        allocation,
                        cell,
                        ty: element,
                    });
                    self.storage
                        .put(cell, value)
                        .map_err(InterpreterError::Resource)?;
                    elements.push(cell);
                }
                let length = elements.len() as u64;
                self.storage
                    .put(
                        destination.cell,
                        RuntimeValue::Array(ArrayHandle {
                            allocation,
                            elements,
                            element_ty: element,
                            capacity: length,
                        }),
                    )
                    .map_err(InterpreterError::Resource)?;
                self.trace.push(TraceEvent::ArrayAllocation {
                    allocation,
                    handle: destination.cell,
                    length,
                    capacity: length,
                });
                self.trace.push(TraceEvent::CellWrite {
                    cell: destination.cell,
                });
                self.debug_validate()?;
                Ok(())
            }
            AggregateKind::ClosureEnvironment { body: closure_body } => {
                self.construct_closure(*closure_body, fields, index, destination, span)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn construct_closure(
        &mut self,
        body_id: BodyId,
        fields: &[crate::mir::Operand],
        index: usize,
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        let closure_body = self.program.body(body_id).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::UnknownBody,
                format!("closure environment names unknown body {body_id}"),
            ))
        })?;
        if closure_body.kind != crate::mir::BodyKind::Closure {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                format!("closure environment body {body_id} is not a closure"),
            )));
        }
        let mut cells = Vec::with_capacity(fields.len());
        for field in fields {
            let field_ty = match field {
                crate::mir::Operand::Local(local) => self
                    .storage
                    .cell(self.local_cell(index, *local)?)
                    .map(|c| c.ty),
                crate::mir::Operand::Constant(constant) => self.constant_type_id(*constant),
            }
            .ok_or_else(|| {
                InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::TypeMismatch,
                    "closure capture has no concrete type",
                ))
            })?;
            let value = self.take_operand_value(index, *field, destination.allocation, span)?;
            let cell = self
                .storage
                .allocate_cell(destination.allocation, field_ty, true)?;
            self.trace.push(TraceEvent::Allocation {
                allocation: destination.allocation,
                cell,
                ty: field_ty,
            });
            self.storage
                .put(cell, value)
                .map_err(InterpreterError::Resource)?;
            cells.push(cell);
        }
        self.storage
            .put(
                destination.cell,
                RuntimeValue::Closure {
                    bindings: self.activations[index].bindings.clone(),
                    body: body_id,
                    fields: cells,
                },
            )
            .map_err(InterpreterError::Resource)?;
        self.trace.push(TraceEvent::CellWrite {
            cell: destination.cell,
        });
        self.debug_validate()?;
        Ok(())
    }

    fn constant_type_id(&self, id: ConstantId) -> Option<TypeId> {
        self.program.constants.get(id)?.type_id(&self.types)
    }

    fn construct_aggregate(
        &mut self,
        shape: AggregateShape,
        fields: &[crate::mir::Operand],
        index: usize,
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        let types = shape.component_types().map_err(|error| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                error.to_string(),
            ))
        })?;
        let mut components = Vec::with_capacity(types.len());
        for (field, ty) in fields.iter().zip(types.iter()) {
            let value = self.take_operand_value(index, *field, destination.allocation, span)?;
            let cell = self
                .storage
                .allocate_cell(destination.allocation, *ty, true)?;
            self.trace.push(TraceEvent::Allocation {
                allocation: destination.allocation,
                cell,
                ty: *ty,
            });
            let value = self.adapt_integer_to_cell(cell, value);
            self.storage
                .put(cell, value)
                .map_err(InterpreterError::Resource)?;
            components.push(cell);
        }
        self.storage
            .put(
                destination.cell,
                Storage::aggregate_value(shape, components),
            )
            .map_err(InterpreterError::Resource)?;
        self.trace.push(TraceEvent::CellWrite {
            cell: destination.cell,
        });
        self.debug_validate()?;
        Ok(())
    }

    fn take_operand_value(
        &mut self,
        index: usize,
        operand: crate::mir::Operand,
        destination_allocation: AllocationId,
        span: Span,
    ) -> ExecResult<RuntimeValue> {
        match operand {
            crate::mir::Operand::Constant(constant) => self.constant_value(constant),
            crate::mir::Operand::Local(local) => {
                let cell = self.local_cell(index, local)?;
                if !self.storage.is_live(cell) {
                    return Err(InterpreterError::Resource(ResourceError::new(
                        ResourceErrorKind::StaleReference,
                        format!("operand local {local} is not live"),
                    )));
                }
                // A void value occupies no storage. A call whose result type is
                // void leaves its destination cell vacant, but lowering may
                // still store that local as the unit value (for example when a
                // void-returning closure call is bound). Reading such a local is
                // the unit move, not a use-after-move.
                let local_is_void = self
                    .storage
                    .cell(cell)
                    .and_then(|cell| self.types.get(cell.ty))
                    .is_some_and(|kind| matches!(kind, TypeKind::Void));
                let local_is_present = self
                    .storage
                    .cell(cell)
                    .map(|entry| entry.is_present())
                    .unwrap_or(false);
                if local_is_void && !local_is_present {
                    return Ok(RuntimeValue::Unit);
                }
                let (_, blocked) = self.relocation_conflicts([cell]);
                if !blocked.is_empty() {
                    return Err(InterpreterError::Resource(
                        ResourceError::new(
                            ResourceErrorKind::MoveBlockedByLoan,
                            format!("consuming local {local} is blocked by loans {blocked:?}"),
                        )
                        .with_point(self.current_point()),
                    ));
                }
                self.take_and_relocate(cell, destination_allocation)
                    .map_err(|error| attach_resource_point(error, span))
            }
        }
    }

    /// Take one prepared call argument and enforce its passing convention.
    ///
    /// A `vacant` marker is parameter-contract metadata, not a value modifier:
    /// the operand is still the caller's exclusive reference and must be moved
    /// into the parameter exactly like `&mut` argument passing.
    fn take_argument_value(
        &mut self,
        index: usize,
        argument: &crate::mir::CallArgument,
        parameter_allocation: AllocationId,
        span: Span,
    ) -> ExecResult<RuntimeValue> {
        let value = self.take_operand_value(index, argument.operand, parameter_allocation, span)?;
        match argument.convention {
            ArgumentConvention::Reference(mode) => {
                if let RuntimeValue::Reference(reference) = &value {
                    if reference.mode != mode {
                        return Err(InterpreterError::Runtime(RuntimeError::new(
                            RuntimeErrorKind::TypeMismatch,
                            format!(
                                "reference argument mode {:?} does not match {:?}",
                                reference.mode, mode
                            ),
                        )));
                    }
                }
            }
            ArgumentConvention::Vacant => match &value {
                RuntimeValue::Reference(reference) if reference.mode == RefMode::Exclusive => {}
                _ => {
                    return Err(InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::TypeMismatch,
                        "vacant argument expects an exclusive reference operand",
                    )))
                }
            },
            ArgumentConvention::Value | ArgumentConvention::CallableEnvironment => {}
        }
        Ok(value)
    }

    fn take_and_relocate(
        &mut self,
        source_cell: CellId,
        destination_allocation: AllocationId,
    ) -> ExecResult<RuntimeValue> {
        let value = self.storage.take(source_cell)?;
        self.relocate_value(value, destination_allocation)
    }

    fn relocate_value(
        &mut self,
        value: RuntimeValue,
        destination_allocation: AllocationId,
    ) -> ExecResult<RuntimeValue> {
        match value {
            RuntimeValue::Aggregate(aggregate) => {
                let types = aggregate.shape.component_types().map_err(|error| {
                    InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::InvalidLayout,
                        error.to_string(),
                    ))
                })?;
                if types.len() != aggregate.components.len() {
                    return Err(InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::InvalidLayout,
                        "aggregate component list does not match its shape",
                    )));
                }
                let mut components = Vec::with_capacity(aggregate.components.len());
                for (old_cell, ty) in aggregate.components.iter().zip(types.iter()) {
                    let present = self
                        .storage
                        .cell(*old_cell)
                        .map(|cell| cell.is_present())
                        .unwrap_or(false);
                    let relocated = if present {
                        let child = self.storage.take(*old_cell)?;
                        Some(self.relocate_value(child, destination_allocation)?)
                    } else {
                        None
                    };
                    let new_cell = self
                        .storage
                        .allocate_cell(destination_allocation, *ty, true)?;
                    self.trace.push(TraceEvent::Allocation {
                        allocation: destination_allocation,
                        cell: new_cell,
                        ty: *ty,
                    });
                    if let Some(value) = relocated {
                        self.storage
                            .put(new_cell, value)
                            .map_err(InterpreterError::Resource)?;
                    }
                    self.storage.release_cell(*old_cell);
                    components.push(new_cell);
                }
                Ok(Storage::aggregate_value(aggregate.shape, components))
            }
            RuntimeValue::Closure {
                body,
                fields,
                bindings,
            } => {
                let mut relocated_fields = Vec::with_capacity(fields.len());
                for old_cell in fields {
                    let ty = self
                        .storage
                        .cell(old_cell)
                        .map(|cell| cell.ty)
                        .ok_or_else(|| {
                            InterpreterError::Runtime(RuntimeError::new(
                                RuntimeErrorKind::InvalidIdentity,
                                format!("closure capture cell {old_cell} does not exist"),
                            ))
                        })?;
                    let present = self
                        .storage
                        .cell(old_cell)
                        .map(|cell| cell.is_present())
                        .unwrap_or(false);
                    let relocated = if present {
                        let child = self.storage.take(old_cell)?;
                        Some(self.relocate_value(child, destination_allocation)?)
                    } else {
                        None
                    };
                    let new_cell = self
                        .storage
                        .allocate_cell(destination_allocation, ty, true)?;
                    self.trace.push(TraceEvent::Allocation {
                        allocation: destination_allocation,
                        cell: new_cell,
                        ty,
                    });
                    if let Some(value) = relocated {
                        self.storage
                            .put(new_cell, value)
                            .map_err(InterpreterError::Resource)?;
                    }
                    self.storage.release_cell(old_cell);
                    relocated_fields.push(new_cell);
                }
                Ok(RuntimeValue::Closure {
                    bindings,
                    body,
                    fields: relocated_fields,
                })
            }
            other => Ok(other),
        }
    }

    fn copy_value(
        &mut self,
        source_cell: CellId,
        destination_allocation: AllocationId,
    ) -> ExecResult<RuntimeValue> {
        let value = self.storage.value(source_cell)?;
        match value {
            RuntimeValue::Integer(value) => Ok(RuntimeValue::Integer(*value)),
            RuntimeValue::Float(value) => Ok(RuntimeValue::Float(*value)),
            RuntimeValue::ForeignHandle(bits) => Ok(RuntimeValue::ForeignHandle(*bits)),
            RuntimeValue::Bool(value) => Ok(RuntimeValue::Bool(*value)),
            RuntimeValue::Unit => Ok(RuntimeValue::Unit),
            RuntimeValue::Bytes(bytes) => Ok(RuntimeValue::Bytes(bytes.clone())),
            RuntimeValue::Atomic(_) | RuntimeValue::Shared(_) | RuntimeValue::Claim(_) => {
                Err(ResourceError::new(
                    ResourceErrorKind::ExclusiveConflict,
                    "an atomic cell or a shared package handle cannot be copied",
                )
                .into())
            }
            RuntimeValue::Task(_) | RuntimeValue::TaskGroup(_) => {
                Err(InterpreterError::Resource(ResourceError::new(
                    ResourceErrorKind::ExclusiveConflict,
                    "a task handle cannot be copied",
                )))
            }
            RuntimeValue::Box(_) => Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::ExclusiveConflict,
                "a Box handle is not copyable",
            ))),
            RuntimeValue::Array(_) => Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::ExclusiveConflict,
                "an Array handle is not copyable",
            ))),
            RuntimeValue::Matrix(_) => Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::ExclusiveConflict,
                "a Matrix handle is not copyable",
            ))),
            RuntimeValue::RowView(_) => Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::ExclusiveConflict,
                "a RowView is not copyable",
            ))),
            RuntimeValue::Closure {
                body,
                fields,
                bindings,
            } => {
                let body = *body;
                let bindings = bindings.clone();
                let old_fields = fields.clone();
                let mut copied_fields = Vec::with_capacity(old_fields.len());
                for old_cell in old_fields {
                    let ty = self
                        .storage
                        .cell(old_cell)
                        .map(|cell| cell.ty)
                        .ok_or_else(|| {
                            InterpreterError::Runtime(RuntimeError::new(
                                RuntimeErrorKind::InvalidIdentity,
                                format!("closure capture cell {old_cell} does not exist"),
                            ))
                        })?;
                    let present = self
                        .storage
                        .cell(old_cell)
                        .map(|cell| cell.is_present())
                        .unwrap_or(false);
                    let copied = if present {
                        Some(self.copy_value(old_cell, destination_allocation)?)
                    } else {
                        None
                    };
                    let new_cell = self
                        .storage
                        .allocate_cell(destination_allocation, ty, true)?;
                    self.trace.push(TraceEvent::Allocation {
                        allocation: destination_allocation,
                        cell: new_cell,
                        ty,
                    });
                    if let Some(value) = copied {
                        self.storage
                            .put(new_cell, value)
                            .map_err(InterpreterError::Resource)?;
                    }
                    copied_fields.push(new_cell);
                }
                Ok(RuntimeValue::Closure {
                    bindings,
                    body,
                    fields: copied_fields,
                })
            }
            RuntimeValue::GeneratorFrame { .. } => {
                Err(InterpreterError::Resource(ResourceError::new(
                    ResourceErrorKind::ExclusiveConflict,
                    "a generator frame is not copyable",
                )))
            }
            RuntimeValue::Reference(reference) => match reference.mode {
                RefMode::Shared => {
                    let holder = self.next_occurrence.alloc().map_err(|error| {
                        InterpreterError::Resource(ResourceError::new(
                            ResourceErrorKind::ResourceLimit,
                            error.to_string(),
                        ))
                    })?;
                    for loan in &reference.loans {
                        self.loans.add_holder(*loan, holder)?;
                    }
                    Ok(RuntimeValue::Reference(ReferenceValue {
                        target: reference.target.clone(),
                        mode: reference.mode,
                        loans: reference.loans.clone(),
                        holder,
                        elements: reference.elements.clone(),
                        source: reference.source.clone(),
                        length: reference.length,
                        element_ty: reference.element_ty,
                    }))
                }
                RefMode::Exclusive => Err(InterpreterError::Resource(ResourceError::new(
                    ResourceErrorKind::ExclusiveConflict,
                    "an exclusive reference cannot be copied",
                ))),
            },
            RuntimeValue::Aggregate(aggregate) => {
                if self.program.destructor(&aggregate.shape).is_some() {
                    return Err(ResourceError::new(
                        ResourceErrorKind::ExclusiveConflict,
                        "a value with a user destructor cannot be copied",
                    )
                    .into());
                }
                let types = aggregate.shape.component_types().map_err(|error| {
                    InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::InvalidLayout,
                        error.to_string(),
                    ))
                })?;
                if types.len() != aggregate.components.len() {
                    return Err(InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::InvalidLayout,
                        "aggregate component list does not match its shape",
                    )));
                }
                let shape = aggregate.shape.clone();
                let old_components = aggregate.components.clone();
                let mut components = Vec::with_capacity(old_components.len());
                for (old_cell, ty) in old_components.iter().zip(types.iter()) {
                    let present = self
                        .storage
                        .cell(*old_cell)
                        .map(|cell| cell.is_present())
                        .unwrap_or(false);
                    let copied = if present {
                        Some(self.copy_value(*old_cell, destination_allocation)?)
                    } else {
                        None
                    };
                    let new_cell = self
                        .storage
                        .allocate_cell(destination_allocation, *ty, true)?;
                    self.trace.push(TraceEvent::Allocation {
                        allocation: destination_allocation,
                        cell: new_cell,
                        ty: *ty,
                    });
                    if let Some(value) = copied {
                        self.storage
                            .put(new_cell, value)
                            .map_err(InterpreterError::Resource)?;
                    }
                    components.push(new_cell);
                }
                Ok(Storage::aggregate_value(shape, components))
            }
        }
    }

    fn cleanup_cell(
        &mut self,
        cell: CellId,
        reason: CleanupReason,
        end_storage: bool,
        allow_external_survivor: bool,
        authorized: &BTreeSet<LoanInstanceId>,
        span: Span,
    ) -> ExecResult<()> {
        if !self.storage.is_live(cell) {
            return Ok(());
        }
        let present = self
            .storage
            .cell(cell)
            .map(|entry| entry.is_present())
            .unwrap_or(false);
        if present {
            if let Some(snapshot) = self.frame_snapshot_at(cell)? {
                if !snapshot.completed {
                    self.cleanup_generator_frame(
                        &snapshot,
                        false,
                        allow_external_survivor,
                        authorized,
                        reason,
                        span,
                    )?;
                } else {
                    self.storage.release_allocation(snapshot.allocation);
                }
                self.storage.clear(cell);
                self.trace.push(TraceEvent::Cleanup { cell, reason });
                if end_storage {
                    self.storage.mark_dead(cell);
                } else {
                    let _ = self.storage.mark_live(cell);
                }
                self.debug_validate_optional();
                return Ok(());
            }
        }
        self.end_cleanup_loans(&[cell], authorized, allow_external_survivor)?;

        enum Task {
            Visit(CellId),
            Finish(CellId),
            Release(AllocationId),
        }

        let mut stack = vec![Task::Visit(cell)];
        while let Some(task) = stack.pop() {
            match task {
                Task::Visit(current) => {
                    if !self.storage.is_live(current) {
                        continue;
                    }
                    let value = match self.storage.clear(current) {
                        Some(value) => value,
                        None => {
                            stack.push(Task::Finish(current));
                            continue;
                        }
                    };
                    self.trace.push(TraceEvent::Cleanup {
                        cell: current,
                        reason,
                    });
                    match value {
                        RuntimeValue::Reference(reference) if !self.resource_checks => {
                            self.end_reference(reference.holder, &reference.loans);
                            stack.push(Task::Finish(current));
                        }
                        RuntimeValue::Shared(group) => {
                            self.release_group(group, reason, span)?;
                            stack.push(Task::Finish(current));
                        }
                        RuntimeValue::Claim(_) => {
                            return Err(ResourceError::new(
                                ResourceErrorKind::ExclusiveConflict,
                                "a live package claim must be published before cleanup",
                            )
                            .into())
                        }
                        RuntimeValue::Task(_) | RuntimeValue::TaskGroup(_) => {
                            return Err(InterpreterError::Resource(ResourceError::new(
                                ResourceErrorKind::ExternalSurvivor,
                                "a task handle must be joined before it is dropped",
                            )));
                        }
                        RuntimeValue::Aggregate(aggregate) => {
                            stack.push(Task::Finish(current));
                            for component in aggregate.components.iter().rev() {
                                stack.push(Task::Visit(*component));
                            }
                        }
                        RuntimeValue::Box(handle) => {
                            stack.push(Task::Finish(current));
                            stack.push(Task::Release(handle.allocation));
                            stack.push(Task::Visit(handle.payload));
                        }
                        RuntimeValue::Array(handle) => {
                            stack.push(Task::Finish(current));
                            stack.push(Task::Release(handle.allocation));
                            for element in handle.elements.iter().rev() {
                                stack.push(Task::Visit(*element));
                            }
                        }
                        RuntimeValue::Matrix(matrix) => {
                            self.matrix_locations.remove(&matrix.source);
                            self.domains.release(matrix.source);
                            stack.push(Task::Finish(current));
                            stack.push(Task::Release(matrix.allocation));
                            for element in matrix.elements.iter().rev() {
                                stack.push(Task::Visit(*element));
                            }
                        }
                        RuntimeValue::RowView(view) => {
                            for dependency in &view.dependencies {
                                if Arc::strong_count(dependency) == 1 {
                                    self.end_reference(dependency.holder, &dependency.loans);
                                }
                            }
                            if let Some(table) = view.layout.table() {
                                stack.push(Task::Release(table));
                            }
                            stack.push(Task::Finish(current));
                        }
                        RuntimeValue::Closure { fields, .. } => {
                            stack.push(Task::Finish(current));
                            for field in fields.iter().rev() {
                                stack.push(Task::Visit(*field));
                            }
                        }
                        RuntimeValue::GeneratorFrame {
                            bindings,
                            body,
                            state,
                            locals,
                            completed,
                            active_scopes,
                            outward_loans,
                            allocation,
                            ..
                        } => {
                            let snapshot = FrameSnapshot {
                                bindings,
                                body,
                                state,
                                locals,
                                completed,
                                active_scopes,
                                outward_loans,
                                allocation,
                            };
                            if !snapshot.completed {
                                self.cleanup_generator_frame(
                                    &snapshot,
                                    false,
                                    allow_external_survivor,
                                    authorized,
                                    reason,
                                    span,
                                )?;
                            } else {
                                self.storage.release_allocation(snapshot.allocation);
                            }
                            stack.push(Task::Finish(current));
                        }
                        _ => {
                            stack.push(Task::Finish(current));
                        }
                    }
                }
                Task::Finish(current) => {
                    if current == cell {
                        self.storage.mark_dead(current);
                    } else {
                        self.storage.release_cell(current);
                    }
                }
                Task::Release(allocation) => {
                    self.storage.release_allocation(allocation);
                }
            }
        }

        if !end_storage {
            // A Drop destroys the value but leaves the selected slot live.
            let _ = self.storage.mark_live(cell);
        }
        let _ = span;
        self.debug_validate_optional();
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn execute_intrinsic(
        &mut self,
        caller_index: usize,
        body: &TypedBody,
        intrinsic: IntrinsicId,
        arguments: &[crate::mir::CallArgument],
        destination: PlaceId,
        continuation: BlockId,
        type_arguments: &[TypeId],
        span: Span,
    ) -> ExecResult<()> {
        let Some(kind) = self.intrinsic_kind(intrinsic) else {
            return Err(InterpreterError::Unsupported(UnsupportedFeature::Intrinsic));
        };
        let destination = self.resolve_place(body, caller_index, destination)?;
        if destination.sequence.is_some() {
            return Err(RuntimeError::new(
                RuntimeErrorKind::InvalidProjection,
                "a subslice is not a call result cell",
            )
            .into());
        }
        match kind {
            IntrinsicKind::AtomicNew
            | IntrinsicKind::AtomicLoad
            | IntrinsicKind::AtomicStore
            | IntrinsicKind::AtomicExchange
            | IntrinsicKind::AtomicCompareExchange
            | IntrinsicKind::AtomicFetchAdd
            | IntrinsicKind::AtomicFetchSub => {
                self.execute_atomic(kind, caller_index, arguments, &destination, span)?;
            }
            IntrinsicKind::SharedNew
            | IntrinsicKind::SharedRetain
            | IntrinsicKind::SharedTryClaim
            | IntrinsicKind::ClaimMut
            | IntrinsicKind::SharedPublish
            | IntrinsicKind::SharedRelease => {
                self.execute_shared(
                    kind,
                    caller_index,
                    arguments,
                    &destination,
                    type_arguments,
                    span,
                )?;
            }
            IntrinsicKind::Abort => {
                return Err(InterpreterError::Abort {
                    reason: AbortReason::new(AbortReasonKind::SourceAbort, "source abort"),
                    span,
                })
            }
            IntrinsicKind::FfiIsNull => {
                let [arg] = arguments else {
                    return Err(RuntimeError::new(
                        RuntimeErrorKind::TypeMismatch,
                        "ffi_is_null requires a handle",
                    )
                    .into());
                };
                let RuntimeValue::ForeignHandle(bits) =
                    self.take_intrinsic_argument(caller_index, arg, span)?
                else {
                    return Err(RuntimeError::new(
                        RuntimeErrorKind::TypeMismatch,
                        "expected an opaque handle",
                    )
                    .into());
                };
                self.install_simple(&destination, RuntimeValue::Bool(bits == 0), span)?;
            }
            IntrinsicKind::BitCast => {
                let invalid = || {
                    InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::TypeMismatch,
                        "invalid numeric bit_cast",
                    ))
                };
                let ([arg], [_, target]) = (arguments, type_arguments) else {
                    return Err(invalid());
                };
                let bits = match self.take_intrinsic_argument(caller_index, arg, span)? {
                    RuntimeValue::Float(v) => v.bits(),
                    RuntimeValue::Integer(v) => v.bits(),
                    _ => return Err(invalid()),
                };
                let result = match self.types.get(*target) {
                    Some(TypeKind::Integer(i)) => {
                        RuntimeValue::Integer(IntegerValue::from_bits(*i, bits.into()))
                    }
                    Some(TypeKind::Float(crate::types::FloatType::F32)) => {
                        RuntimeValue::Float(FloatValue::from_f32_bits(bits as u32))
                    }
                    Some(TypeKind::Float(crate::types::FloatType::F64)) => {
                        RuntimeValue::Float(FloatValue::from_f64_bits(bits))
                    }
                    _ => return Err(invalid()),
                };

                self.install_simple(&destination, result, span)?;
            }
            IntrinsicKind::Array => {
                let element = self
                    .intrinsic_element_type(destination.ty, type_arguments)
                    .ok_or_else(|| {
                        InterpreterError::Runtime(RuntimeError::new(
                            RuntimeErrorKind::TypeMismatch,
                            "array construction needs an element type",
                        ))
                    })?;
                self.ensure_vacant(&destination)
                    .map_err(|error| attach_resource_point(error, span))?;
                let allocation = self
                    .storage
                    .allocate_allocation(AllocationKind::ArrayBacking, Some(destination.cell))?;
                self.storage
                    .put(
                        destination.cell,
                        RuntimeValue::Array(ArrayHandle {
                            allocation,
                            elements: Vec::new(),
                            element_ty: element,
                            capacity: 0,
                        }),
                    )
                    .map_err(InterpreterError::Resource)?;
                self.trace.push(TraceEvent::ArrayAllocation {
                    allocation,
                    handle: destination.cell,
                    length: 0,
                    capacity: 0,
                });
                self.trace.push(TraceEvent::CellWrite {
                    cell: destination.cell,
                });
                self.debug_validate()?;
            }
            IntrinsicKind::Len => {
                let argument = arguments.first().ok_or_else(|| {
                    InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::TypeMismatch,
                        "len expects one argument",
                    ))
                })?;
                let length = self.take_len_argument(caller_index, argument, span)?;

                self.install_simple(
                    &destination,
                    RuntimeValue::Integer(IntegerValue::from_u128(IntType::Usize, length as u128)),
                    span,
                )?;
            }
            IntrinsicKind::Push => {
                self.push_intrinsic(caller_index, arguments, span)?;
            }
            IntrinsicKind::Remove => {
                self.remove_intrinsic(caller_index, arguments, &destination, span)?;
            }
            IntrinsicKind::Clear => {
                self.clear_intrinsic(caller_index, arguments, span)?;
            }
            IntrinsicKind::Boxed => {
                self.boxed_intrinsic(caller_index, arguments, &destination, type_arguments, span)?;
            }
            IntrinsicKind::Unbox => {
                self.unbox_intrinsic(caller_index, arguments, &destination, span)?;
            }
            IntrinsicKind::MatrixFromValues => {
                self.matrix_from_values_intrinsic(
                    caller_index,
                    body,
                    arguments,
                    &destination,
                    span,
                )?;
            }
            IntrinsicKind::MatrixRows => {
                self.matrix_rows_intrinsic(caller_index, body, arguments, &destination, span)?;
            }
            IntrinsicKind::RowCount => {
                let count = self.row_metadata_intrinsic(caller_index, arguments, span, true)?;
                self.install_simple(
                    &destination,
                    RuntimeValue::Integer(IntegerValue::from_u128(IntType::Usize, count as u128)),
                    span,
                )?;
            }
            IntrinsicKind::ColumnCount => {
                let count = self.row_metadata_intrinsic(caller_index, arguments, span, false)?;
                self.install_simple(
                    &destination,
                    RuntimeValue::Integer(IntegerValue::from_u128(IntType::Usize, count as u128)),
                    span,
                )?;
            }
            IntrinsicKind::SplitRows => {
                self.split_rows_intrinsic(caller_index, arguments, &destination, span)?;
            }
            IntrinsicKind::SplitAt => {
                self.split_at_intrinsic(caller_index, arguments, &destination, span)?;
            }
            IntrinsicKind::RecombineSlices => {
                self.recombine_slices_intrinsic(caller_index, arguments, &destination, span)?;
            }
            IntrinsicKind::TakeRow => {
                self.take_row_intrinsic(caller_index, arguments, &destination, span)?;
            }
            IntrinsicKind::AppendRows => {
                self.append_rows_intrinsic(caller_index, arguments, span)?;
            }
            IntrinsicKind::TryRowLayout => {
                self.try_row_layout_intrinsic(caller_index, arguments, &destination, span)?;
            }
            IntrinsicKind::ElementMut => {
                self.element_mut_intrinsic(caller_index, arguments, &destination, span)?;
            }
            IntrinsicKind::RecombineRows => {
                self.recombine_rows_intrinsic(caller_index, arguments, &destination, span)?;
            }
            IntrinsicKind::ParseI64 => {
                self.parse_i64_intrinsic(caller_index, arguments, &destination, span)?;
            }
            IntrinsicKind::HostExchange => {
                self.host_exchange(caller_index, arguments, &destination, span)?;
            }
            IntrinsicKind::RequestCancel | IntrinsicKind::CancelRequested => {
                self.cancel_intrinsic(kind, caller_index, arguments, &destination, span)?;
            }
            IntrinsicKind::TaskGroupNew => {
                self.create_task_group(caller_index, &destination, span)?;
            }
            IntrinsicKind::TaskGroupWait => {
                if !self.join_group(caller_index, arguments, span)? {
                    return Ok(());
                }
            }
            _ => return Err(InterpreterError::Unsupported(UnsupportedFeature::Intrinsic)),
        }
        if matches!(self.types.get(destination.ty), Some(TypeKind::Void)) {
            self.install_unit_result(&destination, span)?;
        }
        self.activations[caller_index].point = ProgramPoint::new(continuation, 0);
        Ok(())
    }

    fn intrinsic_element_type(
        &self,
        result_ty: TypeId,
        type_arguments: &[TypeId],
    ) -> Option<TypeId> {
        type_arguments
            .first()
            .copied()
            .or_else(|| match self.types.get(result_ty)? {
                TypeKind::Nominal { arguments, .. } => arguments.first().copied(),
                _ => None,
            })
    }

    fn validate_reference(&self, reference: &ReferenceValue) -> ExecResult<()> {
        if self.resource_checks {
            for loan in &reference.loans {
                let Some(instance) = self.loans.get(*loan) else {
                    return Err(InterpreterError::Resource(ResourceError::new(
                        ResourceErrorKind::DanglingLoan,
                        format!("reference holder names missing loan {loan}"),
                    )));
                };
                if !instance.holders.contains(&reference.holder) {
                    return Err(InterpreterError::Resource(ResourceError::new(
                        ResourceErrorKind::DanglingLoan,
                        format!("loan {loan} does not hold this occurrence"),
                    )));
                }
            }
        }
        if !self.storage.allocation_is_live(reference.target.allocation) {
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::DeadAllocation,
                format!(
                    "reference target allocation {} was released",
                    reference.target.allocation
                ),
            )));
        }
        if !self.storage.is_live(reference.target.cell) {
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::StaleReference,
                format!(
                    "reference target cell {} is no longer live",
                    reference.target.cell
                ),
            )));
        }
        Ok(())
    }

    fn revoke_loan(&mut self, loan: LoanInstanceId) {
        self.permissions.revoke(loan);
        self.source_cell_loans.remove(&loan);
        if let Some(cell) = self.slice_descriptors.remove(&loan) {
            self.storage.release_cell(cell);
        }
    }

    fn end_reference(&mut self, holder: ValueOccurrenceId, loans: &[LoanInstanceId]) {
        if loans.is_empty() {
            return;
        }
        let ended = self.loans.end_holder(holder, &mut self.trace);
        for loan in ended {
            self.revoke_loan(loan);
        }
    }

    fn take_reference_argument(
        &mut self,
        index: usize,
        argument: &crate::mir::CallArgument,
        span: Span,
    ) -> ExecResult<TakenReference> {
        let value = self.take_intrinsic_argument(index, argument, span)?;
        match value {
            RuntimeValue::Reference(reference) => {
                self.validate_reference(&reference)?;
                Ok(TakenReference {
                    target_cell: reference.target.cell,
                    target_allocation: reference.target.allocation,
                    authority: reference.loans.iter().copied().collect(),
                    loans: reference.loans.clone(),
                    holder: reference.holder,
                    elements: reference.elements.clone(),
                    source: reference.source.clone(),
                    length: reference.length,
                    element_ty: reference.element_ty,
                    mode: reference.mode,
                })
            }
            _ => Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "intrinsic expects a reference argument",
            ))),
        }
    }

    fn array_snapshot_at(&self, cell: CellId) -> ExecResult<ArraySnapshot> {
        let base = self.follow_box(cell)?;
        match self.storage.value(base)? {
            RuntimeValue::Array(handle) => Ok(ArraySnapshot {
                allocation: handle.allocation,
                elements: handle.elements.clone(),
                element_ty: handle.element_ty,
                capacity: handle.capacity,
            }),
            _ => Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                format!("cell {base} does not hold an Array"),
            ))),
        }
    }

    fn array_handle_mut(&mut self, cell: CellId) -> ExecResult<&mut ArrayHandle> {
        let base = self.follow_box(cell)?;
        match self.storage.value_mut(base)? {
            RuntimeValue::Array(handle) => Ok(handle),
            _ => Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                format!("cell {base} does not hold an Array"),
            ))),
        }
    }

    fn take_len_argument(
        &mut self,
        index: usize,
        argument: &crate::mir::CallArgument,
        span: Span,
    ) -> ExecResult<u64> {
        self.consume_intrinsic_argument(index, argument, span, Self::sequence_length)
    }

    fn sequence_length(&self, value: &RuntimeValue) -> ExecResult<u64> {
        match value {
            RuntimeValue::Reference(reference) => {
                self.validate_reference(reference)?;
                let length = match reference.length {
                    Some(length) => length,
                    None => match self.storage.value(reference.target.cell)? {
                        RuntimeValue::Array(handle) => handle.elements.len() as u64,
                        RuntimeValue::Aggregate(aggregate) => match &aggregate.shape {
                            AggregateShape::InlineArray { length, .. } => *length,
                            _ => aggregate.components.len() as u64,
                        },
                        RuntimeValue::Bytes(bytes) => bytes.len() as u64,
                        _ => {
                            return Err(InterpreterError::Runtime(RuntimeError::new(
                                RuntimeErrorKind::TypeMismatch,
                                "len target is not a sequence",
                            )))
                        }
                    },
                };
                Ok(length)
            }
            RuntimeValue::Array(handle) => Ok(handle.elements.len() as u64),
            RuntimeValue::Aggregate(aggregate) => match &aggregate.shape {
                AggregateShape::InlineArray { length, .. } => Ok(*length),
                _ => Ok(aggregate.components.len() as u64),
            },
            _ => Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "len argument is not a sequence",
            ))),
        }
    }

    fn install_unit_result(&mut self, destination: &PlaceRef, span: Span) -> ExecResult<()> {
        // A forwarded void result may already contain unit. It has no owned
        // components, but even an idempotent write requires write authority.
        if matches!(self.storage.value(destination.cell), Ok(RuntimeValue::Unit)) {
            return self.check_access(destination.cell, true, &destination.authority);
        }
        self.install_simple(destination, RuntimeValue::Unit, span)
    }

    fn intrinsic_usize(
        &mut self,
        index: usize,
        argument: &crate::mir::CallArgument,
        span: Span,
    ) -> ExecResult<u64> {
        let value = match argument.operand {
            crate::mir::Operand::Constant(constant) => self.constant_value(constant)?,
            crate::mir::Operand::Local(local) => {
                let cell = self.local_cell(index, local)?;
                let numeric = self.read_numeric_cell(cell, &BTreeSet::new())?;
                match numeric {
                    NumericValue::Integer(value) => RuntimeValue::Integer(value),
                    _ => {
                        return Err(InterpreterError::Runtime(RuntimeError::new(
                            RuntimeErrorKind::TypeMismatch,
                            "index argument is not an integer",
                        )))
                    }
                }
            }
        };
        let RuntimeValue::Integer(value) = value else {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "index argument is not an integer",
            )));
        };
        if value.ty().is_signed() && value.as_i128() < 0 {
            return Err(InterpreterError::Abort {
                reason: AbortReason::new(AbortReasonKind::BoundsFailure, "negative index"),
                span,
            });
        }
        u64::try_from(value.as_u128()).map_err(|_| InterpreterError::Abort {
            reason: AbortReason::new(AbortReasonKind::BoundsFailure, "index exceeds target size"),
            span,
        })
    }

    fn push_intrinsic(
        &mut self,
        index: usize,
        arguments: &[crate::mir::CallArgument],
        span: Span,
    ) -> ExecResult<()> {
        let array_argument = arguments.first().ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "push expects an array reference and an item",
            ))
        })?;
        let item_argument = arguments.get(1).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "push expects an item",
            ))
        })?;
        let taken = self.take_reference_argument(index, array_argument, span)?;
        if taken.elements.is_some() {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "push requires an Array handle, not a slice view",
            )));
        }
        let array_cell = self.follow_box(taken.target_cell)?;
        let RuntimeValue::Array(handle) = self.storage.value(array_cell)? else {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "push target is not an Array",
            )));
        };
        let element_ty = handle.element_ty;
        let old_allocation = handle.allocation;
        let old_length = handle.elements.len() as u64;
        let grow = old_length == handle.capacity;
        let allocation = if grow {
            match self.grow_array_backing(array_cell) {
                Ok(allocation) => allocation,
                Err(error) => {
                    self.end_reference(taken.holder, &taken.loans);
                    return Err(error);
                }
            }
        } else {
            old_allocation
        };
        let item_value = self.take_intrinsic_argument(index, item_argument, span)?;
        let item_value = self.relocate_value(item_value, allocation)?;
        let item_cell = self.storage.allocate_cell(allocation, element_ty, true)?;
        self.trace.push(TraceEvent::Allocation {
            allocation,
            cell: item_cell,
            ty: element_ty,
        });
        self.storage.put(item_cell, item_value)?;
        self.end_reference(taken.holder, &taken.loans);
        self.storage.append_array_cell(array_cell, item_cell)?;
        if grow {
            self.trace.push(TraceEvent::ArrayGrowth {
                from: old_allocation,
                to: allocation,
                old_length,
                new_length: old_length + 1,
            });
        }
        self.trace.push(TraceEvent::CellWrite { cell: array_cell });
        self.debug_validate()?;
        Ok(())
    }

    fn grow_array_backing(&mut self, array_cell: CellId) -> ExecResult<AllocationId> {
        let snapshot = self.array_snapshot_at(array_cell)?;
        self.storage.check_cell_capacity(snapshot.elements.len())?;
        let (relocation, blocked) = self.relocation_conflicts(snapshot.elements.iter().copied());
        if !blocked.is_empty() {
            return Err(InterpreterError::Resource(
                ResourceError::new(
                    ResourceErrorKind::MoveBlockedByLoan,
                    format!("array growth relocates elements required by loans {blocked:?}"),
                )
                .with_point(self.current_point()),
            ));
        }
        let allocation = self
            .storage
            .allocate_allocation(AllocationKind::ArrayBacking, Some(array_cell))?;
        let new_capacity = snapshot
            .capacity
            .checked_mul(2)
            .ok_or(InterpreterError::Limit(ExecutionLimit::Capacity))?
            .max(1);
        let mut elements = Vec::new();
        elements
            .try_reserve_exact(
                usize::try_from(new_capacity)
                    .map_err(|_| InterpreterError::Limit(ExecutionLimit::Capacity))?,
            )
            .map_err(|_| InterpreterError::Limit(ExecutionLimit::Capacity))?;
        for old_cell in &snapshot.elements {
            let present = self
                .storage
                .cell(*old_cell)
                .map(|entry| entry.is_present())
                .unwrap_or(false);
            let value = if present {
                Some(self.take_and_relocate(*old_cell, allocation)?)
            } else {
                None
            };
            let cell = self
                .storage
                .allocate_cell(allocation, snapshot.element_ty, true)?;
            self.trace.push(TraceEvent::Allocation {
                allocation,
                cell,
                ty: snapshot.element_ty,
            });
            if let Some(value) = value {
                self.storage
                    .put(cell, value)
                    .map_err(InterpreterError::Resource)?;
            }
            elements.push(cell);
        }
        self.storage.release_allocation(snapshot.allocation);
        self.storage
            .replace(
                array_cell,
                RuntimeValue::Array(ArrayHandle {
                    allocation,
                    elements,
                    element_ty: snapshot.element_ty,
                    capacity: new_capacity,
                }),
            )
            .map_err(InterpreterError::Resource)?;
        self.trace.push(TraceEvent::Relocation {
            cells: relocation.iter().copied().collect(),
        });
        Ok(allocation)
    }

    fn remove_intrinsic(
        &mut self,
        index: usize,
        arguments: &[crate::mir::CallArgument],
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        let array_argument = arguments.first().ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "remove expects an array reference and an index",
            ))
        })?;
        let index_argument = arguments.get(1).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "remove expects an index",
            ))
        })?;
        let taken = self.take_reference_argument(index, array_argument, span)?;
        if taken.elements.is_some() {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "remove requires an Array handle, not a slice view",
            )));
        }
        let snapshot = match self.array_snapshot_at(taken.target_cell) {
            Ok(snapshot) => snapshot,
            Err(error) => {
                self.end_reference(taken.holder, &taken.loans);
                return Err(error);
            }
        };
        let position = usize::try_from(self.intrinsic_usize(index, index_argument, span)?)
            .map_err(|_| InterpreterError::Abort {
                reason: AbortReason::new(
                    AbortReasonKind::BoundsFailure,
                    "remove index exceeds the host index size",
                ),
                span,
            })?;
        if position >= snapshot.elements.len() {
            return Err(InterpreterError::Abort {
                reason: AbortReason::new(
                    AbortReasonKind::BoundsFailure,
                    format!(
                        "remove index {position} is outside length {}",
                        snapshot.elements.len()
                    ),
                ),
                span,
            });
        }
        let (relocation, blocked) =
            self.relocation_conflicts(snapshot.elements[position..].iter().copied());
        if !blocked.is_empty() {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Resource(
                ResourceError::new(
                    ResourceErrorKind::MoveBlockedByLoan,
                    format!("array removal relocates elements required by loans {blocked:?}"),
                )
                .with_point(self.current_point()),
            ));
        }

        self.ensure_vacant(destination)
            .map_err(|error| attach_resource_point(error, span))?;
        // A caller's array loan covers the old elements, including any
        // separately allocated payloads. Detach the affected suffix before
        // moving the selected value into the result.
        if self.resource_checks {
            let detached = snapshot.elements[position..]
                .iter()
                .flat_map(|cell| self.storage.access_footprint(*cell))
                .collect();
            self.shrink_authorized_targets(&taken.authority, &detached, &relocation);
        }
        let removed =
            self.take_and_relocate(snapshot.elements[position], destination.allocation)?;
        let old_length = snapshot.elements.len();
        for shift in position..old_length - 1 {
            let source = snapshot.elements[shift + 1];
            let present = self
                .storage
                .cell(source)
                .map(|entry| entry.is_present())
                .unwrap_or(false);
            if present {
                let value = self.take_and_relocate(source, snapshot.allocation)?;
                self.storage
                    .put(snapshot.elements[shift], value)
                    .map_err(InterpreterError::Resource)?;
            }
        }
        self.array_handle_mut(taken.target_cell)?.elements.pop();
        self.storage.release_cell(snapshot.elements[old_length - 1]);
        if position < old_length - 1 {
            // Shifted aggregates have fresh component cells.
            self.extend_authorized_targets(taken.target_cell, &taken.authority);
        }
        let new_length = (old_length - 1) as u64;
        self.trace.push(TraceEvent::Relocation {
            cells: relocation.iter().copied().collect(),
        });
        self.trace.push(TraceEvent::ArrayRemoval {
            allocation: snapshot.allocation,
            index: position as u64,
            length: new_length,
        });
        self.trace.push(TraceEvent::CellWrite {
            cell: taken.target_cell,
        });
        self.install_simple(destination, removed, span)?;
        self.end_reference(taken.holder, &taken.loans);
        self.debug_validate()?;
        Ok(())
    }

    fn clear_intrinsic(
        &mut self,
        index: usize,
        arguments: &[crate::mir::CallArgument],
        span: Span,
    ) -> ExecResult<()> {
        let array_argument = arguments.first().ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "clear expects an array reference",
            ))
        })?;
        let taken = self.take_reference_argument(index, array_argument, span)?;
        if taken.elements.is_some() {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "clear requires an Array handle, not a slice view",
            )));
        }
        let snapshot = match self.array_snapshot_at(taken.target_cell) {
            Ok(snapshot) => snapshot,
            Err(error) => {
                self.end_reference(taken.holder, &taken.loans);
                return Err(error);
            }
        };
        let (relocation, blocked) = self.relocation_conflicts(snapshot.elements.iter().copied());
        if !blocked.is_empty() {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Resource(
                ResourceError::new(
                    ResourceErrorKind::MoveBlockedByLoan,
                    format!("array clear destroys elements required by loans {blocked:?}"),
                )
                .with_point(self.current_point()),
            ));
        }
        let length_before = snapshot.elements.len() as u64;
        let authorized = self.loans.ancestor_closure(&taken.authority);
        for element in &snapshot.elements {
            self.cleanup_cell(
                *element,
                CleanupReason::ExplicitDrop,
                true,
                false,
                &authorized,
                span,
            )?;
            self.storage.release_cell(*element);
        }
        self.array_handle_mut(taken.target_cell)?.elements.clear();
        self.trace.push(TraceEvent::Relocation {
            cells: relocation.iter().copied().collect(),
        });
        self.trace.push(TraceEvent::ArrayClear {
            allocation: snapshot.allocation,
            length_before,
        });
        self.trace.push(TraceEvent::CellWrite {
            cell: taken.target_cell,
        });
        self.end_reference(taken.holder, &taken.loans);
        self.debug_validate()?;
        Ok(())
    }

    fn boxed_intrinsic(
        &mut self,
        index: usize,
        arguments: &[crate::mir::CallArgument],
        destination: &PlaceRef,
        type_arguments: &[TypeId],
        span: Span,
    ) -> ExecResult<()> {
        let argument = arguments.first().ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "boxed expects one argument",
            ))
        })?;
        let payload_ty = self
            .intrinsic_element_type(destination.ty, type_arguments)
            .ok_or_else(|| {
                InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::TypeMismatch,
                    "boxed needs a payload type",
                ))
            })?;

        self.ensure_vacant(destination)
            .map_err(|error| attach_resource_point(error, span))?;
        let handle = self.allocate_payload(
            index,
            argument,
            payload_ty,
            AllocationKind::BoxPayload,
            destination,
            span,
        )?;
        self.install_simple(destination, RuntimeValue::Box(handle), span)
    }

    fn allocate_payload(
        &mut self,
        index: usize,
        argument: &crate::mir::CallArgument,
        payload_ty: TypeId,
        kind: AllocationKind,
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<BoxHandle> {
        let allocation = self
            .storage
            .allocate_allocation(kind, Some(destination.cell))?;
        let payload_cell = self.storage.allocate_cell(allocation, payload_ty, true)?;
        self.trace.push(TraceEvent::Allocation {
            allocation,
            cell: payload_cell,
            ty: payload_ty,
        });
        let value = self.take_intrinsic_argument(index, argument, span)?;
        let value = self.relocate_value(value, allocation)?;
        self.storage
            .put(payload_cell, value)
            .map_err(InterpreterError::Resource)?;
        Ok(BoxHandle {
            allocation,
            payload: payload_cell,
            payload_ty,
        })
    }

    fn unbox_intrinsic(
        &mut self,
        index: usize,
        arguments: &[crate::mir::CallArgument],
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        let argument = arguments.first().ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "unbox expects one argument",
            ))
        })?;
        let value = self.take_intrinsic_argument(index, argument, span)?;
        let RuntimeValue::Box(handle) = value else {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "unbox argument is not a Box handle",
            )));
        };
        if !self.storage.allocation_is_live(handle.allocation) {
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::DeadAllocation,
                format!("box allocation {} was released", handle.allocation),
            )));
        }
        if !self.storage.is_live(handle.payload) {
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::StaleReference,
                format!("box payload cell {} is no longer live", handle.payload),
            )));
        }

        self.ensure_vacant(destination)
            .map_err(|error| attach_resource_point(error, span))?;
        let (footprint, blocked) = self.relocation_conflicts([handle.payload]);
        if !blocked.is_empty() {
            return Err(InterpreterError::Resource(
                ResourceError::new(
                    ResourceErrorKind::MoveBlockedByLoan,
                    format!("unbox relocates payload required by loans {blocked:?}"),
                )
                .with_point(self.current_point()),
            ));
        }
        let value = self.take_and_relocate(handle.payload, destination.allocation)?;
        self.storage.release_allocation(handle.allocation);
        self.storage
            .put(destination.cell, value)
            .map_err(InterpreterError::Resource)?;
        self.trace.push(TraceEvent::Move {
            from: handle.payload,
            to: destination.cell,
            cells: footprint.iter().copied().collect(),
        });
        self.trace.push(TraceEvent::CellWrite {
            cell: destination.cell,
        });
        self.debug_validate()?;
        Ok(())
    }

    fn row_view_at(&self, cell: CellId) -> ExecResult<RowViewSnapshot> {
        let value = self.storage.value(cell)?;
        let RuntimeValue::RowView(view) = value else {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                format!("cell {cell} does not hold a RowView"),
            )));
        };
        let indices = view.indices().map_err(|error| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                error.to_string(),
            ))
        })?;
        Ok(RowViewSnapshot {
            source: view.source,
            permission: view.permission,
            source_rows: view.source_rows,
            columns: view.columns,
            element_ty: view.element_ty,
            layout: view.layout.clone(),
            indices,
            dependencies: view.dependencies.clone(),
        })
    }

    fn matrix_at(&self, cell: CellId) -> ExecResult<MatrixSnapshot> {
        let value = self.storage.value(cell)?;
        let RuntimeValue::Matrix(matrix) = value else {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                format!("cell {cell} does not hold a Matrix"),
            )));
        };
        Ok(MatrixSnapshot {
            source: matrix.source,
            allocation: matrix.allocation,
            rows: matrix.rows,
            columns: matrix.columns,
            elements: matrix.elements.clone(),
            element_ty: matrix.element_ty,
        })
    }

    fn allocate_index_row_view(
        &mut self,
        source: DomainInstanceId,
        source_rows: u64,
        columns: u64,
        element_ty: TypeId,
        indices: Vec<u64>,
        dependencies: Vec<Arc<MatrixDependency>>,
    ) -> ExecResult<RowViewValue> {
        let permission = self.next_group.alloc().map_err(|error| {
            InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::ResourceLimit,
                error.to_string(),
            ))
        })?;
        let table = self
            .storage
            .allocate_allocation(AllocationKind::IndexTable, None)?;
        let rows = u64::try_from(indices.len())
            .map_err(|_| InterpreterError::Limit(ExecutionLimit::Capacity))?;
        self.trace.push(TraceEvent::IndexTableAllocated {
            allocation: table,
            group: permission,
            rows,
        });
        self.trace.push(TraceEvent::GroupTransferred {
            source,
            group: permission,
            rows,
        });
        Ok(RowViewValue {
            source,
            permission,
            source_rows,
            columns,
            element_ty,
            layout: RowLayoutValue::IndexTable { table, indices },
            dependencies,
        })
    }

    fn release_index_table(
        &mut self,
        layout: &RowLayoutValue,
        group: GroupInstanceId,
    ) -> ExecResult<()> {
        if let Some(table) = layout.table() {
            if self.storage.allocation_is_live(table) {
                self.storage.release_allocation(table);
                self.trace.push(TraceEvent::IndexTableReleased {
                    allocation: table,
                    group,
                });
            }
        }
        Ok(())
    }

    fn install_row_view(
        &mut self,
        destination: &PlaceRef,
        view: RowViewValue,
        span: Span,
    ) -> ExecResult<()> {
        self.ensure_vacant(destination)
            .map_err(|error| attach_resource_point(error, span))?;
        self.storage
            .put(destination.cell, RuntimeValue::RowView(view))
            .map_err(InterpreterError::Resource)?;
        self.trace.push(TraceEvent::CellWrite {
            cell: destination.cell,
        });
        self.debug_validate()?;
        Ok(())
    }

    fn tuple2_types(&self, ty: TypeId) -> Option<(TypeId, TypeId)> {
        match self.types.get(ty)? {
            TypeKind::Tuple(elements) if elements.len() == 2 => Some((elements[0], elements[1])),
            _ => None,
        }
    }

    fn option_payload_type(&self, ty: TypeId) -> ExecResult<TypeId> {
        let Some(TypeKind::Nominal {
            definition,
            arguments,
        }) = self.types.get(ty)
        else {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "Option destination is not a nominal type",
            )));
        };
        let Some(expected) = self.program.prelude().option_definition else {
            return Err(InterpreterError::Unsupported(
                UnsupportedFeature::GeneratorOption,
            ));
        };
        if *definition != expected || arguments.len() != 1 {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                format!("destination type {ty} is not the registered Option definition"),
            )));
        }
        Ok(arguments[0])
    }

    fn install_tuple2(
        &mut self,
        destination: &PlaceRef,
        first: RuntimeValue,
        second: RuntimeValue,
        first_ty: TypeId,
        second_ty: TypeId,
        span: Span,
    ) -> ExecResult<()> {
        self.ensure_vacant(destination)
            .map_err(|error| attach_resource_point(error, span))?;
        let mut components = Vec::with_capacity(2);
        for (value, ty) in [(first, first_ty), (second, second_ty)] {
            let component = self
                .storage
                .allocate_cell(destination.allocation, ty, true)?;
            self.trace.push(TraceEvent::Allocation {
                allocation: destination.allocation,
                cell: component,
                ty,
            });
            self.storage
                .put(component, value)
                .map_err(InterpreterError::Resource)?;
            components.push(component);
        }
        self.storage
            .put(
                destination.cell,
                RuntimeValue::Aggregate(AggregateValue {
                    shape: AggregateShape::Tuple {
                        element_types: vec![first_ty, second_ty],
                    },
                    components,
                }),
            )
            .map_err(InterpreterError::Resource)?;
        self.trace.push(TraceEvent::CellWrite {
            cell: destination.cell,
        });
        self.debug_validate()?;
        Ok(())
    }

    fn layout_error_value(&self, layout: ResultLayout, error: LayoutError) -> RuntimeValue {
        let variant = match error.prelude_category() {
            LayoutErrorCategory::SourceMismatch => layout.layout_source_mismatch,
            LayoutErrorCategory::IncompleteCoverage => layout.layout_incomplete_coverage,
            LayoutErrorCategory::LayoutMismatch => layout.layout_mismatch,
        };
        RuntimeValue::Aggregate(AggregateValue {
            shape: AggregateShape::Variant {
                variant,
                payload_types: Vec::new(),
            },
            components: Vec::new(),
        })
    }

    fn install_result_ok(
        &mut self,
        destination: &PlaceRef,
        layout: ResultLayout,
        view: RowViewValue,
        view_ty: TypeId,
        span: Span,
    ) -> ExecResult<()> {
        self.ensure_vacant(destination)
            .map_err(|error| attach_resource_point(error, span))?;
        let payload = self
            .storage
            .allocate_cell(destination.allocation, view_ty, true)?;
        self.trace.push(TraceEvent::Allocation {
            allocation: destination.allocation,
            cell: payload,
            ty: view_ty,
        });
        self.storage
            .put(payload, RuntimeValue::RowView(view))
            .map_err(InterpreterError::Resource)?;
        self.storage
            .put(
                destination.cell,
                RuntimeValue::Aggregate(AggregateValue {
                    shape: AggregateShape::Variant {
                        variant: layout.ok_variant,
                        payload_types: vec![view_ty],
                    },
                    components: vec![payload],
                }),
            )
            .map_err(InterpreterError::Resource)?;
        self.trace.push(TraceEvent::CellWrite {
            cell: destination.cell,
        });
        self.debug_validate()?;
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn install_result_err(
        &mut self,
        destination: &PlaceRef,
        layout: ResultLayout,
        view: RowViewValue,
        error: LayoutError,
        view_ty: TypeId,
        error_ty: TypeId,
        tuple_ty: TypeId,
        span: Span,
    ) -> ExecResult<()> {
        self.ensure_vacant(destination)
            .map_err(|error| attach_resource_point(error, span))?;
        let view_cell = self
            .storage
            .allocate_cell(destination.allocation, view_ty, true)?;
        self.trace.push(TraceEvent::Allocation {
            allocation: destination.allocation,
            cell: view_cell,
            ty: view_ty,
        });
        self.storage
            .put(view_cell, RuntimeValue::RowView(view))
            .map_err(InterpreterError::Resource)?;
        let error_cell = self
            .storage
            .allocate_cell(destination.allocation, error_ty, true)?;
        self.trace.push(TraceEvent::Allocation {
            allocation: destination.allocation,
            cell: error_cell,
            ty: error_ty,
        });
        self.storage
            .put(error_cell, self.layout_error_value(layout, error))
            .map_err(InterpreterError::Resource)?;
        let tuple_cell = self
            .storage
            .allocate_cell(destination.allocation, tuple_ty, true)?;
        self.trace.push(TraceEvent::Allocation {
            allocation: destination.allocation,
            cell: tuple_cell,
            ty: tuple_ty,
        });
        self.storage
            .put(
                tuple_cell,
                RuntimeValue::Aggregate(AggregateValue {
                    shape: AggregateShape::Tuple {
                        element_types: vec![view_ty, error_ty],
                    },
                    components: vec![view_cell, error_cell],
                }),
            )
            .map_err(InterpreterError::Resource)?;
        self.storage
            .put(
                destination.cell,
                RuntimeValue::Aggregate(AggregateValue {
                    shape: AggregateShape::Variant {
                        variant: layout.err_variant,
                        payload_types: vec![tuple_ty],
                    },
                    components: vec![tuple_cell],
                }),
            )
            .map_err(InterpreterError::Resource)?;
        self.trace.push(TraceEvent::CellWrite {
            cell: destination.cell,
        });
        self.debug_validate()?;
        Ok(())
    }

    fn matrix_from_values_intrinsic(
        &mut self,
        index: usize,
        body: &TypedBody,
        arguments: &[crate::mir::CallArgument],
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        let rows_argument = arguments.first().ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "matrix_from_values expects rows, columns, and values",
            ))
        })?;
        let columns_argument = arguments.get(1).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "matrix_from_values expects columns",
            ))
        })?;
        let values_argument = arguments.get(2).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "matrix_from_values expects values",
            ))
        })?;
        let rows = self.intrinsic_usize(index, rows_argument, span)?;
        let columns = self.intrinsic_usize(index, columns_argument, span)?;

        self.ensure_vacant(destination)
            .map_err(|error| attach_resource_point(error, span))?;
        let value = self.take_intrinsic_argument(index, values_argument, span)?;
        let RuntimeValue::Array(handle) = value else {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "matrix_from_values expects an Array value",
            )));
        };
        let count = rows
            .checked_mul(columns)
            .ok_or_else(|| InterpreterError::Abort {
                reason: AbortReason::new(
                    AbortReasonKind::AllocationFailure,
                    "matrix dimensions overflow the target size",
                ),
                span,
            })?;
        let capacity = usize::try_from(count).map_err(|_| InterpreterError::Abort {
            reason: AbortReason::new(
                AbortReasonKind::AllocationFailure,
                "matrix element count exceeds the host size",
            ),
            span,
        })?;
        if handle.elements.len() != capacity {
            return Err(InterpreterError::Abort {
                reason: AbortReason::new(
                    AbortReasonKind::BoundsFailure,
                    format!(
                        "matrix dimensions need {count} elements but the array holds {}",
                        handle.elements.len()
                    ),
                ),
                span,
            });
        }
        for element in &handle.elements {
            let present = self
                .storage
                .cell(*element)
                .map(|entry| entry.is_present())
                .unwrap_or(false);
            if !present {
                return Err(InterpreterError::Resource(ResourceError::new(
                    ResourceErrorKind::UninitializedUse,
                    format!("matrix value element {element} is not initialized"),
                )));
            }
        }
        let (_, blocked) = self.relocation_conflicts(handle.elements.iter().copied());
        if !blocked.is_empty() {
            return Err(InterpreterError::Resource(
                ResourceError::new(
                    ResourceErrorKind::MoveBlockedByLoan,
                    format!("matrix construction relocates elements required by loans {blocked:?}"),
                )
                .with_point(self.current_point()),
            ));
        }
        let origin = self.next_domain_origin.alloc().map_err(|error| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::ResourceLimit,
                error.to_string(),
            ))
        })?;
        let source = self
            .domains
            .create_at(origin, Some((body.id, self.activations[index].point)))
            .map_err(InterpreterError::Resource)?;
        let allocation = self
            .storage
            .allocate_allocation(AllocationKind::Matrix, Some(destination.cell))?;
        let element_ty = handle.element_ty;
        let mut elements = Vec::new();
        elements
            .try_reserve_exact(capacity)
            .map_err(|_| InterpreterError::Abort {
                reason: AbortReason::new(
                    AbortReasonKind::AllocationFailure,
                    "matrix element table exceeds the target capacity",
                ),
                span,
            })?;
        for old_cell in handle.elements {
            let value = self.take_and_relocate(old_cell, allocation)?;
            let cell = self.storage.allocate_cell(allocation, element_ty, true)?;
            self.trace.push(TraceEvent::Allocation {
                allocation,
                cell,
                ty: element_ty,
            });
            self.storage
                .put(cell, value)
                .map_err(InterpreterError::Resource)?;
            elements.push(cell);
        }
        self.storage.release_allocation(handle.allocation);
        self.matrix_locations.insert(
            source,
            MatrixLocation {
                allocation,
                elements: elements.clone(),
                rows,
                columns,
                element_ty,
            },
        );
        self.storage
            .put(
                destination.cell,
                RuntimeValue::Matrix(MatrixValue {
                    source,
                    allocation,
                    rows,
                    columns,
                    elements,
                    element_ty,
                }),
            )
            .map_err(InterpreterError::Resource)?;
        self.trace.push(TraceEvent::CellWrite {
            cell: destination.cell,
        });
        self.debug_validate()?;
        Ok(())
    }

    fn matrix_rows_intrinsic(
        &mut self,
        index: usize,
        body: &TypedBody,
        arguments: &[crate::mir::CallArgument],
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        let argument = arguments.first().ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "matrix_rows expects one matrix reference",
            ))
        })?;
        let taken = self.take_reference_argument(index, argument, span)?;
        if taken.mode != RefMode::Exclusive {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::SharedConflict,
                "matrix_rows requires exclusive matrix authority",
            )));
        }
        let matrix = match self.matrix_at(taken.target_cell) {
            Ok(matrix) => matrix,
            Err(error) => {
                self.end_reference(taken.holder, &taken.loans);
                return Err(error);
            }
        };
        self.matrix_locations.insert(
            matrix.source,
            MatrixLocation {
                allocation: matrix.allocation,
                elements: matrix.elements.clone(),
                rows: matrix.rows,
                columns: matrix.columns,
                element_ty: matrix.element_ty,
            },
        );
        // Each child group contains a subset of this table. Bound the source
        // table before any allocation, including for zero-column matrices.
        if matrix.rows > super::matrix::MAX_INDEX_TABLE_ROWS as u64 {
            return Err(InterpreterError::Limit(ExecutionLimit::Capacity));
        }
        let row_count = matrix.rows as usize;
        let mut indices = Vec::new();
        indices
            .try_reserve_exact(row_count)
            .map_err(|_| InterpreterError::Abort {
                reason: AbortReason::new(
                    AbortReasonKind::AllocationFailure,
                    "matrix row index table exceeds the target capacity",
                ),
                span,
            })?;
        for row in 0..matrix.rows {
            indices.push(row);
        }
        let dependency = Arc::new(MatrixDependency {
            site: (body.id, self.current_point()),
            holder: taken.holder,
            loans: taken.loans.clone(),
        });
        let view = self.allocate_index_row_view(
            matrix.source,
            matrix.rows,
            matrix.columns,
            matrix.element_ty,
            indices,
            vec![dependency],
        )?;

        self.install_row_view(destination, view, span)
    }

    fn row_metadata_intrinsic(
        &mut self,
        index: usize,
        arguments: &[crate::mir::CallArgument],
        span: Span,
        rows: bool,
    ) -> ExecResult<u64> {
        let argument = arguments.first().ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "row metadata expects one view reference",
            ))
        })?;
        let taken = self.take_reference_argument(index, argument, span)?;
        let snapshot = match self.row_view_at(taken.target_cell) {
            Ok(snapshot) => snapshot,
            Err(error) => {
                self.end_reference(taken.holder, &taken.loans);
                return Err(error);
            }
        };
        self.end_reference(taken.holder, &taken.loans);
        if !rows {
            return Ok(snapshot.columns);
        }
        u64::try_from(snapshot.indices.len())
            .map_err(|_| InterpreterError::Limit(ExecutionLimit::Capacity))
    }

    fn split_rows_intrinsic(
        &mut self,
        index: usize,
        arguments: &[crate::mir::CallArgument],
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        let view_argument = arguments.first().ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "split_rows expects a view and a boundary",
            ))
        })?;
        let boundary_argument = arguments.get(1).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "split_rows expects a boundary",
            ))
        })?;
        let boundary = self.intrinsic_usize(index, boundary_argument, span)?;
        let value = self.take_intrinsic_argument(index, view_argument, span)?;
        let RuntimeValue::RowView(view) = value else {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "split_rows expects a RowView value",
            )));
        };
        let indices = view.indices().map_err(|error| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                error.to_string(),
            ))
        })?;
        let at = usize::try_from(boundary).map_err(|_| InterpreterError::Abort {
            reason: AbortReason::new(
                AbortReasonKind::BoundsFailure,
                "split boundary exceeds the target size",
            ),
            span,
        })?;
        if at > indices.len() {
            return Err(InterpreterError::Abort {
                reason: AbortReason::new(
                    AbortReasonKind::BoundsFailure,
                    format!("split boundary {at} is outside {} rows", indices.len()),
                ),
                span,
            });
        }
        let prefix_indices = indices[..at].to_vec();
        let suffix_indices = indices[at..].to_vec();
        let dependencies = view.dependencies;
        let source = view.source;
        let source_rows = view.source_rows;
        let columns = view.columns;
        let element_ty = view.element_ty;
        let old_layout = view.layout;
        let old_group = view.permission;
        let prefix = self.allocate_index_row_view(
            source,
            source_rows,
            columns,
            element_ty,
            prefix_indices,
            dependencies.clone(),
        )?;
        let suffix = self.allocate_index_row_view(
            source,
            source_rows,
            columns,
            element_ty,
            suffix_indices,
            dependencies,
        )?;
        self.release_index_table(&old_layout, old_group)?;
        let (first_ty, second_ty) = self.tuple2_types(destination.ty).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "split_rows destination is not a pair",
            ))
        })?;

        self.install_tuple2(
            destination,
            RuntimeValue::RowView(prefix),
            RuntimeValue::RowView(suffix),
            first_ty,
            second_ty,
            span,
        )
    }

    fn recombine_slices_intrinsic(
        &mut self,
        index: usize,
        arguments: &[crate::mir::CallArgument],
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        if arguments.len() != 2 {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "recombine_slices expects two slice views",
            )));
        }
        let Some(result_layout) = self.program.prelude().result else {
            return Err(InterpreterError::Unsupported(UnsupportedFeature::Intrinsic));
        };
        let result_arguments = self
            .result_type_arguments(destination.ty)
            .map_err(|error| match error {
                InterpreterError::Runtime(mut runtime) => {
                    runtime.message = "recombine_slices destination is not Result<T, E>".to_owned();
                    InterpreterError::Runtime(runtime)
                }
                other => other,
            })?;
        let Some(TypeKind::Tuple(error_elements)) = self.types.get(result_arguments[1]).cloned()
        else {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                "recombine_slices error type is not a pair of slice views",
            )));
        };
        if error_elements.len() != 2 {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                "recombine_slices error type is not a pair of slice views",
            )));
        }
        let view_ty = result_arguments[0];
        let error_ty = result_arguments[1];
        let left = self.take_recombine_reference(index, &arguments[0], span)?;
        let right = self.take_recombine_reference(index, &arguments[1], span)?;

        let plan = if left.mode == RefMode::Exclusive && right.mode == RefMode::Exclusive {
            self.slice_recombine_plan(&left, &right)
        } else {
            None
        };
        let Some(plan) = plan else {
            return self.install_slice_recombine_err(
                destination,
                result_layout,
                left,
                right,
                view_ty,
                error_ty,
                &error_elements,
                span,
            );
        };

        let mut parents: BTreeSet<LoanInstanceId> = left.loans.iter().copied().collect();
        parents.extend(right.loans.iter().copied());
        let element_ty = left.element_ty.or(right.element_ty).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                "recombine_slices views have no element type",
            ))
        })?;
        let reference = self.slice_reference(
            SequenceRef {
                allocation: left.target.allocation,
                cells: plan.cells,
                source: plan.source,
                element_ty,
                handle_cell: left.target.cell,
            },
            parents,
            None,
        )?;
        self.end_reference(left.holder, &left.loans);
        self.end_reference(right.holder, &right.loans);
        self.install_slice_recombine_ok(destination, result_layout, reference, view_ty, span)
    }

    fn take_recombine_reference(
        &mut self,
        index: usize,
        argument: &crate::mir::CallArgument,
        span: Span,
    ) -> ExecResult<ReferenceValue> {
        let value = self.take_intrinsic_argument(index, argument, span)?;
        match value {
            RuntimeValue::Reference(reference) => {
                self.validate_reference(&reference)?;
                Ok(reference)
            }
            _ => Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "recombine_slices expects slice references",
            ))),
        }
    }

    fn slice_recombine_plan(
        &self,
        left: &ReferenceValue,
        right: &ReferenceValue,
    ) -> Option<SliceRecombinePlan> {
        let left_elements = left.elements.as_ref()?;
        let right_elements = right.elements.as_ref()?;
        if left.target.allocation != right.target.allocation {
            return None;
        }
        if left.loans.iter().any(|loan| right.loans.contains(loan)) {
            return None;
        }
        let left_source = left.source.as_ref()?;
        let right_source = right.source.as_ref()?;
        if left_source.slot != right_source.slot || left_source.cells != right_source.cells {
            return None;
        }
        if left_source.start.checked_add(left_elements.len())? != right_source.start {
            return None;
        }
        let end = right_source.start.checked_add(right_elements.len())?;
        if end > left_source.cells.len() {
            return None;
        }
        let expected = &left_source.cells[left_source.start..end];
        let mut cells = Vec::with_capacity(left_elements.len() + right_elements.len());
        cells.extend(left_elements.iter().copied());
        cells.extend(right_elements.iter().copied());
        if cells != expected {
            return None;
        }
        // A live child loan still restricts one of the views. Recombining
        // before it ends would discard held authority.
        for loan in left.loans.iter().chain(right.loans.iter()) {
            if self.loans.has_children(*loan) {
                return None;
            }
        }
        Some(SliceRecombinePlan {
            source: left_source.clone(),
            cells,
        })
    }

    fn install_slice_recombine_ok(
        &mut self,
        destination: &PlaceRef,
        layout: ResultLayout,
        reference: ReferenceValue,
        view_ty: TypeId,
        span: Span,
    ) -> ExecResult<()> {
        self.ensure_vacant(destination)
            .map_err(|error| attach_resource_point(error, span))?;
        let payload = self
            .storage
            .allocate_cell(destination.allocation, view_ty, true)?;
        self.trace.push(TraceEvent::Allocation {
            allocation: destination.allocation,
            cell: payload,
            ty: view_ty,
        });
        self.storage
            .put(payload, RuntimeValue::Reference(reference))
            .map_err(InterpreterError::Resource)?;
        self.storage
            .put(
                destination.cell,
                RuntimeValue::Aggregate(AggregateValue {
                    shape: AggregateShape::Variant {
                        variant: layout.ok_variant,
                        payload_types: vec![view_ty],
                    },
                    components: vec![payload],
                }),
            )
            .map_err(InterpreterError::Resource)?;
        self.trace.push(TraceEvent::CellWrite {
            cell: destination.cell,
        });
        self.debug_validate()?;
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn install_slice_recombine_err(
        &mut self,
        destination: &PlaceRef,
        layout: ResultLayout,
        left: ReferenceValue,
        right: ReferenceValue,
        view_ty: TypeId,
        error_ty: TypeId,
        error_elements: &[TypeId],
        span: Span,
    ) -> ExecResult<()> {
        self.ensure_vacant(destination)
            .map_err(|error| attach_resource_point(error, span))?;
        let left_cell =
            self.storage
                .allocate_cell(destination.allocation, error_elements[0], true)?;
        self.trace.push(TraceEvent::Allocation {
            allocation: destination.allocation,
            cell: left_cell,
            ty: error_elements[0],
        });
        self.storage
            .put(left_cell, RuntimeValue::Reference(left))
            .map_err(InterpreterError::Resource)?;
        let right_cell =
            self.storage
                .allocate_cell(destination.allocation, error_elements[1], true)?;
        self.trace.push(TraceEvent::Allocation {
            allocation: destination.allocation,
            cell: right_cell,
            ty: error_elements[1],
        });
        self.storage
            .put(right_cell, RuntimeValue::Reference(right))
            .map_err(InterpreterError::Resource)?;
        let tuple_cell = self
            .storage
            .allocate_cell(destination.allocation, error_ty, true)?;
        self.trace.push(TraceEvent::Allocation {
            allocation: destination.allocation,
            cell: tuple_cell,
            ty: error_ty,
        });
        self.storage
            .put(
                tuple_cell,
                RuntimeValue::Aggregate(AggregateValue {
                    shape: AggregateShape::Tuple {
                        element_types: error_elements.to_vec(),
                    },
                    components: vec![left_cell, right_cell],
                }),
            )
            .map_err(InterpreterError::Resource)?;
        self.storage
            .put(
                destination.cell,
                RuntimeValue::Aggregate(AggregateValue {
                    shape: AggregateShape::Variant {
                        variant: layout.err_variant,
                        payload_types: vec![error_ty],
                    },
                    components: vec![tuple_cell],
                }),
            )
            .map_err(InterpreterError::Resource)?;
        let _ = view_ty;
        self.trace.push(TraceEvent::CellWrite {
            cell: destination.cell,
        });
        self.debug_validate()?;
        Ok(())
    }

    fn split_at_intrinsic(
        &mut self,
        index: usize,
        arguments: &[crate::mir::CallArgument],
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        let whole_argument = arguments.first().ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "split_at expects a slice and a boundary",
            ))
        })?;
        let index_argument = arguments.get(1).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "split_at expects a boundary",
            ))
        })?;
        let boundary = self.intrinsic_usize(index, index_argument, span)?;
        let taken = self.take_reference_argument(index, whole_argument, span)?;
        if taken.mode != RefMode::Exclusive {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::SharedConflict,
                "split_at requires exclusive slice authority",
            )));
        }
        let Some(elements) = taken.elements.clone() else {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "split_at expects a slice view",
            )));
        };
        let length = match taken.length {
            Some(length) => usize::try_from(length).map_err(|_| InterpreterError::Abort {
                reason: AbortReason::new(
                    AbortReasonKind::BoundsFailure,
                    "slice length exceeds the host index size",
                ),
                span,
            })?,
            None => elements.len(),
        };
        let at = usize::try_from(boundary).map_err(|_| InterpreterError::Abort {
            reason: AbortReason::new(
                AbortReasonKind::BoundsFailure,
                "split index exceeds the target size",
            ),
            span,
        })?;
        if at > length {
            return Err(InterpreterError::Abort {
                reason: AbortReason::new(
                    AbortReasonKind::BoundsFailure,
                    format!("split index {at} is outside length {length}"),
                ),
                span,
            });
        }
        let prefix_cells = elements[..at].to_vec();
        let suffix_cells = elements[at..].to_vec();
        let element_ty = match taken
            .element_ty
            .or_else(|| self.storage.cell(taken.target_cell).map(|entry| entry.ty))
        {
            Some(element_ty) => element_ty,
            None => {
                self.end_reference(taken.holder, &taken.loans);
                return Err(InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::InvalidLayout,
                    "split_at reference has no element type",
                )));
            }
        };
        let source = taken
            .source
            .clone()
            .unwrap_or_else(|| SliceSource::whole(taken.target_cell, &elements));
        let suffix_source = SliceSource {
            start: source.start + at,
            ..source.clone()
        };
        let prefix = self.split_slice_reference(
            &taken,
            source,
            &prefix_cells,
            element_ty,
            LoanOutput::SplitPrefix,
        )?;
        let suffix = match self.split_slice_reference(
            &taken,
            suffix_source,
            &suffix_cells,
            element_ty,
            LoanOutput::SplitSuffix,
        ) {
            Ok(suffix) => suffix,
            Err(error) => {
                self.end_reference(taken.holder, &taken.loans);
                return Err(error);
            }
        };
        self.end_reference(taken.holder, &taken.loans);
        let (first_ty, second_ty) = self.tuple2_types(destination.ty).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "split_at destination is not a pair",
            ))
        })?;

        self.install_tuple2(
            destination,
            RuntimeValue::Reference(prefix),
            RuntimeValue::Reference(suffix),
            first_ty,
            second_ty,
            span,
        )
    }

    fn split_slice_reference(
        &mut self,
        taken: &TakenReference,
        source: SliceSource,
        cells: &[CellId],
        element_ty: TypeId,
        output: LoanOutput,
    ) -> ExecResult<ReferenceValue> {
        let handle_cell = if cells.is_empty() {
            // An empty half has a descriptor outside its sibling's range.
            let handle = self
                .storage
                .allocate_cell(taken.target_allocation, element_ty, true)?;
            // The handle is a descriptor, not an element. It still needs a
            // present value so an empty view can be borrowed and validated.
            self.storage
                .put(handle, RuntimeValue::Unit)
                .map_err(InterpreterError::Resource)?;
            self.trace.push(TraceEvent::Allocation {
                allocation: taken.target_allocation,
                cell: handle,
                ty: element_ty,
            });
            self.trace.push(TraceEvent::CellWrite { cell: handle });
            handle
        } else {
            taken.target_cell
        };
        self.slice_reference(
            SequenceRef {
                allocation: taken.target_allocation,
                cells: cells.to_vec(),
                source,
                element_ty,
                handle_cell,
            },
            taken.authority.clone(),
            Some(output),
        )
    }

    /// Both split and recombination must retain the parent links, including
    /// those that keep an empty view's descriptor alive.
    fn slice_reference(
        &mut self,
        sequence: SequenceRef,
        parents: BTreeSet<LoanInstanceId>,
        split: Option<LoanOutput>,
    ) -> ExecResult<ReferenceValue> {
        let SequenceRef {
            allocation,
            cells,
            source,
            element_ty,
            handle_cell,
        } = sequence;
        let target_cell = cells.first().copied().unwrap_or(handle_cell);
        let holder = self.next_occurrence.alloc().map_err(|error| {
            InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::ResourceLimit,
                error.to_string(),
            ))
        })?;
        let mut target_cells = BTreeSet::new();
        let loan = if self.resource_checks {
            let mut address_requirements = BTreeSet::new();
            for cell in &cells {
                target_cells.extend(self.storage.access_footprint(*cell));
                address_requirements.extend(self.storage.inline_footprint(*cell));
            }
            if cells.is_empty() {
                // The live parent keeps the source storage in place.
                // The empty view itself pins only its descriptor, so it
                // cannot block a move through the nonempty sibling.
                target_cells.insert(target_cell);
                address_requirements.insert(target_cell);
            }
            if split.is_none() {
                self.loans
                    .check_borrow(&target_cells, RefMode::Exclusive, &parents)?;
            } else if !cells.is_empty() {
                for cell in &target_cells {
                    self.storage.value(*cell).map_err(|_| {
                        InterpreterError::Resource(ResourceError::new(
                            ResourceErrorKind::UninitializedUse,
                            format!("cannot split uninitialized slice element {cell}"),
                        ))
                    })?;
                }
            }

            let target = LoanTarget {
                access: ConcreteFootprint::from_cells(target_cells.iter().copied()),
                address_requirements,
            };
            let loan = self.loans.create_for_target(
                loan_origin(self.current_point()),
                RefMode::Exclusive,
                target,
                parents.clone(),
                holder,
                Vec::new(),
            )?;
            self.loans.mark_sequence(loan);
            let mut lifetimes = BTreeSet::new();
            for cell in &target_cells {
                if let Some(entry) = self.storage.cell(*cell) {
                    lifetimes.insert(entry.allocation);
                }
            }
            lifetimes.insert(allocation);
            self.loans.set_lifetime_requirements(loan, lifetimes);
            let controller = parents
                .iter()
                .next()
                .map(|parent| Controller::Parent(*parent))
                .unwrap_or(Controller::Root(target_cell));
            self.permissions
                .grant(loan, RefMode::Exclusive, controller, &target_cells);
            self.trace.push(TraceEvent::BorrowCreated {
                loan,
                mode: RefMode::Exclusive,
                cells: target_cells.iter().copied().collect(),
                parents: parents.iter().copied().collect(),
            });
            loan
        } else {
            self.reference_dependency(target_cell, RefMode::Exclusive, holder, &parents)?
        };
        if let Some(output) = split {
            self.record_loan_site(loan, output);
            if cells.is_empty() {
                self.slice_descriptors.insert(loan, target_cell);
            }
        }
        Ok(ReferenceValue {
            target: ReferenceTarget::new(target_cell, allocation, target_cells),
            mode: RefMode::Exclusive,
            loans: vec![loan],
            holder,
            length: Some(cells.len() as u64),
            elements: Some(cells),
            source: Some(source),
            element_ty: Some(element_ty),
        })
    }

    fn take_row_intrinsic(
        &mut self,
        index: usize,
        arguments: &[crate::mir::CallArgument],
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        let argument = arguments.first().ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "take_row expects one view reference",
            ))
        })?;
        let taken = self.take_reference_argument(index, argument, span)?;
        if taken.mode != RefMode::Exclusive {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::SharedConflict,
                "take_row requires exclusive view authority",
            )));
        }
        let snapshot = match self.row_view_at(taken.target_cell) {
            Ok(snapshot) => snapshot,
            Err(error) => {
                self.end_reference(taken.holder, &taken.loans);
                return Err(error);
            }
        };
        let payload_ty = self
            .option_payload_type(destination.ty)
            .map_err(|error| match error {
                InterpreterError::Runtime(mut runtime) => {
                    runtime.message = "take_row destination is not Option<RowView<T>>".to_owned();
                    InterpreterError::Runtime(runtime)
                }
                other => other,
            })?;
        if snapshot.indices.is_empty() {
            let value = self.build_option_none()?;
            self.install_simple(destination, value, span)?;
            self.end_reference(taken.holder, &taken.loans);
            return Ok(());
        }
        let first_indices = vec![snapshot.indices[0]];
        let remainder_indices = snapshot.indices[1..].to_vec();
        let first = self.allocate_index_row_view(
            snapshot.source,
            snapshot.source_rows,
            snapshot.columns,
            snapshot.element_ty,
            first_indices,
            snapshot.dependencies.clone(),
        )?;
        let remainder = self.allocate_index_row_view(
            snapshot.source,
            snapshot.source_rows,
            snapshot.columns,
            snapshot.element_ty,
            remainder_indices,
            snapshot.dependencies,
        )?;
        self.release_index_table(&snapshot.layout, snapshot.permission)?;
        self.storage
            .replace(taken.target_cell, RuntimeValue::RowView(remainder))
            .map_err(InterpreterError::Resource)?;
        self.trace.push(TraceEvent::CellWrite {
            cell: taken.target_cell,
        });

        let value = self.build_option_some(
            destination.allocation,
            RuntimeValue::RowView(first),
            payload_ty,
        )?;
        self.install_simple(destination, value, span)?;
        self.end_reference(taken.holder, &taken.loans);
        Ok(())
    }

    fn append_rows_intrinsic(
        &mut self,
        index: usize,
        arguments: &[crate::mir::CallArgument],
        span: Span,
    ) -> ExecResult<()> {
        let target_argument = arguments.first().ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "append_rows expects a target and incoming rows",
            ))
        })?;
        let incoming_argument = arguments.get(1).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "append_rows expects incoming rows",
            ))
        })?;
        let taken = self.take_reference_argument(index, target_argument, span)?;
        if taken.mode != RefMode::Exclusive {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::SharedConflict,
                "append_rows requires exclusive target authority",
            )));
        }
        let target = match self.row_view_at(taken.target_cell) {
            Ok(snapshot) => snapshot,
            Err(error) => {
                self.end_reference(taken.holder, &taken.loans);
                return Err(error);
            }
        };
        let incoming_value = match self.take_intrinsic_argument(index, incoming_argument, span) {
            Ok(value) => value,
            Err(error) => {
                self.end_reference(taken.holder, &taken.loans);
                return Err(error);
            }
        };
        let RuntimeValue::RowView(incoming) = incoming_value else {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "append_rows incoming value is not a RowView",
            )));
        };
        let incoming_indices = match incoming.indices() {
            Ok(indices) => indices,
            Err(error) => {
                self.end_reference(taken.holder, &taken.loans);
                return Err(InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::InvalidLayout,
                    error.to_string(),
                )));
            }
        };
        if target.source != incoming.source {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Resource(
                ResourceError::new(
                    ResourceErrorKind::InvalidIdentity,
                    "append_rows requires the same source domain",
                )
                .with_point(self.current_point()),
            ));
        }
        if target.columns != incoming.columns
            || target.source_rows != incoming.source_rows
            || target.element_ty != incoming.element_ty
        {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Resource(
                ResourceError::new(
                    ResourceErrorKind::PermissionInvariant,
                    "append_rows requires compatible view metadata",
                )
                .with_point(self.current_point()),
            ));
        }
        let mut seen: BTreeSet<u64> = target.indices.iter().copied().collect();
        for row in &incoming_indices {
            if !seen.insert(*row) {
                self.end_reference(taken.holder, &taken.loans);
                return Err(InterpreterError::Resource(
                    ResourceError::new(
                        ResourceErrorKind::PermissionInvariant,
                        format!("append_rows would duplicate source row {row}"),
                    )
                    .with_point(self.current_point()),
                ));
            }
        }
        let mut indices = target.indices.clone();
        indices.extend(incoming_indices);
        let dependencies = merge_dependencies(target.dependencies.clone(), &incoming.dependencies);
        let combined = self.allocate_index_row_view(
            target.source,
            target.source_rows,
            target.columns,
            target.element_ty,
            indices,
            dependencies,
        )?;
        self.release_index_table(&target.layout, target.permission)?;
        self.release_index_table(&incoming.layout, incoming.permission)?;
        self.storage
            .replace(taken.target_cell, RuntimeValue::RowView(combined))
            .map_err(InterpreterError::Resource)?;
        self.trace.push(TraceEvent::CellWrite {
            cell: taken.target_cell,
        });
        self.end_reference(taken.holder, &taken.loans);
        self.debug_validate()?;
        Ok(())
    }

    fn try_row_layout_intrinsic(
        &mut self,
        index: usize,
        arguments: &[crate::mir::CallArgument],
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        let view_argument = arguments.first().ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "try_row_layout expects a view and a layout",
            ))
        })?;
        let layout_argument = arguments.get(1).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "try_row_layout expects a layout",
            ))
        })?;
        let Some(result_layout) = self.program.prelude().result else {
            return Err(InterpreterError::Unsupported(UnsupportedFeature::Intrinsic));
        };
        let result_arguments = self
            .result_type_arguments(destination.ty)
            .map_err(|error| match error {
                InterpreterError::Runtime(mut runtime) => {
                    runtime.message = "try_row_layout destination is not Result<T, E>".to_owned();
                    InterpreterError::Runtime(runtime)
                }
                other => other,
            })?;
        let error_ty = match self.types.get(result_arguments[1]) {
            Some(TypeKind::Tuple(elements)) if elements.len() == 2 => elements[1],
            _ => {
                return Err(InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::InvalidLayout,
                    "try_row_layout error type is not a (RowView, LayoutError) pair",
                )))
            }
        };
        let tuple_ty = result_arguments[1];
        let view_ty = result_arguments[0];
        let value = self.take_intrinsic_argument(index, view_argument, span)?;
        let RuntimeValue::RowView(view) = value else {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "try_row_layout expects a RowView value",
            )));
        };
        let (first, count, step) = self.take_row_layout(index, layout_argument, span)?;
        let indices = view.indices().map_err(|error| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                error.to_string(),
            ))
        })?;

        if self.domains.get(view.source).is_none() {
            return self.install_result_err(
                destination,
                result_layout,
                view,
                LayoutError::SourceMismatch,
                view_ty,
                error_ty,
                tuple_ty,
                span,
            );
        }
        match validate_stride(view.source_rows, &indices, first, count, step) {
            Ok(candidate) => {
                let old_layout = view.layout;
                let group = view.permission;
                let table = old_layout.table();
                let count = u64::try_from(candidate.len())
                    .map_err(|_| InterpreterError::Limit(ExecutionLimit::Capacity))?;
                let compact = RowViewValue {
                    source: view.source,
                    permission: view.permission,
                    source_rows: view.source_rows,
                    columns: view.columns,
                    element_ty: view.element_ty,
                    layout: RowLayoutValue::Stride { first, count, step },
                    dependencies: view.dependencies,
                };
                self.release_index_table(&old_layout, group)?;
                self.trace.push(TraceEvent::RowLayoutConverted {
                    group,
                    accepted: true,
                    table,
                    released: table,
                });
                self.install_result_ok(destination, result_layout, compact, view_ty, span)
            }
            Err(error) => {
                self.trace.push(TraceEvent::RowLayoutConverted {
                    group: view.permission,
                    accepted: false,
                    table: view.layout.table(),
                    released: None,
                });
                self.install_result_err(
                    destination,
                    result_layout,
                    view,
                    error,
                    view_ty,
                    error_ty,
                    tuple_ty,
                    span,
                )
            }
        }
    }

    fn element_mut_intrinsic(
        &mut self,
        index: usize,
        arguments: &[crate::mir::CallArgument],
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        let view_argument = arguments.first().ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "element_mut expects a view, row, and column",
            ))
        })?;
        let row_argument = arguments.get(1).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "element_mut expects a row index",
            ))
        })?;
        let column_argument = arguments.get(2).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "element_mut expects a column index",
            ))
        })?;
        let row = self.intrinsic_usize(index, row_argument, span)?;
        let column = self.intrinsic_usize(index, column_argument, span)?;
        let taken = self.take_reference_argument(index, view_argument, span)?;
        if taken.mode != RefMode::Exclusive {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::SharedConflict,
                "element_mut requires exclusive view authority",
            )));
        }
        let snapshot = match self.row_view_at(taken.target_cell) {
            Ok(snapshot) => snapshot,
            Err(error) => {
                self.end_reference(taken.holder, &taken.loans);
                return Err(error);
            }
        };
        let Some(domain) = self.domains.get(snapshot.source) else {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::InvalidIdentity,
                "element_mut view names a missing source domain",
            )));
        };
        let source_origin = domain.origin;
        let view_rows = u64::try_from(snapshot.indices.len())
            .map_err(|_| InterpreterError::Limit(ExecutionLimit::Capacity))?;
        if row >= view_rows || column >= snapshot.columns {
            // Bounds failure is a source abort: no source cleanup runs.
            return Err(InterpreterError::Abort {
                reason: AbortReason::new(
                    AbortReasonKind::BoundsFailure,
                    format!(
                        "element index ({row}, {column}) is outside the {}x{} view",
                        view_rows, snapshot.columns
                    ),
                ),
                span,
            });
        }
        if self.resource_checks && taken.authority.is_empty() {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::ExclusiveConflict,
                "element_mut requires held view authority",
            )));
        }
        // Indexing uses the snapshot's descriptor representation: stored
        // membership for an index table, checked stride arithmetic after
        // compaction. It never re-runs the classifier or reads a released
        // table.
        let row_index = usize::try_from(row).map_err(|_| InterpreterError::Abort {
            reason: AbortReason::new(
                AbortReasonKind::BoundsFailure,
                "element row exceeds the host index size",
            ),
            span,
        })?;
        let Some(source_row) = snapshot.indices.get(row_index).copied() else {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                "element row is outside the held view membership",
            )));
        };
        let Some(location) = self.matrix_locations.get(&snapshot.source).cloned() else {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::InvalidIdentity,
                "element_mut source matrix is not registered",
            )));
        };
        if location.columns != snapshot.columns
            || location.element_ty != snapshot.element_ty
            || location.rows != snapshot.source_rows
            || source_row >= location.rows
        {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::PermissionInvariant,
                "element_mut view metadata does not match its source matrix",
            )));
        }
        let position = source_row
            .checked_mul(location.columns)
            .and_then(|offset| offset.checked_add(column));
        let Some(cell) = position.and_then(|position| {
            usize::try_from(position)
                .ok()
                .and_then(|position| location.elements.get(position).copied())
        }) else {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Abort {
                reason: AbortReason::new(
                    AbortReasonKind::BoundsFailure,
                    "element cell index exceeds the source matrix",
                ),
                span,
            });
        };
        if !self.storage.allocation_is_live(location.allocation) || !self.storage.is_live(cell) {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::StaleReference,
                "element_mut source cell is no longer live",
            )));
        }
        // The child loan is delegated from the borrowed view and from the view
        // descriptor's retained source dependencies. Authority is not copied:
        // the child borrows the existing loans and the view descriptor remains
        // suspended until the child ends.
        let mut parents = taken.authority.clone();
        for dependency in &snapshot.dependencies {
            parents.extend(dependency.loans.iter().copied());
        }
        let holder = self.next_occurrence.alloc().map_err(|error| {
            InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::ResourceLimit,
                error.to_string(),
            ))
        })?;
        if !self.resource_checks {
            let loans = if self.program.has_destructors() || !parents.is_empty() {
                vec![self.reference_dependency(cell, RefMode::Exclusive, holder, &parents)?]
            } else {
                Vec::new()
            };
            self.end_reference(taken.holder, &taken.loans);
            let reference = RuntimeValue::Reference(ReferenceValue {
                target: ReferenceTarget::new(cell, location.allocation, BTreeSet::new()),
                mode: RefMode::Exclusive,
                loans,
                holder,
                elements: None,
                source: None,
                length: None,
                element_ty: Some(snapshot.element_ty),
            });
            return self.install_simple(destination, reference, span);
        }
        let target_cells = self.storage.access_footprint(cell);
        if target_cells.is_empty() {
            self.end_reference(taken.holder, &taken.loans);
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::PermissionInvariant,
                "element_mut produced an empty cell footprint",
            )));
        }
        for parent in &parents {
            if self.loans.get(*parent).is_none() {
                self.end_reference(taken.holder, &taken.loans);
                return Err(InterpreterError::Resource(ResourceError::new(
                    ResourceErrorKind::DanglingLoan,
                    format!("element_mut view depends on missing loan {parent}"),
                )));
            }
        }
        self.loans
            .check_borrow(&target_cells, RefMode::Exclusive, &parents)
            .map_err(InterpreterError::Resource)?;
        let origin = loan_origin(self.current_point());
        let target = ConcreteFootprint::from_cells(target_cells.iter().copied());
        let restoration = parents
            .iter()
            .map(|parent| RestorationObligation {
                parent: *parent,
                cells: Arc::new(target_cells.clone()),
            })
            .collect::<Vec<_>>();
        let loan = self.loans.create(
            origin,
            RefMode::Exclusive,
            target,
            parents.clone(),
            holder,
            restoration,
        )?;
        // The consumed view reference stays pinned by the child loan.
        self.end_reference(taken.holder, &taken.loans);
        self.loans
            .set_address_requirements(loan, target_cells.clone());
        let mut lifetimes = BTreeSet::new();
        lifetimes.insert(location.allocation);
        for cell in &target_cells {
            if let Some(entry) = self.storage.cell(*cell) {
                lifetimes.insert(entry.allocation);
            }
        }
        self.loans.set_lifetime_requirements(loan, lifetimes);
        let controller = parents
            .iter()
            .next()
            .map(|parent| Controller::Parent(*parent))
            .unwrap_or(Controller::Root(taken.target_cell));
        self.permissions
            .grant(loan, RefMode::Exclusive, controller, &target_cells);
        let metadata = SourceCellLoan {
            cell,
            source: snapshot.source,
            source_origin,
            row,
            column,
            source_row,
            origin,
        };
        self.source_cell_loans.insert(loan, metadata);
        self.record_loan_site(loan, LoanOutput::MatrixElement);
        self.trace.push(TraceEvent::ElementBorrowed {
            loan,
            cell,
            source: snapshot.source,
            row,
            column,
            source_row,
            origin,
        });
        let reference = RuntimeValue::Reference(ReferenceValue {
            target: ReferenceTarget::new(cell, location.allocation, target_cells),
            mode: RefMode::Exclusive,
            loans: vec![loan],
            holder,
            elements: None,
            source: None,
            length: None,
            element_ty: Some(snapshot.element_ty),
        });

        self.install_simple(destination, reference, span)
    }

    fn note_source_cell_write(&mut self, destination: &PlaceRef) -> ExecResult<()> {
        let mut written = BTreeSet::new();
        for loan in &destination.authority {
            let Some(metadata) = self.source_cell_loans.get(loan).copied() else {
                continue;
            };
            if metadata.cell != destination.cell {
                let Some(instance) = self.loans.get(*loan) else {
                    return Err(InterpreterError::Resource(ResourceError::new(
                        ResourceErrorKind::DanglingLoan,
                        format!("element loan {loan} disappeared before its write"),
                    )));
                };
                if !instance.target.contains(destination.cell) {
                    return Err(InterpreterError::Resource(ResourceError::new(
                        ResourceErrorKind::PermissionInvariant,
                        format!(
                            "element loan {} authorized cell {} but the write reached {}",
                            loan, metadata.cell, destination.cell
                        ),
                    )));
                }
            }
            if written.insert(*loan) {
                self.trace.push(TraceEvent::SourceCellWritten {
                    cell: destination.cell,
                    source: metadata.source,
                    source_origin: metadata.source_origin,
                    row: metadata.row,
                    column: metadata.column,
                    source_row: metadata.source_row,
                    origin: metadata.origin,
                });
            }
        }
        Ok(())
    }

    fn take_row_layout(
        &mut self,
        index: usize,
        argument: &crate::mir::CallArgument,
        span: Span,
    ) -> ExecResult<(u64, u64, u64)> {
        self.consume_intrinsic_argument(index, argument, span, Self::row_layout_fields)
    }

    fn row_layout_fields(&self, value: &RuntimeValue) -> ExecResult<(u64, u64, u64)> {
        let RuntimeValue::Aggregate(aggregate) = value else {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "try_row_layout expects a RowLayout record",
            )));
        };
        let invalid = |message| RuntimeError::new(RuntimeErrorKind::InvalidLayout, message);
        let layout = self.program.prelude().row_layout.ok_or_else(|| {
            invalid("runtime prelude is missing the registered RowLayout definition")
        })?;
        let AggregateShape::Record { definition, fields } = &aggregate.shape else {
            return Err(invalid("try_row_layout expects the registered RowLayout record").into());
        };
        if *definition != layout.definition {
            return Err(invalid(
                "try_row_layout record is not the registered RowLayout definition",
            )
            .into());
        }
        let read = |id| -> ExecResult<u64> {
            let cell = fields
                .iter()
                .position(|(field, _)| *field == id)
                .and_then(|index| aggregate.components.get(index))
                .ok_or_else(|| invalid("RowLayout is missing a registered field"))?;
            let value = self.storage.value(*cell)?;
            let RuntimeValue::Integer(integer) = value else {
                return Err(InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::TypeMismatch,
                    "RowLayout fields must be integers",
                )));
            };
            if integer.ty().is_signed() && integer.as_i128() < 0 {
                return Err(InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::TypeMismatch,
                    "RowLayout fields cannot be negative",
                )));
            }
            u64::try_from(integer.as_u128()).map_err(|_| {
                InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::TypeMismatch,
                    "RowLayout field exceeds the target size",
                ))
            })
        };
        Ok((read(layout.first)?, read(layout.count)?, read(layout.step)?))
    }

    fn recombine_rows_intrinsic(
        &mut self,
        index: usize,
        arguments: &[crate::mir::CallArgument],
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        let left_argument = arguments.first().ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "recombine_rows expects two views",
            ))
        })?;
        let right_argument = arguments.get(1).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "recombine_rows expects two views",
            ))
        })?;
        let left_value = self.take_intrinsic_argument(index, left_argument, span)?;
        let right_value = self.take_intrinsic_argument(index, right_argument, span)?;
        let (RuntimeValue::RowView(left), RuntimeValue::RowView(right)) = (left_value, right_value)
        else {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "recombine_rows expects RowView values",
            )));
        };
        let left_indices = left.indices().map_err(|error| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                error.to_string(),
            ))
        })?;
        let right_indices = right.indices().map_err(|error| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                error.to_string(),
            ))
        })?;
        if left.source != right.source {
            return Err(InterpreterError::Resource(
                ResourceError::new(
                    ResourceErrorKind::InvalidIdentity,
                    "recombine_rows requires the same source domain",
                )
                .with_point(self.current_point()),
            ));
        }
        if left.source_rows != right.source_rows
            || left.columns != right.columns
            || left.element_ty != right.element_ty
        {
            return Err(InterpreterError::Resource(
                ResourceError::new(
                    ResourceErrorKind::PermissionInvariant,
                    "recombine_rows requires compatible view metadata",
                )
                .with_point(self.current_point()),
            ));
        }
        let indices = match recombine_membership(left.source_rows, &left_indices, &right_indices) {
            Ok(indices) => indices,
            Err(error) => {
                let message = match error {
                    RecombinationError::OutOfDomain(row) => {
                        format!("recombine_rows names out-of-domain row {row}")
                    }
                    RecombinationError::DuplicateRow(row) => {
                        format!("recombine_rows duplicates source row {row}")
                    }
                    RecombinationError::IncompleteCoverage {
                        covered,
                        source_rows,
                    } => format!("recombine_rows covers {covered} of {source_rows} source rows"),
                };
                return Err(InterpreterError::Resource(
                    ResourceError::new(ResourceErrorKind::PermissionInvariant, message)
                        .with_point(self.current_point()),
                ));
            }
        };
        let dependencies = merge_dependencies(left.dependencies, &right.dependencies);
        let combined = self.allocate_index_row_view(
            left.source,
            left.source_rows,
            left.columns,
            left.element_ty,
            indices,
            dependencies,
        )?;
        self.release_index_table(&left.layout, left.permission)?;
        self.release_index_table(&right.layout, right.permission)?;

        self.install_row_view(destination, combined, span)
    }

    fn parse_i64_intrinsic(
        &mut self,
        index: usize,
        arguments: &[crate::mir::CallArgument],
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        let Some(layout) = self.program.prelude().parse_i64 else {
            return Err(InterpreterError::Unsupported(UnsupportedFeature::Intrinsic));
        };
        let argument = arguments.first().ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "parse_i64 expects one byte sequence argument",
            ))
        })?;
        let bytes = self.take_parse_bytes(index, argument, span)?;
        let result_arguments = self
            .result_type_arguments(destination.ty)
            .map_err(|error| match error {
                InterpreterError::Runtime(mut runtime) => {
                    runtime.message = "parse_i64 destination is not Result<T, E>".to_owned();
                    InterpreterError::Runtime(runtime)
                }
                other => other,
            })?;

        self.ensure_vacant(destination)
            .map_err(|error| attach_resource_point(error, span))?;
        let parsed = parse_i64_bytes(&bytes);
        let value = match parsed {
            Some(value) => {
                self.build_result_ok(destination.allocation, layout, result_arguments[0], value)?
            }
            None => self.build_result_err(destination.allocation, layout, result_arguments[1])?,
        };
        self.storage
            .put(destination.cell, value)
            .map_err(InterpreterError::Resource)?;
        self.trace.push(TraceEvent::CellWrite {
            cell: destination.cell,
        });
        self.debug_validate()?;
        Ok(())
    }

    fn take_parse_bytes(
        &mut self,
        index: usize,
        argument: &crate::mir::CallArgument,
        span: Span,
    ) -> ExecResult<Vec<u8>> {
        let value = self.take_intrinsic_argument(index, argument, span)?;
        match value {
            RuntimeValue::Bytes(bytes) => Ok(bytes),
            RuntimeValue::Reference(reference) => {
                self.validate_reference(&reference)?;
                let bytes = self.reference_byte_sequence(
                    &reference,
                    "parse_i64 argument is not a byte sequence",
                )?;
                self.end_reference(reference.holder, &reference.loans);
                Ok(bytes)
            }
            _ => Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "parse_i64 argument is not a byte sequence",
            ))),
        }
    }

    /// Check both the descriptor and authority over every byte passed to
    /// the C host or a compiler service.
    fn validate_byte_access(&self, reference: &ReferenceValue, mode: RefMode) -> ExecResult<()> {
        self.validate_reference(reference)?;
        if reference.mode != mode {
            return Err(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "byte slice has the wrong borrow mode",
            )
            .into());
        }
        if !self.resource_checks {
            return Ok(());
        }
        let authority = reference.loans.iter().copied().collect();
        let cells = reference
            .elements
            .as_deref()
            .unwrap_or_else(|| std::slice::from_ref(&reference.target.cell));
        for &cell in cells {
            self.check_access(cell, mode == RefMode::Exclusive, &authority)?;
        }
        Ok(())
    }

    /// Read a byte sequence through a validated reference.
    ///
    /// A byte string constant is one cell holding `RuntimeValue::Bytes`. A
    /// `&[u8]` view over an owned `Array`, an inline array, or another slice is
    /// a sequence reference whose element cells each hold one `u8`.
    fn reference_byte_sequence(
        &self,
        reference: &ReferenceValue,
        mismatch: &str,
    ) -> ExecResult<Vec<u8>> {
        if !self.storage.allocation_is_live(reference.target.allocation) {
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::DeadAllocation,
                "byte sequence reference allocation was released".to_string(),
            )));
        }
        if let Some(elements) = &reference.elements {
            let mut bytes = Vec::new();
            bytes
                .try_reserve_exact(elements.len())
                .map_err(|_| InterpreterError::Limit(ExecutionLimit::Capacity))?;
            for cell in elements {
                if !self.storage.is_live(*cell) {
                    return Err(InterpreterError::Resource(ResourceError::new(
                        ResourceErrorKind::StaleReference,
                        format!("byte sequence element cell {cell} is no longer live"),
                    )));
                }
                match self.storage.value(*cell)? {
                    RuntimeValue::Integer(value) => {
                        let byte = u8::try_from(value.as_u128()).map_err(|_| {
                            InterpreterError::Runtime(RuntimeError::new(
                                RuntimeErrorKind::TypeMismatch,
                                mismatch,
                            ))
                        })?;
                        bytes.push(byte);
                    }
                    _ => {
                        return Err(InterpreterError::Runtime(RuntimeError::new(
                            RuntimeErrorKind::TypeMismatch,
                            mismatch,
                        )))
                    }
                }
            }
            return Ok(bytes);
        }
        if !self.storage.is_live(reference.target.cell) {
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::StaleReference,
                format!(
                    "byte sequence reference target cell {} is no longer live",
                    reference.target.cell
                ),
            )));
        }
        match self.storage.value(reference.target.cell)? {
            RuntimeValue::Bytes(bytes) => Ok(bytes.clone()),
            _ => Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                mismatch,
            ))),
        }
    }

    fn result_type_arguments(&self, ty: TypeId) -> ExecResult<Vec<TypeId>> {
        let Some(TypeKind::Nominal {
            definition,
            arguments,
        }) = self.types.get(ty)
        else {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "Result destination is not a nominal type",
            )));
        };
        let Some(expected) = self.program.prelude().result_definition else {
            return Err(InterpreterError::Unsupported(UnsupportedFeature::Intrinsic));
        };
        if arguments.len() != 2 || *definition != expected {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                format!("destination type {ty} is not the registered Result definition"),
            )));
        }
        Ok(arguments.clone())
    }

    fn build_result_ok(
        &mut self,
        allocation: AllocationId,
        layout: ParseI64Layout,
        value_ty: TypeId,
        value: i64,
    ) -> ExecResult<RuntimeValue> {
        let payload_cell = self.storage.allocate_cell(allocation, value_ty, true)?;
        self.trace.push(TraceEvent::Allocation {
            allocation,
            cell: payload_cell,
            ty: value_ty,
        });
        self.storage
            .put(
                payload_cell,
                RuntimeValue::Integer(IntegerValue::from_i128(IntType::I64, value as i128)),
            )
            .map_err(InterpreterError::Resource)?;
        Ok(RuntimeValue::Aggregate(AggregateValue {
            shape: AggregateShape::Variant {
                variant: layout.ok_variant,
                payload_types: vec![value_ty],
            },
            components: vec![payload_cell],
        }))
    }

    fn build_result_err(
        &mut self,
        allocation: AllocationId,
        layout: ParseI64Layout,
        error_ty: TypeId,
    ) -> ExecResult<RuntimeValue> {
        let payload_cell = self.storage.allocate_cell(allocation, error_ty, true)?;
        self.trace.push(TraceEvent::Allocation {
            allocation,
            cell: payload_cell,
            ty: error_ty,
        });
        self.storage
            .put(
                payload_cell,
                RuntimeValue::Aggregate(AggregateValue {
                    shape: AggregateShape::Variant {
                        variant: layout.invalid_variant,
                        payload_types: Vec::new(),
                    },
                    components: Vec::new(),
                }),
            )
            .map_err(InterpreterError::Resource)?;
        Ok(RuntimeValue::Aggregate(AggregateValue {
            shape: AggregateShape::Variant {
                variant: layout.err_variant,
                payload_types: vec![error_ty],
            },
            components: vec![payload_cell],
        }))
    }

    fn intrinsic_kind(&self, intrinsic: IntrinsicId) -> Option<IntrinsicKind> {
        self.program.intrinsic_kind(intrinsic)
    }

    fn take_intrinsic_argument(
        &mut self,
        index: usize,
        argument: &crate::mir::CallArgument,
        span: Span,
    ) -> ExecResult<RuntimeValue> {
        match argument.operand {
            crate::mir::Operand::Constant(constant) => self.constant_value(constant),
            crate::mir::Operand::Local(local) => {
                let cell = self.local_cell(index, local)?;
                let allocation = self
                    .storage
                    .cell(cell)
                    .map(|entry| entry.allocation)
                    .ok_or_else(|| {
                        InterpreterError::Runtime(RuntimeError::new(
                            RuntimeErrorKind::InvalidIdentity,
                            format!("argument cell {cell} does not exist"),
                        ))
                    })?;
                self.take_operand_value(index, argument.operand, allocation, span)
            }
        }
    }

    /// Read an argument in place when the intrinsic needs only its metadata.
    /// The caller's temporary owns the value and releases its components.
    fn consume_intrinsic_argument<T>(
        &mut self,
        index: usize,
        argument: &crate::mir::CallArgument,
        span: Span,
        read: impl FnOnce(&Self, &RuntimeValue) -> ExecResult<T>,
    ) -> ExecResult<T> {
        match argument.operand {
            crate::mir::Operand::Constant(id) => {
                let value = self.constant_value(id)?;
                let result = read(self, &value);
                if let RuntimeValue::Reference(reference) = value {
                    self.end_reference(reference.holder, &reference.loans);
                }
                result
            }
            crate::mir::Operand::Local(local) => {
                let cell = self.local_cell(index, local)?;
                let result = read(self, self.storage.value(cell)?)?;
                self.cleanup_cell(
                    cell,
                    CleanupReason::Temporary,
                    false,
                    false,
                    &BTreeSet::new(),
                    span,
                )?;
                Ok(result)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn execute_generator_constructor(
        &mut self,
        caller_index: usize,
        caller_body: &TypedBody,
        generator_body: BodyId,
        type_arguments: &[TypeId],
        arguments: &[crate::mir::CallArgument],
        destination: PlaceId,
        continuation: BlockId,
        span: Span,
    ) -> ExecResult<()> {
        let layout = self.program.frame_layout(generator_body).cloned().ok_or(
            InterpreterError::Unsupported(UnsupportedFeature::GeneratorFrameLayout),
        )?;
        let program = self.program;
        let body = program.body(generator_body).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::UnknownBody,
                format!("generator body {generator_body} is not in the runtime program"),
            ))
        })?;
        if body.kind != crate::mir::BodyKind::Generator {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                format!("body {generator_body} is not a generator"),
            )));
        }
        let destination_ref = self.resolve_place(caller_body, caller_index, destination)?;
        self.ensure_vacant(&destination_ref)
            .map_err(|error| attach_resource_point(error, span))?;

        let parameter_locals: Vec<(LocalId, TypeId)> = body
            .iter_locals()
            .filter(|(_, declaration)| declaration.role == crate::mir::LocalRole::Parameter)
            .map(|(local, declaration)| (local, declaration.ty))
            .collect();
        if parameter_locals.len() != arguments.len() {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                format!(
                    "generator constructor passes {} argument(s), body has {} parameter local(s)",
                    arguments.len(),
                    parameter_locals.len()
                ),
            )));
        }

        let allocation = self
            .storage
            .allocate_allocation(AllocationKind::Frame, Some(destination_ref.cell))?;
        let bindings = self.body_bindings(generator_body, type_arguments)?;
        let mut locals = Vec::new();
        for (local, declaration) in body.iter_locals() {
            let index = local.index();
            while locals.len() <= index {
                locals.push(CellId::from_u64(u64::MAX));
            }
            let ty = self.types.substitute(declaration.ty, &bindings);
            let cell = self.storage.allocate_cell(allocation, ty, false)?;
            self.trace.push(TraceEvent::Allocation {
                allocation,
                cell,
                ty,
            });
            locals[index] = cell;
        }

        for ((local, _ty), argument) in parameter_locals.iter().zip(arguments.iter()) {
            let parameter_cell = locals.get(local.index()).copied().ok_or_else(|| {
                InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::UnknownLocal,
                    format!("generator parameter {local} has no frame cell"),
                ))
            })?;
            self.storage.mark_live(parameter_cell)?;
            self.trace.push(TraceEvent::StorageLive {
                cell: parameter_cell,
            });
            let parameter_allocation = self
                .storage
                .cell(parameter_cell)
                .map(|entry| entry.allocation)
                .ok_or_else(|| {
                    InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::InvalidIdentity,
                        format!("generator parameter cell {parameter_cell} disappeared"),
                    ))
                })?;
            match argument.convention {
                ArgumentConvention::CallableEnvironment => {
                    return Err(InterpreterError::Unsupported(
                        UnsupportedFeature::CallArgument,
                    ))
                }
                ArgumentConvention::Vacant
                | ArgumentConvention::Value
                | ArgumentConvention::Reference(_) => {
                    let value = self.take_argument_value(
                        caller_index,
                        argument,
                        parameter_allocation,
                        span,
                    )?;
                    self.storage
                        .put(parameter_cell, value)
                        .map_err(InterpreterError::Resource)?;
                    self.trace.push(TraceEvent::CellWrite {
                        cell: parameter_cell,
                    });
                }
            }
        }

        let state = layout.constructor_entry;
        let state_data = layout.states.get(state.index()).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                format!("generator {generator_body} has no constructor frame state"),
            ))
        })?;
        let frame = RuntimeValue::GeneratorFrame {
            bindings,
            body: generator_body,
            state,
            locals,
            completed: false,
            active_scopes: state_data.active_scopes.clone(),
            cleanup_set: state_data.cleanup_set,
            outward_loans: Vec::new(),
            allocation,
        };
        self.storage
            .put(destination_ref.cell, frame)
            .map_err(InterpreterError::Resource)?;
        self.trace.push(TraceEvent::CellWrite {
            cell: destination_ref.cell,
        });
        self.debug_validate()?;
        self.activations[caller_index].point = ProgramPoint::new(continuation, 0);
        Ok(())
    }

    fn execute_generator_resume(
        &mut self,
        caller_index: usize,
        caller_body: &TypedBody,
        frame_place: PlaceId,
        destination: PlaceId,
        continuation: BlockId,
        span: Span,
    ) -> ExecResult<()> {
        let receiver = self.resolve_place(caller_body, caller_index, frame_place)?;
        if !self.storage.is_live(receiver.cell) {
            return Err(InterpreterError::Resource(
                ResourceError::new(
                    ResourceErrorKind::StaleReference,
                    format!("resume receiver cell {} is not live", receiver.cell),
                )
                .with_point(self.current_point()),
            ));
        }
        let mut consumed_reference = None;
        let frame_cell = match self.storage.value(receiver.cell)? {
            RuntimeValue::Reference(reference) => {
                if reference.mode != RefMode::Exclusive {
                    return Err(InterpreterError::Resource(
                        ResourceError::new(
                            ResourceErrorKind::ExclusiveConflict,
                            "resume requires an exclusive frame reference",
                        )
                        .with_point(self.current_point()),
                    ));
                }
                self.validate_reference(reference)?;
                let target = reference.target.cell;
                let holder = reference.holder;
                let loans = reference.loans.clone();
                let taken = self.storage.take(receiver.cell)?;
                if !matches!(taken, RuntimeValue::Reference(_)) {
                    return Err(InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::InvalidIdentity,
                        "resume receiver changed while it was read",
                    )));
                }
                consumed_reference = Some((holder, loans));
                target
            }
            RuntimeValue::GeneratorFrame { .. } => receiver.cell,
            _ => {
                return Err(InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::TypeMismatch,
                    format!(
                        "resume receiver cell {} does not hold a generator frame or exclusive reference",
                        receiver.cell
                    ),
                )))
            }
        };

        let snapshot = self.frame_snapshot_at(frame_cell)?.ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                format!("resume target cell {frame_cell} does not hold a generator frame"),
            ))
        })?;
        if let Some((holder, loans)) = consumed_reference {
            self.end_reference(holder, &loans);
        }

        if let Some(loan) = self.surviving_outward_loan(&snapshot) {
            return Err(InterpreterError::Resource(
                ResourceError::new(
                    ResourceErrorKind::ExternalSurvivor,
                    format!("generator resume is blocked by surviving yielded loan {loan}"),
                )
                .with_point(self.current_point()),
            ));
        }

        if snapshot.completed {
            let none = self.build_option_none()?;
            return self.finish_resume(caller_index, destination, continuation, none, span);
        }

        let layout = self.program.frame_layout(snapshot.body).cloned().ok_or(
            InterpreterError::Unsupported(UnsupportedFeature::GeneratorFrameLayout),
        )?;
        let program = self.program;
        let body = program.body(snapshot.body).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::UnknownBody,
                format!(
                    "generator body {} is not in the runtime program",
                    snapshot.body
                ),
            ))
        })?;
        let state_data = layout.states.get(snapshot.state.index()).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                format!(
                    "generator {} has no frame state {}",
                    snapshot.body, snapshot.state
                ),
            ))
        })?;
        let resume_block = state_data.resume_block.unwrap_or(body.entry);

        if let Some(limit) = self.limits.max_activations {
            if self.activations.len() as u64 >= limit {
                return Err(InterpreterError::Limit(ExecutionLimit::Activations));
            }
        }
        let id = self.next_activation.alloc().map_err(|error| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::ResourceLimit,
                error.to_string(),
            ))
        })?;
        let activation = Activation {
            observed_layout: 0,
            id,
            body: snapshot.body,
            pending_cleanup: None,
            drop_receiver: None,
            bindings: snapshot.bindings,
            locals: snapshot.locals,
            point: ProgramPoint::new(resume_block, 0),
            return_to: Some(ReturnContinuation {
                caller: self.activations[caller_index].id,
                destination,
                continuation: ProgramPoint::new(continuation, 0),
            }),
            frame: Some(frame_cell),
        };
        self.activations.push(activation);
        let _ = span;
        Ok(())
    }

    fn suspend_generator(
        &mut self,
        index: usize,
        body: &TypedBody,
        yielded: crate::mir::Operand,
        state: FrameStateId,
        continuation: BlockId,
        span: Span,
    ) -> ExecResult<Step> {
        let frame_cell = self.activations[index].frame.ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidIdentity,
                "suspend reached without a generator frame",
            ))
        })?;
        let layout =
            self.program
                .frame_layout(body.id)
                .cloned()
                .ok_or(InterpreterError::Unsupported(
                    UnsupportedFeature::GeneratorFrameLayout,
                ))?;
        let state_data = layout.states.get(state.index()).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                format!("generator {} has no frame state {state}", body.id),
            ))
        })?;
        if state_data.resume_block != Some(continuation) {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                format!("suspension state {state} does not name continuation {continuation}"),
            )));
        }

        let return_to = self.activations[index].return_to.ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidIdentity,
                "suspended generator has no return continuation",
            ))
        })?;
        let payload_ty = match yielded {
            crate::mir::Operand::Local(local) => self
                .storage
                .cell(self.local_cell(index, local)?)
                .map(|c| c.ty),
            crate::mir::Operand::Constant(constant) => self.constant_type_id(constant),
        }
        .ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "yielded operand has no concrete type",
            ))
        })?;
        let outward_loans = self.operand_loans(index, body, yielded);
        let activation_id = self.activations[index].id;

        let caller_body_id = self
            .activations
            .iter()
            .find(|activation| activation.id == return_to.caller)
            .map(|activation| activation.body)
            .ok_or_else(|| {
                InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::InvalidIdentity,
                    "generator caller activation is not active",
                ))
            })?;
        let caller_body = self.program.body(caller_body_id).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::UnknownBody,
                format!("caller body {caller_body_id} is not in the runtime program"),
            ))
        })?;
        let caller_index = self
            .activations
            .iter()
            .position(|activation| activation.id == return_to.caller)
            .ok_or_else(|| {
                InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::InvalidIdentity,
                    "generator caller activation is not active",
                ))
            })?;
        let destination = self.resolve_place(caller_body, caller_index, return_to.destination)?;
        self.ensure_vacant(&destination)?;
        let value = self.take_operand_value(index, yielded, destination.allocation, span)?;
        let some = self.build_option_some(destination.allocation, value, payload_ty)?;

        match self.storage.value_mut(frame_cell)? {
            RuntimeValue::GeneratorFrame {
                state: frame_state,
                active_scopes,
                cleanup_set,
                outward_loans: frame_loans,
                ..
            } => {
                *frame_state = state;
                *active_scopes = state_data.active_scopes.clone();
                *cleanup_set = state_data.cleanup_set;
                *frame_loans = outward_loans;
            }
            _ => {
                return Err(InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::InvalidIdentity,
                    "generator frame disappeared during suspension",
                )))
            }
        }

        self.storage
            .put(destination.cell, some)
            .map_err(InterpreterError::Resource)?;
        self.trace.push(TraceEvent::CellWrite {
            cell: destination.cell,
        });
        self.trace.push(TraceEvent::Suspension {
            activation: activation_id,
            body: body.id,
        });
        if self.activations.len() == index + 1 {
            self.activations.pop();
        } else {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidIdentity,
                "suspended generator activation is not the innermost activation",
            )));
        }
        self.activations[caller_index].point = return_to.continuation;
        self.debug_validate()?;
        Ok(Step::Continue)
    }

    fn complete_generator(
        &mut self,
        index: usize,
        body: &TypedBody,
        span: Span,
    ) -> ExecResult<Step> {
        let frame_cell = self.activations[index].frame.ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidIdentity,
                "generator completion reached without a frame",
            ))
        })?;
        let return_to = self.activations[index].return_to.ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidIdentity,
                "generator completion has no return continuation",
            ))
        })?;
        let snapshot = self.frame_snapshot_at(frame_cell)?.ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidIdentity,
                "generator frame disappeared before completion",
            ))
        })?;
        if let Some(loan) = self.surviving_outward_loan(&snapshot) {
            return Err(InterpreterError::Resource(
                ResourceError::new(
                    ResourceErrorKind::ExternalSurvivor,
                    format!("generator completion is blocked by surviving yielded loan {loan}"),
                )
                .with_point(self.current_point()),
            ));
        }
        if !snapshot.completed {
            self.cleanup_generator_frame(
                &snapshot,
                true,
                false,
                &BTreeSet::new(),
                CleanupReason::Return,
                span,
            )?;
        }
        let layout =
            self.program
                .frame_layout(body.id)
                .cloned()
                .ok_or(InterpreterError::Unsupported(
                    UnsupportedFeature::GeneratorFrameLayout,
                ))?;
        let completed_data = layout.states.get(layout.completed_state.index());
        match self.storage.value_mut(frame_cell)? {
            RuntimeValue::GeneratorFrame {
                state,
                completed,
                active_scopes,
                cleanup_set,
                outward_loans,
                ..
            } => {
                *state = layout.completed_state;
                *completed = true;
                *active_scopes = completed_data
                    .map(|data| data.active_scopes.clone())
                    .unwrap_or_default();
                if let Some(data) = completed_data {
                    *cleanup_set = data.cleanup_set;
                }
                outward_loans.clear();
            }
            _ => {
                return Err(InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::InvalidIdentity,
                    "generator frame disappeared during completion",
                )))
            }
        }

        let caller_index = self
            .activations
            .iter()
            .position(|activation| activation.id == return_to.caller)
            .ok_or_else(|| {
                InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::InvalidIdentity,
                    "generator caller activation is not active",
                ))
            })?;
        let caller_body_id = self.activations[caller_index].body;
        let caller_body = self.program.body(caller_body_id).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::UnknownBody,
                format!("caller body {caller_body_id} is not in the runtime program"),
            ))
        })?;
        let destination = self.resolve_place(caller_body, caller_index, return_to.destination)?;
        self.ensure_vacant(&destination)?;
        let none = self.build_option_none()?;
        self.storage
            .put(destination.cell, none)
            .map_err(InterpreterError::Resource)?;
        self.trace.push(TraceEvent::CellWrite {
            cell: destination.cell,
        });
        if self.activations.len() == index + 1 {
            self.activations.pop();
        } else {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidIdentity,
                "completed generator activation is not the innermost activation",
            )));
        }
        self.activations[caller_index].point = return_to.continuation;
        self.debug_validate()?;
        Ok(Step::Continue)
    }

    fn finish_resume(
        &mut self,
        _generator_index: usize,
        destination: PlaceId,
        continuation: BlockId,
        value: RuntimeValue,
        span: Span,
    ) -> ExecResult<()> {
        let _ = span;
        let caller_index = self.activations.len().checked_sub(1).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::InvalidIdentity,
                "no caller activation for completed resume",
            ))
        })?;
        let caller_body_id = self.activations[caller_index].body;
        let caller_body = self.program.body(caller_body_id).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::UnknownBody,
                format!("caller body {caller_body_id} is not in the runtime program"),
            ))
        })?;
        let destination_ref = self.resolve_place(caller_body, caller_index, destination)?;
        self.ensure_vacant(&destination_ref)?;
        self.storage
            .put(destination_ref.cell, value)
            .map_err(InterpreterError::Resource)?;
        self.trace.push(TraceEvent::CellWrite {
            cell: destination_ref.cell,
        });
        self.activations[caller_index].point = ProgramPoint::new(continuation, 0);
        self.debug_validate()?;
        Ok(())
    }

    fn frame_snapshot_at(&self, cell: CellId) -> ExecResult<Option<FrameSnapshot>> {
        match self.storage.value(cell) {
            Ok(RuntimeValue::GeneratorFrame {
                bindings,
                body,
                state,
                locals,
                completed,
                active_scopes,
                outward_loans,
                allocation,
                ..
            }) => Ok(Some(FrameSnapshot {
                bindings: bindings.clone(),
                body: *body,
                state: *state,
                locals: locals.clone(),
                completed: *completed,
                active_scopes: active_scopes.clone(),
                outward_loans: outward_loans.clone(),
                allocation: *allocation,
            })),
            Ok(_) => Ok(None),
            Err(error) => Err(InterpreterError::Resource(error)),
        }
    }

    fn operand_loans(
        &self,
        index: usize,
        body: &TypedBody,
        operand: crate::mir::Operand,
    ) -> Vec<OutwardLoan> {
        let cell = match operand {
            crate::mir::Operand::Local(local) => {
                let Some(cell) = self
                    .activations
                    .get(index)
                    .and_then(|activation| activation.locals.get(local.index()))
                    .copied()
                else {
                    return Vec::new();
                };
                cell
            }
            crate::mir::Operand::Constant(_) => return Vec::new(),
        };
        let _ = body;
        if !self.resource_checks {
            return Vec::new();
        }
        let mut loans = BTreeSet::new();
        self.collect_cell_loans(cell, &mut loans, &mut BTreeSet::new());
        loans.into_iter().collect()
    }

    /// Return a yielded loan only while the exact occurrence that carried it
    /// outward still holds it. Another holder of the same loan (for example the
    /// generator's own shared-reference parameter) is not an external survivor.
    fn surviving_outward_loan(&self, frame: &FrameSnapshot) -> Option<LoanInstanceId> {
        let mut live = frame
            .outward_loans
            .iter()
            .filter(|entry| {
                self.loans
                    .get(entry.loan)
                    .is_some_and(|loan| loan.holders.contains(&entry.holder))
            })
            .peekable();
        live.peek()?;
        let cells = frame
            .locals
            .iter()
            .flat_map(|cell| self.storage.cells_in_tree(*cell))
            .collect();
        let internal = self.storage.region_row_view_dependency_holders(&cells);
        live.find(|entry| {
            if internal.contains(&entry.holder) {
                return false;
            }
            // Shared references to external data survive completion. A
            // shared child of an exclusive input still suspends that input.
            let grants = self.loans.ancestor_closure(&BTreeSet::from([entry.loan]));
            grants.iter().any(|&id| {
                self.loans.get(id).is_none_or(|loan| {
                    loan.mode == RefMode::Exclusive
                        || loan.target.intersects(&cells)
                        || !loan.address_requirements.is_disjoint(&cells)
                })
            })
        })
        .map(|entry| entry.loan)
    }

    fn collect_cell_loans(
        &self,
        cell: CellId,
        loans: &mut BTreeSet<OutwardLoan>,
        visited: &mut BTreeSet<CellId>,
    ) {
        if !visited.insert(cell) {
            return;
        }
        let Ok(value) = self.storage.value(cell) else {
            return;
        };
        match value {
            RuntimeValue::Reference(reference) => {
                for loan in &reference.loans {
                    loans.insert(OutwardLoan {
                        loan: *loan,
                        holder: reference.holder,
                    });
                }
            }
            RuntimeValue::Aggregate(aggregate) => {
                for component in &aggregate.components {
                    self.collect_cell_loans(*component, loans, visited);
                }
            }
            RuntimeValue::Closure { fields, .. } => {
                for field in fields {
                    self.collect_cell_loans(*field, loans, visited);
                }
            }
            RuntimeValue::Box(handle) => {
                self.collect_cell_loans(handle.payload, loans, visited);
            }
            RuntimeValue::Array(handle) => {
                for element in &handle.elements {
                    self.collect_cell_loans(*element, loans, visited);
                }
            }
            RuntimeValue::Matrix(matrix) => {
                for element in &matrix.elements {
                    self.collect_cell_loans(*element, loans, visited);
                }
            }
            RuntimeValue::RowView(view) => {
                for dependency in &view.dependencies {
                    for loan in &dependency.loans {
                        loans.insert(OutwardLoan {
                            loan: *loan,
                            holder: dependency.holder,
                        });
                    }
                }
            }
            RuntimeValue::GeneratorFrame { locals, .. } => {
                for local in locals {
                    self.collect_cell_loans(*local, loans, visited);
                }
            }
            _ => {}
        }
    }

    fn build_option_some(
        &mut self,
        allocation: AllocationId,
        value: RuntimeValue,
        payload_ty: TypeId,
    ) -> ExecResult<RuntimeValue> {
        let layout = self
            .program
            .prelude()
            .option
            .ok_or(InterpreterError::Unsupported(
                UnsupportedFeature::GeneratorOption,
            ))?;
        self.build_variant_payload(allocation, layout.some_variant, payload_ty, value)
    }

    fn build_variant_payload(
        &mut self,
        allocation: AllocationId,
        variant: crate::ids::VariantId,
        payload_ty: TypeId,
        value: RuntimeValue,
    ) -> ExecResult<RuntimeValue> {
        let payload_cell = self.storage.allocate_cell(allocation, payload_ty, true)?;
        self.trace.push(TraceEvent::Allocation {
            allocation,
            cell: payload_cell,
            ty: payload_ty,
        });
        self.storage
            .put(payload_cell, value)
            .map_err(InterpreterError::Resource)?;
        Ok(RuntimeValue::Aggregate(AggregateValue {
            shape: AggregateShape::Variant {
                variant,
                payload_types: vec![payload_ty],
            },
            components: vec![payload_cell],
        }))
    }

    fn build_option_none(&self) -> ExecResult<RuntimeValue> {
        let layout = self
            .program
            .prelude()
            .option
            .ok_or(InterpreterError::Unsupported(
                UnsupportedFeature::GeneratorOption,
            ))?;
        Ok(RuntimeValue::Aggregate(AggregateValue {
            shape: AggregateShape::Variant {
                variant: layout.none_variant,
                payload_types: Vec::new(),
            },
            components: Vec::new(),
        }))
    }

    fn cleanup_generator_frame(
        &mut self,
        snapshot: &FrameSnapshot,
        completion: bool,
        allow_external_survivor: bool,
        authorized: &BTreeSet<LoanInstanceId>,
        reason: CleanupReason,
        span: Span,
    ) -> ExecResult<()> {
        let program = self.program;
        let body = program.body(snapshot.body).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::UnknownBody,
                format!(
                    "generator body {} is not in the runtime program",
                    snapshot.body
                ),
            ))
        })?;
        if !completion && !allow_external_survivor {
            if let Some(loan) = self.surviving_outward_loan(snapshot) {
                return Err(InterpreterError::Resource(
                    ResourceError::new(
                        ResourceErrorKind::ExternalSurvivor,
                        format!("generator frame drop is blocked by surviving yielded loan {loan}"),
                    )
                    .with_point(self.current_point()),
                ));
            }
        }
        let active_scopes: BTreeSet<ScopeId> = snapshot.active_scopes.iter().copied().collect();
        self.end_cleanup_loans(&snapshot.locals, authorized, allow_external_survivor)?;
        let active_locals: Vec<CellId> = body
            .iter_locals()
            .filter(|(_, declaration)| completion || active_scopes.contains(&declaration.scope))
            .filter_map(|(local, _)| snapshot.locals.get(local.index()).copied())
            .collect();
        for cell in active_locals.into_iter().rev() {
            if self.storage.is_live(cell) {
                self.cleanup_cell(
                    cell,
                    reason,
                    true,
                    allow_external_survivor,
                    &BTreeSet::new(),
                    span,
                )?;
            }
        }
        for cell in &snapshot.locals {
            if *cell != CellId::from_u64(u64::MAX) && self.storage.is_live(*cell) {
                self.storage.mark_dead(*cell);
                self.trace.push(TraceEvent::StorageDead { cell: *cell });
            }
        }
        self.storage.release_allocation(snapshot.allocation);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn execute_call(
        &mut self,
        caller_index: usize,
        caller_body: &TypedBody,
        target: &CallTarget,
        arguments: &[crate::mir::CallArgument],
        destination: PlaceId,
        continuation: BlockId,
        type_arguments: &[TypeId],
        span: Span,
    ) -> ExecResult<()> {
        let type_arguments: Vec<_> = type_arguments
            .iter()
            .map(|ty| {
                self.types
                    .substitute(*ty, &self.activations[caller_index].bindings)
            })
            .collect();
        if let CallTarget::Intrinsic(intrinsic) = target {
            return self.execute_intrinsic(
                caller_index,
                caller_body,
                *intrinsic,
                arguments,
                destination,
                continuation,
                &type_arguments,
                span,
            );
        }
        let body_id = match target {
            CallTarget::Spawn | CallTarget::SpawnIn => {
                return self.spawn_task(
                    caller_index,
                    caller_body,
                    target,
                    arguments,
                    destination,
                    continuation,
                    span,
                );
            }
            CallTarget::Join => {
                return self.join_task(
                    caller_index,
                    caller_body,
                    arguments,
                    destination,
                    continuation,
                    span,
                );
            }
            CallTarget::Direct(body_id) => *body_id,
            CallTarget::Callable(place) => {
                return self.execute_callable_call(
                    caller_index,
                    caller_body,
                    *place,
                    arguments,
                    destination,
                    continuation,
                    span,
                )
            }
            CallTarget::GeneratorConstructor(body_id) => {
                return self.execute_generator_constructor(
                    caller_index,
                    caller_body,
                    *body_id,
                    &type_arguments,
                    arguments,
                    destination,
                    continuation,
                    span,
                )
            }
            CallTarget::GeneratorResume { frame } => {
                return self.execute_generator_resume(
                    caller_index,
                    caller_body,
                    *frame,
                    destination,
                    continuation,
                    span,
                )
            }
            CallTarget::Intrinsic(_) => {
                return Err(InterpreterError::Unsupported(UnsupportedFeature::Intrinsic))
            }
        };
        let program = self.program;
        let callee_body = program.body(body_id).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::UnknownBody,
                format!("call target body {body_id} does not exist"),
            ))
        })?;
        let parameter_locals: Vec<_> = callee_body
            .iter_locals()
            .filter(|(_, decl)| decl.role == crate::mir::LocalRole::Parameter)
            .map(|(local, decl)| (local, decl.ty))
            .collect();
        if parameter_locals.len() != arguments.len() {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                format!(
                    "call passes {} argument(s), callee has {} parameter local(s)",
                    arguments.len(),
                    parameter_locals.len()
                ),
            )));
        }
        let mut callee =
            self.make_activation(body_id, self.body_bindings(body_id, &type_arguments)?)?;
        for ((local, _ty), argument) in parameter_locals.iter().zip(arguments.iter()) {
            let parameter_cell = callee.locals.get(local.index()).copied().ok_or_else(|| {
                InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::UnknownLocal,
                    format!("callee parameter {local} has no cell"),
                ))
            })?;
            self.storage.mark_live(parameter_cell)?;
            self.trace.push(TraceEvent::StorageLive {
                cell: parameter_cell,
            });
            let parameter_allocation = self
                .storage
                .cell(parameter_cell)
                .map(|entry| entry.allocation)
                .ok_or_else(|| {
                    InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::InvalidIdentity,
                        format!("callee parameter cell {parameter_cell} disappeared"),
                    ))
                })?;
            match argument.convention {
                ArgumentConvention::CallableEnvironment => {
                    return Err(InterpreterError::Unsupported(
                        UnsupportedFeature::CallArgument,
                    ))
                }
                ArgumentConvention::Vacant
                | ArgumentConvention::Value
                | ArgumentConvention::Reference(_) => {
                    let value = self.take_argument_value(
                        caller_index,
                        argument,
                        parameter_allocation,
                        Span::synthetic(),
                    )?;
                    self.storage
                        .put(parameter_cell, value)
                        .map_err(InterpreterError::Resource)?;
                }
            }
        }
        let caller_id = self.activations[caller_index].id;
        callee.return_to = Some(ReturnContinuation {
            caller: caller_id,
            destination,
            continuation: ProgramPoint::new(continuation, 0),
        });
        self.trace.push(TraceEvent::Call {
            caller: caller_id,
            callee: body_id,
        });
        self.push_call(callee);
        Ok(())
    }

    /// Dispatch a call through a closure environment value.
    ///
    /// The first argument is the hidden exclusive environment reference that
    /// lowering borrows from the callable place. The remaining arguments are
    /// the closure body's source parameters. The environment reference is
    /// installed into the closure body's hidden environment local so capture
    /// projections reach the caller's field cells.
    #[allow(clippy::too_many_arguments)]
    fn execute_callable_call(
        &mut self,
        caller_index: usize,
        caller_body: &TypedBody,
        callee_place: PlaceId,
        arguments: &[crate::mir::CallArgument],
        destination: PlaceId,
        continuation: BlockId,
        span: Span,
    ) -> ExecResult<()> {
        let Some(environment_argument) = arguments.first() else {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "callable call has no hidden environment argument",
            )));
        };
        if environment_argument.convention != ArgumentConvention::CallableEnvironment {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "callable call first argument does not use the callable environment convention",
            )));
        }

        let callable = self.resolve_place(caller_body, caller_index, callee_place)?;
        if !self.storage.is_live(callable.cell) {
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::StaleReference,
                format!("callable target cell {} is not live", callable.cell),
            )));
        }
        let (closure_body, bindings) = match self.storage.value(callable.cell)? {
            RuntimeValue::Closure { body, bindings, .. } => (*body, bindings.clone()),
            _ => {
                return Err(InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::TypeMismatch,
                    format!(
                        "callable target cell {} does not hold a closure environment",
                        callable.cell
                    ),
                )))
            }
        };

        let caller_environment_cell = match environment_argument.operand {
            crate::mir::Operand::Local(local) => self.local_cell(caller_index, local)?,
            crate::mir::Operand::Constant(_) => {
                return Err(InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::TypeMismatch,
                    "callable environment argument must be a reference local",
                )))
            }
        };
        let environment_target = {
            let reference = match self.storage.value(caller_environment_cell)? {
                RuntimeValue::Reference(reference) => reference,
                _ => {
                    return Err(InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::TypeMismatch,
                        "callable environment argument is not a reference",
                    )))
                }
            };
            self.validate_reference(reference)?;
            if reference.mode != RefMode::Exclusive {
                return Err(InterpreterError::Resource(ResourceError::new(
                    ResourceErrorKind::ExclusiveConflict,
                    "callable environment reference is not exclusive",
                )));
            }
            reference.target.cell
        };
        if environment_target != callable.cell {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                format!(
                    "callable environment reference targets {environment_target}, but the callable value is at {}",
                    callable.cell
                ),
            )));
        }

        let program = self.program;
        let callee_body = program.body(closure_body).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::UnknownBody,
                format!("callable target closure body {closure_body} does not exist"),
            ))
        })?;
        if callee_body.kind != crate::mir::BodyKind::Closure {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                format!("callable target body {closure_body} is not a closure"),
            )));
        }
        let environment_local = callee_body
            .iter_locals()
            .find(|(_, declaration)| declaration.role == crate::mir::LocalRole::Environment)
            .map(|(local, _)| local)
            .ok_or_else(|| {
                InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::TypeMismatch,
                    format!("closure body {closure_body} has no environment local"),
                ))
            })?;
        let parameter_locals: Vec<_> = callee_body
            .iter_locals()
            .filter(|(_, declaration)| declaration.role == crate::mir::LocalRole::Parameter)
            .map(|(local, _)| local)
            .collect();
        if parameter_locals.len() + 1 != arguments.len() {
            return Err(InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                format!(
                    "call passes {} argument(s), closure body {closure_body} has {} source parameter(s)",
                    arguments.len(),
                    parameter_locals.len()
                ),
            )));
        }

        let mut callee = self.make_activation(closure_body, bindings)?;
        let environment_cell = callee
            .locals
            .get(environment_local.index())
            .copied()
            .ok_or_else(|| {
                InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::UnknownLocal,
                    format!("closure environment local {environment_local} has no cell"),
                ))
            })?;
        self.storage.mark_live(environment_cell)?;
        self.trace.push(TraceEvent::StorageLive {
            cell: environment_cell,
        });
        let environment_allocation = self
            .storage
            .cell(environment_cell)
            .map(|entry| entry.allocation)
            .ok_or_else(|| {
                InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::InvalidIdentity,
                    format!("closure environment cell {environment_cell} disappeared"),
                ))
            })?;
        let environment_value = self.take_operand_value(
            caller_index,
            environment_argument.operand,
            environment_allocation,
            span,
        )?;
        self.storage
            .put(environment_cell, environment_value)
            .map_err(InterpreterError::Resource)?;
        self.trace.push(TraceEvent::CellWrite {
            cell: environment_cell,
        });

        for (local, argument) in parameter_locals.iter().zip(arguments.iter().skip(1)) {
            let parameter_cell = callee.locals.get(local.index()).copied().ok_or_else(|| {
                InterpreterError::Runtime(RuntimeError::new(
                    RuntimeErrorKind::UnknownLocal,
                    format!("closure parameter {local} has no cell"),
                ))
            })?;
            self.storage.mark_live(parameter_cell)?;
            self.trace.push(TraceEvent::StorageLive {
                cell: parameter_cell,
            });
            let parameter_allocation = self
                .storage
                .cell(parameter_cell)
                .map(|entry| entry.allocation)
                .ok_or_else(|| {
                    InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::InvalidIdentity,
                        format!("closure parameter cell {parameter_cell} disappeared"),
                    ))
                })?;
            match argument.convention {
                ArgumentConvention::CallableEnvironment => {
                    return Err(InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::TypeMismatch,
                        "only the first callable argument may use the callable environment convention",
                    )))
                }
                ArgumentConvention::Vacant
                | ArgumentConvention::Value
                | ArgumentConvention::Reference(_) => {
                    let value = self.take_argument_value(
                        caller_index,
                        argument,
                        parameter_allocation,
                        span,
                    )?;
                    self.storage
                        .put(parameter_cell, value)
                        .map_err(InterpreterError::Resource)?;
                    self.trace.push(TraceEvent::CellWrite {
                        cell: parameter_cell,
                    });
                }
            }
        }

        let caller_id = self.activations[caller_index].id;
        callee.return_to = Some(ReturnContinuation {
            caller: caller_id,
            destination,
            continuation: ProgramPoint::new(continuation, 0),
        });
        self.trace.push(TraceEvent::Call {
            caller: caller_id,
            callee: closure_body,
        });
        self.push_call(callee);
        Ok(())
    }

    fn execute_return(&mut self, index: usize) -> ExecResult<Step> {
        let body_id = self.activations[index].body;
        let program = self.program;
        let body = program.body(body_id).ok_or_else(|| {
            InterpreterError::Runtime(RuntimeError::new(
                RuntimeErrorKind::UnknownBody,
                format!("body {body_id} is not in the runtime program"),
            ))
        })?;
        let return_cell = self.local_cell(index, body.return_local)?;
        let result_is_void = self
            .storage
            .cell(return_cell)
            .and_then(|cell| self.types.get(cell.ty))
            == Some(&TypeKind::Void);
        let has_value = self.storage.is_live(return_cell)
            && self
                .storage
                .cell(return_cell)
                .map(|cell| cell.is_present())
                .unwrap_or(false);
        if !has_value && !result_is_void {
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::UninitializedUse,
                format!("return local {return_cell} holds no value"),
            )));
        }

        self.tasks.check_owner_return(self.activations[index].id)?;
        if self.activations[index].drop_receiver.is_some() {
            let callee = self.activations.pop().expect("returning destructor");
            self.release_activation(callee)?;
            return Ok(Step::Continue);
        }
        #[cfg(unix)]
        if self
            .foreign
            .callbacks
            .contains_key(&self.activations[index].id)
        {
            return self.return_callback(index, return_cell);
        }
        let return_to = self.activations[index].return_to;
        match return_to {
            None if self.tasks.is_child() => self.complete_task(body, return_cell),
            None => Ok(Step::Returned(self.storage.observe(return_cell))),
            Some(continuation) => {
                let caller_index = self
                    .activations
                    .iter()
                    .position(|activation| activation.id == continuation.caller)
                    .ok_or_else(|| {
                        InterpreterError::Runtime(RuntimeError::new(
                            RuntimeErrorKind::InvalidIdentity,
                            "return continuation caller is not active",
                        ))
                    })?;
                let caller_body_id = self.activations[caller_index].body;
                let caller_body = program.body(caller_body_id).ok_or_else(|| {
                    InterpreterError::Runtime(RuntimeError::new(
                        RuntimeErrorKind::UnknownBody,
                        format!("caller body {caller_body_id} is not in the runtime program"),
                    ))
                })?;
                let destination =
                    self.resolve_place(caller_body, caller_index, continuation.destination)?;
                if result_is_void {
                    self.install_unit_result(
                        &destination,
                        body.local(body.return_local)
                            .map_or(Span::synthetic(), |decl| decl.source.primary),
                    )?;
                } else {
                    self.ensure_vacant(&destination)?;
                    let (footprint, blocked) = self.relocation_conflicts([return_cell]);
                    if !blocked.is_empty() {
                        return Err(InterpreterError::Resource(ResourceError::new(
                            ResourceErrorKind::MoveBlockedByLoan,
                            format!("return value move is blocked by loans {blocked:?}"),
                        )));
                    }
                    let value = self.take_and_relocate(return_cell, destination.allocation)?;
                    let value = self.adapt_integer_to_cell(destination.cell, value);
                    self.storage
                        .put(destination.cell, value)
                        .map_err(InterpreterError::Resource)?;
                    self.trace.push(TraceEvent::Move {
                        from: return_cell,
                        to: destination.cell,
                        cells: footprint.iter().copied().collect(),
                    });
                }
                while self.activations.len() > index + 1 {
                    if let Some(callee) = self.activations.pop() {
                        self.release_activation(callee)?;
                    }
                }
                if let Some(callee) = self.activations.pop() {
                    self.release_activation(callee)?;
                }
                if let Some(caller) = self.activations.get_mut(caller_index) {
                    caller.point = continuation.continuation;
                }
                Ok(Step::Continue)
            }
        }
    }

    fn release_activation(&mut self, activation: Activation) -> ExecResult<()> {
        let mut allocations = BTreeSet::new();
        for cell in &activation.locals {
            if *cell == CellId::from_u64(u64::MAX) {
                continue;
            }
            if let Some(entry) = self.storage.cell(*cell) {
                allocations.insert(entry.allocation);
            }
            if self.storage.is_live(*cell) {
                self.cleanup_cell(
                    *cell,
                    CleanupReason::Return,
                    true,
                    true,
                    &BTreeSet::new(),
                    Span::synthetic(),
                )?;
            }
            self.storage.mark_dead(*cell);
            self.trace.push(TraceEvent::StorageDead { cell: *cell });
        }
        for allocation in allocations {
            self.storage.release_allocation(allocation);
        }
        Ok(())
    }

    fn debug_validate(&mut self) -> ExecResult<()> {
        if self.resource_checks && cfg!(debug_assertions) {
            self.loans
                .validate(&self.permissions)
                .map_err(InterpreterError::Resource)?;
        }
        Ok(())
    }

    fn debug_validate_optional(&mut self) {
        let _ = self.debug_validate();
    }

    fn outcome_incomplete(&self, limit: ExecutionLimit, point: ProgramPoint) -> ExecutionOutcome {
        ExecutionOutcome::Incomplete {
            limit,
            point,
            output: Vec::new(),
        }
    }

    fn outcome_error(
        &mut self,
        error: InterpreterError,
        default_point: ProgramPoint,
    ) -> ExecutionOutcome {
        match error {
            InterpreterError::Stalled => ExecutionOutcome::Stalled {
                point: default_point,
                output: Vec::new(),
            },
            InterpreterError::Resource(mut violation) => {
                if violation.kind == ResourceErrorKind::ResourceLimit {
                    return self.outcome_incomplete(ExecutionLimit::Identities, default_point);
                }
                if violation.point.is_none() {
                    violation.point = Some(default_point);
                }
                ExecutionOutcome::ResourceViolation {
                    violation,
                    trace: self.trace.id(),
                    output: Vec::new(),
                }
            }
            InterpreterError::Runtime(mut error) => {
                if error.kind == RuntimeErrorKind::ResourceLimit {
                    return self.outcome_incomplete(ExecutionLimit::Identities, default_point);
                }
                if error.point.is_none() {
                    error.point = Some(default_point);
                }
                ExecutionOutcome::RuntimeError {
                    error,
                    trace: self.trace.id(),
                    output: Vec::new(),
                }
            }
            InterpreterError::Unsupported(feature) => ExecutionOutcome::Unsupported {
                feature,
                point: default_point,
                trace: self.trace.id(),
                output: Vec::new(),
            },
            InterpreterError::Abort { reason, span } => {
                self.trace.push(TraceEvent::Abort { kind: reason.kind });
                let callers = self
                    .activations
                    .iter()
                    .rev()
                    .skip(1)
                    .filter_map(|frame| self.program.body(frame.body)?.source_span(frame.point))
                    .collect();
                ExecutionOutcome::Aborted {
                    callers,
                    reason,
                    span,
                    output: Vec::new(),
                }
            }
            InterpreterError::Limit(limit) => self.outcome_incomplete(limit, default_point),
        }
    }
}

/// Parse an exact optionally signed decimal `i64`.
///
/// The entire input must be consumed. No whitespace, underscores, or radix
/// prefixes are accepted. Range failure returns `None` so the caller can build
/// an ordinary `Err` value rather than aborting.
fn merge_dependencies(
    mut target: Vec<Arc<MatrixDependency>>,
    incoming: &[Arc<MatrixDependency>],
) -> Vec<Arc<MatrixDependency>> {
    for dependency in incoming {
        if !target
            .iter()
            .any(|existing| Arc::ptr_eq(existing, dependency))
        {
            target.push(dependency.clone());
        }
    }
    target
}

fn parse_i64_bytes(bytes: &[u8]) -> Option<i64> {
    if bytes.is_empty() {
        return None;
    }
    let (negative, digits) = match bytes[0] {
        b'+' => (false, &bytes[1..]),
        b'-' => (true, &bytes[1..]),
        _ => (false, bytes),
    };
    if digits.is_empty() {
        return None;
    }
    let mut value: i128 = 0;
    for byte in digits {
        if !byte.is_ascii_digit() {
            return None;
        }
        value = value.checked_mul(10)?;
        value = value.checked_add((byte - b'0') as i128)?;
        if value > i64::MAX as i128 + 1 {
            return None;
        }
    }
    let value = if negative { -value } else { value };
    i64::try_from(value).ok()
}

fn numeric_to_runtime(value: NumericValue) -> RuntimeValue {
    match value {
        NumericValue::Integer(value) => RuntimeValue::Integer(value),
        NumericValue::Float(value) => RuntimeValue::Float(value),
    }
}

fn numeric_abort(error: NumericError, span: Span) -> InterpreterError {
    let kind = match error {
        NumericError::Overflow => AbortReasonKind::ArithmeticOverflow,
        NumericError::DivisionByZero => AbortReasonKind::DivisionByZero,
        NumericError::InvalidShift => AbortReasonKind::InvalidShift,
        NumericError::Conversion => AbortReasonKind::ConversionFailure,
        NumericError::Unsupported => AbortReasonKind::ConversionFailure,
    };
    InterpreterError::Abort {
        reason: AbortReason::new(kind, error.message()),
        span,
    }
}

fn attach_resource_point(error: InterpreterError, span: Span) -> InterpreterError {
    let _ = span;
    error
}

fn loan_origin(point: ProgramPoint) -> LoanOriginId {
    let block = point.block.index() as u32;
    LoanOriginId::from_u32(block.wrapping_mul(1_000_003) ^ point.operation)
}
