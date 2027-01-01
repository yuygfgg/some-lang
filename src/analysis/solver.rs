//! Deterministic abstract worklists for one-body and interprocedural analysis.
//!
//! [`analyze_body`] checks one body. [`analyze_program`]
//! tabulates whole entry states for reached contexts: it interns immutable
//! context keys, registers waiters, and drives calls, returns, status
//! propagation, and recursion through one ordered worklist. No analysis step uses
//! host recursion.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::sync::OnceLock;

use crate::analysis::boundary::read_only;
use crate::analysis::boundary::{
    apply_return, enter_call_with_suspended, enter_selected_callable, Callee,
};
use crate::analysis::context::{ContextKey, ContextTable, ExitLabel, Waiter, WaiterTable};
use crate::analysis::facts::{DependencyTarget, MayFact, MustFact};
use crate::analysis::limits::{AnalysisIncomplete, AnalysisLimits};
use crate::analysis::partitions::{ObservationLabel, PartitionKey};
use crate::analysis::point_states::{LocalSuccessor, PointStates};
use crate::analysis::prepare::{
    prepare_body_layout, ActivationLayouts, PrepareError, PreparedBodyShape, PreparedBodyShapeTable,
};
use crate::analysis::shape::{ContextShape, FieldStep, FrameValueSchema, ResultExit};
use crate::analysis::state::{AbstractState, BaseState, MaySet, MustSet};
use crate::analysis::transfer::{
    diagnostics, transfer_intrinsic_call, transfer_operation_in_context, transfer_terminator,
    CheckedStep, FailureReason, FrameSuspension, IntrinsicCall, UnsupportedFeature, UnsupportedOp,
};
use crate::diagnostic::{CapabilityCode as Code, CheckEvidence, CheckOutcome, Requirement};
use crate::ids::{
    BlockId, BodyId, ContextId, FrameStateId, GenericParamId, IdCounter, ImplementationId, LocalId,
    ProgramPoint, SlotId, WaiterId,
};
use crate::mir::{AggregateKind, CallTarget, OperationKind, TerminatorKind, TypedBody};
use crate::types::definitions::Definitions;
use crate::types::interner::TypeInterner;
use crate::types::prelude::IntrinsicKind;
use crate::types::TypeKind;

mod container_drops;
mod destructors;
mod lending;
mod parking;
mod shared;
mod tasks;

fn charge_fact_visits(
    total: &mut usize,
    visits: usize,
    limits: &AnalysisLimits,
    body: BodyId,
    point: ProgramPoint,
) -> Result<(), AnalysisFailure> {
    *total = total.saturating_add(visits);
    limits
        .check(
            super::limits::LimitKind::FactVisits,
            *total,
            Some(body),
            Some(point),
        )
        .map_err(AnalysisFailure::Incomplete)
}

/// The complete result of tabulating one body.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BodyAnalysis {
    /// Joined input states at each reached program point, in point order.
    pub node_states: PointStates,
    /// States reaching an ordinary return, in first-discovery order.
    pub return_states: Vec<AbstractState>,
    /// Generator suspension exits keyed by prepared frame state.
    pub suspension_states: BTreeMap<FrameStateId, FrameSuspension>,
    /// The joined generator completion state, when completion is reachable.
    pub generator_completed: Option<AbstractState>,
    /// A required safety check failed somewhere in the body.
    pub bad: bool,
    /// Some reached operation or terminator may abort without continuing.
    pub may_abort: bool,
    /// Number of work items removed from the worklist and processed.
    pub processed_items: u64,
}

/// A structured internal solver error.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AnalysisError {
    message: String,
    body: Option<BodyId>,
    point: Option<ProgramPoint>,
}

impl AnalysisError {
    /// Construct an internal solver error.
    pub fn new(
        message: impl Into<String>,
        body: Option<BodyId>,
        point: Option<ProgramPoint>,
    ) -> Self {
        Self {
            message: message.into(),
            body,
            point,
        }
    }

    /// The internal error message.
    pub fn message(&self) -> &str {
        &self.message
    }

    /// The body being analyzed, when known.
    pub const fn body(&self) -> Option<BodyId> {
        self.body
    }

    /// The active program point, when known.
    pub const fn point(&self) -> Option<ProgramPoint> {
        self.point
    }
}

impl fmt::Display for AnalysisError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)?;
        if let Some(body) = self.body {
            write!(f, " in {body}")?;
        }
        if let Some(point) = self.point {
            write!(f, " at block {} operation {}", point.block, point.operation)?;
        }
        Ok(())
    }
}

impl std::error::Error for AnalysisError {}

/// Why tabulation did not produce a complete result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AnalysisFailure {
    /// The concrete type arguments exceed a prepared layout bound.
    Preparation { body: BodyId, error: PrepareError },
    /// A configured limit was exceeded.
    Incomplete(AnalysisIncomplete),
    /// The solver has no transfer rule for a reachable operation.
    Unsupported(UnsupportedOp),
    /// The solver found an inconsistent body or internal table.
    Internal(AnalysisError),
}

impl fmt::Display for AnalysisFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Preparation { error, .. } => write!(f, "{error}"),
            Self::Incomplete(error) => write!(f, "{error}"),
            Self::Unsupported(error) => write!(f, "{error}"),
            Self::Internal(error) => write!(f, "internal analysis error: {error}"),
        }
    }
}

impl std::error::Error for AnalysisFailure {}

/// The complete result of interprocedural tabulation.
#[derive(Clone, Debug)]
pub struct ProgramAnalysis {
    /// Interned contexts in context-ID order.
    pub contexts: ContextTable,
    /// Registered waiters in waiter-ID order.
    pub waiters: WaiterTable,
    /// Requested root contexts in seeding order.
    pub roots: Vec<ContextId>,
    /// Number of work items removed from the worklist and processed.
    pub processed_items: u64,
    /// Any requested root context is unsafe top.
    pub bad: bool,
    /// Any requested root context may abort without a continuing exit.
    pub may_abort: bool,
}

impl ProgramAnalysis {
    /// Only calls reached from the selected root require compiler services.
    /// Tabulated contexts include callable, task and implicit cleanup calls.
    pub(crate) fn host_call(
        &self,
        prepared: &PreparedBodyShapeTable,
    ) -> Option<(BodyId, ProgramPoint)> {
        self.contexts.iter().find_map(|(_, context)| {
            let body = context.key().body;
            let shape = &prepared.get(body)?.shape;
            shape.intrinsic_kinds().iter().find_map(|(&point, &kind)| {
                (kind == IntrinsicKind::HostExchange && context.nodes.contains_key(&point))
                    .then_some((body, point))
            })
        })
    }

    /// The joined exit states of one context, when it exists.
    pub fn exit(&self, context: ContextId, label: ExitLabel) -> Option<&AbstractState> {
        self.contexts.get(context)?.exits.get(&label)
    }
}

/// One deterministic interprocedural work item.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum WorkItem {
    /// Visit a program point in a context.
    Visit {
        /// The context being visited.
        context: ContextId,
        /// The program point to transfer.
        point: ProgramPoint,
    },
    /// Apply the current exits and status of a waiter's callee.
    ApplyExit {
        /// The waiter to reapply.
        waiter: WaiterId,
    },
}

/// One caller site that consumes a generator body's tabulated frame exits.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum GeneratorSite {
    /// A generator constructor call point.
    Constructor {
        /// The caller context.
        context: ContextId,
        /// The constructor terminator point.
        point: ProgramPoint,
    },
    /// A generator resume call point.
    Resume {
        /// The caller context.
        context: ContextId,
        /// The resume terminator point.
        point: ProgramPoint,
    },
}

/// Tabulate one typed body to a fixed point.
pub fn analyze_body(
    body: &TypedBody,
    shape: &ContextShape,
    limits: &AnalysisLimits,
) -> Result<BodyAnalysis, AnalysisFailure> {
    Solver::new(body, shape, limits).run()
}

struct Solver<'a> {
    body: &'a TypedBody,
    shape: &'a ContextShape,
    limits: &'a AnalysisLimits,
    node_states: PointStates,
    return_states: Vec<AbstractState>,
    suspension_states: BTreeMap<FrameStateId, FrameSuspension>,
    generator_completed: Option<AbstractState>,
    bad: bool,
    may_abort: bool,
    processed_items: u64,
    fact_visits: usize,
    worklist: VecDeque<ProgramPoint>,
    queued: BTreeSet<ProgramPoint>,
    pending_targets: BTreeSet<ProgramPoint>,
}

impl<'a> Solver<'a> {
    fn new(body: &'a TypedBody, shape: &'a ContextShape, limits: &'a AnalysisLimits) -> Self {
        Self {
            body,
            shape,
            limits,
            node_states: PointStates::default(),
            return_states: Vec::new(),
            suspension_states: BTreeMap::new(),
            generator_completed: None,
            bad: false,
            may_abort: false,
            processed_items: 0,
            fact_visits: 0,
            worklist: VecDeque::new(),
            queued: BTreeSet::new(),
            pending_targets: BTreeSet::new(),
        }
    }

    fn run(mut self) -> Result<BodyAnalysis, AnalysisFailure> {
        if self.body.block(self.body.entry).is_none() {
            return Err(self.internal("entry block is missing", None));
        }

        let entry_point = ProgramPoint::new(self.body.entry, 0);
        let entry_state = self.shape.entry_state().clone();
        self.join_into(entry_point, entry_state)?;

        while let Some(point) = self.worklist.pop_front() {
            self.queued.remove(&point);
            self.processed_items = self.processed_items.saturating_add(1);
            self.process_point(point)?;
        }

        self.bad |= !self.pending_targets.is_empty();
        if !self.bad && !self.may_abort {
            self.may_abort = (self.return_states.is_empty()
                && self.suspension_states.is_empty()
                && self.generator_completed.is_none())
                || !closed_loop_blocks(self.body, self.shape, &self.node_states).is_empty();
        }
        Ok(BodyAnalysis {
            node_states: self.node_states,
            return_states: self.return_states,
            suspension_states: self.suspension_states,
            generator_completed: self.generator_completed,
            bad: self.bad,
            may_abort: self.may_abort,
            processed_items: self.processed_items,
        })
    }

    fn process_point(&mut self, point: ProgramPoint) -> Result<(), AnalysisFailure> {
        if let Some(step) = self.node_states.advance_local(self.shape, self.body, point) {
            charge_fact_visits(
                &mut self.fact_visits,
                step.visits,
                self.limits,
                self.body.id,
                point,
            )?;
            self.may_abort |= step.may_abort;
            let next = ProgramPoint::new(point.block, point.operation + 1);
            if let LocalSuccessor::Join(state) = step.successor {
                return self.join_into(next, state);
            }
            self.queued.insert(next);
            self.worklist.push_back(next);
            return self.check_limits(next);
        }
        let Some((mut input, _)) = self.node_states.take_input(self.body, point) else {
            return Err(self.internal("work item has no joined state", Some(point)));
        };
        if let Some(forwarded) =
            super::transfer::forward_control(self.shape, self.body, point, &mut input)
        {
            charge_fact_visits(
                &mut self.fact_visits,
                forwarded.visits,
                self.limits,
                self.body.id,
                point,
            )?;
            for (target, state) in forwarded.edges {
                self.join_into(ProgramPoint::new(target, 0), state)?;
            }
            return Ok(());
        }
        charge_fact_visits(
            &mut self.fact_visits,
            input.fact_count(),
            self.limits,
            self.body.id,
            point,
        )?;
        let Some(block) = self.body.block(point.block) else {
            return Err(self.internal("program point names a missing block", Some(point)));
        };
        let count = u32::try_from(block.operations.len())
            .map_err(|_| self.internal("block operation count exceeds u32", Some(point)))?;
        if point.operation > count {
            return Err(self.internal("program point is past the terminator", Some(point)));
        }

        if point.operation == count {
            self.process_terminator(point, input)
        } else {
            self.process_operation(point, input)
        }
    }

    fn process_operation(
        &mut self,
        point: ProgramPoint,
        input: AbstractState,
    ) -> Result<(), AnalysisFailure> {
        let (step, pending) =
            transfer_operation_in_context(self.shape, self.body, point, &input, None, None);
        if pending.is_some() {
            self.pending_targets.insert(point);
        } else {
            self.pending_targets.remove(&point);
        }
        match step {
            CheckedStep::Bad(_) => {
                self.bad = true;
                Ok(())
            }
            CheckedStep::Unsupported(report) => Err(AnalysisFailure::Unsupported(report)),
            CheckedStep::Continue {
                successor,
                may_abort,
            } => {
                self.may_abort |= may_abort;
                let Some(next) = point.operation.checked_add(1) else {
                    return Err(self.internal("operation point overflows", Some(point)));
                };
                self.join_into(ProgramPoint::new(point.block, next), successor)
            }
        }
    }

    fn process_terminator(
        &mut self,
        point: ProgramPoint,
        input: AbstractState,
    ) -> Result<(), AnalysisFailure> {
        let Some(terminator) = self.body.terminator_at(point) else {
            return Err(self.internal("terminator point has no terminator", Some(point)));
        };
        let is_return = matches!(&terminator.kind, TerminatorKind::Return);
        if let TerminatorKind::Call {
            target: CallTarget::Intrinsic(intrinsic),
            arguments,
            destination,
            continuation,
            ..
        } = &terminator.kind
        {
            let kind = self
                .shape
                .intrinsic_kind(point)
                .or_else(|| standard_intrinsic_kind(*intrinsic));
            let Some(call) = intrinsic_call_for_kind(kind) else {
                return Err(AnalysisFailure::Unsupported(UnsupportedOp::new(
                    self.body.id,
                    point,
                    UnsupportedFeature::Call,
                )));
            };
            let edges = transfer_intrinsic_call(
                self.shape,
                self.body,
                point,
                &input,
                call,
                arguments,
                *destination,
                *continuation,
            );
            if let Some(unsupported) = &edges.unsupported {
                return Err(AnalysisFailure::Unsupported(unsupported.clone()));
            }
            self.bad |= edges.bad;
            self.may_abort |= edges.may_abort;
            if edges.bad {
                return Ok(());
            }
            for (target, state) in edges.edges {
                self.join_into(ProgramPoint::new(target, 0), state)?;
            }
            return Ok(());
        }
        let edges = transfer_terminator(self.shape, self.body, point, &input);

        if let Some(unsupported) = &edges.unsupported {
            return Err(AnalysisFailure::Unsupported(unsupported.clone()));
        }

        self.bad |= edges.bad;
        self.may_abort |= edges.may_abort;
        if edges.bad {
            return Ok(());
        }

        if is_return && edges.edges.is_empty() && edges.generator_completed.is_none() {
            self.add_return(point, input)?;
        }
        for (state, suspension) in edges.suspensions {
            if let Some(existing) = self.suspension_states.get_mut(&state) {
                existing.state = existing.state.join(&suspension.state);
                if existing.yielded_slot.is_none() {
                    existing.yielded_slot = suspension.yielded_slot;
                }
            } else {
                self.suspension_states.insert(state, suspension);
            }
        }
        if let Some(completed) = edges.generator_completed {
            self.generator_completed = Some(match self.generator_completed.take() {
                Some(existing) => existing.join(&completed),
                None => completed,
            });
        }

        for (target, state) in edges.edges {
            self.join_into(ProgramPoint::new(target, 0), state)?;
        }
        Ok(())
    }

    fn join_into(
        &mut self,
        point: ProgramPoint,
        incoming: AbstractState,
    ) -> Result<(), AnalysisFailure> {
        let incoming = incoming.enter_block(point, &self.shape.proofs().paths);
        let changed = self
            .node_states
            .join_at(point, incoming, self.limits.max_partition_entries);
        if changed && self.queued.insert(point) {
            self.worklist.push_back(point);
        }
        self.check_limits(point)
    }

    fn add_return(
        &mut self,
        point: ProgramPoint,
        state: AbstractState,
    ) -> Result<(), AnalysisFailure> {
        if !self.return_states.contains(&state) {
            self.return_states.push(state);
        }
        self.check_limits(point)
    }

    fn check_limits(&self, point: ProgramPoint) -> Result<(), AnalysisFailure> {
        let facts = self.total_fact_count();
        let entries = self.max_entry_count();
        let processed = usize::try_from(self.processed_items).unwrap_or(usize::MAX);
        let work_items = processed.saturating_add(self.worklist.len());
        let body = Some(self.body.id);
        let point = Some(point);

        self.limits
            .check_facts(facts, body, point)
            .map_err(AnalysisFailure::Incomplete)?;
        self.limits
            .check_partition_entries(entries, body, point)
            .map_err(AnalysisFailure::Incomplete)?;
        self.limits
            .check_work_items(work_items, body, point)
            .map_err(AnalysisFailure::Incomplete)?;
        Ok(())
    }

    fn total_fact_count(&self) -> usize {
        let nodes = self.node_states.fact_count();
        let nodes = self.suspension_states.values().fold(nodes, |total, susp| {
            total.saturating_add(susp.state.fact_count())
        });
        let nodes = nodes.saturating_add(
            self.generator_completed
                .as_ref()
                .map(AbstractState::fact_count)
                .unwrap_or(0),
        );
        self.return_states.iter().fold(nodes, |total, state| {
            total.saturating_add(state.fact_count())
        })
    }

    fn max_entry_count(&self) -> usize {
        let mut max = self.node_states.max_entries();
        for susp in self.suspension_states.values() {
            max = max.max(susp.state.entry_count());
        }
        if let Some(completed) = &self.generator_completed {
            max = max.max(completed.entry_count());
        }
        for state in &self.return_states {
            max = max.max(state.entry_count());
        }
        max
    }

    fn internal(&self, message: &'static str, point: Option<ProgramPoint>) -> AnalysisFailure {
        AnalysisFailure::Internal(AnalysisError::new(message, Some(self.body.id), point))
    }
}

/// Tabulate a program starting from one root body.
pub fn analyze_program(
    entry: BodyId,
    bodies: &BTreeMap<BodyId, TypedBody>,
    prepared: &PreparedBodyShapeTable,
    types: &mut TypeInterner,
    definitions: &Definitions,
    limits: &AnalysisLimits,
) -> Result<ProgramAnalysis, AnalysisFailure> {
    ProgramSolver::new(bodies, prepared, types, definitions, None, limits)
        .run(entry)
        .map(|(report, _)| report)
}

pub(crate) fn analyze_program_with_constants(
    entry: BodyId,
    bodies: &BTreeMap<BodyId, TypedBody>,
    prepared: &mut PreparedBodyShapeTable,
    types: &mut TypeInterner,
    definitions: &Definitions,
    constants: &crate::mir::ConstantPool,
    limits: &AnalysisLimits,
) -> Result<ProgramAnalysis, AnalysisFailure> {
    let (report, activations) = ProgramSolver::new(
        bodies,
        prepared,
        types,
        definitions,
        Some(constants),
        limits,
    )
    .run(entry)?;
    prepared.activations = activations;
    Ok(report)
}

/// Exact size of the stored abstract states. A join can remove must-facts.
#[derive(Default)]
struct StateUsage {
    facts: usize,
    partitions: BTreeMap<usize, usize>,
}

impl StateUsage {
    fn replace(&mut self, previous: Option<(usize, usize)>, state: &AbstractState) {
        self.replace_size(previous, Self::size(state));
    }

    fn replace_size(&mut self, previous: Option<(usize, usize)>, (facts, entries): (usize, usize)) {
        self.facts = self.facts - previous.map_or(0, |(facts, _)| facts) + facts;
        self.replace_entries(previous.map(|(_, entries)| entries), entries);
    }

    fn replace_entries(&mut self, previous: Option<usize>, entries: usize) {
        if let Some(entries) = previous {
            let count = self
                .partitions
                .get_mut(&entries)
                .expect("stored state has a size record");
            *count -= 1;
            if *count == 0 {
                self.partitions.remove(&entries);
            }
        }
        *self.partitions.entry(entries).or_default() += 1;
    }

    fn size(state: &AbstractState) -> (usize, usize) {
        (state.fact_count(), state.entry_count())
    }
}

struct ProgramSolver<'a> {
    proofs: crate::mir::symbolic::ProofSession,
    usage: StateUsage,
    bodies: &'a BTreeMap<BodyId, TypedBody>,
    prepared: &'a PreparedBodyShapeTable,
    definitions: &'a Definitions,
    types: &'a mut TypeInterner,
    limits: &'a AnalysisLimits,
    contexts: ContextTable,
    waiters: WaiterTable,
    roots: Vec<ContextId>,
    context_shapes: BTreeMap<ContextId, std::sync::Arc<ContextShape>>,
    read_inputs: BTreeMap<BodyId, read_only::Input>,
    lenders: lending::FrameLenders,
    caller_names: BTreeMap<WaiterId, read_only::Renaming>,
    shape_cache: BTreeMap<(SlotId, Vec<crate::ids::TypeId>), ContextShape>,
    field_allocator: super::prepare::RoleAllocator,
    constants: Option<&'a crate::mir::ConstantPool>,
    activations: ActivationLayouts,
    field_schema: std::sync::Arc<ContextShape>,
    implementations: BTreeMap<ImplementationId, (BodyId, Vec<crate::ids::TypeId>)>,
    implementation_ids: BTreeMap<(BodyId, Vec<crate::ids::TypeId>), ImplementationId>,
    implementation_bindings:
        BTreeMap<ImplementationId, BTreeMap<GenericParamId, crate::ids::TypeId>>,
    implementation_counter: IdCounter<ImplementationId>,
    shared_calls: shared::SharedCalls,
    deferred_intrinsic: Option<UnsupportedOp>,
    /// Every visit sees the complete joined input. A missing candidate
    /// is conclusive only when no more predecessors can arrive.
    pending_targets: BTreeMap<(ContextId, ProgramPoint), FailureReason>,
    generator_contexts: BTreeMap<BodyId, BTreeSet<ContextId>>,
    generator_sites: BTreeMap<BodyId, BTreeSet<GeneratorSite>>,
    worklist: BTreeSet<(Reverse<ContextId>, usize, WorkItem)>,
    block_order: BTreeMap<BodyId, BTreeMap<BlockId, usize>>,
    destructor_sites: BTreeMap<ContextId, BTreeSet<(ContextId, ProgramPoint)>>,
    /// A task's completion can be consumed far from its spawn site.
    completion_sites: BTreeMap<ContextId, BTreeSet<(ContextId, ProgramPoint)>>,
    processed_items: u64,
    fact_visits: usize,
}

/// Iterative DFS, including loop edges without growing the host stack.
fn reverse_postorder(body: &TypedBody) -> BTreeMap<BlockId, usize> {
    let mut seen = BTreeSet::new();
    let mut pending = vec![(body.entry, false)];
    let mut postorder = Vec::new();
    while let Some((block, finish)) = pending.pop() {
        if finish {
            postorder.push(block);
        } else if seen.insert(block) {
            pending.push((block, true));
            if let Some(data) = body.block(block) {
                for next in crate::mir::successors(&data.terminator.kind) {
                    pending.push((next, false));
                }
            }
        }
    }
    postorder
        .into_iter()
        .rev()
        .enumerate()
        .map(|(i, block)| (block, i))
        .collect()
}

impl<'a> ProgramSolver<'a> {
    fn new(
        bodies: &'a BTreeMap<BodyId, TypedBody>,
        prepared: &'a PreparedBodyShapeTable,
        types: &'a mut TypeInterner,
        definitions: &'a Definitions,
        constants: Option<&'a crate::mir::ConstantPool>,
        limits: &'a AnalysisLimits,
    ) -> Self {
        let mut field_allocator = prepared.field_allocator.clone();
        let mut read_inputs = BTreeMap::new();
        let mut lenders = lending::FrameLenders::default();
        let mut field_schema = ContextShape::default();
        for (_, prepared) in prepared.iter() {
            field_schema.merge_foreign_field_schema(&prepared.shape);
            if let Some(body) = bodies.get(&prepared.body) {
                super::transfer::record_member_parameters(&mut field_schema, body, prepared);
            }
            // A reference can designate an entire caller local. Its type
            // is needed to distinguish overwriting that value from writing a
            // single element represented by a coarse owner slot.
            field_schema.field_value_types.extend(&prepared.local_types);
            if let Some(input) = read_only::Input::reserve(
                prepared,
                types,
                definitions,
                &mut field_allocator,
                &mut field_schema,
            ) {
                read_inputs.insert(prepared.body, input);
            }
            lenders.reserve(
                prepared,
                bodies,
                types,
                definitions,
                &mut field_allocator,
                &mut field_schema,
            );
        }
        Self {
            bodies,
            prepared,
            definitions,
            types,
            limits,
            contexts: ContextTable::new(),
            proofs: Default::default(),
            usage: StateUsage::default(),
            waiters: WaiterTable::new(),
            roots: Vec::new(),
            context_shapes: BTreeMap::new(),
            shape_cache: BTreeMap::new(),
            field_allocator,
            read_inputs,
            lenders,
            caller_names: BTreeMap::new(),
            constants,
            activations: BTreeMap::new(),
            field_schema: field_schema.into(),
            implementations: BTreeMap::new(),
            implementation_ids: BTreeMap::new(),
            implementation_bindings: BTreeMap::new(),
            implementation_counter: IdCounter::new(),
            shared_calls: shared::SharedCalls::default(),
            deferred_intrinsic: None,
            pending_targets: BTreeMap::new(),
            generator_contexts: BTreeMap::new(),
            generator_sites: BTreeMap::new(),
            worklist: BTreeSet::new(),
            block_order: BTreeMap::new(),
            destructor_sites: BTreeMap::new(),
            completion_sites: BTreeMap::new(),
            processed_items: 0,
            fact_visits: 0,
        }
    }

    fn run(
        mut self,
        entry: BodyId,
    ) -> Result<(ProgramAnalysis, ActivationLayouts), AnalysisFailure> {
        let root_body = self
            .bodies
            .get(&entry)
            .ok_or_else(|| self.internal("root body is missing", entry, None))?;
        let entry_block = root_body.entry;
        let prepared = self
            .prepared
            .get(entry)
            .ok_or_else(|| self.internal("root body has no prepared shape", entry, None))?;
        let mut shape = self.shape_for_layout(prepared, &[])?;
        prepared
            .bind_root_inputs(
                &mut shape,
                self.types,
                self.definitions,
                &mut self.field_allocator,
                &mut self.field_schema,
            )
            .map_err(|error| prepare_failure(error, entry))?;
        let entry_state = shape.entry_state().clone();
        let key = ContextKey::new(entry, Vec::new(), entry_state.clone());
        let (root, _) = self
            .contexts
            .intern(key)
            .map_err(|error| self.internal(error.to_string(), entry, None))?;
        self.usage.facts += entry_state.fact_count();
        self.context_shapes.insert(root, shape.into());
        self.roots.push(root);
        let entry_point = ProgramPoint::new(entry_block, 0);
        self.join_node(root, entry_point, entry_state)?;
        self.check_limits(entry, entry_point)?;

        self.drain_worklist()?;

        // A reachable context with no exit, no pending suspension, and no
        // generator completion can only run forever. That is a safe abort
        // (D11): it neither fails a capability check nor claims the program
        // always returns. Mark it before the root summaries are read.
        let divergent: Vec<_> = self
            .contexts
            .iter()
            .filter_map(|(id, data)| {
                let silent = data.exits.is_empty()
                    && data.suspensions.is_empty()
                    && data.generator_completed.is_none();
                if data.bad {
                    return None;
                }
                let body = self.bodies.get(&data.key().body)?;
                if data.may_abort && body.kind != crate::mir::BodyKind::Generator {
                    return None;
                }
                let shape = self.context_shapes.get(&id)?;
                let mut blocks = closed_loop_blocks(body, shape, &data.nodes);
                if silent && blocks.is_empty() && !data.may_abort {
                    blocks.insert(body.entry);
                }
                (!blocks.is_empty()).then_some((id, blocks))
            })
            .collect();
        for (id, blocks) in divergent {
            for block in blocks {
                self.mark_may_abort(id, block);
            }
        }
        self.drain_worklist()?;

        let bad = self
            .roots
            .iter()
            .filter_map(|root| self.contexts.get(*root))
            .any(|context| context.bad);
        let may_abort = self
            .roots
            .iter()
            .filter_map(|root| self.contexts.get(*root))
            .any(|context| context.may_abort);

        // A deferred intrinsic is analyzed conservatively so that genuine
        // capability failures elsewhere in the program remain observable. If
        // no root is Bad the structured unsupported result is still reported;
        // an unsupported feature never masks a real Bad root.
        if !bad {
            if let Some(unsupported) = self.deferred_intrinsic.take() {
                return Err(AnalysisFailure::Unsupported(unsupported));
            }
        }

        debug_assert_eq!(
            self.usage.facts,
            self.contexts.fact_count() + self.waiters.fact_count()
        );
        self.summarize_parking();
        Ok((
            ProgramAnalysis {
                contexts: self.contexts,
                waiters: self.waiters,
                roots: self.roots,
                processed_items: self.processed_items,
                bad,
                may_abort,
            },
            self.activations,
        ))
    }

    /// Whether `holder` is an inline cell of a frame value whose root is itself
    /// stored inside `target`. Such a frame is an internal holder of the region
    /// being dropped, so its loans do not survive the drop.
    fn holder_frame_is_in_subtree(shape: &ContextShape, holder: SlotId, target: SlotId) -> bool {
        shape.frame_values().iter().any(|(frame, schema)| {
            (*frame == holder || schema.child_slots.contains(&holder))
                && shape.is_in_storage_subtree(*frame, target)
        })
    }

    fn surviving_frame_borrow(
        shape: &ContextShape,
        body: &TypedBody,
        input: &AbstractState,
        point: ProgramPoint,
    ) -> Option<crate::ids::LoanRoleId> {
        let operation = body.operation_at(point)?;
        let OperationKind::Drop { target, .. } = &operation.kind else {
            return None;
        };
        let place = body.place(*target)?;
        let target_slot = shape.slot_for_place(*target, place)?;
        // A frame value or one of its inline cells is the cleanup subject itself;
        // the ordinary frame release rules already cover it.
        if shape.is_generator_frame_slot(target_slot)
            || shape.frame_value_owner(target_slot).is_some()
        {
            return None;
        }
        let mut destroyed: BTreeSet<crate::ids::StorageRoleId> = BTreeSet::new();
        for slot in std::iter::once(target_slot).chain(shape.field_descendants(target_slot)) {
            destroyed.extend(shape.footprint(slot).iter().copied());
        }
        if destroyed.is_empty() {
            return None;
        }
        let live: BTreeSet<crate::ids::LoanRoleId> = input
            .iter()
            .flat_map(|(_, base)| base.may().into_iter().flatten())
            .filter_map(|fact| match fact {
                MayFact::LiveLoan(loan) => Some(*loan),
                _ => None,
            })
            .collect();
        input.iter().find_map(|(_, base)| {
            let may = base.may()?;
            may.iter().find_map(|fact| match fact {
                MayFact::NeedsAddress(loan, storage) if live.contains(loan) => {
                    if !destroyed.contains(storage) {
                        return None;
                    }
                    may.iter()
                        .any(|holder| match holder {
                            MayFact::HeldBy(candidate, holder, _)
                                if candidate == loan
                                    && shape.frame_value_owner(*holder).is_some() =>
                            {
                                *holder != target_slot
                                    && !shape.is_in_storage_subtree(*holder, target_slot)
                                    && !Self::holder_frame_is_in_subtree(
                                        shape,
                                        *holder,
                                        target_slot,
                                    )
                            }
                            _ => false,
                        })
                        .then_some(*loan)
                }
                _ => None,
            })
        })
    }

    fn shape_for_body(
        &mut self,
        body: BodyId,
        type_args: &[crate::ids::TypeId],
    ) -> Result<ContextShape, AnalysisFailure> {
        let prepared = self
            .prepared
            .get(body)
            .ok_or_else(|| self.internal("body has no prepared shape", body, None))?;
        self.shape_for_layout(prepared, type_args)
    }

    fn shape_for_layout(
        &mut self,
        prepared: &PreparedBodyShape,
        type_args: &[crate::ids::TypeId],
    ) -> Result<ContextShape, AnalysisFailure> {
        // The return slot uniquely identifies a prepared layout, even when
        // the same body needs several layouts for recursive calls.
        let body = prepared.body;
        let key = (prepared.return_slot, type_args.to_vec());
        if let Some(shape) = self.shape_cache.get(&key) {
            let mut shape = shape.clone();
            shape.share_foreign_schema(self.field_schema.clone());
            return Ok(shape);
        }
        if let Some(pool) = self.constants {
            prepared
                .shape
                .prepare_proofs(&self.proofs, &self.bodies[&body], self.types, pool);
        }
        let shape = prepared
            .instantiate_with_fields(
                type_args,
                self.types,
                self.definitions,
                &mut self.field_allocator,
            )
            .map_err(|error| prepare_failure(error, body))?;
        let mut shape = shape;
        shape.share_foreign_schema(self.field_schema.clone());
        self.attach_frame_values(body, &mut shape);
        self.shape_cache.insert(key, shape.clone());
        Ok(shape)
    }

    /// A recursive call can receive a borrow of a suspended local. Pick the
    /// first prepared layout whose locals are disjoint from those referents.
    /// Each concrete reference input can occupy one layout. Reserve at most
    /// one alternate per reference position in the fixed parameter schema,
    /// independent of call depth. Reject a wider unresolved set of targets.
    fn activation_layout(
        &mut self,
        primary: &PreparedBodyShape,
        args: &[crate::ids::TypeId],
        targets: &BTreeSet<SlotId>,
    ) -> Result<Option<PreparedBodyShape>, AnalysisFailure> {
        let body = primary.body;
        let inputs = primary
            .parameter_slots
            .iter()
            .flat_map(|&slot| super::transfer::subtree_slots(&primary.shape, slot))
            .filter(|&slot| {
                primary.shape.slot_convention(slot)
                    == Some(super::shape::OwnershipConvention::Reference)
            })
            .count();
        for index in 0..inputs.max(1) {
            let layouts = self.activations.entry(body).or_default();
            if index == layouts.len() {
                let owner = self.bodies.get(&body).ok_or_else(|| {
                    AnalysisFailure::Internal(AnalysisError::new(
                        "recursive body is missing",
                        Some(body),
                        None,
                    ))
                })?;
                // A recursive activation needs fresh roles, but must admit
                // the same callable layouts as the primary activation.
                let layout = prepare_body_layout(
                    owner,
                    self.types,
                    self.definitions,
                    self.constants,
                    &mut self.field_allocator,
                    Some(&self.proofs),
                    primary.shape.closure_candidates.clone(),
                )
                .map_err(|error| prepare_failure(error, body))?;
                // Helpers can receive references to this activation's locals.
                // Cache hits refresh their foreign schema before each call.
                let schema = std::sync::Arc::make_mut(&mut self.field_schema);
                schema.merge_foreign_field_schema(&layout.shape);
                schema.field_value_types.extend(&layout.local_types);
                layouts.push(layout);
            }
            let mut layout = layouts[index].clone();
            layout.shape = self.shape_for_layout(&layout, args)?;
            if targets
                .iter()
                .all(|slot| !layout.shape.slot_footprints().contains_key(slot))
            {
                return Ok(Some(layout));
            }
        }
        Ok(None)
    }

    /// Install frame-state observation positions and precise inline child
    /// identities for every generator frame value in this body.
    fn attach_frame_values(&self, body_id: BodyId, shape: &mut ContextShape) {
        let Some(body) = self.bodies.get(&body_id) else {
            return;
        };
        let direct_places: BTreeMap<crate::ids::LocalId, crate::ids::PlaceId> = body
            .iter_places()
            .filter(|(_, place)| place.projections.is_empty())
            .map(|(place, path)| (path.base, place))
            .collect();
        let locals: Vec<(crate::ids::LocalId, crate::ids::TypeId)> = body
            .iter_locals()
            .map(|(local, declaration)| {
                let ty = direct_places
                    .get(&local)
                    .and_then(|place| shape.place_value_type(*place))
                    .unwrap_or(declaration.ty);
                (local, ty)
            })
            .collect();
        let mut candidates: Vec<(Option<crate::ids::LocalId>, SlotId, crate::ids::TypeId)> =
            Vec::new();
        for (local, ty) in locals {
            let Some(slot) = shape.direct_local_slot(local) else {
                continue;
            };
            candidates.push((Some(local), slot, ty));
        }
        for (slot, ty) in shape.field_value_types() {
            candidates.push((None, *slot, *ty));
        }
        // Captures are positional children of the hidden environment. Their
        // types come from the closure declaration, including in its caller.
        let mut environments = Vec::new();
        if let Some(env) = shape.env_parameter() {
            environments.push((env, body_id));
        }
        for (_, slot, ty) in &candidates {
            if let Some(TypeKind::Closure { body, .. }) = self.types.get(*ty) {
                environments.push((*slot, *body));
            }
        }
        while let Some((env, closure)) = environments.pop() {
            for (index, field) in shape.env_field_slots(env).iter().enumerate() {
                let Some(ty) = self.definitions.closure_capture_type(closure, index as u32) else {
                    continue;
                };
                candidates.push((None, *field, ty));
                if let Some(TypeKind::Closure { body, .. }) = self.types.get(ty) {
                    environments.push((*field, *body));
                }
            }
        }
        for (local, slot, ty) in candidates {
            if shape.frame_value(slot).is_some() {
                continue;
            }
            let Some(generator) = self.generator_body_of_type(ty) else {
                continue;
            };
            let Some(generator_body) = self.bodies.get(&generator) else {
                continue;
            };
            let Some(prepared_generator) = self.prepared.get(generator) else {
                continue;
            };
            let Some(internal) = prepared_generator.generator_internal_loan() else {
                continue;
            };
            let (yields, completed) = generator_frame_states(generator_body);
            let initial = FrameStateId::from_u32(0);
            let mut states = vec![initial];
            states.extend(yields.iter().copied());
            states.push(completed);
            states.sort_unstable();
            states.dedup();
            let labels = std::iter::once(ObservationLabel::Inactive)
                .chain(states.iter().copied().map(ObservationLabel::FrameState))
                .collect();
            let (child_slots, child_storage) = self.inline_frame_roles(generator, slot);
            let schema = FrameValueSchema::new(
                generator,
                initial,
                completed,
                yields,
                labels,
                internal,
                child_slots.into_iter().collect(),
                child_storage.into_iter().collect(),
            )
            .with_yield_sequence(prepared_generator.shape.yield_sequence.as_deref());
            shape.mark_generator_frame_slot(slot);
            match local {
                Some(local) => shape.add_frame_value(local, slot, schema),
                None => shape.add_frame_value_slot(slot, schema),
            }
        }
    }

    /// An adapter can own another generator by value. Include its body
    /// cells in the frame footprint so a saved borrow in a nested adapter
    /// stays inside its owner when the outer frame is destroyed.
    fn inline_frame_roles(
        &self,
        generator: BodyId,
        frame: SlotId,
    ) -> (BTreeSet<SlotId>, BTreeSet<crate::ids::StorageRoleId>) {
        let mut slots = BTreeSet::new();
        let mut storage = BTreeSet::new();
        self.lenders
            .include(frame, &self.field_schema, &mut slots, &mut storage);
        let mut pending = vec![generator];
        let mut visited = BTreeSet::new();
        while let Some(body) = pending.pop() {
            if !visited.insert(body) {
                continue;
            }
            let Some(prepared) = self.prepared.get(body) else {
                continue;
            };
            let (locals, roles) = callee_frame_role_sets(&prepared.shape);
            for &slot in &locals {
                let ty = prepared
                    .local_types
                    .get(&slot)
                    .copied()
                    .or_else(|| prepared.shape.field_value_type(slot));
                if let Some(TypeKind::GeneratorFrame { body, .. }) =
                    ty.and_then(|ty| self.types.get(ty))
                {
                    self.lenders
                        .include(slot, &self.field_schema, &mut slots, &mut storage);
                    pending.push(*body);
                }
            }
            slots.extend(locals);
            storage.extend(roles);
        }
        (slots, storage)
    }

    fn generator_body_of_type(&self, ty: crate::ids::TypeId) -> Option<BodyId> {
        match self.types.get(ty) {
            Some(TypeKind::GeneratorFrame { body, .. }) => Some(*body),
            Some(TypeKind::Nominal {
                definition,
                arguments,
            }) if self
                .definitions
                .type_def(*definition)
                .and_then(|definition| definition.builtin())
                == Some(crate::types::definitions::BuiltinType::Box) =>
            {
                arguments
                    .first()
                    .and_then(|argument| self.generator_body_of_type(*argument))
            }
            _ => None,
        }
    }

    fn implementation_for(
        &mut self,
        body: BodyId,
        type_args: &[crate::ids::TypeId],
        bindings: &BTreeMap<GenericParamId, crate::ids::TypeId>,
    ) -> Result<ImplementationId, AnalysisFailure> {
        let canonical = type_args.to_vec();
        let key = (body, canonical.clone());
        if let Some(id) = self.implementation_ids.get(&key) {
            self.implementation_bindings
                .entry(*id)
                .or_insert_with(|| bindings.clone());
            return Ok(*id);
        }
        let id = self
            .implementation_counter
            .alloc()
            .map_err(|error| self.internal(error.to_string(), body, None))?;
        self.implementation_ids.insert(key, id);
        self.implementations.insert(id, (body, canonical));
        self.implementation_bindings.insert(id, bindings.clone());
        Ok(id)
    }

    fn dispatch_type_args(
        &self,
        body: BodyId,
        implementation: ImplementationId,
        stored: &[crate::ids::TypeId],
    ) -> Vec<crate::ids::TypeId> {
        let Some(prepared) = self.prepared.get(body) else {
            return stored.to_vec();
        };
        let Some(bindings) = self.implementation_bindings.get(&implementation) else {
            return stored.to_vec();
        };
        let mut args: Vec<crate::ids::TypeId> = Vec::with_capacity(prepared.generic_params.len());
        for parameter in &prepared.generic_params {
            let Some(argument) = bindings.get(parameter).copied() else {
                return stored.to_vec();
            };
            args.push(argument);
        }
        args
    }

    fn callable_plan_types_match(
        &self,
        callable_type: crate::ids::TypeId,
        prepared: &crate::analysis::prepare::PreparedBodyShape,
    ) -> bool {
        let Some(TypeKind::Function(signature_id)) = self.types.get(callable_type) else {
            return true;
        };
        let Some(signature) = self.types.callable(*signature_id) else {
            return true;
        };
        if signature.parameters.len() != prepared.parameter_slots.len() {
            return false;
        }
        // Unify the declared callable signature against the prepared body with
        // a single substitution map. Parameters are contravariant and results
        // are covariant, so an actual `never` result may satisfy any expected
        // result and an expected `never` parameter accepts any argument. This
        // also accepts nested generic results such as `fn(T) -> Result<T, E>`
        // instead of comparing only the outer nominal constructor.
        let mut bindings = BTreeMap::new();
        for (parameter, slot) in signature
            .parameters
            .iter()
            .zip(prepared.parameter_slots.iter().copied())
        {
            let Some(actual) = prepared.local_types.get(&slot).copied() else {
                return false;
            };
            // The declared parameter is what callers supply; the callee's
            // actual parameter must accept it.
            if !crate::analysis::specialization::unify_subtype(
                parameter.passing_type,
                actual,
                self.types,
                &mut bindings,
            ) {
                return false;
            }
        }
        let Some(result) = prepared.local_types.get(&prepared.return_slot).copied() else {
            return false;
        };
        // The callee's actual result must satisfy the declared result.
        crate::analysis::specialization::unify_subtype(
            result,
            signature.result,
            self.types,
            &mut bindings,
        )
    }

    /// A generic callable may pass through a signature with no layout for
    /// its captures. The source slot keeps the path in its original layout.
    /// Resolve it only when the selected implementation has that field.
    fn restore_capture_fields(&self, state: &mut AbstractState, shape: &ContextShape) {
        use super::facts::CapturedResource;
        for base in state.values_mut() {
            let BaseState::Reachable { may, .. } = base else {
                continue;
            };
            let mut opened = BTreeSet::new();
            let mut fields = Vec::new();
            may.retain(|fact| {
                let MayFact::CapturedField(holder, source, resource) = *fact else {
                    return true;
                };
                let Some(path) = shape
                    .field_path(source)
                    .or_else(|| self.shape_cache.values().find_map(|s| s.field_path(source)))
                else {
                    return true;
                };
                let Some(field) = shape.field_slot_relative(holder, &path.steps) else {
                    return true;
                };
                opened.insert((holder, resource));
                fields.push(match resource {
                    CapturedResource::Loan(loan) => MayFact::held_by(loan, field),
                    CapturedResource::Completion(obligation) => {
                        MayFact::Outstanding(field, obligation)
                    }
                });
                false
            });
            if !opened.is_empty() {
                may.retain(|fact| {
                    fact.captured_resource()
                        .is_none_or(|x| !opened.contains(&x))
                });
                may.extend(fields);
            }
        }
    }

    /// A spent prefix and an untouched suffix share one summary. Only
    /// the selected callee can use the original readiness of a fresh row.
    fn refine_indexed_captures(
        &self,
        context: ContextId,
        point: ProgramPoint,
        member: SlotId,
        callee: &PreparedBodyShape,
        entry: &mut AbstractState,
    ) {
        let Some(env) = callee.shape.env_parameter() else {
            return;
        };
        let caller = self.contexts.get(context).unwrap().key();
        let shape = &self.context_shapes[&context];
        let fresh = OnceLock::new();
        let fields = shape
            .env_field_slots(member)
            .iter()
            .zip(callee.shape.env_field_slots(env));
        for (i, (&source, &field)) in fields.enumerate() {
            // A dependency or partial aggregate needs more than an
            // initialization bit to describe the original capture.
            if !callee.shape.field_children(field).is_empty()
                || !self
                    .definitions
                    .closure_capture_type(callee.body, i as u32)
                    .is_some_and(|ty| {
                        crate::types::markers::reference_free(self.definitions, self.types, ty)
                    })
                || !caller.entry.iter().all(|(_, base)| match base {
                    BaseState::Reachable { may, must } => {
                        super::transfer::capture_ready(may, must, source)
                    }
                    _ => true,
                })
            {
                continue;
            }
            for base in entry.values_mut() {
                let BaseState::Reachable { may, must } = base else {
                    continue;
                };
                if !must.contains(&MustFact::full(field))
                    && *fresh.get_or_init(|| {
                        super::prepare::fresh_indexed_call(
                            &self.bodies[&caller.body],
                            shape,
                            self.definitions,
                            point,
                        )
                    })
                {
                    may.remove(&MayFact::initialization(
                        field,
                        super::facts::InitAlternative::Vacant,
                    ));
                    super::transfer::install_claimed_capture(&callee.shape, must, field);
                }
            }
        }
    }

    /// Check presence and ownership before looking up implementations.
    /// An empty target set for an available callable is a separate failure.
    fn check_callable_slot(
        shape: &ContextShape,
        state: &AbstractState,
        slot: SlotId,
    ) -> Result<(), CheckEvidence<LocalId>> {
        let field = shape.is_field_slot(slot);
        let mut reachable = false;
        for (_, base) in state.iter() {
            let Some(must) = base.must() else {
                continue;
            };
            reachable = true;
            if must.contains(&MustFact::vacant(slot))
                || must.contains(&MustFact::field_vacant(slot))
            {
                return Err(CheckEvidence::new(
                    Requirement::Initialized,
                    CheckOutcome::Violated,
                ));
            }
            let full = if field {
                must.contains(&MustFact::field_full(slot))
                    || must.contains(&MustFact::full(slot))
                    || shape
                        .field_base(slot)
                        .is_some_and(|parent| must.contains(&MustFact::full(parent)))
            } else {
                must.contains(&MustFact::full(slot))
            };
            let owned = must.contains(&MustFact::owns(slot))
                || must.contains(&MustFact::controls_package(slot))
                || shape.field_base(slot).is_some_and(|base| {
                    must.contains(&MustFact::owns(base))
                        || must.contains(&MustFact::controls_package(base))
                        || (shape.slot_convention(base)
                            == Some(super::shape::OwnershipConvention::OrdinaryValue)
                            && must.contains(&MustFact::field_full(slot)))
                });
            if !full {
                return Err(CheckEvidence::new(
                    Requirement::Initialized,
                    CheckOutcome::Unproven,
                ));
            }
            if !owned {
                return Err(CheckEvidence::new(
                    Requirement::Ownership,
                    CheckOutcome::Unproven,
                ));
            }
        }
        if !reachable {
            return Err(CheckEvidence::new(
                Requirement::Transfer,
                CheckOutcome::Unsupported,
            ));
        }
        Ok(())
    }

    fn implementations_on(
        &self,
        shape: &ContextShape,
        state: &AbstractState,
        slot: SlotId,
    ) -> BTreeSet<ImplementationId> {
        // A dynamic index selection keeps the aggregate family root as its
        // callable slot, so expose the union of its members. A constant-index
        // selection resolves to one prepared child and therefore exposes only
        // that child's alternatives.
        let family: BTreeSet<SlotId> = if shape.is_element_family_base(slot) {
            std::iter::once(slot)
                .chain(shape.field_descendants(slot))
                .collect()
        } else {
            std::iter::once(slot).collect()
        };
        state
            .iter()
            .filter_map(|(_, base)| base.may())
            .flat_map(|may| may.iter())
            .filter_map(|fact| match fact {
                MayFact::Implementation(candidate, implementation)
                    if family.contains(candidate) =>
                {
                    Some(*implementation)
                }
                _ => None,
            })
            .collect()
    }

    fn body_of(&self, context: ContextId) -> Option<BodyId> {
        self.contexts.get(context).map(|data| data.key().body)
    }

    fn process_visit(
        &mut self,
        context: ContextId,
        point: ProgramPoint,
    ) -> Result<(), AnalysisFailure> {
        let Some(body_id) = self.body_of(context) else {
            return Err(self.internal("work item names a missing context", None, Some(point)));
        };
        let Some(shape) = self.context_shapes.get(&context).cloned() else {
            return Err(self.internal("context has no prepared shape", body_id, Some(point)));
        };
        if !shape.plain_locals.is_empty() {
            let nodes = &mut self.contexts.get_mut(context).expect("known context").nodes;
            let old_facts = nodes.fact_count();
            if let Some(step) = nodes.advance_local(&shape, &self.bodies[&body_id], point) {
                self.usage.facts = self.usage.facts - old_facts + nodes.fact_count();
                charge_fact_visits(
                    &mut self.fact_visits,
                    step.visits,
                    self.limits,
                    body_id,
                    point,
                )?;
                if step.may_abort {
                    self.mark_may_abort(context, point.block);
                }
                let next = ProgramPoint::new(point.block, point.operation + 1);
                match step.successor {
                    LocalSuccessor::Join(state) => self.join_node(context, next, state)?,
                    LocalSuccessor::Appended(entries) => {
                        self.usage.replace_entries(None, entries);
                        self.enqueue(WorkItem::Visit {
                            context,
                            point: next,
                        });
                    }
                }
                return self.check_limits(body_id, next);
            }
        }
        let nodes = &mut self.contexts.get_mut(context).expect("known context").nodes;
        let Some((mut input, released)) = nodes.take_input(&self.bodies[&body_id], point) else {
            return Err(self.internal("work item has no joined state", body_id, Some(point)));
        };
        self.usage.facts -= released;
        if let Some(forwarded) =
            super::transfer::forward_control(&shape, &self.bodies[&body_id], point, &mut input)
        {
            charge_fact_visits(
                &mut self.fact_visits,
                forwarded.visits,
                self.limits,
                body_id,
                point,
            )?;
            for (target, state) in forwarded.edges {
                self.join_node(context, ProgramPoint::new(target, 0), state)?;
            }
            return self.check_limits(body_id, point);
        }
        charge_fact_visits(
            &mut self.fact_visits,
            input.fact_count(),
            self.limits,
            body_id,
            point,
        )?;
        let Some(body) = self.bodies.get(&body_id) else {
            return Err(self.internal(
                "body is missing from the program map",
                body_id,
                Some(point),
            ));
        };
        let Some(block) = body.block(point.block) else {
            return Err(self.internal("program point names a missing block", body_id, Some(point)));
        };
        let count = u32::try_from(block.operations.len()).map_err(|_| {
            self.internal("block operation count exceeds u32", body_id, Some(point))
        })?;
        if point.operation > count {
            return Err(self.internal(
                "program point is past the terminator",
                body_id,
                Some(point),
            ));
        }
        if point.operation == count {
            self.process_terminator(context, body_id, point, input, &shape)?;
        } else {
            self.process_operation(context, body_id, point, input, &shape)?;
        }
        self.check_limits(body_id, point)
    }

    fn process_operation(
        &mut self,
        context: ContextId,
        body_id: BodyId,
        point: ProgramPoint,
        input: AbstractState,
        shape: &ContextShape,
    ) -> Result<(), AnalysisFailure> {
        let input = if self.prepared.destructors.is_empty() {
            input
        } else {
            let owner = &self.bodies[&body_id];
            if let Some(reason) = input.iter().find_map(|(_, base)| {
                super::transfer::destructor_access_failure(shape, owner, point, base).map(
                    |message| {
                        FailureReason::new(Code::DestructorRestriction, message)
                            .with_check(Requirement::Destructor, CheckOutcome::Unproven)
                    },
                )
            }) {
                self.mark_bad_at(context, point, reason);
                return Ok(());
            }
            let state = self.apply_destructors(context, body_id, point, shape, input)?;
            if state.is_unreachable() {
                return Ok(());
            }
            state
        };
        let closure_body = {
            let body = self.bodies.get(&body_id).ok_or_else(|| {
                self.internal("body is missing from the program map", body_id, Some(point))
            })?;
            body.operation_at(point)
                .and_then(|operation| match &operation.kind {
                    OperationKind::Construct {
                        kind: AggregateKind::ClosureEnvironment { body },
                        ..
                    } => Some(*body),
                    _ => None,
                })
        };
        let implementation = match closure_body {
            Some(closure_body) => {
                let type_args = self
                    .contexts
                    .get(context)
                    .map(|data| data.key().type_arguments.clone())
                    .unwrap_or_default();
                let generic_params = self
                    .prepared
                    .get(body_id)
                    .map(|prepared| prepared.generic_params.clone())
                    .unwrap_or_default();
                let bindings: BTreeMap<GenericParamId, crate::ids::TypeId> = generic_params
                    .into_iter()
                    .zip(type_args.iter().copied())
                    .collect();
                Some(self.implementation_for(closure_body, &type_args, &bindings)?)
            }
            None => None,
        };
        let (step, owner) = {
            let body = self.bodies.get(&body_id).ok_or_else(|| {
                self.internal("body is missing from the program map", body_id, Some(point))
            })?;
            let Some(operation) = body.operation_at(point) else {
                return Err(self.internal(
                    "operation point has no operation",
                    body_id,
                    Some(point),
                ));
            };
            if let OperationKind::Copy { source, .. } = operation.kind {
                // Coarse slots can include implementations from sibling fields.
                // A projection with trivial cleanup cannot own a closure.
                let may_hold_closure = shape.place_value_type(source).is_none_or(|ty| {
                    crate::types::type_requires_cleanup(self.definitions, self.types, ty)
                });
                let noncopyable = may_hold_closure
                    && input.iter().any(|(_, state)| {
                        let BaseState::Reachable { may, must } = state else {
                            return false;
                        };
                        let Some((slot, _)) =
                            super::transfer::place_slot(shape, body, may, must, source)
                        else {
                            return false;
                        };
                        let copied = super::transfer::subtree_slots(shape, slot);
                        may.iter().any(|fact| match fact {
                            MayFact::Implementation(slot, id) if copied.contains(slot) => {
                                self.implementations.get(id).is_some_and(|(body, _)| {
                                    self.definitions.closure_copyable(*body) == Some(false)
                                })
                            }
                            _ => false,
                        })
                    });
                if noncopyable {
                    self.mark_bad_at(
                        context,
                        point,
                        FailureReason::new(
                            Code::InvalidTransfer,
                            "move required for a noncopyable closure environment",
                        )
                        .with_check(Requirement::Copyable, CheckOutcome::Unproven)
                        .with_declaration(body, source)
                        .with_note(
                            "use `move` to transfer the closure and its captures to the new owner",
                        ),
                    );
                    return Ok(());
                }
            }
            let (step, pending) = match operation.kind {
                OperationKind::Cleanup { set, .. } if !self.prepared.destructors.is_empty() => {
                    let cleanup = super::transfer::transfer_cleanup(
                        shape,
                        body,
                        point,
                        set,
                        &input,
                        |root, state| {
                            self.check_destructor_at(
                                body,
                                shape,
                                root,
                                state,
                                Some((context, point)),
                            )
                        },
                    )?;
                    (cleanup, None)
                }
                _ => transfer_operation_in_context(
                    shape,
                    body,
                    point,
                    &input,
                    implementation,
                    self.contexts.get(context).map(|data| &data.nodes),
                ),
            };
            if let Some(reason) = pending {
                self.pending_targets.insert((context, point), reason);
            } else {
                self.pending_targets.remove(&(context, point));
            }
            (step, body)
        };

        if let Some(loan) = Self::surviving_frame_borrow(shape, owner, &input, point) {
            self.mark_bad_at(
                context,
                point,
                FailureReason::new(
                    Code::GeneratorBorrow,
                    "drop would destroy storage still borrowed by a suspended frame",
                )
                .with_check(Requirement::Generator, CheckOutcome::Unproven)
                .with_loan(shape, owner, loan)
                .with_note("finish or drop the generator before destroying the borrowed value"),
            );
            return Ok(());
        }
        match step {
            CheckedStep::Bad(reason) => {
                self.mark_bad_at(context, point, reason);
                Ok(())
            }
            CheckedStep::Unsupported(report) => Err(AnalysisFailure::Unsupported(report)),
            CheckedStep::Continue {
                successor,
                may_abort,
            } => {
                if may_abort {
                    self.mark_may_abort(context, point.block);
                }
                if !self.prepared.destructors.is_empty() {
                    self.check_constructed_receiver(body_id, point, shape, &successor)?;
                }
                let Some(next) = point.operation.checked_add(1) else {
                    return Err(self.internal("operation point overflows", body_id, Some(point)));
                };
                self.join_node(context, ProgramPoint::new(point.block, next), successor)
            }
        }
    }

    fn process_terminator(
        &mut self,
        context: ContextId,
        body_id: BodyId,
        point: ProgramPoint,
        input: AbstractState,
        shape: &ContextShape,
    ) -> Result<(), AnalysisFailure> {
        let terminator = {
            let body = self.bodies.get(&body_id).ok_or_else(|| {
                self.internal("body is missing from the program map", body_id, Some(point))
            })?;
            body.terminator_at(point).cloned().ok_or_else(|| {
                self.internal("terminator point has no terminator", body_id, Some(point))
            })?
        };

        if let TerminatorKind::Call {
            target, arguments, ..
        } = &terminator.kind
        {
            // A generator, task or intrinsic can use an exclusive reference
            // without returning through the ordinary call-exit mapping.
            let input = match target {
                CallTarget::Direct(_) | CallTarget::Callable(_) => input,
                CallTarget::Intrinsic(_)
                    if !arguments.iter().any(|a| {
                        a.convention.reference_mode() == Some(crate::types::RefMode::Exclusive)
                    }) =>
                {
                    input
                }
                _ => super::transfer::forget_aliased_tags(shape, input),
            };
            let mut dispatch = |input: AbstractState| {
                if matches!(target, CallTarget::Direct(_)) {
                    if let Some(choices) = super::boundary::argument_choices(
                        shape,
                        &self.bodies[&body_id],
                        &input,
                        arguments,
                    ) {
                        for choice in choices {
                            self.process_call(context, body_id, point, choice, &terminator.kind)?;
                        }
                        return Ok(());
                    }
                }
                self.process_call(context, body_id, point, input, &terminator.kind)
            };
            // A call mapping carries one set of borrowed targets and exit
            // obligations. An absent payload (e.g. None in Option<&T>) must
            // not acquire the obligations of a different input partition.
            // Group real choices without forming a product of independent
            // argument and callable alternatives.
            if input.entry_count() > 1
                && matches!(
                    target,
                    CallTarget::Callable(_)
                        | CallTarget::Direct(_)
                        | CallTarget::Spawn
                        | CallTarget::SpawnIn
                        | CallTarget::Join
                )
            {
                // A reference can be in a field or in an array's member
                // summary. Keep the referent's Full fact with the partition
                // that supplies its loan when argument tags disappear.
                let holders: BTreeSet<_> = arguments
                    .iter()
                    .filter_map(|a| shape.direct_local_slot(a.operand.as_local()?))
                    .flat_map(|s| shape.value_slots(s))
                    .filter(|&s| {
                        shape.slot_convention(s)
                            == Some(super::shape::OwnershipConvention::Reference)
                    })
                    .collect();
                if !shape.callable_locals.is_empty() || !holders.is_empty() {
                    let mut choices = BTreeMap::<_, AbstractState>::new();
                    for (key, base) in input.into_entries() {
                        let calls = key.labels()[shape.variant_position_count()..].to_vec();
                        let bindings = super::boundary::argument_bindings(shape, &base, &holders);
                        choices
                            .entry((calls, bindings))
                            .or_default()
                            .insert(key, base);
                    }
                    for choice in choices.into_values() {
                        dispatch(choice)?;
                    }
                    return Ok(());
                }
            }
            return dispatch(input);
        }

        let edges = {
            let body = self.bodies.get(&body_id).ok_or_else(|| {
                self.internal("body is missing from the program map", body_id, Some(point))
            })?;
            transfer_terminator(shape, body, point, &input)
        };

        if let Some(unsupported) = &edges.unsupported {
            return Err(AnalysisFailure::Unsupported(unsupported.clone()));
        }
        if edges.bad {
            self.mark_bad_at(
                context,
                point,
                edges.reason.unwrap_or_else(|| match terminator.kind {
                    TerminatorKind::Suspend { .. } => FailureReason::new(
                        Code::GeneratorBorrow,
                        "cannot yield this value while a borrow still depends on its storage",
                    ),
                    TerminatorKind::SwitchTag { .. } => FailureReason::new(
                        Code::MissingPermission,
                        "cannot select a match arm for this value",
                    ),
                    _ => FailureReason::new(
                        Code::InvalidTransfer,
                        "execution can reach a point that must be unreachable",
                    ),
                }),
            );
            if edges.may_abort {
                self.mark_may_abort(context, point.block);
            }
            return Ok(());
        }
        if edges.may_abort {
            self.mark_may_abort(context, point.block);
        }

        for (state, suspension) in edges.suspensions {
            self.add_suspension(context, state, suspension)?;
        }
        if let Some(completed) = edges.generator_completed {
            self.add_generator_completion(context, completed)?;
        }
        if matches!(terminator.kind, TerminatorKind::Return) {
            let owns_environment = self.contexts.get(context).unwrap().key().owns_environment;
            for (label, mut state) in edges.exits {
                if owns_environment {
                    if !self.prepared.destructors.is_empty() {
                        state =
                            self.apply_capture_destructors(context, body_id, point, shape, state)?;
                    }
                    if state.is_unreachable() {
                        continue;
                    }
                    if let Err(reason) = super::transfer::drop_worker_environment(
                        shape,
                        &self.bodies[&body_id],
                        &mut state,
                    ) {
                        self.mark_bad_at(context, point, reason);
                        return Ok(());
                    }
                }
                self.add_exit(context, label, state)?;
            }
        }

        for (target, state) in edges.edges {
            self.join_node(context, ProgramPoint::new(target, 0), state)?;
        }
        Ok(())
    }

    fn process_call(
        &mut self,
        context: ContextId,
        caller_body: BodyId,
        point: ProgramPoint,
        input: AbstractState,
        terminator: &TerminatorKind,
    ) -> Result<(), AnalysisFailure> {
        let TerminatorKind::Call {
            site,
            target,
            arguments,
            destination,
            continuation,
            type_arguments,
        } = terminator
        else {
            return Err(self.internal(
                "call point is not a call terminator",
                caller_body,
                Some(point),
            ));
        };
        if !self.bodies[&caller_body]
            .place(*destination)
            .is_some_and(|place| place.is_direct())
        {
            self.mark_bad_at(
                context,
                point,
                FailureReason::new(
                    Code::InvalidTransfer,
                    "call result requires a local carrier",
                )
                .with_check(Requirement::Transfer, CheckOutcome::Unsupported),
            );
            return Ok(());
        }
        if *target == CallTarget::Join
            || matches!(target, CallTarget::Intrinsic(id) if self.definitions.intrinsic(*id)
                .is_some_and(|def| def.intrinsic_kind == IntrinsicKind::TaskGroupWait))
        {
            return self.process_join(context, point, input, terminator);
        }
        let caller = self.contexts.get(context).expect("active context").key();
        let bindings = crate::types::TypeSubstitution::from_pairs(
            self.prepared
                .get(caller_body)
                .expect("prepared caller")
                .generic_params
                .iter()
                .copied()
                .zip(caller.type_arguments.iter().copied()),
        );
        let call_args: Vec<_> = type_arguments
            .iter()
            .map(|argument| self.types.substitute(*argument, &bindings))
            .collect();
        if let CallTarget::Intrinsic(intrinsic) = target {
            return self.process_intrinsic(
                context,
                caller_body,
                point,
                input,
                *intrinsic,
                &call_args,
                arguments,
                *destination,
                *continuation,
            );
        }
        if let CallTarget::GeneratorConstructor(generator) = target {
            return self.process_generator_constructor(
                context,
                caller_body,
                point,
                input,
                arguments,
                *destination,
                *continuation,
                *generator,
                &call_args,
            );
        }
        if let CallTarget::GeneratorResume { frame } = target {
            return self.process_generator_resume(
                context,
                caller_body,
                point,
                input,
                *frame,
                *destination,
                *continuation,
            );
        }
        let task_argument = if matches!(target, CallTarget::Spawn | CallTarget::SpawnIn) {
            let local = arguments.last().and_then(|a| a.operand.as_local());
            let place = self.bodies[&caller_body]
                .iter_places()
                .find(|(_, p)| p.is_direct() && Some(p.base) == local)
                .map(|(id, _)| id);
            Some(place.ok_or_else(|| {
                self.internal("task operand has no place", caller_body, Some(point))
            })?)
        } else {
            None
        };
        #[derive(Copy, Clone)]
        enum DispatchKind {
            Direct,
            Callable(super::boundary::CallableEnvironment),
            Spawn(SlotId),
        }

        struct CallPlan {
            body: BodyId,
            canonical_args: Vec<crate::ids::TypeId>,
            implementation: Option<ImplementationId>,
            member: Option<SlotId>,
        }

        let callable_target = task_argument.map(CallTarget::Callable);
        let (kind, plans) = match callable_target.as_ref().unwrap_or(target) {
            CallTarget::Direct(callee_body) => (
                DispatchKind::Direct,
                vec![CallPlan {
                    body: *callee_body,
                    canonical_args: call_args
                        .into_iter()
                        .map(|ty| {
                            super::prepare::direct_argument_shape(self.types, self.definitions, ty)
                        })
                        .collect(),
                    implementation: None,
                    member: None,
                }],
            ),
            CallTarget::Callable(callable_place) => {
                let Some(caller) = self.bodies.get(&caller_body) else {
                    return Err(self.internal("caller body is missing", caller_body, Some(point)));
                };
                let Some(caller_shape) = self.context_shapes.get(&context) else {
                    return Err(self.internal(
                        "caller context has no prepared shape",
                        caller_body,
                        Some(point),
                    ));
                };
                let (dispatch, callable_slot) = if task_argument.is_some() {
                    let Some(slot) = caller_shape
                        .slot_for_place(*callable_place, &caller.places[*callable_place])
                    else {
                        return Err(self.internal(
                            "task operand has no slot",
                            caller_body,
                            Some(point),
                        ));
                    };
                    (DispatchKind::Spawn(slot), slot)
                } else {
                    match super::boundary::callable_environment(
                        &input,
                        caller_shape,
                        caller,
                        point,
                        *callable_place,
                        arguments,
                    ) {
                        Ok(env) => (DispatchKind::Callable(env), env.target),
                        Err(error) => {
                            let reason = diagnostics::call_failure(
                                caller_shape,
                                caller,
                                &input,
                                arguments,
                                error,
                            );
                            self.mark_bad_at(context, point, reason);
                            return Ok(());
                        }
                    }
                };
                let members = super::transfer::indexed_callables(
                    caller_shape,
                    caller,
                    &input,
                    *callable_place,
                    callable_slot,
                );
                let fields = members
                    .iter()
                    .flatten()
                    .copied()
                    .filter(|&member| caller_shape.is_field_slot(member));
                if let Err(evidence) = std::iter::once(callable_slot)
                    .chain(fields)
                    .try_for_each(|slot| Self::check_callable_slot(caller_shape, &input, slot))
                {
                    let reason = diagnostics::callable_failure(
                        caller_shape,
                        caller,
                        point,
                        *callable_place,
                        self.contexts.get(context).map(|data| &data.nodes),
                        evidence,
                    );
                    self.mark_bad_at(context, point, reason);
                    return Ok(());
                }
                let mut plans = Vec::new();
                let slots = members
                    .as_deref()
                    .unwrap_or(std::slice::from_ref(&callable_slot));
                let mut candidates = Vec::new();
                for &slot in slots {
                    let mut ids = self.implementations_on(caller_shape, &input, slot);
                    if ids.is_empty() {
                        candidates.clear();
                        break;
                    }
                    // An erased family shares positional capture slots. Once a
                    // body opens its environment, the declared capture type
                    // rules out implementations that belong to other bodies.
                    if caller_shape.is_env_field(slot) {
                        if let Some(ty) = caller_shape.place_value_type(*callable_place) {
                            ids.retain(|id| {
                                self.implementations
                                    .get(id)
                                    .and_then(|(body, _)| self.prepared.get(*body))
                                    .is_none_or(|callee| self.callable_plan_types_match(ty, callee))
                            });
                            if ids.is_empty() {
                                return Err(AnalysisFailure::Unsupported(UnsupportedOp::new(
                                    caller_body,
                                    point,
                                    UnsupportedFeature::Callable,
                                )));
                            }
                        }
                    }
                    candidates.extend(ids.into_iter().map(|id| (slot, id)));
                }
                if candidates.is_empty() {
                    // No implementation fact means the callable value is
                    // genuinely unknown; this stays a structured unsupported
                    // feature rather than a capability failure.
                    return Err(AnalysisFailure::Unsupported(UnsupportedOp::new(
                        caller_body,
                        point,
                        UnsupportedFeature::UnknownCallable,
                    )));
                }
                for (slot, implementation) in candidates {
                    let Some((body, type_args)) =
                        self.implementations.get(&implementation).cloned()
                    else {
                        return Err(self.internal(
                            "callable implementation is not in the table",
                            caller_body,
                            Some(point),
                        ));
                    };
                    let Some(prepared) = self.prepared.get(body) else {
                        return Err(self.internal(
                            "callable body has no prepared shape",
                            caller_body,
                            Some(point),
                        ));
                    };
                    if task_argument.is_none()
                        && self.definitions.closure_mutates_environment(body) == Some(true)
                        && caller
                            .place(*callable_place)
                            .and_then(|place| caller.local(place.base))
                            .is_some_and(|decl| {
                                matches!(
                                    decl.role,
                                    crate::mir::LocalRole::Binding
                                        | crate::mir::LocalRole::Parameter
                                ) && !decl.binding_mutability.is_mutable()
                                    && !matches!(
                                        self.types.get(decl.ty),
                                        Some(TypeKind::Reference {
                                            mode: crate::types::RefMode::Exclusive,
                                            ..
                                        })
                                    )
                            })
                    {
                        self.mark_bad_at(
                            context,
                            point,
                            FailureReason::new(Code::MissingPermission, "cannot call a mutating closure through an immutable binding")
                                .with_check(Requirement::WritePermission, CheckOutcome::Violated)
                                .with_declaration(caller, *callable_place)
                                .with_note("mark the binding or parameter with `@` to allow the closure to update its captures"),
                        );
                        return Ok(());
                    }
                    // Incompatible alternatives are rejected structurally: a
                    // family may be heterogeneous in captures, but every member
                    // must still fit the call's argument and generic shape.
                    if arguments.len()
                        != prepared.parameter_slots.len()
                            + 1
                            + usize::from(*target == CallTarget::SpawnIn)
                    {
                        return Err(AnalysisFailure::Unsupported(UnsupportedOp::new(
                            caller_body,
                            point,
                            UnsupportedFeature::Callable,
                        )));
                    }
                    let expected = prepared.generic_params.len();
                    let mut dispatch = self.dispatch_type_args(body, implementation, &type_args);
                    if dispatch.len() != expected {
                        dispatch = type_args;
                    }
                    if dispatch.len() != expected {
                        return Err(AnalysisFailure::Unsupported(UnsupportedOp::new(
                            caller_body,
                            point,
                            UnsupportedFeature::Callable,
                        )));
                    }
                    if let Some(callable_type) = caller_shape.place_value_type(*callable_place) {
                        if !self.callable_plan_types_match(callable_type, prepared) {
                            return Err(AnalysisFailure::Unsupported(UnsupportedOp::new(
                                caller_body,
                                point,
                                UnsupportedFeature::Callable,
                            )));
                        }
                    }
                    plans.push(CallPlan {
                        body,
                        canonical_args: dispatch,
                        implementation: Some(implementation),
                        member: members.as_ref().map(|_| slot),
                    });
                }
                (dispatch, plans)
            }
            _ => {
                return Err(AnalysisFailure::Unsupported(UnsupportedOp::new(
                    caller_body,
                    point,
                    UnsupportedFeature::Call,
                )))
            }
        };

        // Dispatch every alternative through the same caller state. Each plan
        // interns its own callee context keyed by its implementation binding and
        // registers its own waiter, so exits are analyzed separately and joined
        // back onto the caller continuation.
        for plan in plans {
            let template = self.prepared.get(plan.body).ok_or_else(|| {
                self.internal(
                    "callee body has no prepared shape",
                    caller_body,
                    Some(point),
                )
            })?;
            let mut prepared =
                template.with_shape(self.shape_for_layout(template, &plan.canonical_args)?);
            let call = {
                let Some(caller) = self.bodies.get(&caller_body) else {
                    return Err(self.internal("caller body is missing", caller_body, Some(point)));
                };
                let Some(active) = self.context_shapes.get(&context).cloned() else {
                    return Err(self.internal(
                        "caller context has no prepared shape",
                        caller_body,
                        Some(point),
                    ));
                };
                let caller_shape = &*active;
                let enter = |callee_shape: &PreparedBodyShape| match kind {
                    DispatchKind::Spawn(slot) => super::boundary::enter_environment_call(
                        &input,
                        caller_shape,
                        callee_shape,
                        caller,
                        point,
                        slot,
                        None,
                        &[],
                        &plan.canonical_args,
                    )
                    .map(|(entry, suspended, mapping, slot)| {
                        ((entry, suspended, mapping), Some(slot))
                    }),
                    DispatchKind::Callable(environment) => enter_selected_callable(
                        &input,
                        caller_shape,
                        callee_shape,
                        caller,
                        point,
                        environment,
                        plan.member,
                        arguments,
                        &plan.canonical_args,
                    )
                    .map(|(entry, suspended, mapping, slot)| {
                        ((entry, suspended, mapping), Some(slot))
                    }),
                    DispatchKind::Direct => enter_call_with_suspended(
                        &input,
                        caller_shape,
                        callee_shape,
                        caller,
                        point,
                        arguments,
                        &plan.canonical_args,
                    )
                    .map(|(entry, suspended, mapping)| ((entry, suspended, mapping), None)),
                };

                // Boundary projection is pure. Only a reference to a suspended
                // instance of this body needs a second projection with fresh roles.
                match enter(&prepared) {
                    Ok(((_, _, mapping), _))
                        if !mapping
                            .shared_targets
                            .is_disjoint(&mapping.callee_local_roles) =>
                    {
                        let Some(layout) = self.activation_layout(
                            &prepared,
                            &plan.canonical_args,
                            &mapping.shared_targets,
                        )?
                        else {
                            let reason = FailureReason::new(
                                Code::MissingPermission,
                                "cannot distinguish the storage borrowed by the recursive arguments",
                            )
                            .with_check(Requirement::Transfer, CheckOutcome::Unsupported);
                            self.mark_bad_at(context, point, reason);
                            return Ok(());
                        };
                        prepared = layout;
                        enter(&prepared)
                    }
                    other => other,
                }
            };
            let ((mut callee_entry, suspended_caller, mapping), callable_slot) = match call {
                Ok(call) => call,
                Err(error) => {
                    let reason = diagnostics::call_failure(
                        &self.context_shapes[&context],
                        &self.bodies[&caller_body],
                        &input,
                        arguments,
                        error,
                    );
                    self.mark_bad_at(context, point, reason);
                    return Ok(());
                }
            };
            if callable_slot.is_some() {
                self.restore_capture_fields(&mut callee_entry, &prepared.shape);
                if let Some(member) = plan.member {
                    self.refine_indexed_captures(
                        context,
                        point,
                        member,
                        &prepared,
                        &mut callee_entry,
                    );
                }
            }
            if task_argument.is_some() && tasks::imports_group(&callee_entry) {
                self.mark_bad_at(
                    context,
                    point,
                    FailureReason::new(
                        Code::ThreadSafety,
                        "a task group must stay in its parent task",
                    )
                    .with_check(Requirement::ThreadSafety, CheckOutcome::Unproven),
                );
                return Ok(());
            }
            if task_argument.is_some()
                && callable_slot.is_some_and(|slot| {
                    super::thread::blocks_send(
                        &self.context_shapes[&context],
                        &input,
                        &BTreeSet::from([slot]),
                    )
                })
            {
                self.mark_bad_at(
                    context,
                    point,
                    FailureReason::new(Code::ThreadSafety, "the capture is thread-bound. Workers require Send for ownership and Sync for shared access")
                        .with_check(Requirement::ThreadSafety, CheckOutcome::Unproven),
                );
                return Ok(());
            }
            let caller_shape = &self.context_shapes[&context];
            prepared
                .shape
                .import_borrowed_layouts(caller_shape, mapping.borrowed_targets());
            for loan in &mapping.shared_loans {
                if let Some(projection) = caller_shape.indexed_reborrows.get(loan) {
                    prepared
                        .shape
                        .indexed_reborrows
                        .entry(*loan)
                        .or_insert_with(|| projection.clone());
                }
            }
            // Import the frame layout so a resume in the callee observes the
            // suspension point and retains references to inline frame cells.
            for target in mapping.borrowed_frames(caller_shape) {
                prepared.shape.mark_generator_frame_slot(target);
                prepared
                    .shape
                    .add_frame_value_slot(target, caller_shape.frame_values()[&target].clone());
            }
            let mut borrowed_tags = Vec::new();
            for slot in mapping.borrowed_tags(caller_shape, &callee_entry, false) {
                // Recursive activations can reuse local roles.
                if !mapping.callee_local_roles.contains(&slot) {
                    let from = caller_shape.variant_position_for_slot(slot).unwrap();
                    let labels = caller_shape.variant_labels(from);
                    let to = prepared.shape.observe_field_tag(slot, labels.to_vec());
                    borrowed_tags.push((from, to));
                }
            }
            let callee_shape = &prepared.shape;
            let env_pair = callable_slot.zip(callee_shape.env_parameter());
            let mut observations = super::boundary::observation_pairs(
                caller_shape,
                callee_shape,
                mapping
                    .parameter_pairs
                    .iter()
                    .copied()
                    .chain(env_pair)
                    .chain(
                        mapping
                            .borrowed_frames(caller_shape)
                            .map(|slot| (slot, slot)),
                    ),
            );
            observations.extend(borrowed_tags);
            let mut callee_entry = translate_partitions(
                &callee_entry,
                &callee_shape.entry_partition_key(),
                &observations,
            );
            // The caller's frame-state (and other carrier) partitions are
            // preserved until the callee returns. Collapsing them here would
            // erase the suspended generator state before the continuation's
            // movement and exit decisions. The return edge re-keys each callee
            // exit component onto every saved caller partition instead.
            let rename = self
                .read_inputs
                .get(&plan.body)
                .filter(|_| callable_slot.is_none())
                .and_then(|input| {
                    input.enter(caller_shape, callee_shape, &mapping, &mut callee_entry)
                });
            let mut key =
                ContextKey::new(plan.body, plan.canonical_args.clone(), callee_entry.clone());
            key.shared_slices.clone_from(&mapping.shared_slices);
            if callable_slot.is_none() {
                for (&local, &index) in &callee_shape.index_parameters {
                    if let Some(value) = arguments
                        .get(index)
                        .and_then(|arg| arg.operand.as_local())
                        .and_then(|source| caller_shape.constant_local(source))
                    {
                        key.index_arguments.insert(local, value);
                    }
                }
            }
            if let Some(names) = &rename {
                key.shared_modes
                    .insert(names.formal(), crate::types::RefMode::Shared);
            } else {
                key.shared_modes.clone_from(&mapping.shared_loan_modes);
            }
            key.owns_environment = task_argument.is_some();
            if let Some(implementation) = plan.implementation {
                key = key.with_implementations(vec![implementation]);
            }
            let (callee_context, is_new) = self
                .contexts
                .intern(key)
                .map_err(|error| self.internal(error.to_string(), caller_body, Some(point)))?;
            if is_new {
                let key = self.contexts.get(callee_context).unwrap().key();
                let mut shape = prepared.shape;
                shape.record_parameter_origins(&callee_entry, &prepared.parameter_slots);
                shape.shared_slices.clone_from(&key.shared_slices);
                shape.constant_locals.extend(&key.index_arguments);
                for (&loan, &mode) in &key.shared_modes {
                    shape.record_loan_mode(loan, mode);
                }
                self.context_shapes.insert(callee_context, shape.into());
            }

            let waiter = Waiter {
                caller: context,
                call_site: *site,
                call_point: point,
                callee: callee_context,
                continuation: *continuation,
                destination: *destination,
                callable_slot,
                mapping,
                // Spawn continues immediately. Keep only the child boundary,
                // never a snapshot of unrelated parent state.
                suspended_caller: if task_argument.is_some() {
                    AbstractState::new()
                } else {
                    suspended_caller
                },
            };
            let previous_waiter = self.waiters.id_for(&waiter);
            let previous_size = previous_waiter.and_then(|id| self.waiters.size(id));
            let grew = previous_waiter
                .and_then(|id| self.waiters.get(id))
                .is_none_or(|existing| !waiter.suspended_caller.leq(&existing.suspended_caller));
            let (waiter_id, created) = self
                .waiters
                .insert_dedup(waiter)
                .map_err(|error| self.internal(error.to_string(), caller_body, Some(point)))?;
            self.usage
                .replace_size(previous_size, self.waiters.size(waiter_id).unwrap());
            if let Some(names) = rename {
                self.caller_names.insert(waiter_id, names);
            }
            if let Some(data) = self.contexts.get_mut(callee_context) {
                data.waiters.insert(waiter_id);
            }

            if is_new {
                self.usage.facts += callee_entry.fact_count();
                let entry_block = self
                    .bodies
                    .get(&plan.body)
                    .map(|body| body.entry)
                    .ok_or_else(|| {
                        self.internal("callee body is missing", caller_body, Some(point))
                    })?;
                self.join_node(
                    callee_context,
                    ProgramPoint::new(entry_block, 0),
                    callee_entry,
                )?;
            }

            let should_apply = created
                || grew
                || self
                    .contexts
                    .get(callee_context)
                    .map(|data| data.bad || data.may_abort || !data.exits.is_empty())
                    .unwrap_or(true);
            if should_apply {
                self.enqueue(WorkItem::ApplyExit { waiter: waiter_id });
            }
            if let Some(work) = task_argument {
                match super::transfer::spawn_child(
                    &self.context_shapes[&context],
                    &self.bodies[&caller_body],
                    &input,
                    point,
                    work,
                    *destination,
                    (*target == CallTarget::SpawnIn).then(|| &arguments[0]),
                    callee_context,
                ) {
                    Ok(next) => {
                        self.join_node(context, ProgramPoint::new(*continuation, 0), next)?
                    }
                    Err(reason) => self.mark_bad_at(context, point, reason),
                }
                self.mark_may_abort(context, point.block);
            }
        }
        self.check_limits(caller_body, point)
    }

    #[allow(clippy::too_many_arguments)]
    fn process_generator_constructor(
        &mut self,
        context: ContextId,
        caller_body: BodyId,
        point: ProgramPoint,
        input: AbstractState,
        arguments: &[crate::mir::CallArgument],
        destination: crate::ids::PlaceId,
        continuation: BlockId,
        generator: BodyId,
        type_arguments: &[crate::ids::TypeId],
    ) -> Result<(), AnalysisFailure> {
        let Some(caller_shape) = self.context_shapes.get(&context).cloned() else {
            return Err(self.internal(
                "caller context has no prepared shape",
                caller_body,
                Some(point),
            ));
        };
        let Some(template) = self.prepared.get(generator) else {
            return Err(self.internal(
                "generator constructor has no prepared shape",
                generator,
                Some(point),
            ));
        };
        // Map arguments into the same capture and field slots that the body
        // will use when the caller resumes this frame.
        let mut callee = template.with_shape(self.shape_for_layout(template, type_arguments)?);
        let Some(internal) = callee.generator_internal_loan() else {
            return Err(self.internal(
                "generator body has no reserved internal loan",
                generator,
                Some(point),
            ));
        };
        let Some(frame_schema) = callee.shape.generator_frame_schema().cloned() else {
            return Err(self.internal(
                "generator body has no prepared frame schema",
                generator,
                Some(point),
            ));
        };
        let Some(body) = self.bodies.get(&caller_body) else {
            return Err(self.internal("caller body is missing", caller_body, Some(point)));
        };
        let Some(destination_slot) = slot_for_place(&caller_shape, body, destination) else {
            self.mark_bad_at(
                context,
                point,
                FailureReason::new(
                    Code::InvalidTransfer,
                    "generator constructor destination has no slot",
                )
                .with_check(Requirement::Transfer, CheckOutcome::Unsupported),
            );
            return Ok(());
        };
        self.generator_sites
            .entry(generator)
            .or_default()
            .insert(GeneratorSite::Constructor { context, point });

        let (callee_entry, caller_suspended, mapping) = match enter_call_with_suspended(
            &input,
            &caller_shape,
            &callee,
            body,
            point,
            arguments,
            type_arguments,
        ) {
            Ok(call) => call,
            Err(error) => {
                let reason =
                    diagnostics::call_failure(&caller_shape, body, &input, arguments, error);
                self.mark_bad_at(context, point, reason);
                return Ok(());
            }
        };
        // A frame can borrow a field introduced by a generic caller's concrete layout.
        callee
            .shape
            .import_borrowed_layouts(&caller_shape, mapping.borrowed_targets());
        let generator_shape = callee.shape;
        let callee_context = {
            let key = ContextKey::new(generator, type_arguments.to_vec(), callee_entry.clone());
            let (callee_context, created) = self
                .contexts
                .intern(key)
                .map_err(|error| self.internal(error.to_string(), caller_body, Some(point)))?;
            self.context_shapes
                .entry(callee_context)
                .or_insert_with(|| generator_shape.clone().into());
            let is_new_context = self
                .generator_contexts
                .entry(generator)
                .or_default()
                .insert(callee_context);
            if created {
                self.usage.facts += callee_entry.fact_count();
            }
            if created || is_new_context {
                let entry_block = self
                    .bodies
                    .get(&generator)
                    .map(|body| body.entry)
                    .ok_or_else(|| {
                        self.internal("generator body is missing", generator, Some(point))
                    })?;
                self.join_node(
                    callee_context,
                    ProgramPoint::new(entry_block, 0),
                    callee_entry,
                )?;
                self.refresh_generator_sites(callee_context);
            }
            callee_context
        };

        let callee_data = self.contexts.get(callee_context).cloned().ok_or_else(|| {
            self.internal(
                "generator constructor lost its body context",
                caller_body,
                Some(point),
            )
        })?;
        if callee_data.bad {
            self.record_bad_at(context, point, None);
            return Ok(());
        }
        let caller_frame = caller_shape.frame_value(destination_slot).cloned();
        let (mut local_slots, local_storage) = callee_frame_role_sets(&generator_shape);
        local_slots.extend(frame_schema.locals.values().copied());
        let mut frame_may = BTreeSet::new();
        frame_may.insert(MayFact::live_loan(internal));
        frame_may.insert(MayFact::held_by(internal, destination_slot));
        // The constructor executes no body operations. Only the parameter
        // locals transferred by the call boundary are present, so no
        // suspension-derived internal loan is installed yet.
        let entry_may = frame_state_may(
            &callee_data.key().entry,
            &generator_shape,
            destination_slot,
            None,
            internal,
            &local_slots,
            &local_storage,
            caller_frame.as_ref(),
        );
        frame_may.extend(entry_may);
        let entry_must = frame_state_must(&callee_data.key().entry, &local_slots, &local_storage);
        let child_slots: BTreeSet<SlotId> = caller_frame
            .as_ref()
            .map(|frame| frame.child_slots.iter().copied().collect())
            .unwrap_or_default();
        let child_storage: BTreeSet<crate::ids::StorageRoleId> = caller_frame
            .as_ref()
            .map(|frame| frame.child_storage.iter().copied().collect())
            .unwrap_or_default();
        let mut output = AbstractState::new();
        for (key, base) in caller_suspended.iter() {
            let BaseState::Reachable { may, must } = base else {
                output.insert(key.clone(), base.clone());
                continue;
            };
            let mut may = may.clone();
            let mut must = must.clone();
            may.extend(frame_may.iter().copied());
            strip_frame_must(destination_slot, &child_slots, &child_storage, &mut must);
            must.extend(entry_must.iter());
            must.remove(&MustFact::vacant(destination_slot));
            must.remove(&MustFact::frame_completed(destination_slot));
            must.insert(MustFact::full(destination_slot));
            must.insert(MustFact::owns(destination_slot));
            must.insert(MustFact::can_read(destination_slot));
            must.insert(MustFact::can_write(destination_slot));
            let key = caller_shape.canonical_partition_key(key);
            let key = install_frame_state(
                &caller_shape,
                destination_slot,
                key,
                caller_frame.as_ref().map(|frame| frame.initial),
            );
            output.insert(key, BaseState::from_sets(may, must));
        }
        self.join_node(context, ProgramPoint::new(continuation, 0), output)
    }

    #[allow(clippy::too_many_arguments)]
    fn process_generator_resume(
        &mut self,
        context: ContextId,
        caller_body: BodyId,
        point: ProgramPoint,
        input: AbstractState,
        frame: crate::ids::PlaceId,
        destination: crate::ids::PlaceId,
        continuation: BlockId,
    ) -> Result<(), AnalysisFailure> {
        let Some(caller_shape) = self.context_shapes.get(&context).cloned() else {
            return Err(self.internal(
                "caller context has no prepared shape",
                caller_body,
                Some(point),
            ));
        };
        let Some(body) = self.bodies.get(&caller_body) else {
            return Err(self.internal("caller body is missing", caller_body, Some(point)));
        };
        let Some(generator) = caller_shape.resume_generator(point) else {
            return Err(AnalysisFailure::Unsupported(UnsupportedOp::new(
                caller_body,
                point,
                UnsupportedFeature::Call,
            )));
        };
        let Some(internal) = self.prepared.generator_internal_loan(generator) else {
            return Err(self.internal(
                "resumed generator has no reserved internal loan",
                generator,
                Some(point),
            ));
        };
        let Some(yielded) = caller_shape.resume_loan(point) else {
            return Err(self.internal(
                "resume site has no reserved yielded loan",
                caller_body,
                Some(point),
            ));
        };
        let Some(destination_slot) = slot_for_place(&caller_shape, body, destination) else {
            self.mark_bad_at(
                context,
                point,
                FailureReason::new(
                    Code::InvalidTransfer,
                    "generator resume destination has no slot",
                )
                .with_check(Requirement::Transfer, CheckOutcome::Unsupported),
            );
            return Ok(());
        };
        let Some(base_slot) = slot_for_place(&caller_shape, body, frame) else {
            self.mark_bad_at(
                context,
                point,
                FailureReason::new(Code::InvalidTransfer, "generator resume frame has no slot")
                    .with_check(Requirement::Transfer, CheckOutcome::Unsupported),
            );
            return Ok(());
        };
        // A boxed frame is resumed through the dereferenced payload place.
        // The place resolves to a prepared generator-frame child slot rather
        // than a local whose type is directly `GeneratorFrame`.
        let direct_frame = place_is_generator_frame(self.types, body, frame)
            || caller_shape.is_generator_frame_slot(base_slot);
        let option_variants = body
            .place(destination)
            .and_then(|place| body.local_type(place.base))
            .and_then(|ty| option_variants_for_type(self.types, self.definitions, *ty));
        let option_position = caller_shape.variant_position_for_slot(destination_slot);
        let payload = option_variants.and_then(|(some, _)| {
            caller_shape.field_child(destination_slot, FieldStep::VariantPayload(some, 0))
        });
        self.generator_sites
            .entry(generator)
            .or_default()
            .insert(GeneratorSite::Resume { context, point });

        // Resolve the unique frame target for every partition before mutating
        // any state. An ambiguous target is a structured unsupported feature.
        let mut resolutions: BTreeMap<PartitionKey, (SlotId, Option<SlotId>)> = BTreeMap::new();
        for (key, base) in input.iter() {
            let BaseState::Reachable { may, .. } = base else {
                continue;
            };
            let targets = reference_targets(may, base_slot);
            let resolution = match targets.len() {
                1 => {
                    let target = targets.into_iter().next().unwrap_or(base_slot);
                    (target, Some(base_slot))
                }
                0 if direct_frame => (base_slot, None),
                _ => {
                    return Err(AnalysisFailure::Unsupported(UnsupportedOp::new(
                        caller_body,
                        point,
                        UnsupportedFeature::Call,
                    )))
                }
            };
            resolutions.insert(key.clone(), resolution);
        }

        // The generator body is tabulated once per reached constructor entry.
        // Every resume observes the joined frame exits of those contexts; a
        // late suspension or completion refreshes this call point through the
        // registered generator site below.
        let body_contexts: Vec<ContextId> = self
            .generator_contexts
            .get(&generator)
            .map(|contexts| contexts.iter().copied().collect())
            .unwrap_or_default();
        let unique_constructor = body_contexts.len() == 1;
        // A generic generator body has one context per type-argument vector.
        // A resume site may only observe the instantiation named by its frame
        // type; aggregating every instantiation would let one yield's loans
        // and capabilities leak into another.
        let resume_type_arguments = caller_shape
            .resume_roles(point)
            .map(|roles| roles.type_arguments.clone())
            .unwrap_or_default();
        let mut suspensions: Vec<(FrameStateId, FrameSuspension)> = Vec::new();
        let mut completion: Option<AbstractState> = None;
        let mut generator_bad = false;
        let mut abort_blocks = BTreeSet::new();
        let mut generator_shape: Option<ContextShape> = None;
        // Shared and exclusive loans travel with their frame. Joining a
        // sibling's suspension could otherwise give a yielded element the
        // wrong caller target. Only narrow the set of constructors when
        // every incoming frame has identifiable lenders.
        let mut frame_targets = BTreeSet::new();
        let mut initial = true;
        if body_contexts.len() > 1 {
            for (key, &(slot, _)) in &resolutions {
                initial &= caller_shape.frame_value(slot).is_some_and(|schema| {
                    key.label_at(schema.position) == ObservationLabel::FrameState(schema.initial)
                });
                let targets = input
                    .get(key)
                    .and_then(BaseState::may)
                    .map(|may| reference_targets(may, slot))
                    .unwrap_or_default();
                if targets.is_empty() {
                    frame_targets.clear();
                    break;
                }
                frame_targets.extend(targets);
            }
        }
        let mut candidates = Vec::new();
        let mut unmatched = frame_targets.clone();
        for body_context in body_contexts {
            let Some(data) = self.contexts.get(body_context) else {
                continue;
            };
            if data.key().type_arguments != resume_type_arguments {
                continue;
            }
            generator_bad |= data.bad;
            abort_blocks.extend(&data.abort_blocks);
            let compatible = frame_targets.is_empty()
                || self.prepared.get(generator).is_none_or(|prepared| {
                    let targets = frame_argument_targets(prepared, &data.key().entry);
                    // A new frame still holds every argument. Sharing just
                    // one input does not make two constructors equivalent.
                    // A suspended frame may have released some arguments.
                    if initial && !targets.is_subset(&frame_targets) {
                        return false;
                    }
                    unmatched.retain(|target| !targets.contains(target));
                    targets.is_empty() || !targets.is_disjoint(&frame_targets)
                });
            candidates.push((body_context, data, compatible));
        }
        // Keep all exits if any lender was unaccounted for. Several entries
        // may use the same target, in which case their states are still joined.
        for (body_context, data, compatible) in candidates {
            if !compatible && unmatched.is_empty() {
                continue;
            }
            if generator_shape.is_none() {
                generator_shape = self
                    .context_shapes
                    .get(&body_context)
                    .map(|shape| (**shape).clone());
            }
            for (state, suspension) in &data.suspensions {
                suspensions.push((*state, suspension.clone()));
            }
            if let Some(completed) = data.generator_completed.as_ref() {
                completion = Some(match completion.take() {
                    Some(existing) => existing.join(completed),
                    None => completed.clone(),
                });
            }
        }
        if generator_bad {
            self.record_bad_at(context, point, None);
            return Ok(());
        }
        let Some(generator_shape) = generator_shape else {
            // No constructor context has been reached yet. The registered site
            // is refreshed as soon as one appears; do not fabricate exits.
            return Ok(());
        };
        // Different constructor contexts can reach the same frame state with
        // different entry capabilities. Join their suspension states instead
        // of letting the last context overwrite the earlier one. The static
        // yield site should agree; a disagreement is not a representable
        // suspension and is rejected conservatively.
        let mut suspensions_by_state: BTreeMap<FrameStateId, FrameSuspension> = BTreeMap::new();
        let mut suspension_conflict = false;
        for (state, suspension) in suspensions {
            match suspensions_by_state.get_mut(&state) {
                Some(previous) => {
                    previous.state = previous.state.join(&suspension.state);
                    previous.yielded_slot = match (previous.yielded_slot, suspension.yielded_slot) {
                        (Some(left), Some(right)) if left == right => Some(left),
                        (None, None) => None,
                        _ => {
                            suspension_conflict = true;
                            None
                        }
                    };
                }
                None => {
                    suspensions_by_state.insert(state, suspension);
                }
            }
        }
        if suspension_conflict {
            self.mark_bad_at(
                context,
                point,
                FailureReason::new(
                    Code::InvalidTransfer,
                    "the generator suspensions disagree on the yielded value",
                )
                .with_check(Requirement::Transfer, CheckOutcome::Unsupported),
            );
            return Ok(());
        }
        let generator_body = self.bodies.get(&generator);
        // The constructor's generic substitution can add fields and captures
        // that the caller's static frame schema does not contain.
        let (local_slots, local_storage) = callee_frame_role_sets(&generator_shape);

        let mut output = AbstractState::new();
        for (key, base) in input.iter() {
            let BaseState::Reachable { may, must } = base else {
                output.insert(key.clone(), base.clone());
                continue;
            };
            let Some((frame_slot, receiver)) = resolutions.get(key).copied() else {
                continue;
            };
            let frame_schema = caller_shape
                .frame_value(frame_slot)
                .or_else(|| caller_shape.frame_value_owner(frame_slot))
                .cloned();
            let frame_storage = caller_shape.frame_storage_roles(frame_slot).to_vec();
            // A callback may resume a frame without a local observation.
            // The generator still owns its saved holders and their storage.
            let (frame_child_slots, frame_child_storage) = match &frame_schema {
                Some(schema) => (
                    schema.child_slots.iter().copied().collect(),
                    schema.child_storage.iter().copied().collect(),
                ),
                None => self.inline_frame_roles(generator, frame_slot),
            };
            let mut frame_all_storage: BTreeSet<crate::ids::StorageRoleId> =
                frame_storage.iter().copied().collect();
            frame_all_storage.extend(frame_child_storage.iter().copied());
            let frame_allocations: BTreeSet<crate::ids::AllocationRoleId> = frame_all_storage
                .iter()
                .filter_map(|storage| caller_shape.storage_allocation(*storage))
                .collect();

            let completed_label = frame_schema.as_ref().is_some_and(|schema| {
                matches!(
                    key.label_at(schema.position),
                    ObservationLabel::FrameState(state) if state == schema.completed
                )
            });
            let completed =
                completed_label || must.contains(&MustFact::frame_completed(frame_slot));
            let mut frame_slot_set = frame_child_slots.clone();
            frame_slot_set.insert(frame_slot);
            let conflict = surviving_other_frame_loan(
                &caller_shape,
                may,
                must,
                frame_slot,
                receiver,
                internal,
                &frame_all_storage,
                &frame_slot_set,
            )
            .or_else(|| borrowed_frame_child(&caller_shape, may, must, &frame_slot_set))
            .or_else(|| {
                surviving_outward_child_loan(
                    may,
                    must,
                    frame_slot,
                    receiver,
                    internal,
                    &frame_allocations,
                    &frame_slot_set,
                )
            });
            if let Some(loan) = conflict {
                self.mark_bad_at(
                    context,
                    point,
                    FailureReason::new(Code::GeneratorBorrow, "cannot resume this generator while a yielded value still borrows its frame")
                        .with_check(Requirement::Generator, CheckOutcome::Unproven)
                        .with_loan(&caller_shape, &self.bodies[&caller_body], loan)
                        .with_note("finish using and drop the yielded value before calling `next` again"),
                );
                return Ok(());
            }

            let mut released_may = may.clone();
            let mut released_must = must.clone();
            // Each resume writes a fresh Option. A loop can reuse the
            // result slot after moving fields out of the previous payload.
            super::transfer::clear_field_tree(
                &caller_shape,
                &mut released_may,
                &mut released_must,
                destination_slot,
            );
            let component = super::boundary::receiver_component(
                base,
                &caller_shape,
                &BTreeSet::from([frame_slot]),
            );
            let mut writes = writable_targets(&caller_shape, [&component]);
            writes.remove(&frame_slot);
            // Resuming proves the frame storage is initialized. A boxed frame
            // was consumed into its handle at construction time, so its frame
            // slot has no separate `Full` fact even though the live payload is
            // present. Restoring presence here lets reads through a yielded
            // reference require a concrete initialized target, as they do for
            // an inline frame.
            released_must.remove(&MustFact::vacant(frame_slot));
            released_must.insert(MustFact::full(frame_slot));
            if caller_shape.is_field_slot(frame_slot) {
                released_must.remove(&MustFact::field_vacant(frame_slot));
                released_must.insert(MustFact::field_full(frame_slot));
            }
            if let Some(receiver) = receiver {
                // A boxed frame resumes directly through the handle's payload,
                // so the receiver slot holds the generator's persistent
                // internal self-loan rather than a temporary borrow loan.
                // Releasing it here would make every later resume of the same
                // frame look like an unresolvable receiver.
                let receiver_holds_internal = may.iter().any(|fact| {
                    matches!(
                        fact,
                        MayFact::HeldBy(loan, holder, _)
                            if *holder == receiver && *loan == internal
                    )
                });
                if receiver != frame_slot && !receiver_holds_internal {
                    release_loan_holder(
                        &caller_shape,
                        &mut released_may,
                        &mut released_must,
                        receiver,
                    );
                    super::transfer::consume_slot_facts(
                        &mut released_may,
                        &mut released_must,
                        receiver,
                    );
                    released_must.insert(MustFact::vacant(receiver));
                }
            }
            if let Some(schema) = &frame_schema {
                strip_frame_state_facts(
                    &caller_shape,
                    frame_slot,
                    schema,
                    &frame_child_slots,
                    &frame_all_storage,
                    &mut released_may,
                );
            }

            let transition = if completed {
                None
            } else {
                frame_schema.as_ref().and_then(|schema| {
                    let start = match key.label_at(schema.position) {
                        ObservationLabel::FrameState(state) => Some(state),
                        _ => None,
                    };
                    start.map(|state| match generator_body {
                        Some(body) => frame_transitions(body, schema, state),
                        None => FrameTransitions::default(),
                    })
                })
            };
            if !completed
                && transition
                    .as_ref()
                    .map_or(!abort_blocks.is_empty(), |active| {
                        !active.blocks.is_disjoint(&abort_blocks)
                    })
            {
                self.mark_may_abort(context, point.block);
            }

            let successor_ids: Vec<FrameStateId> = match &transition {
                Some(transitions) => transitions.successors.iter().copied().collect(),
                None if !completed => suspensions_by_state.keys().copied().collect(),
                _ => Vec::new(),
            };
            let completes = match &transition {
                Some(transitions) => transitions.completes,
                None if !completed => completion.is_some(),
                _ => false,
            };

            for successor in successor_ids {
                let site = frame_schema
                    .as_ref()
                    .and_then(|schema| {
                        schema
                            .yield_sequence
                            .iter()
                            .flatten()
                            .find_map(|(label, site)| (*label == successor).then_some(*site))
                    })
                    .unwrap_or(successor);
                let Some(suspension) = suspensions_by_state.get(&site) else {
                    continue;
                };
                let mut some_may = released_may.clone();
                let mut some_must = released_must.clone();
                // An array summary can also hold a sibling's grants. Only a
                // direct frame can retire all its old holders at this point.
                if unique_constructor
                    && caller_shape.frame_value(frame_slot).is_some()
                    && caller_shape.direct_locals().iter().any(|(&id, &slot)| {
                        slot == frame_slot
                            && matches!(
                                self.types.get(self.bodies[&caller_body].locals[id].ty),
                                Some(TypeKind::GeneratorFrame { .. })
                            )
                    })
                    && restored_frame_inputs(&some_may, frame_slot, &suspension.state)
                {
                    release_loan_holder(&caller_shape, &mut some_may, &mut some_must, frame_slot);
                }
                let mut frame_may = MaySet::new();
                frame_may.insert(MayFact::live_loan(internal));
                frame_may.insert(MayFact::held_by(internal, frame_slot));
                frame_may.extend(frame_state_may(
                    &suspension.state,
                    &generator_shape,
                    frame_slot,
                    suspension.yielded_slot,
                    internal,
                    &local_slots,
                    &local_storage,
                    frame_schema.as_ref(),
                ));
                if caller_shape.is_owned_array_slot(frame_slot)
                    || caller_shape.is_element_slot(frame_slot)
                {
                    // Retain only addresses that remain saved after yielding.
                    let saved: BTreeSet<_> = frame_may
                        .iter()
                        .filter_map(|fact| match fact {
                            MayFact::Parent(child, parent) if *parent == internal => Some(*child),
                            _ => None,
                        })
                        .collect();
                    for fact in &frame_may {
                        if let MayFact::NeedsAddress(loan, storage) = fact {
                            if saved.contains(loan) && local_storage.contains(storage) {
                                some_may.insert(MayFact::depends(
                                    frame_slot,
                                    crate::analysis::facts::DependencyTarget::Cell(*storage),
                                ));
                            }
                        }
                    }
                }
                if let Some(schema) = &frame_schema {
                    anchor_frame_addresses(&mut frame_may, schema, &caller_shape, frame_slot);
                }
                // Every frame value is a distinct constructor instance. The
                // body context table joins suspensions that reach the same
                // static frame state from different constructor entries, so a
                // sibling frame's external targets can leak into this frame's
                // projected state. Keep only external-target loans that match
                // the targets this frame value already carries.
                let mut sibling_only: BTreeSet<_> = may
                    .iter()
                    .filter_map(|fact| match fact {
                        MayFact::HeldBy(loan, holder, _)
                            if caller_shape.frame_value(*holder).is_some() =>
                        {
                            Some(*loan)
                        }
                        _ => None,
                    })
                    .collect();
                for loan in super::transfer::loans_held_by(may, frame_slot) {
                    sibling_only.remove(&loan);
                }
                let allowed_external_targets: BTreeSet<SlotId> = may
                    .iter()
                    .filter_map(|fact| match fact {
                        MayFact::Targets(loan, target)
                            if !sibling_only.contains(loan)
                                && *target != frame_slot
                                && !frame_child_slots.contains(target)
                                && !caller_shape.is_in_storage_subtree(*target, frame_slot) =>
                        {
                            Some(*target)
                        }
                        _ => None,
                    })
                    .collect();
                let external_loans: BTreeSet<crate::ids::LoanRoleId> = frame_may
                    .iter()
                    .filter_map(|fact| match fact {
                        MayFact::Targets(loan, target)
                            if *target != frame_slot
                                && !frame_child_slots.contains(target)
                                && !caller_shape.is_in_storage_subtree(*target, frame_slot) =>
                        {
                            Some(*loan)
                        }
                        _ => None,
                    })
                    .collect();
                for loan in external_loans {
                    if frame_may
                        .targets(loan)
                        .any(|target| !allowed_external_targets.contains(&target))
                    {
                        frame_may.retain(|fact| loan_fact_id(fact) != Some(loan));
                    }
                }
                some_may.extend(frame_may);
                let projection = self
                    .lenders
                    .project(
                        frame_slot,
                        suspension,
                        &generator_shape,
                        &local_slots,
                        payload,
                        yielded,
                    )
                    .unwrap_or_else(|| {
                        let payload_slots: BTreeMap<SlotId, SlotId> =
                            match (suspension.yielded_slot, payload) {
                                (Some(source), Some(destination)) => super::boundary::value_pairs(
                                    &generator_shape,
                                    source,
                                    &caller_shape,
                                    destination,
                                )
                                .into_iter()
                                .collect(),
                                _ => BTreeMap::new(),
                            };
                        yielded_dependency_facts(
                            suspension,
                            &generator_shape,
                            yielded,
                            destination_slot,
                            &payload_slots,
                            &allowed_external_targets,
                            &local_slots,
                        )
                    });
                some_may.extend(projection.may);
                if projection.pins_address && !caller_shape.is_box_slot(frame_slot) {
                    some_may.extend(
                        frame_storage
                            .iter()
                            .map(|&role| MayFact::needs_address(yielded, role)),
                    );
                }
                // A shared projection of an external shared input carries
                // its original loan without borrowing the resume receiver.
                if projection.needs_receiver {
                    some_may.insert(MayFact::live_loan(yielded));
                    some_may.insert(MayFact::parent(yielded, internal));
                    // Keep the frame instance identity on the yielded child so
                    // a later resume of a sibling frame from the same body does
                    // not mistake this child for its own.
                    some_may.insert(MayFact::depends(
                        frame_slot,
                        crate::analysis::facts::DependencyTarget::Loan(yielded),
                    ));
                    // Only a yielded item that actually reaches frame storage
                    // pins this frame instance. A reference into caller storage
                    // may stay live across a later resume.
                    if let Some(allocation) = projection.lender {
                        some_may.insert(MayFact::needs_lifetime(yielded, allocation));
                    } else if projection.pins_address {
                        for allocation in &frame_allocations {
                            some_may.insert(MayFact::needs_lifetime(yielded, *allocation));
                        }
                    }
                }
                retain_external_observations(
                    &caller_shape,
                    &writes,
                    &suspension.state,
                    &mut some_must,
                );
                strip_frame_must(
                    frame_slot,
                    &frame_child_slots,
                    &frame_child_storage,
                    &mut some_must,
                );
                some_must.extend(projection.must.iter());
                some_must.extend(
                    frame_state_must(&suspension.state, &local_slots, &local_storage).iter(),
                );
                if let Some(slot) = suspension.yielded_slot {
                    if let Some(payload) = payload {
                        super::transfer::move_yielded_value(
                            &generator_shape,
                            slot,
                            &caller_shape,
                            payload,
                            &mut some_may,
                            &mut some_must,
                        );
                    }
                    super::transfer::consume_slot_facts(&mut some_may, &mut some_must, slot);
                    some_must.insert(MustFact::vacant(slot));
                }
                some_must.remove(&MustFact::can_read(frame_slot));
                some_must.remove(&MustFact::can_write(frame_slot));
                install_option_destination(&caller_shape, &mut some_must, destination_slot, true);
                let some_key =
                    install_frame_state(&caller_shape, frame_slot, key.clone(), Some(successor));
                insert_option_tagged(
                    &mut output,
                    some_key,
                    BaseState::from_sets(some_may, some_must),
                    option_position,
                    option_variants.map(|variants| variants.0),
                );
            }

            if completed || (completes && completion.is_some()) {
                let mut none_may = released_may.clone();
                let mut none_must = released_must.clone();
                if !completed {
                    if let Some(completion_state) = completion.as_ref() {
                        retain_external_observations(
                            &caller_shape,
                            &writes,
                            completion_state,
                            &mut none_must,
                        );
                        none_may.extend(frame_state_may(
                            completion_state,
                            &generator_shape,
                            frame_slot,
                            None,
                            internal,
                            &local_slots,
                            &local_storage,
                            frame_schema.as_ref(),
                        ));
                        strip_frame_must(
                            frame_slot,
                            &frame_child_slots,
                            &frame_child_storage,
                            &mut none_must,
                        );
                        none_must.extend(
                            frame_state_must(completion_state, &local_slots, &local_storage).iter(),
                        );
                    }
                    release_frame_loans(
                        &caller_shape,
                        frame_slot,
                        frame_schema.as_ref(),
                        &local_slots,
                        &mut none_may,
                        &mut none_must,
                    );
                }
                none_must.insert(MustFact::can_read(frame_slot));
                none_must.insert(MustFact::can_write(frame_slot));
                none_must.insert(MustFact::frame_completed(frame_slot));
                install_option_destination(&caller_shape, &mut none_must, destination_slot, false);
                let none_key = install_frame_state(
                    &caller_shape,
                    frame_slot,
                    key.clone(),
                    frame_schema.as_ref().map(|schema| schema.completed),
                );
                insert_option_tagged(
                    &mut output,
                    none_key,
                    BaseState::from_sets(none_may, none_must),
                    option_position,
                    option_variants.map(|variants| variants.1),
                );
            }
        }

        if output.is_unreachable() {
            return Ok(());
        }
        self.join_node(context, ProgramPoint::new(continuation, 0), output)
    }

    #[allow(clippy::too_many_arguments)]
    fn process_intrinsic(
        &mut self,
        context: ContextId,
        caller_body: BodyId,
        point: ProgramPoint,
        input: AbstractState,
        intrinsic: crate::ids::IntrinsicId,
        type_args: &[crate::ids::TypeId],
        arguments: &[crate::mir::CallArgument],
        destination: crate::ids::PlaceId,
        continuation: BlockId,
    ) -> Result<(), AnalysisFailure> {
        let kind = self
            .definitions
            .intrinsic(intrinsic)
            .map(|definition| definition.intrinsic_kind);
        let input =
            self.container_intrinsic_input(context, caller_body, point, kind, arguments, input)?;
        let Some(call) = intrinsic_call_for_kind(kind) else {
            if self.deferred_intrinsic.is_none() {
                self.deferred_intrinsic = Some(UnsupportedOp::new(
                    caller_body,
                    point,
                    UnsupportedFeature::Call,
                ));
            }
            // Continue with a conservative unknown-effect successor so that
            // Bad roots in other contexts are not hidden behind this deferred
            // feature. The deferred result is still returned below when no
            // root is Bad.
            let edges = {
                let Some(shape) = self.context_shapes.get(&context) else {
                    return Err(self.internal(
                        "caller context has no prepared shape",
                        caller_body,
                        Some(point),
                    ));
                };
                let Some(body) = self.bodies.get(&caller_body) else {
                    return Err(self.internal(
                        "intrinsic caller body is missing",
                        caller_body,
                        Some(point),
                    ));
                };
                crate::analysis::transfer::transfer_deferred_intrinsic_call(
                    shape,
                    body,
                    &input,
                    arguments,
                    destination,
                    continuation,
                )
            };
            if edges.bad {
                self.mark_bad_at(
                    context,
                    point,
                    FailureReason::new(Code::SurvivingDependency, "cannot release a reference argument after this call while another borrow depends on it"),
                );
            }
            for (target, state) in edges.edges {
                self.join_node(context, ProgramPoint::new(target, 0), state)?;
            }
            return Ok(());
        };
        let mut edges = {
            let Some(shape) = self.context_shapes.get(&context) else {
                return Err(self.internal(
                    "caller context has no prepared shape",
                    caller_body,
                    Some(point),
                ));
            };
            let Some(body) = self.bodies.get(&caller_body) else {
                return Err(self.internal(
                    "intrinsic caller body is missing",
                    caller_body,
                    Some(point),
                ));
            };
            transfer_intrinsic_call(
                shape,
                body,
                point,
                &input,
                call,
                arguments,
                destination,
                continuation,
            )
        };
        if let Some(unsupported) = &edges.unsupported {
            return Err(AnalysisFailure::Unsupported(unsupported.clone()));
        }
        if edges.bad {
            self.mark_bad_at(
                context,
                point,
                edges.reason.unwrap_or_else(|| call.failure()),
            );
            if edges.may_abort {
                self.mark_may_abort(context, point.block);
            }
            return Ok(());
        }
        if let [ty] = type_args {
            self.shared_handoff(
                context,
                point,
                *ty,
                call,
                &input,
                arguments,
                destination,
                &mut edges,
            )?;
        }
        if edges.may_abort {
            self.mark_may_abort(context, point.block);
        }
        for (target, state) in edges.edges {
            self.join_node(context, ProgramPoint::new(target, 0), state)?;
        }
        Ok(())
    }

    /// Detect a returned group whose caller-side coverage still names a group
    /// that has already been released (dropped or consumed). The callee can only
    /// transport the roles handed to it by arguments; a caller group that was
    /// released before the call remains in the caller's coverage vocabulary and
    /// makes the returned recombined view incomplete.
    fn released_covered_group(
        shape: &ContextShape,
        state: &AbstractState,
        destination: crate::ids::SlotId,
        argument_slots: &[crate::ids::SlotId],
    ) -> bool {
        let carries_group = shape.group_role(destination).is_some()
            || shape
                .field_descendants(destination)
                .iter()
                .any(|slot| shape.group_role(*slot).is_some());
        if !carries_group {
            return false;
        }
        for (_, base) in state.iter() {
            let BaseState::Reachable { may, must } = base else {
                continue;
            };
            let covers: Vec<(crate::ids::DomainPortId, crate::analysis::facts::GroupMask)> = must
                .details()
                .iter()
                .filter_map(|fact| match fact {
                    MustFact::Covers(port, mask) => Some((*port, *mask)),
                    _ => None,
                })
                .collect();
            for (port, mask) in covers {
                for fact in must.details() {
                    let MustFact::BelongsTo(slot, candidate) = fact else {
                        continue;
                    };
                    if *candidate != port || *slot == destination || argument_slots.contains(slot) {
                        continue;
                    }
                    let Some(role) = shape.group_role(*slot) else {
                        continue;
                    };
                    if mask.contains(role.raw())
                        && !must.contains(&MustFact::Full(*slot))
                        && !must.contains(&MustFact::FieldFull(*slot))
                        && !super::transfer::slot_known_empty(may, *slot)
                    {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn process_apply_exit(&mut self, waiter_id: WaiterId) -> Result<(), AnalysisFailure> {
        let Some(waiter) = self.waiters.load(waiter_id) else {
            return Err(self.internal("work item names a missing waiter", None, None));
        };
        for result in self.apply_summary(&waiter, Some(waiter_id))? {
            self.join_node(
                waiter.caller,
                ProgramPoint::new(waiter.continuation, 0),
                result,
            )?;
        }
        self.check_limits(self.body_of(waiter.caller).unwrap(), waiter.call_point)
    }

    /// Keep each returned alternative separate until the caller has assigned
    /// its own tags, including the implementation of a returned closure.
    fn apply_summary(
        &mut self,
        waiter: &Waiter,
        waiter_id: Option<WaiterId>,
    ) -> Result<Vec<AbstractState>, AnalysisFailure> {
        let Some(caller_body_id) = self.body_of(waiter.caller) else {
            return Err(self.internal(
                "waiter names a missing caller context",
                None,
                Some(waiter.call_point),
            ));
        };
        let Some(callee_data) = self.contexts.get(waiter.callee) else {
            return Err(self.internal(
                "waiter names a missing callee context",
                caller_body_id,
                Some(waiter.call_point),
            ));
        };

        if callee_data.bad {
            self.record_bad_at(waiter.caller, waiter.call_point, None);
            return Ok(Vec::new());
        }
        if callee_data.may_abort {
            self.mark_may_abort(waiter.caller, waiter.call_point.block);
        }
        let callee_data = self.contexts.get(waiter.callee).unwrap();
        if self.contexts.get(waiter.caller).unwrap().bad || callee_data.exits.is_empty() {
            return Ok(Vec::new());
        }

        let Some(caller_shape) = self.context_shapes.get(&waiter.caller).cloned() else {
            return Err(self.internal(
                "caller context has no prepared shape",
                Some(caller_body_id),
                Some(waiter.call_point),
            ));
        };
        let callee = Callee {
            body: callee_data.key().body,
            shape: &self.context_shapes[&waiter.callee],
        };
        // Check the caller-side return contract for each result alternative.
        // Ordinary arguments always require a full caller target. On `Err`, a
        // target reached only by an explicit `vacant` argument may instead be
        // reported definitely vacant. Every other target still requires Full,
        // so an ordinary ancestor or independently shared target is never
        // weakened by a nested vacancy-permitting call.
        // A spawn has a callable slot but no suspended caller. Joiners use
        // the same child exits with a fresh result mapping and no receiver.
        let spawn = callee_data.key().owns_environment && waiter.callable_slot.is_some();
        let returned = spawn.then(|| {
            super::thread::returned_slots(
                callee.shape,
                &callee_data.key().entry,
                waiter.mapping.callee_return_slot,
            )
        });
        let mut translated;
        let exits = if let Some(names) = waiter_id.and_then(|id| self.caller_names.get(&id)) {
            translated = callee_data.exits.clone();
            for state in translated.values_mut() {
                names.apply(callee.shape, state);
            }
            &translated
        } else {
            &callee_data.exits
        };
        for (label, exit) in exits {
            if returned
                .as_ref()
                .is_some_and(|roots| super::thread::blocks_send(callee.shape, exit, roots))
            {
                self.mark_bad_at(
                    waiter.caller,
                    waiter.call_point,
                    FailureReason::new(Code::ThreadSafety, "the worker would return a thread-bound value. Returning ownership requires Send and returning shared access requires Sync")
                        .with_check(Requirement::ThreadSafety, CheckOutcome::Unproven),
                );
                return Ok(Vec::new());
            }
            if let Some(target) = missing_exit_target(exit, &waiter.mapping, &caller_shape, *label)
            {
                let parameter = waiter
                    .mapping
                    .argument_targets
                    .iter()
                    .zip(&waiter.mapping.parameter_pairs)
                    .find_map(|(targets, &(_, param))| targets.contains(&target).then_some(param));
                let reason = diagnostics::restoration_failure(
                    callee.shape,
                    &self.bodies[&callee_data.key().body],
                    parameter,
                    *label,
                );
                self.mark_bad_at(waiter.caller, waiter.call_point, reason);
                self.check_limits(caller_body_id, waiter.call_point)?;
                return Ok(Vec::new());
            }
        }
        // A spawn checks every returned package, including in a diverging
        // caller, but transfers no result to the caller until a join.
        if spawn {
            return Ok(Vec::new());
        }
        let mut outcomes = Vec::new();
        let callable_slot = waiter.callable_slot;
        let roots = std::iter::once((
            waiter.mapping.callee_return_slot,
            waiter.mapping.caller_destination_slot,
        ))
        .chain(callee.shape.env_parameter().zip(callable_slot))
        .chain(
            waiter
                .mapping
                .borrowed_frames(&caller_shape)
                .map(|slot| (slot, slot)),
        );
        let mut observations =
            super::boundary::observation_pairs(callee.shape, &caller_shape, roots);
        let writes = writable_targets(
            callee.shape,
            callee_data.key().entry.iter().map(|(_, base)| base),
        );
        let mut consumed_positions: Vec<_> = caller_shape
            .variant_observations()
            .iter()
            .filter(|o| waiter.mapping.consumed_argument_slots.contains(&o.slot))
            .map(|o| o.position)
            .collect();
        // An exclusive call can replace the entire referent. Forget the old
        // tag even if no callee observation is available for the new value.
        for slot in waiter
            .mapping
            .borrowed_tags(&caller_shape, &callee_data.key().entry, true)
        {
            let to = caller_shape.variant_position_for_slot(slot).unwrap();
            consumed_positions.push(to);
            if !waiter.mapping.callee_local_roles.contains(&slot) {
                if let Some(from) = callee.shape.variant_position_for_slot(slot) {
                    observations.push((from, to));
                }
            }
        }
        for (&label, exit) in exits {
            // The callee exit is joined into one boundary component, but it is
            // installed under each caller partition rather than collapsed to
            // the caller's entry key. In particular a suspended generator
            // frame must keep its `FrameState` label (and every other carrier
            // label) across an ordinary call so the next movement, resume, or
            // exit decision sees the real suspension state.
            for (caller_key, caller_base) in waiter.suspended_caller.iter() {
                let mut caller_key = caller_key.clone();
                if caller_base.is_unreachable() {
                    continue;
                }
                // Consumed argument temporaries have no observable tag on
                // return. Retaining their old tags multiplies partitions on
                // each loop iteration. Keep live carriers and frame states.
                for &position in &consumed_positions {
                    caller_key.clear_tag(position);
                }
                let translated = translate_partitions(exit, &caller_key, &observations);
                for (key, base) in translated.iter() {
                    let rekeyed_exit = AbstractState::single(key.clone(), base.clone());
                    let mut suspended = caller_base.clone();
                    if let BaseState::Reachable { must, .. } = &mut suspended {
                        retain_external_observations(&caller_shape, &writes, &rekeyed_exit, must);
                    }
                    let caller_suspended = AbstractState::single(key.clone(), suspended);
                    let result = apply_return(
                        &rekeyed_exit,
                        callee,
                        &waiter.mapping,
                        &caller_suspended,
                        &caller_shape,
                        callable_slot,
                        label,
                    );
                    // Preserve the result alternative on the caller's own
                    // destination carrier. The following `SwitchTag` (for example
                    // from `?`) then keeps the `Ok` and `Err` states separate
                    // instead of joining away the initialization guarantee.
                    let result = install_result_label(
                        result,
                        callee.shape.result_exit(),
                        &caller_shape,
                        waiter.mapping.caller_destination_slot,
                        label,
                    );
                    if Self::released_covered_group(
                        &caller_shape,
                        &result,
                        waiter.mapping.caller_destination_slot,
                        &waiter.mapping.argument_slots,
                    ) {
                        self.mark_bad_at(
                            waiter.caller,
                            waiter.call_point,
                            FailureReason::new(
                                Code::InvalidRowView,
                                "callee returned a group while a covered caller group was released",
                            )
                            .with_check(
                                crate::diagnostic::Requirement::RowsRetained,
                                crate::diagnostic::CheckOutcome::Unproven,
                            ),
                        );
                        self.check_limits(caller_body_id, waiter.call_point)?;
                        return Ok(Vec::new());
                    }
                    outcomes.push(result);
                }
            }
        }
        Ok(outcomes)
    }

    /// Recompute function labels after each transfer, so a move, replacement
    /// or drop cannot leave the previous choice on the holder.
    fn partition_callables(
        &self,
        context: ContextId,
        point: ProgramPoint,
        state: AbstractState,
    ) -> Result<AbstractState, AnalysisFailure> {
        let shape = &self.context_shapes[&context];
        if shape.callable_locals.is_empty() {
            return Ok(state);
        }
        let mut result = AbstractState::new();
        let mut pending: Vec<_> = state.into_entries().into_iter().collect();
        while let Some((key, mut base)) = pending.pop() {
            let mut labels = key.labels().to_vec();
            labels.resize(shape.variant_position_count(), ObservationLabel::Inactive);
            for &slot in shape.callable_locals.keys() {
                let first = MayFact::implementation(slot, ImplementationId::from_u32(0));
                let last = MayFact::implementation(slot, ImplementationId::from_u32(u32::MAX));
                let Some(may) = base.may() else { continue };
                let candidates = may.range(first..=last).filter_map(|&fact| match fact {
                    MayFact::Implementation(_, id) => {
                        self.implementations.get(&id).map(|(body, _)| (fact, *body))
                    }
                    _ => None,
                });
                let Some((_, body)) = candidates.clone().next() else {
                    labels.push(ObservationLabel::Inactive);
                    continue;
                };
                if candidates.clone().any(|(_, other)| other != body) {
                    // A move from a dynamic index can bring several candidates
                    // into a single local. Split only that holder. The source
                    // family and all generic bindings for each body survive.
                    let mut alternative = base.clone();
                    let candidates: Vec<_> = candidates.collect();
                    for (fact, candidate) in candidates {
                        if candidate == body {
                            alternative.remove_may(fact);
                        } else {
                            base.remove_may(fact);
                        }
                    }
                    pending.push((key.clone(), alternative));
                }
                labels.push(ObservationLabel::Closure(body));
            }
            let mut next = PartitionKey::positional(labels);
            next.guards = key.guards;
            result.insert_join(next, base);
            self.limits
                .check_partition_entries(result.entry_count(), self.body_of(context), Some(point))
                .map_err(AnalysisFailure::Incomplete)?;
        }
        Ok(result)
    }

    fn join_node(
        &mut self,
        context: ContextId,
        point: ProgramPoint,
        incoming: AbstractState,
    ) -> Result<(), AnalysisFailure> {
        if incoming.is_unreachable() {
            return Ok(());
        }
        let incoming = incoming.enter_block(point, &self.context_shapes[&context].proofs().paths);
        let incoming = self.partition_callables(context, point, incoming)?;
        let body = self.body_of(context);
        let Some(data) = self.contexts.get_mut(context) else {
            return Err(self.internal("join names a missing context", body, Some(point)));
        };
        let old_facts = data.nodes.fact_count();
        let old_entries = data.nodes.entries_at(point);
        let changed = data
            .nodes
            .join_at(point, incoming, self.limits.max_partition_entries);
        self.usage.replace_entries(
            old_entries,
            data.nodes.entries_at(point).expect("joined point"),
        );
        self.usage.facts = self.usage.facts - old_facts + data.nodes.fact_count();
        if changed {
            self.enqueue(WorkItem::Visit { context, point });
        }
        Ok(())
    }

    fn add_exit(
        &mut self,
        context: ContextId,
        label: ExitLabel,
        state: AbstractState,
    ) -> Result<(), AnalysisFailure> {
        // Each returning path has checked its obligations. Branch outcomes
        // are private to this invocation. Callers resume their own history.
        let state = state.forget_guards();
        let body = self.body_of(context);
        let changed = {
            let Some(data) = self.contexts.get_mut(context) else {
                return Err(self.internal("return names a missing context", body, None));
            };
            match data.exits.get(&label) {
                Some(previous) => {
                    let joined = previous.join(&state);
                    let changed = !joined.leq(previous);
                    self.usage
                        .replace(Some(StateUsage::size(previous)), &joined);
                    data.exits.insert(label, joined);
                    changed
                }
                None => {
                    self.usage.replace(None, &state);
                    data.exits.insert(label, state);
                    true
                }
            }
        };
        if changed {
            self.notify_waiters(context);
        }
        Ok(())
    }

    fn add_suspension(
        &mut self,
        context: ContextId,
        state: FrameStateId,
        suspension: FrameSuspension,
    ) -> Result<(), AnalysisFailure> {
        let body = self.body_of(context);
        let changed = {
            let Some(data) = self.contexts.get_mut(context) else {
                return Err(self.internal("suspension names a missing context", body, None));
            };
            match data.suspensions.get_mut(&state) {
                Some(previous) => {
                    let joined = previous.state.join(&suspension.state);
                    let changed = !joined.leq(&previous.state)
                        || (previous.yielded_slot.is_none() && suspension.yielded_slot.is_some());
                    self.usage
                        .replace(Some(StateUsage::size(&previous.state)), &joined);
                    previous.state = joined;
                    if previous.yielded_slot.is_none() {
                        previous.yielded_slot = suspension.yielded_slot;
                    }
                    changed
                }
                None => {
                    self.usage.replace(None, &suspension.state);
                    data.suspensions.insert(state, suspension);
                    true
                }
            }
        };
        if changed {
            self.refresh_generator_sites(context);
            self.notify_waiters(context);
        }
        Ok(())
    }

    fn add_generator_completion(
        &mut self,
        context: ContextId,
        completed: AbstractState,
    ) -> Result<(), AnalysisFailure> {
        let body = self.body_of(context);
        let changed = {
            let Some(data) = self.contexts.get_mut(context) else {
                return Err(self.internal(
                    "generator completion names a missing context",
                    body,
                    None,
                ));
            };
            match data.generator_completed.as_ref() {
                Some(previous) => {
                    let joined = previous.join(&completed);
                    let changed = !joined.leq(previous);
                    self.usage
                        .replace(Some(StateUsage::size(previous)), &joined);
                    data.generator_completed = Some(joined);
                    changed
                }
                None => {
                    self.usage.replace(None, &completed);
                    data.generator_completed = Some(completed);
                    true
                }
            }
        };
        if changed {
            self.refresh_generator_sites(context);
            self.notify_waiters(context);
        }
        Ok(())
    }

    fn refresh_generator_sites(&mut self, context: ContextId) {
        let Some(body) = self.body_of(context) else {
            return;
        };
        let sites = self.generator_sites.get(&body).cloned().unwrap_or_default();
        for site in sites {
            let (context, point) = match site {
                GeneratorSite::Constructor { context, point }
                | GeneratorSite::Resume { context, point } => (context, point),
            };
            self.enqueue(WorkItem::Visit { context, point });
        }
    }

    fn mark_bad_at(&mut self, context: ContextId, point: ProgramPoint, mut reason: FailureReason) {
        if let Some(loan) = reason.imported_loan.take() {
            // Loan roles are program-wide, but program points are body-local.
            reason.origin = self
                .prepared
                .iter()
                .map(|(_, layout)| layout)
                .chain(self.activations.values().flatten())
                .find_map(|layout| {
                    diagnostics::loan_origin(&layout.shape, self.bodies.get(&layout.body)?, loan)
                });
        }
        self.record_bad_at(context, point, Some(reason));
    }

    fn record_bad_at(
        &mut self,
        context: ContextId,
        point: ProgramPoint,
        reason: Option<FailureReason>,
    ) {
        let first = self
            .contexts
            .get_mut(context)
            .map(|data| data.record_bad(point, reason))
            .unwrap_or(false);
        if first {
            self.notify_waiters(context);
            self.refresh_generator_sites(context);
        }
    }

    fn mark_may_abort(&mut self, context: ContextId, block: BlockId) {
        let Some(data) = self.contexts.get_mut(context) else {
            return;
        };
        let first = !data.may_abort;
        data.may_abort = true;
        let new_block = data.abort_blocks.insert(block);
        if first {
            self.notify_waiters(context);
        }
        if new_block {
            self.refresh_generator_sites(context);
        }
    }

    fn notify_waiters(&mut self, context: ContextId) {
        let sites: Vec<_> = self
            .destructor_sites
            .get(&context)
            .into_iter()
            .chain(self.completion_sites.get(&context))
            .flatten()
            .copied()
            .collect();
        for (caller, point) in sites {
            self.enqueue(WorkItem::Visit {
                context: caller,
                point,
            });
        }
        let waiters: Vec<WaiterId> = self
            .contexts
            .get(context)
            .map(|data| data.waiters.iter().copied().collect())
            .unwrap_or_default();
        for waiter in waiters {
            self.enqueue(WorkItem::ApplyExit { waiter });
        }
    }

    fn enqueue(&mut self, item: WorkItem) {
        // Prefer the newest callee, then reverse postorder within a body.
        // Forward predecessors can contribute to a join before we analyze
        // the continuation. In particular multiple return paths need not
        // repeatedly specialize the entire downstream call graph.
        let (context, point) = match item {
            WorkItem::Visit { context, point } => (context, point),
            WorkItem::ApplyExit { waiter } => self.waiters.site(waiter),
        };
        let body = self.body_of(context).expect("registered context");
        let order = self
            .block_order
            .entry(body)
            .or_insert_with(|| reverse_postorder(&self.bodies[&body]));
        let rank = order.get(&point.block).copied().unwrap_or(usize::MAX);
        self.worklist.insert((Reverse(context), rank, item));
    }

    fn drain_worklist(&mut self) -> Result<(), AnalysisFailure> {
        loop {
            while let Some((_, _, item)) = self.worklist.pop_first() {
                self.processed_items = self.processed_items.saturating_add(1);
                match item {
                    WorkItem::Visit { context, point } => self.process_visit(context, point)?,
                    WorkItem::ApplyExit { waiter } => self.process_apply_exit(waiter)?,
                }
            }
            // A missing candidate withholds a continuing edge. Settle it at
            // convergence, before classifying a silent context as divergent
            // or publishing its summary. Reporting a failure can wake callers.
            if self.pending_targets.is_empty() {
                return Ok(());
            }
            for ((context, point), reason) in std::mem::take(&mut self.pending_targets) {
                self.mark_bad_at(context, point, reason);
            }
        }
    }

    fn check_limits(&self, body: BodyId, point: ProgramPoint) -> Result<(), AnalysisFailure> {
        let body = Some(body);
        let point = Some(point);
        self.limits
            .check_contexts(self.contexts.len(), body, point)
            .map_err(AnalysisFailure::Incomplete)?;
        self.limits
            .check_waiters(self.waiters.len(), body, point)
            .map_err(AnalysisFailure::Incomplete)?;
        self.limits
            .check_facts(self.usage.facts, body, point)
            .map_err(AnalysisFailure::Incomplete)?;
        let maximum = self
            .usage
            .partitions
            .last_key_value()
            .map_or(0, |(entries, _)| *entries);
        self.limits
            .check_partition_entries(maximum, body, point)
            .map_err(AnalysisFailure::Incomplete)?;
        let processed = usize::try_from(self.processed_items).unwrap_or(usize::MAX);
        let work_items = processed.saturating_add(self.worklist.len());
        self.limits
            .check_work_items(work_items, body, point)
            .map_err(AnalysisFailure::Incomplete)?;
        Ok(())
    }

    fn internal(
        &self,
        message: impl Into<String>,
        body: impl Into<Option<BodyId>>,
        point: Option<ProgramPoint>,
    ) -> AnalysisFailure {
        AnalysisFailure::Internal(AnalysisError::new(message, body.into(), point))
    }
}

#[derive(Default)]
struct YieldProjection {
    may: MaySet,
    must: MustSet,
    needs_receiver: bool,
    pins_address: bool,
    lender: Option<crate::ids::AllocationRoleId>,
}

/// Keep the original target of every loan in the yielded value. A shared
/// reference can survive re-entry only when its entire grant chain is shared
/// and its storage belongs to a caller input or the literal pool. A target
/// outside this body's locals can still belong to a nested generator.
///
/// Each holder travels to the matching payload slot in the caller. Keeping
/// all yielded loans on the Option root loses the field split when a later
/// unwrap moves a compound payload out of the variant.
fn yielded_dependency_facts(
    suspension: &FrameSuspension,
    shape: &ContextShape,
    yielded: crate::ids::LoanRoleId,
    destination: SlotId,
    payload_slots: &BTreeMap<SlotId, SlotId>,
    external: &BTreeSet<SlotId>,
    local_slots: &BTreeSet<SlotId>,
) -> YieldProjection {
    let mut output = YieldProjection::default();
    let holders = value_slots(shape, suspension.yielded_slot);
    let payload_root = suspension
        .yielded_slot
        .and_then(|slot| payload_slots.get(&slot).copied())
        .unwrap_or(destination);
    for may in suspension.state.iter().filter_map(|(_, base)| base.may()) {
        let mut loans = BTreeMap::<_, BTreeSet<_>>::new();
        for &fact in may {
            let MayFact::HeldBy(loan, holder, _) = fact else {
                continue;
            };
            if !holders.contains(&holder) {
                continue;
            }
            output.may.insert(MayFact::live_loan(loan));
            // The callable needs its actual capture at dispatch. Keep that
            // holder until move_yielded_value maps it to the caller.
            let destination = if shape.is_env_field(holder) {
                output.may.insert(fact);
                holder
            } else {
                let destination = payload_slots.get(&holder).copied().unwrap_or(payload_root);
                output.may.insert(MayFact::held_by(loan, destination));
                destination
            };
            loans.entry(loan).or_default().insert(destination);
        }
        if loans.is_empty() {
            continue;
        }
        let mut external_targets = BTreeSet::new();
        let mut dependent = BTreeSet::new();
        for fact in may {
            let Some(loan) = loan_fact_id(fact) else {
                continue;
            };
            if let MayFact::Targets(_, target) = *fact {
                if shape.is_literal_target(target)
                    || external.contains(&target)
                    || external
                        .iter()
                        .any(|&root| shape.is_in_storage_subtree(target, root))
                {
                    external_targets.insert(loan);
                } else {
                    dependent.insert(loan);
                }
                if loans.contains_key(&loan) && local_slots.contains(&target) {
                    dependent.insert(loan);
                    // A dynamic index or slice can use the array's own slot
                    // instead of a prepared element slot. Only a selection
                    // into its backing allocation survives an inline move.
                    let payload = shape.in_owned_array_payload(target)
                        || shape.selects_array_payload(loan, target);
                    output.pins_address |= !payload;
                }
            }
            if loans.contains_key(&loan) && !matches!(fact, MayFact::HeldBy(..)) {
                output.may.insert(*fact);
            }
        }
        // Keep the resume marker with each dependent field. Unwrapping
        // or destructuring the item can release its other fields first.
        for (loan, destinations) in loans {
            let mut grants = BTreeSet::from([loan]);
            super::transfer::include_parent_loans(may, &mut grants);
            if grants.iter().any(|&grant| {
                !external_targets.contains(&grant)
                    || dependent.contains(&grant)
                    || shape.loan_mode(grant) != Some(crate::types::RefMode::Shared)
                    || may.contains(&MayFact::SuspendsExclusive(grant))
            }) {
                output.needs_receiver = true;
                for destination in destinations {
                    output.may.insert(MayFact::held_by(yielded, destination));
                }
            }
        }
    }
    project_forwarded_referents(&mut output, suspension, shape, local_slots);
    output
}

/// An adapter can forward references into another generator. Follow
/// reference fields as well as structural fields. Preserve guarantees
/// common to every suspension path. The loan controls access.
fn project_forwarded_referents(
    output: &mut YieldProjection,
    suspension: &FrameSuspension,
    shape: &ContextShape,
    local_slots: &BTreeSet<SlotId>,
) {
    let forwarded = output.may.iter().filter_map(|fact| match *fact {
        MayFact::Targets(_, target)
            if !local_slots.contains(&target) && shape.is_frame_local(target) =>
        {
            Some(target)
        }
        _ => None,
    });
    let mut pending = value_slots(shape, forwarded);
    let mut visited = BTreeSet::new();
    while let Some(slot) = pending.pop_first() {
        if !visited.insert(slot) {
            continue;
        }
        if shape.slot_convention(slot) == Some(super::shape::OwnershipConvention::Reference) {
            for may in suspension.state.iter().filter_map(|(_, base)| base.may()) {
                let loans = super::transfer::loans_held_by(may, slot);
                for fact in may {
                    let Some(loan) = loan_fact_id(fact) else {
                        continue;
                    };
                    if !loans.contains(&loan)
                        || matches!(fact, MayFact::HeldBy(_, other, _) if *other != slot)
                    {
                        continue;
                    }
                    if let MayFact::Targets(_, inner) = *fact {
                        if shape.is_frame_local(inner) && !local_slots.contains(&inner) {
                            pending.extend(shape.value_slots(inner));
                        }
                    }
                    output.may.insert(*fact);
                }
            }
        }
        let storage = shape
            .footprint(slot)
            .iter()
            .copied()
            .map(MustFact::valid_storage);
        let value = [
            MustFact::full(slot),
            MustFact::field_full(slot),
            MustFact::owns(slot),
        ];
        output
            .must
            .extend(value.into_iter().chain(storage).filter(|fact| {
                suspension
                    .state
                    .iter()
                    .all(|(_, base)| base.must().is_some_and(|m| m.contains(fact)))
            }));
    }
}

/// Every static suspension state and the completed state of a generator body.
///
/// The initial state is `0` and each `Suspend` terminator names its yield
/// state. Lowering allocates the single completed state lazily, so an early
/// `return` can place it before a yield written later in the source. The
/// completed state is therefore the first positive state not named by a
/// `Suspend`, not simply one past the largest yield.
fn generator_frame_states(body: &TypedBody) -> (Vec<FrameStateId>, FrameStateId) {
    let mut yields: Vec<FrameStateId> = body
        .iter_blocks()
        .filter_map(|(_, block)| match &block.terminator.kind {
            TerminatorKind::Suspend { state, .. } => Some(*state),
            _ => None,
        })
        .collect();
    yields.sort_unstable();
    yields.dedup();
    let mut raw = 1_u32;
    while yields
        .binary_search_by_key(&u64::from(raw), |state| state.raw_u64())
        .is_ok()
    {
        let Some(next) = raw.checked_add(1) else {
            break;
        };
        raw = next;
    }
    (yields, FrameStateId::from_u32(raw))
}

#[derive(Clone, Debug, Default)]
struct FrameTransitions {
    blocks: BTreeSet<BlockId>,
    successors: BTreeSet<FrameStateId>,
    completes: bool,
}

fn frame_transitions(
    body: &TypedBody,
    schema: &FrameValueSchema,
    state: FrameStateId,
) -> FrameTransitions {
    let Some(sequence) = &schema.yield_sequence else {
        return generator_transitions(body, state);
    };
    let (offset, site) = if state == schema.initial {
        (0, state)
    } else if let Some(index) = sequence.iter().position(|(label, _)| *label == state) {
        (index + 1, sequence[index].1)
    } else {
        return generator_transitions(body, state);
    };
    let mut result = generator_transitions(body, site);
    result.successors = sequence
        .get(offset)
        .map(|(label, _)| *label)
        .into_iter()
        .collect();
    result.completes = offset == sequence.len();
    result
}

/// The static frame-state transitions reachable from one resume point.
///
/// Traversal stops at each suspension; its continuation belongs to the next
/// resume transition, not this one.
fn generator_transitions(body: &TypedBody, start: FrameStateId) -> FrameTransitions {
    let start_block = if start == FrameStateId::from_u32(0) {
        Some(body.entry)
    } else {
        body.iter_blocks()
            .find_map(|(_, block)| match &block.terminator.kind {
                TerminatorKind::Suspend {
                    state,
                    continuation,
                    ..
                } if *state == start => Some(*continuation),
                _ => None,
            })
    };
    let Some(start_block) = start_block else {
        return FrameTransitions::default();
    };
    let mut result = FrameTransitions::default();
    let mut stack = vec![start_block];
    while let Some(block_id) = stack.pop() {
        if !result.blocks.insert(block_id) {
            continue;
        }
        let Some(block) = body.block(block_id) else {
            continue;
        };
        match &block.terminator.kind {
            TerminatorKind::Goto(target) => stack.push(*target),
            TerminatorKind::Branch {
                then_block,
                else_block,
                ..
            } => {
                stack.push(*then_block);
                stack.push(*else_block);
            }
            TerminatorKind::SwitchTag { targets, .. } => {
                stack.extend(targets.iter().map(|(_, target)| *target));
            }
            TerminatorKind::Call { continuation, .. } => stack.push(*continuation),
            TerminatorKind::Suspend { state, .. } => {
                result.successors.insert(*state);
            }
            TerminatorKind::Return | TerminatorKind::CompleteGenerator => {
                result.completes = true;
            }
            TerminatorKind::Abort | TerminatorKind::Unreachable => {}
        }
    }
    result
}

fn install_frame_state(
    shape: &ContextShape,
    slot: SlotId,
    key: PartitionKey,
    state: Option<FrameStateId>,
) -> PartitionKey {
    let key = shape.canonical_partition_key(&key);
    let Some(position) = shape
        .frame_state_position(slot)
        .or_else(|| shape.frame_value_owner(slot).map(|schema| schema.position))
    else {
        return key;
    };
    let label = state
        .map(ObservationLabel::FrameState)
        .unwrap_or(ObservationLabel::Inactive);
    key.with_label_at(position, label)
}

/// Project one body suspension or completion state onto the caller frame.
///
/// Internal self-borrows keep their body-local identities. References to
/// external targets are held by the particular frame value in the caller.
/// The per-resume caller loan represents the yielded payload's child loans,
/// which are not duplicated into the persistent frame state.
#[allow(clippy::too_many_arguments)]
fn frame_state_may(
    state: &AbstractState,
    generator_shape: &ContextShape,
    frame_slot: SlotId,
    yielded_slot: Option<SlotId>,
    internal: crate::ids::LoanRoleId,
    local_slots: &BTreeSet<SlotId>,
    local_storage: &BTreeSet<crate::ids::StorageRoleId>,
    frame_schema: Option<&FrameValueSchema>,
) -> MaySet {
    let yielded_slots = value_slots(generator_shape, yielded_slot);
    let mut yielded_loans = BTreeSet::new();
    for (_, base) in state.iter() {
        let Some(may) = base.may() else {
            continue;
        };
        for fact in may {
            if let MayFact::HeldBy(loan, holder, _) = fact {
                if yielded_slots.contains(holder) {
                    yielded_loans.insert(*loan);
                }
            }
        }
    }

    let frame_slots = frame_schema.map(|schema| schema.child_slots.iter().copied().collect());
    let frame_storage = frame_schema.map(|schema| schema.child_storage.iter().copied().collect());
    let slots = frame_slots.as_ref().unwrap_or(local_slots);
    let storage = frame_storage.as_ref().unwrap_or(local_storage);

    let mut output = MaySet::new();
    for (_, base) in state.iter() {
        let Some(may) = base.may() else {
            continue;
        };
        for fact in may {
            if let Some(loan) = loan_fact_id(fact) {
                if yielded_loans.contains(&loan) {
                    continue;
                }
            }
            // A sibling resume replaces the body-local facts. Keep the
            // callback's identity with the frame that will drop its captures.
            if let MayFact::Implementation(slot, id) = *fact {
                if generator_shape.callable_locals.contains_key(&slot)
                    && !yielded_slots.contains(&slot)
                {
                    output.insert(MayFact::depends(
                        frame_slot,
                        DependencyTarget::FrameCallback(slot, id),
                    ));
                    continue;
                }
            }
            output.insert(*fact);
        }
    }

    for (_, base) in state.iter() {
        let Some(may) = base.may() else {
            continue;
        };
        for fact in may {
            let MayFact::HeldBy(loan, holder, summary) = fact else {
                continue;
            };
            if *loan == internal
                || yielded_loans.contains(loan)
                || yielded_slots.contains(holder)
                || !local_slots.contains(holder)
            {
                continue;
            }
            let mut external_target = false;
            let mut depends_on_frame = false;
            for candidate in may {
                match candidate {
                    MayFact::Targets(l, target) if l == loan => {
                        let local = slots.contains(target);
                        depends_on_frame |= local;
                        external_target |= !local;
                    }
                    MayFact::NeedsAddress(l, role) if l == loan => {
                        depends_on_frame |= storage.contains(role);
                    }
                    _ => {}
                }
            }
            if depends_on_frame {
                output.insert(MayFact::parent(*loan, internal));
            }
            // A reborrow can point outside the frame while depending on an
            // inline reference cell. Preserve both facts in that case.
            if external_target {
                // Body-local roles are shared by all instances of this generator.
                // Retain an external loan on its owning frame in the caller so
                // moves (including into an adapter frame) and cleanup follow
                // that instance, without releasing a sibling frame's loan.
                output.remove(fact);
                output.insert(MayFact::HeldBy(*loan, frame_slot, *summary));
                // A view's coordinates belong to the same holder. Leaving
                // the old local here connects a sibling constructor to it.
                for &view in may {
                    if let MayFact::ViewOffset(l, slot, scope, offset) = view {
                        if l == *loan && slot == *holder {
                            output.remove(&view);
                            output.insert(MayFact::ViewOffset(l, frame_slot, scope, offset));
                        }
                    }
                }
            }
        }
    }
    output
}

/// The body reuses its local slots on every resume. Keep the saved borrow
/// on its frame instance, even if a sibling later clears those local slots.
/// The address constrains inline moves. The dependency follows handles
/// across moves and still constrains relocation of a boxed payload.
fn anchor_frame_addresses(
    may: &mut MaySet,
    schema: &FrameValueSchema,
    shape: &ContextShape,
    frame: SlotId,
) {
    let saved: BTreeSet<_> = may
        .iter()
        .filter_map(|fact| match fact {
            MayFact::Targets(loan, slot)
                if schema.child_slots.contains(slot)
                    && may.contains(&MayFact::parent(*loan, schema.internal)) =>
            {
                Some(*loan)
            }
            _ => None,
        })
        .collect();
    if saved.is_empty() {
        return;
    }
    for &loan in &saved {
        may.insert(MayFact::depends(
            frame,
            crate::analysis::facts::DependencyTarget::SavedBorrow(loan),
        ));
    }
    // A closure capture is remapped on return from the call, so its body
    // cells must keep their original storage roles.
    let storage = shape.frame_storage_roles(frame);
    if shape.is_env_field(frame) || storage.is_empty() {
        return;
    }
    may.retain(|fact| {
        !matches!(fact, MayFact::NeedsAddress(loan, role)
        if saved.contains(loan) && schema.child_storage.contains(role))
    });
    for &role in storage {
        may.insert(MayFact::needs_address(schema.internal, role));
        for &loan in &saved {
            may.insert(MayFact::needs_address(loan, role));
        }
    }
}

/// Calls and resumes can also write through references stored in the
/// environment or an argument record. Collect the granted storage roots.
fn writable_targets<'a>(
    shape: &ContextShape,
    entries: impl IntoIterator<Item = &'a BaseState>,
) -> BTreeSet<SlotId> {
    let mut writes = BTreeSet::new();
    for base in entries {
        for fact in base.may().into_iter().flatten() {
            if let MayFact::Targets(loan, target) = *fact {
                if shape.loan_mode(loan) == Some(crate::types::RefMode::Shared) {
                    continue;
                }
                writes.insert(target);
            }
        }
    }
    writes
}

/// A previous payload, Boolean or length can rule out a reachable branch.
/// Retain such evidence on a borrowed target only if every outcome of this
/// call still establishes it, even if the grant itself ends on return.
fn retain_external_observations(
    shape: &ContextShape,
    writes: &BTreeSet<SlotId>,
    outcome: &AbstractState,
    must: &mut MustSet,
) {
    if writes.is_empty() {
        return;
    }
    must.retain(|fact| {
        let slot = match *fact {
            MustFact::InactivePayload(s) => shape.summary_owner(s).unwrap_or(s),
            MustFact::BoolValue(s, _)
            | MustFact::EmptyArray(s)
            | MustFact::AppendPosition(s, _)
            | MustFact::EmptyArraysAt(s, _)
            | MustFact::Enrolled(s, _, _)
            | MustFact::EnrolledChild(s, ..) => s,
            MustFact::FieldFull(s) if shape.field_variant(s).is_some() => s,
            _ => return true,
        };
        !std::iter::successors(Some(slot), |s| shape.field_parent(*s)).any(|s| writes.contains(&s))
            || outcome
                .iter()
                .all(|(_, state)| state.must().is_some_and(|m| m.contains(fact)))
    });
}

/// Project the guaranteed initialization/access facts of a body frame state.
///
/// Only body-local slots and storage roles are projected; external caller
/// facts keep their own state. Reached entries are intersected because a must
/// fact is only guaranteed if every alternative carries it.
fn frame_state_must(
    state: &AbstractState,
    local_slots: &BTreeSet<SlotId>,
    local_storage: &BTreeSet<crate::ids::StorageRoleId>,
) -> MustSet {
    let mut result: Option<MustSet> = None;
    for (_, base) in state.iter() {
        let Some(must) = base.must() else {
            continue;
        };
        let projected: MustSet = must
            .iter()
            .filter_map(|fact| match fact {
                MustFact::ValidStorage(storage) if local_storage.contains(&storage) => {
                    Some(MustFact::ValidStorage(storage))
                }
                MustFact::Full(slot) if local_slots.contains(&slot) => Some(MustFact::Full(slot)),
                MustFact::Vacant(slot) if local_slots.contains(&slot) => {
                    Some(MustFact::Vacant(slot))
                }
                MustFact::FieldFull(slot) if local_slots.contains(&slot) => {
                    Some(MustFact::FieldFull(slot))
                }
                MustFact::FieldVacant(slot) if local_slots.contains(&slot) => {
                    Some(MustFact::FieldVacant(slot))
                }
                MustFact::CaptureReady(slot)
                | MustFact::InactivePayload(slot)
                | MustFact::VacantPayload(slot, _)
                | MustFact::Enrolled(slot, _, _)
                | MustFact::EnrolledChild(slot, ..)
                    if local_slots.contains(&slot) =>
                {
                    Some(fact)
                }
                MustFact::FrameCompleted(slot) if local_slots.contains(&slot) => {
                    Some(MustFact::FrameCompleted(slot))
                }
                MustFact::Owns(slot) if local_slots.contains(&slot) => Some(MustFact::Owns(slot)),
                MustFact::ControlsPackage(slot) if local_slots.contains(&slot) => {
                    Some(MustFact::ControlsPackage(slot))
                }
                MustFact::CanRead(slot) if local_slots.contains(&slot) => {
                    Some(MustFact::CanRead(slot))
                }
                MustFact::CanWrite(slot) if local_slots.contains(&slot) => {
                    Some(MustFact::CanWrite(slot))
                }
                MustFact::Separate(left, right)
                | MustFact::SameSource(left, right)
                | MustFact::ViewRoot(left, right)
                    if local_slots.contains(&left) && local_slots.contains(&right) =>
                {
                    Some(fact)
                }
                MustFact::BelongsTo(slot, port) if local_slots.contains(&slot) => {
                    Some(MustFact::BelongsTo(slot, port))
                }
                _ => None,
            })
            .collect();
        result = Some(match result.take() {
            Some(existing) => existing.intersection(&projected),
            None => projected,
        });
    }
    result.unwrap_or_default()
}

fn strip_frame_must(
    frame_slot: SlotId,
    child_slots: &BTreeSet<SlotId>,
    child_storage: &BTreeSet<crate::ids::StorageRoleId>,
    must: &mut MustSet,
) {
    must.retain(|fact| match *fact {
        MustFact::ValidStorage(storage) => !child_storage.contains(&storage),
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
        | MustFact::BelongsTo(slot, _) => slot == frame_slot || !child_slots.contains(&slot),
        MustFact::Separate(left, right)
        | MustFact::SameSource(left, right)
        | MustFact::ViewRoot(left, right) => {
            (left == frame_slot || !child_slots.contains(&left))
                && (right == frame_slot || !child_slots.contains(&right))
        }
        MustFact::Covers(_, _) => true,
    });
}

fn loan_fact_id(fact: &MayFact) -> Option<crate::ids::LoanRoleId> {
    match fact {
        MayFact::LiveLoan(loan)
        | MayFact::HeldBy(loan, _, _)
        | MayFact::Targets(loan, _)
        | MayFact::NeedsAddress(loan, _)
        | MayFact::NeedsLifetime(loan, _)
        | MayFact::RestoreOnEnd(loan, _)
        | MayFact::SuspendsExclusive(loan)
        | MayFact::Suspends(loan, _)
        | MayFact::MemberPath(loan, _)
        | MayFact::ViewOffset(loan, ..)
        | MayFact::DropGuard(loan, _)
        | MayFact::Parent(loan, _) => Some(*loan),
        _ => None,
    }
}

/// Remove the frame's previous internal loans and structural child facts before
/// installing a successor frame state. External loans held by the frame are
/// preserved; they are not self-borrows.
fn strip_frame_state_facts(
    shape: &ContextShape,
    frame_slot: SlotId,
    schema: &FrameValueSchema,
    child_slots: &BTreeSet<SlotId>,
    frame_storage: &BTreeSet<crate::ids::StorageRoleId>,
    may: &mut MaySet,
) {
    let mut frame_slots: BTreeSet<SlotId> = child_slots.clone();
    frame_slots.insert(frame_slot);
    let mut owned: BTreeSet<crate::ids::LoanRoleId> = BTreeSet::new();
    if may.contains(&MayFact::live_loan(schema.internal)) {
        owned.insert(schema.internal);
    }
    for fact in may.iter() {
        if let MayFact::LiveLoan(loan) = fact {
            let held_in_frame = may.iter().any(|candidate| {
                matches!(candidate, MayFact::HeldBy(candidate, holder, _)
                    if candidate == loan && frame_slots.contains(holder))
            });
            let targets_frame = may.iter().any(|candidate| match candidate {
                MayFact::Targets(candidate, target) if candidate == loan => {
                    frame_slots.contains(target)
                }
                MayFact::NeedsAddress(candidate, storage) if candidate == loan => {
                    frame_storage.contains(storage)
                }
                _ => false,
            });
            if held_in_frame && targets_frame {
                owned.insert(*loan);
            }
        }
    }
    loop {
        let mut grew = false;
        for fact in may.iter() {
            let MayFact::Parent(child, parent) = fact else {
                continue;
            };
            if !owned.contains(parent) || owned.contains(child) {
                continue;
            }
            // The internal-loan role is shared by every frame instance of one
            // generator body. A child loan belongs to this instance only when
            // its holder is a frame cell or it records an explicit dependence
            // on this frame value. Otherwise it is a sibling frame's yielded
            // child and must survive this resume.
            let child_in_frame = may.iter().any(|candidate| {
                matches!(candidate, MayFact::HeldBy(loan, holder, _)
                    if loan == child && frame_slots.contains(holder))
            });
            let child_depends_on_frame = may.iter().any(|candidate| {
                matches!(candidate,
                    MayFact::Depends(slot, crate::analysis::facts::DependencyTarget::Loan(loan))
                        if *slot == frame_slot && loan == child)
            });
            if *parent == schema.internal && !child_in_frame && !child_depends_on_frame {
                continue;
            }
            if owned.insert(*child) {
                grew = true;
            }
        }
        if !grew {
            break;
        }
    }
    let siblings: BTreeSet<_> = may
        .iter()
        .filter_map(|fact| match fact {
            MayFact::HeldBy(loan, holder, _)
                if *loan == schema.internal
                    && !frame_slots.contains(holder)
                    && shape.is_generator_frame_slot(*holder) =>
            {
                Some(*holder)
            }
            _ => None,
        })
        .collect();
    may.retain(|fact| {
        // Instances share one internal loan role. Preserve each sibling's
        // holder and only the addresses belonging to those surviving frames.
        if !siblings.is_empty() {
            match fact {
                MayFact::LiveLoan(loan) if *loan == schema.internal => return true,
                MayFact::HeldBy(loan, holder, _) if *loan == schema.internal => {
                    return siblings.contains(holder);
                }
                MayFact::NeedsAddress(loan, storage) if *loan == schema.internal => {
                    return siblings
                        .iter()
                        .any(|&slot| shape.frame_storage_roles(slot).contains(storage));
                }
                _ => {}
            }
        }
        if let Some(loan) = loan_fact_id(fact) {
            if owned.contains(&loan) {
                return false;
            }
        }
        match fact {
            MayFact::Depends(slot, _)
            | MayFact::Cardinality(slot, _)
            | MayFact::Initialization(slot, _)
            | MayFact::FieldInitialization(slot, _)
            | MayFact::CapturedField(slot, _, _)
            | MayFact::Outstanding(slot, _)
            | MayFact::Implementation(slot, _)
            | MayFact::FamilyMemberMoved(slot, _)
            | MayFact::CursorMemberMoved(slot, _) => !frame_slots.contains(slot),
            MayFact::MayAlias(left, right) => {
                !frame_storage.contains(left) && !frame_storage.contains(right)
            }
            _ => true,
        }
    });
}

/// Release the completed activation's holders, including its parameters.
fn release_frame_loans(
    shape: &ContextShape,
    frame_slot: SlotId,
    schema: Option<&FrameValueSchema>,
    child_slots: &BTreeSet<SlotId>,
    may: &mut MaySet,
    must: &mut MustSet,
) {
    if let Some(schema) = schema {
        let frame_storage: BTreeSet<crate::ids::StorageRoleId> =
            schema.child_storage.iter().copied().collect();
        strip_frame_state_facts(shape, frame_slot, schema, child_slots, &frame_storage, may);
    }
    let mut slots: Vec<SlotId> = child_slots.iter().copied().collect();
    slots.push(frame_slot);
    slots.sort_unstable();
    slots.dedup();
    for slot in slots {
        release_loan_holder(shape, may, must, slot);
    }
}

#[allow(clippy::too_many_arguments)]
fn surviving_other_frame_loan(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    frame_slot: SlotId,
    receiver: Option<SlotId>,
    internal: crate::ids::LoanRoleId,
    frame_storage: &BTreeSet<crate::ids::StorageRoleId>,
    frame_slots: &BTreeSet<SlotId>,
) -> Option<crate::ids::LoanRoleId> {
    let root_storage = shape.footprint(frame_slot);
    may.iter().find_map(|fact| {
        let MayFact::HeldBy(loan, holder, _) = *fact else {
            return None;
        };
        if loan == internal
            || Some(holder) == receiver
            || frame_slots.contains(&holder)
            || !live_loan(may, loan)
            || !(must.contains(&MustFact::full(holder))
                || must.contains(&MustFact::field_full(holder)))
        {
            return None;
        }
        // An inline descriptor can point outside the frame. Use its
        // address only if there is no target to identify the lender.
        let mut targets = may.targets(loan).peekable();
        let inside = if targets.peek().is_some() {
            targets.any(|slot| {
                slot != frame_slot
                    && (frame_slots.contains(&slot)
                        || shape.is_in_storage_subtree(slot, frame_slot))
            })
        } else {
            may.addresses(loan)
                .any(|s| frame_storage.contains(&s) && !root_storage.contains(&s))
        };
        inside.then_some(loan)
    })
}

/// An adapter can advance a borrowed frame. A copied reference from
/// inside its item can outlive the item itself. The original reference
/// stored in the lender does not prevent re-entry.
fn borrowed_frame_child(
    shape: &ContextShape,
    may: &MaySet,
    must: &MustSet,
    frame_slots: &BTreeSet<SlotId>,
) -> Option<crate::ids::LoanRoleId> {
    may.iter().find_map(|fact| {
        let MayFact::Depends(owner, DependencyTarget::Loan(marker)) = *fact else {
            return None;
        };
        if frame_slots.contains(&owner) || !live_loan(may, marker) {
            return None;
        }
        let borrowed = may.iter().any(|fact| {
            matches!(*fact,
                MayFact::Targets(loan, target) if target == owner
                    && shape.loan_mode(loan) == Some(crate::types::RefMode::Exclusive)
                    && may.holders(loan).any(|slot| frame_slots.contains(&slot))
            )
        });
        (borrowed
            && may.holders(marker).any(|holder| {
                !frame_slots.contains(&holder)
                    && !shape.is_in_storage_subtree(holder, owner)
                    && super::transfer::slot_may_hold_value(must, holder)
            }))
        .then_some(marker)
    })
}

/// A suspended frame may not resume while a yielded child loan from this
/// frame instance still has an external holder. The child loan's allocation
/// requirement names the frame instance, so sibling frames produced by the
/// same generator body do not taint one another even though they share the
/// static internal-loan role.
fn surviving_outward_child_loan(
    may: &MaySet,
    must: &MustSet,
    frame_slot: SlotId,
    receiver: Option<SlotId>,
    internal: crate::ids::LoanRoleId,
    frame_allocations: &BTreeSet<crate::ids::AllocationRoleId>,
    frame_slots: &BTreeSet<SlotId>,
) -> Option<crate::ids::LoanRoleId> {
    let mut owned: BTreeSet<crate::ids::LoanRoleId> = BTreeSet::from([internal]);
    loop {
        let mut grew = false;
        for fact in may {
            if let MayFact::Parent(child, parent) = fact {
                if owned.contains(parent) && owned.insert(*child) {
                    grew = true;
                }
            }
        }
        if !grew {
            break;
        }
    }
    may.iter().find_map(|fact| {
        let MayFact::HeldBy(loan, holder, _) = fact else {
            return None;
        };
        if !owned.contains(loan) || *loan == internal {
            return None;
        }
        if frame_slots.contains(holder) || Some(*holder) == receiver {
            return None;
        }
        // A live Option can have a whole-value guarantee without a
        // FieldFull fact for its unopened Some payload.
        if !live_loan(may, *loan) || !super::transfer::slot_may_hold_value(must, *holder) {
            return None;
        }
        // A loan on the frame root is the structural receiver borrow.
        if may.contains(&MayFact::targets(*loan, frame_slot)) {
            return None;
        }
        let belongs_to_frame = may.contains(&MayFact::depends(frame_slot, DependencyTarget::Loan(*loan)))
            || may.targets(*loan).next().is_some()
            || may.iter().any(|fact| matches!(fact,
                MayFact::NeedsLifetime(candidate, allocation) if candidate == loan && frame_allocations.contains(allocation)
            ));
        belongs_to_frame.then_some(*loan)
    })
}

/// Follow structural fields and closure captures. A nested generator owns
/// its own body slots, even when its frame is a field of this value.
fn value_slots(shape: &ContextShape, roots: impl IntoIterator<Item = SlotId>) -> BTreeSet<SlotId> {
    let mut slots = BTreeSet::new();
    let mut pending: Vec<_> = roots.into_iter().collect();
    while let Some(slot) = pending.pop() {
        if slots.insert(slot) {
            pending.extend(shape.field_children(slot));
            pending.extend(shape.env_field_slots(slot));
        }
    }
    slots
}

/// Every prepared slot and storage role belonging to one callee body.
fn callee_frame_role_sets(
    shape: &ContextShape,
) -> (BTreeSet<SlotId>, BTreeSet<crate::ids::StorageRoleId>) {
    // Start at the body's own locals. The shared schema also contains
    // fields of borrowed arguments that belong to other activations.
    let slots = value_slots(shape, shape.direct_locals().values().copied());
    let storage = slots
        .iter()
        .flat_map(|slot| shape.footprint(*slot).iter().copied())
        .collect();
    (slots, storage)
}

fn slot_for_place(
    shape: &ContextShape,
    body: &TypedBody,
    place: crate::ids::PlaceId,
) -> Option<SlotId> {
    let place_data = body.place(place)?;
    shape.slot_for_place(place, place_data)
}

fn place_is_generator_frame(
    types: &TypeInterner,
    body: &TypedBody,
    place: crate::ids::PlaceId,
) -> bool {
    let Some(place_data) = body.place(place) else {
        return false;
    };
    let Some(ty) = body.local_type(place_data.base) else {
        return false;
    };
    matches!(types.get(*ty), Some(TypeKind::GeneratorFrame { .. }))
}

fn frame_argument_targets(prepared: &PreparedBodyShape, entry: &AbstractState) -> BTreeSet<SlotId> {
    let mut targets = BTreeSet::new();
    for (&slot, mode) in prepared
        .parameter_slots
        .iter()
        .zip(&prepared.parameter_modes)
    {
        // The constructor also transfers loans held in records and closure
        // captures to the frame. Account for them when matching its lenders.
        for holder in super::transfer::subtree_slots(&prepared.shape, slot) {
            for may in entry.iter().filter_map(|(_, base)| base.may()) {
                let lenders = reference_targets(may, holder);
                if holder == slot && mode.is_some() && lenders.is_empty() {
                    // No evidence for ruling out this constructor.
                    return BTreeSet::new();
                }
                targets.extend(lenders);
            }
        }
    }
    targets
}

fn reference_targets(may: &MaySet, reference: SlotId) -> BTreeSet<SlotId> {
    let mut loans = BTreeSet::new();
    for fact in may {
        if let MayFact::HeldBy(loan, holder, _) = fact {
            if *holder == reference {
                loans.insert(*loan);
            }
        }
    }
    let mut targets = BTreeSet::new();
    for fact in may {
        if let MayFact::Targets(loan, target) = fact {
            if loans.contains(loan) {
                targets.insert(*target);
            }
        }
    }
    targets
}

/// The suspension includes the yielded value and all saved locals. Require
/// every incoming path to have released its loans and restored every lender.
fn restored_frame_inputs(may: &MaySet, frame: SlotId, suspension: &AbstractState) -> bool {
    let loans = super::transfer::loans_held_by(may, frame);
    if loans.is_empty() || suspension.is_unreachable() {
        return false;
    }
    let mut targets = BTreeSet::new();
    for loan in loans {
        let lenders = super::transfer::loan_targets(may, &[loan]);
        if lenders.is_empty() {
            return false;
        }
        targets.extend(lenders);
    }
    suspension.iter().all(|(_, state)| {
        let BaseState::Reachable { may, must } = state else {
            return false;
        };
        !may.iter()
            .any(|fact| matches!(fact, MayFact::LiveLoan(_) | MayFact::Depends(..)))
            && targets.iter().all(|&slot| {
                must.contains(&MustFact::full(slot))
                    && must.contains(&MustFact::can_read(slot))
                    && must.contains(&MustFact::can_write(slot))
            })
    })
}

fn live_loan(may: &MaySet, loan: crate::ids::LoanRoleId) -> bool {
    may.contains(&MayFact::live_loan(loan))
}

fn release_loan_holder(shape: &ContextShape, may: &mut MaySet, must: &mut MustSet, holder: SlotId) {
    let ending = super::transfer::loans_ending_with(may, holder);
    let targeted = super::transfer::remove_holder_facts(shape, may, holder, &ending);

    super::transfer::restore_after_ending_loans(shape, may, must, &targeted);
    for slot in targeted {
        let still_targeted = may.iter().any(|fact| match fact {
            MayFact::LiveLoan(loan) => {
                let self_held = may.iter().any(|held| {
                    matches!(held, MayFact::HeldBy(candidate, holder, _) if candidate == loan && *holder == slot)
                });
                !self_held
                    && may.iter().any(|target_fact| {
                        matches!(target_fact, MayFact::Targets(candidate, target) if candidate == loan && *target == slot)
                    })
            }
            _ => false,
        });
        if !still_targeted {
            must.insert(MustFact::can_read(slot));
            must.insert(MustFact::can_write(slot));
        }
    }
}

/// The `Some` and `None` variants of the prelude `Option` type.
fn option_variants_for_type(
    types: &TypeInterner,
    definitions: &Definitions,
    ty: crate::ids::TypeId,
) -> Option<(crate::ids::VariantId, crate::ids::VariantId)> {
    let TypeKind::Nominal { definition, .. } = types.get(ty)? else {
        return None;
    };
    let option = definitions.prelude_type_ids()?.option;
    if *definition != option {
        return None;
    }
    let variants = definitions.type_def(*definition)?.variants()?;
    let named = |name: &str| {
        variants
            .iter()
            .find(|variant| definitions.symbol_name(variant.name) == Some(name))
            .map(|variant| variant.id)
    };
    Some((named("Some")?, named("None")?))
}

fn insert_option_tagged(
    output: &mut AbstractState,
    key: PartitionKey,
    base: BaseState,
    position: Option<usize>,
    variant: Option<crate::ids::VariantId>,
) {
    let key = match (position, variant) {
        (Some(position), Some(variant)) => {
            key.with_label_at(position, ObservationLabel::Tag(variant))
        }
        _ => key,
    };
    output.insert_join(key, base);
}

fn install_option_destination(
    _shape: &ContextShape,
    must: &mut MustSet,
    destination: SlotId,
    _some: bool,
) {
    must.remove(&MustFact::vacant(destination));
    must.remove(&MustFact::frame_completed(destination));
    must.remove(&MustFact::can_write(destination));
    must.insert(MustFact::full(destination));
    must.insert(MustFact::owns(destination));
    must.insert(MustFact::can_read(destination));
}

/// Analysis kind for a single-body intrinsic call when no prepared shape kind is
/// available. The standard registry is built from the explicit prelude
/// definitions; this is not an ordinal `IntrinsicId` arithmetic fallback.
fn standard_intrinsic_kind(id: crate::ids::IntrinsicId) -> Option<IntrinsicKind> {
    static REGISTRY: OnceLock<BTreeMap<crate::ids::IntrinsicId, IntrinsicKind>> = OnceLock::new();
    REGISTRY
        .get_or_init(|| {
            let mut types = TypeInterner::new();
            let prelude = crate::types::prelude::Prelude::new(&mut types);
            prelude
                .intrinsics
                .iter()
                .map(|definition| (definition.id, definition.intrinsic_kind))
                .collect()
        })
        .get(&id)
        .copied()
}

fn intrinsic_call_for_kind(kind: Option<IntrinsicKind>) -> Option<IntrinsicCall> {
    match kind? {
        IntrinsicKind::Spawn | IntrinsicKind::SpawnIn | IntrinsicKind::Join => None,
        IntrinsicKind::TaskGroupNew => Some(IntrinsicCall::TaskGroupNew),
        IntrinsicKind::AtomicNew => Some(IntrinsicCall::AtomicNew),
        IntrinsicKind::AtomicLoad => Some(IntrinsicCall::AtomicRead),
        IntrinsicKind::AtomicStore
        | IntrinsicKind::AtomicExchange
        | IntrinsicKind::AtomicCompareExchange => Some(IntrinsicCall::AtomicWrite),
        IntrinsicKind::AtomicFetchAdd | IntrinsicKind::AtomicFetchSub => {
            Some(IntrinsicCall::AtomicArithmetic)
        }
        IntrinsicKind::RequestCancel => Some(IntrinsicCall::Cancel),
        IntrinsicKind::CancelRequested => Some(IntrinsicCall::CancellationState),
        IntrinsicKind::SharedNew => Some(IntrinsicCall::SharedNew),
        IntrinsicKind::SharedRetain => Some(IntrinsicCall::SharedRetain),
        IntrinsicKind::SharedTryClaim => Some(IntrinsicCall::SharedTryClaim),
        IntrinsicKind::ClaimMut => Some(IntrinsicCall::ClaimMut),
        IntrinsicKind::SharedPublish => Some(IntrinsicCall::SharedPublish),
        IntrinsicKind::SharedRelease => Some(IntrinsicCall::SharedRelease),
        IntrinsicKind::Array => Some(IntrinsicCall::Array),
        IntrinsicKind::Len
        | IntrinsicKind::StridedLen
        | IntrinsicKind::StridedStride
        | IntrinsicKind::LaneCount => Some(IntrinsicCall::Len),
        IntrinsicKind::Strided | IntrinsicKind::StridedSelect | IntrinsicKind::StridedSlice => {
            Some(IntrinsicCall::SelectView(crate::types::RefMode::Shared))
        }
        IntrinsicKind::StridedMut
        | IntrinsicKind::StridedSelectMut
        | IntrinsicKind::StridedSliceMut
        | IntrinsicKind::LanesMut => {
            Some(IntrinsicCall::SelectView(crate::types::RefMode::Exclusive))
        }
        IntrinsicKind::Push => Some(IntrinsicCall::Push),
        IntrinsicKind::AppendBytes => Some(IntrinsicCall::AppendBytes),
        IntrinsicKind::Remove => Some(IntrinsicCall::Remove),
        IntrinsicKind::Clear => Some(IntrinsicCall::Clear),
        IntrinsicKind::Boxed => Some(IntrinsicCall::Boxed),
        IntrinsicKind::Unbox => Some(IntrinsicCall::Unbox),
        IntrinsicKind::ParseI64 => Some(IntrinsicCall::ParseI64),
        IntrinsicKind::HostExchange => Some(IntrinsicCall::HostExchange),
        IntrinsicKind::Abort => Some(IntrinsicCall::Abort),
        IntrinsicKind::ModelUnknown => Some(IntrinsicCall::ModelUnknown),
        IntrinsicKind::FfiIsNull | IntrinsicKind::BitCast => Some(IntrinsicCall::OpaqueValue),
        IntrinsicKind::MatrixFromValues => Some(IntrinsicCall::MatrixFromValues),
        IntrinsicKind::MatrixRows => Some(IntrinsicCall::MatrixRows),
        IntrinsicKind::RowCount => Some(IntrinsicCall::RowCount),
        IntrinsicKind::ColumnCount => Some(IntrinsicCall::ColumnCount),
        IntrinsicKind::SplitRows => Some(IntrinsicCall::SplitRows),
        IntrinsicKind::TakeRow => Some(IntrinsicCall::TakeRow),
        IntrinsicKind::AppendRows => Some(IntrinsicCall::AppendRows),
        IntrinsicKind::TryRowLayout => Some(IntrinsicCall::TryRowLayout),
        IntrinsicKind::ElementMut => Some(IntrinsicCall::ElementMut),
        IntrinsicKind::RecombineRows => Some(IntrinsicCall::RecombineRows),
        IntrinsicKind::SplitAt | IntrinsicKind::SplitStrided | IntrinsicKind::SplitLane => {
            Some(IntrinsicCall::SplitAt)
        }
        IntrinsicKind::RecombineSlices => Some(IntrinsicCall::RecombineSlices),
        _ => None,
    }
}

/// A reached block outside the reverse closure of all exits cannot return.
fn closed_loop_blocks(
    body: &TypedBody,
    shape: &ContextShape,
    reached: &PointStates,
) -> BTreeSet<BlockId> {
    let mut predecessors = BTreeMap::<BlockId, Vec<BlockId>>::new();
    let mut pending = Vec::new();
    let mut reachable = BTreeSet::new();
    for (id, block) in body.iter_blocks() {
        let point = ProgramPoint::new(id, block.operations.len() as u32);
        if !reached.contains_key(&point) {
            continue;
        }
        reachable.insert(id);
        let edges = match &block.terminator.kind {
            TerminatorKind::Branch {
                condition,
                then_block,
                else_block,
            } => {
                let input = reached.get(&point).expect("reached branch");
                let mut reachable = [false; 2];
                for (key, base) in input.iter() {
                    let [yes, no] =
                        super::transfer::branch_arms(shape, point, *condition, key, base);
                    reachable[0] |= yes;
                    reachable[1] |= no;
                    if reachable == [true; 2] {
                        break;
                    }
                }
                reachable
                    .into_iter()
                    .zip([*then_block, *else_block])
                    .filter_map(|(reached, target)| reached.then_some(target))
                    .collect()
            }
            TerminatorKind::Suspend { .. } => {
                pending.push(id);
                continue;
            }
            other => crate::mir::successors(other),
        };
        if edges.is_empty() {
            pending.push(id);
        }
        for next in edges {
            predecessors.entry(next).or_default().push(id);
            if !reached.contains_key(&ProgramPoint::new(next, 0)) {
                pending.push(id);
            }
        }
    }
    while let Some(id) = pending.pop() {
        if reachable.remove(&id) {
            pending.extend(predecessors.remove(&id).unwrap_or_default());
        }
    }
    reachable
}

/// Find a caller target that does not satisfy its exit contract.
fn missing_exit_target(
    exit: &AbstractState,
    mapping: &crate::analysis::boundary::CallMapping,
    caller_shape: &ContextShape,
    label: ExitLabel,
) -> Option<SlotId> {
    if let Some(target) = super::boundary::unrestored_member(exit, mapping, caller_shape) {
        return Some(target);
    }
    for target in &mapping.shared_targets {
        if mapping.partial_shared_views.contains(target)
            && !mapping.ordinary_targets.contains(target)
            && !mapping.vacant_targets.contains(target)
        {
            continue;
        }
        let ordinary = mapping.ordinary_targets.contains(target);
        let vacant = mapping.vacant_targets.contains(target) && !ordinary;
        for (_, base) in exit.iter() {
            let Some(must) = base.must() else {
                continue;
            };
            let is_field = caller_shape.is_field_slot(*target);
            if must.contains(&MustFact::full(*target))
                || (is_field && super::transfer::field_aggregate_full(caller_shape, must, *target))
            {
                continue;
            }
            if matches!(label, ExitLabel::Err)
                && vacant
                && (must.contains(&MustFact::vacant(*target))
                    || (is_field && must.contains(&MustFact::field_vacant(*target))))
            {
                continue;
            }
            // The caller can repair or drop each field of a partially moved value.
            if matches!(label, ExitLabel::Err)
                && vacant
                && super::boundary::fields_have_known_presence(base, caller_shape, *target)
            {
                continue;
            }
            return Some(*target);
        }
    }
    None
}

/// Install the caller destination's `Ok`/`Err` tag for one callee exit.
fn install_result_label(
    state: AbstractState,
    result_exit: Option<ResultExit>,
    caller_shape: &ContextShape,
    destination: SlotId,
    label: ExitLabel,
) -> AbstractState {
    let (Some(result_exit), ExitLabel::Ok | ExitLabel::Err) = (result_exit, label) else {
        return state;
    };
    let Some(position) = caller_shape.variant_position_for_slot(destination) else {
        return state;
    };
    let variant = match label {
        ExitLabel::Ok => result_exit.ok_variant,
        ExitLabel::Err => result_exit.err_variant,
        ExitLabel::Ordinary => return state,
    };
    let mut tagged = AbstractState::new();
    for (key, base) in state.iter() {
        tagged.insert_join(
            key.with_label_at(position, ObservationLabel::Tag(variant)),
            base.clone(),
        );
    }
    tagged
}

fn translate_partitions(
    state: &AbstractState,
    destination: &PartitionKey,
    positions: &[(usize, usize)],
) -> AbstractState {
    let mut translated = AbstractState::new();
    for (source, base) in state.iter() {
        let key = positions
            .iter()
            .fold(destination.clone(), |key, (from, to)| {
                key.with_label_at(*to, source.label_at(*from))
            });
        translated.insert_join(key, base.clone());
    }
    translated
}

fn prepare_failure(error: PrepareError, body: BodyId) -> AnalysisFailure {
    match error {
        PrepareError::IdOverflow { .. }
        | PrepareError::InlineArrayTooLarge { .. }
        | PrepareError::UnresolvedCapture
        | PrepareError::EnvironmentTooLarge => AnalysisFailure::Preparation { body, error },
        _ => AnalysisFailure::Internal(AnalysisError::new(error.to_string(), Some(body), None)),
    }
}
