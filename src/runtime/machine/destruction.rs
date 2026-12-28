//! A cleanup that invokes source code can suspend at any MIR instruction.
//! Its worklist belongs to the calling activation and travels with the task.

use super::*;
use crate::mir::PointRef;

#[derive(Clone, Debug)]
pub(super) struct Root {
    cell: CellId,
    reason: CleanupReason,
    authority: BTreeSet<LoanInstanceId>,
}

impl Root {
    fn new(cell: CellId, reason: CleanupReason) -> Self {
        Self {
            cell,
            reason,
            authority: BTreeSet::new(),
        }
    }

    fn child(&self, cell: CellId) -> Self {
        Self {
            cell,
            ..self.clone()
        }
    }
}

#[derive(Clone, Debug)]
pub(super) enum Work {
    Visit(Root),
    Components(Root),
    Finish(Root),
    ReleaseAllocation(AllocationId),
    NextInstruction,
}

impl Machine<'_> {
    /// A source destructor returns to this worklist, then the interrupted MIR
    /// instruction runs with its old destinations already vacant.
    pub(super) fn prepare_user_cleanup(
        &mut self,
        index: usize,
        body: &TypedBody,
        point: &PointRef<'_, Operation>,
    ) -> ExecResult<bool> {
        let span = match point {
            PointRef::Operation(op) => op.source.primary,
            PointRef::Terminator(term) => term.source.primary,
        };
        let work = match self.activations[index].pending_cleanup.take() {
            Some(work) => work,
            None => {
                let roots = self.cleanup_targets(index, body, point)?;
                if !roots
                    .iter()
                    .any(|root| self.contains_user_cleanup(root.cell))
                {
                    return Ok(false);
                }
                if let PointRef::Operation(Operation {
                    kind:
                        OperationKind::Store {
                            destination,
                            incoming,
                        },
                    ..
                }) = point
                {
                    let cell = self.local_cell(index, *destination)?;
                    let value = self.take_store_input(index, cell, *incoming, span)?;
                    self.staged_stores.insert(self.activations[index].id, value);
                }
                self.validate_cleanup_roots(&roots)?;
                roots.into_iter().rev().map(Work::Visit).collect()
            }
        };
        self.run_cleanup_work(index, span, work)
    }

    #[cfg(unix)]
    pub(super) fn foreign_cleanup(
        &mut self,
        index: usize,
        parameters: &[CellId],
        span: Span,
    ) -> ExecResult<bool> {
        let work = match self.activations[index].pending_cleanup.take() {
            Some(work) => work,
            None => {
                let order = self.dependency_order(parameters).ok_or_else(|| {
                    ResourceError::new(
                        ResourceErrorKind::ExternalSurvivor,
                        "cyclic cleanup dependencies in C arguments",
                    )
                })?;
                let roots: Vec<_> = order
                    .into_iter()
                    .map(|i| Root::new(parameters[i], CleanupReason::Return))
                    .collect();
                self.validate_cleanup_roots(&roots)?;
                roots.into_iter().rev().map(Work::Visit).collect()
            }
        };
        self.run_cleanup_work(index, span, work)
    }
    fn run_cleanup_work(
        &mut self,
        index: usize,
        span: Span,
        mut work: Vec<Work>,
    ) -> ExecResult<bool> {
        while let Some(item) = work.pop() {
            match item {
                Work::Visit(root) => {
                    if self.storage.value(root.cell).is_err() {
                        continue;
                    }
                    if self
                        .activations
                        .iter()
                        .any(|a| a.drop_receiver == Some(root.cell))
                    {
                        return Err(ResourceError::new(
                            ResourceErrorKind::ExclusiveConflict,
                            "cannot destroy an active destructor receiver",
                        )
                        .into());
                    }
                    let hook = self.hook_at(root.cell);
                    let cell = root.cell;
                    if let Some(hook) = hook {
                        let mut receiver = self.root_place(cell)?;
                        // Partial construction only cleans the initialized parts.
                        if receiver
                            .footprint
                            .iter()
                            .all(|c| self.storage.value(*c).is_ok())
                        {
                            receiver.authority = root.authority.clone();
                            work.push(Work::Components(root));
                            self.activations[index].pending_cleanup = Some(work);
                            self.call_destructor(index, hook, receiver, span)?;
                            return Ok(true);
                        }
                    }
                    work.push(Work::Components(root));
                }
                Work::Components(root) => {
                    let children = self.cleanup_children(root.cell);
                    // A purely structural region uses the existing whole-region
                    // cleanup, including its internal-loan cancellation rule.
                    if children.iter().any(|c| self.contains_user_cleanup(*c)) {
                        let order = self.ordered_children(&children)?;
                        work.push(Work::Finish(root.clone()));
                        work.extend(
                            order
                                .into_iter()
                                .rev()
                                .map(|child| Work::Visit(root.child(child))),
                        );
                    } else {
                        work.push(Work::Finish(root));
                    }
                }
                Work::Finish(root) => {
                    self.cleanup_cell(root.cell, root.reason, false, false, &root.authority, span)?;
                }
                Work::ReleaseAllocation(allocation) => self.storage.release_allocation(allocation),
                Work::NextInstruction => return Ok(true),
            }
        }
        Ok(false)
    }

    fn validate_cleanup_roots(&self, roots: &[Root]) -> ExecResult<()> {
        if !self.resource_checks {
            return Ok(());
        }
        let mut cells = BTreeSet::new();
        let mut holders = BTreeSet::new();
        let mut authority = BTreeSet::new();
        for root in roots {
            cells.extend(self.storage.cells_in_tree(root.cell));
            holders.extend(self.storage.reference_holders(root.cell));
            authority.extend(&root.authority);
        }
        holders.extend(self.storage.region_row_view_dependency_holders(&cells));
        self.loans
            .check_cleanup_region(&cells, &holders, &authority)?;
        Ok(())
    }

    fn call_destructor(
        &mut self,
        index: usize,
        hook: BodyId,
        receiver: PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        let body = self.program.body(hook).ok_or_else(|| {
            RuntimeError::new(RuntimeErrorKind::UnknownBody, "missing destructor body")
        })?;
        let parameter = body
            .iter_locals()
            .find(|(_, decl)| decl.role == crate::mir::LocalRole::Parameter)
            .ok_or_else(|| {
                RuntimeError::new(
                    RuntimeErrorKind::TypeMismatch,
                    "missing destructor parameter",
                )
            })?
            .0;
        let arguments = match self
            .storage
            .cell(receiver.cell)
            .and_then(|cell| self.types.get(cell.ty))
        {
            Some(TypeKind::Nominal { arguments, .. }) => arguments,
            _ => {
                return Err(RuntimeError::new(
                    RuntimeErrorKind::InvalidLayout,
                    "destructor receiver has no nominal type",
                )
                .into())
            }
        };
        let bindings = self.program.body_bindings(hook, arguments)?;
        let mut activation = self.make_activation(hook, bindings)?;
        activation.drop_receiver = Some(receiver.cell);
        let cell = activation.locals[parameter.index()];
        self.storage.mark_live(cell)?;
        self.borrow_place(&receiver, RefMode::Exclusive, &self.root_place(cell)?, span)?;
        self.trace.push(TraceEvent::Call {
            caller: self.activations[index].id,
            callee: hook,
        });
        self.activations.push(activation);
        Ok(())
    }

    fn hook_at(&self, cell: CellId) -> Option<BodyId> {
        let RuntimeValue::Aggregate(value) = self.storage.value(cell).ok()? else {
            return None;
        };
        self.program.destructor(&value.shape)
    }

    fn contains_user_cleanup(&self, cell: CellId) -> bool {
        let mut pending = vec![cell];
        let mut visited = BTreeSet::new();
        while let Some(cell) = pending.pop() {
            if !visited.insert(cell) {
                continue;
            }
            if self.hook_at(cell).is_some() {
                return true;
            }
            // Several handles in the same cleanup may collectively release the
            // final reference. Check the actual count when visiting each handle.
            if let Ok(RuntimeValue::Shared(group)) = self.storage.value(cell) {
                pending.push(group.storage.payload);
            } else {
                pending.extend(self.cleanup_children(cell));
            }
        }
        false
    }

    fn cleanup_children(&self, cell: CellId) -> Vec<CellId> {
        match self.storage.value(cell) {
            Ok(RuntimeValue::Aggregate(value)) => value.components.clone(),
            Ok(RuntimeValue::Array(owner)) => owner.elements.clone(),
            Ok(RuntimeValue::Matrix(owner)) => owner.elements.clone(),
            Ok(RuntimeValue::Box(owner)) => vec![owner.payload],
            Ok(RuntimeValue::Closure { fields, .. }) => fields.clone(),
            Ok(RuntimeValue::GeneratorFrame {
                locals,
                completed: false,
                ..
            }) => locals.clone(),
            Ok(RuntimeValue::Shared(group)) if Arc::strong_count(group) == 1 => {
                vec![group.storage.payload]
            }
            _ => Vec::new(),
        }
    }

    fn ordered_children(&self, children: &[CellId]) -> ExecResult<Vec<CellId>> {
        // The structural visitor visits components from first to last. The
        // scope sorter uses reverse ties, so reverse its input for components.
        let reversed: Vec<_> = children.iter().copied().rev().collect();
        let order = self.dependency_order(&reversed).ok_or_else(|| {
            ResourceError::new(
                ResourceErrorKind::ExternalSurvivor,
                "cyclic cleanup dependencies between destructor operands",
            )
        })?;
        Ok(order.into_iter().map(|i| reversed[i]).collect())
    }

    fn cleanup_targets(
        &mut self,
        index: usize,
        body: &TypedBody,
        point: &PointRef<'_, Operation>,
    ) -> ExecResult<Vec<Root>> {
        let mut roots = Vec::new();
        let mut destination = None;
        match point {
            PointRef::Operation(op) => match &op.kind {
                OperationKind::Drop { target, reason } => {
                    let target = self.resolve_place(body, index, *target)?;
                    roots.push(Root {
                        cell: target.cell,
                        reason: *reason,
                        authority: target.authority,
                    });
                }
                OperationKind::Cleanup { set, reason } => {
                    let Some(set) = self.program.cleanup_set(*set) else {
                        return Ok(roots);
                    };
                    let mut places = Vec::new();
                    for place in &set.roots {
                        places.push(self.resolve_place(body, index, *place)?);
                    }
                    let cells: Vec<_> = places.iter().map(|p| p.cell).collect();
                    if cells.iter().any(|cell| self.contains_user_cleanup(*cell)) {
                        for i in self.cleanup_root_order(set, &cells)? {
                            roots.push(Root {
                                cell: cells[i],
                                reason: *reason,
                                authority: places[i].authority.clone(),
                            });
                        }
                    }
                }
                OperationKind::StorageDead(local) => roots.push(Root::new(
                    self.local_cell(index, *local)?,
                    CleanupReason::ScopeExit,
                )),
                OperationKind::Store { destination, .. } => roots.push(Root::new(
                    self.local_cell(index, *destination)?,
                    CleanupReason::AssignmentOverwrite,
                )),
                OperationKind::Copy { destination: p, .. }
                | OperationKind::Move { destination: p, .. }
                | OperationKind::Borrow { destination: p, .. }
                | OperationKind::Constant { destination: p, .. }
                | OperationKind::Construct { destination: p, .. }
                | OperationKind::Unary { destination: p, .. }
                | OperationKind::Binary { destination: p, .. }
                | OperationKind::Convert { destination: p, .. } => destination = Some(*p),
                _ => {}
            },
            PointRef::Terminator(term) => match &term.kind {
                TerminatorKind::Call {
                    target,
                    arguments,
                    destination: p,
                    ..
                } => {
                    if !matches!(target, CallTarget::Direct(_) | CallTarget::Callable(_)) {
                        destination = Some(*p);
                    }
                    if let CallTarget::Intrinsic(id) = target {
                        let operation = self.program.intrinsic_kind(*id);
                        if let Some(local) = arguments.first().and_then(|a| a.operand.as_local()) {
                            let cell = self.local_cell(index, local)?;
                            if let (Some(IntrinsicKind::Clear), Ok(RuntimeValue::Reference(r))) =
                                (operation, self.storage.value(cell))
                            {
                                let array = self.array_snapshot_at(r.target.cell)?;
                                let authority: BTreeSet<_> = r.loans.iter().copied().collect();
                                roots.extend(array.elements.into_iter().map(|cell| Root {
                                    cell,
                                    reason: CleanupReason::ExplicitDrop,
                                    authority: authority.clone(),
                                }));
                            }
                        }
                    }
                }
                TerminatorKind::Return | TerminatorKind::CompleteGenerator => {
                    let activation = &self.activations[index];
                    // The hidden parameter can still borrow the task's captures.
                    // Order its release with the environment it borrows.
                    let locals: Vec<_> = activation
                        .locals
                        .iter()
                        .copied()
                        .enumerate()
                        .filter(|(i, _)| *i != body.return_local.index())
                        .map(|(_, cell)| cell)
                        .collect();
                    let environment = self.tasks.returned_environment(activation.id);
                    let cells: Vec<_> = if let Some(environment) = environment {
                        let locals_have_cleanup =
                            locals.iter().any(|&cell| self.contains_user_cleanup(cell));
                        let mut cells = if locals_have_cleanup {
                            let mut cells = Vec::with_capacity(locals.len() + 1);
                            cells.push(environment);
                            cells.extend(locals);
                            cells
                        } else {
                            let mut cells = locals;
                            cells.push(environment);
                            cells
                        };
                        // Match the task return cleanup priority: the
                        // environment precedes user-cleanup locals only when
                        // no local destructor runs first.
                        cells.reverse();
                        cells
                    } else {
                        locals
                    };
                    if cells.iter().any(|&cell| self.contains_user_cleanup(cell)) {
                        for cell in self.ordered_children(&cells)? {
                            roots.push(Root::new(cell, CleanupReason::Return));
                        }
                    }
                    if let Some(continuation) = activation.return_to {
                        let caller = &self.activations[index - 1];
                        let caller_body =
                            self.program.body(caller.body).expect("active caller body");
                        if let Some(root) =
                            self.temporary_cleanup(caller, caller_body, continuation.destination)
                        {
                            roots.push(root);
                        }
                    }
                }
                _ => {}
            },
        }
        if let Some(destination) = destination {
            if let Some(root) = self.temporary_cleanup(&self.activations[index], body, destination)
            {
                roots.push(root);
            }
        }
        Ok(roots)
    }

    fn temporary_cleanup(
        &self,
        activation: &Activation,
        body: &TypedBody,
        id: PlaceId,
    ) -> Option<Root> {
        let place = body.place(id)?;
        if !place.projections.is_empty()
            || body.local(place.base)?.role != crate::mir::LocalRole::Temporary
        {
            return None;
        }
        Some(Root::new(
            activation.locals[place.base.index()],
            CleanupReason::AssignmentOverwrite,
        ))
    }

    /// Publication checks the payload while it is still intact. Only after a
    /// successful handoff can releasing the last claim retire that payload.
    pub(super) fn release_package_after_handoff(
        &mut self,
        index: usize,
        group: Arc<super::super::sync::SharedGroup>,
        span: Span,
    ) -> ExecResult<()> {
        if self.program.has_destructors()
            && Arc::strong_count(&group) == 1
            && self.contains_user_cleanup(group.storage.payload)
        {
            self.activations[index].pending_cleanup = Some(vec![
                Work::NextInstruction,
                Work::ReleaseAllocation(group.storage.allocation),
                Work::Visit(Root::new(
                    group.storage.payload,
                    CleanupReason::ExplicitDrop,
                )),
            ]);
            Ok(())
        } else {
            self.release_group(group, CleanupReason::ExplicitDrop, span)
        }
    }
}
