//! Cooperative task scheduling and transfer of owned worker environments.

use super::*;
use std::collections::VecDeque;

/// Concrete state of one task at an instruction boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TaskState {
    Runnable,
    Waiting(ActivationId),
    WaitingForeign,
    Completed(CellId),
}

struct Task {
    worker: usize,
    stack: Vec<Activation>,
    state: TaskState,
    cancelled: bool,
    child: Option<Child>,
}

struct Child {
    owner: ActivationId,
    spawn_site: (BodyId, ProgramPoint),
    environment: CellId,
    waiter: Option<ActivationId>,
}

#[derive(Default)]
pub(super) struct Tasks {
    pub(super) current: Option<ActivationId>,
    ready: VecDeque<ActivationId>,
    next_worker: usize,
    #[cfg(unix)]
    running_workers: BTreeMap<usize, ActivationId>,
    entries: BTreeMap<ActivationId, Task>,
}

impl Tasks {
    pub(super) fn start_root(&mut self, id: ActivationId) {
        self.current = Some(id);
        #[cfg(unix)]
        self.running_workers.insert(0, id);
        self.entries.insert(
            id,
            Task {
                worker: 0,
                stack: Vec::new(),
                state: TaskState::Runnable,
                cancelled: false,
                child: None,
            },
        );
    }

    pub(super) fn is_child(&self) -> bool {
        self.current
            .is_some_and(|id| self.entries[&id].child.is_some())
    }

    pub(super) fn returned_environment(&self, activation: ActivationId) -> Option<CellId> {
        self.entries
            .get(&activation)?
            .child
            .as_ref()
            .map(|c| c.environment)
    }

    pub(super) fn check_owner_return(&self, owner: ActivationId) -> ExecResult<()> {
        if self
            .entries
            .values()
            .any(|task| task.child.as_ref().is_some_and(|c| c.owner == owner))
        {
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::ExternalSurvivor,
                "return leaves a spawned task unjoined",
            )));
        }
        Ok(())
    }

    pub(super) fn parked_activations(&self) -> usize {
        self.entries.values().map(|task| task.stack.len()).sum()
    }

    pub(super) fn schedule(&mut self, active: &mut Vec<Activation>) -> ExecResult<()> {
        let id = self.current.expect("root task installed for execution");
        if self.ready.is_empty() {
            return match self.entries[&id].state {
                TaskState::Runnable => Ok(()),
                _ => Err(InterpreterError::Stalled),
            };
        }
        let old = self.entries.get_mut(&id).unwrap();
        old.stack = std::mem::take(active);
        if old.state == TaskState::Runnable {
            self.ready.push_back(id);
        }
        let next = self.ready.pop_front().unwrap();
        *active = std::mem::take(&mut self.entries.get_mut(&next).unwrap().stack);
        self.current = Some(next);
        Ok(())
    }

    #[cfg(unix)]
    pub(super) fn worker(&self, task: ActivationId, count: usize) -> usize {
        self.entries[&task].worker % count
    }

    #[cfg(unix)]
    pub(super) fn wait_foreign(&mut self) {
        self.entries.get_mut(&self.current.unwrap()).unwrap().state = TaskState::WaitingForeign;
    }

    #[cfg(unix)]
    pub(super) fn wake_foreign(&mut self, id: ActivationId) {
        let task = self.entries.get_mut(&id).unwrap();
        debug_assert_eq!(task.state, TaskState::WaitingForeign);
        task.state = TaskState::Runnable;
        if self.current != Some(id) {
            self.ready.push_back(id);
        }
    }

    #[cfg(unix)]
    pub(super) fn release_worker(&mut self, task: ActivationId, workers: usize) {
        let slot = self.worker(task, workers);
        if self.running_workers.get(&slot) == Some(&task) {
            self.running_workers.remove(&slot);
        }
    }

    #[cfg(unix)]
    pub(super) fn schedule_available(
        &mut self,
        active: &mut Vec<Activation>,
        workers: usize,
    ) -> bool {
        let current = self.current.unwrap();
        if matches!(
            self.entries[&current].state,
            TaskState::Waiting(_) | TaskState::Completed(_)
        ) {
            self.release_worker(current, workers);
        }
        let available = |id| {
            self.running_workers
                .get(&self.worker(id, workers))
                .is_none_or(|&owner| owner == id)
        };
        let Some(position) = self.ready.iter().position(|&id| available(id)) else {
            if self.entries[&current].state != TaskState::Runnable || !available(current) {
                return false;
            }
            self.running_workers
                .insert(self.worker(current, workers), current);
            return true;
        };
        let next = self.ready.remove(position).unwrap();
        self.running_workers
            .insert(self.worker(next, workers), next);
        let old = self.entries.get_mut(&current).unwrap();
        old.stack = std::mem::take(active);
        if old.state == TaskState::Runnable {
            self.ready.push_back(current);
        }
        *active = std::mem::take(&mut self.entries.get_mut(&next).unwrap().stack);
        self.current = Some(next);
        true
    }

    pub(super) fn select(
        &mut self,
        id: ActivationId,
        active: &mut Vec<Activation>,
    ) -> ExecResult<()> {
        if self.current == Some(id) {
            return Ok(());
        }
        let index = self
            .ready
            .iter()
            .position(|&runnable| runnable == id)
            .ok_or_else(|| {
                RuntimeError::new(
                    RuntimeErrorKind::InvalidIdentity,
                    "scheduler selected a task that is not runnable",
                )
            })?;
        self.ready.remove(index);
        self.ready.push_front(id);
        self.schedule(active)
    }
}

impl Machine<'_> {
    /// Identity of the currently executing task.
    pub fn current_task(&self) -> ActivationId {
        self.tasks.current.expect("a task is executing")
    }

    /// State and activation stack of each active, waiting or completed task.
    pub fn tasks(&self) -> impl Iterator<Item = (ActivationId, TaskState, &[Activation])> {
        let current = self.tasks.current;
        let active = &self.activations;
        self.tasks.entries.iter().map(move |(&id, task)| {
            let stack = if Some(id) == current {
                active
            } else {
                &task.stack
            };
            (id, task.state, stack.as_slice())
        })
    }

    /// The MIR site that created a live handle's child.
    pub fn spawn_site(&self, task: ActivationId) -> Option<(BodyId, ProgramPoint)> {
        Some(self.tasks.entries.get(&task)?.child.as_ref()?.spawn_site)
    }

    pub(super) fn task_place(&self, cell: CellId) -> ExecResult<PlaceRef> {
        let entry = self.storage.cell(cell).ok_or_else(|| {
            RuntimeError::new(RuntimeErrorKind::InvalidIdentity, "task storage is missing")
        })?;
        Ok(PlaceRef {
            ty: entry.ty,
            cell,
            allocation: entry.allocation,
            footprint: self.storage.inline_footprint(cell),
            authority: BTreeSet::new(),
            read_only: false,
            sequence: None,
            temporary: false,
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn spawn_task(
        &mut self,
        index: usize,
        body: &TypedBody,
        arguments: &[crate::mir::CallArgument],
        destination: PlaceId,
        continuation: BlockId,
        span: Span,
    ) -> ExecResult<()> {
        let [arg] = arguments else {
            return Err(task_type_error("spawn requires one worker"));
        };
        let local = arg
            .operand
            .as_local()
            .ok_or_else(|| task_type_error("spawn requires an owned worker"))?;
        let worker = self.local_cell(index, local)?;
        let RuntimeValue::Closure {
            body: target,
            bindings,
            ..
        } = self.storage.value(worker)?
        else {
            return Err(task_type_error("spawn expects a nullary callable"));
        };
        let bindings = bindings.clone();
        let target = self
            .program
            .body(*target)
            .ok_or_else(|| task_type_error("missing worker body"))?;
        let environment_local = target
            .iter_locals()
            .find(|(_, d)| d.role == crate::mir::LocalRole::Environment)
            .map(|(l, _)| l)
            .ok_or_else(|| task_type_error("worker has no environment"))?;
        if target
            .iter_locals()
            .any(|(_, d)| d.role == crate::mir::LocalRole::Parameter)
        {
            return Err(task_type_error("worker must have no explicit parameters"));
        }
        let destination = self.resolve_place(body, index, destination)?;
        self.ensure_vacant(&destination)?;
        let activation = self.make_activation(target.id, bindings)?;
        let environment = self
            .storage
            .allocate_root(self.storage.cell(worker).unwrap().ty)?;
        self.storage.mark_live(environment)?;
        let owned = self.task_place(environment)?;
        self.move_place(&self.task_place(worker)?, &owned, span)?;
        let environment_parameter = activation.locals[environment_local.index()];
        self.storage.mark_live(environment_parameter)?;
        self.borrow_place(
            &self.task_place(environment)?,
            RefMode::Exclusive,
            &self.task_place(environment_parameter)?,
            span,
        )?;
        let id = activation.id;
        self.storage.put(destination.cell, RuntimeValue::Task(id))?;
        self.tasks.next_worker = self.tasks.next_worker.wrapping_add(1);
        self.tasks.entries.insert(
            id,
            Task {
                worker: self.tasks.next_worker,
                state: TaskState::Runnable,
                cancelled: false,
                stack: vec![activation],
                child: Some(Child {
                    owner: self.activations[index].id,
                    spawn_site: (body.id, self.activations[index].point),
                    environment,
                    waiter: None,
                }),
            },
        );
        self.tasks.ready.push_back(id);
        self.activations[index].point = ProgramPoint::new(continuation, 0);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn join_task(
        &mut self,
        index: usize,
        body: &TypedBody,
        arguments: &[crate::mir::CallArgument],
        destination: PlaceId,
        continuation: BlockId,
        span: Span,
    ) -> ExecResult<()> {
        let [arg] = arguments else {
            return Err(task_type_error("join requires one task"));
        };
        let local = arg
            .operand
            .as_local()
            .ok_or_else(|| task_type_error("join requires a task handle"))?;
        let handle = self.local_cell(index, local)?;
        let id = match self.storage.value(handle)? {
            RuntimeValue::Task(id) => *id,
            _ => return Err(task_type_error("join expects a task handle")),
        };
        let current = self.current_task();
        let task = self
            .tasks
            .entries
            .get_mut(&id)
            .ok_or_else(|| task_type_error("task has already been joined"))?;
        let TaskState::Completed(result) = task.state else {
            let child = task
                .child
                .as_mut()
                .ok_or_else(|| task_type_error("cannot join the root task"))?;
            if child.waiter.replace(current).is_some() {
                return Err(task_type_error("task already has a joiner"));
            }
            self.tasks.entries.get_mut(&current).unwrap().state = TaskState::Waiting(id);
            return Ok(());
        };
        let destination = self.resolve_place(body, index, destination)?;
        self.take_operand_value(index, arg.operand, destination.allocation, span)?;
        if self
            .storage
            .cell(result)
            .is_some_and(|cell| cell.is_present())
        {
            self.move_place(&self.task_place(result)?, &destination, span)?;
        } else {
            self.install_unit_result(&destination, span)?;
        }
        self.release_task_storage(result, span)?;
        self.tasks.entries.remove(&id);
        self.activations[index].point = ProgramPoint::new(continuation, 0);
        Ok(())
    }

    fn release_task_storage(&mut self, cell: CellId, span: Span) -> ExecResult<()> {
        let allocation = self.storage.cell(cell).unwrap().allocation;
        self.cleanup_cell(
            cell,
            CleanupReason::Return,
            true,
            false,
            &BTreeSet::new(),
            span,
        )?;
        self.storage.release_allocation(allocation);
        Ok(())
    }

    pub(super) fn complete_task(&mut self, body: &TypedBody, result: CellId) -> ExecResult<Step> {
        let current = self.current_task();
        let mut activation = self
            .activations
            .pop()
            .expect("returning task has an activation");
        // The task owns its result cell until join moves it to the parent.
        activation.locals[body.return_local.index()] = CellId::from_u64(u64::MAX);
        self.release_activation(activation)?;
        let task = self.tasks.entries.get_mut(&current).unwrap();
        let child = task.child.as_mut().unwrap();
        task.state = TaskState::Completed(result);
        let environment = child.environment;
        if let Some(waiter) = child.waiter.take() {
            self.tasks.entries.get_mut(&waiter).unwrap().state = TaskState::Runnable;
            self.tasks.ready.push_back(waiter);
        }
        self.release_task_storage(environment, Span::synthetic())?;
        Ok(Step::Continue)
    }

    pub(super) fn cancel_intrinsic(
        &mut self,
        kind: IntrinsicKind,
        index: usize,
        arguments: &[crate::mir::CallArgument],
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        if kind == IntrinsicKind::RequestCancel {
            let [arg] = arguments else {
                return Err(task_type_error("request_cancel requires one task"));
            };
            let reference = self.take_reference_argument(index, arg, span)?;
            let RuntimeValue::Task(id) = self.storage.value(reference.target_cell)? else {
                return Err(task_type_error("request_cancel expects a task reference"));
            };
            let task = self
                .tasks
                .entries
                .get_mut(id)
                .ok_or_else(|| task_type_error("unknown task"))?;
            task.cancelled = true;
            self.end_reference(reference.holder, &reference.loans);
        } else {
            if !arguments.is_empty() {
                return Err(task_type_error("cancel_requested takes no arguments"));
            }
            let value = self.tasks.entries[&self.current_task()].cancelled;

            self.install_simple(destination, RuntimeValue::Bool(value), span)?;
        }
        Ok(())
    }
}

fn task_type_error(message: &str) -> InterpreterError {
    RuntimeError::new(RuntimeErrorKind::TypeMismatch, message).into()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_join_cycle_stalls_without_releasing_either_task() {
        let a = ActivationId::from_u64(1);
        let b = ActivationId::from_u64(2);
        let mut tasks = Tasks::default();
        tasks.start_root(a);
        tasks.start_root(b);
        tasks.entries.get_mut(&a).unwrap().state = TaskState::Waiting(b);
        tasks.entries.get_mut(&b).unwrap().state = TaskState::Waiting(a);
        assert!(matches!(
            tasks.schedule(&mut Vec::new()),
            Err(InterpreterError::Stalled)
        ));
        assert_eq!(tasks.entries[&a].state, TaskState::Waiting(b));
        assert_eq!(tasks.entries[&b].state, TaskState::Waiting(a));
    }
}
