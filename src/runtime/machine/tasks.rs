//! Cooperative task scheduling, child environments and completion ownership.

use super::*;
use crate::ids::TaskGroupId;
use crate::mir::CallArgument;
use std::collections::VecDeque;

/// Concrete state of one task at an instruction boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TaskState {
    Runnable,
    Waiting(ActivationId),
    WaitingGroup(TaskGroupId),
    WaitingForeign,
    Completed(CellId),
}

struct Task {
    #[cfg(unix)]
    lane: Option<usize>,
    #[cfg(unix)]
    affinity: Option<usize>,
    #[cfg(unix)]
    budget: u8,
    stack: Vec<Activation>,
    state: TaskState,
    cancelled: bool,
    child: Option<Child>,
}

impl Task {
    fn runnable(stack: Vec<Activation>, child: Option<Child>) -> Self {
        Self {
            #[cfg(unix)]
            lane: None,
            #[cfg(unix)]
            affinity: None,
            #[cfg(unix)]
            budget: CALL_BUDGET,
            stack,
            state: TaskState::Runnable,
            cancelled: false,
            child,
        }
    }
}

struct Child {
    spawn_site: (BodyId, ProgramPoint),
    environment: CellId,
    completion: Completion,
}

enum Completion {
    Handle {
        owner: ActivationId,
        waiter: Option<ActivationId>,
    },
    Group(TaskGroupId),
}

struct TaskGroup {
    owner: ActivationId,
    parent: ActivationId,
    site: (BodyId, ProgramPoint),
    // Validation observes enrollment even after the last child has left.
    // Repeated visits to a site share one entry.
    enrolled: BTreeSet<(BodyId, ProgramPoint)>,
    active: usize,
}

#[derive(Default)]
pub(super) struct Tasks {
    pub(super) current: Option<ActivationId>,
    ready: VecDeque<ActivationId>,
    // A helper can consume a handle created by an ancestor. Keep the count
    // with the creating activation even if the handle moves to another task.
    outstanding: BTreeMap<ActivationId, usize>,
    groups: BTreeMap<TaskGroupId, TaskGroup>,
    next_group: IdCounter<TaskGroupId>,
    #[cfg(unix)]
    lanes: HostLanes,
    entries: BTreeMap<ActivationId, Task>,
}

impl Tasks {
    pub(super) fn start_root(&mut self, id: ActivationId) {
        self.current = Some(id);
        self.entries.insert(id, Task::runnable(Vec::new(), None));
        #[cfg(unix)]
        if let Some(owner) = self.lanes.owners.first_mut() {
            *owner = Some(id);
            self.entries.get_mut(&id).unwrap().lane = Some(0);
        }
    }

    fn wake(&mut self, id: ActivationId) {
        let task = self.entries.get_mut(&id).unwrap();
        task.state = TaskState::Runnable;
        // The root keeps its lane across all waits. A synchronous foreign
        // call also keeps the caller's lane until it returns.
        #[cfg(unix)]
        if task.lane.is_some() {
            return;
        }
        self.ready.push_back(id);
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

    fn register(&mut self, owner: ActivationId) {
        *self.outstanding.entry(owner).or_default() += 1;
    }

    fn discharge(&mut self, owner: ActivationId) {
        let count = self
            .outstanding
            .get_mut(&owner)
            .expect("registered completion");
        *count -= 1;
        if *count == 0 {
            self.outstanding.remove(&owner);
        }
    }

    pub(super) fn check_owner_return(&self, owner: ActivationId) -> ExecResult<()> {
        if self.outstanding.contains_key(&owner) {
            return Err(InterpreterError::Resource(ResourceError::new(
                ResourceErrorKind::ExternalSurvivor,
                "return leaves a task or task group unjoined",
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
        let next = self.ready.pop_front().unwrap();
        if self.entries[&id].state == TaskState::Runnable {
            self.ready.push_back(id);
        }
        self.dispatch(next, active);
        Ok(())
    }

    fn dispatch(&mut self, next: ActivationId, active: &mut Vec<Activation>) {
        let id = self.current.unwrap();
        let old = self.entries.get_mut(&id).unwrap();
        if matches!(old.state, TaskState::Completed(_))
            && matches!(
                old.child.as_ref().map(|c| &c.completion),
                Some(Completion::Group(_))
            )
        {
            debug_assert!(active.is_empty());
            self.entries.remove(&id);
        } else {
            old.stack = std::mem::take(active);
        }
        *active = std::mem::take(&mut self.entries.get_mut(&next).unwrap().stack);
        self.current = Some(next);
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

/// The host reserves lane zero for the root and lanes 1..=workers for
/// children. The interpreter steps one lane at a time. A child occupies a
/// lane until it parks, exhausts its budget or completes. Only unassigned
/// tasks enter the ready queue.
#[cfg(unix)]
#[derive(Default)]
struct HostLanes {
    owners: Vec<Option<ActivationId>>,
    next: usize,
}

#[cfg(unix)]
const CALL_BUDGET: u8 = 64;

#[cfg(unix)]
impl Tasks {
    pub(super) fn attach_host(&mut self, workers: usize) {
        self.lanes.owners = vec![None; workers + 1];
    }

    pub(super) fn worker(&self, task: ActivationId) -> usize {
        self.entries[&task]
            .lane
            .expect("running task has a C host lane")
    }

    pub(super) fn pin(&mut self, task: ActivationId) {
        let lane = self.worker(task);
        self.entries.get_mut(&task).unwrap().affinity = Some(lane);
    }

    pub(super) fn wait_foreign(&mut self) {
        self.entries.get_mut(&self.current.unwrap()).unwrap().state = TaskState::WaitingForeign;
    }

    pub(super) fn wake_foreign(&mut self, id: ActivationId) {
        debug_assert_eq!(self.entries[&id].state, TaskState::WaitingForeign);
        self.wake(id);
    }

    pub(super) fn release_worker(&mut self, task: ActivationId) {
        let entry = self.entries.get_mut(&task).unwrap();
        if entry.lane == Some(0) {
            return;
        }
        entry.budget = CALL_BUDGET;
        if let Some(lane) = entry.lane.take() {
            debug_assert_eq!(self.lanes.owners[lane], Some(task));
            self.lanes.owners[lane] = None;
        }
    }

    /// Even an immediately ready operation spends one unit. A pending
    /// operation releases its lane through the normal wait protocol.
    pub(super) fn spend_budget(&mut self) {
        let current = self.current.unwrap();
        let task = self.entries.get_mut(&current).unwrap();
        if task.lane == Some(0) || task.state != TaskState::Runnable {
            return;
        }
        task.budget -= 1;
        if task.budget != 0 {
            return;
        }
        task.budget = CALL_BUDGET;
        if self.eligible(self.worker(current)).is_some() {
            self.release_worker(current);
            self.ready.push_back(current);
        }
    }

    fn eligible(&self, lane: usize) -> Option<usize> {
        self.ready
            .iter()
            .position(|id| self.entries[id].affinity.is_none_or(|bound| bound == lane))
    }

    fn acquire(&mut self, lane: usize) -> Option<ActivationId> {
        if let Some(owner) = self.lanes.owners[lane] {
            return (self.entries[&owner].state == TaskState::Runnable).then_some(owner);
        }
        let index = self.eligible(lane)?;
        let task = self.ready.remove(index).unwrap();
        self.entries.get_mut(&task).unwrap().lane = Some(lane);
        self.lanes.owners[lane] = Some(task);
        Some(task)
    }

    pub(super) fn schedule_available(&mut self, active: &mut Vec<Activation>) -> bool {
        let current = self.current.unwrap();
        if matches!(
            self.entries[&current].state,
            TaskState::Waiting(_) | TaskState::WaitingGroup(_) | TaskState::Completed(_)
        ) {
            self.release_worker(current);
        }
        let lanes = self.lanes.owners.len();
        for _ in 0..lanes {
            let lane = self.lanes.next;
            self.lanes.next = (lane + 1) % lanes;
            if let Some(next) = self.acquire(lane) {
                if next != current {
                    self.dispatch(next, active);
                }
                return true;
            }
        }
        false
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

    /// The MIR site that created a group, including an empty group.
    pub fn task_group_site(&self, group: TaskGroupId) -> Option<(BodyId, ProgramPoint)> {
        self.tasks.groups.get(&group).map(|g| g.site)
    }

    /// Distinct enrollment sites visited during this group's lifetime.
    pub fn enrolled_sites(
        &self,
        group: TaskGroupId,
    ) -> impl Iterator<Item = (BodyId, ProgramPoint)> + '_ {
        self.tasks
            .groups
            .get(&group)
            .into_iter()
            .flat_map(|g| g.enrolled.iter().copied())
    }

    pub(super) fn create_task_group(
        &mut self,
        index: usize,
        dest: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        let id = self
            .tasks
            .next_group
            .alloc()
            .map_err(|_| InterpreterError::Limit(ExecutionLimit::Identities))?;
        let owner = &self.activations[index];
        self.tasks.register(owner.id);
        self.tasks.groups.insert(
            id,
            TaskGroup {
                owner: owner.id,
                parent: self.current_task(),
                site: (owner.body, owner.point),
                enrolled: BTreeSet::new(),
                active: 0,
            },
        );
        self.install_simple(dest, RuntimeValue::TaskGroup(id), span)
    }

    fn enroll(&mut self, index: usize, arg: &CallArgument, span: Span) -> ExecResult<TaskGroupId> {
        let group = self.take_reference_argument(index, arg, span)?;
        if group.mode != RefMode::Exclusive {
            return Err(task_type_error("spawn_in requires exclusive access"));
        }
        self.check_access(group.target_cell, true, &group.authority)?;
        let RuntimeValue::TaskGroup(id) = *self.storage.value(group.target_cell)? else {
            return Err(task_type_error("spawn_in requires a task group"));
        };
        self.end_reference(group.holder, &group.loans);
        let parent = self.current_task();
        let g = self
            .tasks
            .groups
            .get_mut(&id)
            .ok_or_else(|| task_type_error("closed task group"))?;
        if g.parent != parent {
            return Err(task_type_error("only the parent task can enroll children"));
        }
        let caller = &self.activations[index];
        g.enrolled.insert((caller.body, caller.point));
        g.active += 1;
        Ok(id)
    }

    /// Leave the operand live while parked. The last child wakes this call,
    /// which consumes the group on its second visit.
    pub(super) fn join_group(
        &mut self,
        index: usize,
        args: &[CallArgument],
        span: Span,
    ) -> ExecResult<bool> {
        let [arg] = args else {
            return Err(task_type_error("join_group requires one group"));
        };
        let local = arg
            .operand
            .as_local()
            .ok_or_else(|| task_type_error("missing task group"))?;
        let cell = self.local_cell(index, local)?;
        let RuntimeValue::TaskGroup(id) = *self.storage.value(cell)? else {
            return Err(task_type_error("join_group requires an owned task group"));
        };
        let current = self.current_task();
        let group = self
            .tasks
            .groups
            .get(&id)
            .ok_or_else(|| task_type_error("closed task group"))?;
        if group.parent != current {
            return Err(task_type_error("only the parent task can join the group"));
        }
        if group.active != 0 {
            self.tasks.entries.get_mut(&current).unwrap().state = TaskState::WaitingGroup(id);
            return Ok(false);
        }
        let owner = group.owner;
        self.take_intrinsic_argument(index, arg, span)?;
        self.tasks.groups.remove(&id);
        self.tasks.discharge(owner);
        Ok(true)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn spawn_task(
        &mut self,
        index: usize,
        body: &TypedBody,
        target: &CallTarget,
        arguments: &[CallArgument],
        destination: PlaceId,
        continuation: BlockId,
        span: Span,
    ) -> ExecResult<()> {
        let (arg, completion) = match (target, arguments) {
            (CallTarget::Spawn, [work]) => (
                work,
                Completion::Handle {
                    owner: self.activations[index].id,
                    waiter: None,
                },
            ),
            (CallTarget::SpawnIn, [group, work]) => {
                (work, Completion::Group(self.enroll(index, group, span)?))
            }
            _ => return Err(task_type_error("invalid spawn arguments")),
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
        let owned = self.root_place(environment)?;
        self.move_place(&self.root_place(worker)?, &owned, span)?;
        let environment_parameter = activation.locals[environment_local.index()];
        self.storage.mark_live(environment_parameter)?;
        self.borrow_place(
            &self.root_place(environment)?,
            RefMode::Exclusive,
            &self.root_place(environment_parameter)?,
            span,
        )?;
        let id = activation.id;
        match completion {
            Completion::Handle { owner, .. } => {
                self.storage.put(destination.cell, RuntimeValue::Task(id))?;
                self.tasks.register(owner);
            }
            Completion::Group(_) => self.install_unit_result(&destination, span)?,
        }
        let child = Child {
            completion,
            spawn_site: (body.id, self.activations[index].point),
            environment,
        };
        self.tasks
            .entries
            .insert(id, Task::runnable(vec![activation], Some(child)));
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
        let child = task
            .child
            .as_mut()
            .ok_or_else(|| task_type_error("cannot join the root task"))?;
        let Completion::Handle { owner, waiter } = &mut child.completion else {
            return Err(task_type_error(
                "group children cannot be joined individually",
            ));
        };
        let TaskState::Completed(result) = task.state else {
            if waiter.replace(current).is_some() {
                return Err(task_type_error("task already has a joiner"));
            }
            self.tasks.entries.get_mut(&current).unwrap().state = TaskState::Waiting(id);
            return Ok(());
        };
        let owner = *owner;
        let destination = self.resolve_place(body, index, destination)?;
        self.take_operand_value(index, arg.operand, destination.allocation, span)?;
        if self
            .storage
            .cell(result)
            .is_some_and(|cell| cell.is_present())
        {
            self.move_place(&self.root_place(result)?, &destination, span)?;
        } else {
            self.install_unit_result(&destination, span)?;
        }
        self.release_task_storage(result, span)?;
        self.tasks.entries.remove(&id);
        self.tasks.discharge(owner);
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
        let environment = self.tasks.entries[&current]
            .child
            .as_ref()
            .unwrap()
            .environment;
        self.release_task_storage(environment, Span::synthetic())?;
        let task = self.tasks.entries.get_mut(&current).unwrap();
        let child = task.child.as_mut().unwrap();
        task.state = TaskState::Completed(result);
        let waiter = match &mut child.completion {
            Completion::Handle { waiter, .. } => waiter.take(),
            Completion::Group(id) => {
                let id = *id;
                let group = self.tasks.groups.get_mut(&id).unwrap();
                group.active -= 1;
                let parent = group.parent;
                let waiting = group.active == 0
                    && self.tasks.entries[&parent].state == TaskState::WaitingGroup(id);
                self.release_task_storage(result, Span::synthetic())?;
                waiting.then_some(parent)
            }
        };
        if let Some(waiter) = waiter {
            self.tasks.wake(waiter);
        }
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

    #[cfg(unix)]
    #[test]
    fn the_root_keeps_lane_zero_across_waits_and_budget_checks() {
        let root = ActivationId::from_u64(1);
        let other = ActivationId::from_u64(2);
        let mut tasks = Tasks::default();
        tasks.attach_host(1);
        tasks.start_root(root);
        tasks
            .entries
            .insert(other, Task::runnable(Vec::new(), None));
        tasks.ready.push_back(other);
        for _ in 0..CALL_BUDGET {
            tasks.spend_budget();
        }
        assert_eq!(tasks.worker(root), 0);
        assert_eq!(tasks.ready, [other]);
        tasks.wait_foreign();
        tasks.release_worker(root);
        assert_eq!(tasks.acquire(0), None);
        tasks.wake_foreign(root);
        assert_eq!(tasks.acquire(0), Some(root));
        assert_eq!(tasks.acquire(1), Some(other));
    }

    #[cfg(unix)]
    fn running_child_and_ready_peer() -> (Tasks, ActivationId, ActivationId) {
        let current = ActivationId::from_u64(1);
        let other = ActivationId::from_u64(2);
        let mut tasks = Tasks::default();
        tasks.attach_host(2);
        tasks.start_root(ActivationId::from_u64(0));
        tasks.current = Some(current);
        for id in [current, other] {
            tasks.entries.insert(id, Task::runnable(Vec::new(), None));
            tasks.ready.push_back(id);
        }
        assert_eq!(tasks.acquire(1), Some(current));
        (tasks, current, other)
    }

    #[cfg(unix)]
    #[test]
    fn only_eligible_work_uses_the_expired_budget() {
        let (mut tasks, current, other) = running_child_and_ready_peer();
        tasks.entries.get_mut(&other).unwrap().affinity = Some(2);
        for _ in 0..CALL_BUDGET {
            tasks.spend_budget();
        }
        assert_eq!(tasks.worker(current), 1);
        assert_eq!(tasks.ready, [other]);
        tasks.entries.get_mut(&other).unwrap().affinity = None;
        for _ in 0..CALL_BUDGET {
            tasks.spend_budget();
        }
        assert_eq!(tasks.ready, [other, current]);
        assert_eq!(tasks.acquire(1), Some(other));
    }

    #[cfg(unix)]
    #[test]
    fn a_parked_task_can_change_lanes_until_a_foreign_call_pins_it() {
        let (mut tasks, current, other) = running_child_and_ready_peer();
        tasks.wait_foreign();
        // Synchronous C still owns lane 1. An async registration releases it.
        assert_eq!(tasks.acquire(1), None);
        tasks.release_worker(current);
        assert_eq!(tasks.acquire(1), Some(other));
        tasks.wake_foreign(current);
        assert_eq!(tasks.acquire(2), Some(current));
        tasks.pin(current);
        tasks.wait_foreign();
        tasks.release_worker(current);
        tasks.release_worker(other);
        tasks.wake_foreign(current);
        assert_eq!(tasks.acquire(1), None);
        assert_eq!(tasks.acquire(2), Some(current));
        assert!(tasks.ready.is_empty());
    }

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
