//! Observe the Rust machine before each real instruction. The Lean cursor
//! executes the same instruction in the ordinary runtime, including calls.

mod inputs;
#[cfg(test)]
mod tests;

use crate::ids::{CellId, TypeId};
use crate::lean::abi::{self as lean, list, nat, Owned};
use crate::lean::callable;
use crate::lean::capture::{self, Captured};
use crate::runtime::{
    CellState, ExecutionLimit, ExecutionLimits, ExecutionOutcome, Machine, ResourceErrorKind,
    RuntimeProgram, RuntimeValue,
};
use crate::types::{RefMode, TypeKind, TypeSubstitution};
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, String>;

// Keep the original argument targets even after the entry moves or drops
// their references. Compare the current contents, including any vacancies.
enum Input {
    Cell(CellId),
    Slice { element: TypeId, cells: Vec<CellId> },
}

fn exclusive_inputs(machine: &Machine<'_>) -> Result<Vec<Input>> {
    let root = machine.activations().first().ok_or("missing entry frame")?;
    let mut inputs = Vec::new();
    for &cell in &root.locals {
        let Ok(RuntimeValue::Reference(r)) = machine.storage().value(cell) else {
            continue;
        };
        if r.mode != RefMode::Exclusive {
            continue;
        }
        inputs.push(match (&r.elements, r.element_ty) {
            (Some(cells), Some(element)) => Input::Slice {
                element,
                cells: cells.clone(),
            },
            (None, None) => Input::Cell(r.target.cell),
            _ => return Err("inconsistent argument target".into()),
        });
    }
    Ok(inputs)
}

/// Resolve source closure sites in the creator's type environment. A generic
/// function can use the same site with different concrete result types.
struct Identities<'a> {
    image: &'a Captured,
    aliases: BTreeMap<TypeId, BTreeMap<TypeSubstitution, TypeId>>,
}

impl<'a> Identities<'a> {
    fn new(image: &'a Captured) -> Self {
        Self {
            image,
            aliases: BTreeMap::new(),
        }
    }

    fn concrete(&mut self, m: &Machine<'_>, ty: TypeId, frame: usize) -> Result<TypeId> {
        let bindings = &m.activations()[frame].bindings;
        let aliases = self.aliases.entry(ty).or_default();
        if let Some(&id) = aliases.get(bindings) {
            return Ok(id);
        }
        // Use a scratch interner only for a previously unseen closure shape.
        // The machine can intern new instances during execution.
        let p = m.program();
        let id = callable::concrete_type(
            &mut m.types().clone(),
            &p.bodies,
            &p.signatures,
            ty,
            bindings,
        )?;
        aliases.insert(bindings.clone(), id);
        Ok(id)
    }

    fn body(&mut self, m: &Machine<'_>, index: usize) -> Result<usize> {
        let frame = &m.activations()[index];
        let missing = || format!("cannot match runtime specialization of {}", frame.body);
        let instances = self.image.indices.get(&frame.body).ok_or_else(missing)?;
        if let Some(&id) = instances.get(&frame.bindings) {
            return Ok(id);
        }
        let caller = index.checked_sub(1).ok_or_else(missing)?;
        let mut bindings = TypeSubstitution::new();
        for (param, ty) in frame.bindings.iter() {
            bindings.insert(param, self.concrete(m, ty, caller)?);
        }
        instances.get(&bindings).copied().ok_or_else(missing)
    }

    fn ty(&mut self, m: &Machine<'_>, ty: TypeId, frame: usize) -> Result<Owned<lean::Ty>> {
        if let Some(ty) = self.image.layouts.lookup(ty) {
            return Ok(ty);
        }
        let concrete = self.concrete(m, ty, frame)?;
        self.image
            .layouts
            .lookup(concrete)
            .ok_or_else(|| format!("unknown runtime type {ty}"))
    }
}

/// Number the reachable cells by their first occurrence. Start at the top
/// frame, visit all locals in declaration order, then follow outgoing edges.
/// Both runtimes can allocate cells freely without hiding alias differences.
#[derive(Default)]
struct Numbering {
    indices: BTreeMap<CellId, usize>,
    order: Vec<(CellId, usize)>,
    frame: usize,
}

impl Numbering {
    fn number(&mut self, id: CellId) -> Owned<lean::Nat> {
        let index = self.indices.entry(id).or_insert_with(|| {
            let index = self.order.len();
            self.order.push((id, self.frame));
            index
        });
        nat(*index)
    }

    fn fields(&mut self, cells: &[CellId]) -> lean::List<lean::Nat> {
        // The ABI builds lists from the tail. Assign indices before reversing.
        let ids: Vec<_> = cells.iter().map(|&id| self.number(id)).collect();
        list(ids.into_iter())
    }

    fn cell(
        &mut self,
        m: &Machine<'_>,
        ids: &mut Identities<'_>,
        id: CellId,
    ) -> Result<Owned<lean::Cell>> {
        if !m.storage().is_live(id) {
            return Ok(lean::dead());
        }
        let cell = m.storage().cell(id).ok_or("missing runtime cell")?;
        let CellState::Present(value) = &cell.state else {
            return Ok(lean::vacant());
        };
        Ok(match value {
            RuntimeValue::Unit => lean::scalar_cell(lean::value_unit()),
            RuntimeValue::Bool(b) => lean::scalar_cell(lean::value_bool((*b).into())),
            RuntimeValue::Integer(n) => lean::scalar_cell(lean::value_int(n.ty().into(), n.bits())),
            RuntimeValue::Float(n) => lean::scalar_cell(lean::value_float(n.ty().into(), n.bits())),
            RuntimeValue::Array(a) => lean::array_cell(
                ids.ty(m, a.element_ty, self.frame)?,
                nat(usize::try_from(a.capacity).map_err(|_| "capacity does not fit usize")?),
                self.fields(&a.elements),
            ),
            RuntimeValue::Box(b) => {
                lean::box_cell(ids.ty(m, b.payload_ty, self.frame)?, self.number(b.payload))
            }
            RuntimeValue::Closure {
                body,
                bindings,
                fields,
            } => {
                let layouts = &ids.image.layouts;
                let env = layouts.environments.identity(*body, bindings)?;
                // Moving a closure can widen its signature. The tag stays
                // in the same family but the slot can have another layout.
                let layout = layouts
                    .indices
                    .get(&cell.ty)
                    .or_else(|| layouts.indices.get(&env.signature))
                    .ok_or("missing closure layout")?;
                lean::aggregate_cell(nat(*layout), lean::tag(nat(env.tag)), self.fields(fields))
            }
            RuntimeValue::Aggregate(data) => {
                let layouts = &ids.image.layouts;
                let layout = if let Some(&layout) = layouts.indices.get(&cell.ty) {
                    layout
                } else {
                    let ty = ids.concrete(m, cell.ty, self.frame)?;
                    *layouts
                        .indices
                        .get(&ty)
                        .ok_or_else(|| format!("missing runtime layout for {ty}"))?
                };
                let tag = data
                    .shape
                    .variant()
                    .map_or_else(lean::no_tag, |id| lean::tag(nat(id.index())));
                lean::aggregate_cell(nat(layout), tag, self.fields(&data.components))
            }
            RuntimeValue::Reference(r) => {
                for &id in &r.loans {
                    let grant = m.loans().get(id).ok_or("missing loan")?;
                    if !grant.holders.contains(&r.holder) {
                        return Err("reference has no matching runtime holder".into());
                    }
                }
                match (&r.elements, &r.source, r.element_ty) {
                    (Some(cells), Some(source), Some(element)) => {
                        if r.length != Some(cells.len() as u64) || !source.matches(cells) {
                            return Err("invalid slice coordinates".into());
                        }
                        let stride =
                            usize::try_from(source.stride).map_err(|_| "invalid stride")?;
                        let lanes = source
                            .lanes
                            .map(usize::try_from)
                            .transpose()
                            .map_err(|_| "invalid lane count")?;
                        lean::slice_cell(
                            r.mode.into(),
                            ids.ty(m, element, self.frame)?,
                            nat(source.start),
                            nat(stride),
                            lanes.map_or_else(lean::no_tag, |n| lean::tag(nat(n))),
                            self.fields(cells),
                        )
                    }
                    (None, None, element) if r.length.is_none() => {
                        // A matrix element borrows one cell. Its descriptor
                        // records the element type without a slice range.
                        if let Some(ty) = element {
                            if !m.storage().cell(r.target.cell).is_some_and(|c| c.ty == ty) {
                                return Err("invalid matrix element type".into());
                            }
                        }
                        lean::reference_cell(r.mode.into(), self.number(r.target.cell))
                    }
                    _ => return Err("inconsistent sequence reference".into()),
                }
            }
            RuntimeValue::Atomic(_) => lean::atomic_cell(),
            RuntimeValue::Task(_) => lean::task_cell(),
            RuntimeValue::TaskGroup(_) => lean::task_group_cell(),
            RuntimeValue::GeneratorFrame { .. } => lean::generator_cell(),
            RuntimeValue::Shared(_) => lean::shared_cell(),
            RuntimeValue::Claim(_) => lean::claim_cell(),
            RuntimeValue::Matrix(_) => lean::matrix_cell(),
            RuntimeValue::RowView(_) => lean::row_view_cell(),
            RuntimeValue::ForeignHandle(bits) => lean::pointer_cell(*bits),
            // Literals expose their element cells through a shared slice.
            // The backing descriptor is never a first-class MIR value.
            RuntimeValue::Bytes(_) => return Err("unexpected byte literal descriptor".into()),
        })
    }

    fn updates(
        &mut self,
        m: &Machine<'_>,
        ids: &mut Identities<'_>,
        inputs: &[Input],
    ) -> Result<lean::List<lean::Cell>> {
        let updates = inputs
            .iter()
            .map(|input| match input {
                Input::Cell(id) => self.cell(m, ids, *id),
                Input::Slice { element, cells } => Ok(lean::buffer_cell(
                    ids.ty(m, *element, self.frame)?,
                    self.fields(cells),
                )),
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(list(updates.into_iter()))
    }

    fn storage(
        mut self,
        m: &Machine<'_>,
        ids: &mut Identities<'_>,
    ) -> Result<lean::List<lean::Cell>> {
        let mut cells = Vec::with_capacity(self.order.len());
        while let Some(&(id, frame)) = self.order.get(cells.len()) {
            self.frame = frame;
            cells.push(self.cell(m, ids, id)?);
        }
        Ok(list(cells.into_iter()))
    }
}

fn observe(
    m: &Machine<'_>,
    ids: &mut Identities<'_>,
    inputs: &[Input],
) -> Result<Owned<lean::Snapshot>> {
    let stack = m.activations();
    let mut frames = Vec::with_capacity(stack.len());
    let mut names = Numbering::default();
    for (i, a) in stack.iter().enumerate().rev() {
        names.frame = i;
        let mut frame = lean::frame(
            nat(ids.body(m, i)?),
            nat(a.point.block.index()),
            nat(a.point.operation as usize),
            names.fields(&a.locals),
        );
        if let Some(ret) = a.return_to {
            let caller = i
                .checked_sub(1)
                .and_then(|j| stack.get(j))
                .filter(|caller| ret.caller == caller.id && ret.continuation.operation == 0)
                .ok_or("invalid return continuation")?;
            let body = m.program().body(caller.body).ok_or("missing caller body")?;
            frame = lean::continuation(
                frame,
                capture::slot(body, ret.destination)?,
                nat(ret.continuation.block.index()),
            );
        }
        frames.push(frame);
    }
    let updates = names.updates(m, ids, inputs)?;
    Ok(lean::running(
        list(frames.into_iter()),
        updates,
        names.storage(m, ids)?,
    ))
}

fn returned(
    m: &Machine<'_>,
    inputs: &[Input],
    ids: &mut Identities<'_>,
) -> Result<Owned<lean::Snapshot>> {
    let a = m.activations().first().ok_or("missing return frame")?;
    let body = m.program().body(a.body).ok_or("missing return body")?;
    let mut names = Numbering::default();
    let result = a.locals[body.return_local.index()];
    let value = if m
        .storage()
        .cell(result)
        .is_some_and(|c| !c.is_present() && m.types().get(c.ty) == Some(&TypeKind::Void))
    {
        lean::scalar_cell(lean::value_unit())
    } else {
        names.cell(m, ids, result)?
    };
    let updates = names.updates(m, ids, inputs)?;
    Ok(lean::normal_exit(value, updates, names.storage(m, ids)?))
}

pub fn run(
    program: &mut RuntimeProgram,
    capture: Captured,
    args: Owned<lean::Arguments>,
    fuel: u32,
) -> Result<Owned<lean::Comparison>> {
    run_checked(program, &capture, args, fuel, |_, _| {})
}

fn run_checked(
    program: &mut RuntimeProgram,
    capture: &Captured,
    args: Owned<lean::Arguments>,
    fuel: u32,
    check: impl FnOnce(&ExecutionOutcome, &Machine<'_>),
) -> Result<Owned<lean::Comparison>> {
    let entry = capture.entry;
    let mut ids = Identities::new(capture);
    let initial = lean::begin_compare(capture.value.share(), args);
    if !initial.ready() {
        return Ok(lean::current(initial));
    }
    let args = inputs::arguments(&initial, program, entry)?;
    let mut cursor = Some(Ok::<_, String>(initial));
    let mut inputs = None;
    let mut machine = Machine::without_trace(
        program,
        ExecutionLimits::with_instruction_limit(fuel.into()),
    );
    let outcome = machine.execute_with_inputs(entry, &args, |m| {
        // The callback borrows the machine. Move the cursor into Lean for
        // this step and preserve a conversion failure until the run ends.
        cursor = cursor.take().map(|prev| {
            prev.and_then(|c| {
                if !c.ready() {
                    return Ok(c);
                }
                let inputs = match &mut inputs {
                    Some(inputs) => inputs,
                    slot @ None => slot.insert(exclusive_inputs(m)?),
                };
                let snapshot = observe(m, &mut ids, inputs)?;
                Ok(lean::compare_step(c, snapshot))
            })
        });
    });
    let cursor = cursor.ok_or("missing comparison state")??;
    check(&outcome, &machine);
    if !cursor.ready() {
        return Ok(lean::current(cursor));
    }
    let inputs = match inputs {
        Some(inputs) => inputs,
        None => exclusive_inputs(&machine)?,
    };
    let mut stop = || -> Result<_> {
        let top = machine
            .activations()
            .last()
            .ok_or("execution stopped outside a function")?;
        Ok((
            nat(ids.body(&machine, machine.activations().len() - 1)?),
            nat(top.point.block.index()),
            nat(top.point.operation as usize),
        ))
    };
    let final_state = match outcome {
        ExecutionOutcome::Returned { .. } => returned(&machine, &inputs, &mut ids)?,
        ExecutionOutcome::Aborted { reason, .. } => {
            let (body, block, op) = stop()?;
            lean::aborted(body, block, op, reason.kind.into())
        }
        ExecutionOutcome::ResourceViolation { violation, .. } => {
            let ResourceErrorKind::FalseAssumption { kind, .. } = violation.kind else {
                return Err(format!("unexpected resource violation: {violation}"));
            };
            let (body, block, op) = stop()?;
            lean::false_assumption(body, block, op, kind.into())
        }
        ExecutionOutcome::Incomplete {
            limit: ExecutionLimit::Instructions,
            ..
        } => observe(&machine, &mut ids, &inputs)?,
        other => return Err(format!("unexpected entry outcome {other:?}")),
    };
    Ok(lean::compare_result(cursor, final_state))
}
