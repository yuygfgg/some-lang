//! Run the checked Rust entry with the same body numbering as Lean.
//! Compare before each real instruction, including the suspended callers.

mod inputs;
mod loans;
#[cfg(test)]
mod tests;

use crate::ids::{ActivationId, CellId, LoanInstanceId, TypeId};
use crate::lean::abi::{self as lean, list, nat, Owned};
use crate::lean::capture::{self, Captured};
use crate::lean::layout::Layouts;
use crate::runtime::{
    Activation, CellState, ExecutionLimit, ExecutionLimits, ExecutionOutcome, Machine,
    RuntimeProgram, RuntimeValue, Storage,
};
use crate::types::{RefMode, TypeInterner, TypeKind};
use loans::{Grant, Owner};
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, String>;

// An exclusive argument becomes a private slot in the callee. Rust writes
// the original cell directly. Keep that cell's old value visible only in
// the suspended caller until the callee returns.
enum Referent {
    Cell(CellId),
    Slice {
        owner: Owner,
        start: usize,
        cells: Vec<CellId>,
        element: TypeId,
    },
}

impl Referent {
    fn cells(&self) -> &[CellId] {
        match self {
            Self::Cell(cell) => std::slice::from_ref(cell),
            Self::Slice { cells, .. } => cells,
        }
    }
}

struct Input {
    target: Referent,
    loan: LoanInstanceId,
}

struct FrameView {
    id: ActivationId,
    inputs: Vec<Input>,
    writes: Vec<Owned<lean::Loan>>,
    before: BTreeMap<CellId, Option<Owned<lean::Value>>>,
    // A live child can retain its parent's region after the holder dies.
    grants: BTreeMap<LoanInstanceId, Grant>,
}

impl FrameView {
    fn enter(a: &Activation, m: &Machine<'_>, caller: Option<&Self>) -> Result<Self> {
        let mut inputs = Vec::new();
        let mut writes = Vec::new();
        for &cell in &a.locals {
            let Ok(RuntimeValue::Reference(r)) = m.storage().value(cell) else {
                continue;
            };
            if r.mode != RefMode::Exclusive {
                continue;
            }
            let &[loan] = r.loans.as_slice() else {
                return Err("expected a single exclusive argument loan".into());
            };
            let target = match (&r.elements, &r.source, r.element_ty) {
                (Some(cells), Some(source), Some(element)) => Referent::Slice {
                    owner: Owner::slice(m.storage(), r, source.slot),
                    start: source.start,
                    cells: cells.clone(),
                    element,
                },
                (None, None, None) => Referent::Cell(r.target.cell),
                _ => return Err("inconsistent argument target".into()),
            };
            if let Some(caller) = caller {
                let write = caller.grants.get(&loan).ok_or("missing caller grant")?;
                writes.push(write.value.share());
            }
            inputs.push(Input { target, loan });
        }
        Ok(Self {
            id: a.id,
            inputs,
            writes,
            before: BTreeMap::new(),
            grants: BTreeMap::new(),
        })
    }
}

struct Snapshot<'a> {
    storage: &'a Storage,
    types: &'a TypeInterner,
    loans: &'a crate::runtime::LoanStore,
    roots: &'a [CellId],
    layouts: &'a Layouts,
    inputs: &'a [Input],
    grants: &'a mut BTreeMap<LoanInstanceId, Grant>,
    child: Option<&'a FrameView>,
}

impl<'a> Snapshot<'a> {
    fn new(
        m: &'a Machine<'_>,
        a: &'a Activation,
        layouts: &'a Layouts,
        inputs: &'a [Input],
        grants: &'a mut BTreeMap<LoanInstanceId, Grant>,
        child: Option<&'a FrameView>,
    ) -> Self {
        Self {
            storage: m.storage(),
            types: m.types(),
            loans: m.loans(),
            roots: &a.locals,
            layouts,
            inputs,
            grants,
            child,
        }
    }

    fn ty(&self, id: TypeId) -> Result<Owned<lean::Ty>> {
        self.layouts.lookup(id)
    }

    fn fields(&mut self, cells: &[CellId]) -> Result<Owned<lean::Fields>> {
        let mut fields = lean::fields_nil();
        for &child in cells.iter().rev() {
            fields = match self.value(child)? {
                Some(v) => lean::fields_present(v, fields),
                None => lean::fields_vacant(fields),
            };
        }
        Ok(fields)
    }

    fn value(&mut self, id: CellId) -> Result<Option<Owned<lean::Value>>> {
        if let Some(old) = self.child.and_then(|child| child.before.get(&id)) {
            return Ok(old.as_ref().map(Owned::share));
        }
        let cell = self.storage.cell(id).ok_or("missing runtime cell")?;
        let CellState::Present(value) = &cell.state else {
            return Ok(None);
        };
        Ok(Some(match value {
            RuntimeValue::Reference(r) => self.reference(r)?,
            RuntimeValue::Unit => lean::value_unit(),
            RuntimeValue::Bool(b) => lean::value_bool((*b).into()),
            RuntimeValue::Integer(n) => lean::value_int(n.ty().into(), n.bits()),
            RuntimeValue::Float(n) => lean::value_float(n.ty().into(), n.bits()),
            RuntimeValue::Array(a) => lean::value_array(
                self.ty(a.element_ty)?,
                nat(usize::try_from(a.capacity).map_err(|_| "capacity does not fit usize")?),
                self.fields(&a.elements)?,
            ),
            RuntimeValue::Box(b) => lean::value_box(
                self.ty(b.payload_ty)?,
                self.fields(std::slice::from_ref(&b.payload))?,
            ),
            RuntimeValue::Closure {
                body,
                bindings,
                fields,
            } => {
                let env = self.layouts.environments.identity(*body, bindings)?;
                let layout = self
                    .layouts
                    .indices
                    .get(&env.signature)
                    .ok_or("missing closure layout")?;
                lean::value_aggregate(nat(*layout), lean::tag(nat(env.tag)), self.fields(fields)?)
            }
            RuntimeValue::Aggregate(data) => {
                let layout = *self
                    .layouts
                    .indices
                    .get(&cell.ty)
                    .ok_or("missing runtime layout")?;
                let tag = data
                    .shape
                    .variant()
                    .map_or_else(lean::no_tag, |id| lean::tag(nat(id.index())));
                lean::value_aggregate(nat(layout), tag, self.fields(&data.components)?)
            }
            other => return Err(format!("unsupported runtime value {other:?}")),
        }))
    }

    fn referent(&mut self, target: &Referent) -> Result<Owned<lean::Slot>> {
        match target {
            Referent::Cell(cell) => self.slot(*cell),
            Referent::Slice { element, cells, .. } => Ok(lean::present(lean::buffer(
                self.ty(*element)?,
                self.fields(cells)?,
            ))),
        }
    }

    fn slot(&mut self, cell: CellId) -> Result<Owned<lean::Slot>> {
        if !self.storage.is_live(cell) {
            return Ok(lean::dead());
        }
        Ok(self.value(cell)?.map_or_else(lean::vacant, lean::present))
    }
}

fn body_number(ids: &capture::Instances, frame: &Activation) -> Result<usize> {
    ids.get(&frame.body)
        .and_then(|bindings| bindings.get(&frame.bindings))
        .copied()
        .ok_or_else(|| format!("cannot match runtime specialization of {}", frame.body))
}

fn observe(
    m: &Machine<'_>,
    ids: &capture::Instances,
    layouts: &Layouts,
    views: &mut Vec<FrameView>,
) -> Result<Owned<lean::Status>> {
    let stack = m.activations();
    let active = stack.last().ok_or("missing active frame")?;
    views.truncate(stack.len());
    let entering = views.len() < stack.len();
    if entering {
        views.push(FrameView::enter(active, m, views.last())?);
    }
    let mut callers = Vec::new();
    let mut top = None;
    for (i, a) in stack.iter().enumerate().rev() {
        let (older, younger) = views.split_at_mut(i + 1);
        let view = &mut older[i];
        if view.id != a.id {
            return Err("unexpected activation replacement".into());
        }
        view.grants.retain(|&id, _| m.loans().get(id).is_some());
        let mut snapshot = Snapshot::new(
            m,
            a,
            layouts,
            &view.inputs,
            &mut view.grants,
            younger.first(),
        );
        let mut locals = a
            .locals
            .iter()
            .map(|&cell| snapshot.slot(cell))
            .collect::<Result<Vec<_>>>()?;
        for input in &view.inputs {
            if entering && a.id == active.id {
                for &cell in input.target.cells() {
                    view.before.insert(cell, snapshot.value(cell)?);
                }
            }
            locals.push(snapshot.referent(&input.target)?);
        }
        let frame = lean::frame(
            nat(body_number(ids, a)?),
            nat(a.point.block.index()),
            nat(a.point.operation as usize),
            list(locals.into_iter()),
        );
        if let Some(child) = younger.first() {
            let ret = stack[i + 1]
                .return_to
                .filter(|r| r.caller == a.id && r.continuation.operation == 0)
                .ok_or("invalid return continuation")?;
            let body = m.program().body(a.body).ok_or("missing caller body")?;
            callers.push(lean::caller(
                frame,
                capture::slot(body, ret.destination)?,
                nat(ret.continuation.block.index()),
                list(child.writes.iter().map(Owned::share)),
            ));
        } else {
            top = Some(frame);
        }
    }
    Ok(lean::running(
        top.ok_or("missing top frame")?,
        list(callers.into_iter()),
    ))
}

fn returned(
    m: &Machine<'_>,
    view: &mut FrameView,
    layouts: &Layouts,
) -> Result<Owned<lean::Status>> {
    let a = m.activations().first().ok_or("missing return frame")?;
    let body = m.program().body(a.body).ok_or("missing return body")?;
    let mut snapshot = Snapshot::new(m, a, layouts, &view.inputs, &mut view.grants, None);
    let result = a.locals[body.return_local.index()];
    let value = match snapshot.value(result)? {
        Some(v) => v,
        None if m
            .storage()
            .cell(result)
            .is_some_and(|c| m.types().get(c.ty) == Some(&TypeKind::Void)) =>
        {
            lean::value_unit()
        }
        None => return Err("missing return value".into()),
    };
    let slots = view
        .inputs
        .iter()
        .map(|input| snapshot.referent(&input.target))
        .collect::<Result<Vec<_>>>()?;
    Ok(lean::normal_exit(value, list(slots.into_iter())))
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
    let indices = &capture.indices;
    let layouts = &capture.layouts;
    let initial = lean::begin_compare(lean::sequential(capture.value.share()).result()?, args);
    if !initial.ready() {
        return Ok(lean::current(initial));
    }
    let args = inputs::arguments(&initial, program, entry)?;
    let mut cursor = Some(Ok(initial));
    let mut frames = Vec::new();
    let mut machine = Machine::without_trace(
        program,
        ExecutionLimits::with_instruction_limit(fuel.into()),
    );
    let outcome = machine.execute_with_inputs(entry, &args, |m| {
        // The callback borrows the machine. Move the cursor into Lean for
        // this step and preserve a conversion failure until the run ends.
        cursor = cursor.take().map(|prev| {
            prev.and_then(|c| {
                observe(m, indices, layouts, &mut frames).map(|s| lean::compare_step(c, s))
            })
        });
    });
    let cursor = cursor.ok_or("missing comparison state")??;
    check(&outcome, &machine);
    let final_state = match outcome {
        ExecutionOutcome::Returned { .. } => returned(
            &machine,
            frames.first_mut().ok_or("missing root frame")?,
            layouts,
        )?,

        ExecutionOutcome::Aborted { reason, .. } => {
            let top = machine
                .activations()
                .last()
                .ok_or("abort outside a function")?;
            lean::aborted(
                nat(body_number(indices, top)?),
                nat(top.point.block.index()),
                nat(top.point.operation as usize),
                reason.kind.into(),
            )
        }
        ExecutionOutcome::Incomplete {
            limit: ExecutionLimit::Instructions,
            ..
        } => observe(&machine, indices, layouts, &mut frames)?,
        other => return Err(format!("unexpected entry outcome {other:?}")),
    };
    Ok(lean::compare_result(cursor, final_state))
}
