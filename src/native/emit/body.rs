use super::{
    llvm::{Abi::*, Block, Ir, Value},
    scalar, Module, Result,
};
use crate::ids::*;
use crate::mir::*;
use crate::types::{RefMode, TypeKind, TypeSubstitution};

#[path = "operation.rs"]
mod operation;
#[path = "place.rs"]
mod place;

#[derive(Clone, Copy)]
enum Slot {
    Cell(Value),
    Bits(Value),
}

impl Slot {
    fn read(self, ir: &mut Ir, take: bool) -> Value {
        match self {
            Self::Bits(slot) => ir.load_bits(slot),
            Self::Cell(cell) => {
                ir.call(if take { "rt_take_bits" } else { "rt_bits" }, I64, &[cell])
            }
        }
    }

    fn write(self, ir: &mut Ir, value: Value) {
        match self {
            Self::Bits(slot) => ir.store_bits(slot, value),
            Self::Cell(cell) => {
                ir.call("rt_scalar", Void, &[cell, value]);
            }
        }
    }

    fn transfer(self, ir: &mut Ir, src: Self, take: bool) {
        if let (Self::Cell(dst), Self::Cell(src)) = (self, src) {
            ir.call(if take { "rt_move" } else { "rt_copy" }, Void, &[dst, src]);
        } else {
            let bits = src.read(ir, take);
            self.write(ir, bits);
        }
    }
}

pub(super) struct Function<'m, 'a> {
    module: &'m mut Module<'a>,
    body: &'a TypedBody,
    bindings: Vec<(GenericParamId, TypeId)>,
    substitution: TypeSubstitution,
    func: Value,
    entry: Block,
    done: Block,
    suspended: Option<Block>,
    blocks: Vec<Block>,
    locals: Vec<Slot>,
    scratch: Vec<Value>,
    next_scratch: usize,
    args: Value,
}

impl<'m, 'a> Function<'m, 'a> {
    pub fn new(
        module: &'m mut Module<'a>,
        body: &'a TypedBody,
        bindings: &[(GenericParamId, TypeId)],
        func: Value,
    ) -> Self {
        module.debug.clear(module.ir.builder);
        let ir = &module.ir;
        let entry = ir.block(func, "entry");
        ir.position(entry);
        let args = ir.array_slot(argument_capacity(
            body,
            &module.checked.program.cleanup_sets,
        ));
        let blocks = body
            .iter_blocks()
            .map(|(id, _)| ir.block(func, &format!("bb{}", id.index())))
            .collect();
        let done = ir.block(func, "return");
        let suspended = (body.kind == BodyKind::Generator).then(|| ir.block(func, "yield"));
        Self {
            module,
            body,
            func,
            entry,
            done,
            suspended,
            blocks,
            locals: vec![],
            scratch: vec![],
            next_scratch: 0,
            args,
            bindings: bindings.to_vec(),
            substitution: TypeSubstitution::from_pairs(bindings.iter().copied()),
        }
    }
    fn local(&self, id: LocalId) -> Value {
        match self.locals[id.index()] {
            Slot::Cell(cell) => cell,
            Slot::Bits(_) => unreachable!("address requested for an unaddressed scalar"),
        }
    }
    fn slot(&mut self, id: PlaceId) -> Result<Slot> {
        let place = &self.body.places[id];
        if place.is_direct() {
            Ok(self.locals[place.base.index()])
        } else {
            Ok(Slot::Cell(self.place(id)?.0))
        }
    }
    fn concrete(&mut self, ty: TypeId) -> TypeId {
        self.module.types.substitute(ty, &self.substitution)
    }
    fn out(&self) -> Value {
        self.module
            .ir
            .param(self.func, u32::from(self.suspended.is_some()))
    }
    fn frame(&self) -> Value {
        self.module.ir.param(self.func, 0)
    }
    // MIR operands and projected slice ranges need storage only within their instruction.
    fn scratch(&mut self) -> Value {
        let index = self.next_scratch;
        self.next_scratch += 1;
        if index == self.scratch.len() {
            let cell = self.module.ir.setup_in(self.entry, |ir| ir.cell_slot());
            self.scratch.push(cell);
        }
        self.scratch[index]
    }
    fn argv(&mut self, values: &[Value]) -> Value {
        if values.is_empty() {
            return self.module.ir.null();
        }
        self.module.ir.store_array(self.args, values);
        self.args
    }
    fn invoke_callable(
        &mut self,
        site: CallSiteId,
        target: Value,
        out: Value,
        env: Value,
        args: Value,
    ) {
        let proved = self
            .module
            .no_park_calls
            .get(&self.body.id)
            .is_some_and(|sites| sites.contains(&site));
        let gate = if proved {
            "sl_on_worker_stack"
        } else {
            "sl_call_on_stacklet"
        };
        self.module.ir.call(gate, Void, &[out, env, args, target]);
    }
    fn allocate_locals(&mut self) {
        // A scalar with observable storage identity needs an addressable cell.
        // Generator locals also retain their frame representation across yields.
        let mut addressed = vec![false; self.body.locals.len()];
        for (_, block) in self.body.iter_blocks() {
            for op in &block.operations {
                if let OperationKind::Borrow { source, .. } = op.kind {
                    addressed[self.body.places[source].base.index()] = true;
                }
            }
            if matches!(block.terminator.kind, TerminatorKind::Call { target: CallTarget::Direct(id), .. } if self.module.scalars.contains_key(&id))
            {
                continue;
            }
            visit_terminator_places(&block.terminator.kind, &mut |p| {
                addressed[self.body.places[p].base.index()] = true;
            });
        }
        let mut param = 0;
        for (id, decl) in self.body.iter_locals() {
            let slot = if self.suspended.is_some() {
                let ir = &mut self.module.ir;
                Slot::Cell(ir.call(
                    "sl_frame_local",
                    Ptr,
                    &[ir.param(self.func, 0), ir.i32(id.index())],
                ))
            } else {
                let ty = self.concrete(decl.ty);
                let ir = &mut self.module.ir;
                let slot = if !addressed[id.index()]
                    && matches!(
                        self.module.types.resolve(ty),
                        TypeKind::Integer(_) | TypeKind::Float(_) | TypeKind::Bool
                    ) {
                    Slot::Bits(ir.bits_slot())
                } else {
                    let cell = ir.cell_slot();
                    if decl.role == LocalRole::Environment {
                        ir.call("rt_ref", Void, &[cell, ir.param(self.func, 1)]);
                    }
                    Slot::Cell(cell)
                };
                if decl.role == LocalRole::Parameter {
                    let src = ir.array_get(ir.param(self.func, 2), param);
                    slot.transfer(ir, Slot::Cell(src), true);
                    param += 1;
                }
                slot
            };
            self.locals.push(slot);
        }
    }
    pub fn emit(mut self) -> Result<()> {
        self.module
            .debug
            .function(self.func, self.body.id, self.module.checked);
        self.module.ir.position(self.entry);
        self.allocate_locals();
        for (id, block) in self.body.iter_blocks() {
            self.module.ir.position(self.blocks[id.index()]);
            for op in &block.operations {
                self.next_scratch = 0;
                self.module.debug.location(
                    self.module.ir.builder,
                    op.source.primary,
                    self.module.checked,
                );
                self.operation(&op.kind)?;
            }
            self.next_scratch = 0;
            self.module.debug.location(
                self.module.ir.builder,
                block.terminator.source.primary,
                self.module.checked,
            );
            self.terminator(&block.terminator)?;
        }
        self.module.debug.clear(self.module.ir.builder);
        for (block, yielded) in [(Some(self.done), false), (self.suspended, true)] {
            let Some(block) = block else { continue };
            self.module.ir.position(block);
            for &cell in &self.scratch {
                self.module.ir.call("rt_drop", Void, &[cell]);
            }
            if self.suspended.is_none() {
                for slot in self.locals.iter().rev() {
                    if let Slot::Cell(cell) = *slot {
                        self.module.ir.call("rt_drop", Void, &[cell]);
                    }
                }
                self.module.ir.ret(None);
            } else {
                self.module
                    .ir
                    .ret(Some(self.module.ir.i32(usize::from(yielded))));
            }
        }
        self.module.ir.position(self.entry);
        let entry = self.blocks[self.body.entry.index()];
        if self.suspended.is_none() {
            self.module.ir.br(entry);
        } else {
            let layout = &self.module.checked.program.frame_layouts[&self.body.id];
            let mut cases = vec![(layout.constructor_entry.index(), entry)];
            cases.extend(
                layout
                    .states
                    .iter()
                    .enumerate()
                    .filter_map(|(id, s)| s.resume_block.map(|b| (id, self.blocks[b.index()])))
                    .filter(|(i, _)| *i != layout.constructor_entry.index()),
            );
            let state = self.module.ir.call("sl_frame_state", I32, &[self.frame()]);
            self.module.ir.switch(state, self.done, &cases);
        }
        Ok(())
    }
    fn call_scalar(&mut self, id: BodyId, args: &[CallArgument], dst: Slot) -> Result<()> {
        self.module.instance(id, vec![])?;
        let body = self.module.bodies[&id];
        let callee = scalar::declare(self.module, body);
        let params = body
            .iter_locals()
            .filter(|(_, l)| l.role == LocalRole::Parameter);
        let mut values = Vec::with_capacity(args.len());
        for (arg, (_, param)) in args.iter().zip(params) {
            let ty = scalar::scalar_type(self.module, param.ty);
            let value = match arg.operand {
                Operand::Local(id) => match self.locals[id.index()] {
                    Slot::Cell(cell) => ty.take_cell(&mut self.module.ir, cell),
                    Slot::Bits(slot) => {
                        ty.decode_bits(&self.module.ir, self.module.ir.load_bits(slot))
                    }
                },
                constant => {
                    let bits = self.bits(constant)?;
                    ty.decode_bits(&self.module.ir, bits)
                }
            };
            values.push(value);
        }
        let ty = scalar::scalar_type(self.module, body.locals[body.return_local].ty);
        let ir = &mut self.module.ir;
        let result = ir.invoke(callee, &values);
        let bits = ty.bits(ir, result);
        dst.write(ir, bits);
        Ok(())
    }
    fn terminator(&mut self, term: &Terminator) -> Result<()> {
        use TerminatorKind::*;
        match &term.kind {
            Goto(b) => self.module.ir.br(self.blocks[b.index()]),
            Branch {
                condition,
                then_block,
                else_block,
            } => {
                let v = self.bits(*condition)?;
                self.module.ir.cond(
                    v,
                    self.blocks[then_block.index()],
                    self.blocks[else_block.index()],
                );
            }
            SwitchTag { value, targets } => {
                let v = self.place(*value)?.0;
                let tag = self.module.ir.call("rt_tag", I32, &[v]);
                let fallback = self.module.ir.block(self.func, "invalid.tag");
                let cases = targets
                    .iter()
                    .map(|(v, b)| (v.index(), self.blocks[b.index()]))
                    .collect::<Vec<_>>();
                self.module.ir.switch(tag, fallback, &cases);
                self.module.ir.position(fallback);
                self.module.ir.unreachable();
            }
            Call {
                site,
                target,
                arguments,
                destination,
                continuation,
                type_arguments,
                ..
            } => {
                if let CallTarget::Direct(id) = target {
                    if self.module.scalars.contains_key(id) {
                        let dst = self.slot(*destination)?;
                        self.call_scalar(*id, arguments, dst)?;
                        self.module.ir.br(self.blocks[continuation.index()]);
                        return Ok(());
                    }
                }
                let dest = self.place(*destination)?.0;
                let types: Vec<_> = type_arguments.iter().map(|&ty| self.concrete(ty)).collect();
                let args = arguments
                    .iter()
                    .map(|a| self.operand(a.operand))
                    .collect::<Result<Vec<_>>>()?;
                match target {
                    CallTarget::Direct(body) => {
                        let callee = self.module.direct(*body, types)?;
                        let argv = self.argv(&args);
                        self.invoke_callable(*site, callee, dest, self.module.ir.null(), argv);
                    }
                    CallTarget::Callable(place) => {
                        let closure = self.place(*place)?.0;
                        let (env, params) = args
                            .split_first()
                            .ok_or("callable has no hidden environment")?;
                        let argv = self.argv(params);
                        let dispatch = self.module.ir.defined_function("sl_call")?;
                        self.invoke_callable(*site, dispatch, dest, closure, argv);
                        self.module.ir.call("rt_drop", Void, &[*env]);
                    }
                    CallTarget::GeneratorConstructor(body) => {
                        let step = self.module.direct(*body, types)?;
                        let generator = self.module.bodies[body];
                        let cleanup = self.module.frame_cleanup(*body)?;
                        let ir = &mut self.module.ir;
                        let frame = ir.call(
                            "sl_generator",
                            Ptr,
                            &[dest, step, cleanup, ir.i32(generator.locals.len())],
                        );
                        for ((id, _), src) in generator
                            .iter_locals()
                            .filter(|(_, d)| d.role == LocalRole::Parameter)
                            .zip(&args)
                        {
                            let dst = ir.call("sl_frame_local", Ptr, &[frame, ir.i32(id.index())]);
                            ir.call("rt_move", Void, &[dst, *src]);
                        }
                    }
                    CallTarget::GeneratorResume { frame } => {
                        let owner = self.place(*frame)?.0;
                        let item = self.scratch();
                        self.module.ir.call("sl_resume", Void, &[dest, owner, item]);
                    }
                    CallTarget::Spawn => {
                        self.module.ir.call("sl_spawn", Void, &[dest, args[0]]);
                    }
                    CallTarget::Join => {
                        self.module.ir.call("sl_join", Void, &[dest, args[0]]);
                    }
                    CallTarget::Intrinsic(id) => {
                        let intrinsic = self
                            .module
                            .checked
                            .program
                            .definitions
                            .intrinsic(*id)
                            .ok_or("unregistered intrinsic")?;
                        match intrinsic.name {
                            // A non-invoked function can still need a code
                            // pointer. The driver rejects reachable calls.
                            "__meta_exchange" => {
                                self.module
                                    .abort("compiler services unavailable", term.source.primary);
                                return Ok(());
                            }
                            "abort" => {
                                self.module.abort("explicit abort", term.source.primary);
                                return Ok(());
                            }
                            "request_cancel" => {
                                self.module.ir.call("sl_request_cancel", Void, &[args[0]]);
                            }
                            "cancel_requested" => {
                                let v = self.module.ir.call("sl_cancel_requested", I32, &[]);
                                let v = self.module.ir.extend32(v);
                                self.module.ir.call("rt_scalar", Void, &[dest, v]);
                            }
                            name => {
                                let mut inputs = vec![dest];
                                inputs.extend_from_slice(&args);
                                let ir = &mut self.module.ir;
                                if matches!(name, "atomic_fetch_add" | "atomic_fetch_sub") {
                                    let ty = *types.first().ok_or("missing atomic operand type")?;
                                    let TypeKind::Integer(i) = self.module.types.resolve(ty) else {
                                        return Err("atomic arithmetic requires an integer".into());
                                    };
                                    let (width, signed) = integer_width(*i);
                                    inputs.extend([ir.i32(width), ir.i32(signed.into())]);
                                }
                                ir.runtime_call(&format!("prelude_{name}"), &inputs)?;
                            }
                        }
                        // Intrinsics read shared references in place. End these
                        // temporary reborrows before recombine_slices can observe
                        // them. Exclusive arguments may back returned views.
                        for (argument, cell) in arguments.iter().zip(args) {
                            if argument.convention.reference_mode() == Some(RefMode::Shared) {
                                self.module.ir.call("rt_drop", Void, &[cell]);
                            }
                        }
                    }
                }
                self.module.ir.br(self.blocks[continuation.index()]);
            }
            Return | CompleteGenerator => {
                if self.suspended.is_none() {
                    Slot::Cell(self.out()).transfer(
                        &mut self.module.ir,
                        self.locals[self.body.return_local.index()],
                        true,
                    );
                }
                self.module.ir.br(self.done);
            }
            Suspend { yielded, state, .. } => {
                let v = self.operand(*yielded)?;
                self.module.ir.call("rt_move", Void, &[self.out(), v]);
                self.module.ir.call(
                    "sl_frame_set_state",
                    Void,
                    &[self.frame(), self.module.ir.i32(state.index())],
                );
                self.module
                    .ir
                    .br(self.suspended.ok_or("suspend in ordinary function")?);
            }
            Abort => self.module.abort("source abort", term.source.primary),
            Unreachable => self.module.ir.unreachable(),
        }
        Ok(())
    }
}

fn integer_width(i: crate::types::IntType) -> (usize, bool) {
    use crate::types::IntTypeExt;
    (i.width() as usize, i.is_signed())
}

/// All calls finish before the next MIR instruction uses the argument array.
fn argument_capacity(body: &TypedBody, cleanups: &CleanupSetTable) -> usize {
    let mut capacity = 0;
    for (_, block) in body.iter_blocks() {
        if let TerminatorKind::Call { arguments, .. } = &block.terminator.kind {
            capacity = capacity.max(arguments.len());
        }
        for op in &block.operations {
            let count = match &op.kind {
                OperationKind::Construct {
                    kind: AggregateKind::ClosureEnvironment { .. },
                    fields,
                    ..
                } => fields.len(),
                OperationKind::Cleanup { set, .. } => {
                    cleanups.get(*set).map_or(0, |s| s.roots.len())
                }
                _ => 0,
            };
            capacity = capacity.max(count);
        }
    }
    capacity
}
