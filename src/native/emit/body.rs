use super::{
    llvm::{Abi::*, Block, Ir, Value},
    scalar, Module, Result,
};
use crate::ids::*;
use crate::mir::*;
use crate::types::prelude::IntrinsicKind;
use crate::types::{RefMode, TypeKind, TypeSubstitution};

#[path = "operation.rs"]
mod operation;
#[path = "place.rs"]
mod place;

#[derive(Clone, Copy)]
enum Slot {
    Cell(Value),
    // Addressable, but never owns a resource or participates in a loan graph.
    Plain(Value),
    // A numeric projection can be a packed element or a field with a
    // vacancy bit that participates in its owner's destructor check.
    Projected(Value),
    Bits(Value),
}

impl Slot {
    fn read(self, ir: &mut Ir, take: bool) -> Value {
        match self {
            Self::Bits(slot) => ir.load_bits(slot),
            Self::Cell(cell) | Self::Plain(cell) | Self::Projected(cell) => {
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
            Self::Plain(cell) | Self::Projected(cell) => {
                ir.call("rt_store_bits", Void, &[cell, value]);
            }
        }
    }

    fn transfer(self, ir: &mut Ir, src: Self, take: bool) {
        match (self, src) {
            (Self::Plain(dst), Self::Plain(src)) => ir.copy_plain(dst, src),
            (Self::Cell(dst) | Self::Plain(dst), Self::Cell(src) | Self::Plain(src)) => {
                ir.call(if take { "rt_move" } else { "rt_copy" }, Void, &[dst, src]);
            }
            _ => {
                let bits = src.read(ir, take);
                self.write(ir, bits);
            }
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
    projections: Vec<Value>,
    next_projection: usize,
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
            projections: vec![],
            next_projection: 0,
            args,
            bindings: bindings.to_vec(),
            substitution: TypeSubstitution::from_pairs(bindings.iter().copied()),
        }
    }
    fn local(&self, id: LocalId) -> Value {
        match self.locals[id.index()] {
            Slot::Cell(cell) | Slot::Plain(cell) => cell,
            Slot::Bits(_) | Slot::Projected(_) => unreachable!("expected an addressable local"),
        }
    }
    fn slot(&mut self, id: PlaceId) -> Result<Slot> {
        let place = &self.body.places[id];
        if place.is_direct() {
            return Ok(self.locals[place.base.index()]);
        }
        // An element reference already holds the backing and index. For a
        // numeric access use that descriptor directly, without a temporary.
        if matches!(place.projections.as_slice(), [Projection::Dereference]) {
            let ty = self.concrete(self.body.locals[place.base].ty);
            if matches!(self.module.types.resolve(ty), TypeKind::Reference { target, .. } if self.packable(*target))
            {
                let src = self.local(place.base);
                return Ok(Slot::Projected(self.module.ir.call(
                    "rt_unwrap_ref",
                    Ptr,
                    &[src],
                )));
            }
        }
        let (cell, ty) = self.place(id)?;
        Ok(if self.packable(ty) {
            Slot::Projected(cell)
        } else {
            Slot::Cell(cell)
        })
    }
    fn concrete(&mut self, ty: TypeId) -> TypeId {
        self.module.types.substitute(ty, &self.substitution)
    }
    fn packable(&self, ty: TypeId) -> bool {
        matches!(
            self.module.types.resolve(ty),
            TypeKind::Integer(_) | TypeKind::Float(_) | TypeKind::Bool
        )
    }
    fn plain_reference(&self, target: TypeId) -> bool {
        !self.module.track_loans
            && match self.module.types.resolve(target) {
                TypeKind::Slice { element } => self.packable(*element),
                _ => true,
            }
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
    // rt_index and rt_deref can return an unowned view of a packed element.
    // The view cannot escape the instruction, even when the borrow does.
    fn projection(&mut self) -> Value {
        let index = self.next_projection;
        self.next_projection += 1;
        if index == self.projections.len() {
            self.projections.push(self.module.ir.projection_slot());
        }
        self.projections[index]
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
    // A leaf that only works on scalars and borrows cannot call user code
    // or park. Expose it to the inliner. Surviving direct calls still pass
    // through the ordinary machine-frame gates after LLVM optimization.
    fn direct_leaf(&self, id: BodyId) -> bool {
        let body = self.module.bodies[&id];
        body.kind == BodyKind::Function
            && !self.module.foreign.contains(&id)
            && body
                .iter_locals()
                .all(|(_, local)| match self.module.types.resolve(local.ty) {
                    TypeKind::Reference { target, .. } => {
                        match self.module.types.resolve(*target) {
                            TypeKind::Slice { element } => self.packable(*element),
                            _ => self.packable(*target),
                        }
                    }
                    TypeKind::Void => true,
                    _ => self.packable(local.ty),
                })
            && body
                .iter_blocks()
                .all(|(_, block)| match block.terminator.kind {
                    TerminatorKind::Call {
                        target: CallTarget::Intrinsic(id),
                        ..
                    } => self
                        .module
                        .checked
                        .program
                        .definitions
                        .intrinsic(id)
                        .is_some_and(|i| {
                            matches!(
                                i.intrinsic_kind,
                                IntrinsicKind::Len | IntrinsicKind::BitCast
                            )
                        }),
                    TerminatorKind::Call { .. } => false,
                    _ => true,
                })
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
                || matches!(block.terminator.kind, TerminatorKind::Call { target: CallTarget::Intrinsic(id), .. }
                    if self.module.checked.program.definitions.intrinsic(id).is_some_and(|i| matches!(i.intrinsic_kind, IntrinsicKind::Len | IntrinsicKind::BitCast)))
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
                let scalar = self.packable(ty);
                let plain = match self.module.types.resolve(ty) {
                    TypeKind::Reference { target, .. } => self.plain_reference(*target),
                    TypeKind::Void => true,
                    _ => scalar,
                };
                let ir = &mut self.module.ir;
                let slot = if !addressed[id.index()] && scalar {
                    Slot::Bits(ir.bits_slot())
                } else {
                    let cell = ir.cell_slot();
                    if decl.role == LocalRole::Environment {
                        ir.call("rt_ref", Void, &[cell, ir.param(self.func, 1)]);
                    }
                    if plain {
                        Slot::Plain(cell)
                    } else {
                        Slot::Cell(cell)
                    }
                };
                if decl.role == LocalRole::Parameter {
                    let src = ir.array_get(ir.param(self.func, 2), param);
                    if let Slot::Plain(dst) = slot {
                        ir.copy_plain(dst, src);
                    } else {
                        slot.transfer(ir, Slot::Cell(src), true);
                    }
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
                self.next_projection = 0;
                self.module.debug.location(
                    self.module.ir.builder,
                    op.source.primary,
                    self.module.checked,
                );
                self.operation(&op.kind)?;
            }
            self.next_scratch = 0;
            self.next_projection = 0;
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
    fn call_scalar(
        &mut self,
        id: BodyId,
        args: &[CallArgument],
        destination: PlaceId,
    ) -> Result<()> {
        let dst = self.slot(destination)?;
        self.module.instance(id, vec![])?;
        let body = self.module.bodies[&id];
        let callee = scalar::declare(self.module, body);
        let params = body
            .iter_locals()
            .filter(|(_, l)| l.role == LocalRole::Parameter);
        let mut values = Vec::with_capacity(args.len());
        for (arg, (param_id, param)) in args.iter().zip(params) {
            if self.module.product(id, param_id).is_some() {
                let Operand::Local(src) = arg.operand else {
                    return Err("missing aggregate argument".into());
                };
                if let Some(product) = self.module.product(self.body.id, src) {
                    for &field in &product.fields {
                        let ty = scalar::scalar_type(self.module, self.body.locals[field].ty);
                        let bits = self.locals[field.index()].read(&mut self.module.ir, true);
                        values.push(ty.decode_bits(&self.module.ir, bits));
                    }
                } else {
                    let cell = self.local(src);
                    scalar::take_argument(self.module, body, param_id, cell, &mut values);
                }
                continue;
            }
            let ty = scalar::scalar_type(self.module, param.ty);
            let value = match arg.operand {
                Operand::Local(id) => match self.locals[id.index()] {
                    Slot::Cell(cell) | Slot::Plain(cell) | Slot::Projected(cell) => {
                        ty.take_cell(&mut self.module.ir, cell)
                    }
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
        let result = self.module.ir.invoke(callee, &values);
        if self.module.product(id, body.return_local).is_some() {
            let place = &self.body.places[destination];
            if let Some(product) = self
                .module
                .product(self.body.id, place.base)
                .filter(|_| place.is_direct())
            {
                for (i, &field) in product.fields.iter().enumerate() {
                    let ty = scalar::scalar_type(self.module, self.body.locals[field].ty);
                    let ir = &mut self.module.ir;
                    self.locals[field.index()].write(ir, ty.bits(ir, ir.extract(result, i)));
                }
            } else if let Slot::Cell(cell) = dst {
                scalar::write_product(self.module, body, cell, result);
            } else {
                return Err("missing aggregate result storage".into());
            }
        } else {
            let ty = scalar::scalar_type(self.module, body.locals[body.return_local].ty);
            let ir = &mut self.module.ir;
            dst.write(ir, ty.bits(ir, result));
        }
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
                        self.call_scalar(*id, arguments, *destination)?;
                        self.module.ir.br(self.blocks[continuation.index()]);
                        return Ok(());
                    }
                }
                let types: Vec<_> = type_arguments.iter().map(|&ty| self.concrete(ty)).collect();
                if let CallTarget::Intrinsic(id) = target {
                    let kind = self
                        .module
                        .checked
                        .program
                        .definitions
                        .intrinsic(*id)
                        .ok_or("unregistered intrinsic")?
                        .intrinsic_kind;
                    if self.inline_intrinsic(kind, arguments, *destination, &types)? {
                        self.module.ir.br(self.blocks[continuation.index()]);
                        return Ok(());
                    }
                }
                let dest = self.place(*destination)?.0;
                let args = arguments
                    .iter()
                    .map(|a| self.operand(a.operand))
                    .collect::<Result<Vec<_>>>()?;
                match target {
                    CallTarget::Direct(body) => {
                        let callee = self.module.direct(*body, types)?;
                        let argv = self.argv(&args);
                        let env = self.module.ir.null();
                        if self.direct_leaf(*body) {
                            self.module.ir.invoke(callee, &[dest, env, argv]);
                        } else {
                            self.invoke_callable(*site, callee, dest, env, argv);
                        }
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
                            self.end_shared(argument, cell);
                        }
                    }
                }
                self.module.ir.br(self.blocks[continuation.index()]);
            }
            Return | CompleteGenerator => {
                if self.suspended.is_none() {
                    let dst = Slot::Cell(self.out());
                    let ty = self.concrete(self.body.locals[self.body.return_local].ty);
                    if matches!(self.module.types.resolve(ty), TypeKind::Void) {
                        let zero = self.module.ir.i64(0);
                        dst.write(&mut self.module.ir, zero);
                    } else {
                        dst.transfer(
                            &mut self.module.ir,
                            self.locals[self.body.return_local.index()],
                            true,
                        );
                    }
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

    fn end_shared(&mut self, argument: &CallArgument, cell: Value) {
        if argument.convention.reference_mode() == Some(RefMode::Shared)
            && !matches!(argument.operand, Operand::Local(id) if matches!(self.locals[id.index()], Slot::Plain(_)))
        {
            self.module.ir.call("rt_drop", Void, &[cell]);
        }
    }

    fn inline_intrinsic(
        &mut self,
        kind: IntrinsicKind,
        args: &[CallArgument],
        destination: PlaceId,
        types: &[TypeId],
    ) -> Result<bool> {
        let packed = types.first().is_some_and(|&ty| self.packable(ty));
        match kind {
            IntrinsicKind::BitCast => {
                let dst = self.slot(destination)?;
                let bits = self.bits(args[0].operand)?;
                dst.write(&mut self.module.ir, bits);
            }
            IntrinsicKind::Len => {
                let dst = self.slot(destination)?;
                let source = self.operand(args[0].operand)?;
                let len = self.module.ir.call("rt_len", I64, &[source]);
                dst.write(&mut self.module.ir, len);
                self.end_shared(&args[0], source);
            }
            IntrinsicKind::Array if packed => {
                let dst = self.place(destination)?.0;
                let ir = &mut self.module.ir;
                ir.call("rt_scalar_array", Ptr, &[dst, ir.i64(0)]);
            }
            IntrinsicKind::Push if packed => {
                let dst = self.slot(destination)?;
                let array = self.operand(args[0].operand)?;
                let bits = self.bits(args[1].operand)?;
                let ir = &mut self.module.ir;
                ir.call("rt_push_bits", Void, &[array, bits]);
                dst.write(ir, ir.i64(0));
            }
            _ => return Ok(false),
        }
        Ok(true)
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
