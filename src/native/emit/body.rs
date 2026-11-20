use super::{
    llvm::{Abi::*, Block, Value},
    Module, Result,
};
use crate::ids::*;
use crate::mir::*;
use crate::types::{TypeKind, TypeSubstitution};

#[path = "operation.rs"]
mod operation;
#[path = "place.rs"]
mod place;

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
    locals: Vec<Value>,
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
        self.locals[id.index()]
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
            let cell = self
                .module
                .ir
                .setup_in(self.entry, |ir| ir.call("rt_new", Ptr, &[]));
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
    pub fn emit(mut self) -> Result<()> {
        self.module.debug.clear(self.module.ir.builder);
        self.module
            .debug
            .function(self.func, self.body.id, self.module.checked);
        self.module.ir.position(self.entry);
        let mut param = 0;
        for (id, decl) in self.body.iter_locals() {
            let ir = &mut self.module.ir;
            let cell = if self.suspended.is_some() {
                ir.call(
                    "sl_frame_local",
                    Ptr,
                    &[ir.param(self.func, 0), ir.i32(id.index())],
                )
            } else {
                let cell = ir.call("rt_new", Ptr, &[]);
                match decl.role {
                    LocalRole::Environment => {
                        ir.call("rt_ref", Void, &[cell, ir.param(self.func, 1)]);
                    }
                    LocalRole::Parameter => {
                        let src = ir.array_get(ir.param(self.func, 2), param);
                        ir.call("rt_move", Void, &[cell, src]);
                        param += 1;
                    }
                    _ => {}
                }
                cell
            };
            self.locals.push(cell);
        }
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
            self.terminator(&block.terminator.kind)?;
        }
        self.module.debug.clear(self.module.ir.builder);
        for (block, yielded) in [(Some(self.done), false), (self.suspended, true)] {
            let Some(block) = block else { continue };
            self.module.ir.position(block);
            for &cell in &self.scratch {
                self.module.ir.call("rt_free", Void, &[cell]);
            }
            if self.suspended.is_none() {
                for &cell in self.locals.iter().rev() {
                    self.module.ir.call("rt_free", Void, &[cell]);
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
    fn terminator(&mut self, term: &TerminatorKind) -> Result<()> {
        use TerminatorKind::*;
        match term {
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
                target,
                arguments,
                destination,
                continuation,
                type_arguments,
                ..
            } => {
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
                        self.module
                            .ir
                            .invoke(callee, &[dest, self.module.ir.null(), argv]);
                    }
                    CallTarget::Callable(place) => {
                        let closure = self.place(*place)?.0;
                        let (env, params) = args
                            .split_first()
                            .ok_or("callable has no hidden environment")?;
                        let argv = self.argv(params);
                        self.module.ir.call("sl_call", Void, &[dest, closure, argv]);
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
                        self.module.ir.call("sl_resume", Void, &[dest, owner]);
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
                            "request_cancel" => {
                                self.module.ir.call("sl_request_cancel", Void, &[args[0]]);
                            }
                            "cancel_requested" => {
                                let v = self.module.ir.call("sl_cancel_requested", I32, &[]);
                                let v = self.module.ir.extend32(v);
                                self.module.ir.call("rt_scalar", Void, &[dest, v]);
                            }
                            name => {
                                let (width, signed) = types
                                    .first()
                                    .and_then(|ty| match self.module.types.resolve(*ty) {
                                        TypeKind::Integer(i) => Some(integer_width(*i)),
                                        TypeKind::Bool => Some((1, false)),
                                        _ => None,
                                    })
                                    .unwrap_or((64, false));
                                let argv = self.argv(&args);
                                let ir = &mut self.module.ir;
                                let name = ir.bytes(name.as_bytes());
                                ir.call(
                                    "rt_prim",
                                    Void,
                                    &[
                                        name,
                                        dest,
                                        argv,
                                        ir.i64(args.len() as u64),
                                        ir.i32(width),
                                        ir.i32(signed.into()),
                                    ],
                                );
                            }
                        }
                    }
                }
                self.module.ir.br(self.blocks[continuation.index()]);
            }
            Return | CompleteGenerator => {
                if self.suspended.is_none() {
                    self.module.ir.call(
                        "rt_move",
                        Void,
                        &[self.out(), self.local(self.body.return_local)],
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
            Abort => {
                let name = self.module.ir.bytes(b"source abort");
                self.module.ir.call("rt_abort", Void, &[name]);
                self.module.ir.unreachable();
            }
            Unreachable => self.module.ir.unreachable(),
        }
        Ok(())
    }
}

fn integer_width(i: crate::types::IntType) -> (usize, bool) {
    use crate::types::IntType::*;
    match i {
        I8 => (8, true),
        I16 => (16, true),
        I32 => (32, true),
        I64 => (64, true),
        U8 => (8, false),
        U16 => (16, false),
        U32 => (32, false),
        U64 => (64, false),
        Usize => (usize::BITS as usize, false),
    }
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
