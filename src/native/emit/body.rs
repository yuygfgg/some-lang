use super::{
    layout::Kind,
    llvm::{Abi::*, Block, Value},
    scalar,
    signature::{Entry, Param, Return as ReturnAbi},
    Module, Result,
};
use crate::ids::*;
use crate::mir::*;
use crate::types::prelude::IntrinsicKind;
use crate::types::{IntTypeExt, TypeKind, TypeSubstitution};

#[path = "call.rs"]
mod call;
#[path = "generator.rs"]
mod generator;
#[path = "operation.rs"]
mod operation;
#[path = "place.rs"]
mod place;

// This is compiler-side bookkeeping. A generated local contains just the
// bytes of its concrete type, never a type descriptor or a runtime tag.
#[derive(Clone, Copy)]
struct Storage {
    addr: Value,
    ty: TypeId,
    flag: Option<usize>,
}
impl Storage {
    fn new(addr: Value, ty: TypeId) -> Self {
        Self {
            addr,
            ty,
            flag: None,
        }
    }
}

// Projection through several records may initialize fields of more than
// one destructor-bearing owner. The chain exists only during compilation.
#[derive(Clone, Copy)]
struct InitRange {
    owner: Value,
    start: Value,
    count: u64,
    parent: Option<usize>,
}

pub(super) struct Function<'m, 'a> {
    module: &'m mut Module<'a>,
    body: &'a TypedBody,
    bindings: Vec<(GenericParamId, TypeId)>,
    substitution: TypeSubstitution,
    func: Value,
    native: Option<Entry>,
    entry: Block,
    done: Block,
    generator: Option<generator::Step>,
    blocks: Vec<Block>,
    locals: Vec<Storage>,
    flags: Vec<InitRange>,
    args: Value,
}

impl<'m, 'a> Function<'m, 'a> {
    pub fn new(
        module: &'m mut Module<'a>,
        body: &'a TypedBody,
        bindings: &[(GenericParamId, TypeId)],
        wrapper: Value,
    ) -> Result<Self> {
        module.debug.clear(module.ir.builder);
        let native = module.entries.get(&wrapper).cloned();
        let func = if let Some(entry) = &native {
            entry.bridge(module, body, wrapper);
            entry.function
        } else {
            wrapper
        };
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
        let generator = if body.kind == BodyKind::Generator {
            let args = bindings.iter().map(|&(_, ty)| ty).collect();
            let ty = module.types.generator_frame(body.id, args);
            Some(generator::Step::new(module, func, ty)?)
        } else {
            None
        };
        Ok(Self {
            module,
            body,
            func,
            native,
            entry,
            done,
            generator,
            blocks,
            locals: vec![],
            flags: vec![],
            args,
            bindings: bindings.to_vec(),
            substitution: TypeSubstitution::from_pairs(bindings.iter().copied()),
        })
    }

    fn mark(&self, storage: Storage, present: bool) {
        let ir = &self.module.ir;
        let mut flag = storage.flag;
        while let Some(id) = flag {
            let span = self.flags[id];
            ir.fill(span.start, present.into(), span.count);
            if !present {
                break;
            }
            ir.store(span.owner, ir.byte(1));
            flag = span.parent;
        }
    }
    fn local(&self, id: LocalId) -> Storage {
        self.locals[id.index()]
    }
    fn concrete(&mut self, ty: TypeId) -> TypeId {
        self.module.types.substitute(ty, &self.substitution)
    }
    fn out(&self) -> Value {
        self.module
            .ir
            .param(self.func, u32::from(self.generator.is_some()))
    }
    fn argv(&self, values: &[Storage]) -> Value {
        if values.is_empty() {
            return self.module.ir.null();
        }
        self.module.ir.store_array(
            self.args,
            &values.iter().map(|v| v.addr).collect::<Vec<_>>(),
        );
        self.args
    }

    fn drop_value(&mut self, value: Storage) -> Result<()> {
        self.module.drop_at(self.func, value.addr, value.ty)?;
        self.mark(value, false);
        Ok(())
    }

    fn result_abi(&self) -> ReturnAbi {
        self.native
            .as_ref()
            .map_or(ReturnAbi::Indirect, |entry| entry.result)
    }

    fn allocate_locals(&mut self) -> Result<()> {
        let mut index = 0;
        let mut reg = u32::from(matches!(self.result_abi(), ReturnAbi::Indirect));
        for (id, decl) in self.body.iter_locals() {
            let ty = self.concrete(decl.ty);
            if let Some(step) = &self.generator {
                let input = match &step.frame {
                    generator::Frame::Inline { .. } => self.module.inline_frames[&self.body.id]
                        .aliases
                        .get(&id)
                        .copied(),
                    generator::Frame::Heap(_) => None,
                };
                let addr = if let Some(input) = input {
                    // Recreate a saved reference in step-local storage. The
                    // parameter's offset is stable even if the frame moved.
                    let addr = self.module.storage(ty)?;
                    self.module.ir.store(addr, self.local(input).addr);
                    addr
                } else {
                    step.frame.local(&mut self.module.ir, id)
                };
                self.locals.push(Storage::new(addr, ty));
                continue;
            }
            let addr = self.module.storage(ty)?;
            let slot = Storage::new(addr, ty);
            self.locals.push(slot);
            let ir = &self.module.ir;
            if decl.role == LocalRole::Environment {
                ir.store(addr, ir.param(self.func, 1));
            }
            if decl.role != LocalRole::Parameter {
                continue;
            }
            let Some(native) = &self.native else {
                let src = ir.array_get(ir.param(self.func, 2), index);
                self.transfer(slot, Storage::new(src, ty), true)?;
                index += 1;
                continue;
            };
            let arg = ir.param(self.func, reg);
            match native.params[index] {
                Param::Scalar(_) | Param::Reference => ir.store(addr, arg),
                Param::Slice { origin } => {
                    ir.store(addr, arg);
                    reg += 1;
                    ir.store(ir.offset(addr, 8), ir.param(self.func, reg));
                    if origin {
                        reg += 1;
                        ir.store(ir.offset(addr, 16), ir.param(self.func, reg));
                    }
                }
                Param::Indirect => self.transfer(slot, Storage::new(arg, ty), true)?,
            }
            reg += 1;
            index += 1;
        }
        Ok(())
    }

    pub fn emit(mut self) -> Result<()> {
        self.module
            .debug
            .function(self.func, self.body.id, self.module.checked);
        self.module.ir.position(self.entry);
        self.allocate_locals()?;
        for (id, block) in self.body.iter_blocks() {
            self.module.ir.position(self.blocks[id.index()]);
            for op in &block.operations {
                self.module.debug.location(
                    self.module.ir.builder,
                    op.source.primary,
                    self.module.checked,
                );
                self.operation(op)?;
            }
            self.module.debug.location(
                self.module.ir.builder,
                block.terminator.source.primary,
                self.module.checked,
            );
            self.terminator(&block.terminator)?;
        }
        self.module.debug.clear(self.module.ir.builder);
        self.module.ir.position(self.done);
        let entry = self.blocks[self.body.entry.index()];
        if let Some(step) = &self.generator {
            let layout = &self.module.checked.program.frame_layouts[&self.body.id];
            step.frame.finish(&self.module.ir, layout.completed_state);
            self.module.ir.ret(Some(self.module.ir.i32(0)));
            self.module.ir.position(step.yielded);
            self.module.ir.ret(Some(self.module.ir.i32(1)));
            self.module.ir.position(self.entry);
            let mut cases = vec![(layout.constructor_entry.index(), entry)];
            cases.extend(
                layout
                    .states
                    .iter()
                    .enumerate()
                    .filter_map(|(i, s)| s.resume_block.map(|b| (i, self.blocks[b.index()])))
                    .filter(|(i, _)| *i != layout.constructor_entry.index()),
            );
            let state = step.frame.state(&mut self.module.ir);
            self.module.ir.switch(state, self.done, &cases);
        } else {
            let result = self.local(self.body.return_local);
            let ret = match self.result_abi() {
                ReturnAbi::Indirect => {
                    self.transfer(Storage::new(self.out(), result.ty), result, true)?;
                    None
                }
                ReturnAbi::Unit => None,
                ReturnAbi::Scalar(s) => Some(s.load(&self.module.ir, result.addr)),
            };
            for i in (0..self.locals.len()).rev() {
                if i != self.body.return_local.index() {
                    self.drop_value(self.locals[i])?;
                }
            }
            self.module.ir.ret(ret);
            self.module.ir.position(self.entry);
            self.module.ir.br(entry);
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
                let src = self.place(*value)?;
                let ir = &self.module.ir;
                let tag = ir.load(I32, src.addr);
                let fallback = ir.block(self.func, "invalid.tag");
                let cases = targets
                    .iter()
                    .map(|(v, b)| (v.index() + 1, self.blocks[b.index()]))
                    .collect::<Vec<_>>();
                ir.switch(tag, fallback, &cases);
                ir.position(fallback);
                ir.unreachable();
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
                if let CallTarget::Intrinsic(id) = target {
                    let kind = self
                        .module
                        .checked
                        .program
                        .definitions
                        .intrinsic(*id)
                        .ok_or("missing intrinsic")?
                        .intrinsic_kind;
                    let abort = match kind {
                        IntrinsicKind::HostExchange => Some("compiler services unavailable"),
                        IntrinsicKind::Abort => Some("explicit abort"),
                        _ => None,
                    };
                    if let Some(reason) = abort {
                        self.module.abort(reason, term.source.primary);
                        return Ok(());
                    }
                }
                let dst = self.place(*destination)?;
                self.drop_value(dst)?;
                let types = type_arguments
                    .iter()
                    .map(|&ty| self.concrete(ty))
                    .collect::<Vec<_>>();
                self.call(*site, target, arguments, *destination, dst, types)?;
                self.mark(dst, true);
                self.module.ir.br(self.blocks[continuation.index()]);
            }
            Return | CompleteGenerator => self.module.ir.br(self.done),
            Suspend { yielded, state, .. } => {
                let src = self.operand(*yielded)?;
                self.transfer(Storage::new(self.out(), src.ty), src, true)?;
                let step = self
                    .generator
                    .as_ref()
                    .ok_or("suspend in ordinary function")?;
                step.frame.suspend(&mut self.module.ir, *state);
                self.module.ir.br(step.yielded);
            }
            Abort => self.module.abort("source abort", term.source.primary),
            Unreachable => self.module.ir.unreachable(),
        }
        Ok(())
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
                    kind: AggregateKind::ClosureEnvironment { .. } | AggregateKind::Box(_),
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
