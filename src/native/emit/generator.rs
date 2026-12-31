//! The constructor and the step must agree on the address of every frame local.
//! A heap step receives the runtime allocation. An inline step receives the
//! record itself, including when its owner is a field or an array element.

use super::*;
use crate::native::emit::{layout::Layout, llvm::Ir};
use crate::types::as_generator_frame;
use llvm_sys::LLVMIntPredicate::LLVMIntNE;
use std::rc::Rc;

pub(super) struct Step {
    pub frame: Frame,
    pub yielded: Block,
}

impl Step {
    pub fn new(module: &mut Module<'_>, func: Value, ty: TypeId) -> Result<Self> {
        let layout = module.layout(ty)?;
        let addr = module.ir.param(func, 0);
        let frame = match layout.kind {
            Kind::InlineFrame => Frame::Inline { addr, layout },
            Kind::Generator => Frame::Heap(addr),
            _ => return Err("invalid generator step layout".into()),
        };
        Ok(Self {
            frame,
            yielded: module.ir.block(func, "yield"),
        })
    }
}

pub(super) enum Frame {
    Heap(Value),
    Inline { addr: Value, layout: Rc<Layout> },
}

impl Frame {
    pub fn local(&self, ir: &mut Ir, id: LocalId) -> Value {
        match self {
            Self::Heap(addr) => ir.call("sl_frame_local", Ptr, &[*addr, ir.i32(id.index())]),
            Self::Inline { addr, layout } => ir.offset(*addr, layout.fields[id.index() + 1].offset),
        }
    }

    pub fn state(&self, ir: &mut Ir) -> Value {
        match self {
            Self::Heap(addr) => ir.call("sl_frame_state", I32, &[*addr]),
            Self::Inline { addr, .. } => ir.load(I32, *addr),
        }
    }

    pub fn suspend(&self, ir: &mut Ir, state: FrameStateId) {
        let state = ir.i32(state.index());
        match self {
            Self::Heap(addr) => {
                ir.call("sl_frame_set_state", Void, &[*addr, state]);
            }
            Self::Inline { addr, .. } => ir.store(*addr, state),
        }
    }

    pub fn finish(&self, ir: &Ir, completed: FrameStateId) {
        // The runtime finishes heap frames after the step returns. Clear
        // inline borrows so cleanup sees no dependencies after completion.
        if let Self::Inline { addr, layout } = self {
            ir.zero(*addr, layout.size);
            ir.store(*addr, ir.i32(completed.index()));
        }
    }
}

impl Function<'_, '_> {
    pub(super) fn construct_generator(
        &mut self,
        id: BodyId,
        types: Vec<TypeId>,
        args: &[Storage],
        dst: Storage,
    ) -> Result<()> {
        let layout = self.module.layout(dst.ty)?;
        let frame = match layout.kind {
            Kind::InlineFrame => {
                self.module.ir.zero(dst.addr, layout.size);
                Frame::Inline {
                    addr: dst.addr,
                    layout,
                }
            }
            Kind::Generator => {
                let locals = self.module.frame_locals(id, &types)?;
                let step = self.module.direct(id, types)?;
                let cleanup = self.module.frame_cleanup(id, step, &locals)?;
                let desc = self.module.record_descriptor(locals)?;
                let addr =
                    self.module
                        .ir
                        .call("sl_generator", Ptr, &[dst.addr, step, cleanup, desc]);
                Frame::Heap(addr)
            }
            _ => return Err("invalid generator constructor layout".into()),
        };
        let parameters = self.module.bodies[&id]
            .iter_locals()
            .filter(|(_, d)| d.role == LocalRole::Parameter);
        for ((local, _), &src) in parameters.zip(args) {
            let addr = frame.local(&mut self.module.ir, local);
            self.transfer(Storage::new(addr, src.ty), src, true)?;
        }
        Ok(())
    }

    pub(super) fn resume_generator(&mut self, receiver: Storage, dst: Storage) -> Result<()> {
        let owner = self.referent(receiver);
        let ty = match self.module.types.resolve(receiver.ty) {
            TypeKind::Reference { target, .. } => *target,
            _ => receiver.ty,
        };
        let option = self.module.layout(dst.ty)?;
        let [some] = option.fields.as_slice() else {
            return Err("expected a single Option payload".into());
        };
        match self.module.layout(ty)?.kind {
            Kind::InlineFrame => {
                // Write the item directly into the vacant Some payload.
                let (id, types) = as_generator_frame(&self.module.types, ty)
                    .ok_or("missing inline frame body")?;
                let step = self.module.direct(id, types.to_vec())?;
                let none = self.module.variant_tag("Option", "None")?;
                let ir = &self.module.ir;
                let payload = ir.offset(dst.addr, some.offset);
                let yielded = ir.invoke(step, &[owner, payload]);
                let present = ir.cmp(LLVMIntNE, yielded, ir.i32(0));
                ir.store(
                    dst.addr,
                    ir.select(present, ir.i32(some.tag as usize), none),
                );
            }
            Kind::Generator => {
                let item = self.module.storage(some.ty)?;
                let desc = self.module.descriptor(dst.ty)?;
                self.module
                    .ir
                    .call("sl_resume", Void, &[dst.addr, owner, item, desc]);
            }
            _ => return Err("invalid generator receiver layout".into()),
        }
        if matches!(
            self.module.types.resolve(receiver.ty),
            TypeKind::Reference { .. }
        ) {
            self.drop_value(receiver)?;
        }
        Ok(())
    }
}
