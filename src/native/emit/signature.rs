//! Calling convention for ordinary non-scalar functions. The scheduler,
//! indirect calls and wide signatures use a register-only gate with pointers
//! to concrete arguments. Keep those boundaries outside the typed body.
use super::{
    llvm::{Abi, Ir, Value},
    scalar::Scalar,
    Module,
};
use crate::ids::{GenericParamId, TypeId};
use crate::mir::{CallTarget, LocalRole, TerminatorKind, TypedBody};
use crate::types::prelude::IntrinsicKind;
use crate::types::{TypeKind, TypeSubstitution};

#[derive(Clone, Copy)]
pub(super) enum Param {
    Scalar(Scalar),
    Reference,
    Slice { origin: bool },
    Indirect,
}

#[derive(Clone, Copy)]
pub(super) enum Return {
    Unit,
    Scalar(Scalar),
    Indirect,
}

#[derive(Clone)]
pub(super) struct Entry {
    pub function: Value,
    pub params: Vec<Param>,
    pub direct: bool,
    pub result: Return,
}

impl Entry {
    pub fn declare(
        module: &mut Module<'_>,
        body: &TypedBody,
        bindings: &[(GenericParamId, TypeId)],
        name: &str,
    ) -> Option<Self> {
        let subst = TypeSubstitution::from_pairs(bindings.iter().copied());
        let ret = module
            .types
            .substitute(body.locals[body.return_local].ty, &subst);
        let mut signature = vec![];
        let (result, abi) = match Scalar::of(module.types.resolve(ret)) {
            Some(Scalar::Unit) => (Return::Unit, Abi::Void),
            Some(s) => (Return::Scalar(s), s.abi()),
            None => {
                signature.push(Abi::Ptr);
                (Return::Indirect, Abi::Void)
            }
        };
        // LLVM can inline typed helpers before we add the stack gates.
        // Keep erased callbacks and their environments behind the runtime gate.
        let mut direct = body.iter_locals().all(|(_, local)| {
            !matches!(
                module.types.resolve(local.ty),
                TypeKind::Function(_) | TypeKind::Closure { .. }
            )
        });
        let mut leaf = true;
        for (_, block) in body.iter_blocks() {
            let TerminatorKind::Call { target, .. } = &block.terminator.kind else {
                continue;
            };
            match target {
                CallTarget::Direct(id) if !module.foreign.contains(id) => {
                    leaf &= module.scalars.contains_key(id);
                }
                CallTarget::Intrinsic(id) => {
                    leaf &= module
                        .checked
                        .program
                        .definitions
                        .intrinsic(*id)
                        .is_some_and(|i| {
                            matches!(
                                i.intrinsic_kind,
                                IntrinsicKind::Len
                                    | IntrinsicKind::BitCast
                                    | IntrinsicKind::AppendBytes
                            )
                        });
                }
                _ => {
                    direct = false;
                    break;
                }
            }
        }
        let scalar = |ty| Scalar::of(module.types.resolve(ty)).is_some();
        // A numeric leaf cannot observe the backing identity of a view.
        // It only needs the pointer and length.
        let thin = direct
            && leaf
            && !matches!(result, Return::Indirect)
            && body
                .iter_locals()
                .all(|(_, l)| match module.types.resolve(l.ty) {
                    TypeKind::Reference { target, .. } => match module.types.resolve(*target) {
                        TypeKind::Slice { element } => scalar(*element),
                        _ => scalar(*target),
                    },
                    _ => scalar(l.ty),
                });
        let mut params = vec![];
        for (_, local) in body
            .iter_locals()
            .filter(|(_, l)| l.role == LocalRole::Parameter)
        {
            let ty = module.types.substitute(local.ty, &subst);
            let kind = module.types.resolve(ty);
            let param = if let Some(s) = Scalar::of(kind) {
                signature.push(s.abi());
                Param::Scalar(s)
            } else if let TypeKind::Reference { target, .. } = kind {
                if module.track_loans || module.opaque_view_size(*target).is_some() {
                    signature.push(Abi::Ptr);
                    Param::Indirect
                } else if matches!(module.types.resolve(*target), TypeKind::Slice { .. }) {
                    signature.extend([Abi::Ptr, Abi::I64]);
                    if !thin {
                        signature.push(Abi::Ptr);
                    }
                    Param::Slice { origin: !thin }
                } else {
                    signature.push(Abi::Ptr);
                    Param::Reference
                }
            } else {
                signature.push(Abi::Ptr);
                Param::Indirect
            };
            params.push(param);
        }
        // A stacklet switch must not move arguments in the caller's stack
        // area. These are the common register limits of all native targets.
        let fp = signature
            .iter()
            .filter(|a| matches!(a, Abi::Float | Abi::Double))
            .count();
        if signature.len() - fp > 6 || fp > 8 || params.is_empty() {
            return None;
        }
        let function = module.ir.function(
            &name.replace("sl_body_", "sl_native_"),
            abi,
            &signature,
            true,
        );
        Some(Self {
            function,
            params,
            direct,
            result,
        })
    }

    pub fn call(&self, ir: &Ir, dst: Value, args: &[Value]) {
        let mut values = Vec::new();
        if matches!(self.result, Return::Indirect) {
            values.push(dst);
        }
        assert_eq!(args.len(), self.params.len());
        for (&addr, param) in args.iter().zip(&self.params) {
            match param {
                Param::Scalar(s) => values.push(s.load(ir, addr)),
                Param::Reference => values.push(ir.load(Abi::Ptr, addr)),
                Param::Slice { origin } => {
                    values.push(ir.load(Abi::Ptr, addr));
                    values.push(ir.load(Abi::I64, ir.offset(addr, 8)));
                    if *origin {
                        values.push(ir.load(Abi::Ptr, ir.offset(addr, 16)));
                    }
                }
                Param::Indirect => values.push(addr),
            }
        }
        let ret = ir.invoke(self.function, &values);
        match self.result {
            Return::Scalar(_) => ir.store(dst, ret),
            Return::Unit => ir.store(dst, ir.byte(0)),
            Return::Indirect => {}
        }
    }

    pub fn bridge(&self, module: &mut Module<'_>, body: &TypedBody, wrapper: Value) {
        let ir = &module.ir;
        module
            .debug
            .wrapper(ir.builder, wrapper, body.id, module.checked);
        ir.position(ir.block(wrapper, "entry"));
        let args = (0..self.params.len())
            .map(|i| ir.array_get(ir.param(wrapper, 2), i))
            .collect::<Vec<_>>();
        self.call(ir, ir.param(wrapper, 0), &args);
        ir.ret(None);
        module.debug.clear(ir.builder);
    }
}
