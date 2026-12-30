//! Checked scalar MIR has no observable storage identity or destruction. Its
//! locals can use ordinary LLVM slots, which mem2reg promotes across branches.
use super::{
    llvm::{Abi, Ir, Value},
    Module, Result,
};
use crate::driver::CheckedProgram;
use crate::ids::{BodyId, ConstantId, LocalId, TypeId};
use crate::mir::*;
use crate::types::prelude::IntrinsicKind;
use crate::types::{FloatType, IntType, IntTypeExt, TypeKind};
use llvm_sys::core::*;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Scalar {
    Unit,
    Bool,
    Int(IntType),
    Float(FloatType),
}

impl Scalar {
    pub(super) fn of(kind: &TypeKind) -> Option<Self> {
        match *kind {
            TypeKind::Void => Some(Self::Unit),
            TypeKind::Bool => Some(Self::Bool),
            TypeKind::Integer(t) => Some(Self::Int(t)),
            TypeKind::Float(t) => Some(Self::Float(t)),
            _ => None,
        }
    }

    fn width(self) -> u32 {
        match self {
            Self::Unit | Self::Bool => 1,
            Self::Int(t) => t.width(),
            Self::Float(FloatType::F32) => 32,
            Self::Float(FloatType::F64) => 64,
        }
    }

    pub(super) fn abi(self) -> Abi {
        match self {
            Self::Float(FloatType::F32) => Abi::Float,
            Self::Float(FloatType::F64) => Abi::Double,
            _ => Abi::Int(self.width()),
        }
    }

    // The shared numeric runtime takes the low bits at the operand's width.
    // Conversions between these carriers are bit casts, including for NaNs.
    pub(super) fn decode_bits(self, ir: &Ir, bits: Value) -> Value {
        unsafe {
            let narrow = LLVMBuildIntCast2(
                ir.builder,
                bits,
                ir.ty(Abi::Int(self.width())),
                0,
                c"".as_ptr(),
            );
            LLVMBuildBitCast(ir.builder, narrow, ir.ty(self.abi()), c"".as_ptr())
        }
    }

    pub(super) fn load(self, ir: &Ir, ptr: Value) -> Value {
        if self == Self::Unit {
            self.decode_bits(ir, ir.i64(0))
        } else {
            ir.load(self.abi(), ptr)
        }
    }

    pub(super) fn bits(self, ir: &Ir, value: Value) -> Value {
        if self == Self::Unit {
            return ir.i64(0);
        }
        unsafe {
            let integer = LLVMBuildBitCast(
                ir.builder,
                value,
                ir.ty(Abi::Int(self.width())),
                c"".as_ptr(),
            );
            LLVMBuildIntCast2(ir.builder, integer, ir.ty(Abi::I64), 0, c"".as_ptr())
        }
    }

    fn number(self) -> usize {
        match self {
            Self::Bool => 0,
            Self::Int(i) => 1 + i as usize,
            Self::Float(FloatType::F32) => 10,
            Self::Float(FloatType::F64) => 11,
            Self::Unit => unreachable!("unit has no numeric operations"),
        }
    }
}

pub(super) fn numeric(kind: &TypeKind) -> Result<usize> {
    Scalar::of(kind)
        .filter(|s| *s != Scalar::Unit)
        .map(Scalar::number)
        .ok_or_else(|| format!("native arithmetic needs a concrete scalar, got {kind:?}"))
}

pub(super) fn constant_bits(constant: &Constant) -> Option<u64> {
    Some(match constant {
        Constant::Unit => 0,
        Constant::Bool(b) => u64::from(*b),
        Constant::Int { bits, .. } => *bits as u64,
        Constant::Float32Bits(bits) => u64::from(*bits),
        Constant::Float64Bits(bits) => *bits,
        Constant::ByteString { .. } => return None,
    })
}

/// A recursive call group can keep its scalar ABI if every member qualifies.
/// Propagate each ineligible body to its direct callers once.
pub(super) fn candidates(
    checked: &CheckedProgram,
    bodies: &BTreeMap<BodyId, &TypedBody>,
    foreign: &BTreeSet<BodyId>,
) -> BTreeMap<BodyId, Option<Value>> {
    let p = &checked.program;
    let mut result = BTreeMap::new();
    let mut callers: BTreeMap<BodyId, Vec<BodyId>> = BTreeMap::new();
    let mut excluded = Vec::new();
    for b in bodies.values().copied() {
        let eligible = !foreign.contains(&b.id)
            && b.kind == BodyKind::Function
            && p.signatures
                .get(b.signature)
                .is_some_and(|sig| sig.generic_params.is_empty())
            && b.iter_locals()
                .all(|(_, l)| Scalar::of(p.types.resolve(l.ty)).is_some())
            && b.places.iter().all(|(_, place)| place.is_direct())
            && b.iter_blocks().all(|(_, block)| {
                use OperationKind::*;
                if block.operations.iter().any(|op| {
                    !matches!(
                        op.kind,
                        ProofStart { .. }
                            | ProofAssert { .. }
                            | StorageLive(_)
                            | StorageDead(_)
                            | CheckPlace(_)
                            | Constant { .. }
                            | Copy { .. }
                            | Move { .. }
                            | Unary { .. }
                            | Binary { .. }
                            | Convert { .. }
                            | Store { .. }
                            | Drop { .. }
                            | Cleanup { .. }
                    )
                }) {
                    return false;
                }
                match &block.terminator.kind {
                    TerminatorKind::Call {
                        target: CallTarget::Direct(callee),
                        type_arguments,
                        ..
                    } if type_arguments.is_empty() => {
                        callers.entry(*callee).or_default().push(b.id);
                        true
                    }
                    TerminatorKind::Call {
                        target: CallTarget::Intrinsic(id),
                        ..
                    } => p
                        .definitions
                        .intrinsic(*id)
                        .is_some_and(|i| matches!(i.intrinsic_kind, IntrinsicKind::BitCast)),
                    TerminatorKind::Goto(_)
                    | TerminatorKind::Branch { .. }
                    | TerminatorKind::Return
                    | TerminatorKind::Abort
                    | TerminatorKind::Unreachable => true,
                    _ => false,
                }
            });
        if eligible {
            result.insert(b.id, None);
        } else {
            excluded.push(b.id);
        }
    }
    while let Some(callee) = excluded.pop() {
        for caller in callers.remove(&callee).into_iter().flatten() {
            if result.remove(&caller).is_some() {
                excluded.push(caller);
            }
        }
    }
    result
}

pub(super) fn scalar_type(module: &Module<'_>, ty: TypeId) -> Scalar {
    Scalar::of(module.types.resolve(ty)).expect("scalar body has only scalar locals")
}

fn parameters(module: &Module<'_>, body: &TypedBody) -> Vec<LocalId> {
    let mut params = Vec::new();
    for (id, local) in body.iter_locals() {
        if local.role == LocalRole::Parameter {
            if let Some(product) = module.product(body.id, id) {
                params.extend_from_slice(&product.fields);
            } else {
                params.push(id);
            }
        }
    }
    params
}

fn result_abi(module: &Module<'_>, body: &TypedBody) -> Abi {
    if let Some(product) = module.product(body.id, body.return_local) {
        return module.ir.product_type(
            product
                .fields
                .iter()
                .map(|&id| scalar_type(module, body.locals[id].ty).abi()),
        );
    }
    match scalar_type(module, body.locals[body.return_local].ty) {
        Scalar::Unit => Abi::Void,
        ty => ty.abi(),
    }
}

/// Erased callers pass addresses of concrete values. Only products made
/// entirely of trivial scalar fields can use this flattened signature.
pub(super) fn take_argument(
    module: &mut Module<'_>,
    body: &TypedBody,
    id: LocalId,
    ptr: Value,
    args: &mut Vec<Value>,
) -> Result<()> {
    if let Some(product) = module.product(body.id, id) {
        let layout = module.layout(product.ty)?;
        for (index, &field) in product.fields.iter().enumerate() {
            let ty = scalar_type(module, body.locals[field].ty);
            let src = module.ir.offset(ptr, layout.fields[index].offset);
            args.push(ty.load(&module.ir, src));
        }
    } else {
        let ty = scalar_type(module, body.locals[id].ty);
        args.push(ty.load(&module.ir, ptr));
    }
    Ok(())
}

pub(super) fn write_product(
    module: &mut Module<'_>,
    body: &TypedBody,
    dst: Value,
    result: Value,
) -> Result<()> {
    let product = module.product(body.id, body.return_local).unwrap();
    let layout = module.layout(product.ty)?;
    let ir = &module.ir;
    for (index, field) in layout.fields.iter().enumerate() {
        ir.store(ir.offset(dst, field.offset), ir.extract(result, index));
    }
    Ok(())
}

pub(super) fn declare(module: &mut Module<'_>, body: &TypedBody) -> Value {
    if let Some(f) = module.scalars[&body.id] {
        return f;
    }
    let params = parameters(module, body)
        .into_iter()
        .map(|id| scalar_type(module, body.locals[id].ty).abi())
        .collect::<Vec<_>>();
    let abi = result_abi(module, body);
    let f = module.ir.function(
        &format!("sl_scalar_{}", body.id.index()),
        abi,
        &params,
        true,
    );
    module.scalars.insert(body.id, Some(f));
    f
}

pub(super) fn emit(module: &mut Module<'_>, body: &TypedBody, wrapper: Value) -> Result<()> {
    let function = declare(module, body);
    let result = scalar_type(module, body.locals[body.return_local].ty);
    module
        .debug
        .wrapper(module.ir.builder, wrapper, body.id, module.checked);
    module.ir.position(module.ir.block(wrapper, "entry"));
    let mut args = Vec::new();
    for (i, (id, _)) in body
        .iter_locals()
        .filter(|(_, l)| l.role == LocalRole::Parameter)
        .enumerate()
    {
        let ptr = module.ir.array_get(module.ir.param(wrapper, 2), i);
        take_argument(module, body, id, ptr, &mut args)?;
    }
    let ret = module.ir.invoke(function, &args);
    let out = module.ir.param(wrapper, 0);
    if module.product(body.id, body.return_local).is_some() {
        write_product(module, body, out, ret)?;
    } else {
        let value = if result == Scalar::Unit {
            result.decode_bits(&module.ir, module.ir.i64(0))
        } else {
            ret
        };
        module.ir.store(out, value);
    }
    module.ir.ret(None);

    module.debug.clear(module.ir.builder);
    module.debug.function(function, body.id, module.checked);
    module.ir.position(module.ir.block(function, "entry"));
    let mut slots = Vec::new();
    for (_, local) in body.iter_locals() {
        let ty = scalar_type(module, local.ty);
        let slot =
            unsafe { LLVMBuildAlloca(module.ir.builder, module.ir.ty(ty.abi()), c"".as_ptr()) };
        slots.push((ty, slot));
    }
    for (i, id) in parameters(module, body).into_iter().enumerate() {
        module
            .ir
            .store(slots[id.index()].1, module.ir.param(function, i as u32));
    }
    let blocks = body
        .iter_blocks()
        .map(|(id, _)| module.ir.block(function, &format!("bb{}", id.index())))
        .collect::<Vec<_>>();
    module.ir.br(blocks[body.entry.index()]);
    let mut frame = Frame {
        module,
        body,
        slots,
    };
    for (id, block) in body.iter_blocks() {
        frame.module.ir.position(blocks[id.index()]);
        for op in &block.operations {
            frame.module.debug.location(
                frame.module.ir.builder,
                op.source.primary,
                frame.module.checked,
            );
            frame.operation(function, op)?;
        }
        frame.module.debug.location(
            frame.module.ir.builder,
            block.terminator.source.primary,
            frame.module.checked,
        );
        match &block.terminator.kind {
            TerminatorKind::Goto(b) => frame.module.ir.br(blocks[b.index()]),
            TerminatorKind::Branch {
                condition,
                then_block,
                else_block,
            } => {
                let (_, cond) = frame.operand(*condition)?;
                unsafe {
                    LLVMBuildCondBr(
                        frame.module.ir.builder,
                        cond,
                        blocks[then_block.index()],
                        blocks[else_block.index()],
                    );
                }
            }
            TerminatorKind::Call {
                target,
                arguments,
                destination,
                continuation,
                ..
            } => {
                let mut args = Vec::with_capacity(arguments.len());
                for arg in arguments {
                    if let Operand::Local(id) = arg.operand {
                        if let Some(product) = frame.module.product(body.id, id) {
                            args.extend(product.fields.iter().map(|&field| frame.load(field).1));
                            continue;
                        }
                    }
                    args.push(frame.operand(arg.operand)?.1);
                }
                let local = body.places[*destination].base;
                let result_type = frame.slots[local.index()].0;
                let ret = match target {
                    CallTarget::Direct(id) => {
                        frame.module.instance(*id, vec![])?;
                        let callee = declare(frame.module, frame.module.bodies[id]);
                        frame.module.ir.invoke(callee, &args)
                    }
                    CallTarget::Intrinsic(id) => match frame
                        .module
                        .checked
                        .program
                        .definitions
                        .intrinsic(*id)
                        .expect("registered scalar intrinsic")
                        .intrinsic_kind
                    {
                        IntrinsicKind::BitCast => unsafe {
                            let ir = &frame.module.ir;
                            LLVMBuildBitCast(
                                ir.builder,
                                args[0],
                                ir.ty(result_type.abi()),
                                c"".as_ptr(),
                            )
                        },
                        _ => unreachable!("unsupported scalar intrinsic"),
                    },
                    _ => unreachable!("unsupported scalar call"),
                };
                if let Some(product) = frame.module.product(body.id, local).filter(|_| {
                    matches!(target, CallTarget::Direct(id) if {
                        let callee = frame.module.bodies[id];
                        frame.module.product(*id, callee.return_local).is_some()
                    })
                }) {
                    for (i, &field) in product.fields.iter().enumerate() {
                        frame.store(field, frame.module.ir.extract(ret, i));
                    }
                } else if result_type != Scalar::Unit {
                    frame.store(local, ret);
                }
                frame.module.ir.br(blocks[continuation.index()]);
            }
            TerminatorKind::Return => {
                let v = if let Some(product) = frame.module.product(body.id, body.return_local) {
                    let abi = result_abi(frame.module, body);
                    Some(
                        frame
                            .module
                            .ir
                            .product(abi, product.fields.iter().map(|&id| frame.load(id).1)),
                    )
                } else {
                    (result != Scalar::Unit).then(|| frame.load(body.return_local).1)
                };
                frame.module.ir.ret(v);
            }
            TerminatorKind::Abort => frame
                .module
                .abort("source abort", block.terminator.source.primary),
            TerminatorKind::Unreachable => frame.module.ir.unreachable(),
            _ => unreachable!("unsupported scalar terminator"),
        }
    }
    Ok(())
}

struct Frame<'a, 'm> {
    module: &'a mut Module<'m>,
    body: &'a TypedBody,
    slots: Vec<(Scalar, Value)>,
}

impl Frame<'_, '_> {
    fn constant(&self, id: ConstantId) -> Result<(Scalar, Value)> {
        let constant = self
            .module
            .checked
            .program
            .constants
            .get(id)
            .ok_or("missing scalar constant")?;
        let bits = constant_bits(constant).ok_or("invalid scalar constant")?;
        let ty = scalar_type(
            self.module,
            constant
                .type_id(&self.module.types)
                .ok_or("untyped scalar constant")?,
        );
        Ok((
            ty,
            ty.decode_bits(&self.module.ir, self.module.ir.i64(bits)),
        ))
    }
    fn load(&self, id: LocalId) -> (Scalar, Value) {
        let (ty, slot) = self.slots[id.index()];
        (ty, ty.load(&self.module.ir, slot))
    }
    fn store(&self, id: LocalId, value: Value) {
        self.module.ir.store(self.slots[id.index()].1, value);
    }
    fn operand(&self, op: Operand) -> Result<(Scalar, Value)> {
        match op {
            Operand::Constant(id) => self.constant(id),
            Operand::Local(id) => Ok(self.load(id)),
        }
    }
    fn operation(&mut self, function: Value, operation: &Operation) -> Result<()> {
        use OperationKind::*;
        let (dst, value) = match operation.kind {
            ProofStart { .. } => return Ok(()),
            ProofAssert { site, condition } => {
                let (_, valid) = self.operand(condition)?;
                self.module.proof_assert(
                    function,
                    self.body.id,
                    site,
                    valid,
                    operation.source.primary,
                );
                return Ok(());
            }
            StorageLive(_) | StorageDead(_) | CheckPlace(_) | Drop { .. } | Cleanup { .. } => {
                return Ok(())
            }
            Store {
                destination,
                incoming,
            } => {
                self.store(destination, self.operand(incoming)?.1);
                return Ok(());
            }
            Constant { value, destination } => (destination, self.constant(value)?.1),
            Copy {
                source,
                destination,
            }
            | Move {
                source,
                destination,
            } => (destination, self.load(self.body.places[source].base).1),
            Unary {
                op,
                argument,
                destination,
            } => {
                let (ty, v) = self.operand(argument)?;
                let ir = &mut self.module.ir;
                let n = ir.call(
                    "rt_unary",
                    Abi::I64,
                    &[ir.i32(op as usize), ir.i32(ty.number()), ty.bits(ir, v)],
                );
                (destination, ty.decode_bits(ir, n))
            }
            Binary {
                op,
                left,
                right,
                destination,
            } => {
                let (ty, a) = self.operand(left)?;
                let (_, b) = self.operand(right)?;
                let result = self.slots[self.body.places[destination].base.index()].0;
                let ir = &mut self.module.ir;
                let n = ir.call(
                    "rt_binary",
                    Abi::I64,
                    &[
                        ir.i32(op as usize),
                        ir.i32(ty.number()),
                        ty.bits(ir, a),
                        ty.bits(ir, b),
                    ],
                );
                (destination, result.decode_bits(ir, n))
            }
            Convert {
                argument,
                destination,
                ..
            } => {
                let (from, v) = self.operand(argument)?;
                let to = self.slots[self.body.places[destination].base.index()].0;
                let ir = &mut self.module.ir;
                let n = ir.call(
                    "rt_cast",
                    Abi::I64,
                    &[ir.i32(from.number()), ir.i32(to.number()), from.bits(ir, v)],
                );
                (destination, to.decode_bits(ir, n))
            }
            _ => unreachable!("unsupported scalar operation"),
        };
        self.store(self.body.places[dst].base, value);
        Ok(())
    }
}
