use super::*;
use crate::types::{FloatType, IntType};

impl Function<'_, '_> {
    pub(super) fn operand(&mut self, op: Operand) -> Result<Value> {
        match op {
            Operand::Local(id) => Ok(self.local(id)),
            Operand::Constant(id) => {
                let dst = self.scratch();
                self.constant(dst, id)?;
                Ok(dst)
            }
        }
    }
    fn constant(&mut self, dst: Value, id: ConstantId) -> Result<()> {
        let pool = &self.module.checked.program.constants;
        let ir = &mut self.module.ir;
        let bits = match pool.get(id).ok_or("missing constant")? {
            Constant::Unit => 0,
            Constant::Bool(b) => u64::from(*b),
            Constant::Float32Bits(bits) => u64::from(*bits),
            Constant::Float64Bits(bits) => *bits,
            Constant::Int { bits, .. } => *bits as u64,
            Constant::ByteString { .. } => {
                let bytes = pool.bytes(id).ok_or("missing constant bytes")?;
                let data = ir.bytes(bytes);
                ir.call("rt_bytes", Void, &[dst, data, ir.i64(bytes.len() as u64)]);
                return Ok(());
            }
        };
        ir.call("rt_scalar", Void, &[dst, ir.i64(bits)]);
        Ok(())
    }
    pub(super) fn bits(&mut self, op: Operand) -> Result<Value> {
        let cell = self.operand(op)?;
        Ok(self.module.ir.call("rt_bits", I64, &[cell]))
    }
    fn scalar_kind(&mut self, op: Operand) -> Result<usize> {
        let ty = match op {
            Operand::Local(id) => self.concrete(self.body.locals[id].ty),
            Operand::Constant(id) => self
                .module
                .checked
                .program
                .constants
                .get(id)
                .and_then(|c| c.type_id(&self.module.types))
                .ok_or("untyped constant")?,
        };
        numeric(self.module.types.resolve(ty))
    }
    pub(super) fn operation(&mut self, operation: &OperationKind) -> Result<()> {
        use OperationKind::*;
        match operation {
            StorageLive(_) => {}
            StorageDead(id) => {
                self.module.ir.call("rt_drop", Void, &[self.local(*id)]);
            }
            CheckPlace(id) => {
                self.place(*id)?;
            }
            ResolvePlace { source, handle } => {
                let src = self.place(*source)?.0;
                self.module
                    .ir
                    .call("rt_ref", Void, &[self.local(*handle), src]);
            }
            Constant { value, destination } => {
                let dst = self.place(*destination)?.0;
                self.constant(dst, *value)?;
            }
            Borrow {
                source,
                destination,
                ..
            } => {
                let (src, _, parent) = self.place_with_parent(*source)?;
                let (dst, ty) = self.place(*destination)?;
                let is_slice = matches!(self.module.types.resolve(ty),TypeKind::Reference{target,..}
                    if matches!(self.module.types.resolve(*target),TypeKind::Slice{..}));
                self.module.ir.call(
                    "rt_borrow",
                    Void,
                    &[dst, src, parent, self.module.ir.i32(is_slice.into())],
                );
            }
            Copy {
                source,
                destination,
            }
            | Move {
                source,
                destination,
            } => {
                let src = self.place(*source)?.0;
                let dst = self.place(*destination)?.0;
                let name = if matches!(operation, Copy { .. }) {
                    "rt_copy"
                } else {
                    "rt_move"
                };
                self.module.ir.call(name, Void, &[dst, src]);
            }
            Construct {
                kind,
                fields,
                destination,
            } => {
                let (dst, ty) = self.place(*destination)?;
                let fields = fields
                    .iter()
                    .copied()
                    .map(|f| self.operand(f))
                    .collect::<Result<Vec<_>>>()?;
                if let AggregateKind::ClosureEnvironment { body } = kind {
                    let callee = self.module.instance(*body, self.bindings.clone())?;
                    let copy = self
                        .module
                        .checked
                        .program
                        .definitions
                        .closure_copyable(*body)
                        .unwrap_or(false);
                    let argv = self.argv(&fields);
                    let ir = &mut self.module.ir;
                    ir.call(
                        "sl_closure",
                        Void,
                        &[dst, callee, ir.i32(fields.len()), argv, ir.i32(copy.into())],
                    );
                } else {
                    let (shape, tag) = match kind {
                        AggregateKind::Tuple(_) => (0, 0),
                        AggregateKind::InlineArray { .. } => (1, 0),
                        AggregateKind::Array { .. } => (2, 0),
                        AggregateKind::Record(id) | AggregateKind::CallableEnvironment(id) => {
                            (3, id.index())
                        }
                        AggregateKind::Variant(id, _) => (4, id.index()),
                        AggregateKind::Box(_) => (5, 0),
                        AggregateKind::ClosureEnvironment { .. } => unreachable!(),
                    };
                    let hook = match self.module.types.resolve(ty).clone() {
                        TypeKind::Nominal {
                            definition,
                            arguments,
                        } => self.module.hook(definition, arguments)?,
                        _ => self.module.ir.null(),
                    };
                    let ir = &mut self.module.ir;
                    ir.call(
                        "rt_agg",
                        Void,
                        &[
                            dst,
                            ir.i32(shape),
                            ir.i32(tag),
                            ir.i64(fields.len() as u64),
                            hook,
                        ],
                    );
                    for (i, src) in fields.into_iter().enumerate() {
                        let field = ir.call("rt_field", Ptr, &[dst, ir.i64(i as u64)]);
                        ir.call("rt_move", Void, &[field, src]);
                    }
                }
            }
            Unary {
                op,
                argument,
                destination,
            } => {
                let ty = self.scalar_kind(*argument)?;
                let v = self.bits(*argument)?;
                let dst = self.place(*destination)?.0;
                let ir = &mut self.module.ir;
                let result = ir.call("rt_unary", I64, &[ir.i32(*op as usize), ir.i32(ty), v]);
                ir.call("rt_scalar", Void, &[dst, result]);
            }
            Binary {
                op,
                left,
                right,
                destination,
            } => {
                let ty = self.scalar_kind(*left)?;
                let a = self.bits(*left)?;
                let b = self.bits(*right)?;
                let dst = self.place(*destination)?.0;
                let ir = &mut self.module.ir;
                let result = ir.call("rt_binary", I64, &[ir.i32(*op as usize), ir.i32(ty), a, b]);
                ir.call("rt_scalar", Void, &[dst, result]);
            }
            Convert {
                argument,
                target,
                destination,
            } => {
                let from = self.scalar_kind(*argument)?;
                let to = numeric(&target.type_kind())?;
                let v = self.bits(*argument)?;
                let dst = self.place(*destination)?.0;
                let ir = &mut self.module.ir;
                let result = ir.call("rt_cast", I64, &[ir.i32(from), ir.i32(to), v]);
                ir.call("rt_scalar", Void, &[dst, result]);
            }
            Store {
                destination,
                incoming,
            } => {
                let src = self.operand(*incoming)?;
                self.module
                    .ir
                    .call("rt_move", Void, &[self.local(*destination), src]);
            }
            Drop { target, .. } => {
                let cell = self.place(*target)?.0;
                self.module.ir.call("rt_drop", Void, &[cell]);
            }
            Cleanup { set, .. } => {
                let set = self
                    .module
                    .checked
                    .program
                    .cleanup_sets
                    .get(*set)
                    .ok_or("missing MIR cleanup set")?;
                let roots = set
                    .roots
                    .iter()
                    .map(|&id| self.place(id).map(|p| p.0))
                    .collect::<Result<Vec<_>>>()?;
                let argv = self.argv(&roots);
                self.module.ir.call(
                    "rt_cleanup",
                    Void,
                    &[self.module.ir.i64(roots.len() as u64), argv],
                );
            }
        }
        Ok(())
    }
}

fn numeric(kind: &TypeKind) -> Result<usize> {
    match kind {
        TypeKind::Bool => Ok(0),
        TypeKind::Integer(i) => Ok(match i {
            IntType::I8 => 1,
            IntType::I16 => 2,
            IntType::I32 => 3,
            IntType::I64 => 4,
            IntType::U8 => 5,
            IntType::U16 => 6,
            IntType::U32 => 7,
            IntType::U64 => 8,
            IntType::Usize => 9,
        }),
        TypeKind::Float(FloatType::F32) => Ok(10),
        TypeKind::Float(FloatType::F64) => Ok(11),
        _ => Err(format!(
            "native arithmetic needs a concrete scalar, got {kind:?}"
        )),
    }
}
