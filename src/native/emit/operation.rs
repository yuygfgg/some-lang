use super::*;
use crate::native::emit::scalar::{constant_bits, numeric};

impl Function<'_, '_> {
    pub(super) fn operand(&mut self, op: Operand) -> Result<Value> {
        match op {
            Operand::Local(id) => match self.locals[id.index()] {
                Slot::Cell(cell) | Slot::Plain(cell) | Slot::Projected(cell) => Ok(cell),
                src @ Slot::Bits(_) => {
                    let dst = self.scratch();
                    Slot::Cell(dst).transfer(&mut self.module.ir, src, false);
                    Ok(dst)
                }
            },
            Operand::Constant(id) => {
                let dst = self.scratch();
                self.constant(Slot::Cell(dst), id)?;
                Ok(dst)
            }
        }
    }
    fn constant(&mut self, dst: Slot, id: ConstantId) -> Result<()> {
        let pool = &self.module.checked.program.constants;
        let constant = pool.get(id).ok_or("missing constant")?;
        let ir = &mut self.module.ir;
        if let Some(bits) = constant_bits(constant) {
            dst.write(ir, ir.i64(bits));
        } else {
            let (Slot::Cell(cell) | Slot::Plain(cell)) = dst else {
                return Err("byte string in a scalar slot".into());
            };
            let bytes = pool.bytes(id).ok_or("missing constant bytes")?;
            let data = ir.bytes(bytes);
            ir.call("rt_bytes", Void, &[cell, data, ir.i64(bytes.len() as u64)]);
        }
        Ok(())
    }
    pub(super) fn bits(&mut self, op: Operand) -> Result<Value> {
        match op {
            Operand::Local(id) => Ok(self.locals[id.index()].read(&mut self.module.ir, false)),
            Operand::Constant(id) => {
                let bits = self
                    .module
                    .checked
                    .program
                    .constants
                    .get(id)
                    .and_then(constant_bits)
                    .ok_or("expected numeric constant")?;
                Ok(self.module.ir.i64(bits))
            }
        }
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
                if let Slot::Cell(cell) = self.locals[id.index()] {
                    self.module.ir.call("rt_drop", Void, &[cell]);
                }
            }
            CheckPlace(id) => {
                self.slot(*id)?;
            }
            Constant { value, destination } => {
                let dst = self.slot(*destination)?;
                self.constant(dst, *value)?;
            }
            Borrow {
                source,
                destination,
                ..
            } => {
                let (src, _, parent) = self.place_with_parent(*source)?;
                let (dst, ty) = self.place(*destination)?;
                let mut is_slice = false;
                if let TypeKind::Reference { target, .. } = self.module.types.resolve(ty) {
                    is_slice = matches!(self.module.types.resolve(*target), TypeKind::Slice { .. });
                    if self.plain_reference(*target) {
                        let borrow = if is_slice {
                            "rt_plain_slice"
                        } else {
                            "rt_plain_ref"
                        };
                        self.module.ir.call(borrow, Void, &[dst, src]);
                        return Ok(());
                    }
                }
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
                let src = self.slot(*source)?;
                let dst = self.slot(*destination)?;
                dst.transfer(&mut self.module.ir, src, matches!(operation, Move { .. }));
            }
            Construct {
                kind,
                fields,
                destination,
            } => {
                let (dst, ty) = self.place(*destination)?;
                if let AggregateKind::Array { element } = kind {
                    let element = self.concrete(*element);
                    if self.packable(element) {
                        let values = fields
                            .iter()
                            .map(|&f| self.bits(f))
                            .collect::<Result<Vec<_>>>()?;
                        let ir = &mut self.module.ir;
                        let data =
                            ir.call("rt_scalar_array", Ptr, &[dst, ir.i64(values.len() as u64)]);
                        for (i, bits) in values.into_iter().enumerate() {
                            ir.init_bits(data, i, bits);
                        }
                        return Ok(());
                    }
                }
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
                        AggregateKind::Record(id) => (3, id.index()),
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
                let dst = self.slot(*destination)?;
                let ir = &mut self.module.ir;
                let result = ir.call("rt_unary", I64, &[ir.i32(*op as usize), ir.i32(ty), v]);
                dst.write(ir, result);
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
                let dst = self.slot(*destination)?;
                let ir = &mut self.module.ir;
                let result = ir.call("rt_binary", I64, &[ir.i32(*op as usize), ir.i32(ty), a, b]);
                dst.write(ir, result);
            }
            Convert {
                argument,
                target,
                destination,
            } => {
                let from = self.scalar_kind(*argument)?;
                let to = numeric(&target.type_kind())?;
                let v = self.bits(*argument)?;
                let dst = self.slot(*destination)?;
                let ir = &mut self.module.ir;
                let result = ir.call("rt_cast", I64, &[ir.i32(from), ir.i32(to), v]);
                dst.write(ir, result);
            }
            Store {
                destination,
                incoming,
            } => {
                let dst = self.locals[destination.index()];
                match *incoming {
                    Operand::Local(src) => {
                        dst.transfer(&mut self.module.ir, self.locals[src.index()], true)
                    }
                    Operand::Constant(id) => self.constant(dst, id)?,
                }
            }
            Drop { target, .. } => match self.slot(*target)? {
                Slot::Cell(cell) => {
                    self.module.ir.call("rt_drop", Void, &[cell]);
                }
                Slot::Projected(cell) => {
                    self.module.ir.call("rt_clear_bits", Void, &[cell]);
                }
                _ => {}
            },
            Cleanup { set, .. } => {
                let set = self
                    .module
                    .checked
                    .program
                    .cleanup_sets
                    .get(*set)
                    .ok_or("missing MIR cleanup set")?;
                let mut roots = Vec::new();
                for &id in &set.roots {
                    if let Slot::Cell(cell) = self.slot(id)? {
                        roots.push(cell);
                    }
                }
                match roots.as_slice() {
                    [] => {}
                    [cell] => {
                        self.module.ir.call("rt_drop", Void, &[*cell]);
                    }
                    _ => {
                        let argv = self.argv(&roots);
                        self.module.ir.call(
                            "rt_cleanup",
                            Void,
                            &[self.module.ir.i64(roots.len() as u64), argv],
                        );
                    }
                }
            }
        }
        Ok(())
    }
}
