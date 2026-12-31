use super::*;
use crate::native::emit::scalar::{constant_bits, numeric, Scalar};

impl Function<'_, '_> {
    pub(super) fn operand(&mut self, op: Operand) -> Result<Storage> {
        match op {
            Operand::Local(id) => Ok(self.local(id)),
            Operand::Constant(id) => {
                let ty = self.operand_type(op)?;
                let dst = Storage::new(self.module.storage(ty)?, ty);
                self.constant(dst, id)?;
                Ok(dst)
            }
        }
    }

    fn constant(&mut self, dst: Storage, id: ConstantId) -> Result<()> {
        let pool = &self.module.checked.program.constants;
        let constant = pool.get(id).ok_or("missing MIR constant")?;
        if let Some(bits) = constant_bits(constant) {
            self.write_bits(dst, self.module.ir.i64(bits))?;
        } else {
            let bytes = pool.bytes(id).ok_or("missing byte string")?;
            let data = self.module.ir.bytes(bytes);
            let ir = &self.module.ir;
            ir.store(dst.addr, data);
            ir.store(ir.offset(dst.addr, 8), ir.i64(bytes.len() as u64));
            ir.store(ir.offset(dst.addr, 16), data);
            ir.store(ir.offset(dst.addr, 24), ir.null());
        }
        Ok(())
    }

    fn operand_type(&self, op: Operand) -> Result<TypeId> {
        match op {
            Operand::Local(id) => Ok(self.local(id).ty),
            Operand::Constant(id) => self
                .module
                .checked
                .program
                .constants
                .get(id)
                .and_then(|c| c.type_id(&self.module.types))
                .ok_or_else(|| "untyped native constant".into()),
        }
    }

    pub(super) fn read_bits(&self, src: Storage) -> Result<Value> {
        let ty = Scalar::of(self.module.types.resolve(src.ty)).ok_or_else(|| {
            format!(
                "expected scalar, got {:?}",
                self.module.types.resolve(src.ty)
            )
        })?;
        let ir = &self.module.ir;
        Ok(ty.bits(ir, ty.load(ir, src.addr)))
    }

    pub(super) fn bits(&self, op: Operand) -> Result<Value> {
        match op {
            Operand::Local(id) => self.read_bits(self.local(id)),
            Operand::Constant(id) => self
                .module
                .checked
                .program
                .constants
                .get(id)
                .and_then(constant_bits)
                .map(|bits| self.module.ir.i64(bits))
                .ok_or_else(|| "expected numeric constant".into()),
        }
    }

    pub(super) fn write_bits(&self, dst: Storage, bits: Value) -> Result<()> {
        let ty = Scalar::of(self.module.types.resolve(dst.ty))
            .ok_or("non-numeric native destination")?;
        let ir = &self.module.ir;
        ir.store(dst.addr, ty.decode_bits(ir, bits));
        Ok(())
    }

    // The MIR separates old-value cleanup from initialization. Plain data
    // moves and copies lower to fixed-size LLVM operations, even for products.
    pub(super) fn transfer(&mut self, dst: Storage, src: Storage, take: bool) -> Result<()> {
        if dst.addr == src.addr {
            return Ok(());
        }
        let layout = self.module.layout(src.ty)?;
        let out = self.module.layout(dst.ty)?;
        if layout.size != out.size {
            return Err(format!(
                "incompatible native transfer {:?} -> {:?} in {}",
                self.module.types.resolve(src.ty),
                self.module.types.resolve(dst.ty),
                self.body.id
            ));
        }
        if !take && layout.managed {
            let desc = self.module.descriptor(src.ty)?;
            self.module
                .ir
                .call("rt_copy", Void, &[dst.addr, src.addr, desc]);
        } else {
            let ir = &self.module.ir;
            ir.copy(dst.addr, src.addr, layout.size);
            if take && layout.managed {
                ir.zero(src.addr, layout.size);
            }
        }
        if take {
            self.mark(src, false);
        }
        self.mark(dst, true);
        Ok(())
    }

    fn construct(&mut self, kind: &AggregateKind, fields: &[Operand], dst: Storage) -> Result<()> {
        let args = fields
            .iter()
            .map(|&op| self.operand(op))
            .collect::<Result<Vec<_>>>()?;
        match kind {
            AggregateKind::ClosureEnvironment { body } => {
                let callee = self.module.instance(*body, self.bindings.clone())?;
                let copy = self
                    .module
                    .checked
                    .program
                    .definitions
                    .closure_copyable(*body)
                    .unwrap_or(false);
                let desc = self
                    .module
                    .record_descriptor(args.iter().map(|v| v.ty).collect())?;
                let argv = self.argv(&args);
                let ir = &mut self.module.ir;
                ir.call(
                    "sl_closure",
                    Void,
                    &[dst.addr, callee, desc, argv, ir.i32(copy.into())],
                );
            }
            AggregateKind::Box(_) => {
                self.prelude("boxed", dst, Some(args[0].ty), &args)?;
            }
            AggregateKind::Array { element } | AggregateKind::InlineArray { element, .. } => {
                let element = self.concrete(*element);
                let stride = self.module.layout(element)?.size;
                let data = if matches!(kind, AggregateKind::Array { .. }) {
                    let desc = self.module.descriptor(element)?;
                    let ir = &mut self.module.ir;
                    ir.call(
                        "rt_array_init",
                        Void,
                        &[dst.addr, ir.i64(args.len() as u64), desc],
                    );
                    ir.load(Ptr, dst.addr)
                } else {
                    dst.addr
                };
                for (i, src) in args.into_iter().enumerate() {
                    let field =
                        Storage::new(self.module.ir.offset(data, i as u64 * stride), element);
                    self.transfer(field, src, true)?;
                }
            }
            AggregateKind::Tuple(_) | AggregateKind::Record(_) | AggregateKind::Variant(..) => {
                let layout = self.module.layout(dst.ty)?;
                let tag = if let AggregateKind::Variant(id, _) = kind {
                    let tag = id.index() as u32 + 1;
                    self.module
                        .ir
                        .store(dst.addr, self.module.ir.i32(tag as usize));
                    tag
                } else {
                    if layout.hook.is_some() {
                        self.module.ir.store(dst.addr, self.module.ir.byte(1));
                    }
                    0
                };
                for (i, src) in args.into_iter().enumerate() {
                    let field = self.field(dst, tag, i)?;
                    self.transfer(field, src, true)?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn operation(&mut self, operation: &Operation) -> Result<()> {
        use OperationKind::*;
        let op = &operation.kind;
        match op {
            ProofStart { .. } | StorageLive(_) => {}
            ProofAssert { site, condition } => {
                let bits = self.bits(*condition)?;
                let valid = Scalar::Bool.decode_bits(&self.module.ir, bits);
                self.module.proof_assert(
                    self.func,
                    self.body.id,
                    *site,
                    valid,
                    operation.source.primary,
                );
            }
            StorageDead(id) => self.drop_value(self.local(*id))?,
            CheckPlace(id) => {
                self.place(*id)?;
            }
            Constant { value, destination } => {
                let dst = self.place(*destination)?;
                self.constant(dst, *value)?;
                self.mark(dst, true);
            }
            Borrow {
                source,
                destination,
                ..
            } => {
                let (src, parent) = self.project(*source)?;
                let dst = self.place(*destination)?;
                let layout = self.module.layout(dst.ty)?;
                let slice = layout.kind == Kind::Slice;
                let opaque_size = self.module.opaque_view_size(src.ty);
                let ir = &mut self.module.ir;
                let loan = if self.module.track_loans {
                    ir.call("rt_borrow_loan", Ptr, &[parent, ir.i32(slice.into())])
                } else {
                    ir.null()
                };
                if let Some(size) = opaque_size {
                    // Reborrow the same logical positions with a new loan.
                    if !slice || size != layout.size {
                        return Err("incompatible sequence reborrow".into());
                    }
                    ir.copy(dst.addr, src.addr, size);
                    ir.store(ir.offset(dst.addr, 24), loan);
                } else if slice {
                    let view = self.view(src)?;
                    self.write_view(dst, view, loan);
                } else {
                    ir.store(dst.addr, src.addr);
                    ir.store(ir.offset(dst.addr, 8), loan);
                }
                self.mark(dst, true);
            }
            Copy {
                source,
                destination,
            }
            | Move {
                source,
                destination,
            } => {
                let src = self.place(*source)?;
                let dst = self.place(*destination)?;
                self.transfer(dst, src, matches!(op, Move { .. }))?;
            }
            Construct {
                kind,
                fields,
                destination,
            } => {
                let dst = self.place(*destination)?;
                self.construct(kind, fields, dst)?;
                self.mark(dst, true);
            }
            Unary {
                op,
                argument,
                destination,
            } => {
                let n = numeric(self.module.types.resolve(self.operand_type(*argument)?))?;
                let v = self.bits(*argument)?;
                let dst = self.place(*destination)?;
                let ir = &mut self.module.ir;
                let result = ir.call("rt_unary", I64, &[ir.i32(*op as usize), ir.i32(n), v]);
                self.write_bits(dst, result)?;
                self.mark(dst, true);
            }
            Binary {
                op,
                left,
                right,
                destination,
            } => {
                let n = numeric(self.module.types.resolve(self.operand_type(*left)?))?;
                let a = self.bits(*left)?;
                let b = self.bits(*right)?;
                let dst = self.place(*destination)?;
                let ir = &mut self.module.ir;
                let result = ir.call("rt_binary", I64, &[ir.i32(*op as usize), ir.i32(n), a, b]);
                self.write_bits(dst, result)?;
                self.mark(dst, true);
            }
            Convert {
                argument,
                target,
                destination,
            } => {
                let from = numeric(self.module.types.resolve(self.operand_type(*argument)?))?;
                let to = numeric(&target.type_kind())?;
                let v = self.bits(*argument)?;
                let dst = self.place(*destination)?;
                let ir = &mut self.module.ir;
                let result = ir.call("rt_cast", I64, &[ir.i32(from), ir.i32(to), v]);
                self.write_bits(dst, result)?;
                self.mark(dst, true);
            }
            Store {
                destination,
                incoming,
            } => {
                let dst = self.local(*destination);
                let src = self.operand(*incoming)?;
                if dst.addr != src.addr {
                    self.drop_value(dst)?;
                    self.transfer(dst, src, true)?;
                }
            }
            Drop { target, .. } => {
                let dst = self.place(*target)?;
                self.drop_value(dst)?;
            }
            Cleanup { set, .. } => {
                let set = self
                    .module
                    .checked
                    .program
                    .cleanup_sets
                    .get(*set)
                    .ok_or("missing MIR cleanup set")?;
                let mut roots = Vec::new();
                let mut independent = true;
                for &id in &set.roots {
                    let root = self.place(id)?;
                    let layout = self.module.layout(root.ty)?;
                    if layout.managed {
                        independent &= layout.independent;
                        roots.push(root);
                    }
                }
                match roots.as_slice() {
                    [] => {}
                    [only] => self.drop_value(*only)?,
                    _ if independent => {
                        for root in roots.into_iter().rev() {
                            self.drop_value(root)?;
                        }
                    }
                    _ => {
                        let mut types = roots
                            .iter()
                            .map(|v| self.module.descriptor(v.ty))
                            .collect::<Result<Vec<_>>>()?;
                        let argv = self.argv(&roots);
                        let ir = &mut self.module.ir;
                        let table = ir.constant_table(&mut types);
                        ir.call(
                            "rt_cleanup",
                            Void,
                            &[ir.i64(roots.len() as u64), argv, table, ir.i32(1)],
                        );
                    }
                }
            }
        }
        Ok(())
    }
}
