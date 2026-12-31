//! Projection never consults a dynamic type tag. The type of the MIR base
//! determines every offset, element stride and explicit range check.
use super::*;
use llvm_sys::LLVMIntPredicate::{LLVMIntULE, LLVMIntULT};

#[derive(Clone, Copy)]
pub(super) struct View {
    pub data: Value,
    pub len: Value,
    pub origin: Value,
    pub element: TypeId,
}

impl Function<'_, '_> {
    pub(super) fn place(&mut self, id: PlaceId) -> Result<Storage> {
        self.project(id).map(|(value, _)| value)
    }

    pub(super) fn project(&mut self, id: PlaceId) -> Result<(Storage, Value)> {
        let place = &self.body.places[id];
        let mut value = self.local(place.base);
        let mut parent = self.module.ir.null();
        let mut steps = place.projections.as_slice();
        let defs = &self.module.checked.program.definitions;
        if self.body.locals[place.base].role == LocalRole::Environment {
            if let [Projection::Dereference, Projection::TupleField(i), rest @ ..] = steps {
                let ir = &mut self.module.ir;
                let addr = ir.call(
                    "sl_capture",
                    Ptr,
                    &[ir.param(self.func, 1), ir.i32(*i as usize)],
                );
                let ty = defs
                    .closure_capture_type(self.body.id, *i)
                    .ok_or_else(|| format!("unknown capture {i} in {}", self.body.id))?;
                value = Storage::new(addr, self.concrete(ty));
                steps = rest;
            }
        }
        for step in steps {
            let kind = self.module.types.resolve(value.ty).clone();
            if self.module.track_loans && matches!(kind, TypeKind::Reference { .. }) {
                let offset = if self.module.layout(value.ty)?.kind == Kind::Slice {
                    24
                } else {
                    8
                };
                let ir = &self.module.ir;
                parent = ir.load(Ptr, ir.offset(value.addr, offset));
            }
            value = match (step, kind) {
                (Projection::Field(id), TypeKind::Nominal { definition, .. }) => {
                    let field = defs
                        .type_def(definition)
                        .and_then(|d| d.field(*id))
                        .ok_or("missing record field")?;
                    self.field(value, 0, field.index as usize)?
                }
                (Projection::TupleField(i), TypeKind::Tuple(_)) => {
                    self.field(value, 0, *i as usize)?
                }
                (Projection::VariantPayload(v, i), TypeKind::Nominal { .. }) => {
                    self.field(value, v.index() as u32 + 1, *i as usize)?
                }
                (Projection::Dereference, TypeKind::Reference { target, .. }) => {
                    // A sequence reference carries its own descriptor.
                    let addr = if self.module.layout(value.ty)?.kind == Kind::Slice {
                        value.addr
                    } else {
                        self.module.ir.load(Ptr, value.addr)
                    };
                    Storage::new(addr, target)
                }
                (Projection::Dereference, TypeKind::Nominal { arguments, .. })
                    if self.module.layout(value.ty)?.kind == Kind::Box =>
                {
                    let addr = self.module.ir.call("rt_box_data", Ptr, &[value.addr]);
                    Storage::new(addr, arguments[0])
                }
                (Projection::Dereference, TypeKind::Internal(_)) => {
                    Storage::new(self.module.ir.load(Ptr, value.addr), value.ty)
                }
                (Projection::Index(i) | Projection::IndexCursor(i), _) => {
                    let view = self.view(value)?;
                    let index = self.index(*i)?;
                    self.guard(
                        self.module.ir.cmp(LLVMIntULT, index, view.len),
                        "index out of bounds",
                    );
                    let child = self.module.layout(view.element)?;
                    let mut dst = Storage::new(
                        self.module.ir.at(view.data, index, child.size),
                        view.element,
                    );
                    if let (TypeKind::InlineArray { .. }, Some(id)) =
                        (self.module.types.resolve(value.ty), value.flag)
                    {
                        let span = self.flags[id];
                        dst.flag = Some(self.flags.len());
                        self.flags.push(InitRange {
                            start: self.module.ir.at(span.start, index, child.leaves),
                            count: child.leaves,
                            ..span
                        });
                    }
                    dst
                }
                (Projection::Subslice { start, end }, _) => {
                    let mut view = self.view(value)?;
                    let first = if let Some(i) = start {
                        self.index(*i)?
                    } else {
                        self.module.ir.i64(0)
                    };
                    let last = if let Some(i) = end {
                        self.index(*i)?
                    } else {
                        view.len
                    };
                    if end.is_some() {
                        self.guard(
                            self.module.ir.cmp(LLVMIntULE, last, view.len),
                            "slice out of bounds",
                        );
                    }
                    if start.is_some() {
                        self.guard(
                            self.module.ir.cmp(LLVMIntULE, first, last),
                            "slice out of bounds",
                        );
                    }
                    let stride = self.module.layout(view.element)?.size;
                    view.data = self.module.ir.at(view.data, first, stride);
                    view.len = self.module.ir.sub(last, first);
                    let ty = self.module.types.slice(view.element);
                    let tmp = Storage::new(self.module.storage(ty)?, ty);
                    self.write_view(tmp, view, self.module.ir.null());
                    tmp
                }
                (_, k) => {
                    return Err(format!(
                        "cannot project {step:?} from {k:?} in body {}",
                        self.body.id
                    ))
                }
            };
        }
        Ok((value, parent))
    }

    pub(super) fn field(&mut self, base: Storage, tag: u32, index: usize) -> Result<Storage> {
        let layout = self.module.layout(base.ty)?;
        let f = layout.field(tag, index)?;
        let leaves = self.module.layout(f.ty)?.leaves;
        let ir = &self.module.ir;
        let mut dst = Storage::new(ir.offset(base.addr, f.offset), f.ty);
        if f.flag != 0 {
            dst.flag = Some(self.flags.len());
            self.flags.push(InitRange {
                owner: base.addr,
                start: ir.offset(base.addr, f.flag.into()),
                count: leaves,
                parent: base.flag,
            });
        } else if let (Kind::Record, Some(id)) = (layout.kind, base.flag) {
            let span = self.flags[id];
            dst.flag = Some(self.flags.len());
            self.flags.push(InitRange {
                start: ir.offset(span.start, f.first_leaf),
                count: leaves,
                ..span
            });
        }
        Ok(dst)
    }

    fn guard(&mut self, valid: Value, reason: &str) {
        let ir = &mut self.module.ir;
        let pass = ir.block(self.func, "in.bounds");
        let fail = ir.block(self.func, "out.of.bounds");
        ir.branch(valid, pass, fail);
        ir.position(fail);
        let reason = ir.bytes(reason.as_bytes());
        ir.call("rt_abort", Void, &[reason]);
        ir.unreachable();
        ir.position(pass);
    }

    fn index(&self, id: LocalId) -> Result<Value> {
        let local = self.local(id);
        let TypeKind::Integer(t) = self.module.types.resolve(local.ty) else {
            return Err("sequence index is not an integer".into());
        };
        let bits = self.read_bits(local)?;
        Ok(if t.is_signed() && t.width() < 64 {
            self.module.ir.sign_extend_bits(bits, t.width())
        } else {
            bits
        })
    }

    pub(super) fn view(&mut self, mut value: Storage) -> Result<View> {
        let mut layout = self.module.layout(value.ty)?;
        if layout.kind == Kind::Ref {
            let TypeKind::Reference { target, .. } = self.module.types.resolve(value.ty) else {
                return Err("invalid sequence reference".into());
            };
            value = Storage::new(self.module.ir.load(Ptr, value.addr), *target);
            layout = self.module.layout(value.ty)?;
        }
        let ir = &self.module.ir;
        let (data, len, origin) = match layout.kind {
            Kind::Array | Kind::Slice => {
                let data = ir.load(Ptr, value.addr);
                let len = ir.load(I64, ir.offset(value.addr, 8));
                let origin = if layout.kind == Kind::Slice {
                    ir.load(Ptr, ir.offset(value.addr, 16))
                } else {
                    ir.origin(data, value.addr)
                };
                (data, len, origin)
            }
            Kind::Inline => (value.addr, ir.i64(layout.count.into()), value.addr),
            _ => {
                return Err(format!(
                    "expected sequence, got {:?}",
                    self.module.types.resolve(value.ty)
                ))
            }
        };
        let element = match self.module.types.resolve(value.ty) {
            TypeKind::InlineArray { element, .. } => *element,
            _ => {
                layout
                    .fields
                    .first()
                    .ok_or("expected contiguous storage")?
                    .ty
            }
        };
        Ok(View {
            data,
            len,
            origin,
            element,
        })
    }

    pub(super) fn write_view(&self, dst: Storage, view: View, loan: Value) {
        let ir = &self.module.ir;
        ir.store(dst.addr, view.data);
        ir.store(ir.offset(dst.addr, 8), view.len);
        ir.store(ir.offset(dst.addr, 16), view.origin);
        ir.store(ir.offset(dst.addr, 24), loan);
    }

    pub(super) fn referent(&self, src: Storage) -> Value {
        match self.module.types.resolve(src.ty) {
            TypeKind::Reference { .. } | TypeKind::Internal(_) => {
                self.module.ir.load(Ptr, src.addr)
            }
            _ => src.addr,
        }
    }
}
