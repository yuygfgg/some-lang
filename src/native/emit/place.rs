//! Project a typed MIR place to its storage cell.
use super::*;
use crate::types::definitions::BuiltinType;

impl Function<'_, '_> {
    pub(super) fn place(&mut self, id: PlaceId) -> Result<(Value, TypeId)> {
        let (cell, ty, _) = self.place_with_parent(id)?;
        Ok((cell, ty))
    }
    pub(super) fn place_with_parent(&mut self, id: PlaceId) -> Result<(Value, TypeId, Value)> {
        let place = &self.body.places[id];
        let decl = &self.body.locals[place.base];
        let mut cell = self.local(place.base);
        let mut parent = self.module.ir.null();
        let mut ty = self.concrete(decl.ty);
        let mut steps = place.projections.as_slice();
        let defs = &self.module.checked.program.definitions;
        if decl.role == LocalRole::Environment {
            if let [Projection::Dereference, Projection::TupleField(field), rest @ ..] = steps {
                cell = self.module.ir.call(
                    "sl_capture",
                    Ptr,
                    &[cell, self.module.ir.i32(*field as usize)],
                );
                let capture = defs
                    .closure_capture_type(self.body.id, *field)
                    .ok_or_else(|| format!("unknown capture {field} in {}", self.body.id))?;
                ty = self.concrete(capture);
                steps = rest;
            }
        }
        for step in steps {
            let kind = self.module.types.resolve(ty).clone();
            if matches!(kind, TypeKind::Reference { .. })
                && matches!(
                    step,
                    Projection::Dereference
                        | Projection::Index(_)
                        | Projection::IndexCursor(_)
                        | Projection::Subslice { .. }
                )
            {
                parent = cell;
            }
            match (step, kind) {
                (
                    Projection::Field(field),
                    TypeKind::Nominal {
                        definition,
                        arguments,
                    },
                ) => {
                    let def = defs.type_def(definition).ok_or("missing record")?;
                    let field = def.field(*field).ok_or("missing field")?;
                    let subst = TypeSubstitution::from_pairs(
                        def.generics
                            .iter()
                            .map(|g| g.id)
                            .zip(arguments.iter().copied()),
                    );
                    ty = self.module.types.substitute(field.ty, &subst);
                    let hook = self.module.hook(definition, arguments)?;
                    let ir = &mut self.module.ir;
                    ir.call(
                        "rt_ensure",
                        Void,
                        &[
                            cell,
                            ir.i32(3),
                            ir.i32(definition.index()),
                            ir.i64(def.fields().unwrap().len() as u64),
                            hook,
                        ],
                    );
                    cell = ir.call("rt_field", Ptr, &[cell, ir.i64(field.index as u64)]);
                }
                (
                    Projection::VariantPayload(variant, index),
                    TypeKind::Nominal {
                        definition,
                        arguments,
                    },
                ) => {
                    let def = defs.type_def(definition).ok_or("missing enum")?;
                    let payload = def
                        .variant(*variant)
                        .and_then(|v| v.payload.get(*index as usize))
                        .ok_or("missing variant payload")?;
                    let subst = TypeSubstitution::from_pairs(
                        def.generics.iter().map(|g| g.id).zip(arguments),
                    );
                    ty = self.module.types.substitute(*payload, &subst);
                    cell = self.module.ir.call(
                        "rt_field",
                        Ptr,
                        &[cell, self.module.ir.i64(*index as u64)],
                    );
                }
                (Projection::TupleField(index), TypeKind::Tuple(fields)) => {
                    let ir = &mut self.module.ir;
                    ir.call(
                        "rt_ensure",
                        Void,
                        &[
                            cell,
                            ir.i32(0),
                            ir.i32(0),
                            ir.i64(fields.len() as u64),
                            ir.null(),
                        ],
                    );
                    ty = *fields
                        .get(*index as usize)
                        .ok_or("tuple field out of range")?;
                    cell = ir.call("rt_field", Ptr, &[cell, ir.i64(*index as u64)]);
                }
                (Projection::Dereference, kind) => {
                    ty = match kind {
                        TypeKind::Reference { target, .. } => target,
                        TypeKind::Nominal {
                            definition,
                            arguments,
                        } if defs.type_def(definition).and_then(|d| d.builtin())
                            == Some(BuiltinType::Box) =>
                        {
                            arguments[0]
                        }
                        TypeKind::Internal(_) => ty,
                        _ => return Err(format!("invalid dereference in {place}")),
                    };
                    let projection = self.projection();
                    cell = self.module.ir.call("rt_deref", Ptr, &[cell, projection]);
                }
                (Projection::Index(index) | Projection::IndexCursor(index), kind) => {
                    if let TypeKind::InlineArray { length, .. } = kind {
                        let ir = &mut self.module.ir;
                        ir.call(
                            "rt_ensure",
                            Void,
                            &[cell, ir.i32(1), ir.i32(0), ir.i64(length), ir.null()],
                        );
                    }
                    ty = self.element(ty)?;
                    let bits = self.index_bits(*index)?;
                    let projection = self.projection();
                    cell = self
                        .module
                        .ir
                        .call("rt_index", Ptr, &[cell, bits, projection]);
                }
                (Projection::Subslice { start, end }, _) => {
                    let mut bound = |local: &Option<LocalId>, default| match local {
                        Some(local) => self.index_bits(*local),
                        None => Ok(self.module.ir.i64(default)),
                    };
                    let start = bound(start, 0)?;
                    let end_present = end.is_some();
                    let end = bound(end, 0)?;
                    let dst = self.projection();
                    self.module.ir.call(
                        "rt_slice",
                        Void,
                        &[
                            dst,
                            cell,
                            start,
                            end,
                            self.module.ir.i32(end_present.into()),
                        ],
                    );
                    let element = self.element(ty)?;
                    ty = self.module.types.slice(element);
                    cell = dst;
                }
                (_, kind) => {
                    return Err(format!(
                        "cannot project {step:?} from {kind:?} in body {}",
                        self.body.id
                    ))
                }
            }
        }
        Ok((cell, ty, parent))
    }
    fn index_bits(&mut self, local: LocalId) -> Result<Value> {
        let ty = self.concrete(self.body.locals[local].ty);
        let TypeKind::Integer(integer) = self.module.types.resolve(ty) else {
            return Err("sequence index is not an integer".into());
        };
        let (width, signed) = super::integer_width(*integer);
        let raw = self.bits(Operand::Local(local))?;
        Ok(if signed && width < 64 {
            self.module.ir.sign_extend_bits(raw, width as u32)
        } else {
            raw
        })
    }
    fn element(&self, mut ty: TypeId) -> Result<TypeId> {
        loop {
            match self.module.types.resolve(ty) {
                TypeKind::InlineArray { element, .. } | TypeKind::Slice { element } => {
                    return Ok(*element)
                }
                TypeKind::Reference { target, .. } => ty = *target,
                TypeKind::Nominal { arguments, .. } => {
                    return arguments
                        .first()
                        .copied()
                        .ok_or_else(|| "missing element type".into())
                }
                kind => return Err(format!("expected sequence, got {kind:?}")),
            }
        }
    }
}
