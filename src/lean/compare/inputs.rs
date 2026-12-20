//! Read only the initialized Lean arguments. Follow the compiler's own
//! layouts when mapping field types and use the declared scalar widths.

use super::Result;
use crate::ids::{BodyId, TypeId, VariantId};
use crate::lean::abi::{self as lean, Owned};
use crate::runtime::{EntryValue, FloatValue, IntegerValue, RuntimeProgram};
use crate::types::{FloatType, TypeKind};

fn scalar(ty: &TypeKind, bits: u64) -> Result<EntryValue> {
    match ty {
        TypeKind::Integer(t) => Ok(EntryValue::Integer(IntegerValue::from_bits(
            *t,
            bits.into(),
        ))),
        TypeKind::Float(FloatType::F32) => Ok(EntryValue::Float(FloatValue::from_f32_bits(
            u32::try_from(bits).map_err(|_| "invalid binary32 value")?,
        ))),
        TypeKind::Float(FloatType::F64) => Ok(EntryValue::Float(FloatValue::from_f64_bits(bits))),
        TypeKind::Bool if bits < 2 => Ok(EntryValue::Bool(bits == 1)),
        TypeKind::Void if bits == 0 => Ok(EntryValue::Unit),
        _ => Err(format!("invalid scalar input for {ty:?}")),
    }
}

fn input(
    program: &mut RuntimeProgram,
    ty: TypeId,
    value: Owned<lean::Value>,
) -> Result<EntryValue> {
    let kind = program.types.resolve(ty);
    match kind {
        TypeKind::Integer(_) | TypeKind::Float(_) | TypeKind::Bool | TypeKind::Void => {
            return scalar(kind, value.bits())
        }
        TypeKind::Slice { element } | TypeKind::InlineArray { element, .. } => {
            let element = *element;
            let fields = lean::input_fields(value);
            return Ok(EntryValue::Sequence(
                fields
                    .values()
                    .map(|v| input(program, element, v))
                    .collect::<Result<_>>()?,
            ));
        }
        _ => {}
    }
    if let Some(element) = program.layouts.array_element(ty) {
        let capacity = value.capacity();
        let fields = lean::input_fields(value);
        let elements = fields
            .values()
            .map(|v| input(program, element, v))
            .collect::<Result<_>>()?;
        return Ok(EntryValue::Array { capacity, elements });
    }
    if let Some(payload) = program.layouts.box_payload(ty) {
        let fields = lean::input_fields(value);
        let child = fields.values().next().ok_or("missing box payload")?;
        return Ok(EntryValue::Boxed(Box::new(input(program, payload, child)?)));
    }
    let tag = match kind {
        TypeKind::Tuple(_) => None,
        TypeKind::Nominal { definition, .. } if program.layouts.record(*definition).is_some() => {
            None
        }
        TypeKind::Nominal { .. } => Some(VariantId::from_u32(value.variant())),
        _ => return Err(format!("unsupported argument type {kind:?}")),
    };
    let types = program
        .layouts
        .aggregate_shape(&mut program.types, ty, tag)
        .map_err(|e| e.to_string())?
        .component_types()
        .map_err(|e| e.to_string())?;
    let fields = lean::input_fields(value);
    if fields.values().len() != types.len() {
        return Err("argument arity does not match its layout".into());
    }
    let values = fields
        .values()
        .zip(types)
        .map(|(v, t)| input(program, t, v))
        .collect::<Result<_>>()?;
    Ok(match tag {
        Some(tag) => EntryValue::Variant(tag, values),
        None => EntryValue::Aggregate(values),
    })
}

pub(super) fn arguments(
    cursor: &Owned<lean::Cursor>,
    program: &mut RuntimeProgram,
    body: BodyId,
) -> Result<Vec<EntryValue>> {
    let body = program.body(body).ok_or("missing entry")?;
    let signature = program
        .signatures
        .get(body.signature)
        .ok_or("missing entry signature")?;
    let parameters: Vec<_> = signature
        .parameters
        .iter()
        .map(|param| match *program.types.resolve(param.passing_type) {
            TypeKind::Reference { target, .. } => target,
            _ => param.passing_type,
        })
        .collect();
    let inputs = lean::inputs(cursor.share());
    let values = inputs.values();
    if values.len() != parameters.len() {
        return Err("argument count disagrees with the signature".into());
    }
    values
        .zip(parameters)
        .map(|(v, t)| input(program, t, v))
        .collect()
}
