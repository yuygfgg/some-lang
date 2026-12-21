//! The fixed C ABI shared by binding declarations and the native adapter.

use super::{
    Definitions, FloatType, IntType, RefMode, TypeDefKind, TypeInterner, TypeKind, ValueDef,
};
use crate::ids::TypeId;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ForeignValue {
    Bool,
    Integer(IntType),
    Float(FloatType),
    Handle,
}

impl ForeignValue {
    pub(crate) fn from_type(ty: TypeId, types: &TypeInterner, defs: &Definitions) -> Option<Self> {
        match types.resolve(ty) {
            TypeKind::Bool => Some(Self::Bool),
            TypeKind::Integer(i) => Some(Self::Integer(*i)),
            TypeKind::Float(f) => Some(Self::Float(*f)),
            TypeKind::Nominal { definition, .. }
                if defs.type_def(*definition)?.kind == TypeDefKind::ForeignHandle =>
            {
                Some(Self::Handle)
            }
            _ => None,
        }
    }

    fn result(
        ty: TypeId,
        types: &TypeInterner,
        defs: &Definitions,
    ) -> Result<Option<Self>, String> {
        if types.resolve(ty) == &TypeKind::Void {
            return Ok(None);
        }
        Self::from_type(ty, types, defs)
            .map(Some)
            .ok_or_else(|| "a C result must be a scalar, opaque handle, or void".into())
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ForeignParam {
    Value(ForeignValue),
    Bytes(RefMode),
    Callback {
        parameters: Vec<ForeignValue>,
        result: Option<ForeignValue>,
    },
}

impl ForeignParam {
    fn from_type(ty: TypeId, types: &TypeInterner, defs: &Definitions) -> Result<Self, String> {
        if let Some(value) = ForeignValue::from_type(ty, types, defs) {
            return Ok(Self::Value(value));
        }
        if let Some((mode, target)) = super::as_reference(types, ty) {
            if matches!(types.resolve(target), TypeKind::Slice { element }
                if types.resolve(*element) == &TypeKind::Integer(IntType::U8))
            {
                return Ok(Self::Bytes(mode));
            }
        }
        if let Some(callback) = super::as_callable(types, ty) {
            let mut parameters = Vec::with_capacity(callback.parameters.len());
            for arg in &callback.parameters {
                if arg.permits_vacancy_on_error {
                    return Err("a C callback parameter cannot be vacant".into());
                }
                parameters.push(
                    ForeignValue::from_type(arg.passing_type, types, defs)
                        .ok_or("C callback parameters must be scalars or opaque handles")?,
                );
            }
            return Ok(Self::Callback {
                parameters,
                result: ForeignValue::result(callback.result, types, defs)?,
            });
        }
        Err("a C parameter must be a scalar, opaque handle, byte slice, or scalar callback".into())
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ForeignSignature {
    pub parameters: Vec<ForeignParam>,
    pub result: Option<ForeignValue>,
}

impl ForeignSignature {
    pub fn from_value(
        types: &TypeInterner,
        defs: &Definitions,
        def: &ValueDef,
    ) -> Result<Self, String> {
        if !def.generics.is_empty() {
            return Err("a C function cannot have generic parameters".into());
        }
        let mut parameters = Vec::with_capacity(def.params.len());
        for parameter in &def.params {
            if parameter.vacant {
                return Err("a C parameter cannot be vacant".into());
            }
            parameters.push(ForeignParam::from_type(parameter.ty, types, defs)?);
        }
        Ok(Self {
            parameters,
            result: ForeignValue::result(def.result, types, defs)?,
        })
    }
}
