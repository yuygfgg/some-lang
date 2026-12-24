//! The fixed C ABI shared by binding declarations and the native adapter.

use super::IntTypeExt;
use super::{
    Definitions, FloatType, IntType, RefMode, TypeDefKind, TypeInterner, TypeKind, ValueDef,
};
use crate::diagnostic::{Diagnostic, DiagnosticCode, TypeCode};
use crate::ids::{Span, TypeDefId, TypeId};
use std::alloc::Layout;
use std::collections::BTreeMap;
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CScalar {
    Bool,
    Integer(IntType),
    Float(FloatType),
    Handle,
}

impl CScalar {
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
}

/// Concrete, naturally aligned storage. C arrays are objects but decay in
/// function parameters, so only fields and borrowed objects can be arrays.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CType {
    Scalar(CScalar),
    Record(Arc<CRecord>),
    Array {
        element: Box<CType>,
        count: u32,
        layout: Layout,
    },
}

#[derive(Debug, PartialEq, Eq, Hash)]
pub struct CRecord {
    pub name: String,
    pub layout: Layout,
    pub fields: Vec<CField>,
}

#[derive(Debug, PartialEq, Eq, Hash)]
pub struct CField {
    pub name: String,
    pub offset: usize,
    pub ty: CType,
}

impl CType {
    // All supported targets have 64-bit pointers and natural scalar alignment.
    // Check the resulting layout against the target C compiler in the header.
    pub fn layout(&self) -> Layout {
        let size = match self {
            Self::Scalar(CScalar::Bool) => 1,
            Self::Scalar(CScalar::Integer(i)) => (i.width() / 8) as usize,
            Self::Scalar(CScalar::Float(FloatType::F32)) => 4,
            Self::Scalar(CScalar::Float(FloatType::F64) | CScalar::Handle) => 8,
            Self::Record(r) => return r.layout,
            Self::Array { layout, .. } => return *layout,
        };
        Layout::from_size_align(size, size).unwrap()
    }

    fn resolve(
        ty: TypeId,
        types: &TypeInterner,
        defs: &Definitions,
        record: &mut impl FnMut(TypeDefId) -> Option<Arc<CRecord>>,
    ) -> Result<Self, &'static str> {
        if let Some(scalar) = CScalar::from_type(ty, types, defs) {
            return Ok(Self::Scalar(scalar));
        }
        match types.resolve(ty) {
            TypeKind::Nominal { definition, .. } => {
                if let Some(r) = record(*definition) {
                    return Ok(Self::Record(r));
                }
            }
            TypeKind::InlineArray { element, length } => {
                if *length == 0 {
                    return Err("C arrays must have a positive length");
                }
                let count = u32::try_from(*length).map_err(|_| "C array is too large")?;
                let element = Box::new(Self::resolve(*element, types, defs, record)?);
                let item = element.layout();
                let size = item
                    .size()
                    .checked_mul(count as usize)
                    .ok_or("C array size overflow")?;
                let layout = Layout::from_size_align(size, item.align())
                    .map_err(|_| "C array size overflow")?;
                return Ok(Self::Array {
                    element,
                    count,
                    layout,
                });
            }
            _ => {}
        }
        Err("expected a scalar, opaque handle, C struct or fixed array of these types")
    }

    pub(crate) fn from_type(
        ty: TypeId,
        types: &TypeInterner,
        defs: &Definitions,
    ) -> Result<Self, &'static str> {
        Self::resolve(ty, types, defs, &mut |id| defs.c_records.get(&id).cloned())
    }

    fn result(
        ty: TypeId,
        types: &TypeInterner,
        defs: &Definitions,
    ) -> Result<Option<Self>, String> {
        if types.resolve(ty) == &TypeKind::Void {
            return Ok(None);
        }
        Self::by_value(ty, types, defs)
            .map(Some)
            .ok_or_else(|| "a C result must be a scalar, opaque handle, C struct or void".into())
    }

    fn by_value(ty: TypeId, types: &TypeInterner, defs: &Definitions) -> Option<Self> {
        Self::from_type(ty, types, defs)
            .ok()
            .filter(|t| !matches!(t, Self::Array { .. }))
    }
}

/// Resolve each record once. Removing a pending declaration before visiting
/// its fields also detects recursion through records and inline arrays.
pub(super) fn collect_records(
    types: &TypeInterner,
    defs: &Definitions,
    mut pending: BTreeMap<TypeDefId, &str>,
    diagnostics: &mut Vec<Diagnostic>,
) -> BTreeMap<TypeDefId, Arc<CRecord>> {
    fn visit(
        id: TypeDefId,
        types: &TypeInterner,
        defs: &Definitions,
        pending: &mut BTreeMap<TypeDefId, &str>,
        done: &mut BTreeMap<TypeDefId, Arc<CRecord>>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<Arc<CRecord>> {
        if let Some(r) = done.get(&id) {
            return Some(r.clone());
        }
        let name = pending.remove(&id)?;
        let def = defs.type_def(id)?;
        let fields = def.fields()?;
        let error = |span: Span, message: &str| {
            Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                format!("C struct `{name}`: {message}"),
                span,
            )
        };
        if !def.generics.is_empty() || fields.is_empty() {
            diagnostics.push(error(
                def.span,
                "a C struct must have fields and cannot be generic",
            ));
            return None;
        }
        let mut layout = Layout::new::<()>();
        let mut members = Vec::new();
        for f in fields {
            let field = defs.symbol_name(f.name)?;
            if super::definitions::c_keyword(field) {
                diagnostics.push(error(f.span, &format!("reserved C field name `{field}`")));
            }
            let ty = CType::resolve(f.ty, types, defs, &mut |child| {
                visit(child, types, defs, pending, done, diagnostics)
            })
            .map_err(|e| diagnostics.push(error(f.span, e)))
            .ok()?;
            let (next, offset) = layout
                .extend(ty.layout())
                .map_err(|_| diagnostics.push(error(f.span, "layout size overflow")))
                .ok()?;
            members.push(CField {
                name: field.into(),
                offset,
                ty,
            });
            layout = next;
        }
        let record = Arc::new(CRecord {
            name: name.into(),
            layout: layout.pad_to_align(),
            fields: members,
        });
        done.insert(id, record.clone());
        Some(record)
    }
    let mut done = BTreeMap::new();
    while let Some((&id, _)) = pending.first_key_value() {
        visit(id, types, defs, &mut pending, &mut done, diagnostics);
    }
    done
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ForeignParam {
    Value(CType),
    Borrow {
        mode: RefMode,
        element: CType,
        slice: bool,
    },
    Callback {
        parameters: Vec<CType>,
        result: Option<CType>,
    },
}

impl ForeignParam {
    fn from_type(ty: TypeId, types: &TypeInterner, defs: &Definitions) -> Result<Self, String> {
        if let Some(value) = CType::by_value(ty, types, defs) {
            return Ok(Self::Value(value));
        }
        if let Some((mode, target)) = super::as_reference(types, ty) {
            let (element, slice) = match types.resolve(target) {
                TypeKind::Slice { element } => (*element, true),
                _ => (target, false),
            };
            let element = CType::from_type(element, types, defs)
                .map_err(|e| format!("invalid C parameter: {e}"))?;
            return Ok(Self::Borrow {
                mode,
                element,
                slice,
            });
        }
        if let Some(callback) = super::as_callable(types, ty) {
            let mut parameters = Vec::with_capacity(callback.parameters.len());
            for arg in &callback.parameters {
                if arg.permits_vacancy_on_error {
                    return Err("a C callback parameter cannot be vacant".into());
                }
                parameters.push(
                    CType::by_value(arg.passing_type, types, defs).ok_or(
                        "C callback parameters must be scalars, opaque handles or C structs",
                    )?,
                );
            }
            return Ok(Self::Callback {
                parameters,
                result: CType::result(callback.result, types, defs)?,
            });
        }
        Err("a C parameter must be a scalar, opaque handle, C struct, C borrow or callback".into())
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ForeignSignature {
    pub parameters: Vec<ForeignParam>,
    pub result: Option<CType>,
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
            result: CType::result(def.result, types, defs)?,
        })
    }
}
