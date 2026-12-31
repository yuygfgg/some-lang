//! Pure queries over collected declarations and interned types.
//!
//! Every function is deterministic and returns a structured error instead of
//! panicking. These are declaration-shape properties only; no inference,
//! lowering, or transfer rules live here.

use std::collections::BTreeSet;
use std::fmt;

use crate::ids::{BodyId, CallableSignatureId, FieldId, SymbolId, TypeDefId, TypeId, VariantId};
use crate::types::definitions::{BuiltinType, Definitions, TypeDef, TypeDefKind};
use crate::types::interner::{CallableSignature, TypeInterner, TypeSubstitution};
use crate::types::{FloatType, IntType, IntTypeExt, RefMode, TypeKind};

/// Parameters used in writable storage or callable inputs cannot be widened.
/// Propagate the constraint through nominal fields until recursive definitions agree.
pub(crate) fn invariant_parameters(
    defs: &Definitions,
    types: &TypeInterner,
) -> BTreeSet<crate::ids::GenericParamId> {
    let mut invariant = BTreeSet::new();
    loop {
        let before = invariant.len();
        for (_, id) in defs.type_names() {
            let Some(def) = defs.type_def(id) else {
                continue;
            };
            let mut pending = Vec::new();
            match &def.kind {
                TypeDefKind::ForeignHandle => {}
                TypeDefKind::Builtin(kind) => {
                    if kind.owns_allocation() || *kind == BuiltinType::Atomic {
                        invariant.extend(def.generics.iter().map(|p| p.id));
                    }
                }
                TypeDefKind::Struct { fields } => {
                    pending.extend(fields.iter().map(|f| (f.ty, false)))
                }
                TypeDefKind::Enum { variants } => pending.extend(
                    variants
                        .iter()
                        .flat_map(|v| v.payload.iter().map(|t| (*t, false))),
                ),
            }
            let mut seen = BTreeSet::new();
            while let Some((ty, restricted)) = pending.pop() {
                if !seen.insert((ty, restricted)) {
                    continue;
                }
                match types.get(ty) {
                    Some(TypeKind::Parameter(p)) if restricted => {
                        invariant.insert(*p);
                    }
                    Some(TypeKind::Tuple(items)) => {
                        pending.extend(items.iter().map(|t| (*t, restricted)))
                    }
                    Some(TypeKind::Slice { element } | TypeKind::InlineArray { element, .. }) => {
                        pending.push((*element, restricted))
                    }
                    Some(TypeKind::Reference { mode, target }) => {
                        pending.push((*target, restricted || *mode == RefMode::Exclusive))
                    }
                    Some(TypeKind::Nominal {
                        definition,
                        arguments,
                    }) => {
                        if let Some(nested) = defs.type_def(*definition) {
                            pending.extend(
                                arguments
                                    .iter()
                                    .zip(&nested.generics)
                                    .map(|(t, p)| (*t, restricted || invariant.contains(&p.id))),
                            );
                        }
                    }
                    Some(TypeKind::Function(signature)) => {
                        if let Some(s) = types.callable(*signature) {
                            pending.extend(s.parameters.iter().map(|p| (p.passing_type, true)));
                            pending.push((s.result, restricted));
                        }
                    }
                    _ => {}
                }
            }
        }
        if invariant.len() == before {
            return invariant;
        }
    }
}

/// A structured property-query failure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PropertyError {
    UnknownTypeDef(TypeDefId),
    NotNominal {
        found: TypeId,
    },
    NotStruct {
        definition: TypeDefId,
    },
    NotEnum {
        definition: TypeDefId,
    },
    UnknownField {
        definition: TypeDefId,
        field: FieldId,
    },
    UnknownFieldName {
        definition: TypeDefId,
        name: String,
    },
    UnknownVariant {
        definition: TypeDefId,
        variant: VariantId,
    },
    UnknownVariantName {
        definition: TypeDefId,
        name: String,
    },
    ArityMismatch {
        definition: TypeDefId,
        expected: usize,
        actual: usize,
    },
    StandaloneSlice {
        found: TypeId,
    },
    StandaloneView {
        found: TypeId,
    },
    InvalidAtomicScalar,
    UnknownCallable(CallableSignatureId),
}

impl fmt::Display for PropertyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PropertyError::UnknownTypeDef(definition) => {
                write!(f, "unknown type definition {definition}")
            }
            PropertyError::NotNominal { found } => write!(f, "type {found} is not nominal"),
            PropertyError::NotStruct { definition } => {
                write!(f, "type definition {definition} is not a struct")
            }
            PropertyError::NotEnum { definition } => {
                write!(f, "type definition {definition} is not an enum")
            }
            PropertyError::UnknownField { definition, field } => {
                write!(f, "type definition {definition} has no field {field}")
            }
            PropertyError::UnknownFieldName { definition, name } => {
                write!(
                    f,
                    "type definition {definition} has no field named `{name}`"
                )
            }
            PropertyError::UnknownVariant {
                definition,
                variant,
            } => {
                write!(f, "type definition {definition} has no variant {variant}")
            }
            PropertyError::UnknownVariantName { definition, name } => {
                write!(
                    f,
                    "type definition {definition} has no variant named `{name}`"
                )
            }
            PropertyError::ArityMismatch {
                definition,
                expected,
                actual,
            } => write!(
                f,
                "type definition {definition} expects {expected} argument(s), found {actual}"
            ),
            PropertyError::StandaloneSlice { found } => {
                write!(f, "type {found} is a standalone slice")
            }
            PropertyError::StandaloneView { found } => {
                write!(f, "type {found} is a standalone sequence view target")
            }
            PropertyError::InvalidAtomicScalar => f.write_str("Atomic requires an integer or bool"),
            PropertyError::UnknownCallable(signature) => {
                write!(f, "unknown callable signature {signature}")
            }
        }
    }
}

impl std::error::Error for PropertyError {}

/// A nominal type together with its written generic arguments.
#[derive(Debug, Clone, Copy)]
pub struct NominalInfo<'d, 't> {
    pub definition: &'d TypeDef,
    pub arguments: &'t [TypeId],
}

/// Numeric category with a concrete width and signedness.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NumericCategory {
    Integer {
        kind: IntType,
        width: u8,
        signed: bool,
    },
    Float {
        kind: FloatType,
        width: u8,
    },
}

impl NumericCategory {
    pub fn width(self) -> u8 {
        match self {
            Self::Integer { width, .. } | Self::Float { width, .. } => width,
        }
    }
}

/// Iterator source classification from `docs/syntax.md` Section 7.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IteratorKind {
    Shared,
    Exclusive,
    Owned,
    Range,
}

/// Resolve the nominal definition and arguments of one type.
pub fn nominal_info<'d, 't>(
    definitions: &'d Definitions,
    types: &'t TypeInterner,
    ty: TypeId,
) -> Result<NominalInfo<'d, 't>, PropertyError> {
    let TypeKind::Nominal {
        definition,
        arguments,
    } = types
        .get(ty)
        .ok_or(PropertyError::NotNominal { found: ty })?
    else {
        return Err(PropertyError::NotNominal { found: ty });
    };
    let definition = definitions
        .type_def(*definition)
        .ok_or(PropertyError::UnknownTypeDef(*definition))?;
    Ok(NominalInfo {
        definition,
        arguments,
    })
}

/// Resolve one field type, applying `substitution` to the declared shape.
pub fn field_type(
    definitions: &Definitions,
    types: &mut TypeInterner,
    nominal: TypeId,
    field: FieldId,
    substitution: &TypeSubstitution,
) -> Result<TypeId, PropertyError> {
    let info = nominal_info(definitions, types, nominal)?;
    check_arity(info)?;
    let fields = info.definition.fields().ok_or(PropertyError::NotStruct {
        definition: info.definition.id,
    })?;
    let field = fields
        .iter()
        .find(|candidate| candidate.id == field)
        .ok_or(PropertyError::UnknownField {
            definition: info.definition.id,
            field,
        })?;
    Ok(types.substitute(field.ty, substitution))
}

/// Look up a struct field by source name.
pub fn field_by_name<'d>(
    definitions: &'d Definitions,
    types: &TypeInterner,
    nominal: TypeId,
    name: &str,
) -> Result<&'d crate::types::definitions::FieldDef, PropertyError> {
    let info = nominal_info(definitions, types, nominal)?;
    check_arity(info)?;
    let fields = info.definition.fields().ok_or(PropertyError::NotStruct {
        definition: info.definition.id,
    })?;
    fields
        .iter()
        .find(|candidate| {
            definitions
                .symbol_name(candidate.name)
                .is_some_and(|candidate_name| candidate_name == name)
        })
        .ok_or_else(|| PropertyError::UnknownFieldName {
            definition: info.definition.id,
            name: name.to_owned(),
        })
}

/// Look up a struct field by numerical index.
pub fn field_by_index<'d>(
    definitions: &'d Definitions,
    types: &TypeInterner,
    nominal: TypeId,
    index: usize,
) -> Result<&'d crate::types::definitions::FieldDef, PropertyError> {
    let info = nominal_info(definitions, types, nominal)?;
    check_arity(info)?;
    info.definition
        .field_by_index(index)
        .ok_or(PropertyError::NotStruct {
            definition: info.definition.id,
        })
}

/// Look up an enum variant by source name.
pub fn variant_by_name<'d>(
    definitions: &'d Definitions,
    types: &TypeInterner,
    nominal: TypeId,
    name: &str,
) -> Result<&'d crate::types::definitions::VariantDef, PropertyError> {
    let info = nominal_info(definitions, types, nominal)?;
    check_arity(info)?;
    let variants = info.definition.variants().ok_or(PropertyError::NotEnum {
        definition: info.definition.id,
    })?;
    variants
        .iter()
        .find(|candidate| {
            definitions
                .symbol_name(candidate.name)
                .is_some_and(|candidate_name| candidate_name == name)
        })
        .ok_or_else(|| PropertyError::UnknownVariantName {
            definition: info.definition.id,
            name: name.to_owned(),
        })
}

/// Return a variant's source name.
pub fn variant_name(
    definitions: &Definitions,
    types: &TypeInterner,
    nominal: TypeId,
    variant: VariantId,
) -> Result<SymbolId, PropertyError> {
    let info = nominal_info(definitions, types, nominal)?;
    check_arity(info)?;
    let variants = info.definition.variants().ok_or(PropertyError::NotEnum {
        definition: info.definition.id,
    })?;
    variants
        .iter()
        .find(|candidate| candidate.id == variant)
        .map(|variant| variant.name)
        .ok_or(PropertyError::UnknownVariant {
            definition: info.definition.id,
            variant,
        })
}

/// Resolve one variant payload, applying `substitution` in written order.
pub fn variant_payload(
    definitions: &Definitions,
    types: &mut TypeInterner,
    nominal: TypeId,
    variant: VariantId,
    substitution: &TypeSubstitution,
) -> Result<Vec<TypeId>, PropertyError> {
    let info = nominal_info(definitions, types, nominal)?;
    check_arity(info)?;
    let variants = info.definition.variants().ok_or(PropertyError::NotEnum {
        definition: info.definition.id,
    })?;
    let variant = variants
        .iter()
        .find(|candidate| candidate.id == variant)
        .ok_or(PropertyError::UnknownVariant {
            definition: info.definition.id,
            variant,
        })?;
    let payload = variant.payload.clone();
    Ok(payload
        .iter()
        .map(|ty| types.substitute(*ty, substitution))
        .collect())
}

/// Convenience alias for `field_type`.
pub fn substitute_field_type(
    definitions: &Definitions,
    types: &mut TypeInterner,
    nominal: TypeId,
    field: FieldId,
    substitution: &TypeSubstitution,
) -> Result<TypeId, PropertyError> {
    field_type(definitions, types, nominal, field, substitution)
}

/// Generic arity of a collected type definition.
pub fn generic_arity(definitions: &Definitions, definition: TypeDefId) -> Option<usize> {
    definitions.generic_arity(definition)
}

/// Classify a numeric primitive type.
pub fn as_numeric(types: &TypeInterner, ty: TypeId) -> Option<NumericCategory> {
    match types.get(ty)? {
        TypeKind::Integer(kind) => Some(NumericCategory::Integer {
            kind: *kind,
            width: kind.width() as u8,
            signed: kind.is_signed(),
        }),
        TypeKind::Float(kind) => Some(match kind {
            FloatType::F32 => NumericCategory::Float {
                kind: FloatType::F32,
                width: 32,
            },
            FloatType::F64 => NumericCategory::Float {
                kind: FloatType::F64,
                width: 64,
            },
        }),
        _ => None,
    }
}

/// Return the mode and target of a reference type.
pub fn as_reference(types: &TypeInterner, ty: TypeId) -> Option<(RefMode, TypeId)> {
    match types.get(ty)? {
        TypeKind::Reference { mode, target } => Some((*mode, *target)),
        _ => None,
    }
}

/// Return the element type of a slice or slice reference target.
pub fn as_slice(types: &TypeInterner, ty: TypeId) -> Option<TypeId> {
    match types.get(ty)? {
        TypeKind::Slice { element } => Some(*element),
        TypeKind::Reference { target, .. } => match types.get(*target)? {
            TypeKind::Slice { element } => Some(*element),
            _ => None,
        },
        _ => None,
    }
}

/// Return the canonical callable shape of a function type.
pub fn as_callable(types: &TypeInterner, ty: TypeId) -> Option<&CallableSignature> {
    match types.get(ty)? {
        TypeKind::Function(signature) => types.callable(*signature),
        _ => None,
    }
}

/// Return a generator frame body and its written arguments.
pub fn as_generator_frame(types: &TypeInterner, ty: TypeId) -> Option<(BodyId, &[TypeId])> {
    match types.get(ty)? {
        TypeKind::GeneratorFrame { body, arguments } => Some((*body, arguments)),
        _ => None,
    }
}

/// Classify an iterator source and its item type.
///
/// Ranges are represented by the compiler-known `Range<T>` nominal helper;
/// source syntax constructs them but does not spell the type name.
pub fn iterator_source_item(
    definitions: &Definitions,
    types: &mut TypeInterner,
    ty: TypeId,
) -> Option<(TypeId, IteratorKind)> {
    let kind = types.get(ty)?.clone();
    match kind {
        TypeKind::Reference { mode, target } => match types.get(target)?.clone() {
            TypeKind::Slice { element } => {
                let item = types.reference(mode, element);
                let kind = match mode {
                    RefMode::Shared => IteratorKind::Shared,
                    RefMode::Exclusive => IteratorKind::Exclusive,
                };
                Some((item, kind))
            }
            TypeKind::Nominal {
                definition,
                arguments,
            } => {
                let builtin = definitions.type_def(definition)?.builtin()?;
                if builtin == BuiltinType::Array {
                    let element = *arguments.first()?;
                    let item = types.reference(mode, element);
                    let kind = match mode {
                        RefMode::Shared => IteratorKind::Shared,
                        RefMode::Exclusive => IteratorKind::Exclusive,
                    };
                    Some((item, kind))
                } else {
                    None
                }
            }
            _ => None,
        },
        TypeKind::Nominal {
            definition,
            arguments,
        } => {
            let builtin = definitions.type_def(definition)?.builtin()?;
            match builtin {
                BuiltinType::Array => {
                    let element = *arguments.first()?;
                    Some((element, IteratorKind::Owned))
                }
                BuiltinType::Range => {
                    let element = *arguments.first()?;
                    Some((element, IteratorKind::Range))
                }
                _ => None,
            }
        }
        TypeKind::Slice { element } => Some((element, IteratorKind::Shared)),
        TypeKind::InlineArray { element, .. } => Some((element, IteratorKind::Owned)),
        _ => None,
    }
}

/// A function value can be read provisionally. Capability analysis checks its actual captures.
pub fn is_copyable_shape(definitions: &Definitions, types: &TypeInterner, ty: TypeId) -> bool {
    super::markers::can_read_copy(definitions, types, ty)
}

/// Generic values need cleanup unless their complete representation is known to be trivial.
pub fn type_requires_cleanup(definitions: &Definitions, types: &TypeInterner, ty: TypeId) -> bool {
    !super::markers::trivial_cleanup(definitions, types, ty)
}

/// True when the type itself is a slice, which cannot be a standalone local.
pub fn is_standalone_slice(types: &TypeInterner, ty: TypeId) -> bool {
    matches!(types.get(ty), Some(TypeKind::Slice { .. }))
}

/// Validate declaration-shape invariants that do not require a body.
///
/// A sequence target must appear directly behind a reference. Nominal
/// references must name a collected definition and use its exact arity.
pub fn well_formed(
    definitions: &Definitions,
    types: &TypeInterner,
    ty: TypeId,
) -> Result<(), PropertyError> {
    well_formed_inner(definitions, types, ty, false)
}

fn well_formed_inner(
    definitions: &Definitions,
    types: &TypeInterner,
    ty: TypeId,
    behind_reference: bool,
) -> Result<(), PropertyError> {
    let kind = types
        .get(ty)
        .ok_or(PropertyError::NotNominal { found: ty })?;
    match kind {
        TypeKind::Bool
        | TypeKind::Void
        | TypeKind::Never
        | TypeKind::Integer(_)
        | TypeKind::Float(_)
        | TypeKind::Parameter(_)
        | TypeKind::Internal(_) => Ok(()),
        TypeKind::Closure { arguments, .. } | TypeKind::GeneratorFrame { arguments, .. } => {
            for argument in arguments {
                well_formed_inner(definitions, types, *argument, false)?;
            }
            Ok(())
        }
        TypeKind::Function(signature) => {
            let Some(signature) = types.callable(*signature) else {
                return Ok(());
            };
            for parameter in &signature.parameters {
                well_formed_inner(definitions, types, parameter.passing_type, false)?;
            }
            well_formed_inner(definitions, types, signature.result, false)
        }
        TypeKind::Tuple(elements) => {
            for element in elements {
                well_formed_inner(definitions, types, *element, false)?;
            }
            Ok(())
        }
        TypeKind::InlineArray { element, .. } => {
            well_formed_inner(definitions, types, *element, false)
        }
        TypeKind::Slice { element } => {
            if !behind_reference {
                return Err(PropertyError::StandaloneSlice { found: ty });
            }
            well_formed_inner(definitions, types, *element, false)
        }
        TypeKind::Reference { target, .. } => well_formed_inner(definitions, types, *target, true),
        TypeKind::Nominal {
            definition,
            arguments,
        } => {
            let definition = definitions
                .type_def(*definition)
                .ok_or(PropertyError::UnknownTypeDef(*definition))?;
            if definition.generics.len() != arguments.len() {
                return Err(PropertyError::ArityMismatch {
                    definition: definition.id,
                    expected: definition.generics.len(),
                    actual: arguments.len(),
                });
            }
            if !behind_reference
                && definition
                    .builtin()
                    .is_some_and(BuiltinType::is_view_target)
            {
                return Err(PropertyError::StandaloneView { found: ty });
            }
            if definition.builtin() == Some(BuiltinType::Atomic)
                && !matches!(
                    types.get(arguments[0]),
                    Some(TypeKind::Integer(_) | TypeKind::Bool)
                )
            {
                return Err(PropertyError::InvalidAtomicScalar);
            }
            for argument in arguments {
                well_formed_inner(definitions, types, *argument, false)?;
            }
            Ok(())
        }
    }
}

fn check_arity(info: NominalInfo<'_, '_>) -> Result<(), PropertyError> {
    if info.definition.generics.len() != info.arguments.len() {
        return Err(PropertyError::ArityMismatch {
            definition: info.definition.id,
            expected: info.definition.generics.len(),
            actual: info.arguments.len(),
        });
    }
    Ok(())
}

// Keep this import meaningful for downstream users who only import the module.
pub use crate::types::definitions::FieldDef as ResolvedFieldDef;
