//! Deterministic type interning keyed by canonical `TypeKind` values.

use std::collections::BTreeMap;

use crate::frontend::token::PrimitiveType;
use crate::ids::{BodyId, CallableSignatureId, GenericParamId, IdCounter, TypeDefId, TypeId};

use super::{FloatType, IntType, InternalType, ParameterContract, RefMode, TypeKind};

/// A canonical callable shape stored beside the type table.
///
/// This is deliberately independent of `mir::Signature`: the type layer only
/// records the written parameter conventions and result. Implementation
/// identity, capture state, and transfer summaries belong to later phases.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CallableSignature {
    pub parameters: Vec<ParameterContract>,
    pub result: TypeId,
}

impl CallableSignature {
    pub fn new(parameters: Vec<ParameterContract>, result: TypeId) -> Self {
        Self { parameters, result }
    }

    pub fn parameter_count(&self) -> usize {
        self.parameters.len()
    }
}

/// Dense callable-shape storage. IDs are assigned in first-intern order.
#[derive(Debug, Clone, Default)]
pub struct CallableSignatures {
    entries: Vec<CallableSignature>,
}

impl CallableSignatures {
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn get(&self, id: CallableSignatureId) -> Option<&CallableSignature> {
        self.entries.get(id.index())
    }

    pub fn iter(&self) -> impl Iterator<Item = (CallableSignatureId, &CallableSignature)> + '_ {
        self.entries
            .iter()
            .enumerate()
            .map(|(index, signature)| (CallableSignatureId::from_u32(index as u32), signature))
    }
}

/// A deterministic substitution from generic parameters to concrete types.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct TypeSubstitution {
    map: BTreeMap<GenericParamId, TypeId>,
}

impl TypeSubstitution {
    pub fn new() -> Self {
        Self {
            map: BTreeMap::new(),
        }
    }

    pub fn from_pairs(pairs: impl IntoIterator<Item = (GenericParamId, TypeId)>) -> Self {
        let mut substitution = Self::new();
        for (parameter, ty) in pairs {
            substitution.insert(parameter, ty);
        }
        substitution
    }

    pub fn insert(&mut self, parameter: GenericParamId, ty: TypeId) -> Option<TypeId> {
        self.map.insert(parameter, ty)
    }

    pub fn get(&self, parameter: GenericParamId) -> Option<TypeId> {
        self.map.get(&parameter).copied()
    }

    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }

    pub fn len(&self) -> usize {
        self.map.len()
    }

    pub fn iter(&self) -> impl Iterator<Item = (GenericParamId, TypeId)> + '_ {
        self.map.iter().map(|(parameter, ty)| (*parameter, *ty))
    }
}

/// Owns the canonical type table for one compilation.
#[derive(Debug, Clone)]
pub struct TypeInterner {
    kinds: Vec<TypeKind>,
    lookup: BTreeMap<TypeKind, TypeId>,
    counter: IdCounter<TypeId>,
    callables: CallableSignatures,
    callable_lookup: BTreeMap<CallableSignature, CallableSignatureId>,
    callable_counter: IdCounter<CallableSignatureId>,
}

impl TypeInterner {
    pub(crate) fn primitive(&mut self, primitive: PrimitiveType) -> TypeId {
        match primitive {
            PrimitiveType::Bool => self.bool(),
            PrimitiveType::Void => self.void(),
            PrimitiveType::Never => self.never(),
            PrimitiveType::I8 => self.i8(),
            PrimitiveType::I16 => self.i16(),
            PrimitiveType::I32 => self.i32(),
            PrimitiveType::I64 => self.i64(),
            PrimitiveType::U8 => self.u8(),
            PrimitiveType::U16 => self.u16(),
            PrimitiveType::U32 => self.u32(),
            PrimitiveType::U64 => self.u64(),
            PrimitiveType::Usize => self.usize(),
            PrimitiveType::F32 => self.f32(),
            PrimitiveType::F64 => self.f64(),
        }
    }

    /// Create an interner with every primitive type pre-interned in a fixed
    /// order. The order is part of the deterministic dump contract.
    pub fn new() -> Self {
        let mut interner = Self {
            kinds: Vec::new(),
            lookup: BTreeMap::new(),
            counter: IdCounter::new(),
            callables: CallableSignatures::default(),
            callable_lookup: BTreeMap::new(),
            callable_counter: IdCounter::new(),
        };

        interner.intern_kind(TypeKind::Bool);
        interner.intern_kind(TypeKind::Void);
        interner.intern_kind(TypeKind::Never);
        for ty in [
            IntType::I8,
            IntType::I16,
            IntType::I32,
            IntType::I64,
            IntType::U8,
            IntType::U16,
            IntType::U32,
            IntType::U64,
            IntType::Usize,
        ] {
            interner.intern_kind(TypeKind::Integer(ty));
        }
        interner.intern_kind(TypeKind::Float(FloatType::F32));
        interner.intern_kind(TypeKind::Float(FloatType::F64));
        interner
    }

    pub fn len(&self) -> usize {
        self.kinds.len()
    }

    pub fn is_empty(&self) -> bool {
        self.kinds.is_empty()
    }

    /// Resolve an interned type. Panics only for an ID not produced by this
    /// interner.
    pub fn resolve(&self, id: TypeId) -> &TypeKind {
        &self.kinds[id.index()]
    }

    pub fn get(&self, id: TypeId) -> Option<&TypeKind> {
        self.kinds.get(id.index())
    }

    /// Render a resolved type for diagnostics and editor queries. The caller
    /// controls how much of each module-qualified nominal name to show.
    pub fn describe(
        &self,
        id: TypeId,
        definitions: &super::Definitions,
        display_name: impl Fn(&str) -> &str + Copy,
    ) -> String {
        let describe = |ty| self.describe(ty, definitions, display_name);
        let list = |tys: &[TypeId]| {
            tys.iter()
                .copied()
                .map(describe)
                .collect::<Vec<_>>()
                .join(", ")
        };
        match self.get(id) {
            Some(TypeKind::Bool) => "bool".into(),
            Some(TypeKind::Void) => "void".into(),
            Some(TypeKind::Never) => "never".into(),
            Some(TypeKind::Integer(integer)) => format!("{integer:?}").to_lowercase(),
            Some(TypeKind::Float(float)) => format!("{float:?}").to_lowercase(),
            Some(TypeKind::Tuple(elements)) => {
                let trailing = if elements.len() == 1 { "," } else { "" };
                format!("({}{trailing})", list(elements))
            }
            Some(TypeKind::InlineArray { element, length }) => {
                format!("[{}; {length}]", describe(*element))
            }
            Some(TypeKind::Slice { element }) => format!("[{}]", describe(*element)),
            Some(TypeKind::Reference { mode, target }) => {
                let prefix = match mode {
                    RefMode::Shared => "&",
                    RefMode::Exclusive => "&mut ",
                };
                format!("{prefix}{}", describe(*target))
            }
            Some(TypeKind::Nominal {
                definition,
                arguments,
            }) => {
                let name = display_name(definitions.type_name(*definition).unwrap_or("unknown"));
                if arguments.is_empty() {
                    name.into()
                } else {
                    format!("{name}<{}>", list(arguments))
                }
            }
            Some(TypeKind::Function(signature)) => {
                let Some(signature) = self.callable(*signature) else {
                    return "fn(...)".into();
                };
                let parameters = signature
                    .parameters
                    .iter()
                    .map(|parameter| describe(parameter.passing_type))
                    .collect::<Vec<_>>();
                format!(
                    "fn({}) -> {}",
                    parameters.join(", "),
                    describe(signature.result)
                )
            }
            Some(TypeKind::Closure { .. }) => "closure".into(),
            Some(TypeKind::GeneratorFrame { .. }) => "generator".into(),
            Some(TypeKind::Parameter(param)) => definitions
                .generic_name(*param)
                .map(display_name)
                .unwrap_or("generic type")
                .into(),
            Some(TypeKind::Internal(_)) => "internal type".into(),
            None => "unknown type".into(),
        }
    }

    /// Look up a type without changing the intern table.
    pub fn id_of(&self, kind: &TypeKind) -> Option<TypeId> {
        self.lookup.get(kind).copied()
    }

    pub fn bool(&mut self) -> TypeId {
        self.intern_kind(TypeKind::Bool)
    }

    pub fn void(&mut self) -> TypeId {
        self.intern_kind(TypeKind::Void)
    }

    pub fn never(&mut self) -> TypeId {
        self.intern_kind(TypeKind::Never)
    }

    pub fn i8(&mut self) -> TypeId {
        self.integer(IntType::I8)
    }

    pub fn i16(&mut self) -> TypeId {
        self.integer(IntType::I16)
    }

    pub fn i32(&mut self) -> TypeId {
        self.integer(IntType::I32)
    }

    pub fn i64(&mut self) -> TypeId {
        self.integer(IntType::I64)
    }

    pub fn u8(&mut self) -> TypeId {
        self.integer(IntType::U8)
    }

    pub fn u16(&mut self) -> TypeId {
        self.integer(IntType::U16)
    }

    pub fn u32(&mut self) -> TypeId {
        self.integer(IntType::U32)
    }

    pub fn u64(&mut self) -> TypeId {
        self.integer(IntType::U64)
    }

    pub fn usize(&mut self) -> TypeId {
        self.integer(IntType::Usize)
    }

    pub fn f32(&mut self) -> TypeId {
        self.float(FloatType::F32)
    }

    pub fn f64(&mut self) -> TypeId {
        self.float(FloatType::F64)
    }

    pub fn integer(&mut self, ty: IntType) -> TypeId {
        self.intern_kind(TypeKind::Integer(ty))
    }

    pub fn float(&mut self, ty: FloatType) -> TypeId {
        self.intern_kind(TypeKind::Float(ty))
    }

    pub fn tuple(&mut self, elements: Vec<TypeId>) -> TypeId {
        // The source spelling `()` is the unit type. Normalize it here so the
        // empty tuple never becomes a second representation of `void`.
        if elements.is_empty() {
            return self.void();
        }
        self.intern_kind(TypeKind::Tuple(elements))
    }

    pub fn reference(&mut self, mode: RefMode, target: TypeId) -> TypeId {
        self.intern_kind(TypeKind::Reference { mode, target })
    }

    pub fn slice(&mut self, element: TypeId) -> TypeId {
        self.intern_kind(TypeKind::Slice { element })
    }

    pub fn inline_array(&mut self, element: TypeId, length: u64) -> TypeId {
        self.intern_kind(TypeKind::InlineArray { element, length })
    }

    pub fn nominal(&mut self, definition: TypeDefId, arguments: Vec<TypeId>) -> TypeId {
        self.intern_kind(TypeKind::Nominal {
            definition,
            arguments,
        })
    }

    /// Alias used by declaration and body resolution.
    pub fn intern_nominal(&mut self, definition: TypeDefId, arguments: Vec<TypeId>) -> TypeId {
        self.nominal(definition, arguments)
    }

    /// Intern a callable shape independently of any MIR signature table.
    pub fn intern_function_signature(
        &mut self,
        parameters: Vec<ParameterContract>,
        result: TypeId,
    ) -> CallableSignatureId {
        let signature = CallableSignature::new(parameters, result);
        if let Some(id) = self.callable_lookup.get(&signature) {
            return *id;
        }
        let id = self
            .callable_counter
            .alloc()
            .expect("callable signature table exhausted its u32 identifier space");
        debug_assert_eq!(id.index(), self.callables.len());
        self.callables.entries.push(signature.clone());
        self.callable_lookup.insert(signature, id);
        id
    }

    /// Intern `fn(parameters...) -> result` and return the function type.
    pub fn intern_function_shape(
        &mut self,
        parameters: Vec<ParameterContract>,
        result: TypeId,
    ) -> TypeId {
        let signature = self.intern_function_signature(parameters, result);
        self.function(signature)
    }

    /// Look up a callable signature without changing the intern table.
    pub(crate) fn callable_id(&self, signature: &CallableSignature) -> Option<CallableSignatureId> {
        self.callable_lookup.get(signature).copied()
    }

    pub fn callable(&self, id: CallableSignatureId) -> Option<&CallableSignature> {
        self.callables.get(id)
    }

    pub fn callables(&self) -> &CallableSignatures {
        &self.callables
    }

    /// Intern the parameters named by `ids` in order.
    pub fn parameters(&mut self, ids: &[GenericParamId]) -> Vec<TypeId> {
        ids.iter()
            .map(|parameter| self.parameter(*parameter))
            .collect()
    }

    /// Materialize `Tuple([])` as `Void` for kinds created before normalization.
    pub fn normalize(&mut self, ty: TypeId) -> TypeId {
        let empty_tuple =
            matches!(self.resolve(ty), TypeKind::Tuple(elements) if elements.is_empty());
        if empty_tuple {
            self.void()
        } else {
            ty
        }
    }

    /// Apply a generic substitution structurally.
    ///
    /// Substitution re-interns canonical shapes, so equal results share IDs.
    /// Missing parameters are left rigid, which is what generic-body checking
    /// needs. Function shapes are substituted in both parameters and result.
    pub fn substitute(&mut self, ty: TypeId, substitution: &TypeSubstitution) -> TypeId {
        if substitution.is_empty() {
            return ty;
        }
        let kind = self.resolve(ty).clone();
        match kind {
            TypeKind::Parameter(parameter) => substitution.get(parameter).unwrap_or(ty),
            TypeKind::Tuple(elements) => {
                let elements = elements
                    .iter()
                    .map(|element| self.substitute(*element, substitution))
                    .collect();
                self.tuple(elements)
            }
            TypeKind::InlineArray { element, length } => {
                let element = self.substitute(element, substitution);
                self.inline_array(element, length)
            }
            TypeKind::Slice { element } => {
                let element = self.substitute(element, substitution);
                self.slice(element)
            }
            TypeKind::Reference { mode, target } => {
                let target = self.substitute(target, substitution);
                self.reference(mode, target)
            }
            TypeKind::Nominal {
                definition,
                arguments,
            } => {
                let arguments = arguments
                    .iter()
                    .map(|argument| self.substitute(*argument, substitution))
                    .collect();
                self.nominal(definition, arguments)
            }
            TypeKind::Function(signature_id) => {
                let Some(signature) = self.callables.get(signature_id).cloned() else {
                    return ty;
                };
                let parameters = signature
                    .parameters
                    .iter()
                    .map(|parameter| ParameterContract {
                        passing_type: self.substitute(parameter.passing_type, substitution),
                        permits_vacancy_on_error: parameter.permits_vacancy_on_error,
                    })
                    .collect();
                let result = self.substitute(signature.result, substitution);
                self.intern_function_shape(parameters, result)
            }
            TypeKind::Closure {
                body,
                arguments,
                vacancies,
            } => {
                let arguments = arguments
                    .iter()
                    .map(|argument| self.substitute(*argument, substitution))
                    .collect();
                self.closure(body, arguments, vacancies)
            }
            TypeKind::GeneratorFrame { body, arguments } => {
                let arguments = arguments
                    .iter()
                    .map(|argument| self.substitute(*argument, substitution))
                    .collect();
                self.generator_frame(body, arguments)
            }
            TypeKind::Bool
            | TypeKind::Void
            | TypeKind::Never
            | TypeKind::Integer(_)
            | TypeKind::Float(_)
            | TypeKind::Internal(_) => ty,
        }
    }

    pub fn function(&mut self, signature: CallableSignatureId) -> TypeId {
        self.intern_kind(TypeKind::Function(signature))
    }

    pub fn closure(
        &mut self,
        body: BodyId,
        arguments: Vec<TypeId>,
        vacancies: Vec<bool>,
    ) -> TypeId {
        self.intern_kind(TypeKind::Closure {
            body,
            arguments,
            vacancies,
        })
    }

    pub fn generator_frame(&mut self, body: BodyId, arguments: Vec<TypeId>) -> TypeId {
        self.intern_kind(TypeKind::GeneratorFrame { body, arguments })
    }

    pub fn parameter(&mut self, parameter: GenericParamId) -> TypeId {
        self.intern_kind(TypeKind::Parameter(parameter))
    }

    pub fn internal(&mut self, internal: InternalType) -> TypeId {
        self.intern_kind(TypeKind::Internal(internal))
    }

    fn intern_kind(&mut self, kind: TypeKind) -> TypeId {
        if let Some(id) = self.lookup.get(&kind) {
            return *id;
        }
        let id = self
            .counter
            .alloc()
            .expect("type interner exhausted its u32 identifier space");
        debug_assert_eq!(id.index(), self.kinds.len());
        self.kinds.push(kind.clone());
        self.lookup.insert(kind, id);
        id
    }
}

impl Default for TypeInterner {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn primitives_are_preinterned_and_stable() {
        let mut interner = TypeInterner::new();
        let before = interner.len();

        let first = interner.bool();
        let second = interner.bool();
        assert_eq!(first, second);
        assert_eq!(interner.len(), before);
        assert_eq!(interner.resolve(first), &TypeKind::Bool);

        let i64_id = interner.i64();
        assert_eq!(interner.resolve(i64_id), &TypeKind::Integer(IntType::I64));
    }

    #[test]
    fn structural_types_deduplicate() {
        let mut interner = TypeInterner::new();
        let i64_id = interner.i64();
        let bool_id = interner.bool();

        let first = interner.tuple(vec![i64_id, bool_id]);
        let second = interner.tuple(vec![i64_id, bool_id]);
        assert_eq!(first, second);
        assert_eq!(
            interner.resolve(first),
            &TypeKind::Tuple(vec![i64_id, bool_id])
        );
    }

    #[test]
    fn argument_order_is_part_of_identity() {
        let mut interner = TypeInterner::new();
        let i64_id = interner.i64();
        let bool_id = interner.bool();

        let forward = interner.tuple(vec![i64_id, bool_id]);
        let reversed = interner.tuple(vec![bool_id, i64_id]);
        assert_ne!(forward, reversed);
    }

    #[test]
    fn reference_modes_are_distinct() {
        let mut interner = TypeInterner::new();
        let i64_id = interner.i64();
        let shared = interner.reference(RefMode::Shared, i64_id);
        let exclusive = interner.reference(RefMode::Exclusive, i64_id);

        assert_ne!(shared, exclusive);
        assert_eq!(
            interner.resolve(shared),
            &TypeKind::Reference {
                mode: RefMode::Shared,
                target: i64_id,
            }
        );
    }

    #[test]
    fn composite_constructors_deduplicate() {
        let mut interner = TypeInterner::new();
        let u8_id = interner.u8();

        assert_eq!(interner.slice(u8_id), interner.slice(u8_id));
        assert_eq!(
            interner.inline_array(u8_id, 4),
            interner.inline_array(u8_id, 4)
        );
        assert_ne!(
            interner.inline_array(u8_id, 4),
            interner.inline_array(u8_id, 5)
        );
        assert_eq!(
            interner.internal(InternalType::Opaque),
            interner.internal(InternalType::Opaque)
        );
    }
}
