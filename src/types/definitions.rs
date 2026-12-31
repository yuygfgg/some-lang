//! Declaration collection and declaration-type resolution.
//!
//! Collection runs in two phases. Phase 1 records every item header, so a
//! declaration can refer to a later declaration. Phase 2 resolves field,
//! variant, parameter, and result types against the complete type namespace.
//! No body is inspected and no MIR is created here.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::diagnostic::{Diagnostic, DiagnosticCode, InternalCode, TypeCode};
use crate::frontend::ast;
use crate::ids::{
    DefId, FieldId, GenericParamId, IdCounter, IntrinsicId, SignatureId, Span, SymbolId, TypeDefId,
    TypeId, VariantId,
};
use crate::source::SourceMap;
use crate::types::interner::TypeInterner;
use crate::types::markers::{Marker, ShapeRules};
use crate::types::prelude::{IntrinsicDef, Prelude, PreludeTypeIds};
use crate::types::properties::{self, PropertyError};
use crate::types::{ParameterContract, RefMode};

/// Compiler-known nominal types.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BuiltinType {
    Array,
    Box,
    Matrix,
    RowView,
    /// Opaque sequence targets. Only references carry their descriptors.
    Strided,
    Lanes,
    /// Compiler representation of `a..b`. Source syntax does not name it.
    Range,
    Frame,
    Atomic,
    Task,
    TaskGroup,
    Shared,
    Claim,
}

impl BuiltinType {
    /// A sequence descriptor is carried by the reference, never by its target.
    pub const fn is_view_target(self) -> bool {
        matches!(self, Self::Strided | Self::Lanes)
    }

    pub const fn name(self) -> &'static str {
        match self {
            BuiltinType::Array => "Array",
            BuiltinType::Box => "Box",
            BuiltinType::Matrix => "Matrix",
            BuiltinType::RowView => "RowView",
            BuiltinType::Strided => "__Strided",
            BuiltinType::Lanes => "__Lanes",
            BuiltinType::Range => "Range",
            BuiltinType::Frame => "Frame",
            BuiltinType::Atomic => "Atomic",
            BuiltinType::Task => "Task",
            BuiltinType::TaskGroup => "TaskGroup",
            BuiltinType::Shared => "Shared",
            BuiltinType::Claim => "Claim",
        }
    }

    /// Owned allocation kinds. These are never implicitly copyable.
    pub const fn owns_allocation(self) -> bool {
        matches!(
            self,
            BuiltinType::Array
                | BuiltinType::Box
                | BuiltinType::Matrix
                | BuiltinType::RowView
                | BuiltinType::Task
                | BuiltinType::TaskGroup
                | BuiltinType::Shared
                | BuiltinType::Claim
        )
    }
}

/// One generic parameter, with a compilation-global deterministic ID.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GenericParam {
    pub id: GenericParamId,
    pub name: SymbolId,
    pub span: Span,
}

/// A resolved struct field.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldDef {
    pub private: bool,
    pub id: FieldId,
    pub name: SymbolId,
    pub ty: TypeId,
    pub span: Span,
    pub index: u32,
}

impl FieldDef {
    pub fn visible_at(&self, span: Span) -> bool {
        !self.private || self.span.file == span.file
    }
}

/// A resolved enum variant. Tuple payloads are written in order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VariantDef {
    pub id: VariantId,
    pub name: SymbolId,
    pub payload: Vec<TypeId>,
    pub span: Span,
    pub index: u32,
}

/// The declaration shape of a nominal type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeDefKind {
    ForeignHandle,
    Struct { fields: Vec<FieldDef> },
    Enum { variants: Vec<VariantDef> },
    Builtin(BuiltinType),
}

/// A collected nominal declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeDef {
    pub id: TypeDefId,
    pub name: SymbolId,
    pub span: Span,
    pub generics: Vec<GenericParam>,
    pub kind: TypeDefKind,
}

impl TypeDef {
    pub fn fields(&self) -> Option<&[FieldDef]> {
        match &self.kind {
            TypeDefKind::Struct { fields } => Some(fields),
            _ => None,
        }
    }

    pub fn variants(&self) -> Option<&[VariantDef]> {
        match &self.kind {
            TypeDefKind::Enum { variants } => Some(variants),
            _ => None,
        }
    }

    pub fn builtin(&self) -> Option<BuiltinType> {
        match &self.kind {
            TypeDefKind::Builtin(builtin) => Some(*builtin),
            _ => None,
        }
    }

    pub fn generic_arity(&self) -> usize {
        self.generics.len()
    }

    pub fn field(&self, field: FieldId) -> Option<&FieldDef> {
        self.fields()?
            .iter()
            .find(|candidate| candidate.id == field)
    }

    pub fn field_by_index(&self, index: usize) -> Option<&FieldDef> {
        self.fields()?.get(index)
    }

    pub fn field_by_symbol(&self, name: SymbolId) -> Option<&FieldDef> {
        self.fields()?
            .iter()
            .find(|candidate| candidate.name == name)
    }

    pub fn variant(&self, variant: VariantId) -> Option<&VariantDef> {
        self.variants()?
            .iter()
            .find(|candidate| candidate.id == variant)
    }

    pub fn variant_by_index(&self, index: usize) -> Option<&VariantDef> {
        self.variants()?.get(index)
    }

    pub fn variant_by_symbol(&self, name: SymbolId) -> Option<&VariantDef> {
        self.variants()?
            .iter()
            .find(|candidate| candidate.name == name)
    }
}

/// Whether a callable declaration builds a value or a generator frame.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValueKind {
    Function,
    Generator,
}

/// One written parameter of a function or generator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParamDef {
    pub name: SymbolId,
    pub ty: TypeId,
    pub mutable: bool,
    pub vacant: bool,
}

/// A resolved function or generator declaration.
///
/// For a generator, `result` is the declared yielded type in this phase. Once
/// lowering creates a body ID, the callable's constructed result becomes the
/// corresponding `GeneratorFrame`; `yielded` already records that type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValueDef {
    pub name: SymbolId,
    pub foreign: Option<ast::ForeignBinding>,
    pub def_id: DefId,
    pub generics: Vec<GenericParam>,
    pub params: Vec<ParamDef>,
    pub result: TypeId,
    pub kind: ValueKind,
    pub yielded: Option<TypeId>,
    pub span: Span,
    /// Present when this value is a compiler-provided intrinsic.
    pub intrinsic: Option<IntrinsicId>,
    pub signature_id: SignatureId,
}

/// A callable shape attached to a declaration. Unlike
/// [`crate::types::interner::CallableSignature`] this carries declaration
/// identity and source metadata.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeclaredSignature {
    pub id: SignatureId,
    pub def_id: DefId,
    pub parameters: Vec<ParameterContract>,
    pub result: TypeId,
    pub kind: ValueKind,
    pub generics: Vec<GenericParamId>,
    pub yielded: Option<TypeId>,
    pub span: Option<Span>,
}

/// Dense declaration-signature table with a definition index.
///
/// Lowering allocates closure and other body-local signatures in the program
/// signature table, whose IDs are independent of declaration IDs. Analysis
/// looks those signatures up through this table, so lower registered bodies
/// publish an override keyed by the program `SignatureId`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DeclaredSignatures {
    entries: Vec<DeclaredSignature>,
    by_def: BTreeMap<DefId, SignatureId>,
    overrides: std::cell::RefCell<BTreeMap<SignatureId, &'static DeclaredSignature>>,
}

impl DeclaredSignatures {
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn get(&self, id: SignatureId) -> Option<&DeclaredSignature> {
        if let Some(signature) = self.overrides.borrow().get(&id) {
            return Some(*signature);
        }
        self.entries.get(id.index())
    }

    /// Publish the callable metadata for a body-local program signature.
    ///
    /// The value is leaked so the override can be returned with the table's
    /// lifetime without unsafe code; one small record per body is bounded by
    /// the compilation.
    fn register_override(&self, signature: DeclaredSignature) {
        let id = signature.id;
        let signature: &'static DeclaredSignature = Box::leak(Box::new(signature));
        self.overrides.borrow_mut().insert(id, signature);
    }

    /// A definition refers to its declaration even if a MIR signature has the same ID.
    pub fn for_def(&self, def_id: DefId) -> Option<&DeclaredSignature> {
        self.by_def
            .get(&def_id)
            .and_then(|signature| self.entries.get(signature.index()))
    }

    pub fn iter(&self) -> impl Iterator<Item = &DeclaredSignature> + '_ {
        self.entries.iter()
    }

    fn insert(&mut self, signature: DeclaredSignature) {
        debug_assert_eq!(signature.id.index(), self.entries.len());
        self.by_def.insert(signature.def_id, signature.id);
        self.entries.push(signature);
    }
}

/// Deterministic symbol table owned by a `Definitions` value.
///
/// It mirrors the names of source declarations and prelude metadata. A
/// `SourceMap` is not required because every span already carries a `FileId`.
#[derive(Debug, Clone, Default)]
pub struct SymbolTable {
    names: Vec<String>,
    ids: BTreeMap<String, SymbolId>,
    counter: IdCounter<SymbolId>,
}

impl SymbolTable {
    pub fn new() -> Self {
        Self::default()
    }

    fn try_intern(&mut self, name: &str) -> Result<SymbolId, crate::ids::IdOverflow> {
        if let Some(id) = self.ids.get(name) {
            return Ok(*id);
        }
        let id = self.counter.alloc()?;
        debug_assert_eq!(id.index(), self.names.len());
        self.names.push(name.to_owned());
        self.ids.insert(name.to_owned(), id);
        Ok(id)
    }

    pub fn get(&self, name: &str) -> Option<SymbolId> {
        self.ids.get(name).copied()
    }

    pub fn resolve(&self, id: SymbolId) -> Option<&str> {
        self.names.get(id.index()).map(String::as_str)
    }

    pub fn len(&self) -> usize {
        self.names.len()
    }

    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }

    pub fn iter(&self) -> impl Iterator<Item = (SymbolId, &str)> + '_ {
        self.names
            .iter()
            .enumerate()
            .map(|(index, name)| (SymbolId::from_u32(index as u32), name.as_str()))
    }
}

/// Maps generic parameter names to rigid parameter IDs within one declaration.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct GenericScope {
    names: BTreeMap<String, GenericParamId>,
    ordered: Vec<GenericParamId>,
}

impl GenericScope {
    pub fn new() -> Self {
        Self::default()
    }

    /// Insert a parameter. Returns false when the name was already present.
    pub fn insert(&mut self, name: impl Into<String>, parameter: GenericParamId) -> bool {
        let name = name.into();
        if self.names.contains_key(&name) {
            return false;
        }
        self.names.insert(name, parameter);
        self.ordered.push(parameter);
        true
    }

    pub fn lookup(&self, name: &str) -> Option<GenericParamId> {
        self.names.get(name).copied()
    }

    pub fn ids(&self) -> &[GenericParamId] {
        &self.ordered
    }

    pub fn len(&self) -> usize {
        self.ordered.len()
    }

    pub fn is_empty(&self) -> bool {
        self.ordered.is_empty()
    }
}

/// Result of declaration collection. The interner is the canonical table in
/// which every resolved declaration `TypeId` was created.
#[derive(Debug)]
pub struct CollectResult {
    pub definitions: Definitions,
    pub types: TypeInterner,
    pub diagnostics: Vec<Diagnostic>,
}

/// Collection into a caller-owned interner.
#[derive(Debug)]
pub struct CollectOutcome {
    pub definitions: Definitions,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Debug, Clone)]
struct ClosureShape {
    signature: SignatureId,
    captures: Vec<Option<TypeId>>,
}

/// All declaration metadata for one compilation.
#[derive(Debug, Clone)]
pub struct Definitions {
    body_ids: BTreeMap<DefId, crate::ids::BodyId>,
    types: Vec<TypeDef>,
    pub(crate) c_records: BTreeMap<TypeDefId, std::sync::Arc<super::ffi::CRecord>>,
    values: BTreeMap<SymbolId, ValueDef>,
    type_names: BTreeMap<SymbolId, TypeDefId>,
    destructors: BTreeMap<TypeDefId, DefId>,
    marker_overrides: BTreeMap<(TypeDefId, Marker), bool>,
    marker_bounds: BTreeMap<(GenericParamId, Marker), bool>,
    pub(super) shape_rules: std::cell::OnceCell<ShapeRules>,
    variant_indices: BTreeMap<TypeDefId, BTreeMap<SymbolId, usize>>,
    signatures: DeclaredSignatures,
    symbols: SymbolTable,
    prelude_ids: Option<PreludeTypeIds>,
    intrinsics: Vec<IntrinsicDef>,
    prelude_type_names: BTreeSet<SymbolId>,
    prelude_value_names: BTreeSet<SymbolId>,
    type_counter: IdCounter<TypeDefId>,
    value_counter: IdCounter<DefId>,
    generic_counter: IdCounter<GenericParamId>,
    field_counter: IdCounter<FieldId>,
    variant_counter: IdCounter<VariantId>,
    signature_counter: IdCounter<SignatureId>,
    closure_copyable: std::cell::RefCell<BTreeMap<crate::ids::BodyId, bool>>,
    closure_shapes: std::cell::RefCell<BTreeMap<crate::ids::BodyId, ClosureShape>>,
    closure_mutates_environment: std::cell::RefCell<BTreeMap<crate::ids::BodyId, bool>>,
}

impl Default for Definitions {
    fn default() -> Self {
        Self::new()
    }
}

impl Definitions {
    pub fn new() -> Self {
        Self {
            body_ids: BTreeMap::new(),
            types: Vec::new(),
            c_records: BTreeMap::new(),
            values: BTreeMap::new(),
            type_names: BTreeMap::new(),
            destructors: BTreeMap::new(),
            marker_overrides: BTreeMap::new(),
            marker_bounds: BTreeMap::new(),
            shape_rules: Default::default(),
            variant_indices: BTreeMap::new(),
            signatures: DeclaredSignatures::default(),
            symbols: SymbolTable::new(),
            prelude_ids: None,
            intrinsics: Vec::new(),
            prelude_type_names: BTreeSet::new(),
            prelude_value_names: BTreeSet::new(),
            type_counter: IdCounter::new(),
            value_counter: IdCounter::new(),
            generic_counter: IdCounter::new(),
            field_counter: IdCounter::new(),
            variant_counter: IdCounter::new(),
            signature_counter: IdCounter::new(),
            closure_copyable: std::cell::RefCell::new(BTreeMap::new()),
            closure_shapes: std::cell::RefCell::new(BTreeMap::new()),
            closure_mutates_environment: std::cell::RefCell::new(BTreeMap::new()),
        }
    }

    /// Record whether a closure's prepared environment fields are all
    /// implicitly copyable. The closure shape records its written parameters
    /// only; this side table lets property queries follow the environment
    /// field types without threading the lowering body map through them.
    pub(crate) fn set_closure_copyable(&self, body: crate::ids::BodyId, copyable: bool) {
        self.closure_copyable.borrow_mut().insert(body, copyable);
    }

    /// Whether a lowered closure environment is copyable, when it is known.
    pub fn closure_copyable(&self, body: crate::ids::BodyId) -> Option<bool> {
        self.closure_copyable.borrow().get(&body).copied()
    }

    pub(crate) fn set_closure_shape(
        &self,
        body: crate::ids::BodyId,
        signature: SignatureId,
        captures: Vec<Option<TypeId>>,
    ) {
        self.closure_shapes.borrow_mut().insert(
            body,
            ClosureShape {
                signature,
                captures,
            },
        );
    }

    pub(crate) fn closure_signature(&self, body: crate::ids::BodyId) -> Option<&DeclaredSignature> {
        let signature = self.closure_shapes.borrow().get(&body)?.signature;
        self.signatures.get(signature)
    }

    pub fn closure_capture_type(&self, body: crate::ids::BodyId, index: u32) -> Option<TypeId> {
        self.closure_shapes
            .borrow()
            .get(&body)?
            .captures
            .get(index as usize)
            .copied()
            .flatten()
    }

    /// The number of prepared environment fields of a closure body.
    pub fn closure_capture_count(&self, body: crate::ids::BodyId) -> Option<usize> {
        self.closure_shapes
            .borrow()
            .get(&body)
            .map(|s| s.captures.len())
    }

    pub(crate) fn closure_bodies(&self) -> Vec<crate::ids::BodyId> {
        self.closure_shapes.borrow().keys().copied().collect()
    }

    /// Record whether a closure body writes or exclusively borrows a captured
    /// environment field. Calling such a closure requires mutable control.
    pub(crate) fn set_closure_mutates_environment(&self, body: crate::ids::BodyId, mutates: bool) {
        self.closure_mutates_environment
            .borrow_mut()
            .insert(body, mutates);
    }

    /// Whether a lowered closure body mutates its environment, when known.
    pub fn closure_mutates_environment(&self, body: crate::ids::BodyId) -> Option<bool> {
        self.closure_mutates_environment
            .borrow()
            .get(&body)
            .copied()
    }

    /// Collect a file and return the canonical interner alongside the
    /// definitions. No `SourceMap` is needed because all spans carry `FileId`.
    pub fn collect(file: &ast::File) -> CollectResult {
        let mut types = TypeInterner::new();
        let outcome = Self::collect_into(file, None, &mut types);
        CollectResult {
            definitions: outcome.definitions,
            types,
            diagnostics: outcome.diagnostics,
        }
    }

    /// Collect into a caller-owned interner. The interner is also used to
    /// materialize every prelude signature type, so prelude `TypeId`s are
    /// valid in the caller's table.
    pub fn collect_into(
        file: &ast::File,
        sources: Option<&mut SourceMap>,
        types: &mut TypeInterner,
    ) -> CollectOutcome {
        let prelude = Prelude::new(types);
        Self::collect_with_prelude(file, sources, types, &prelude)
    }

    pub(crate) fn collect_with_prelude(
        file: &ast::File,
        sources: Option<&mut SourceMap>,
        types: &mut TypeInterner,
        prelude: &Prelude,
    ) -> CollectOutcome {
        let mut diagnostics = Vec::new();
        let mut definitions = Self::new();
        definitions.install_prelude(prelude, &mut diagnostics);
        definitions.collect_items(file, types, &mut diagnostics);
        for definition in &definitions.types {
            if let Some(variants) = definition.variants() {
                definitions.variant_indices.insert(
                    definition.id,
                    variants
                        .iter()
                        .enumerate()
                        .map(|(index, variant)| (variant.name, index))
                        .collect(),
                );
            }
        }
        if let Some(sources) = sources {
            for (_, name) in definitions.symbols.iter() {
                let _ = sources.try_intern(name);
            }
        }
        CollectOutcome {
            definitions,
            diagnostics,
        }
    }

    pub fn prelude_type_ids(&self) -> Option<&PreludeTypeIds> {
        self.prelude_ids.as_ref()
    }

    /// The user body invoked before the fields of a complete value are dropped.
    pub fn destructor(&self, ty: TypeDefId) -> Option<DefId> {
        self.destructors.get(&ty).copied()
    }

    pub fn destructors(&self) -> impl Iterator<Item = (TypeDefId, DefId)> + '_ {
        self.destructors.iter().map(|(&ty, &body)| (ty, body))
    }

    pub fn intrinsics(&self) -> &[IntrinsicDef] {
        &self.intrinsics
    }

    pub fn intrinsic(&self, id: IntrinsicId) -> Option<&IntrinsicDef> {
        self.intrinsics.iter().find(|intrinsic| intrinsic.id == id)
    }

    pub fn type_count(&self) -> usize {
        self.types.len()
    }

    pub fn type_def(&self, id: TypeDefId) -> Option<&TypeDef> {
        self.types.get(id.index())
    }

    pub fn marker_override(&self, id: TypeDefId, marker: Marker) -> Option<bool> {
        self.marker_overrides.get(&(id, marker)).copied()
    }

    pub fn marker_bound(&self, id: GenericParamId, marker: Marker) -> Option<bool> {
        self.marker_bounds.get(&(id, marker)).copied()
    }

    pub fn type_def_mut(&mut self, id: TypeDefId) -> Option<&mut TypeDef> {
        self.shape_rules.take();
        self.variant_indices.remove(&id);
        self.types.get_mut(id.index())
    }

    pub fn type_by_symbol(&self, name: SymbolId) -> Option<&TypeDef> {
        self.type_names.get(&name).and_then(|id| self.type_def(*id))
    }

    pub fn type_by_name(&self, name: &str) -> Option<&TypeDef> {
        self.symbol_id(name)
            .and_then(|symbol| self.type_by_symbol(symbol))
    }

    pub fn type_def_id(&self, name: &str) -> Option<TypeDefId> {
        self.symbol_id(name)
            .and_then(|symbol| self.type_names.get(&symbol).copied())
    }

    pub(crate) fn generic_name(&self, id: GenericParamId) -> Option<&str> {
        self.values()
            .flat_map(|value| &value.generics)
            .chain(
                self.type_names()
                    .filter_map(|(_, id)| self.type_def(id))
                    .flat_map(|ty| &ty.generics),
            )
            .find(|parameter| parameter.id == id)
            .and_then(|parameter| self.symbol_name(parameter.name))
    }

    pub fn type_name(&self, id: TypeDefId) -> Option<&str> {
        self.type_def(id)
            .and_then(|definition| self.symbol_name(definition.name))
    }

    pub fn value(&self, name: &str) -> Option<&ValueDef> {
        self.symbol_id(name)
            .and_then(|symbol| self.values.get(&symbol))
    }

    pub fn values(&self) -> impl Iterator<Item = &ValueDef> + '_ {
        self.values.values()
    }

    pub fn type_names(&self) -> impl Iterator<Item = (SymbolId, TypeDefId)> + '_ {
        self.type_names
            .iter()
            .map(|(symbol, definition)| (*symbol, *definition))
    }

    pub fn signatures(&self) -> &DeclaredSignatures {
        &self.signatures
    }

    /// Publish the metadata for a signature allocated while lowering a body.
    pub(crate) fn register_runtime_signature(&self, signature: DeclaredSignature) {
        self.signatures.register_override(signature);
    }

    pub fn signature_for(&self, def_id: DefId) -> Option<&DeclaredSignature> {
        self.signatures.for_def(def_id)
    }

    pub fn symbol_id(&self, name: &str) -> Option<SymbolId> {
        self.symbols.get(name)
    }

    pub fn symbol_name(&self, id: SymbolId) -> Option<&str> {
        self.symbols.resolve(id)
    }

    pub fn symbols(&self) -> &SymbolTable {
        &self.symbols
    }

    pub fn field(&self, definition: TypeDefId, field: FieldId) -> Option<&FieldDef> {
        self.type_def(definition)?.field(field)
    }

    pub fn field_by_name(&self, definition: TypeDefId, name: &str) -> Option<&FieldDef> {
        let symbol = self.symbol_id(name)?;
        self.type_def(definition)?.field_by_symbol(symbol)
    }

    pub fn field_by_index(&self, definition: TypeDefId, index: usize) -> Option<&FieldDef> {
        self.type_def(definition)?.field_by_index(index)
    }

    pub fn variant(&self, definition: TypeDefId, variant: VariantId) -> Option<&VariantDef> {
        self.type_def(definition)?.variant(variant)
    }

    pub fn variant_by_name(&self, definition: TypeDefId, name: &str) -> Option<&VariantDef> {
        let symbol = self.symbol_id(name)?;
        let ty = self.type_def(definition)?;
        match self.variant_indices.get(&definition) {
            Some(index) => ty.variant_by_index(*index.get(&symbol)?),
            None => ty.variant_by_symbol(symbol),
        }
    }

    pub fn generic_arity(&self, definition: TypeDefId) -> Option<usize> {
        self.type_def(definition)
            .map(|definition| definition.generics.len())
    }

    pub fn generic_scope(&self, generics: &[GenericParam]) -> GenericScope {
        let mut scope = GenericScope::new();
        for generic in generics {
            let name = self
                .symbol_name(generic.name)
                .unwrap_or("<generic>")
                .to_owned();
            scope.insert(name, generic.id);
        }
        scope
    }

    fn install_prelude(&mut self, prelude: &Prelude, diagnostics: &mut Vec<Diagnostic>) {
        for header in &prelude.type_headers {
            let name = self.intern_name(header.name, diagnostics);
            let mut generics = Vec::with_capacity(header.generics.len());
            for generic in &header.generics {
                generics.push(GenericParam {
                    id: generic.id,
                    name: self.intern_name(generic.name, diagnostics),
                    span: Span::synthetic(),
                });
            }
            let kind = match &header.kind {
                crate::types::prelude::PreludeTypeKind::Builtin(builtin) => {
                    TypeDefKind::Builtin(*builtin)
                }
                crate::types::prelude::PreludeTypeKind::Struct(fields) => TypeDefKind::Struct {
                    fields: fields
                        .iter()
                        .enumerate()
                        .map(|(index, field)| FieldDef {
                            private: false,
                            id: field.id,
                            name: self.intern_name(field.name, diagnostics),
                            ty: field.ty,
                            span: Span::synthetic(),
                            index: index as u32,
                        })
                        .collect(),
                },
                crate::types::prelude::PreludeTypeKind::Enum(variants) => TypeDefKind::Enum {
                    variants: variants
                        .iter()
                        .enumerate()
                        .map(|(index, variant)| VariantDef {
                            id: variant.id,
                            name: self.intern_name(variant.name, diagnostics),
                            payload: variant.payload.clone(),
                            span: Span::synthetic(),
                            index: index as u32,
                        })
                        .collect(),
                },
            };
            let definition = TypeDef {
                id: header.id,
                name,
                span: Span::synthetic(),
                generics,
                kind,
            };
            debug_assert_eq!(definition.id.index(), self.types.len());
            self.types.push(definition);
            self.type_names.insert(name, header.id);
            self.prelude_type_names.insert(name);
        }

        for intrinsic in &prelude.intrinsics {
            let name = self.intern_name(intrinsic.name, diagnostics);
            let generics = intrinsic
                .generics
                .iter()
                .map(|generic| GenericParam {
                    id: generic.id,
                    name: self.intern_name(generic.name, diagnostics),
                    span: Span::synthetic(),
                })
                .collect::<Vec<_>>();
            let params = intrinsic
                .params
                .iter()
                .map(|parameter| ParamDef {
                    name: self.intern_name(parameter.name, diagnostics),
                    ty: parameter.ty,
                    mutable: parameter.mutable,
                    vacant: parameter.vacant,
                })
                .collect::<Vec<_>>();
            let value = ValueDef {
                name,
                foreign: None,
                def_id: intrinsic.def_id,
                generics,
                params,
                result: intrinsic.result,
                kind: intrinsic.kind,
                yielded: intrinsic.yielded,
                span: Span::synthetic(),
                intrinsic: Some(intrinsic.id),
                signature_id: intrinsic.signature_id,
            };
            self.values.insert(name, value);
            self.prelude_value_names.insert(name);
            self.signatures.insert(DeclaredSignature {
                id: intrinsic.signature_id,
                def_id: intrinsic.def_id,
                parameters: intrinsic
                    .params
                    .iter()
                    .map(|parameter| ParameterContract {
                        passing_type: parameter.ty,
                        permits_vacancy_on_error: parameter.vacant,
                    })
                    .collect(),
                result: intrinsic.result,
                kind: intrinsic.kind,
                generics: intrinsic
                    .generics
                    .iter()
                    .map(|generic| generic.id)
                    .collect(),
                yielded: intrinsic.yielded,
                span: None,
            });
        }

        self.prelude_ids = Some(prelude.type_ids.clone());
        self.intrinsics = prelude.intrinsics.clone();
        self.type_counter = IdCounter::with_start(prelude.next_type_def);
        self.value_counter = IdCounter::with_start(prelude.next_def);
        self.generic_counter = IdCounter::with_start(prelude.next_generic);
        self.field_counter = IdCounter::with_start(prelude.next_field);
        self.variant_counter = IdCounter::with_start(prelude.next_variant);
        self.signature_counter = IdCounter::with_start(prelude.next_signature);
    }

    pub(crate) fn collect_items(
        &mut self,
        file: &ast::File,
        types: &mut TypeInterner,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let mut struct_headers = Vec::new();
        let mut enum_headers = Vec::new();
        let mut value_headers = Vec::new();

        // Phase 1: intern all names and allocate stable declaration IDs.
        for item in &file.items {
            match &item.kind {
                ast::ItemKind::Struct(definition) => {
                    let Some(name) = self.declare_name(
                        &definition.name,
                        definition.name_span,
                        true,
                        diagnostics,
                    ) else {
                        continue;
                    };
                    let generics = self.collect_generics(&definition.generics, diagnostics);
                    let Some(id) = self.alloc_type_id(diagnostics) else {
                        continue;
                    };
                    let kind = if definition.opaque {
                        TypeDefKind::ForeignHandle
                    } else {
                        TypeDefKind::Struct { fields: Vec::new() }
                    };
                    let header = TypeDef {
                        id,
                        name,
                        span: definition.span,
                        generics,
                        kind,
                    };
                    debug_assert_eq!(header.id.index(), self.types.len());
                    self.types.push(header);
                    self.type_names.insert(name, id);
                    if !definition.opaque {
                        struct_headers.push((id, definition));
                    }
                }
                ast::ItemKind::Enum(definition) => {
                    let Some(name) = self.declare_name(
                        &definition.name,
                        definition.name_span,
                        true,
                        diagnostics,
                    ) else {
                        continue;
                    };
                    let generics = self.collect_generics(&definition.generics, diagnostics);
                    let Some(id) = self.alloc_type_id(diagnostics) else {
                        continue;
                    };
                    let kind = TypeDefKind::Enum {
                        variants: Vec::new(),
                    };
                    let header = TypeDef {
                        id,
                        name,
                        span: definition.span,
                        generics,
                        kind,
                    };
                    debug_assert_eq!(header.id.index(), self.types.len());
                    self.types.push(header);
                    self.type_names.insert(name, id);
                    enum_headers.push((id, definition));
                }
                ast::ItemKind::Fn(definition) | ast::ItemKind::Destructor(definition) => {
                    let destructor = matches!(item.kind, ast::ItemKind::Destructor(_));
                    if destructor && item.exported {
                        diagnostics.push(Diagnostic::new(
                            DiagnosticCode::Type(TypeCode::Mismatch),
                            "a destructor belongs to its type and cannot be exported separately",
                            item.span,
                        ));
                    }
                    let Some(name) = self.declare_name(
                        &definition.name,
                        definition.name_span,
                        false,
                        diagnostics,
                    ) else {
                        continue;
                    };
                    let generics = self.collect_generics(&definition.generics, diagnostics);
                    let Some((def_id, signature_id)) = self.alloc_value_ids(diagnostics) else {
                        continue;
                    };
                    self.values.insert(
                        name,
                        ValueDef {
                            name,
                            foreign: definition.foreign.clone(),
                            def_id,
                            generics: generics.clone(),
                            params: Vec::new(),
                            result: types.void(),
                            kind: ValueKind::Function,
                            yielded: None,
                            span: definition.span,
                            intrinsic: None,
                            signature_id,
                        },
                    );
                    value_headers.push(ValueHeader {
                        name,
                        def_id,
                        signature_id,
                        generics,
                        params: &definition.params,
                        result: &definition.result,
                        yielded: None,
                        destructor,
                        span: definition.span,
                    });
                }
                ast::ItemKind::Gen(definition) => {
                    let Some(name) = self.declare_name(
                        &definition.name,
                        definition.name_span,
                        false,
                        diagnostics,
                    ) else {
                        continue;
                    };
                    let generics = self.collect_generics(&definition.generics, diagnostics);
                    let Some((def_id, signature_id)) = self.alloc_value_ids(diagnostics) else {
                        continue;
                    };
                    self.values.insert(
                        name,
                        ValueDef {
                            name,
                            foreign: None,
                            def_id,
                            generics: generics.clone(),
                            params: Vec::new(),
                            result: types.void(),
                            kind: ValueKind::Generator,
                            yielded: None,
                            span: definition.span,
                            intrinsic: None,
                            signature_id,
                        },
                    );
                    value_headers.push(ValueHeader {
                        name,
                        def_id,
                        signature_id,
                        generics,
                        params: &definition.params,
                        result: &definition.yielded,
                        yielded: Some(&definition.yielded),
                        destructor: false,
                        span: definition.span,
                    });
                }
                ast::ItemKind::Marker(_)
                | ast::ItemKind::MarkerImpl(_)
                | ast::ItemKind::Interface(_)
                | ast::ItemKind::InterfaceAlias(_)
                | ast::ItemKind::Impl(_)
                | ast::ItemKind::Invalid => {}
            }
        }

        // A specialized signature can contain the frame of a later generator.
        // Reserve named body IDs before resolving types. MIR uses the same table.
        for header in &value_headers {
            let id = crate::ids::BodyId::from_u32(self.body_ids.len() as u32);
            self.body_ids.insert(header.def_id, id);
        }

        // Phase 2a: resolve struct fields and enum variants.
        for &(id, definition) in &struct_headers {
            let scope = self.generic_scope(
                self.type_def(id)
                    .map(|definition| definition.generics.as_slice())
                    .unwrap_or(&[]),
            );
            let mut fields = Vec::with_capacity(definition.fields.len());
            let mut seen: BTreeMap<SymbolId, Span> = BTreeMap::new();
            for (index, field) in definition.fields.iter().enumerate() {
                let name = self.intern_name(&field.name, diagnostics);
                if let Some(previous) = seen.get(&name) {
                    diagnostics.push(
                        Diagnostic::new(
                            DiagnosticCode::Type(TypeCode::Mismatch),
                            format!("duplicate field `{}`", field.name),
                            field.name_span,
                        )
                        .with_related(*previous, "first declaration of this field"),
                    );
                } else {
                    seen.insert(name, field.name_span);
                }
                let ty = self.resolve_declared_type(types, &scope, &field.ty, diagnostics);
                let Some(field_id) = self.alloc_field_id(diagnostics) else {
                    continue;
                };
                fields.push(FieldDef {
                    private: field.private,
                    id: field_id,
                    name,
                    ty,
                    span: field.span,
                    index: index as u32,
                });
            }
            if let Some(definition) = self.type_def_mut(id) {
                definition.kind = TypeDefKind::Struct { fields };
            }
        }

        for (id, definition) in enum_headers {
            let scope = self.generic_scope(
                self.type_def(id)
                    .map(|definition| definition.generics.as_slice())
                    .unwrap_or(&[]),
            );
            let mut variants = Vec::with_capacity(definition.variants.len());
            let mut seen: BTreeMap<SymbolId, Span> = BTreeMap::new();
            for (index, variant) in definition.variants.iter().enumerate() {
                let name = self.intern_name(&variant.name, diagnostics);
                if let Some(previous) = seen.get(&name) {
                    diagnostics.push(
                        Diagnostic::new(
                            DiagnosticCode::Type(TypeCode::Mismatch),
                            format!("duplicate variant `{}`", variant.name),
                            variant.name_span,
                        )
                        .with_related(*previous, "first declaration of this variant"),
                    );
                } else {
                    seen.insert(name, variant.name_span);
                }
                let payload = match &variant.payload {
                    ast::VariantPayload::Unit => Vec::new(),
                    ast::VariantPayload::Tuple(types_ast) => types_ast
                        .iter()
                        .map(|ty| self.resolve_declared_type(types, &scope, ty, diagnostics))
                        .collect(),
                };
                let Some(variant_id) = self.alloc_variant_id(diagnostics) else {
                    continue;
                };
                variants.push(VariantDef {
                    id: variant_id,
                    name,
                    payload,
                    span: variant.span,
                    index: index as u32,
                });
            }
            if let Some(definition) = self.type_def_mut(id) {
                definition.kind = TypeDefKind::Enum { variants };
            }
        }

        // Resolve C layouts after all field types, including forward references.
        let mut foreign_symbols = BTreeMap::new();
        let mut records = BTreeMap::new();
        for (id, decl) in struct_headers {
            let Some(name) = &decl.c_name else { continue };
            declare_c_symbol(&mut foreign_symbols, name, decl.name_span, diagnostics);
            records.insert(id, name.as_str());
        }
        self.c_records = super::ffi::collect_records(types, self, records, diagnostics);

        // Phase 2b: resolve callable parameters and result/yielded types.
        for header in value_headers {
            let scope = self.generic_scope(&header.generics);
            let mut params = Vec::with_capacity(header.params.len());
            let mut seen: BTreeMap<SymbolId, Span> = BTreeMap::new();
            for parameter in header.params {
                let name = self.intern_name(&parameter.name, diagnostics);
                if let Some(previous) = seen.get(&name) {
                    diagnostics.push(
                        Diagnostic::new(
                            DiagnosticCode::Type(TypeCode::Mismatch),
                            format!("duplicate parameter `{}`", parameter.name),
                            parameter.name_span,
                        )
                        .with_related(*previous, "first declaration of this parameter"),
                    );
                } else if parameter.name != "_" {
                    seen.insert(name, parameter.name_span);
                }
                let ty = self.resolve_declared_type(types, &scope, &parameter.ty, diagnostics);
                if parameter.vacant
                    && !matches!(
                        types.get(ty),
                        Some(crate::types::TypeKind::Reference {
                            mode: RefMode::Exclusive,
                            ..
                        })
                    )
                {
                    diagnostics.push(
                        Diagnostic::new(
                            DiagnosticCode::Type(TypeCode::Mismatch),
                            "vacant parameter must be a mutable reference",
                            parameter.span,
                        )
                        .with_note(
                            "`vacant` is contract metadata on `&mut T`, not a value qualifier",
                        ),
                    );
                }
                params.push(ParamDef {
                    name,
                    ty,
                    mutable: parameter.mutable,
                    vacant: parameter.vacant,
                });
            }
            let result = self.resolve_declared_type(types, &scope, header.result, diagnostics);
            let yielded = header
                .yielded
                .map(|yielded| self.resolve_declared_type(types, &scope, yielded, diagnostics));
            let mut generics = header.generics;
            if header.destructor {
                if let Err(error) = self.register_destructor(
                    types,
                    header.def_id,
                    &params,
                    &mut generics,
                    header.span,
                ) {
                    diagnostics.push(error);
                }
            }
            let Some(value) = self.values.get_mut(&header.name) else {
                continue;
            };
            value.params = params;
            value.generics = generics;
            value.result = result;
            value.yielded = yielded;
            let value = value.clone();
            if let Some(binding) = &value.foreign {
                if !binding.runtime {
                    declare_c_symbol(
                        &mut foreign_symbols,
                        &binding.symbol,
                        value.span,
                        diagnostics,
                    );
                }
                if let Err(message) =
                    crate::types::ffi::ForeignSignature::from_value(types, self, &value)
                {
                    diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        message,
                        value.span,
                    ));
                }
            }
            self.signatures.insert(DeclaredSignature {
                id: header.signature_id,
                def_id: header.def_id,
                parameters: value
                    .params
                    .iter()
                    .map(|parameter| ParameterContract {
                        passing_type: parameter.ty,
                        permits_vacancy_on_error: parameter.vacant,
                    })
                    .collect(),
                result: value.result,
                kind: value.kind,
                generics: value.generics.iter().map(|generic| generic.id).collect(),
                yielded: value.yielded,
                span: Some(header.span),
            });
        }
        self.collect_marker_impls(file, types, diagnostics);
    }

    // The frontend validates ownership and canonical, unconditional nominal impl heads.
    // Only the markers installed by the fixed prelude have representation semantics.
    fn collect_marker_impls(
        &mut self,
        file: &ast::File,
        types: &mut TypeInterner,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let mut copy_assertions = Vec::new();
        for item in &file.items {
            let ast::ItemKind::MarkerImpl(decl) = &item.kind else {
                continue;
            };
            let [segment] = &decl.interface.segments[..] else {
                continue;
            };
            let Some(marker) = Marker::from_name(&segment.name) else {
                continue;
            };
            let ast::TypeKind::Path(path) = &decl.receiver.kind else {
                continue;
            };
            let [head] = &path.segments[..] else { continue };
            let Some(id) = self.type_def_id(&head.name) else {
                continue;
            };
            self.marker_overrides.insert((id, marker), !decl.negative);
            if marker == Marker::Copy && !decl.negative {
                copy_assertions.push((id, item.span));
            }
        }
        self.shape_rules.take();
        for (definition, span) in copy_assertions {
            let arguments = self
                .type_def(definition)
                .unwrap()
                .generics
                .iter()
                .map(|p| types.parameter(p.id))
                .collect();
            let ty = types.nominal(definition, arguments);
            if super::markers::marker_property(self, types, ty, Marker::Copy) != Some(true) {
                diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    "Copy requires every stored field to support Copy and forbids a destructor",
                    span,
                ));
            }
        }
    }

    fn register_destructor(
        &mut self,
        types: &TypeInterner,
        function: DefId,
        params: &[ParamDef],
        generics: &mut [GenericParam],
        span: Span,
    ) -> Result<(), Diagnostic> {
        use crate::types::TypeKind;
        let reject =
            |message| Diagnostic::new(DiagnosticCode::Type(TypeCode::Mismatch), message, span);
        let [param] = params else {
            return Err(reject(
                "a destructor requires exactly one parameter of type `&mut SelfType`",
            ));
        };
        let Some(TypeKind::Reference {
            mode: RefMode::Exclusive,
            target,
        }) = types.get(param.ty)
        else {
            return Err(reject(
                "a destructor parameter must borrow its type with `&mut`",
            ));
        };
        if param.vacant {
            return Err(reject("a destructor parameter cannot be vacant"));
        }
        let Some(TypeKind::Nominal {
            definition,
            arguments,
        }) = types.get(*target)
        else {
            return Err(reject(
                "a destructor requires a struct or enum declared in this module",
            ));
        };
        let nominal = self.type_def(*definition).expect("resolved nominal type");
        if self.c_records.contains_key(definition) {
            return Err(reject("a C struct cannot have a destructor"));
        }
        if nominal.span.is_synthetic()
            || nominal.span.file != span.file
            || matches!(nominal.kind, TypeDefKind::ForeignHandle)
        {
            return Err(reject(
                "a destructor requires a struct or enum declared in this module",
            ));
        }
        // The runtime instantiates the body with the concrete target's type
        // arguments. Canonicalize header order even for drop<B, A>(x: &mut S<A, B>).
        let mut unused: BTreeMap<_, _> = generics.iter().map(|param| (param.id, *param)).collect();
        let generic_error = || {
            reject("a destructor must cover every instance of its type using each generic parameter exactly once")
        };
        if arguments.len() != generics.len() {
            return Err(generic_error());
        }
        for (argument, parameter) in arguments.iter().zip(generics.iter_mut()) {
            let Some(TypeKind::Parameter(id)) = types.get(*argument) else {
                return Err(generic_error());
            };
            *parameter = unused.remove(id).ok_or_else(generic_error)?;
        }
        if let Some(previous) = self.destructor(*definition) {
            let previous = self
                .values()
                .find(|value| value.def_id == previous)
                .unwrap();
            return Err(reject("this type already has a destructor")
                .with_related(previous.span, "first destructor declared here"));
        }
        self.destructors.insert(*definition, function);
        Ok(())
    }

    pub(crate) fn invalid_value_type(
        &self,
        types: &TypeInterner,
        ty: TypeId,
        span: Span,
    ) -> Option<Diagnostic> {
        let message = match properties::well_formed(self, types, ty) {
            Err(PropertyError::StandaloneSlice { .. }) => {
                "a slice type must appear behind a reference"
            }
            Err(PropertyError::StandaloneView { .. }) => {
                "a sequence view target must appear directly behind a reference"
            }
            Err(PropertyError::InvalidAtomicScalar) => "Atomic requires an integer or bool",
            _ => return None,
        };
        Some(Diagnostic::new(
            DiagnosticCode::Type(TypeCode::Mismatch),
            message,
            span,
        ))
    }

    fn resolve_declared_type(
        &self,
        types: &mut TypeInterner,
        scope: &GenericScope,
        ty: &ast::Type,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> TypeId {
        match resolve_ast_type(types, self, scope, ty) {
            Ok(id) => {
                if let Some(error) = self.invalid_value_type(types, id, ty.span) {
                    diagnostics.push(error);
                }
                id
            }
            Err(errors) => {
                diagnostics.extend(errors);
                // An unresolved field supplies no structural marker evidence.
                types.internal(crate::types::InternalType::Opaque)
            }
        }
    }

    pub(crate) fn body_id(&self, def: DefId) -> crate::ids::BodyId {
        self.body_ids[&def]
    }

    fn collect_generics(
        &mut self,
        generics: &[ast::GenericParam],
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Vec<GenericParam> {
        let mut result = Vec::with_capacity(generics.len());
        let mut seen: BTreeMap<SymbolId, Span> = BTreeMap::new();
        for generic in generics {
            let name = self.intern_name(&generic.name, diagnostics);
            if let Some(previous) = seen.get(&name) {
                diagnostics.push(
                    Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        format!("duplicate generic parameter `{}`", generic.name),
                        generic.span,
                    )
                    .with_related(*previous, "first declaration of this parameter"),
                );
            } else {
                seen.insert(name, generic.span);
            }
            let Some(id) = self.alloc_generic_id(diagnostics) else {
                continue;
            };
            for bound in &generic.bounds {
                let [segment] = &bound.path.segments[..] else {
                    continue;
                };
                let Some(marker) = Marker::from_name(&segment.name) else {
                    continue;
                };
                if bound.kind != ast::ConstraintKind::Remove {
                    self.marker_bounds
                        .insert((id, marker), bound.kind == ast::ConstraintKind::Require);
                }
            }
            result.push(GenericParam {
                id,
                name,
                span: generic.span,
            });
        }
        result
    }

    fn intern_name(&mut self, name: &str, diagnostics: &mut Vec<Diagnostic>) -> SymbolId {
        match self.symbols.try_intern(name) {
            Ok(id) => id,
            Err(error) => {
                diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Internal(InternalCode::InvariantViolation),
                    format!("{error}"),
                    Span::synthetic(),
                ));
                SymbolId::from_u32(u32::MAX)
            }
        }
    }

    fn declare_name(
        &mut self,
        qualified: &str,
        span: Span,
        is_type: bool,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<SymbolId> {
        let name = qualified.rsplit("::").next().unwrap_or(qualified);
        let (namespace, reserved) = if is_type {
            ("type", &self.prelude_type_names)
        } else {
            ("value", &self.prelude_value_names)
        };
        let code = DiagnosticCode::Type(TypeCode::Mismatch);
        if self
            .symbol_id(name)
            .is_some_and(|id| reserved.contains(&id))
        {
            diagnostics.push(Diagnostic::new(
                code,
                format!("{namespace} name `{name}` is reserved by the prelude"),
                span,
            ));
            return None;
        }
        let previous = if is_type {
            self.type_by_name(qualified)
                .map(|definition| definition.span)
        } else {
            self.value(qualified).map(|definition| definition.span)
        };
        if let Some(previous) = previous {
            diagnostics.push(
                Diagnostic::new(code, format!("duplicate {namespace} name `{name}`"), span)
                    .with_related(previous, "first declaration of this name"),
            );
            return None;
        }
        Some(self.intern_name(qualified, diagnostics))
    }

    fn alloc_type_id(&mut self, diagnostics: &mut Vec<Diagnostic>) -> Option<TypeDefId> {
        alloc_or_report(&mut self.type_counter, diagnostics)
    }

    fn alloc_field_id(&mut self, diagnostics: &mut Vec<Diagnostic>) -> Option<FieldId> {
        alloc_or_report(&mut self.field_counter, diagnostics)
    }

    fn alloc_variant_id(&mut self, diagnostics: &mut Vec<Diagnostic>) -> Option<VariantId> {
        alloc_or_report(&mut self.variant_counter, diagnostics)
    }

    fn alloc_generic_id(&mut self, diagnostics: &mut Vec<Diagnostic>) -> Option<GenericParamId> {
        alloc_or_report(&mut self.generic_counter, diagnostics)
    }

    fn alloc_value_ids(
        &mut self,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<(DefId, SignatureId)> {
        let def = alloc_or_report(&mut self.value_counter, diagnostics)?;
        let signature = alloc_or_report(&mut self.signature_counter, diagnostics)?;
        Some((def, signature))
    }
}

fn declare_c_symbol(
    symbols: &mut BTreeMap<String, Span>,
    name: &str,
    span: Span,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let code = DiagnosticCode::Type(TypeCode::Mismatch);
    if reserved_c_symbol(name) {
        diagnostics.push(Diagnostic::new(
            code,
            format!("reserved C symbol `{name}`"),
            span,
        ));
    } else if let Some(first) = symbols.insert(name.into(), span) {
        diagnostics.push(
            Diagnostic::new(code, format!("duplicate C symbol `{name}`"), span)
                .with_related(first, "previous declaration of this C symbol"),
        );
    }
}

fn reserved_c_symbol(name: &str) -> bool {
    // Source identifiers already use the C identifier alphabet. Exclude C11
    // keywords, implementation-reserved names, and compiler-generated symbols.
    name.starts_with('_')
        || ["rt_", "sl_", "prelude_"]
            .iter()
            .any(|prefix| name.starts_with(prefix))
        || name == "main"
        || c_keyword(name)
}

pub(super) fn c_keyword(name: &str) -> bool {
    matches!(
        name,
        "auto"
            | "break"
            | "case"
            | "char"
            | "const"
            | "continue"
            | "default"
            | "do"
            | "double"
            | "else"
            | "enum"
            | "extern"
            | "float"
            | "for"
            | "goto"
            | "if"
            | "inline"
            | "int"
            | "long"
            | "register"
            | "restrict"
            | "return"
            | "short"
            | "signed"
            | "sizeof"
            | "static"
            | "struct"
            | "switch"
            | "typedef"
            | "union"
            | "unsigned"
            | "void"
            | "volatile"
            | "while"
    )
}

struct ValueHeader<'a> {
    name: SymbolId,
    def_id: DefId,
    signature_id: SignatureId,
    generics: Vec<GenericParam>,
    params: &'a [ast::Parameter],
    result: &'a ast::Type,
    yielded: Option<&'a ast::Type>,
    destructor: bool,
    span: Span,
}

fn alloc_or_report<I: crate::ids::Idx>(
    counter: &mut IdCounter<I>,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<I> {
    match counter.alloc() {
        Ok(id) => Some(id),
        Err(error) => {
            diagnostics.push(Diagnostic::new(
                DiagnosticCode::Internal(InternalCode::InvariantViolation),
                format!("{error}"),
                Span::synthetic(),
            ));
            None
        }
    }
}

/// Resolve one source type against collected definitions and a generic scope.
///
/// Unknown names, wrong generic arity, malformed array lengths, and invalid
/// type syntax are returned as structured diagnostics. A caller that receives
/// `Err` must not use the partial type.
pub fn resolve_ast_type(
    types: &mut TypeInterner,
    definitions: &Definitions,
    scope: &GenericScope,
    ty: &ast::Type,
) -> Result<TypeId, Vec<Diagnostic>> {
    let mut resolver = TypeResolver {
        types,
        definitions,
        scope,
        diagnostics: Vec::new(),
    };
    let id = resolver.resolve(ty);
    if resolver.diagnostics.is_empty() {
        Ok(id)
    } else {
        Err(resolver.diagnostics)
    }
}

struct TypeResolver<'a> {
    types: &'a mut TypeInterner,
    definitions: &'a Definitions,
    scope: &'a GenericScope,
    diagnostics: Vec<Diagnostic>,
}

impl TypeResolver<'_> {
    fn resolve(&mut self, ty: &ast::Type) -> TypeId {
        match &ty.kind {
            ast::TypeKind::Primitive(primitive) => self.types.primitive(*primitive),
            ast::TypeKind::Path(path) => self.path(path),
            ast::TypeKind::GeneratorFrame {
                generator,
                arguments,
                ..
            } => {
                let Some(value) = self
                    .definitions
                    .value(generator)
                    .filter(|v| v.kind == ValueKind::Generator)
                else {
                    self.diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::UnknownName),
                        format!("unknown generator `{generator}`"),
                        ty.span,
                    ));
                    return self.types.void();
                };
                let body = self.definitions.body_id(value.def_id);
                let arguments = arguments.iter().map(|arg| self.resolve(arg)).collect();
                self.types.generator_frame(body, arguments)
            }
            ast::TypeKind::Tuple(elements) => {
                let elements = elements
                    .iter()
                    .map(|element| self.resolve(element))
                    .collect();
                self.types.tuple(elements)
            }
            ast::TypeKind::InlineArray {
                element,
                length,
                length_span,
            } => {
                let element = self.resolve(element);
                let Some(length) = length.value.and_then(|value| u64::try_from(value).ok()) else {
                    self.diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        "inline array length must be a nonnegative 64-bit literal",
                        *length_span,
                    ));
                    return self.types.void();
                };
                self.types.inline_array(element, length)
            }
            ast::TypeKind::Slice(element) => {
                let element = self.resolve(element);
                self.types.slice(element)
            }
            ast::TypeKind::Reference { mutable, target } => {
                let target = self.resolve(target);
                let mode = if *mutable {
                    RefMode::Exclusive
                } else {
                    RefMode::Shared
                };
                self.types.reference(mode, target)
            }
            ast::TypeKind::Function { params, result } => {
                let mut has_vacant = false;
                let parameters = params
                    .iter()
                    .map(|parameter| {
                        if parameter.vacant {
                            has_vacant = true;
                            if !matches!(
                                parameter.kind,
                                ast::TypeKind::Reference { mutable: true, .. }
                            ) {
                                self.diagnostics.push(Diagnostic::new(
                                    DiagnosticCode::Type(TypeCode::Mismatch),
                                    "vacant parameter must be a mutable reference",
                                    parameter.span,
                                )
                                .with_note(
                                    "`vacant` is contract metadata on `&mut T`, not a value qualifier",
                                ));
                            }
                        }
                        ParameterContract {
                            passing_type: self.resolve(parameter),
                            permits_vacancy_on_error: parameter.vacant,
                        }
                    })
                    .collect();
                let result = self.resolve(result);
                if has_vacant && !self.is_result_type(result) {
                    self.diagnostics.push(
                        Diagnostic::new(
                            DiagnosticCode::Type(TypeCode::Mismatch),
                            "vacant parameter requires a Result-returning callable",
                            ty.span,
                        )
                        .with_note("only a Result error edge can expose the permitted vacancy"),
                    );
                }
                self.types.intern_function_shape(parameters, result)
            }
            ast::TypeKind::Dyn(_) | ast::TypeKind::Invalid => {
                self.diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::UnknownName),
                    "invalid type syntax",
                    ty.span,
                ));
                self.types.void()
            }
        }
    }

    fn is_result_type(&self, ty: TypeId) -> bool {
        matches!(
            self.types.get(ty),
            Some(crate::types::TypeKind::Nominal { definition, .. })
                if self
                    .definitions
                    .prelude_type_ids()
                    .is_some_and(|ids| ids.result == *definition)
        )
    }

    fn path(&mut self, path: &ast::PathType) -> TypeId {
        if path.segments.len() != 1 {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::UnknownName),
                format!(
                    "unresolved type path `{}`",
                    path.segments
                        .iter()
                        .map(|segment| segment.name.as_str())
                        .collect::<Vec<_>>()
                        .join("::")
                ),
                path.span,
            ));
            return self.types.void();
        }
        let segment = &path.segments[0];
        if let Some(parameter) = self.scope.lookup(&segment.name) {
            if !segment.args.is_empty() {
                self.diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::ArityMismatch),
                    format!(
                        "generic parameter `{}` does not take type arguments",
                        segment.name
                    ),
                    segment.args_span.unwrap_or(segment.name_span),
                ));
            }
            return self.types.parameter(parameter);
        }

        let Some(symbol) = self.definitions.symbol_id(&segment.name) else {
            self.diagnostics
                .push(self.unknown_type(&segment.name, segment.name_span));
            return self.types.void();
        };
        let Some(definition_id) = self
            .definitions
            .type_names()
            .find_map(|(candidate, id)| (candidate == symbol).then_some(id))
        else {
            self.diagnostics
                .push(self.unknown_type(&segment.name, segment.name_span));
            return self.types.void();
        };
        let arguments = segment
            .args
            .iter()
            .map(|argument| self.resolve(argument))
            .collect::<Vec<_>>();
        let expected = self
            .definitions
            .generic_arity(definition_id)
            .unwrap_or_default();
        if arguments.len() != expected {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::ArityMismatch),
                format!(
                    "type `{}` expects {} generic argument(s), found {}",
                    segment.name,
                    expected,
                    arguments.len()
                ),
                segment.args_span.unwrap_or(segment.name_span),
            ));
        }
        self.types.intern_nominal(definition_id, arguments)
    }

    fn unknown_type(&self, name: &str, span: Span) -> Diagnostic {
        Diagnostic::new(
            DiagnosticCode::Type(TypeCode::UnknownName),
            format!("unknown type `{name}`"),
            span,
        )
    }
}

impl fmt::Display for BuiltinType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}
