//! Runtime program and aggregate layout tables.
//!
//! The concrete interpreter receives typed MIR plus explicit record, variant,
//! and Box layouts. Layouts are supplied by the caller; the interpreter does not
//! infer nominal field order or payload types.

use std::collections::BTreeMap;

use crate::ids::{BodyId, FieldId, GenericParamId, IntrinsicId, TypeDefId, TypeId, VariantId};
use crate::mir::FrameLayouts;
use crate::mir::{
    build_cleanup_sets, CleanupSet, CleanupSetTable, ConstantPool, SignatureTable, TypedBody,
};
use crate::types::interner::TypeInterner;
use crate::types::prelude::IntrinsicKind;
use crate::types::{TypeKind, TypeSubstitution};

use super::error::{RuntimeError, RuntimeErrorKind};
use super::value::AggregateShape;

/// One record field and its declared type template.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FieldLayout {
    /// The declared field identity.
    pub field: FieldId,
    /// The field type before substitution of the enclosing record parameters.
    pub ty: TypeId,
}

impl FieldLayout {
    /// Construct a field layout.
    pub const fn new(field: FieldId, ty: TypeId) -> Self {
        Self { field, ty }
    }
}

/// Prepared record layout: field order is the runtime component order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordLayout {
    /// The nominal definition.
    pub definition: TypeDefId,
    /// Fields in layout order.
    pub fields: Vec<FieldLayout>,
}

impl RecordLayout {
    /// Construct a record layout.
    pub fn new(definition: TypeDefId, fields: Vec<FieldLayout>) -> Self {
        Self { definition, fields }
    }

    /// Find a field position.
    pub fn field_index(&self, field: FieldId) -> Option<usize> {
        self.fields.iter().position(|entry| entry.field == field)
    }
}

/// Prepared variant payload layout.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VariantLayout {
    /// The variant identity.
    pub variant: VariantId,
    /// Payload type templates in declaration order.
    pub payload: Vec<TypeId>,
    /// The declaring enum, when the caller supplies nominal metadata.
    pub definition: Option<TypeDefId>,
}

impl VariantLayout {
    /// Construct a variant layout.
    pub fn new(variant: VariantId, payload: Vec<TypeId>) -> Self {
        Self {
            variant,
            payload,
            definition: None,
        }
    }

    /// Associate a payload layout with the enum that declares its tag.
    pub fn in_enum(mut self, definition: TypeDefId) -> Self {
        self.definition = Some(definition);
        self
    }
}

/// Explicit aggregate layout inputs for the concrete interpreter.
#[derive(Debug, Clone, Default)]
pub struct RuntimeLayouts {
    parameters: BTreeMap<TypeDefId, Vec<GenericParamId>>,
    records: BTreeMap<TypeDefId, RecordLayout>,
    variants: BTreeMap<VariantId, VariantLayout>,
    boxes: BTreeMap<TypeId, TypeId>,
    arrays: BTreeMap<TypeId, TypeId>,
}

impl RuntimeLayouts {
    /// Create empty layouts.
    pub fn new() -> Self {
        Self::default()
    }

    /// Register the nominal parameters used in field and variant payload declarations.
    pub fn set_parameters(&mut self, definition: TypeDefId, parameters: Vec<GenericParamId>) {
        self.parameters.insert(definition, parameters);
    }

    /// Bind the formal parameters of a nominal layout to its concrete arguments.
    pub fn bindings(
        &self,
        types: &TypeInterner,
        ty: TypeId,
    ) -> Result<TypeSubstitution, RuntimeError> {
        let Some(TypeKind::Nominal {
            definition,
            arguments,
        }) = types.get(ty)
        else {
            return Err(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                "expected a nominal aggregate type",
            ));
        };
        let parameters: &[GenericParamId] =
            self.parameters.get(definition).map_or(&[], Vec::as_slice);
        if parameters.len() != arguments.len() {
            return Err(RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                format!("wrong number of layout parameters for {definition}"),
            ));
        }
        Ok(TypeSubstitution::from_pairs(
            parameters.iter().copied().zip(arguments.iter().copied()),
        ))
    }

    /// Register a record layout.
    pub fn with_record(mut self, layout: RecordLayout) -> Self {
        self.add_record(layout);
        self
    }

    /// Register a variant payload layout.
    pub fn with_variant(mut self, layout: VariantLayout) -> Self {
        self.add_variant(layout);
        self
    }

    /// Register the payload type of a boxed handle type.
    pub fn with_box_payload(mut self, box_type: TypeId, payload: TypeId) -> Self {
        self.boxes.insert(box_type, payload);
        self
    }

    /// Add or replace a record layout.
    pub fn add_record(&mut self, layout: RecordLayout) {
        self.records.insert(layout.definition, layout);
    }

    /// Add or replace a variant layout.
    pub fn add_variant(&mut self, layout: VariantLayout) {
        self.variants.insert(layout.variant, layout);
    }

    /// Resolve a record layout.
    pub fn record(&self, definition: TypeDefId) -> Option<&RecordLayout> {
        self.records.get(&definition)
    }

    /// Resolve a variant layout.
    pub fn variant(&self, variant: VariantId) -> Option<&VariantLayout> {
        self.variants.get(&variant)
    }

    /// Instantiate the active fields of a tuple, record, or enum value.
    pub fn aggregate_shape(
        &self,
        types: &mut TypeInterner,
        ty: TypeId,
        tag: Option<VariantId>,
    ) -> Result<AggregateShape, RuntimeError> {
        let mismatch = || {
            RuntimeError::new(
                RuntimeErrorKind::InvalidLayout,
                "aggregate type and variant do not agree",
            )
        };
        let definition = match types.get(ty) {
            Some(TypeKind::Tuple(fields)) if tag.is_none() => {
                return Ok(AggregateShape::Tuple {
                    element_types: fields.clone(),
                });
            }
            Some(TypeKind::Nominal { definition, .. }) => *definition,
            _ => return Err(mismatch()),
        };
        let bindings = self.bindings(types, ty)?;
        if let Some(variant) = tag {
            let layout = self
                .variant(variant)
                .filter(|l| l.definition.is_none_or(|owner| owner == definition))
                .ok_or_else(mismatch)?;
            return Ok(AggregateShape::Variant {
                variant,
                payload_types: layout
                    .payload
                    .iter()
                    .map(|&t| types.substitute(t, &bindings))
                    .collect(),
            });
        }
        let layout = self.record(definition).ok_or_else(mismatch)?;
        Ok(AggregateShape::Record {
            definition,
            fields: layout
                .fields
                .iter()
                .map(|f| (f.field, types.substitute(f.ty, &bindings)))
                .collect(),
        })
    }

    /// Resolve a boxed payload type.
    pub fn box_payload(&self, box_type: TypeId) -> Option<TypeId> {
        self.boxes.get(&box_type).copied()
    }

    pub(crate) fn add_array(&mut self, ty: TypeId, element: TypeId) {
        self.arrays.insert(ty, element);
    }

    /// Resolve the element type of a registered growable array.
    pub fn array_element(&self, ty: TypeId) -> Option<TypeId> {
        self.arrays.get(&ty).copied()
    }

    /// Iterate records in definition order.
    pub fn records(&self) -> impl Iterator<Item = &RecordLayout> + '_ {
        self.records.values()
    }

    /// Iterate variants in variant order.
    pub fn variants(&self) -> impl Iterator<Item = &VariantLayout> + '_ {
        self.variants.values()
    }
}

/// Optional prelude `Option` identities needed to build generator resume results.
///
/// The concrete runtime does not infer `Some`/`None` identities from payload
/// shapes. A caller that wants generator resume to produce a real `Option`
/// supplies the exact variant identities here. Without this metadata the
/// runtime reports a structured `Unsupported` outcome.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OptionLayout {
    /// The `Option::Some` variant.
    pub some_variant: VariantId,
    /// The `Option::None` variant.
    pub none_variant: VariantId,
}

/// Optional prelude enum identities needed to build fallible intrinsic values.
///
/// The concrete runtime intentionally does not guess prelude variant identities
/// from payload shapes. A caller that wants `parse_i64` to produce a real
/// `Result` supplies the exact variant identities here. Without this metadata
/// the runtime reports a structured `Unsupported` outcome instead of inventing
/// a `ParseError` value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ParseI64Layout {
    /// The `Result::Ok` variant.
    pub ok_variant: VariantId,
    /// The `Result::Err` variant.
    pub err_variant: VariantId,
    /// The `ParseError::Invalid` variant.
    pub invalid_variant: VariantId,
}

/// Exact prelude `RowLayout` record identity and field identities.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RowLayoutLayout {
    /// The `RowLayout` type definition.
    pub definition: TypeDefId,
    /// The `first` field identity.
    pub first: FieldId,
    /// The `count` field identity.
    pub count: FieldId,
    /// The `step` field identity.
    pub step: FieldId,
}

/// Optional prelude enum identities for fallible row-layout conversion.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ResultLayout {
    /// The `Result::Ok` variant.
    pub ok_variant: VariantId,
    /// The `Result::Err` variant.
    pub err_variant: VariantId,
    /// The `LayoutError::SourceMismatch` variant.
    pub layout_source_mismatch: VariantId,
    /// The `LayoutError::LayoutMismatch` variant.
    pub layout_mismatch: VariantId,
    /// The `LayoutError::IncompleteCoverage` variant.
    pub layout_incomplete_coverage: VariantId,
}

/// Runtime-visible prelude metadata that is not recoverable from type layouts.
///
/// The exact nominal type, variant, field, and primitive identities are
/// supplied by [`crate::driver::runtime_prelude`]. The runtime never guesses a
/// prelude identity from a nominal arity, field position, or primitive scan.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct RuntimePrelude {
    /// `Result`/`ParseError` variant identities for `parse_i64`.
    pub parse_i64: Option<ParseI64Layout>,
    /// `Option` variant identities for generator resume results.
    pub option: Option<OptionLayout>,
    /// `Result`/`LayoutError` variant identities for row-layout conversion.
    pub result: Option<ResultLayout>,
    /// The exact `Option` type definition used by `OptionLayout`.
    pub option_definition: Option<TypeDefId>,
    /// The exact `Result` type definition used by `ResultLayout` and
    /// `ParseI64Layout`.
    pub result_definition: Option<TypeDefId>,
    /// The exact `RowLayout` record identity and field identities.
    pub row_layout: Option<RowLayoutLayout>,
    /// The exact interned `u8` type used for byte-string constants.
    pub u8_type: Option<TypeId>,
}

/// Everything the concrete machine needs from a typed program.
#[derive(Debug)]
pub struct RuntimeProgram {
    /// Declared signatures.
    pub signatures: SignatureTable,
    /// Interned constants.
    pub constants: ConstantPool,
    /// Interned types.
    pub types: TypeInterner,
    /// Explicit aggregate layouts.
    pub layouts: RuntimeLayouts,
    /// Prepared generator frame layouts keyed by generator body.
    pub frame_layouts: FrameLayouts,
    /// Explicit cleanup sets derived from scopes and frame states.
    pub cleanup_sets: CleanupSetTable,
    /// Bodies in identity order.
    pub bodies: BTreeMap<BodyId, TypedBody>,
    intrinsics: BTreeMap<IntrinsicId, IntrinsicKind>,
    foreign_bodies: std::collections::BTreeSet<BodyId>,
    destructors: BTreeMap<TypeDefId, BodyId>,
    variant_destructors: BTreeMap<VariantId, BodyId>,
    prelude: RuntimePrelude,
}

impl RuntimeProgram {
    /// Assemble a runtime program from owned tables and bodies.
    pub fn new(
        signatures: SignatureTable,
        constants: ConstantPool,
        types: TypeInterner,
        layouts: RuntimeLayouts,
        bodies: impl IntoIterator<Item = TypedBody>,
    ) -> Self {
        let bodies = bodies
            .into_iter()
            .map(|body| (body.id, body))
            .collect::<BTreeMap<_, _>>();
        let frame_layouts = FrameLayouts::new();
        let cleanup_sets = build_cleanup_sets(bodies.values(), &frame_layouts);
        Self {
            signatures,
            constants,
            types,
            layouts,
            frame_layouts,
            cleanup_sets,
            bodies,
            intrinsics: BTreeMap::new(),
            foreign_bodies: Default::default(),
            destructors: BTreeMap::new(),
            variant_destructors: BTreeMap::new(),
            prelude: RuntimePrelude::default(),
        }
    }

    /// Replace prepared generator frame layouts.
    pub fn with_frame_layouts(mut self, frame_layouts: FrameLayouts) -> Self {
        self.frame_layouts = frame_layouts;
        self.rebuild_cleanup_sets();
        self
    }

    pub(crate) fn with_foreign_bodies(mut self, bodies: impl Iterator<Item = BodyId>) -> Self {
        self.foreign_bodies.extend(bodies);
        self
    }

    /// A foreign body describes the binding contract. The host executes the implementation.
    pub fn is_foreign_body(&self, body: BodyId) -> bool {
        self.foreign_bodies.contains(&body)
    }

    pub(crate) fn register_destructor(
        &mut self,
        definition: TypeDefId,
        body: BodyId,
        variants: impl Iterator<Item = VariantId>,
    ) {
        self.destructors.insert(definition, body);
        self.variant_destructors.extend(variants.map(|v| (v, body)));
    }

    pub(super) fn has_destructors(&self) -> bool {
        !self.destructors.is_empty()
    }

    pub(super) fn destructor(&self, shape: &super::value::AggregateShape) -> Option<BodyId> {
        use super::value::AggregateShape::*;
        match shape {
            Record { definition, .. } => self.destructors.get(definition).copied(),
            Variant { variant, .. } => self.variant_destructors.get(variant).copied(),
            _ => None,
        }
    }

    /// Replace the explicit cleanup table.
    pub fn with_cleanup_sets(mut self, cleanup_sets: CleanupSetTable) -> Self {
        self.cleanup_sets = cleanup_sets;
        self
    }

    /// Set the explicit cleanup table in place.
    pub fn set_cleanup_sets(&mut self, cleanup_sets: CleanupSetTable) {
        self.cleanup_sets = cleanup_sets;
    }

    /// Resolve one explicit cleanup set.
    pub fn cleanup_set(&self, id: crate::ids::CleanupSetId) -> Option<&CleanupSet> {
        self.cleanup_sets.get(id)
    }

    /// The explicit cleanup table.
    pub fn cleanup_sets(&self) -> &CleanupSetTable {
        &self.cleanup_sets
    }

    fn rebuild_cleanup_sets(&mut self) {
        self.cleanup_sets = build_cleanup_sets(self.bodies.values(), &self.frame_layouts);
    }

    /// Resolve a generator frame layout by body identity.
    pub fn frame_layout(&self, body: BodyId) -> Option<&crate::mir::FrameLayout> {
        self.frame_layouts.get(&body)
    }

    /// Replace runtime prelude metadata.
    pub fn with_prelude(mut self, prelude: RuntimePrelude) -> Self {
        self.prelude = prelude;
        self
    }

    /// Set runtime prelude metadata in place.
    pub fn set_prelude(&mut self, prelude: RuntimePrelude) {
        self.prelude = prelude;
    }

    /// The runtime prelude metadata.
    pub const fn prelude(&self) -> RuntimePrelude {
        self.prelude
    }

    /// Replace the intrinsic registry.
    ///
    /// The map is keyed by [`IntrinsicId`] and is the only runtime dispatch
    /// source; an empty map means no intrinsic is explicitly registered.
    pub fn with_intrinsics(mut self, intrinsics: BTreeMap<IntrinsicId, IntrinsicKind>) -> Self {
        self.intrinsics = intrinsics;
        self
    }

    /// Replace the intrinsic registry in place.
    pub fn set_intrinsics(&mut self, intrinsics: BTreeMap<IntrinsicId, IntrinsicKind>) {
        self.intrinsics = intrinsics;
    }

    /// The deterministic intrinsic registry.
    pub fn intrinsics(&self) -> &BTreeMap<IntrinsicId, IntrinsicKind> {
        &self.intrinsics
    }

    /// Resolve one registered intrinsic kind by identity.
    pub fn intrinsic_kind(&self, id: IntrinsicId) -> Option<IntrinsicKind> {
        self.intrinsics.get(&id).copied()
    }

    /// Resolve the declared generic parameters in the order used by calls.
    pub fn body_bindings(
        &self,
        body_id: BodyId,
        arguments: &[TypeId],
    ) -> Result<TypeSubstitution, RuntimeError> {
        let signature = self
            .body(body_id)
            .and_then(|body| self.signatures.get(body.signature))
            .ok_or_else(|| {
                RuntimeError::new(
                    RuntimeErrorKind::UnknownBody,
                    format!("missing signature for body {body_id}"),
                )
            })?;
        if signature.generic_params.len() != arguments.len() {
            return Err(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                format!("wrong type argument count for body {body_id}"),
            ));
        }
        Ok(TypeSubstitution::from_pairs(
            signature
                .generic_params
                .iter()
                .copied()
                .zip(arguments.iter().copied()),
        ))
    }

    /// Resolve a body.
    pub fn body(&self, id: BodyId) -> Option<&TypedBody> {
        self.bodies.get(&id)
    }

    /// Iterate bodies in identity order.
    pub fn bodies(&self) -> impl Iterator<Item = (BodyId, &TypedBody)> + '_ {
        self.bodies.iter().map(|(id, body)| (*id, body))
    }

    /// Number of bodies.
    pub fn body_count(&self) -> usize {
        self.bodies.len()
    }
}
