//! Pattern lowering and match usefulness checks.
//!
//! Patterns become explicit tests, projections, binding actions, and discard
//! actions. A binding transfers the component it names (or borrows it for a
//! borrowed match); an ignored owned component is dropped. Refutable patterns
//! branch to the supplied failure block so a match can try its next arm.

use std::collections::{BTreeMap, BTreeSet};

use crate::diagnostic::{Diagnostic, DiagnosticCode, TypeCode};
use crate::frontend::ast::{self, PatternKind, PatternLiteral};
use crate::frontend::resolve::BindingId;
use crate::ids::{BlockId, FieldId, PlaceId, SourceRef, Span, TypeDefId, VariantId};
use crate::mir::body::{BindingMutability, CleanupReason, OperationKind, TerminatorKind};
use crate::mir::place::Projection;
use crate::mir::{BinaryOp, Operand};
use crate::types::FloatType;
use crate::types::{ExpectedSource, RefMode, TypeKind, TypeTerm};

use super::lower::{LoweringContext, PlaceRef, Value};

/// How a match operand is inspected.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PatternMode {
    /// Matching an owned value; bindings transfer components.
    ByValue,
    /// Matching through a reference; bindings borrow components.
    ByRef(RefMode),
}

/// Each tag enters its first applicable arm. A payload test can fail into
/// another arm with the same tag or a later wildcard.
pub(crate) struct MatchDispatch {
    pub targets: Vec<(VariantId, BlockId)>,
    pub failures: Vec<BlockId>,
}

pub(crate) fn match_dispatch(
    arms: &[ast::MatchArm],
    blocks: &[BlockId],
    no_match: BlockId,
    definitions: &crate::types::Definitions,
) -> Option<MatchDispatch> {
    let mut enum_id = None;
    let mut next_by_tag = BTreeMap::new();
    let mut default = no_match;
    let mut failures = vec![no_match; arms.len()];
    for (index, arm) in arms.iter().enumerate().rev() {
        if is_wildcard_pattern(&arm.pattern) {
            next_by_tag.clear();
            default = blocks[index];
            continue;
        }
        let PatternKind::Variant { path, .. } = &arm.pattern.kind else {
            return None;
        };
        let [ty, name] = path.segments.as_slice() else {
            return None;
        };
        let id = definitions.type_def_id(&ty.name)?;
        if enum_id.replace(id).is_some_and(|previous| previous != id) {
            return None;
        }
        let variant = definitions.variant_by_name(id, &name.name)?;
        failures[index] = next_by_tag
            .insert(variant.id, blocks[index])
            .unwrap_or(default);
    }
    let variants = definitions.type_def(enum_id?)?.variants()?;
    let targets = variants
        .iter()
        .map(|v| (v.id, next_by_tag.get(&v.id).copied().unwrap_or(default)))
        .collect();
    Some(MatchDispatch { targets, failures })
}

/// A binding transfer or discard deferred until all refutable tests pass.
enum PatternAction {
    Move {
        span: Span,
        source: PlaceId,
        destination: PlaceId,
    },
    Borrow {
        span: Span,
        source: PlaceId,
        mode: RefMode,
        destination: PlaceId,
    },
    Drop {
        span: Span,
        target: PlaceId,
        reason: CleanupReason,
    },
}

/// True when a pattern cannot fail for values of its scrutinee type.
pub(crate) fn is_irrefutable(
    pattern: &ast::Pattern,
    definitions: &crate::types::Definitions,
) -> bool {
    let irrefutable = |child: &ast::Pattern| is_irrefutable(child, definitions);
    match &pattern.kind {
        PatternKind::Wildcard | PatternKind::Binding { .. } => true,
        PatternKind::Tuple(elements) => elements.iter().all(irrefutable),
        PatternKind::Struct { fields, .. } => {
            fields.iter().all(|field| irrefutable(&field.pattern))
        }
        PatternKind::Variant { path, payload } => {
            let [type_name, variant_name] = path.segments.as_slice() else {
                return false;
            };
            let variants = definitions
                .type_def_id(&type_name.name)
                .and_then(|id| definitions.type_def(id))
                .and_then(|definition| definition.variants());
            matches!(variants, Some([only]) if definitions.symbol_name(only.name) == Some(variant_name.name.as_str()))
                && payload.iter().flatten().all(irrefutable)
        }
        PatternKind::Literal(_) | PatternKind::Invalid => false,
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Ctor {
    Bool(bool),
    Variant(TypeDefId, VariantId, usize),
    Struct(TypeDefId, usize),
    Tuple(usize),
    Int(String),
    Float(String),
    String(Vec<u8>),
}

fn is_wildcard_pattern(pattern: &ast::Pattern) -> bool {
    matches!(
        pattern.kind,
        PatternKind::Wildcard | PatternKind::Binding { .. }
    )
}

/// Canonical value key for an integer literal pattern.
///
/// Two spellings of the same value (`0xff` and `255`) must be recognized as
/// the same constructor so a later arm is correctly reported unreachable.
fn canonical_int_pattern(negative: bool, literal: &crate::frontend::token::IntLiteral) -> String {
    match literal.value {
        Some(0) => "0".to_owned(),
        Some(value) if negative => format!("-{value}"),
        Some(value) => value.to_string(),
        None if negative => format!("-{}", literal.spelling),
        None => literal.spelling.clone(),
    }
}

/// Canonical value key for a floating literal pattern.
fn canonical_float_pattern(
    negative: bool,
    literal: &crate::frontend::token::FloatLiteral,
    precision: FloatType,
) -> String {
    match literal.value {
        Some(value) => {
            let value = if negative { -value } else { value };
            let value = match precision {
                FloatType::F32 => f64::from(value as f32),
                FloatType::F64 => value,
            };
            // `0.0` and `-0.0` compare equal, so a later arm spelling the
            // other zero is unreachable just like a repeated `1.0`.
            if value == 0.0 {
                "0".to_owned()
            } else {
                format!("{:016x}", value.to_bits())
            }
        }
        None if negative => format!("-{}", literal.spelling),
        None => literal.spelling.clone(),
    }
}

/// A match whose scrutinee type was not yet concrete during lowering.
///
/// Exhaustiveness is re-evaluated after inference solves the body. Keeping the
/// pattern tree here avoids inferring coverage from a shallow constructor
/// sketch: payload patterns participate in the full usefulness matrix once the
/// scrutinee type is known.
#[derive(Debug, Clone)]
pub(crate) struct DeferredMatch {
    pub(crate) arms: Vec<ast::MatchArm>,
    pub(crate) span: Span,
    pub(crate) scrutinee: TypeTerm,
}

impl<'a, 'd> LoweringContext<'a, 'd> {
    // ------------------------------------------------------------------
    // Match validation
    // ------------------------------------------------------------------

    /// Validate exhaustiveness, usefulness/unreachability, and literal-pattern
    /// typing. Returns true when the match is proved exhaustive.
    ///
    /// A scrutinee whose type is not yet concrete is not given a shallow
    /// placeholder. The match is deferred and re-checked after inference
    /// solves, so a constructor payload such as `Some(5)` cannot be mistaken
    /// for whole-variant coverage.
    pub(crate) fn validate_match_patterns(
        &mut self,
        arms: &[ast::MatchArm],
        span: Span,
        scrutinee: &TypeTerm,
    ) -> bool {
        let scrutinee_ty = self
            .term_type_id(scrutinee)
            .or_else(|| self.solved_type_id(scrutinee))
            .filter(|ty| self.is_matchable_scrutinee(*ty));
        if let Some(ty) = scrutinee_ty {
            return self.validate_match_patterns_concrete(arms, span, ty);
        }
        self.deferred_matches.push(DeferredMatch {
            arms: arms.to_vec(),
            span,
            scrutinee: scrutinee.clone(),
        });
        true
    }

    /// Check a binding pattern against its initializer or iteration item.
    pub(crate) fn validate_binding_pattern_type(
        &mut self,
        pattern: &ast::Pattern,
        term: &TypeTerm,
    ) -> bool {
        let ty = self
            .term_type_id(term)
            .or_else(|| self.solved_type_id(term));
        match ty {
            Some(ty) => self.validate_pattern_type(pattern, ty),
            None => false,
        }
    }

    /// Re-check every match deferred during lowering against a solved snapshot.
    pub(crate) fn finish_deferred_matches(&mut self) {
        if self.deferred_matches.is_empty() {
            return;
        }
        let deferred = std::mem::take(&mut self.deferred_matches);
        let Some(snapshot) = self.inference.solved_snapshot(self.types) else {
            return;
        };
        for deferred in deferred {
            let ty = snapshot
                .materialize(&deferred.scrutinee, self.types)
                .ok()
                .filter(|ty| self.is_matchable_scrutinee(*ty));
            match ty {
                Some(ty) => {
                    self.validate_match_patterns_concrete(&deferred.arms, deferred.span, ty);
                }
                None => {
                    self.validate_match_patterns_unresolved(&deferred.arms, deferred.span);
                }
            }
        }
    }

    fn validate_match_patterns_concrete(
        &mut self,
        arms: &[ast::MatchArm],
        span: Span,
        ty: crate::ids::TypeId,
    ) -> bool {
        let mut had_type_error = false;
        for arm in arms {
            if self.validate_pattern_type(&arm.pattern, ty) {
                had_type_error = true;
            }
        }
        if had_type_error {
            return false;
        }

        // Patterns with different heads cover disjoint values. Keep the
        // specialized payload rows together so checking a new constructor
        // never scans the arms of unrelated constructors.
        let mut rows = BTreeMap::<Ctor, Vec<Vec<Option<&ast::Pattern>>>>::new();
        let mut catch_all = false;
        for arm in arms {
            let useful = if catch_all {
                false
            } else if is_wildcard_pattern(&arm.pattern) {
                catch_all = true;
                self.some_constructor_uncovered(&rows, ty)
            } else if let Some(head) = self.pattern_ctor(&arm.pattern, ty) {
                let components = self.subpatterns(&arm.pattern, ty, &head);
                let payload_types = self.constructor_types(ty, &head);
                let prior = rows.entry(head).or_default();
                let useful = self.pattern_useful(prior, &components, &payload_types);
                prior.push(components);
                useful
            } else {
                true
            };
            if !useful {
                self.unreachable_arm(arm.pattern.span);
            }
        }
        let exhaustive = catch_all || !self.some_constructor_uncovered(&rows, ty);
        if !exhaustive {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                "non-exhaustive match: add the missing constructors or a wildcard arm",
                span,
            ));
        }
        exhaustive
    }

    fn some_constructor_uncovered(
        &mut self,
        rows: &BTreeMap<Ctor, Vec<Vec<Option<&ast::Pattern>>>>,
        ty: crate::ids::TypeId,
    ) -> bool {
        let Some(constructors) = self.all_constructors(ty) else {
            return true;
        };
        constructors.iter().any(|ctor| {
            let payload = self.constructor_types(ty, ctor);
            let matrix = rows.get(ctor).map(Vec::as_slice).unwrap_or_default();
            self.pattern_useful(matrix, &vec![None; payload.len()], &payload)
        })
    }

    /// Conservative coverage for a scrutinee that inference never solved.
    ///
    /// Top-level constructor coverage alone is only sound when every payload is
    /// irrefutable (`_`, a binding, or an irrefutable aggregate of those).
    /// A refutable payload such as `Some(5)` does not cover `Some(other)` and
    /// therefore cannot make the match exhaustive.
    fn validate_match_patterns_unresolved(&mut self, arms: &[ast::MatchArm], span: Span) -> bool {
        for arm in arms {
            if self.reject_unsupported_literal_pattern(&arm.pattern) {
                return false;
            }
        }

        let mut catch_all = false;
        let mut seen: BTreeSet<PatternKey> = BTreeSet::new();
        let mut variant_heads: BTreeMap<TypeDefId, BTreeSet<VariantId>> = BTreeMap::new();
        let mut bool_heads: BTreeSet<bool> = BTreeSet::new();
        let mut saw_other = false;
        let mut refutable_payload = false;
        for arm in arms {
            if catch_all {
                self.unreachable_arm(arm.pattern.span);
                continue;
            }
            if is_irrefutable(&arm.pattern, self.definitions) {
                catch_all = true;
                continue;
            }
            if let Some(key) = self.pattern_key(&arm.pattern) {
                if !seen.insert(key) {
                    self.unreachable_arm(arm.pattern.span);
                }
            }
            match &arm.pattern.kind {
                PatternKind::Variant { path, payload } => {
                    if payload.as_deref().is_some_and(|patterns| {
                        !patterns.iter().all(|p| is_irrefutable(p, self.definitions))
                    }) {
                        refutable_payload = true;
                    }
                    let [type_segment, variant_segment] = path.segments.as_slice() else {
                        saw_other = true;
                        continue;
                    };
                    let Some(definition) = self.definitions.type_def_id(&type_segment.name) else {
                        saw_other = true;
                        continue;
                    };
                    let Some(variant) = self
                        .definitions
                        .variant_by_name(definition, &variant_segment.name)
                    else {
                        saw_other = true;
                        continue;
                    };
                    variant_heads
                        .entry(definition)
                        .or_default()
                        .insert(variant.id);
                }
                PatternKind::Literal(PatternLiteral::Bool(value)) => {
                    bool_heads.insert(*value);
                }
                _ => saw_other = true,
            }
        }
        if catch_all {
            return true;
        }
        if refutable_payload {
            saw_other = true;
        }
        if !saw_other && !variant_heads.is_empty() && bool_heads.is_empty() {
            let mut exhaustive = true;
            for (definition, covered) in &variant_heads {
                let complete = self
                    .definitions
                    .type_def(*definition)
                    .and_then(|definition| definition.variants())
                    .is_some_and(|variants| {
                        variants.iter().all(|variant| covered.contains(&variant.id))
                    });
                if !complete {
                    exhaustive = false;
                    break;
                }
            }
            if exhaustive {
                return true;
            }
        }
        if !saw_other && variant_heads.is_empty() && bool_heads.len() == 2 {
            return true;
        }
        if arms.is_empty() {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                "non-exhaustive match: no arms",
                span,
            ));
        } else {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                "non-exhaustive match: add the missing constructors or a wildcard arm",
                span,
            ));
        }
        false
    }

    /// Returns true when a type-checking diagnostic was emitted.
    fn validate_pattern_type(&mut self, pattern: &ast::Pattern, ty: crate::ids::TypeId) -> bool {
        match &pattern.kind {
            PatternKind::Wildcard | PatternKind::Binding { .. } | PatternKind::Invalid => false,
            PatternKind::Literal(literal) => {
                self.validate_literal_pattern_type(literal, ty, pattern.span)
            }
            PatternKind::Tuple(elements)
                if elements.is_empty() && matches!(self.types.get(ty), Some(TypeKind::Void)) =>
            {
                false
            }
            PatternKind::Tuple(elements) => match self.types.get(ty) {
                Some(TypeKind::Tuple(types)) if types.len() == elements.len() => {
                    let component_types = types.clone();
                    let mut error = false;
                    for (element, component) in elements.iter().zip(component_types) {
                        error |= self.validate_pattern_type(element, component);
                    }
                    error
                }
                _ => {
                    self.diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        "tuple pattern does not match the scrutinee type",
                        pattern.span,
                    ));
                    true
                }
            },
            PatternKind::Struct { path, fields } => {
                self.validate_struct_pattern_type(path, fields, ty, pattern.span)
            }
            PatternKind::Variant { path, payload } => {
                self.validate_variant_pattern_type(path, payload.as_deref(), ty, pattern.span)
            }
        }
    }

    fn validate_literal_pattern_type(
        &mut self,
        literal: &PatternLiteral,
        ty: crate::ids::TypeId,
        span: Span,
    ) -> bool {
        match literal {
            PatternLiteral::Bool(_) => {
                if matches!(self.types.get(ty), Some(TypeKind::Bool)) {
                    false
                } else {
                    self.diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        "Boolean literal pattern requires a `bool` scrutinee",
                        span,
                    ));
                    true
                }
            }
            PatternLiteral::Int { .. } => {
                if matches!(self.types.get(ty), Some(TypeKind::Integer(_))) {
                    false
                } else {
                    self.diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        "integer literal pattern requires an integer scrutinee",
                        span,
                    ));
                    true
                }
            }
            PatternLiteral::Float { .. } => {
                if matches!(self.types.get(ty), Some(TypeKind::Float(_))) {
                    false
                } else {
                    self.diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        "floating literal pattern requires a floating scrutinee",
                        span,
                    ));
                    true
                }
            }
            PatternLiteral::String(_) => {
                self.diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    "string and byte literal patterns are not supported",
                    span,
                ));
                true
            }
        }
    }

    fn reject_unsupported_literal_pattern(&mut self, pattern: &ast::Pattern) -> bool {
        match &pattern.kind {
            PatternKind::Literal(PatternLiteral::String(_)) => {
                self.diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    "string and byte literal patterns are not supported",
                    pattern.span,
                ));
                true
            }
            PatternKind::Tuple(elements) => elements.iter().fold(false, |error, element| {
                error | self.reject_unsupported_literal_pattern(element)
            }),
            PatternKind::Variant { payload, .. } => payload.as_deref().is_some_and(|payload| {
                payload.iter().fold(false, |error, element| {
                    error | self.reject_unsupported_literal_pattern(element)
                })
            }),
            PatternKind::Struct { fields, .. } => fields.iter().fold(false, |error, field| {
                error | self.reject_unsupported_literal_pattern(&field.pattern)
            }),
            _ => false,
        }
    }

    fn validate_struct_pattern_type(
        &mut self,
        path: &ast::PathExpr,
        fields: &[ast::PatternField],
        ty: crate::ids::TypeId,
        span: Span,
    ) -> bool {
        let [segment] = path.segments.as_slice() else {
            return false;
        };
        let Some(definition_id) = self.definitions.type_def_id(&segment.name) else {
            return false;
        };
        let Some((nominal_definition, arguments)) = self.nominal_parts(ty) else {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                "record pattern does not match the scrutinee type",
                span,
            ));
            return true;
        };
        if nominal_definition != definition_id {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                "record pattern type does not match the scrutinee type",
                span,
            ));
            return true;
        }
        let Some(definition) = self.definitions.type_def(definition_id).cloned() else {
            return false;
        };
        let Some(declared) = definition.fields() else {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                format!(
                    "record pattern type `{}` is not a record",
                    type_segment_or(path)
                ),
                span,
            ));
            return true;
        };
        let declared = declared.to_vec();
        let substitution = substitution_for(&definition, &arguments);
        let mut error = false;
        let mut seen: BTreeMap<FieldId, Span> = BTreeMap::new();
        for field in fields {
            let Some(symbol) = self.definitions.symbol_id(&field.name) else {
                self.diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::UnknownName),
                    format!("unknown field `{}` in record pattern", field.name),
                    field.name_span,
                ));
                error = true;
                continue;
            };
            let Some(declared_field) = declared.iter().find(|candidate| candidate.name == symbol)
            else {
                self.diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::UnknownName),
                    format!(
                        "unknown field `{}` in `{}` pattern",
                        field.name,
                        type_segment_or(path)
                    ),
                    field.name_span,
                ));
                error = true;
                continue;
            };
            if let Some(previous) = seen.insert(declared_field.id, field.name_span) {
                self.diagnostics.push(
                    Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        format!("duplicate field `{}` in record pattern", field.name),
                        field.name_span,
                    )
                    .with_related(previous, "first use of this field is here"),
                );
                error = true;
                continue;
            }
            let component = self.types.substitute(declared_field.ty, &substitution);
            error |= self.validate_pattern_type(&field.pattern, component);
        }
        for declared_field in &declared {
            if !seen.contains_key(&declared_field.id) {
                let name = self
                    .definitions
                    .symbol_name(declared_field.name)
                    .unwrap_or("<field>")
                    .to_owned();
                self.diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    format!(
                        "missing field `{name}` in `{}` pattern",
                        type_segment_or(path)
                    ),
                    span,
                ));
                error = true;
            }
        }
        error
    }

    fn validate_variant_pattern_type(
        &mut self,
        path: &ast::PathExpr,
        payload: Option<&[ast::Pattern]>,
        ty: crate::ids::TypeId,
        span: Span,
    ) -> bool {
        let [type_segment, variant_segment] = path.segments.as_slice() else {
            return false;
        };
        let Some(definition_id) = self.definitions.type_def_id(&type_segment.name) else {
            return false;
        };
        let Some((nominal_definition, arguments)) = self.nominal_parts(ty) else {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                "variant pattern does not match the scrutinee type",
                span,
            ));
            return true;
        };
        if nominal_definition != definition_id {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                "variant pattern type does not match the scrutinee type",
                span,
            ));
            return true;
        }
        let Some(definition) = self.definitions.type_def(definition_id) else {
            return false;
        };
        if definition.variants().is_none() {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                format!(
                    "variant pattern type `{}` is not an enum",
                    type_segment.name
                ),
                type_segment.name_span,
            ));
            return true;
        }
        let Some(variant) = self
            .definitions
            .variant_by_name(definition_id, &variant_segment.name)
        else {
            return false;
        };
        let substitution = substitution_for(definition, &arguments);
        let payload_types: Vec<crate::ids::TypeId> = variant
            .payload
            .iter()
            .map(|payload_ty| self.types.substitute(*payload_ty, &substitution))
            .collect();
        let Some(patterns) = payload else {
            if payload_types.is_empty() {
                return false;
            }
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::ArityMismatch),
                "variant pattern is missing its payload patterns",
                span,
            ));
            return true;
        };
        if patterns.len() != payload_types.len() {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::ArityMismatch),
                format!(
                    "variant pattern expects {} payload pattern(s), found {}",
                    payload_types.len(),
                    patterns.len()
                ),
                span,
            ));
            return true;
        }
        let mut error = false;
        for (pattern, payload_ty) in patterns.iter().zip(payload_types) {
            // A genuinely void payload has no constructor space to validate.
            if matches!(self.types.get(payload_ty), Some(TypeKind::Void)) {
                continue;
            }
            error |= self.validate_pattern_type(pattern, payload_ty);
        }
        error
    }

    fn is_matchable_scrutinee(&self, ty: crate::ids::TypeId) -> bool {
        matches!(
            self.types.get(ty),
            Some(
                TypeKind::Bool
                    | TypeKind::Integer(_)
                    | TypeKind::Float(_)
                    | TypeKind::Tuple(_)
                    | TypeKind::InlineArray { .. }
                    | TypeKind::Slice { .. }
                    | TypeKind::Reference { .. }
                    | TypeKind::Nominal { .. }
            )
        )
    }

    fn nominal_parts(
        &self,
        ty: crate::ids::TypeId,
    ) -> Option<(TypeDefId, Vec<crate::ids::TypeId>)> {
        match self.types.get(ty)? {
            TypeKind::Nominal {
                definition,
                arguments,
            } => Some((*definition, arguments.clone())),
            _ => None,
        }
    }

    // ------------------------------------------------------------------
    // Usefulness (Maranget-style matrix algorithm)
    // ------------------------------------------------------------------

    fn pattern_useful<'p>(
        &mut self,
        matrix: &[Vec<Option<&'p ast::Pattern>>],
        vector: &[Option<&'p ast::Pattern>],
        types: &[crate::ids::TypeId],
    ) -> bool {
        if vector.is_empty() {
            return matrix.is_empty();
        }
        let ty = types[0];
        let first = vector[0];
        match first.filter(|pattern| !is_wildcard_pattern(pattern)) {
            None => {
                let constructors = self.all_constructors(ty);
                if constructors.as_ref().is_some_and(Vec::is_empty) {
                    return false;
                }
                if matrix
                    .iter()
                    .all(|row| row[0].is_none_or(is_wildcard_pattern))
                {
                    return self.pattern_useful(
                        &self.default_matrix(matrix),
                        &vector[1..],
                        &types[1..],
                    );
                }
                if let Some(constructors) = constructors {
                    for constructor in constructors {
                        let specialized_matrix = self.specialize_matrix(matrix, ty, &constructor);
                        let specialized_vector = self.specialize_vector(vector, ty, &constructor);
                        let mut specialized_types = self.constructor_types(ty, &constructor);
                        specialized_types.extend_from_slice(&types[1..]);
                        if self.pattern_useful(
                            &specialized_matrix,
                            &specialized_vector,
                            &specialized_types,
                        ) {
                            return true;
                        }
                    }
                    false
                } else {
                    let default = self.default_matrix(matrix);
                    self.pattern_useful(&default, &vector[1..], &types[1..])
                }
            }
            Some(pattern) => {
                let Some(constructor) = self.pattern_ctor(pattern, ty) else {
                    return true;
                };
                let specialized_matrix = self.specialize_matrix(matrix, ty, &constructor);
                let specialized_vector = self.specialize_vector(vector, ty, &constructor);
                let mut specialized_types = self.constructor_types(ty, &constructor);
                specialized_types.extend_from_slice(&types[1..]);
                self.pattern_useful(&specialized_matrix, &specialized_vector, &specialized_types)
            }
        }
    }

    fn all_constructors(&self, ty: crate::ids::TypeId) -> Option<Vec<Ctor>> {
        match self.types.get(ty)? {
            TypeKind::Bool => Some(vec![Ctor::Bool(true), Ctor::Bool(false)]),
            TypeKind::Void => Some(vec![Ctor::Tuple(0)]),
            TypeKind::Tuple(elements) => Some(vec![Ctor::Tuple(elements.len())]),
            TypeKind::Nominal { definition, .. } => {
                let definition_id = *definition;
                let definition = self.definitions.type_def(definition_id)?;
                if let Some(variants) = definition.variants() {
                    return Some(
                        variants
                            .iter()
                            .map(|variant| {
                                Ctor::Variant(definition_id, variant.id, variant.payload.len())
                            })
                            .collect(),
                    );
                }
                let fields = definition.fields()?;
                Some(vec![Ctor::Struct(definition_id, fields.len())])
            }
            _ => None,
        }
    }

    fn pattern_ctor(&self, pattern: &ast::Pattern, ty: crate::ids::TypeId) -> Option<Ctor> {
        // A placeholder `void` stands for an unresolved generic payload. Its
        // constructor space is unknown, so any pattern in this column covers
        // the whole column for usefulness/exhaustiveness purposes.
        if matches!(self.types.get(ty), Some(TypeKind::Void)) {
            return Some(Ctor::Tuple(0));
        }
        match &pattern.kind {
            PatternKind::Wildcard | PatternKind::Binding { .. } => None,
            PatternKind::Literal(PatternLiteral::Bool(value)) => {
                if matches!(self.types.get(ty), Some(TypeKind::Bool)) {
                    Some(Ctor::Bool(*value))
                } else {
                    None
                }
            }
            PatternKind::Literal(PatternLiteral::Int { negative, literal }) => {
                Some(Ctor::Int(canonical_int_pattern(*negative, literal)))
            }
            PatternKind::Literal(PatternLiteral::Float { negative, literal }) => {
                let TypeKind::Float(precision) = self.types.get(ty)? else {
                    return None;
                };
                Some(Ctor::Float(canonical_float_pattern(
                    *negative, literal, *precision,
                )))
            }
            PatternKind::Literal(PatternLiteral::String(literal)) => {
                Some(Ctor::String(literal.value.clone()))
            }
            PatternKind::Tuple(elements) => {
                if elements.is_empty() && matches!(self.types.get(ty), Some(TypeKind::Void)) {
                    Some(Ctor::Tuple(0))
                } else {
                    Some(Ctor::Tuple(elements.len()))
                }
            }
            PatternKind::Struct { path, fields } => {
                let [segment] = path.segments.as_slice() else {
                    return None;
                };
                let definition = self.definitions.type_def_id(&segment.name)?;
                // Constructor arity is the declared record arity, not the
                // number of fields that happened to be written in the pattern.
                let arity = self
                    .definitions
                    .type_def(definition)
                    .and_then(|definition| definition.fields())
                    .map(|declared| declared.len())
                    .unwrap_or(fields.len());
                Some(Ctor::Struct(definition, arity))
            }
            PatternKind::Variant { path, payload } => {
                let [type_segment, variant_segment] = path.segments.as_slice() else {
                    return None;
                };
                let definition = self.definitions.type_def_id(&type_segment.name)?;
                if let Some((nominal, _)) = self.nominal_parts(ty) {
                    if nominal != definition {
                        return None;
                    }
                }
                let variant = self
                    .definitions
                    .variant_by_name(definition, &variant_segment.name)?;
                let arity = variant.payload.len();
                let _ = payload;
                Some(Ctor::Variant(definition, variant.id, arity))
            }
            PatternKind::Invalid => None,
        }
    }

    fn specialize_matrix<'p>(
        &self,
        matrix: &[Vec<Option<&'p ast::Pattern>>],
        ty: crate::ids::TypeId,
        constructor: &Ctor,
    ) -> Vec<Vec<Option<&'p ast::Pattern>>> {
        let arity = self.constructor_arity(constructor);
        let mut result = Vec::new();
        for row in matrix {
            let first = row[0];
            match first.filter(|pattern| !is_wildcard_pattern(pattern)) {
                None => {
                    let mut specialized = vec![None; arity];
                    specialized.extend_from_slice(&row[1..]);
                    result.push(specialized);
                }
                Some(pattern) => {
                    if let Some(head) = self.pattern_ctor(pattern, ty) {
                        if head == *constructor {
                            let mut specialized = self.subpatterns(pattern, ty, constructor);
                            specialized.extend_from_slice(&row[1..]);
                            result.push(specialized);
                        }
                    }
                }
            }
        }
        result
    }

    fn specialize_vector<'p>(
        &self,
        vector: &[Option<&'p ast::Pattern>],
        ty: crate::ids::TypeId,
        constructor: &Ctor,
    ) -> Vec<Option<&'p ast::Pattern>> {
        let arity = self.constructor_arity(constructor);
        let first = vector[0];
        let mut result = match first.filter(|pattern| !is_wildcard_pattern(pattern)) {
            None => vec![None; arity],
            Some(pattern) => self.subpatterns(pattern, ty, constructor),
        };
        result.extend_from_slice(&vector[1..]);
        result
    }

    fn default_matrix<'p>(
        &self,
        matrix: &[Vec<Option<&'p ast::Pattern>>],
    ) -> Vec<Vec<Option<&'p ast::Pattern>>> {
        matrix
            .iter()
            .filter(|row| row[0].map(is_wildcard_pattern).unwrap_or(true))
            .map(|row| row[1..].to_vec())
            .collect()
    }

    fn constructor_arity(&self, constructor: &Ctor) -> usize {
        match constructor {
            Ctor::Variant(_, _, arity) | Ctor::Struct(_, arity) | Ctor::Tuple(arity) => *arity,
            Ctor::Bool(_) | Ctor::Int(_) | Ctor::Float(_) | Ctor::String(_) => 0,
        }
    }

    fn subpatterns<'p>(
        &self,
        pattern: &'p ast::Pattern,
        ty: crate::ids::TypeId,
        constructor: &Ctor,
    ) -> Vec<Option<&'p ast::Pattern>> {
        let arity = self.constructor_arity(constructor);
        let subpatterns = match &pattern.kind {
            PatternKind::Tuple(elements) => elements.iter().map(Some).collect::<Vec<_>>(),
            PatternKind::Variant {
                payload: Some(patterns),
                ..
            } => patterns.iter().map(Some).collect::<Vec<_>>(),
            PatternKind::Variant { payload: None, .. } => vec![None; arity],
            PatternKind::Struct { fields, .. } => {
                let Some((definition_id, _)) = self.nominal_parts(ty) else {
                    return vec![None; arity];
                };
                let Some(definition) = self.definitions.type_def(definition_id).cloned() else {
                    return vec![None; arity];
                };
                let Some(declared) = definition.fields() else {
                    return vec![None; arity];
                };
                let declared = declared.to_vec();
                let mut ordered: Vec<Option<&ast::Pattern>> = vec![None; declared.len()];
                for (index, declared_field) in declared.iter().enumerate() {
                    if let Some(field) = fields.iter().find(|field| {
                        self.definitions.symbol_id(&field.name) == Some(declared_field.name)
                    }) {
                        ordered[index] = Some(&field.pattern);
                    }
                }
                ordered
            }
            _ => vec![None; arity],
        };
        // A placeholder `void` column has arity zero even when the source
        // pattern still carries payload subpatterns. Keep the specialization
        // vector and its constructor type list in lockstep so usefulness
        // recursion never indexes past the available types.
        if subpatterns.len() == arity {
            subpatterns
        } else {
            vec![None; arity]
        }
    }

    fn constructor_types(
        &mut self,
        ty: crate::ids::TypeId,
        constructor: &Ctor,
    ) -> Vec<crate::ids::TypeId> {
        match constructor {
            Ctor::Bool(_) | Ctor::Int(_) | Ctor::Float(_) | Ctor::String(_) => Vec::new(),
            Ctor::Tuple(_) => match self.types.get(ty).cloned() {
                Some(TypeKind::Tuple(elements)) => elements,
                _ => Vec::new(),
            },
            Ctor::Struct(definition_id, arity) => {
                let Some((_, arguments)) = self.nominal_parts(ty) else {
                    return vec![ty; *arity];
                };
                let Some(definition) = self.definitions.type_def(*definition_id).cloned() else {
                    return Vec::new();
                };
                let Some(fields) = definition.fields() else {
                    return Vec::new();
                };
                let fields = fields.to_vec();
                let substitution = substitution_for(&definition, &arguments);
                fields
                    .iter()
                    .map(|field| self.types.substitute(field.ty, &substitution))
                    .collect()
            }
            Ctor::Variant(_, _, 0) => Vec::new(),
            Ctor::Variant(_, variant_id, _) => {
                let Some((definition_id, arguments)) = self.nominal_parts(ty) else {
                    return Vec::new();
                };
                let Some(definition) = self.definitions.type_def(definition_id) else {
                    return Vec::new();
                };
                let Some(variant) = definition.variant(*variant_id) else {
                    return Vec::new();
                };
                let substitution = substitution_for(definition, &arguments);
                variant
                    .payload
                    .iter()
                    .map(|payload_ty| self.types.substitute(*payload_ty, &substitution))
                    .collect()
            }
        }
    }
}

fn type_segment_or(path: &ast::PathExpr) -> String {
    path.segments
        .first()
        .map(|segment| segment.name.clone())
        .unwrap_or_else(|| "<pattern>".to_owned())
}

fn substitution_for(
    definition: &crate::types::definitions::TypeDef,
    arguments: &[crate::ids::TypeId],
) -> crate::types::TypeSubstitution {
    let pairs = definition
        .generics
        .iter()
        .zip(arguments.iter())
        .map(|(generic, argument)| (generic.id, *argument));
    crate::types::TypeSubstitution::from_pairs(pairs)
}

impl<'a, 'd> LoweringContext<'a, 'd> {
    fn unreachable_arm(&mut self, span: Span) {
        self.diagnostics.push(Diagnostic::new(
            DiagnosticCode::Type(TypeCode::Mismatch),
            "unreachable match arm",
            span,
        ));
    }

    fn pattern_key(&self, pattern: &ast::Pattern) -> Option<PatternKey> {
        match &pattern.kind {
            PatternKind::Wildcard | PatternKind::Binding { .. } => Some(PatternKey::Wildcard),
            PatternKind::Literal(PatternLiteral::Bool(value)) => Some(PatternKey::Bool(*value)),
            PatternKind::Literal(PatternLiteral::Int { negative, literal }) => {
                Some(PatternKey::Int(canonical_int_pattern(*negative, literal)))
            }
            PatternKind::Literal(PatternLiteral::Float { negative, literal }) => Some(
                PatternKey::Float(canonical_float_pattern(*negative, literal, FloatType::F64)),
            ),
            PatternKind::Literal(PatternLiteral::String(literal)) => {
                Some(PatternKey::String(literal.value.clone()))
            }
            PatternKind::Tuple(elements) => Some(PatternKey::Tuple(
                elements
                    .iter()
                    .map(|element| self.pattern_key(element))
                    .collect::<Option<Vec<_>>>()?,
            )),
            PatternKind::Struct { path, fields } => {
                let [type_segment] = path.segments.as_slice() else {
                    return None;
                };
                let definition = self.definitions.type_def_id(&type_segment.name)?;
                let mut keyed = BTreeMap::new();
                for field in fields {
                    keyed.insert(field.name.clone(), self.pattern_key(&field.pattern)?);
                }
                Some(PatternKey::Struct(definition, keyed))
            }
            PatternKind::Variant { path, payload } => {
                let [type_segment, variant_segment] = path.segments.as_slice() else {
                    return None;
                };
                let definition = self.definitions.type_def_id(&type_segment.name)?;
                let variant = self
                    .definitions
                    .variant_by_name(definition, &variant_segment.name)?;
                let payload = match payload {
                    None => None,
                    Some(patterns) => Some(
                        patterns
                            .iter()
                            .map(|pattern| self.pattern_key(pattern))
                            .collect::<Option<Vec<_>>>()?,
                    ),
                };
                Some(PatternKey::Variant(definition, variant.id, payload))
            }
            PatternKind::Invalid => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum PatternKey {
    Wildcard,
    Variant(TypeDefId, VariantId, Option<Vec<PatternKey>>),
    Struct(TypeDefId, BTreeMap<String, PatternKey>),
    Tuple(Vec<PatternKey>),
    Bool(bool),
    Int(String),
    Float(String),
    String(Vec<u8>),
}

impl<'a, 'd> LoweringContext<'a, 'd> {
    // ------------------------------------------------------------------
    // Pattern lowering
    // ------------------------------------------------------------------

    /// Lower one pattern against `source`. Tests branch to `fail` when present.
    pub(crate) fn lower_pattern(
        &mut self,
        pattern: &ast::Pattern,
        source: &PlaceRef,
        mode: PatternMode,
        bindings: &BTreeMap<String, BindingId>,
        fail: Option<BlockId>,
    ) {
        self.lower_arm_pattern(pattern, source, mode, bindings, fail, false);
    }

    pub(crate) fn lower_arm_pattern(
        &mut self,
        pattern: &ast::Pattern,
        source: &PlaceRef,
        mode: PatternMode,
        bindings: &BTreeMap<String, BindingId>,
        fail: Option<BlockId>,
        tag_checked: bool,
    ) {
        // Emit every refutable test first. Binding transfers and discards only
        // run after the whole pattern has matched, so a failed nested test on
        // the edge to the next arm cannot leave a value moved out or borrowed.
        let mut actions = Vec::new();
        if let (true, PatternKind::Variant { path, payload }) = (tag_checked, &pattern.kind) {
            self.lower_variant_pattern(
                path,
                payload.as_deref(),
                source,
                mode,
                bindings,
                fail,
                pattern.span,
                &mut actions,
                true,
            );
        } else {
            self.lower_pattern_tests(pattern, source, mode, bindings, fail, &mut actions);
        }
        for action in actions {
            self.emit_pattern_action(action);
        }
    }

    fn lower_pattern_tests(
        &mut self,
        pattern: &ast::Pattern,
        source: &PlaceRef,
        mode: PatternMode,
        bindings: &BTreeMap<String, BindingId>,
        fail: Option<BlockId>,
        actions: &mut Vec<PatternAction>,
    ) {
        match &pattern.kind {
            PatternKind::Wildcard => {
                if matches!(mode, PatternMode::ByValue)
                    && !self.pattern_term_is_copyable(&source.ty)
                {
                    actions.push(PatternAction::Drop {
                        span: pattern.span,
                        target: source.place,
                        reason: CleanupReason::ExplicitDrop,
                    });
                }
            }
            PatternKind::Binding {
                name,
                mutable,
                name_span,
            } => {
                let Some(&binding) = bindings.get(name) else {
                    self.internal(
                        format!("pattern binding `{name}` was not declared"),
                        *name_span,
                    );
                    return;
                };
                let mutability = if *mutable {
                    BindingMutability::Mutable
                } else {
                    BindingMutability::Immutable
                };
                match mode {
                    PatternMode::ByValue => {
                        let local = self.allocate_pattern_local(
                            source.ty.clone(),
                            SourceRef::new(*name_span),
                            mutability,
                        );
                        let destination = self.direct_place(local);
                        actions.push(PatternAction::Move {
                            span: *name_span,
                            source: source.place,
                            destination,
                        });
                        self.bindings.insert(binding, local);
                    }
                    PatternMode::ByRef(reference_mode) => {
                        let ty = TypeTerm::Reference {
                            mode: reference_mode,
                            target: Box::new(source.ty.clone()),
                        };
                        let local =
                            self.allocate_pattern_local(ty, SourceRef::new(*name_span), mutability);
                        let destination = self.direct_place(local);
                        actions.push(PatternAction::Borrow {
                            span: *name_span,
                            source: source.place,
                            mode: reference_mode,
                            destination,
                        });
                        self.bindings.insert(binding, local);
                    }
                }
            }
            PatternKind::Literal(literal) => {
                self.lower_literal_pattern(literal, source, pattern.span, fail);
            }
            PatternKind::Tuple(elements) => {
                let mut components = Vec::with_capacity(elements.len());
                for (index, element) in elements.iter().enumerate() {
                    let component_ty = self.fresh_var(element.span, "tuple pattern component");
                    components.push(component_ty.clone());
                    let place = self.project_place(
                        source.place,
                        Projection::TupleField(u32::try_from(index).unwrap_or(u32::MAX)),
                    );
                    let component = PlaceRef {
                        place,
                        ty: component_ty,
                    };
                    self.lower_pattern_tests(element, &component, mode, bindings, fail, actions);
                }
                // A projection constrains only a prefix. Record the complete
                // shape even when the scrutinee is still an inference variable.
                let tuple = if components.is_empty() {
                    TypeTerm::Resolved(self.types.void())
                } else {
                    TypeTerm::Tuple(components)
                };
                self.inference.equalize(
                    source.ty.clone(),
                    tuple,
                    pattern.span,
                    ExpectedSource::Contextual,
                );
            }
            PatternKind::Struct { path, fields } => {
                self.lower_struct_pattern(
                    path,
                    fields,
                    source,
                    mode,
                    bindings,
                    fail,
                    pattern.span,
                    actions,
                );
            }
            PatternKind::Variant { path, payload } => {
                self.lower_variant_pattern(
                    path,
                    payload.as_deref(),
                    source,
                    mode,
                    bindings,
                    fail,
                    pattern.span,
                    actions,
                    false,
                );
            }
            PatternKind::Invalid => {
                self.internal("invalid pattern reached lowering", pattern.span);
            }
        }
    }

    fn emit_pattern_action(&mut self, action: PatternAction) {
        match action {
            PatternAction::Move {
                span,
                source,
                destination,
            } => {
                self.pattern_emit(
                    span,
                    OperationKind::Move {
                        source,
                        destination,
                    },
                );
            }
            PatternAction::Borrow {
                span,
                source,
                mode,
                destination,
            } => {
                self.pattern_emit(
                    span,
                    OperationKind::Borrow {
                        source,
                        mode,
                        destination,
                    },
                );
            }
            PatternAction::Drop {
                span,
                target,
                reason,
            } => {
                self.pattern_emit(span, OperationKind::Drop { target, reason });
            }
        }
    }

    fn pattern_term_is_copyable(&mut self, term: &crate::types::infer::TypeTerm) -> bool {
        let scalar = |types: &crate::types::interner::TypeInterner, id: crate::ids::TypeId| {
            matches!(
                types.get(id),
                Some(crate::types::TypeKind::Bool)
                    | Some(crate::types::TypeKind::Void)
                    | Some(crate::types::TypeKind::Integer(_))
                    | Some(crate::types::TypeKind::Float(_))
            )
        };
        let resolved = self.inference.resolve_term(term);
        if let crate::types::infer::TypeTerm::Resolved(id) = resolved {
            return scalar(self.types, id);
        }
        if !matches!(resolved, TypeTerm::Var(_)) {
            return false;
        }
        self.solved_type_id(term)
            .is_some_and(|id| scalar(self.types, id))
    }

    fn lower_literal_pattern(
        &mut self,
        literal: &PatternLiteral,
        source: &PlaceRef,
        span: Span,
        fail: Option<BlockId>,
    ) {
        let Some(fail) = fail else {
            self.internal("refutable literal pattern in an irrefutable context", span);
            return;
        };
        if let PatternLiteral::Bool(value) = literal {
            let boolean = TypeTerm::Resolved(self.types.bool());
            self.inference
                .equalize(source.ty.clone(), boolean, span, ExpectedSource::Contextual);
            let condition = self.copy_for_test(source, span);
            let success = self.pattern_alloc_block(span);
            let (then_block, else_block) = if *value {
                (success, fail)
            } else {
                (fail, success)
            };
            self.pattern_terminate(
                span,
                TerminatorKind::Branch {
                    condition: condition.operand,
                    then_block,
                    else_block,
                },
            );
            self.pattern_start_block(success);
            return;
        }
        let left = self.copy_for_test(source, span);
        let right = match literal {
            PatternLiteral::Bool(_) => {
                self.internal("Boolean pattern was not handled directly", span);
                return;
            }
            PatternLiteral::Int { negative, literal } => {
                self.lower_int_literal(literal, *negative, span, source.ty.clone())
                    .operand
            }
            PatternLiteral::Float { negative, literal } => {
                self.lower_float_literal(literal, *negative, span, source.ty.clone())
                    .operand
            }
            PatternLiteral::String(_) => return,
        };
        let bool_ty = TypeTerm::Resolved(self.types.bool());
        let (result_local, result_place) = self.new_temp(bool_ty, span);
        self.pattern_emit(
            span,
            OperationKind::Binary {
                op: BinaryOp::Eq,
                left: left.operand,
                right,
                destination: result_place,
            },
        );
        let success = self.pattern_alloc_block(span);
        self.pattern_terminate(
            span,
            TerminatorKind::Branch {
                condition: Operand::Local(result_local),
                then_block: success,
                else_block: fail,
            },
        );
        self.pattern_start_block(success);
    }

    fn copy_for_test(&mut self, source: &PlaceRef, span: Span) -> Value {
        let (local, place) = self.new_temp(source.ty.clone(), span);
        self.pattern_emit(
            span,
            OperationKind::Copy {
                source: source.place,
                destination: place,
            },
        );
        Value {
            operand: Operand::Local(local),
            ty: source.ty.clone(),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_struct_pattern(
        &mut self,
        path: &ast::PathExpr,
        fields: &[ast::PatternField],
        source: &PlaceRef,
        mode: PatternMode,
        bindings: &BTreeMap<String, BindingId>,
        fail: Option<BlockId>,
        span: Span,
        actions: &mut Vec<PatternAction>,
    ) {
        let [type_segment] = path.segments.as_slice() else {
            self.unsupported("qualified struct patterns", path.span);
            return;
        };
        let Some(definition_id) = self.definitions.type_def_id(&type_segment.name) else {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::UnknownName),
                format!("unknown record type `{}`", type_segment.name),
                type_segment.name_span,
            ));
            return;
        };
        let Some(definition) = self.definitions.type_def(definition_id).cloned() else {
            self.internal("record definition is not present", span);
            return;
        };
        let Some(declared) = definition.fields() else {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                format!("`{}` is not a record type", type_segment.name),
                type_segment.name_span,
            ));
            return;
        };
        let declared = declared.to_vec();
        let base_ty = self.nominal_for_definition(definition_id, None, &source.ty, span);
        self.inference.equalize(
            source.ty.clone(),
            base_ty.clone(),
            span,
            ExpectedSource::Contextual,
        );

        let mut seen: BTreeMap<FieldId, Span> = BTreeMap::new();
        for field in fields {
            let symbol = self.definitions.symbol_id(&field.name);
            let position = symbol.and_then(|symbol| {
                declared
                    .iter()
                    .position(|candidate| candidate.name == symbol)
            });
            let Some(position) = position else {
                self.diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::UnknownName),
                    format!(
                        "unknown field `{}` in `{}` pattern",
                        field.name, type_segment.name
                    ),
                    field.name_span,
                ));
                continue;
            };
            let declared_field = &declared[position];
            if let Some(previous) = seen.insert(declared_field.id, field.name_span) {
                self.diagnostics.push(
                    Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        format!(
                            "duplicate field `{}` in `{}` pattern",
                            field.name, type_segment.name
                        ),
                        field.name_span,
                    )
                    .with_related(previous, "first use of this field is here"),
                );
                continue;
            }
            let component_ty = self.fresh_var(field.span, "record pattern field");
            self.inference.field_projection(
                base_ty.clone(),
                declared_field.id,
                component_ty.clone(),
                field.span,
            );
            let place = self.project_place(source.place, Projection::Field(declared_field.id));
            let component = PlaceRef {
                place,
                ty: component_ty,
            };
            self.lower_pattern_tests(&field.pattern, &component, mode, bindings, fail, actions);
        }
        for declared_field in &declared {
            if !seen.contains_key(&declared_field.id) {
                let name = self
                    .definitions
                    .symbol_name(declared_field.name)
                    .unwrap_or("<field>")
                    .to_owned();
                self.diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    format!("missing field `{name}` in `{}` pattern", type_segment.name),
                    span,
                ));
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_variant_pattern(
        &mut self,
        path: &ast::PathExpr,
        payload: Option<&[ast::Pattern]>,
        source: &PlaceRef,
        mode: PatternMode,
        bindings: &BTreeMap<String, BindingId>,
        fail: Option<BlockId>,
        span: Span,
        actions: &mut Vec<PatternAction>,
        tag_checked: bool,
    ) {
        let [type_segment, variant_segment] = path.segments.as_slice() else {
            self.unsupported("unqualified variant patterns", path.span);
            return;
        };
        let Some(definition_id) = self.definitions.type_def_id(&type_segment.name) else {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::UnknownName),
                format!("unknown enum type `{}`", type_segment.name),
                type_segment.name_span,
            ));
            return;
        };
        let Some(definition) = self.definitions.type_def(definition_id) else {
            self.internal("enum definition is not present", span);
            return;
        };
        let Some(variants) = definition.variants() else {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                format!("`{}` is not an enum", type_segment.name),
                type_segment.name_span,
            ));
            return;
        };
        let Some(variant) = self
            .definitions
            .variant_by_name(definition_id, &variant_segment.name)
        else {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::UnknownName),
                format!(
                    "enum `{}` has no variant `{}`",
                    type_segment.name, variant_segment.name
                ),
                variant_segment.name_span,
            ));
            return;
        };
        let base_ty = self.nominal_for_definition(definition_id, None, &source.ty, span);
        self.inference.equalize(
            source.ty.clone(),
            base_ty.clone(),
            span,
            ExpectedSource::Contextual,
        );

        if !tag_checked {
            let success = self.pattern_alloc_block(span);
            let mut targets = Vec::with_capacity(variants.len());
            for candidate in variants {
                let target = if candidate.id == variant.id {
                    success
                } else {
                    let Some(fail) = fail else {
                        self.internal("refutable variant pattern in an irrefutable context", span);
                        return;
                    };
                    fail
                };
                targets.push((candidate.id, target));
            }
            self.pattern_terminate(
                span,
                TerminatorKind::SwitchTag {
                    value: source.place,
                    targets,
                },
            );
            self.pattern_start_block(success);
        }

        let arity = variant.payload.len();
        match payload {
            None if arity == 0 => {}
            None => {
                self.diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::ArityMismatch),
                    format!(
                        "variant `{}` expects {arity} payload pattern(s)",
                        variant_segment.name
                    ),
                    span,
                ));
            }
            Some(patterns) => {
                if patterns.len() != arity {
                    self.diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::ArityMismatch),
                        format!(
                            "variant `{}` expects {arity} payload pattern(s), found {}",
                            variant_segment.name,
                            patterns.len()
                        ),
                        span,
                    ));
                }
                for (index, pattern) in patterns.iter().enumerate().take(arity) {
                    let component_ty = self.fresh_var(pattern.span, "variant payload pattern");
                    self.inference.variant_field(
                        base_ty.clone(),
                        variant.id,
                        index,
                        component_ty.clone(),
                        pattern.span,
                    );
                    let place = self.project_place(
                        source.place,
                        Projection::VariantPayload(
                            variant.id,
                            u32::try_from(index).unwrap_or(u32::MAX),
                        ),
                    );
                    let component = PlaceRef {
                        place,
                        ty: component_ty,
                    };
                    self.lower_pattern_tests(pattern, &component, mode, bindings, fail, actions);
                }
            }
        }
    }
}
