//! Structural properties are conjunctions of requirements on stored type parameters.
//! For example, sending a shared reference requires Sync of its target. Summarize
//! each nominal declaration once, then apply its rule to the written arguments.
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use super::{
    resolve_ast_type, BuiltinType, Definitions, GenericScope, RefMode, TypeDef, TypeDefKind,
    TypeInterner, TypeKind,
};
use crate::frontend::ast;
use crate::ids::{GenericParamId, TypeDefId, TypeId};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Marker {
    Copy,
    Send,
    Sync,
}

impl Marker {
    pub fn name(self) -> &'static str {
        match self {
            Self::Copy => "Copy",
            Self::Send => "Send",
            Self::Sync => "Sync",
        }
    }

    /// Select the referent's obligation when checking cross-thread access.
    pub fn through_reference(self, mode: RefMode) -> Self {
        match (self, mode) {
            (Self::Send, RefMode::Shared) => Self::Sync,
            _ => self,
        }
    }

    /// Only unqualified builtin identities survive module binding with these names.
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "Copy" => Some(Self::Copy),
            "Send" => Some(Self::Send),
            "Sync" => Some(Self::Sync),
            _ => None,
        }
    }
}

/// A nominal contract applies to its whole value. An opaque C handle permits
/// local copies and requires its original thread unless the owner certifies it.
pub fn nominal_contract(defs: &Definitions, id: TypeDefId, marker: Marker) -> Option<bool> {
    defs.marker_override(id, marker).or_else(|| {
        matches!(defs.type_def(id)?.kind, TypeDefKind::ForeignHandle)
            .then_some(marker == Marker::Copy)
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Property {
    Marker(Marker),
    ReadCopy,
    TrivialCleanup,
}

const COPY: Property = Property::Marker(Marker::Copy);
const SEND: Property = Property::Marker(Marker::Send);
const SYNC: Property = Property::Marker(Marker::Sync);
const PROPERTIES: [Property; 5] = [
    COPY,
    SEND,
    SYNC,
    Property::ReadCopy,
    Property::TrivialCleanup,
];

impl Property {
    fn marker(self) -> Option<Marker> {
        match self {
            Self::Marker(m) => Some(m),
            Self::ReadCopy => Some(Marker::Copy),
            Self::TrivialCleanup => None,
        }
    }

    fn is_transfer(self) -> bool {
        matches!(self, SEND | SYNC)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Rule {
    known: Option<bool>,
    requires: BTreeSet<(GenericParamId, Property)>,
}

impl Rule {
    fn constant(known: Option<bool>) -> Self {
        Self {
            known,
            requires: BTreeSet::new(),
        }
    }
    fn parameter(id: GenericParamId, property: Property) -> Self {
        Self {
            known: Some(true),
            requires: BTreeSet::from([(id, property)]),
        }
    }

    fn include(&mut self, other: Self) {
        self.known = conjunction(self.known, other.known);
        if self.known == Some(false) {
            self.requires.clear();
        } else {
            self.requires.extend(other.requires);
        }
    }

    fn evaluate(
        &self,
        mut parameter: impl FnMut(GenericParamId, Property) -> Option<bool>,
    ) -> Option<bool> {
        self.requires.iter().fold(self.known, |value, &(id, prop)| {
            conjunction(value, parameter(id, prop))
        })
    }
}

fn conjunction(a: Option<bool>, b: Option<bool>) -> Option<bool> {
    match (a, b) {
        (Some(false), _) | (_, Some(false)) => Some(false),
        (Some(true), Some(true)) => Some(true),
        _ => None,
    }
}

/// Inline recursive storage cannot establish Copy or trivial cleanup. Recursive
/// owned graphs can transfer if all reachable fields support the required access.
/// The fixed point operates on declaration parameters, never on expanded layouts.
#[derive(Debug, Clone, Default)]
pub(super) struct ShapeRules(BTreeMap<(TypeDefId, Property), Rule>);

impl ShapeRules {
    fn build(
        defs: &Definitions,
        types: &TypeInterner,
        erased: &BTreeMap<TypeDefId, [Option<bool>; 3]>,
    ) -> Self {
        let mut table = ShapeRules::default();
        let mut pending = VecDeque::new();
        let mut dependents: BTreeMap<TypeDefId, BTreeSet<TypeDefId>> = BTreeMap::new();
        for (_, id) in defs.type_names() {
            pending.push_back(id);
            for prop in PROPERTIES {
                table
                    .0
                    .insert((id, prop), Rule::constant(Some(prop.is_transfer())));
            }
            let mut fields = components(defs.type_def(id).unwrap()).collect::<Vec<_>>();
            let mut seen = BTreeSet::new();
            while let Some(ty) = fields.pop() {
                if !seen.insert(ty) {
                    continue;
                }
                match types.get(ty) {
                    Some(TypeKind::Nominal {
                        definition,
                        arguments,
                    }) => {
                        dependents.entry(*definition).or_default().insert(id);
                        fields.extend(arguments);
                    }
                    Some(TypeKind::Tuple(items)) => fields.extend(items),
                    Some(TypeKind::Reference { target, .. }) => fields.push(*target),
                    Some(TypeKind::Slice { element } | TypeKind::InlineArray { element, .. }) => {
                        fields.push(*element)
                    }
                    _ => {}
                }
            }
        }
        let mut queued = pending.iter().copied().collect::<BTreeSet<_>>();
        while let Some(id) = pending.pop_front() {
            queued.remove(&id);
            let mut changed = false;
            for prop in PROPERTIES {
                let def = defs.type_def(id).unwrap();
                let next = match (erased.get(&id), prop) {
                    (Some(evidence), Property::Marker(marker)) => {
                        Rule::constant(evidence[marker as usize])
                    }
                    _ => table.declaration(defs, types, def, prop),
                };
                let previous = table.0.get_mut(&(id, prop)).unwrap();
                if *previous != next {
                    *previous = next;
                    changed = true;
                }
            }
            if changed {
                for &dependent in dependents.get(&id).into_iter().flatten() {
                    if queued.insert(dependent) {
                        pending.push_back(dependent);
                    }
                }
            }
        }
        table
    }

    fn declaration(
        &self,
        defs: &Definitions,
        types: &TypeInterner,
        def: &TypeDef,
        prop: Property,
    ) -> Rule {
        if let Some(marker) = prop.marker() {
            if let Some(value) = nominal_contract(defs, def.id, marker) {
                if !value || marker != Marker::Copy {
                    return Rule::constant(Some(value));
                }
            }
        }
        if !prop.is_transfer() && defs.destructor(def.id).is_some() {
            return Rule::constant(Some(false));
        }
        match def.kind {
            TypeDefKind::ForeignHandle => Rule::constant(Some(!matches!(prop, SEND | SYNC))),
            TypeDefKind::Builtin(builtin) => {
                use BuiltinType::*;
                match (builtin, prop) {
                    (Range, _) | (Box | Array | Matrix | RowView, SEND | SYNC) => {
                        Rule::parameter(def.generics[0].id, prop)
                    }
                    (Shared, SEND | SYNC) => Rule::parameter(def.generics[0].id, SEND),
                    (String | Atomic, SEND | SYNC) => Rule::constant(Some(true)),
                    (Task | Claim | Frame, SEND | SYNC) => Rule::constant(None),
                    _ => Rule::constant(Some(false)),
                }
            }
            _ => self.all(defs, types, components(def), prop),
        }
    }

    fn all(
        &self,
        defs: &Definitions,
        types: &TypeInterner,
        items: impl Iterator<Item = TypeId>,
        prop: Property,
    ) -> Rule {
        let mut result = Rule::constant(Some(true));
        for ty in items {
            result.include(self.rule(defs, types, ty, prop));
            if result.known == Some(false) {
                break;
            }
        }
        result
    }

    fn rule(&self, defs: &Definitions, types: &TypeInterner, ty: TypeId, prop: Property) -> Rule {
        match types.get(ty) {
            Some(
                TypeKind::Bool
                | TypeKind::Void
                | TypeKind::Never
                | TypeKind::Integer(_)
                | TypeKind::Float(_)
                | TypeKind::InlineArray { length: 0, .. },
            ) => Rule::constant(Some(true)),
            Some(TypeKind::Nominal {
                definition,
                arguments,
            }) => {
                let Some(def) = defs
                    .type_def(*definition)
                    .filter(|d| d.generics.len() == arguments.len())
                else {
                    return Rule::constant(None);
                };
                let summary = &self.0[&(*definition, prop)];
                let mut result = Rule::constant(summary.known);
                for &(id, required) in &summary.requires {
                    let i = def
                        .generics
                        .iter()
                        .position(|p| p.id == id)
                        .expect("parameter belongs to declaration");
                    result.include(self.rule(defs, types, arguments[i], required));
                }
                result
            }
            Some(TypeKind::Parameter(p)) => Rule::parameter(*p, prop),
            Some(TypeKind::InlineArray { element, .. }) => self.rule(defs, types, *element, prop),
            Some(TypeKind::Slice { element }) if prop.is_transfer() => {
                self.rule(defs, types, *element, prop)
            }
            Some(TypeKind::Tuple(items)) => self.all(defs, types, items.iter().copied(), prop),
            Some(TypeKind::Reference { mode, target }) => {
                if let Property::Marker(marker @ (Marker::Send | Marker::Sync)) = prop {
                    self.rule(
                        defs,
                        types,
                        *target,
                        Property::Marker(marker.through_reference(*mode)),
                    )
                } else {
                    Rule::constant(Some(*mode == RefMode::Shared))
                }
            }
            Some(TypeKind::Function(_)) => Rule::constant(match prop {
                // An ordinary read is checked again against the actual closure environment.
                Property::ReadCopy => Some(true),
                Property::TrivialCleanup => Some(false),
                _ => None,
            }),
            Some(TypeKind::Closure { body, .. }) => {
                if prop == Property::ReadCopy {
                    return Rule::constant(defs.closure_copyable(*body));
                }
                if prop == Property::TrivialCleanup {
                    return Rule::constant(Some(false));
                }
                let Some(n) = defs.closure_capture_count(*body) else {
                    return Rule::constant(None);
                };
                let mut result = Rule::constant(Some(true));
                for i in 0..n {
                    let capture = defs.closure_capture_type(*body, i as u32);
                    result.include(capture.map_or_else(
                        || Rule::constant(None),
                        |ty| self.rule(defs, types, ty, prop),
                    ));
                }
                result
            }
            Some(TypeKind::GeneratorFrame { .. }) if prop.is_transfer() => Rule::constant(None),
            Some(TypeKind::Internal(_)) | None => Rule::constant(None),
            _ => Rule::constant(Some(false)),
        }
    }
}

fn components(def: &TypeDef) -> impl Iterator<Item = TypeId> + '_ {
    def.fields().into_iter().flatten().map(|f| f.ty).chain(
        def.variants()
            .into_iter()
            .flatten()
            .flat_map(|v| v.payload.iter().copied()),
    )
}

fn property(defs: &Definitions, types: &TypeInterner, ty: TypeId, prop: Property) -> Rule {
    defs.shape_rules
        .get_or_init(|| ShapeRules::build(defs, types, &BTreeMap::new()))
        .rule(defs, types, ty, prop)
}

fn declared_property(
    defs: &Definitions,
    types: &TypeInterner,
    ty: TypeId,
    prop: Property,
) -> Option<bool> {
    property(defs, types, ty, prop).evaluate(|id, p| defs.marker_bound(id, p.marker()?))
}

/// None denotes insufficient evidence. Only a proven negative can satisfy !Marker on a rigid type.
pub fn marker_property(
    defs: &Definitions,
    types: &TypeInterner,
    ty: TypeId,
    marker: Marker,
) -> Option<bool> {
    declared_property(defs, types, ty, Property::Marker(marker))
}

pub(super) fn can_read_copy(defs: &Definitions, types: &TypeInterner, ty: TypeId) -> bool {
    declared_property(defs, types, ty, Property::ReadCopy) == Some(true)
}

pub(super) fn trivial_cleanup(defs: &Definitions, types: &TypeInterner, ty: TypeId) -> bool {
    declared_property(defs, types, ty, Property::TrivialCleanup) == Some(true)
}

/// The interface solver runs before body elaboration. Resolve the source headers
/// in their own interner and query the same declaration rules as MIR.
#[derive(Debug)]
pub struct SourceMarkers {
    definitions: Definitions,
    types: RefCell<TypeInterner>,
}

impl SourceMarkers {
    /// An erased receiver carries exactly the marker evidence on its interface.
    pub fn with_views(file: &ast::File, erased: &BTreeMap<String, [Option<bool>; 3]>) -> Self {
        let collected = Definitions::collect(file);
        let mut definitions = collected.definitions;
        if !erased.is_empty() {
            let receivers = erased
                .iter()
                .map(|(name, evidence)| {
                    (
                        definitions
                            .type_def_id(name)
                            .expect("erased receiver header"),
                        *evidence,
                    )
                })
                .collect();
            definitions.shape_rules =
                ShapeRules::build(&definitions, &collected.types, &receivers).into();
        }
        Self {
            definitions,
            types: RefCell::new(collected.types),
        }
    }

    pub fn query(
        &self,
        ty: &ast::Type,
        marker: Marker,
        rigid: &BTreeSet<String>,
        mut parameter: impl FnMut(&str, Marker) -> Option<bool>,
    ) -> Result<Option<bool>, Vec<crate::diagnostic::Diagnostic>> {
        let mut scope = GenericScope::new();
        let mut names = BTreeMap::new();
        for (index, name) in rigid.iter().enumerate() {
            let id = GenericParamId::from_u32(u32::MAX - index as u32);
            scope.insert(name, id);
            names.insert(id, name);
        }
        let mut types = self.types.borrow_mut();
        let id = resolve_ast_type(&mut types, &self.definitions, &scope, ty)?;
        Ok(
            property(&self.definitions, &types, id, Property::Marker(marker))
                .evaluate(|id, p| parameter(names.get(&id)?, p.marker()?)),
        )
    }
}
