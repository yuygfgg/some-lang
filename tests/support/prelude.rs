//! Name-to-identity helpers for tests that must not hard-code prelude IDs.

use std::collections::BTreeMap;

use some_lang::ids::{FieldId, IntrinsicId, TypeDefId, VariantId};
use some_lang::types::definitions::Definitions;
use some_lang::types::prelude::IntrinsicKind;

/// Resolve a registered intrinsic name to its deterministic identity.
pub fn intrinsic_id(definitions: &Definitions, name: &str) -> IntrinsicId {
    definitions
        .intrinsics()
        .iter()
        .find(|intrinsic| intrinsic.name == name)
        .unwrap_or_else(|| panic!("missing registered intrinsic `{name}`"))
        .id
}

/// Resolve a registered intrinsic name to its explicit analysis kind.
pub fn intrinsic_kind(definitions: &Definitions, name: &str) -> IntrinsicKind {
    definitions
        .intrinsics()
        .iter()
        .find(|intrinsic| intrinsic.name == name)
        .unwrap_or_else(|| panic!("missing registered intrinsic `{name}`"))
        .intrinsic_kind
}

/// Return an intrinsic identity outside the explicit definition table.
pub fn unregistered_intrinsic_id(definitions: &Definitions) -> IntrinsicId {
    let next = definitions
        .intrinsics()
        .iter()
        .map(|intrinsic| intrinsic.id.index())
        .max()
        .map_or(0, |index| index + 1);
    IntrinsicId::from_u32(next as u32)
}

/// Build an explicit intrinsic registry from registered names.
pub fn intrinsic_registry(
    definitions: &Definitions,
    names: &[&str],
) -> BTreeMap<IntrinsicId, IntrinsicKind> {
    names
        .iter()
        .map(|name| {
            let definition = definitions
                .intrinsics()
                .iter()
                .find(|intrinsic| intrinsic.name == *name)
                .unwrap_or_else(|| panic!("missing registered intrinsic `{name}`"));
            (definition.id, definition.intrinsic_kind)
        })
        .collect()
}

/// Resolve a prelude type name to its collected definition identity.
pub fn prelude_type_id(definitions: &Definitions, name: &str) -> TypeDefId {
    definitions
        .type_def_id(name)
        .unwrap_or_else(|| panic!("missing prelude type `{name}`"))
}

/// Resolve one field of a collected prelude type by name.
pub fn prelude_field_id(definitions: &Definitions, type_name: &str, field_name: &str) -> FieldId {
    let definition = prelude_type_id(definitions, type_name);
    definitions
        .field_by_name(definition, field_name)
        .unwrap_or_else(|| panic!("missing field `{type_name}.{field_name}`"))
        .id
}

/// Resolve one variant of a collected prelude enum by name.
pub fn prelude_variant_id(
    definitions: &Definitions,
    type_name: &str,
    variant_name: &str,
) -> VariantId {
    let definition = prelude_type_id(definitions, type_name);
    definitions
        .variant_by_name(definition, variant_name)
        .unwrap_or_else(|| panic!("missing variant `{type_name}::{variant_name}`"))
        .id
}
