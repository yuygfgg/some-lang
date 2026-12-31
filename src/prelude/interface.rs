//! Resolve the embedded interface in the caller's type interner. The parser
//! runs once. Each compilation assigns its own resolved type identities.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use super::definitions::*;
use crate::frontend::{ast, parser::parse_prelude};
use crate::ids::{FileId, IntrinsicId};
use crate::types::definitions::{BuiltinType, Definitions, GenericParam, TypeDef};
use crate::types::TypeInterner;

// Keep the compiler's declaration order and the SDK paths used for navigation
// in one list. Declaration order determines the identities used by MIR fixtures.
macro_rules! builtin_files {
    ($($path:literal),+ $(,)?) => {
        pub(crate) const FILES: &[&str] = &[$($path),+];
        pub const SOURCE: &str = concat!($(include_str!(concat!("../../std/", $path))),+);
    };
}

builtin_files! {
    "prelude/builtins/types.lang",
    "prelude/builtins/collections.lang",
    "prelude/builtins/matrix.lang",
    "prelude/builtins/scalars.lang",
    "prelude/builtins/slices.lang",
    "prelude/builtins/concurrency.lang",
    "prelude/builtins/ffi.lang",
    "prelude/builtins/memory.lang",
    "prelude/builtins/strided.lang",
}

/// Built-in declarations with byte ranges into [`SOURCE`].
pub fn interface() -> &'static ast::File {
    static FILE: OnceLock<ast::File> = OnceLock::new();
    FILE.get_or_init(|| parse_interface(SOURCE))
}

fn parse_interface(source: &str) -> ast::File {
    let parsed = parse_prelude(FileId::from_u32(0), source);
    assert!(
        parsed.diagnostics.is_empty(),
        "invalid embedded prelude: {:?}",
        parsed.diagnostics
    );
    assert!(
        parsed.file.imports.is_empty(),
        "the embedded prelude must be self-contained"
    );
    parsed.file
}

fn generics(
    source: &'static [ast::GenericParam],
    resolved: &[GenericParam],
) -> Vec<PreludeGeneric> {
    source
        .iter()
        .zip(resolved)
        .map(|(source, parameter)| PreludeGeneric {
            id: parameter.id,
            name: &source.name,
        })
        .collect()
}

fn type_header(
    name: &'static str,
    source: &'static [ast::GenericParam],
    definition: &TypeDef,
    kind: PreludeTypeKind,
) -> PreludeTypeHeader {
    PreludeTypeHeader {
        id: definition.id,
        name,
        generics: generics(source, &definition.generics),
        kind,
    }
}

/// Only opaque declarations need an implementation-specific storage kind.
fn opaque_type(name: &str) -> BuiltinType {
    use BuiltinType::*;
    [
        Array, Box, Matrix, RowView, Range, Frame, Atomic, Task, Shared, Claim, TaskGroup, Strided,
        Lanes,
    ]
    .into_iter()
    .find(|kind| kind.name() == name)
    .unwrap_or_else(|| panic!("no compiler layout for opaque prelude type `{name}`"))
}

pub(super) fn resolve(types: &mut TypeInterner) -> Prelude {
    let file = interface();
    let mut definitions = Definitions::new();
    let mut errors = Vec::new();
    definitions.collect_items(file, types, &mut errors);
    assert!(
        errors.is_empty(),
        "invalid declarations in the embedded prelude: {errors:?}"
    );

    let mut type_headers = Vec::new();
    let mut intrinsics = Vec::new();
    let mut field_count = 0;
    let mut variant_count = 0;
    for item in &file.items {
        match &item.kind {
            ast::ItemKind::Struct(source) => {
                let definition = definitions.type_by_name(&source.name).unwrap();
                let kind = if source.opaque {
                    PreludeTypeKind::Builtin(opaque_type(&source.name))
                } else {
                    let fields = definition.fields().unwrap();
                    field_count += fields.len() as u64;
                    PreludeTypeKind::Struct(
                        source
                            .fields
                            .iter()
                            .zip(fields)
                            .map(|(source, field)| PreludeField {
                                id: field.id,
                                name: &source.name,
                                ty: field.ty,
                            })
                            .collect(),
                    )
                };
                type_headers.push(type_header(
                    &source.name,
                    &source.generics,
                    definition,
                    kind,
                ));
            }
            ast::ItemKind::Enum(source) => {
                let definition = definitions.type_by_name(&source.name).unwrap();
                let variants = definition.variants().unwrap();
                variant_count += variants.len() as u64;
                let kind = PreludeTypeKind::Enum(
                    source
                        .variants
                        .iter()
                        .zip(variants)
                        .map(|(source, variant)| PreludeVariant {
                            id: variant.id,
                            name: &source.name,
                            payload: variant.payload.clone(),
                        })
                        .collect(),
                );
                type_headers.push(type_header(
                    &source.name,
                    &source.generics,
                    definition,
                    kind,
                ));
            }
            ast::ItemKind::Fn(source) => {
                let value = definitions.value(&source.name).unwrap();
                let intrinsic_kind = IntrinsicKind::from_registered_name(&source.name);
                assert_ne!(
                    intrinsic_kind,
                    IntrinsicKind::Other,
                    "missing implementation for `{}`",
                    source.name
                );
                intrinsics.push(IntrinsicDef {
                    id: IntrinsicId::from_u32(intrinsics.len() as u32),
                    name: &source.name,
                    def_id: value.def_id,
                    signature_id: value.signature_id,
                    generics: generics(&source.generics, &value.generics),
                    params: source
                        .params
                        .iter()
                        .zip(&value.params)
                        .map(|(source, param)| IntrinsicParam {
                            name: &source.name,
                            ty: param.ty,
                            mutable: param.mutable,
                            vacant: param.vacant,
                        })
                        .collect(),
                    result: value.result,
                    kind: value.kind,
                    intrinsic_kind,
                    yielded: value.yielded,
                });
            }
            ast::ItemKind::Marker(_)
            | ast::ItemKind::Interface(_)
            | ast::ItemKind::InterfaceAlias(_)
            | ast::ItemKind::Impl(_) => {}
            _ => panic!("unsupported declaration in the embedded prelude"),
        }
    }
    assert_eq!(
        intrinsics.len(),
        INTRINSIC_REGISTRY.len(),
        "every intrinsic needs an interface declaration"
    );
    let id = |name| {
        definitions
            .type_def_id(name)
            .unwrap_or_else(|| panic!("missing prelude type `{name}`"))
    };
    let generic_names: BTreeMap<_, _> = type_headers
        .iter()
        .flat_map(|ty| &ty.generics)
        .chain(intrinsics.iter().flat_map(|f| &f.generics))
        .map(|g| (g.id, g.name))
        .collect();
    Prelude {
        type_ids: PreludeTypeIds {
            array: id("Array"),
            boxed: id("Box"),
            matrix: id("Matrix"),
            row_view: id("RowView"),
            option: id("Option"),
            result: id("Result"),
            row_layout: id("RowLayout"),
            layout_error: id("LayoutError"),
            parse_error: id("ParseError"),
            range: id("Range"),
            atomic: id("Atomic"),
            task: id("Task"),
            task_group: id("TaskGroup"),
            shared: id("Shared"),
            claim: id("Claim"),
            strided: id("__Strided"),
            lanes: id("__Lanes"),
        },
        next_type_def: type_headers.len() as u64,
        next_generic: generic_names.len() as u64,
        next_field: field_count,
        next_variant: variant_count,
        next_def: intrinsics.len() as u64,
        next_signature: intrinsics.len() as u64,
        next_intrinsic: intrinsics.len() as u64,
        type_headers,
        intrinsics,
        generic_names,
    }
}
