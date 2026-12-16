//! The embedded language interface and its compiler-provided implementations.

pub mod definitions;
mod interface;
pub(crate) use interface::FILES;
pub use interface::{interface as source_declarations, SOURCE};

pub use definitions::{
    IntrinsicDef, IntrinsicKind, IntrinsicParam, Prelude, PreludeField, PreludeGeneric,
    PreludeTypeHeader, PreludeTypeIds, PreludeTypeKind, PreludeVariant,
};
