//! The embedded language interface and its compiler-provided implementations.

pub mod definitions;
mod interface;

pub use definitions::{
    IntrinsicDef, IntrinsicKind, IntrinsicParam, Prelude, PreludeField, PreludeGeneric,
    PreludeTypeHeader, PreludeTypeIds, PreludeTypeKind, PreludeVariant,
};
