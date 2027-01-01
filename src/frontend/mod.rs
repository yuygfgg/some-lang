//! Source frontend for tokenization, parsing, and lexical resolution.
//!
//! This module performs syntax and local-name resolution. It does not infer
//! types or produce MIR. Diagnostics are structured values.

pub(crate) mod assumption;
pub mod ast;
mod build;
pub mod check;
pub(crate) mod foreign;
pub(crate) mod interfaces;
pub mod lexer;
pub mod parser;
pub mod resolve;
pub mod token;

pub use lexer::{lex, LexOutput};
pub use parser::{parse_lexed, parse_source, parse_tokens, ParseOutput, Site};
pub use resolve::{
    let_mutability, pattern_binding_names, Binding, BindingId, BindingKind, BindingMutability,
    CaptureUse, ClosureCaptures, ExplicitCaptureInput, LocalRef, PatternBindingName, Resolution,
    ScopeStack,
};
