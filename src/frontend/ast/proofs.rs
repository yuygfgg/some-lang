//! Proof declarations share names with the source but have no runtime body.
//! The parser keeps them out of ordinary lookup and interface elaboration.

use super::{ConstraintTerm, Import, Item, ItemKind, Type};
use crate::ids::{FileId, Span};

#[derive(Debug, Clone, Default, PartialEq)]
pub struct ProofModule {
    /// The module loader attaches resolved ordinary imports for law re-exports.
    pub imports: Vec<(Import, FileId)>,
    pub law_imports: Vec<Import>,
    pub laws: Vec<LawDef>,
    pub proofs: Vec<ProofDecl>,
    pub markers: Vec<ProofMarker>,
}

impl ProofModule {
    pub fn has_declarations(&self) -> bool {
        !self.proofs.is_empty() || !self.laws.is_empty() || !self.law_imports.is_empty()
    }

    /// A marker inside a closure belongs to the enclosing source declaration.
    /// Its executable body can differ after closure conversion or specialization.
    pub fn markers_in(&self, item: &Item) -> &[ProofMarker] {
        let first = self
            .markers
            .partition_point(|m| m.span.start < item.span.start);
        let rest = &self.markers[first..];
        &rest[..rest.partition_point(|m| m.span.start < item.span.end)]
    }
}

impl Item {
    pub fn proof_owner(&self) -> Option<&str> {
        match &self.kind {
            ItemKind::Fn(f) => Some(&f.name),
            ItemKind::Gen(g) => Some(&g.name),
            ItemKind::Impl(i) => Some(&i.interface.segments.last()?.name),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofName {
    /// Source name with optional module qualifiers, separated by `::`.
    pub name: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct LawParam {
    pub name: ProofName,
    pub kind: LawParamKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub enum LawParamKind {
    /// An empty list denotes an unconstrained type.
    Type(Vec<ConstraintTerm>),
    Callable(Type),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LawCall {
    pub law: ProofName,
    pub args: Vec<ProofName>,
    pub span: Span,
}

/// A source law is a conjunction. Lean supplies the individual predicates.
#[derive(Debug, Clone, PartialEq)]
pub struct LawDef {
    pub name: ProofName,
    pub exported: bool,
    pub params: Vec<LawParam>,
    pub members: Vec<LawCall>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofDecl {
    pub kind: ProofDeclKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofDeclKind {
    Law(LawCall),
    Block(ProofBlock),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofBlock {
    /// `None` selects the executable. A named root has its own entry.
    pub root: Option<ProofName>,
    pub bindings: Vec<ProofBinding>,
    pub given: Vec<LawCall>,
    pub goals: Vec<ProofGoal>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofBinding {
    pub parameter: ProofName,
    pub value: ProofName,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofGoal {
    pub reach: bool,
    pub function: Option<ProofName>,
    pub marker: ProofName,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofMarker {
    pub name: String,
    pub name_span: Span,
    /// The same span as its runtime proof start, including the leading `#`.
    pub span: Span,
    pub assertion: bool,
}
