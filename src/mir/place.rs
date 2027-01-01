//! Places, projections, and operands for typed non-SSA MIR.
//!
//! A place is a storage base local plus an ordered projection path. A place
//! names storage; it does not itself read, move, or borrow that storage. Those
//! effects are separate MIR operations. Formatting uses only typed identifier
//! numbers, never host pointers, so dumps are deterministic.

use std::fmt;

use crate::ids::{ConstantId, FieldId, LocalId, VariantId};

/// One projection step from a place's base local.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Projection {
    /// A declared record field.
    Field(FieldId),
    /// A positional tuple component.
    TupleField(u32),
    /// The payload of one variant, identified by variant and payload index.
    VariantPayload(VariantId, u32),
    /// Dereference a reference value.
    Dereference,
    /// Index using a local that holds the evaluated index.
    Index(LocalId),
    /// Index using the private cursor local of a sequence `for` loop.
    ///
    /// Runtime uses the same address as [`Projection::Index`]. Verification
    /// checks the counting loop before a cursor can move a member.
    /// Preparation and analysis use the distinct spelling to recognize the
    /// single advancing cursor role of an owned or borrowed sequence loop, so
    /// moving one element per iteration across a backedge does not look like an
    /// unproven repeated dynamic-index move.
    IndexCursor(LocalId),
    /// A subslice whose explicit evaluated bounds are held in locals.
    ///
    /// An omitted start means zero and an omitted end means the sequence
    /// length. The runtime supplies the omitted bound; verification only
    /// checks the explicit bound locals.
    Subslice {
        start: Option<LocalId>,
        end: Option<LocalId>,
    },
}

/// A storage place: a base local followed by zero or more projections.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Place {
    /// The local that owns the base storage.
    pub base: LocalId,
    /// Projection steps in source evaluation order.
    pub projections: Vec<Projection>,
}

impl Place {
    /// A direct place that names only a local.
    pub fn direct(base: LocalId) -> Self {
        Self {
            base,
            projections: Vec::new(),
        }
    }

    /// A place with an explicit projection path.
    pub fn new(base: LocalId, projections: Vec<Projection>) -> Self {
        Self { base, projections }
    }

    /// The base local.
    pub const fn base(&self) -> LocalId {
        self.base
    }

    /// The projection path.
    pub fn projections(&self) -> &[Projection] {
        &self.projections
    }

    /// Iterate over projection steps in order.
    pub fn iter_projections(&self) -> impl Iterator<Item = &Projection> + '_ {
        self.projections.iter()
    }

    /// True when the place names its base local without projections.
    pub fn is_direct(&self) -> bool {
        self.projections.is_empty()
    }

    /// A reborrow of the entire referent preserves its logical extent.
    pub(crate) fn is_whole_reborrow(&self) -> bool {
        matches!(
            self.projections.as_slice(),
            [Projection::Dereference]
                | [
                    Projection::Dereference,
                    Projection::Subslice {
                        start: None,
                        end: None
                    }
                ]
        )
    }

    /// One evaluated selection from a sequence local or its referent.
    /// Nested projections need an additional source identity.
    pub(crate) fn sequence_selection(&self) -> Option<&Projection> {
        let (selection, prefix) = self.projections.split_last()?;
        (matches!(prefix, [] | [Projection::Dereference])
            && matches!(
                selection,
                Projection::Index(_) | Projection::Subslice { .. }
            ))
        .then_some(selection)
    }

    /// Append one projection step.
    pub fn push_projection(&mut self, projection: Projection) {
        self.projections.push(projection);
    }
}

impl fmt::Display for Place {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let base = self.base.index();
        write!(f, "l{base}")?;
        for projection in &self.projections {
            match projection {
                Projection::Field(field) => {
                    let field = field.index();
                    write!(f, ".f{field}")?;
                }
                Projection::TupleField(index) => write!(f, ".{index}")?,
                Projection::VariantPayload(variant, index) => {
                    let variant = variant.index();
                    write!(f, ".v{variant}.{index}")?;
                }
                Projection::Dereference => write!(f, ".*")?,
                Projection::Index(local) => {
                    let local = local.index();
                    write!(f, "[l{local}]")?;
                }
                Projection::IndexCursor(local) => {
                    let local = local.index();
                    write!(f, "[l{local}]")?;
                }
                Projection::Subslice { start, end } => {
                    write!(f, "[")?;
                    if let Some(start) = start {
                        let start = start.index();
                        write!(f, "l{start}")?;
                    }
                    write!(f, "..")?;
                    if let Some(end) = end {
                        let end = end.index();
                        write!(f, "l{end}")?;
                    }
                    write!(f, "]")?;
                }
            }
        }
        Ok(())
    }
}

/// A prepared value consumed by an instruction.
///
/// Operands contain constants or whole locals. Reading a projected place is an
/// explicit `Copy`, `Move`, or `Borrow`; an operand never conceals that effect.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Operand {
    /// A constant-pool entry.
    Constant(ConstantId),
    /// A whole local.
    Local(LocalId),
}

impl Operand {
    /// Construct a constant operand.
    pub const fn constant(id: ConstantId) -> Self {
        Self::Constant(id)
    }

    /// Construct a local operand.
    pub const fn local(id: LocalId) -> Self {
        Self::Local(id)
    }

    /// Return the constant ID when this is a constant operand.
    pub const fn as_constant(self) -> Option<ConstantId> {
        match self {
            Operand::Constant(id) => Some(id),
            Operand::Local(_) => None,
        }
    }

    /// Return the local ID when this is a local operand.
    pub const fn as_local(self) -> Option<LocalId> {
        match self {
            Operand::Local(id) => Some(id),
            Operand::Constant(_) => None,
        }
    }
}

impl fmt::Display for Operand {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Operand::Constant(id) => {
                let id = id.index();
                write!(f, "c{id}")
            }
            Operand::Local(id) => {
                let id = id.index();
                write!(f, "l{id}")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn place_formatting_is_deterministic_and_uses_no_pointers() {
        let place = Place::new(
            LocalId::from_u32(2),
            vec![
                Projection::Field(FieldId::from_u32(1)),
                Projection::TupleField(3),
                Projection::VariantPayload(VariantId::from_u32(4), 0),
                Projection::Dereference,
                Projection::Index(LocalId::from_u32(5)),
                Projection::Subslice {
                    start: Some(LocalId::from_u32(6)),
                    end: Some(LocalId::from_u32(7)),
                },
            ],
        );

        let expected = "l2.f1.3.v4.0.*[l5][l6..l7]";
        assert_eq!(place.to_string(), expected);
        assert_eq!(place.to_string(), expected);
    }

    #[test]
    fn omitted_subslice_bounds_format_compactly() {
        let start_only = Place::new(
            LocalId::from_u32(1),
            vec![Projection::Subslice {
                start: Some(LocalId::from_u32(2)),
                end: None,
            }],
        );
        let end_only = Place::new(
            LocalId::from_u32(1),
            vec![Projection::Subslice {
                start: None,
                end: Some(LocalId::from_u32(3)),
            }],
        );
        let whole = Place::new(
            LocalId::from_u32(1),
            vec![Projection::Subslice {
                start: None,
                end: None,
            }],
        );

        assert_eq!(start_only.to_string(), "l1[l2..]");
        assert_eq!(end_only.to_string(), "l1[..l3]");
        assert_eq!(whole.to_string(), "l1[..]");
    }

    #[test]
    fn direct_places_and_operands_format_compactly() {
        let place = Place::direct(LocalId::from_u32(9));
        assert!(place.is_direct());
        assert_eq!(place.to_string(), "l9");
        assert_eq!(
            Operand::Local(LocalId::from_u32(9)).to_string(),
            Operand::local(LocalId::from_u32(9)).to_string()
        );
        assert_eq!(Operand::Constant(ConstantId::from_u32(3)).to_string(), "c3");
        assert_eq!(
            Operand::Local(LocalId::from_u32(1)).as_local(),
            Some(LocalId::from_u32(1))
        );
        assert_eq!(
            Operand::Constant(ConstantId::from_u32(1)).as_constant(),
            Some(ConstantId::from_u32(1))
        );
    }
}
