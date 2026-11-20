//! Typed integer identifiers and source metadata.
//!
//! Every identity domain has a distinct newtype. Two IDs from different
//! domains cannot be substituted for one another even when their backing
//! integer is the same. Source, declaration, code, type, schema, origin, and
//! solver IDs are backed by `u32`; runtime instance IDs are backed by `u64` and
//! are never reused.

use std::fmt;
use std::marker::PhantomData;

/// The common contract implemented by every typed identifier.
///
/// This is the only indexing trait in the crate. `Arena` and `IdCounter` are
/// both parameterized by it.
pub trait Idx:
    Copy + Clone + Eq + Ord + std::hash::Hash + fmt::Debug + fmt::Display + 'static
{
    /// Human-readable domain name, used in diagnostics and `Display`.
    const KIND: &'static str;
    /// Largest raw value this domain can represent.
    const MAX_RAW: u64;

    /// Construct an ID from raw storage.
    ///
    /// Callers must already have checked that `raw <= MAX_RAW`. The checked
    /// constructors are `IdCounter::alloc` and the inherent `from_u32` /
    /// `from_u64` methods on each concrete type.
    fn from_raw(raw: u64) -> Self;
    /// Return the raw backing value.
    fn raw(self) -> u64;
    /// Usize index for dense arenas; the PoC targets 64-bit `usize`.
    fn index(self) -> usize {
        self.raw() as usize
    }
}

/// Reported when an ID domain exhausts its backing integer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IdOverflow {
    kind: &'static str,
}

impl IdOverflow {
    pub const fn new(kind: &'static str) -> Self {
        Self { kind }
    }

    pub const fn kind(&self) -> &'static str {
        self.kind
    }
}

impl fmt::Display for IdOverflow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "identifier space exhausted for {}", self.kind)
    }
}

impl std::error::Error for IdOverflow {}

/// Deterministic allocator for one ID domain.
///
/// Allocation starts at zero by default. `with_start` exists for tests and for
/// resuming an arena from a supplied counter. The counter itself uses `u128`
/// so it can represent "one past `u64::MAX`" and report overflow instead of
/// wrapping.
#[derive(Debug, Clone)]
pub struct IdCounter<I: Idx> {
    next: u128,
    marker: PhantomData<fn() -> I>,
}

impl<I: Idx> IdCounter<I> {
    pub const fn new() -> Self {
        Self {
            next: 0,
            marker: PhantomData,
        }
    }

    pub const fn with_start(next: u64) -> Self {
        Self {
            next: next as u128,
            marker: PhantomData,
        }
    }

    /// The raw value that the next successful `alloc` will return.
    pub const fn next_raw(&self) -> u128 {
        self.next
    }

    /// Allocate the next ID, or report domain exhaustion.
    pub fn alloc(&mut self) -> Result<I, IdOverflow> {
        if self.next > u128::from(I::MAX_RAW) {
            return Err(IdOverflow::new(I::KIND));
        }
        let raw = self.next as u64;
        self.next += 1;
        Ok(I::from_raw(raw))
    }
}

impl<I: Idx> Default for IdCounter<I> {
    fn default() -> Self {
        Self::new()
    }
}

macro_rules! define_u32_id {
    ($(#[$meta:meta])* $name:ident) => {
        $(#[$meta])*
        #[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(u32);

        impl $name {
            pub const fn from_u32(raw: u32) -> Self {
                Self(raw)
            }

            pub const fn from_u64(raw: u64) -> Option<Self> {
                if raw <= u32::MAX as u64 {
                    Some(Self(raw as u32))
                } else {
                    None
                }
            }

            pub const fn index(self) -> usize {
                self.0 as usize
            }

            pub const fn raw_u64(self) -> u64 {
                self.0 as u64
            }
        }

        impl Idx for $name {
            const KIND: &'static str = stringify!($name);
            const MAX_RAW: u64 = u32::MAX as u64;

            fn from_raw(raw: u64) -> Self {
                Self(raw as u32)
            }

            fn raw(self) -> u64 {
                self.0 as u64
            }
        }

        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "{}({})", <Self as Idx>::KIND, self.0)
            }
        }

        impl fmt::Debug for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "{}({})", <Self as Idx>::KIND, self.0)
            }
        }
    };
}

macro_rules! define_u64_id {
    ($(#[$meta:meta])* $name:ident) => {
        $(#[$meta])*
        #[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(u64);

        impl $name {
            pub const fn from_u64(raw: u64) -> Self {
                Self(raw)
            }

            pub const fn from_u32(raw: u32) -> Self {
                Self(raw as u64)
            }

            pub const fn index(self) -> usize {
                self.0 as usize
            }

            pub const fn raw_u64(self) -> u64 {
                self.0
            }
        }

        impl Idx for $name {
            const KIND: &'static str = stringify!($name);
            const MAX_RAW: u64 = u64::MAX;

            fn from_raw(raw: u64) -> Self {
                Self(raw)
            }

            fn raw(self) -> u64 {
                self.0
            }
        }

        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "{}({})", <Self as Idx>::KIND, self.0)
            }
        }

        impl fmt::Debug for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "{}({})", <Self as Idx>::KIND, self.0)
            }
        }
    };
}

// Source identities.
define_u32_id!(FileId);
define_u32_id!(SymbolId);

// Declaration identities.
define_u32_id!(DefId);
define_u32_id!(TypeDefId);
define_u32_id!(FieldId);
define_u32_id!(VariantId);
define_u32_id!(SignatureId);
define_u32_id!(CallableSignatureId);
define_u32_id!(GenericParamId);
define_u32_id!(IntrinsicId);

// Code identities. Body IDs are global; the rest require a body.
define_u32_id!(BodyId);
define_u32_id!(BlockId);
define_u32_id!(LocalId);
define_u32_id!(PlaceId);
define_u32_id!(ScopeId);
define_u32_id!(CallSiteId);
define_u32_id!(ConstantId);
define_u32_id!(CleanupSetId);

// Type identities. Interned types and inference variables are distinct.
define_u32_id!(TypeId);
define_u32_id!(TypeVarId);

// Fixed schema identities.
define_u32_id!(SchemaId);
define_u32_id!(SlotId);
define_u32_id!(BoundaryPortId);
define_u32_id!(SelectionId);

// Reserved resource roles.
define_u32_id!(StorageRoleId);
define_u32_id!(AllocationRoleId);
define_u32_id!(LoanRoleId);
define_u32_id!(DomainPortId);

// Fixed creation sites and boundary ports.
define_u32_id!(StorageOriginId);
define_u32_id!(LoanOriginId);
define_u32_id!(DomainOriginId);
define_u32_id!(GroupOriginId);

// Fixed observation labels.
define_u32_id!(ObservationId);
define_u32_id!(ImplementationId);
define_u32_id!(FrameStateId);

// Interned solver entries.
define_u32_id!(ContextId);
define_u32_id!(WaiterId);
define_u32_id!(BoundaryMapId);

// Concrete runtime instances. These are non-reused `u64` counters.
define_u64_id!(CellId);
define_u64_id!(AllocationId);
define_u64_id!(LoanInstanceId);
define_u64_id!(PermissionId);
define_u64_id!(DomainInstanceId);
define_u64_id!(GroupInstanceId);
define_u64_id!(ActivationId);

impl FileId {
    /// Reserved synthetic file used by diagnostics that have no source span.
    ///
    /// `IdCounter<FileId>` is still capable of allocating this value, but a
    /// compilation with four billion files is outside the PoC. Real source
    /// files should always be obtained from `SourceMap::add_file`.
    pub const INVALID: FileId = FileId(u32::MAX);

    pub const fn is_valid(self) -> bool {
        self.0 != u32::MAX
    }
}

/// A half-open UTF-8 byte range in one source file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Span {
    pub file: FileId,
    pub start: u32,
    pub end: u32,
}

impl Span {
    pub const fn new(file: FileId, start: u32, end: u32) -> Self {
        Self { file, start, end }
    }

    pub const fn empty(file: FileId, at: u32) -> Self {
        Self {
            file,
            start: at,
            end: at,
        }
    }

    /// A span for a driver diagnostic that is not attached to source text.
    pub const fn synthetic() -> Self {
        Self {
            file: FileId::INVALID,
            start: 0,
            end: 0,
        }
    }

    pub const fn is_synthetic(self) -> bool {
        !self.file.is_valid()
    }

    pub const fn len(self) -> u32 {
        self.end.saturating_sub(self.start)
    }

    pub const fn is_empty(self) -> bool {
        self.start == self.end
    }
}

/// A primary source location plus an optional generated-from location.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SourceRef {
    pub primary: Span,
    pub generated_from: Option<Span>,
}

impl SourceRef {
    pub const fn new(primary: Span) -> Self {
        Self {
            primary,
            generated_from: None,
        }
    }

    pub const fn with_origin(primary: Span, generated_from: Span) -> Self {
        Self {
            primary,
            generated_from: Some(generated_from),
        }
    }
}

/// A stable point inside a MIR body.
///
/// `operation == block.operations.len()` names the block terminator.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProgramPoint {
    pub block: BlockId,
    pub operation: u32,
}

impl ProgramPoint {
    pub const fn new(block: BlockId, operation: u32) -> Self {
        Self { block, operation }
    }

    pub const fn terminator(block: BlockId, operation_count: u32) -> Self {
        Self {
            block,
            operation: operation_count,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn counters_are_deterministic_and_checked() {
        let mut counter = IdCounter::<FileId>::new();
        assert_eq!(counter.alloc().unwrap(), FileId::from_u32(0));
        assert_eq!(counter.alloc().unwrap(), FileId::from_u32(1));
        assert_eq!(counter.next_raw(), 2);
    }

    #[test]
    fn u32_counter_reports_overflow_after_last_value() {
        let mut counter = IdCounter::<FileId>::with_start(u64::from(u32::MAX));
        assert_eq!(counter.alloc().unwrap(), FileId::from_u32(u32::MAX));
        let err = counter.alloc().unwrap_err();
        assert_eq!(err.kind(), "FileId");
        assert_eq!(counter.next_raw(), u128::from(u32::MAX) + 1);
    }

    #[test]
    fn runtime_ids_are_u64_backed() {
        let mut alloc = IdCounter::<CellId>::new();
        assert_eq!(alloc.alloc().unwrap(), CellId::from_u64(0));
        assert_eq!(CellId::from_u64(u64::MAX).raw_u64(), u64::MAX);
    }

    #[test]
    fn span_is_half_open() {
        let file = FileId::from_u32(3);
        let span = Span::new(file, 4, 9);
        assert_eq!(span.len(), 5);
        assert!(!span.is_empty());
        assert!(Span::empty(file, 4).is_empty());
    }
}
