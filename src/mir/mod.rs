//! Non-SSA MIR: draft and typed bodies, places, constants, frames, source
//! lowering, verification, and read-only visitors.
//!
//! [`TypedBody`] is the final shared data contract. [`DraftBody`] carries type
//! terms and compact unresolved requests from source lowering.
//!
//! [`lower_program`] lowers source bodies into a [`DraftProgram`].

mod assumption;
pub mod body;
pub(crate) mod call_results;
pub mod draft;
pub mod finalize;
pub mod frames;
mod liveness;
pub mod lower;
pub mod patterns;
pub mod place;
mod saved_place;
pub(crate) mod symbolic;
pub mod verify;
pub mod visit;

use std::collections::BTreeMap;
use std::fmt;

use crate::ids::{IdCounter, IdOverflow, Idx, TypeId};
use crate::types::{FloatLiteralInfo, FloatType};

pub use crate::ids::{CleanupSetId, ConstantId, FieldId, IntrinsicId, VariantId};
pub use body::*;
pub use draft::*;
pub use finalize::{finalize_program, FinalizeOutput};
pub use frames::*;
pub use lower::{lower_program, LowerOutput, DEFAULT_MAX_LOWER_DEPTH};
pub use place::*;
pub use verify::{verify_body, verify_body_result, verify_program, VerifyContext};
pub use visit::{
    flow_order, successors, visit_body_operands, visit_body_operations, visit_body_places,
    visit_body_terminators, visit_operands, visit_places, visit_terminator_operands,
    visit_terminator_places, OperationRef,
};

/// One program-lifetime constant value.
///
/// Integer `bits` is the value's raw bit pattern. Signed types use their
/// two's-complement representation; unsigned types use their ordinary value.
/// Floating constants preserve the IEEE bit pattern so NaN payloads and signed
/// zero remain observable. Byte strings reference immutable storage owned by
/// the [`ConstantPool`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Constant {
    /// An integer bit pattern with its concrete type.
    Int { ty: TypeId, bits: u128 },
    /// A Boolean value.
    Bool(bool),
    /// A binary32 value stored as raw bits.
    Float32Bits(u32),
    /// A binary64 value stored as raw bits.
    Float64Bits(u64),
    /// The unit value.
    Unit,
    /// Immutable program-lifetime bytes identified by pool storage index.
    ByteString { storage: u32 },
}

impl Constant {
    /// The type of a constant in a finalized program.
    pub fn type_id(&self, types: &crate::types::interner::TypeInterner) -> Option<TypeId> {
        use crate::types::{IntType, RefMode, TypeKind};
        let kind = match self {
            Self::Int { ty, .. } => return Some(*ty),
            Self::Bool(_) => TypeKind::Bool,
            Self::Float32Bits(_) => TypeKind::Float(FloatType::F32),
            Self::Float64Bits(_) => TypeKind::Float(FloatType::F64),
            Self::Unit => TypeKind::Void,
            Self::ByteString { .. } => {
                let element = types.id_of(&TypeKind::Integer(IntType::U8))?;
                let target = types.id_of(&TypeKind::Slice { element })?;
                TypeKind::Reference {
                    mode: RefMode::Shared,
                    target,
                }
            }
        };
        types.id_of(&kind)
    }
}

/// Errors produced while allocating constants.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConstantPoolError {
    /// The constant ID domain exhausted its `u32` space.
    IdOverflow(IdOverflow),
    /// The byte-string storage index exceeded its `u32` space.
    ByteStringIndexOverflow,
}

impl fmt::Display for ConstantPoolError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ConstantPoolError::IdOverflow(error) => write!(f, "{error}"),
            ConstantPoolError::ByteStringIndexOverflow => {
                f.write_str("constant byte-string storage exhausted its u32 index space")
            }
        }
    }
}

impl std::error::Error for ConstantPoolError {}

impl From<IdOverflow> for ConstantPoolError {
    fn from(value: IdOverflow) -> Self {
        Self::IdOverflow(value)
    }
}

/// Deterministic constant storage with program-lifetime byte strings.
///
/// Constants are interned by value. IDs are assigned in first-allocation order,
/// which is stable for a fixed construction sequence.
#[derive(Debug, Clone, Default)]
pub struct ConstantPool {
    values: Vec<Constant>,
    lookup: BTreeMap<Constant, ConstantId>,
    byte_strings: Vec<Vec<u8>>,
    byte_lookup: BTreeMap<Vec<u8>, u32>,
    counter: IdCounter<ConstantId>,
}

impl ConstantPool {
    /// Create an empty constant pool.
    pub fn new() -> Self {
        Self {
            values: Vec::new(),
            lookup: BTreeMap::new(),
            byte_strings: Vec::new(),
            byte_lookup: BTreeMap::new(),
            counter: IdCounter::new(),
        }
    }

    /// Intern an already-built constant value.
    pub fn alloc(&mut self, constant: Constant) -> Result<ConstantId, ConstantPoolError> {
        self.insert_unique(constant)
    }

    /// Intern an integer bit pattern with its concrete type.
    pub fn int(&mut self, ty: TypeId, bits: u128) -> Result<ConstantId, ConstantPoolError> {
        self.insert_unique(Constant::Int { ty, bits })
    }

    /// Intern a Boolean constant.
    pub fn bool(&mut self, value: bool) -> Result<ConstantId, ConstantPoolError> {
        self.insert_unique(Constant::Bool(value))
    }

    /// Intern a binary32 bit pattern.
    pub fn f32_bits(&mut self, bits: u32) -> Result<ConstantId, ConstantPoolError> {
        self.insert_unique(Constant::Float32Bits(bits))
    }

    /// Intern a binary64 bit pattern.
    pub fn f64_bits(&mut self, bits: u64) -> Result<ConstantId, ConstantPoolError> {
        self.insert_unique(Constant::Float64Bits(bits))
    }

    fn float_literal(
        &mut self,
        kind: FloatType,
        literal: FloatLiteralInfo,
    ) -> Result<ConstantId, ConstantPoolError> {
        match kind {
            FloatType::F32 => self.f32_bits(literal.f32_bits),
            FloatType::F64 => self.f64_bits(literal.f64_bits),
        }
    }

    /// Intern the unit constant.
    pub fn unit(&mut self) -> Result<ConstantId, ConstantPoolError> {
        self.insert_unique(Constant::Unit)
    }

    /// Intern immutable bytes for an `&[u8]` literal.
    pub fn byte_string(&mut self, bytes: &[u8]) -> Result<ConstantId, ConstantPoolError> {
        if let Some(&storage) = self.byte_lookup.get(bytes) {
            return self.insert_unique(Constant::ByteString { storage });
        }

        let storage = u32::try_from(self.byte_strings.len())
            .map_err(|_| ConstantPoolError::ByteStringIndexOverflow)?;
        self.ensure_capacity()?;
        self.byte_strings.push(bytes.to_vec());
        self.byte_lookup.insert(bytes.to_vec(), storage);

        match self.insert_unique(Constant::ByteString { storage }) {
            Ok(id) => Ok(id),
            Err(error) => {
                self.byte_strings.pop();
                self.byte_lookup.remove(bytes);
                Err(error)
            }
        }
    }

    /// Resolve a constant value.
    pub fn get(&self, id: ConstantId) -> Option<&Constant> {
        self.values.get(id.index())
    }

    /// Resolve the bytes of a byte-string constant.
    pub fn bytes(&self, id: ConstantId) -> Option<&[u8]> {
        match self.get(id)? {
            Constant::ByteString { storage } => {
                self.byte_strings.get(*storage as usize).map(Vec::as_slice)
            }
            _ => None,
        }
    }

    pub(crate) fn has_byte_strings(&self) -> bool {
        !self.byte_strings.is_empty()
    }

    /// The number of stored constants.
    pub fn len(&self) -> usize {
        self.values.len()
    }

    /// True when no constant is stored.
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    /// Iterate constants in allocation order.
    pub fn iter(&self) -> impl Iterator<Item = (ConstantId, &Constant)> + '_ {
        let base = 0_u64;
        self.values
            .iter()
            .enumerate()
            .map(move |(index, value)| (ConstantId::from_raw(base + index as u64), value))
    }

    fn ensure_capacity(&self) -> Result<(), ConstantPoolError> {
        if self.counter.next_raw() > u128::from(ConstantId::MAX_RAW) {
            Err(ConstantPoolError::IdOverflow(IdOverflow::new(
                ConstantId::KIND,
            )))
        } else {
            Ok(())
        }
    }

    fn insert_unique(&mut self, constant: Constant) -> Result<ConstantId, ConstantPoolError> {
        if let Some(id) = self.lookup.get(&constant) {
            return Ok(*id);
        }
        self.ensure_capacity()?;
        let id = self.counter.alloc()?;
        self.values.push(constant.clone());
        self.lookup.insert(constant, id);
        Ok(id)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::TypeId;

    #[test]
    fn constants_are_interned_and_byte_strings_are_stable() {
        let mut pool = ConstantPool::new();
        let int_a = pool.int(TypeId::from_u32(6), 42).unwrap();
        let int_b = pool.int(TypeId::from_u32(6), 42).unwrap();
        let bool_id = pool.bool(true).unwrap();
        let unit = pool.unit().unwrap();
        let f32_a = pool.f32_bits(0x3f80_0000).unwrap();
        let f64_a = pool.f64_bits(0x3ff0_0000_0000_0000).unwrap();
        let bytes_a = pool.byte_string(b"hello").unwrap();
        let bytes_b = pool.byte_string(b"hello").unwrap();
        let bytes_c = pool.byte_string(b"world").unwrap();

        assert_eq!(int_a, int_b);
        assert_eq!(bytes_a, bytes_b);
        assert_ne!(bytes_a, bytes_c);
        assert_eq!(pool.bytes(bytes_a), Some(&b"hello"[..]));
        assert_eq!(pool.bytes(int_a), None);
        assert_eq!(
            pool.get(int_a),
            Some(&Constant::Int {
                ty: TypeId::from_u32(6),
                bits: 42
            })
        );
        assert_eq!(pool.get(bool_id), Some(&Constant::Bool(true)));
        assert_eq!(pool.get(unit), Some(&Constant::Unit));
        assert_eq!(pool.get(f32_a), Some(&Constant::Float32Bits(0x3f80_0000)));
        assert_eq!(
            pool.get(f64_a),
            Some(&Constant::Float64Bits(0x3ff0_0000_0000_0000))
        );
        assert_eq!(pool.len(), 7);
    }
}
