//! Type representation and deterministic interning.
//!
//! M0 freezes the shape of types and the interner contract. Inference,
//! declaration resolution, and substitution rules belong to later milestones.

pub mod definitions;
pub mod infer;
pub mod interner;
#[path = "../prelude/mod.rs"]
pub mod prelude;
pub mod properties;

pub use definitions::{
    resolve_ast_type, BuiltinType, CollectOutcome, CollectResult, DeclaredSignature,
    DeclaredSignatures, Definitions, FieldDef, GenericParam as DeclGenericParam, GenericScope,
    ParamDef, SymbolTable, TypeDef, TypeDefKind, ValueDef, ValueKind, VariantDef,
};
pub use infer::{
    ArgumentConvention, Constraint, ExpectedSource, FieldSymbol, FloatLiteralInfo,
    IncompleteReason, InferError, InferenceError, InferenceIncomplete, InferenceLimits,
    InferenceResult, IntegerLiteralInfo, LiteralInfo, NumericAdmission, NumericType,
    NumericTypeKind, ReadMode, RequestKey, ResolvedRequest, TypeInference, TypeRequest, TypeTerm,
    VarOrigin,
};
pub use interner::{CallableSignature, CallableSignatures, TypeInterner, TypeSubstitution};
pub use properties::{
    as_callable, as_generator_frame, as_numeric, as_reference, as_slice, field_by_index,
    field_by_name, field_type, generic_arity, is_copyable_shape, is_standalone_slice,
    iterator_source_item, nominal_info, substitute_field_type, type_requires_cleanup,
    variant_by_name, variant_name, variant_payload, well_formed, IteratorKind, NominalInfo,
    NumericCategory, PropertyError,
};

use crate::ids::{BodyId, CallableSignatureId, GenericParamId, TypeDefId, TypeId};

/// The canonical resolved-type shape from the implementation plan.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TypeKind {
    Bool,
    Void,
    Never,
    Integer(IntType),
    Float(FloatType),
    Tuple(Vec<TypeId>),
    InlineArray {
        element: TypeId,
        length: u64,
    },
    Slice {
        element: TypeId,
    },
    Reference {
        mode: RefMode,
        target: TypeId,
    },
    Nominal {
        definition: TypeDefId,
        arguments: Vec<TypeId>,
    },
    Function(CallableSignatureId),
    Closure {
        body: BodyId,
        arguments: Vec<TypeId>,
        vacancies: Vec<bool>,
    },
    GeneratorFrame {
        body: BodyId,
        arguments: Vec<TypeId>,
    },
    Parameter(GenericParamId),
    Internal(InternalType),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IntType {
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    Usize,
}

/// Width and signedness of a source integer on the frozen target.
pub trait IntTypeExt {
    fn width(self) -> u32;
    fn is_signed(&self) -> bool;
}

impl IntTypeExt for IntType {
    fn width(self) -> u32 {
        match self {
            IntType::I8 | IntType::U8 => 8,
            IntType::I16 | IntType::U16 => 16,
            IntType::I32 | IntType::U32 => 32,
            IntType::I64 | IntType::U64 | IntType::Usize => 64,
        }
    }

    fn is_signed(&self) -> bool {
        matches!(
            self,
            IntType::I8 | IntType::I16 | IntType::I32 | IntType::I64
        )
    }
}

impl IntType {
    /// Interpret the low bits of a source integer as a mathematical value.
    pub fn decode_bits(self, bits: u128) -> i128 {
        let modulus = 1i128 << self.width();
        let value = (bits & (modulus - 1) as u128) as i128;
        if self.is_signed() && value >= modulus / 2 {
            value - modulus
        } else {
            value
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FloatType {
    F32,
    F64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RefMode {
    Shared,
    Exclusive,
}

/// Compiler-internal types with a fixed open set.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum InternalType {
    PlaceHandle,
    IteratorState,
    /// A callable environment package transported through a closure body's
    /// hidden first parameter and a callable call's hidden first argument.
    CallableEnvironment,
    Opaque,
}

/// Parameter passing convention recorded with callable signatures.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ParameterContract {
    pub passing_type: TypeId,
    pub permits_vacancy_on_error: bool,
}
