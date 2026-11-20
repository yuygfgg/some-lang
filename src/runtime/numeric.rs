//! Source-language numeric semantics for the concrete interpreter.
//!
//! This module is deliberately standalone. It does not use host behavior by
//! accident: every integer operation is checked, conversions follow the rules
//! fixed by `syntax-poc.md` Section 4, and every outcome is a value or a
//! structured numeric error. The machine maps these errors to source aborts.

use crate::mir::{BinaryOp, NumericType, UnaryOp};
use crate::types::{FloatType, IntType};

/// A structured numeric failure. The machine turns these into source aborts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NumericError {
    /// Checked integer arithmetic left the destination range.
    Overflow,
    /// Integer division or remainder by zero.
    DivisionByZero,
    /// A shift count was negative or not less than the operand width.
    InvalidShift,
    /// A floating value could not be represented by the target integer type.
    Conversion,
    /// The operation is not defined for the supplied operand types.
    Unsupported,
}

impl NumericError {
    /// A stable short description used in abort reasons and tests.
    pub const fn message(self) -> &'static str {
        match self {
            NumericError::Overflow => "integer overflow",
            NumericError::DivisionByZero => "division by zero",
            NumericError::InvalidShift => "invalid shift count",
            NumericError::Conversion => "conversion out of range",
            NumericError::Unsupported => "numeric operation is unsupported",
        }
    }
}

/// One concrete integer value with canonical low bits.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct IntegerValue {
    ty: IntType,
    bits: u64,
}

impl IntegerValue {
    /// Build a canonical integer value from raw bits.
    pub fn from_bits(ty: IntType, bits: u128) -> Self {
        Self {
            ty,
            bits: (bits as u64) & mask(ty),
        }
    }

    /// Build a canonical integer value from a mathematical integer.
    pub fn from_i128(ty: IntType, value: i128) -> Self {
        Self::from_bits(ty, value as u128)
    }

    /// Build a canonical integer value from an unsigned mathematical integer.
    pub fn from_u128(ty: IntType, value: u128) -> Self {
        Self::from_bits(ty, value)
    }

    /// The concrete integer type.
    pub const fn ty(self) -> IntType {
        self.ty
    }

    /// Canonical low bits.
    pub const fn bits(self) -> u64 {
        self.bits
    }

    /// Mathematical signed interpretation of the low bits.
    pub fn as_i128(self) -> i128 {
        if self.ty.is_signed() {
            let width = self.ty.width();
            let sign = 1u64 << (width - 1);
            if self.bits & sign != 0 {
                if width >= 64 {
                    (self.bits as i64) as i128
                } else {
                    ((self.bits | !mask(self.ty)) as i64) as i128
                }
            } else {
                self.bits as i128
            }
        } else {
            self.bits as i128
        }
    }

    /// Mathematical unsigned interpretation of the low bits.
    pub const fn as_u128(self) -> u128 {
        self.bits as u128
    }

    /// Return a copy with the same canonical bits and a new storage type.
    pub fn reinterpret(self, ty: IntType) -> Self {
        Self::from_bits(ty, self.bits as u128)
    }
}

/// One concrete floating value with its source type and raw bits.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FloatValue {
    ty: FloatType,
    bits: u64,
}

impl FloatValue {
    /// Build a binary32 value from a bit pattern (stored in the low 32 bits).
    pub const fn from_f32_bits(bits: u32) -> Self {
        Self {
            ty: FloatType::F32,
            bits: bits as u64,
        }
    }

    /// Build a binary64 value from a bit pattern.
    pub const fn from_f64_bits(bits: u64) -> Self {
        Self {
            ty: FloatType::F64,
            bits,
        }
    }

    /// Build a value from a host binary32 value.
    pub fn from_f32(value: f32) -> Self {
        Self::from_f32_bits(value.to_bits())
    }

    /// Build a value from a host binary64 value.
    pub fn from_f64(value: f64) -> Self {
        Self::from_f64_bits(value.to_bits())
    }

    /// The concrete floating type.
    pub const fn ty(self) -> FloatType {
        self.ty
    }

    /// Raw bits. Binary32 values keep their bits in the low 32 bits.
    pub const fn bits(self) -> u64 {
        self.bits
    }

    /// Interpret the bits as a host `f32`.
    pub fn to_f32(self) -> f32 {
        match self.ty {
            FloatType::F32 => f32::from_bits(self.bits as u32),
            FloatType::F64 => f64::from_bits(self.bits) as f32,
        }
    }

    /// Interpret the bits as a host `f64`.
    pub fn to_f64(self) -> f64 {
        match self.ty {
            FloatType::F32 => f32::from_bits(self.bits as u32) as f64,
            FloatType::F64 => f64::from_bits(self.bits),
        }
    }

    /// Rebuild with a different floating type, preserving the bit pattern.
    pub fn reinterpret(self, ty: FloatType) -> Self {
        match ty {
            FloatType::F32 => Self::from_f32_bits(self.bits as u32),
            FloatType::F64 => Self::from_f64_bits(self.bits),
        }
    }
}

/// A concrete numeric value: either an integer or a float.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NumericValue {
    /// An integer with canonical bits.
    Integer(IntegerValue),
    /// A floating value with raw IEEE bits.
    Float(FloatValue),
}

impl NumericValue {
    /// The MIR numeric type of this value.
    pub const fn numeric_type(self) -> NumericType {
        match self {
            NumericValue::Integer(value) => NumericType::Integer(value.ty()),
            NumericValue::Float(value) => NumericType::Float(value.ty()),
        }
    }
}

/// Width and signedness helpers for the frozen `IntType` vocabulary.
pub trait IntTypeExt {
    /// Width in bits. `usize` is the frozen 64-bit target width.
    fn width(self) -> u32;
    /// True for the signed integer types.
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
            *self,
            IntType::I8 | IntType::I16 | IntType::I32 | IntType::I64
        )
    }
}

fn mask(ty: IntType) -> u64 {
    let width = ty.width();
    if width >= 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    }
}

fn signed_min(ty: IntType) -> i128 {
    -(1i128 << (ty.width() - 1))
}

fn signed_max(ty: IntType) -> i128 {
    (1i128 << (ty.width() - 1)) - 1
}

fn unsigned_max(ty: IntType) -> u128 {
    if ty.width() >= 64 {
        u64::MAX as u128
    } else {
        (1u128 << ty.width()) - 1
    }
}

fn signed_in_range(ty: IntType, value: i128) -> Option<IntegerValue> {
    if value < signed_min(ty) || value > signed_max(ty) {
        None
    } else {
        Some(IntegerValue::from_i128(ty, value))
    }
}

fn unsigned_in_range(ty: IntType, value: u128) -> Option<IntegerValue> {
    if value > unsigned_max(ty) {
        None
    } else {
        Some(IntegerValue::from_u128(ty, value))
    }
}

/// Apply a unary operator to a numeric value.
pub fn unary(op: UnaryOp, value: NumericValue) -> Result<NumericValue, NumericError> {
    match (op, value) {
        (UnaryOp::Plus, value) => Ok(value),
        (UnaryOp::Neg, NumericValue::Integer(value)) => {
            if !value.ty().is_signed() {
                return Err(NumericError::Unsupported);
            }
            if value.as_i128() == signed_min(value.ty()) {
                return Err(NumericError::Overflow);
            }
            Ok(NumericValue::Integer(IntegerValue::from_i128(
                value.ty(),
                -value.as_i128(),
            )))
        }
        (UnaryOp::Neg, NumericValue::Float(value)) => {
            let negated = match value.ty() {
                FloatType::F32 => FloatValue::from_f32(-value.to_f32()),
                FloatType::F64 => FloatValue::from_f64(-value.to_f64()),
            };
            Ok(NumericValue::Float(negated))
        }
        (UnaryOp::BitNot, NumericValue::Integer(value)) => Ok(NumericValue::Integer(
            IntegerValue::from_bits(value.ty(), !value.bits() as u128),
        )),
        (UnaryOp::Not, _) | (UnaryOp::BitNot, _) => Err(NumericError::Unsupported),
    }
}

/// Apply a binary arithmetic, bitwise, or shift operator.
pub fn binary(
    op: BinaryOp,
    left: NumericValue,
    right: NumericValue,
) -> Result<NumericValue, NumericError> {
    match (left, right) {
        (NumericValue::Integer(left), NumericValue::Integer(right)) => {
            binary_integer(op, left, right).map(NumericValue::Integer)
        }
        (NumericValue::Float(left), NumericValue::Float(right)) => {
            binary_float(op, left, right).map(NumericValue::Float)
        }
        _ => Err(NumericError::Unsupported),
    }
}

fn binary_integer(
    op: BinaryOp,
    left: IntegerValue,
    right: IntegerValue,
) -> Result<IntegerValue, NumericError> {
    if left.ty() != right.ty() {
        return Err(NumericError::Unsupported);
    }
    let ty = left.ty();
    match op {
        BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => {
            if ty.is_signed() {
                let a = left.as_i128();
                let b = right.as_i128();
                let result = match op {
                    BinaryOp::Add => a.checked_add(b),
                    BinaryOp::Sub => a.checked_sub(b),
                    BinaryOp::Mul => a.checked_mul(b),
                    _ => unreachable!(),
                }
                .ok_or(NumericError::Overflow)?;
                signed_in_range(ty, result).ok_or(NumericError::Overflow)
            } else {
                let a = left.as_u128();
                let b = right.as_u128();
                let result = match op {
                    BinaryOp::Add => a.checked_add(b),
                    BinaryOp::Sub => a.checked_sub(b),
                    BinaryOp::Mul => a.checked_mul(b),
                    _ => unreachable!(),
                }
                .ok_or(NumericError::Overflow)?;
                unsigned_in_range(ty, result).ok_or(NumericError::Overflow)
            }
        }
        BinaryOp::Div | BinaryOp::Remainder => {
            if right.bits() == 0 {
                return Err(NumericError::DivisionByZero);
            }
            if ty.is_signed() {
                let a = left.as_i128();
                let b = right.as_i128();
                if a == signed_min(ty) && b == -1 {
                    return Err(NumericError::Overflow);
                }
                let result = if op == BinaryOp::Div { a / b } else { a % b };
                signed_in_range(ty, result).ok_or(NumericError::Overflow)
            } else {
                let a = left.as_u128();
                let b = right.as_u128();
                let result = if op == BinaryOp::Div { a / b } else { a % b };
                unsigned_in_range(ty, result).ok_or(NumericError::Overflow)
            }
        }
        BinaryOp::BitAnd => Ok(IntegerValue::from_bits(
            ty,
            (left.bits() & right.bits()) as u128,
        )),
        BinaryOp::BitXor => Ok(IntegerValue::from_bits(
            ty,
            (left.bits() ^ right.bits()) as u128,
        )),
        BinaryOp::BitOr => Ok(IntegerValue::from_bits(
            ty,
            (left.bits() | right.bits()) as u128,
        )),
        BinaryOp::Shl => {
            let shift = shift_count(right)?;
            if ty.is_signed() {
                let result = (left.as_i128() as u128) << shift;
                let result = result as i128;
                signed_in_range(ty, result).ok_or(NumericError::Overflow)
            } else {
                let result = left.as_u128() << shift;
                unsigned_in_range(ty, result).ok_or(NumericError::Overflow)
            }
        }
        BinaryOp::Shr => {
            let shift = shift_count(right)?;
            if ty.is_signed() {
                signed_in_range(ty, left.as_i128() >> shift).ok_or(NumericError::Overflow)
            } else {
                unsigned_in_range(ty, left.as_u128() >> shift).ok_or(NumericError::Overflow)
            }
        }
        BinaryOp::Eq | BinaryOp::Ne | BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
            Err(NumericError::Unsupported)
        }
    }
}

fn shift_count(right: IntegerValue) -> Result<u32, NumericError> {
    if right.ty().is_signed() && right.as_i128() < 0 {
        return Err(NumericError::InvalidShift);
    }
    let count = right.as_u128();
    if count >= right.ty().width() as u128 {
        return Err(NumericError::InvalidShift);
    }
    Ok(count as u32)
}

fn binary_float(
    op: BinaryOp,
    left: FloatValue,
    right: FloatValue,
) -> Result<FloatValue, NumericError> {
    if left.ty() != right.ty() {
        return Err(NumericError::Unsupported);
    }
    match op {
        BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div => match left.ty() {
            FloatType::F32 => {
                let a = left.to_f32();
                let b = right.to_f32();
                let result = match op {
                    BinaryOp::Add => a + b,
                    BinaryOp::Sub => a - b,
                    BinaryOp::Mul => a * b,
                    BinaryOp::Div => a / b,
                    _ => unreachable!(),
                };
                Ok(FloatValue::from_f32(result))
            }
            FloatType::F64 => {
                let a = left.to_f64();
                let b = right.to_f64();
                let result = match op {
                    BinaryOp::Add => a + b,
                    BinaryOp::Sub => a - b,
                    BinaryOp::Mul => a * b,
                    BinaryOp::Div => a / b,
                    _ => unreachable!(),
                };
                Ok(FloatValue::from_f64(result))
            }
        },
        _ => Err(NumericError::Unsupported),
    }
}

/// Compare two numeric values of the same concrete type.
pub fn compare(
    op: BinaryOp,
    left: NumericValue,
    right: NumericValue,
) -> Result<bool, NumericError> {
    match (left, right) {
        (NumericValue::Integer(left), NumericValue::Integer(right)) => {
            if left.ty() != right.ty() {
                return Err(NumericError::Unsupported);
            }
            let ordering = if left.ty().is_signed() {
                left.as_i128().cmp(&right.as_i128())
            } else {
                left.as_u128().cmp(&right.as_u128())
            };
            Ok(apply_ordering(op, ordering))
        }
        (NumericValue::Float(left), NumericValue::Float(right)) => {
            if left.ty() != right.ty() {
                return Err(NumericError::Unsupported);
            }
            let ordering = match left.ty() {
                FloatType::F32 => left.to_f32().partial_cmp(&right.to_f32()),
                FloatType::F64 => left.to_f64().partial_cmp(&right.to_f64()),
            };
            match op {
                BinaryOp::Eq => Ok(ordering == Some(std::cmp::Ordering::Equal)),
                BinaryOp::Ne => Ok(ordering != Some(std::cmp::Ordering::Equal)),
                BinaryOp::Lt => Ok(ordering == Some(std::cmp::Ordering::Less)),
                BinaryOp::Le => Ok(matches!(
                    ordering,
                    Some(std::cmp::Ordering::Less | std::cmp::Ordering::Equal)
                )),
                BinaryOp::Gt => Ok(ordering == Some(std::cmp::Ordering::Greater)),
                BinaryOp::Ge => Ok(matches!(
                    ordering,
                    Some(std::cmp::Ordering::Greater | std::cmp::Ordering::Equal)
                )),
                _ => Err(NumericError::Unsupported),
            }
        }
        _ => Err(NumericError::Unsupported),
    }
}

fn apply_ordering(op: BinaryOp, ordering: std::cmp::Ordering) -> bool {
    match op {
        BinaryOp::Eq => ordering == std::cmp::Ordering::Equal,
        BinaryOp::Ne => ordering != std::cmp::Ordering::Equal,
        BinaryOp::Lt => ordering == std::cmp::Ordering::Less,
        BinaryOp::Le => ordering != std::cmp::Ordering::Greater,
        BinaryOp::Gt => ordering == std::cmp::Ordering::Greater,
        BinaryOp::Ge => ordering != std::cmp::Ordering::Less,
        _ => false,
    }
}

/// Convert a numeric value to a concrete target type.
pub fn convert(value: NumericValue, target: NumericType) -> Result<NumericValue, NumericError> {
    match (value, target) {
        (NumericValue::Integer(value), NumericType::Integer(target)) => {
            convert_integer(value, target).map(NumericValue::Integer)
        }
        (NumericValue::Integer(value), NumericType::Float(target)) => {
            Ok(NumericValue::Float(integer_to_float(value, target)))
        }
        (NumericValue::Float(value), NumericType::Integer(target)) => {
            convert_float_to_integer(value, target).map(NumericValue::Integer)
        }
        (NumericValue::Float(value), NumericType::Float(target)) => {
            Ok(NumericValue::Float(convert_float(value, target)))
        }
    }
}

fn convert_integer(value: IntegerValue, target: IntType) -> Result<IntegerValue, NumericError> {
    if value.ty() == target {
        return Ok(IntegerValue::from_bits(target, value.bits() as u128));
    }
    match (value.ty().is_signed(), target.is_signed()) {
        (true, true) => signed_in_range(target, value.as_i128()).ok_or(NumericError::Conversion),
        (true, false) => {
            let mathematical = value.as_i128();
            if mathematical < 0 {
                Err(NumericError::Conversion)
            } else {
                unsigned_in_range(target, mathematical as u128).ok_or(NumericError::Conversion)
            }
        }
        (false, true) => {
            let mathematical = value.as_u128();
            signed_in_range(target, mathematical as i128).ok_or(NumericError::Conversion)
        }
        (false, false) => {
            unsigned_in_range(target, value.as_u128()).ok_or(NumericError::Conversion)
        }
    }
}

fn integer_to_float(value: IntegerValue, target: FloatType) -> FloatValue {
    match target {
        FloatType::F32 => {
            let result = if value.ty().is_signed() {
                value.as_i128() as f32
            } else {
                value.as_u128() as u64 as f32
            };
            FloatValue::from_f32(result)
        }
        FloatType::F64 => {
            let result = if value.ty().is_signed() {
                value.as_i128() as f64
            } else {
                value.as_u128() as u64 as f64
            };
            FloatValue::from_f64(result)
        }
    }
}

fn convert_float_to_integer(
    value: FloatValue,
    target: IntType,
) -> Result<IntegerValue, NumericError> {
    let source = value.to_f64();
    if !source.is_finite() {
        return Err(NumericError::Conversion);
    }
    let truncated = source.trunc();
    let width = target.width();
    if target.is_signed() {
        let limit = 2f64.powi(width as i32 - 1);
        if truncated >= limit || truncated < -limit {
            return Err(NumericError::Conversion);
        }
        Ok(IntegerValue::from_i128(target, truncated as i128))
    } else {
        let limit = 2f64.powi(width as i32);
        if truncated < 0.0 || truncated >= limit {
            return Err(NumericError::Conversion);
        }
        Ok(IntegerValue::from_u128(target, truncated as u128))
    }
}

fn convert_float(value: FloatValue, target: FloatType) -> FloatValue {
    match (value.ty(), target) {
        (FloatType::F32, FloatType::F32) => FloatValue::from_f32_bits(value.bits() as u32),
        (FloatType::F64, FloatType::F64) => FloatValue::from_f64_bits(value.bits()),
        (FloatType::F32, FloatType::F64) => FloatValue::from_f64(value.to_f32() as f64),
        (FloatType::F64, FloatType::F32) => FloatValue::from_f32(value.to_f64() as f32),
    }
}
