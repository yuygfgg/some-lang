//! Numeric-semantics tests for `runtime::numeric`.
//!
//! These tests exercise the public concrete numeric API directly. No machine
//! execution is required, but the same functions are used by `Machine`.

use some_lang::mir::{BinaryOp, NumericType, UnaryOp};
use some_lang::runtime::numeric::{self, FloatValue, IntegerValue, NumericError, NumericValue};
use some_lang::types::{FloatType, IntType};

fn int(ty: IntType, value: i128) -> NumericValue {
    NumericValue::Integer(IntegerValue::from_i128(ty, value))
}

fn uint(ty: IntType, value: u128) -> NumericValue {
    NumericValue::Integer(IntegerValue::from_u128(ty, value))
}

fn float64(value: f64) -> NumericValue {
    NumericValue::Float(FloatValue::from_f64(value))
}

fn float32(value: f32) -> NumericValue {
    NumericValue::Float(FloatValue::from_f32(value))
}

fn as_int(value: NumericValue) -> IntegerValue {
    match value {
        NumericValue::Integer(value) => value,
        NumericValue::Float(_) => panic!("expected an integer"),
    }
}

fn as_float(value: NumericValue) -> FloatValue {
    match value {
        NumericValue::Float(value) => value,
        NumericValue::Integer(_) => panic!("expected a float"),
    }
}

fn op(op: BinaryOp, left: NumericValue, right: NumericValue) -> NumericValue {
    numeric::binary(op, left, right).expect("numeric operation should succeed")
}

fn convert(value: NumericValue, target: NumericType) -> NumericValue {
    numeric::convert(value, target).expect("numeric conversion should succeed")
}

#[test]
fn integer_arithmetic_boundaries_are_checked() {
    for (ty, min, max) in [
        (IntType::I8, -128, 127),
        (IntType::I16, -32768, 32767),
        (IntType::I32, -2_147_483_648, 2_147_483_647),
        (IntType::I64, i64::MIN as i128, i64::MAX as i128),
    ] {
        assert_eq!(
            numeric::binary(BinaryOp::Add, int(ty, max), int(ty, 1)),
            Err(NumericError::Overflow)
        );
        assert_eq!(
            numeric::binary(BinaryOp::Add, int(ty, min), int(ty, -1)),
            Err(NumericError::Overflow)
        );
        assert_eq!(
            numeric::binary(BinaryOp::Sub, int(ty, min), int(ty, 1)),
            Err(NumericError::Overflow)
        );
        assert_eq!(
            numeric::binary(BinaryOp::Mul, int(ty, min), int(ty, -1)),
            Err(NumericError::Overflow)
        );
        assert_eq!(
            numeric::binary(BinaryOp::Div, int(ty, min), int(ty, -1)),
            Err(NumericError::Overflow)
        );
        assert_eq!(
            numeric::binary(BinaryOp::Remainder, int(ty, min), int(ty, -1)),
            Err(NumericError::Overflow)
        );
    }

    assert_eq!(
        numeric::binary(BinaryOp::Add, int(IntType::I8, 127), int(IntType::I8, 1)),
        Err(NumericError::Overflow)
    );
    assert_eq!(
        numeric::binary(BinaryOp::Add, uint(IntType::U8, 255), uint(IntType::U8, 1)),
        Err(NumericError::Overflow)
    );
    assert_eq!(
        numeric::binary(
            BinaryOp::Add,
            uint(IntType::U64, u64::MAX as u128),
            uint(IntType::U64, 1)
        ),
        Err(NumericError::Overflow)
    );
    assert_eq!(
        numeric::binary(
            BinaryOp::Sub,
            uint(IntType::Usize, 0),
            uint(IntType::Usize, 1)
        ),
        Err(NumericError::Overflow)
    );
    assert_eq!(
        numeric::binary(
            BinaryOp::Mul,
            int(IntType::I64, i64::MIN as i128),
            int(IntType::I64, -1)
        ),
        Err(NumericError::Overflow)
    );
}

#[test]
fn signed_division_truncates_toward_zero_and_zero_divisors_abort() {
    assert_eq!(
        as_int(op(
            BinaryOp::Div,
            int(IntType::I64, 7),
            int(IntType::I64, 2)
        ))
        .as_i128(),
        3
    );
    assert_eq!(
        as_int(op(
            BinaryOp::Div,
            int(IntType::I64, -7),
            int(IntType::I64, 2)
        ))
        .as_i128(),
        -3
    );
    assert_eq!(
        as_int(op(
            BinaryOp::Remainder,
            int(IntType::I64, -7),
            int(IntType::I64, 2)
        ))
        .as_i128(),
        -1
    );
    assert_eq!(
        numeric::binary(BinaryOp::Div, int(IntType::I64, 1), int(IntType::I64, 0)),
        Err(NumericError::DivisionByZero)
    );
    assert_eq!(
        numeric::binary(
            BinaryOp::Remainder,
            uint(IntType::U8, 1),
            uint(IntType::U8, 0)
        ),
        Err(NumericError::DivisionByZero)
    );
}

#[test]
fn shifts_check_counts_and_use_arithmetic_right_shift() {
    assert_eq!(
        as_int(op(BinaryOp::Shl, uint(IntType::U8, 1), int(IntType::U8, 7))).bits(),
        0x80
    );
    assert_eq!(
        numeric::binary(BinaryOp::Shl, int(IntType::I8, 1), int(IntType::I8, 7)),
        Err(NumericError::Overflow)
    );
    assert_eq!(
        as_int(op(BinaryOp::Shl, int(IntType::I8, -1), int(IntType::I8, 7))).as_i128(),
        -128
    );
    assert_eq!(
        as_int(op(BinaryOp::Shr, int(IntType::I8, -1), int(IntType::I8, 1))).as_i128(),
        -1
    );
    assert_eq!(
        as_int(op(
            BinaryOp::Shr,
            uint(IntType::U8, 0x80),
            int(IntType::U8, 1)
        ))
        .bits(),
        0x40
    );
    assert_eq!(
        numeric::binary(BinaryOp::Shl, uint(IntType::U8, 1), int(IntType::U8, 8)),
        Err(NumericError::InvalidShift)
    );
    assert_eq!(
        numeric::binary(BinaryOp::Shr, int(IntType::I8, 1), int(IntType::I8, -1)),
        Err(NumericError::InvalidShift)
    );
}

#[test]
fn unary_integer_operations_check_overflow() {
    assert_eq!(
        numeric::unary(UnaryOp::Neg, int(IntType::I8, -128)),
        Err(NumericError::Overflow)
    );
    assert_eq!(
        as_int(numeric::unary(UnaryOp::Neg, int(IntType::I8, -127)).unwrap()).as_i128(),
        127
    );
    assert_eq!(
        as_int(numeric::unary(UnaryOp::BitNot, uint(IntType::U8, 0)).unwrap()).bits(),
        0xff
    );
    assert_eq!(
        numeric::unary(UnaryOp::Neg, uint(IntType::U8, 1)),
        Err(NumericError::Unsupported)
    );
}

#[test]
fn integer_to_integer_conversion_aborts_out_of_range() {
    assert_eq!(
        as_int(convert(
            int(IntType::I64, -1),
            NumericType::Integer(IntType::I32)
        ))
        .as_i128(),
        -1
    );
    assert_eq!(
        as_int(convert(
            uint(IntType::U8, 255),
            NumericType::Integer(IntType::U8)
        ))
        .bits(),
        255
    );
    assert_eq!(
        numeric::convert(int(IntType::I64, -1), NumericType::Integer(IntType::U64)),
        Err(NumericError::Conversion)
    );
    assert_eq!(
        numeric::convert(uint(IntType::U8, 255), NumericType::Integer(IntType::I8)),
        Err(NumericError::Conversion)
    );
    assert_eq!(
        numeric::convert(
            uint(IntType::U64, u64::MAX as u128),
            NumericType::Integer(IntType::I64)
        ),
        Err(NumericError::Conversion)
    );
}

#[test]
fn integer_to_float_uses_nearest_ties_even() {
    let max_u64 = as_float(convert(
        uint(IntType::U64, u64::MAX as u128),
        NumericType::Float(FloatType::F64),
    ));
    assert_eq!(max_u64.to_f64(), 18_446_744_073_709_551_616.0);
    assert_eq!(max_u64.ty(), FloatType::F64);

    let max_i64 = as_float(convert(
        int(IntType::I64, i64::MAX as i128),
        NumericType::Float(FloatType::F64),
    ));
    assert_eq!(max_i64.to_f64(), 9_223_372_036_854_775_808.0);

    let max_u64_f32 = as_float(convert(
        uint(IntType::U64, u64::MAX as u128),
        NumericType::Float(FloatType::F32),
    ));
    assert_eq!(max_u64_f32.to_f32(), 18_446_744_073_709_551_616.0f32);

    let half_up = as_float(convert(
        uint(IntType::U64, (1u128 << 53) + 1),
        NumericType::Float(FloatType::F64),
    ));
    assert_eq!(half_up.to_f64(), (1u64 << 53) as f64);

    let half_odd = as_float(convert(
        uint(IntType::U64, (1u128 << 53) + 3),
        NumericType::Float(FloatType::F64),
    ));
    assert_eq!(half_odd.to_f64(), ((1u64 << 53) + 4) as f64);
}

#[test]
fn float_to_integer_rejects_nan_and_infinity_and_range_checks() {
    for value in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert_eq!(
            numeric::convert(float64(value), NumericType::Integer(IntType::I64)),
            Err(NumericError::Conversion)
        );
    }

    assert_eq!(
        as_int(convert(float64(3.75), NumericType::Integer(IntType::I64))).as_i128(),
        3
    );
    assert_eq!(
        as_int(convert(float64(-3.75), NumericType::Integer(IntType::I64))).as_i128(),
        -3
    );
    assert_eq!(
        as_int(convert(float64(127.9), NumericType::Integer(IntType::I8))).as_i128(),
        127
    );
    assert_eq!(
        numeric::convert(float64(128.0), NumericType::Integer(IntType::I8)),
        Err(NumericError::Conversion)
    );
    assert_eq!(
        as_int(convert(float64(-128.9), NumericType::Integer(IntType::I8))).as_i128(),
        -128
    );
    assert_eq!(
        numeric::convert(float64(-129.0), NumericType::Integer(IntType::I8)),
        Err(NumericError::Conversion)
    );
    assert_eq!(
        as_int(convert(float64(-0.5), NumericType::Integer(IntType::U8))).bits(),
        0
    );
    assert_eq!(
        as_int(convert(
            float64(18_446_744_073_709_549_568.0),
            NumericType::Integer(IntType::U64)
        ))
        .bits(),
        18_446_744_073_709_549_568u64
    );
    assert_eq!(
        numeric::convert(
            float64(18_446_744_073_709_551_616.0),
            NumericType::Integer(IntType::U64)
        ),
        Err(NumericError::Conversion)
    );
    assert_eq!(
        as_int(convert(
            float64(-9_223_372_036_854_775_808.0),
            NumericType::Integer(IntType::I64)
        ))
        .as_i128(),
        i64::MIN as i128
    );
    assert_eq!(
        numeric::convert(
            float64(9_223_372_036_854_775_808.0),
            NumericType::Integer(IntType::I64)
        ),
        Err(NumericError::Conversion)
    );
}

#[test]
fn float_to_float_rounds_ties_even_and_preserves_signed_zero() {
    assert_eq!(
        as_float(convert(
            float64(f64::MAX),
            NumericType::Float(FloatType::F32)
        ))
        .to_f32(),
        f32::INFINITY
    );

    let negative_zero = as_float(convert(float64(-0.0), NumericType::Float(FloatType::F32)));
    assert!(negative_zero.to_f32().is_sign_negative());
    assert_eq!(negative_zero.to_f32(), 0.0);

    let positive_zero = as_float(convert(float64(0.0), NumericType::Float(FloatType::F32)));
    assert!(!positive_zero.to_f32().is_sign_negative());

    let halfway_down = as_float(convert(
        float64(1.0 + 2f64.powi(-24)),
        NumericType::Float(FloatType::F32),
    ));
    assert_eq!(halfway_down.to_f32(), 1.0f32);

    let halfway_up = as_float(convert(
        float64(1.0 + 3.0 * 2f64.powi(-24)),
        NumericType::Float(FloatType::F32),
    ));
    assert_eq!(halfway_up.to_f32(), 1.0f32 + 2f32.powi(-22));

    let wide = as_float(convert(float32(1.5), NumericType::Float(FloatType::F64)));
    assert_eq!(wide.to_f64(), 1.5);
}

#[test]
fn chained_conversions_retain_intermediate_checks() {
    let step1 = convert(int(IntType::I8, -1), NumericType::Integer(IntType::I32));
    let step2 = convert(step1, NumericType::Float(FloatType::F64));
    let step3 = convert(step2, NumericType::Integer(IntType::I64));
    assert_eq!(as_int(step3).as_i128(), -1);

    let to_unsigned = numeric::convert(int(IntType::I8, -1), NumericType::Integer(IntType::U8));
    assert_eq!(to_unsigned, Err(NumericError::Conversion));

    let to_float = convert(
        uint(IntType::U64, u64::MAX as u128),
        NumericType::Float(FloatType::F64),
    );
    let back = numeric::convert(to_float, NumericType::Integer(IntType::U64));
    assert_eq!(back, Err(NumericError::Conversion));
}

#[test]
fn float_arithmetic_follows_ieee_without_integer_checks() {
    let inf = op(BinaryOp::Div, float64(1.0), float64(0.0));
    assert!(as_float(inf).to_f64().is_infinite());
    assert_eq!(as_float(inf).to_f64(), f64::INFINITY);

    let nan = op(BinaryOp::Div, float64(0.0), float64(0.0));
    assert!(as_float(nan).to_f64().is_nan());

    assert_eq!(numeric::compare(BinaryOp::Eq, nan, nan), Ok(false));
    assert_eq!(numeric::compare(BinaryOp::Ne, nan, nan), Ok(true));
    assert_eq!(numeric::compare(BinaryOp::Lt, nan, float64(1.0)), Ok(false));
    assert_eq!(
        numeric::compare(BinaryOp::Eq, float64(-0.0), float64(0.0)),
        Ok(true)
    );
}

#[test]
fn integer_comparisons_respect_signedness() {
    assert_eq!(
        numeric::compare(BinaryOp::Lt, int(IntType::I8, -1), int(IntType::I8, 0)),
        Ok(true)
    );
    assert_eq!(
        numeric::compare(BinaryOp::Gt, uint(IntType::U8, 255), uint(IntType::U8, 0)),
        Ok(true)
    );
    assert_eq!(
        numeric::compare(BinaryOp::Eq, int(IntType::I64, 5), int(IntType::I64, 5)),
        Ok(true)
    );
    assert_eq!(
        numeric::compare(BinaryOp::Eq, int(IntType::I64, 5), int(IntType::I32, 5)),
        Err(NumericError::Unsupported)
    );
    assert_eq!(
        numeric::compare(
            BinaryOp::Gt,
            uint(IntType::U64, u64::MAX.into()),
            uint(IntType::U64, 0)
        ),
        Ok(true)
    );
}

#[test]
fn comparison_rejects_noncomparison_operators() {
    for n in [int(IntType::I64, 1), uint(IntType::U8, 1), float32(1.0)] {
        assert_eq!(
            numeric::compare(BinaryOp::Add, n, n),
            Err(NumericError::Unsupported)
        );
    }
}
