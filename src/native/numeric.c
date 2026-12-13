// Native numeric ABI. Integer values occupy their low N bits. Floating values
// retain their IEEE bit patterns across register and memory transfers.
#include "rt.h"
#include <stdbool.h>
#include <string.h>

typedef __int128 wide_int;
typedef unsigned __int128 wide_uint;

enum number { BOOL, I8, I16, I32, I64, U8, U16, U32, U64, USIZE, F32, F64 };
enum binary { ADD, SUB, MUL, DIV, REM, AND, XOR, OR, SHL, SHR, EQ, NE, LT, LE, GT, GE };

static int width(int kind) {
    static const int widths[] = {1, 8, 16, 32, 64, 8, 16, 32, 64, 64};
    if (kind < BOOL || kind > USIZE)
        rt_abort("invalid numeric type");
    return widths[kind];
}

static int signed_type(int kind) { return kind >= I8 && kind <= I64; }

static wide_int unpack(int kind, uint64_t bits) {
    int n = width(kind);
    int shift = 64 - n;
    if (signed_type(kind))
        return (int64_t)(bits << shift) >> shift;
    return bits & (UINT64_MAX >> shift);
}

static uint64_t pack(int kind, wide_int value, const char *error) {
    wide_int limit = (wide_int)1 << width(kind);
    wide_int high = signed_type(kind) ? limit / 2 : limit;
    wide_int low = signed_type(kind) ? -high : 0;
    if (value < low || value >= high)
        rt_abort(error);
    return (uint64_t)(value & (limit - 1));
}

static float as_f32(uint64_t bits) {
    float value;
    uint32_t low = (uint32_t)bits;
    memcpy(&value, &low, sizeof value);
    return value;
}
static double as_f64(uint64_t bits) {
    double value;
    memcpy(&value, &bits, sizeof value);
    return value;
}
static uint64_t f32_bits(float value) {
    uint32_t bits;
    memcpy(&bits, &value, sizeof bits);
    return bits;
}
static uint64_t f64_bits(double value) {
    uint64_t bits;
    memcpy(&bits, &value, sizeof bits);
    return bits;
}

// Ordered numeric comparisons except NE, which is true for unordered floats.
#define COMPARE(a, b)                                                                              \
    case EQ:                                                                                       \
        return (a) == (b);                                                                         \
    case NE:                                                                                       \
        return (a) != (b);                                                                         \
    case LT:                                                                                       \
        return (a) < (b);                                                                          \
    case LE:                                                                                       \
        return (a) <= (b);                                                                         \
    case GT:                                                                                       \
        return (a) > (b);                                                                          \
    case GE:                                                                                       \
        return (a) >= (b)

// MIR supplies constant operation and type codes. Inlining exposes only the
// selected arithmetic and its safety checks to the module optimizer.
__attribute__((always_inline)) uint64_t rt_binary(int op, int kind, uint64_t left, uint64_t right) {
    if (kind == F32) {
        float a = as_f32(left), b = as_f32(right);
        switch (op) {
            COMPARE(a, b);
        case ADD:
            return f32_bits(a + b);
        case SUB:
            return f32_bits(a - b);
        case MUL:
            return f32_bits(a * b);
        case DIV:
            return f32_bits(a / b);
        }
        rt_abort("invalid float operation");
    }
    if (kind == F64) {
        double a = as_f64(left), b = as_f64(right);
        switch (op) {
            COMPARE(a, b);
        case ADD:
            return f64_bits(a + b);
        case SUB:
            return f64_bits(a - b);
        case MUL:
            return f64_bits(a * b);
        case DIV:
            return f64_bits(a / b);
        }
        rt_abort("invalid float operation");
    }
    wide_int a = unpack(kind, left), b = unpack(kind, right), result = 0;
    int n = width(kind);
    switch (op) {
        COMPARE(a, b);
    case ADD:
    case SUB:
    case MUL:
        // Use the machine overflow flag for the full-width operation.
        // Narrow integers additionally check the result against their range.
        if (signed_type(kind)) {
            int64_t x = (int64_t)a, y = (int64_t)b, value;
            if (op == ADD ? __builtin_add_overflow(x, y, &value)
                : op == SUB ? __builtin_sub_overflow(x, y, &value)
                            : __builtin_mul_overflow(x, y, &value))
                rt_abort("integer overflow");
            result = value;
        } else {
            uint64_t x = (uint64_t)a, y = (uint64_t)b, value;
            if (op == ADD ? __builtin_add_overflow(x, y, &value)
                : op == SUB ? __builtin_sub_overflow(x, y, &value)
                            : __builtin_mul_overflow(x, y, &value))
                rt_abort("integer overflow");
            result = value;
        }
        break;
    case DIV:
    case REM:
        if (!b)
            rt_abort("division by zero");
        if (signed_type(kind)) {
            if (a == -((wide_int)1 << (n - 1)) && b == -1)
                rt_abort("integer overflow");
            int64_t x = (int64_t)a, y = (int64_t)b;
            result = op == DIV ? x / y : x % y;
        } else {
            uint64_t x = (uint64_t)a, y = (uint64_t)b;
            result = op == DIV ? x / y : x % y;
        }
        break;
    case AND:
        result = a & b;
        break;
    case OR:
        result = a | b;
        break;
    case XOR:
        result = a ^ b;
        break;
    case SHL:
    case SHR:
        if (b < 0 || b >= n)
            rt_abort("invalid shift count");
        result = op == SHL ? a * ((wide_int)1 << (unsigned)b) : a >> (unsigned)b;
        break;
    default:
        rt_abort("invalid integer operation");
    }
    return pack(kind, result, "integer overflow");
}

__attribute__((always_inline)) uint64_t rt_unary(int op, int kind, uint64_t bits) {
    if (op == 3)
        return bits;
    if (op == 0)
        return !bits;
    if (op == 1)
        return (uint64_t)~bits & (uint64_t)(((wide_uint)1 << width(kind)) - 1);
    if (kind == F32)
        return f32_bits(-as_f32(bits));
    if (kind == F64)
        return f64_bits(-as_f64(bits));
    return pack(kind, -unpack(kind, bits), "integer overflow");
}

__attribute__((always_inline)) uint64_t rt_cast(int from, int to, uint64_t bits) {
    if (from == to)
        return bits;
    if (from == F32 || from == F64) {
        double f = from == F32 ? (double)as_f32(bits) : as_f64(bits);
        if (to == F32)
            return f32_bits((float)f);
        if (to == F64)
            return f64_bits(f);
        int n = width(to);
        bool sign = signed_type(to);
        double half = (double)(UINT64_C(1) << (n - 1));
        double high = sign ? half : 2.0 * half;
        double low = sign ? -half : 0.0;
        // The cast truncates toward zero. For i64, low - 1 rounds back to
        // low in binary64, so include low explicitly.
        if (!(f < high && (f >= low || f > low - 1.0)))
            rt_abort("conversion out of range");
        uint64_t value = sign ? (uint64_t)(int64_t)f : (uint64_t)f;
        return value & (UINT64_MAX >> (64 - n));
    }
    wide_int n = unpack(from, bits);
    if (to == F32)
        return f32_bits(signed_type(from) ? (float)(int64_t)n : (float)(uint64_t)n);
    if (to == F64)
        return f64_bits(signed_type(from) ? (double)(int64_t)n : (double)(uint64_t)n);
    return pack(to, n, "conversion out of range");
}
