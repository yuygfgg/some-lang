// Keep libm calls behind the C boundary. Direct bindings can become LLVM
// intrinsics that bypass the native runtime's task stack gates.
#include <math.h>
#include <stdbool.h>

#define UNARY(name) \
    double some_math_##name(double x) { return name(x); } \
    float some_math_##name##f(float x) { return name##f(x); }

#define BINARY(name) \
    double some_math_##name(double x, double y) { return name(x, y); } \
    float some_math_##name##f(float x, float y) { return name##f(x, y); }

#define CLASSIFY(name) \
    bool some_math_##name(double x) { return name(x); } \
    bool some_math_##name##f(float x) { return name(x); }

UNARY(fabs)
BINARY(fmin)
BINARY(fmax)
UNARY(sqrt)
UNARY(cbrt)
BINARY(hypot)
BINARY(pow)
UNARY(exp)
UNARY(exp2)
UNARY(log)
UNARY(log2)
UNARY(log10)
UNARY(sin)
UNARY(cos)
UNARY(tan)
UNARY(asin)
UNARY(acos)
UNARY(atan)
BINARY(atan2)
UNARY(floor)
UNARY(ceil)
UNARY(round)
UNARY(trunc)
CLASSIFY(isnan)
CLASSIFY(isfinite)
CLASSIFY(isinf)
CLASSIFY(signbit)
