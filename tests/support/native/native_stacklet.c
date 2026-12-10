// Stack-switch ABI, alternate signal stack and unwind coverage.
#if defined(__APPLE__)
#define _DARWIN_C_SOURCE
#else
#define _GNU_SOURCE
#endif
#include "stack_runtime.h"

#include <assert.h>
#if defined(__x86_64__)
#include <fenv.h>
#endif
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <string.h>

enum { depth = 24 };
typedef struct live {
    struct live *parent;
    uintptr_t mark;
    unsigned char data[224];
} live;

typedef struct {
    sl_task_stack stack;
    live *head;
    unsigned calls, returns;
    uintptr_t worker_low, worker_high;
#if defined(__x86_64__)
    int rounding;
#endif
} fixture;

void walk(rt_cell *, rt_cell *, rt_cell **);
void large(rt_cell *, rt_cell *, rt_cell **);
void bad_park(rt_cell *, rt_cell *, rt_cell **);
void check_registers(sl_task_stack *);

typedef struct { uintptr_t v[4]; } indirect_result;
indirect_result indirect(uintptr_t);

#if defined(__x86_64__)
/* Six INTEGER and eight SSE arguments, with both SSE return registers live. */
typedef struct { double a, b; } float_result;
typedef struct { uintptr_t lo, hi; } integer_result;
integer_result word_pair(uintptr_t, uintptr_t);
#define MIXED_ARGS uintptr_t a, uintptr_t b, uintptr_t c, uintptr_t d, uintptr_t e, uintptr_t f, \
                   double i, double j, double k, double l, double m, double n, double o, double p
#else
typedef struct { double v[4]; } float_result;
#define MIXED_ARGS uintptr_t a, uintptr_t b, uintptr_t c, uintptr_t d, uintptr_t e, uintptr_t f, \
                   uintptr_t g, uintptr_t h, double i, double j, double k, double l, double m, \
                   double n, double o, double p
#endif
float_result mixed(MIXED_ARGS);

float_result mixed_impl(MIXED_ARGS) {
    volatile char space[12288];
    for (size_t index = 0; index < sizeof(space); ++index) space[index] = (char)index;
#if defined(__x86_64__)
    return (float_result){a * i + b * j + c * k + o, d * l + e * m + f * n + p + space[1]};
#else
    return (float_result){{a * i + b * j, c * k + d * l, e * m + f * n,
                           g * o + h * p + space[1]}};
#endif
}

indirect_result indirect_impl(uintptr_t seed) {
    volatile char space[12288];
    for (size_t i = 0; i < sizeof(space); ++i) space[i] = (char)i;
    return (indirect_result){{seed, seed + 1, seed + 2, seed + space[3]}};
}

static atomic_bool arm_signal;
static volatile sig_atomic_t delivered;
static bool abort_on_resume;
static uintptr_t signal_low, signal_high;
static pthread_t receiver;

static void abort_from_worker(rt_cell *out, rt_cell *env, rt_cell **args) {
    (void)out;
    (void)env;
    (void)args;
    rt_abort("resumed task");
}

static void on_signal_stack(rt_cell *out, rt_cell *env, rt_cell **args) {
    (void)env;
    (void)args;
    uintptr_t local = (uintptr_t)&out;
    delivered = local >= signal_low && local < signal_high ? 1 : -1;
}

static void handler(int signo) {
    (void)signo;
    sl_on_worker_stack(NULL, NULL, NULL, on_signal_stack);
}

static void *send_signal(void *unused) {
    (void)unused;
    while (!atomic_load_explicit(&arm_signal, memory_order_acquire)) {}
    assert(pthread_kill(receiver, SIGUSR1) == 0);
    return NULL;
}

__attribute__((noinline))
static int native_recurse(fixture *f, int n) {
    volatile unsigned char area[512];
    area[n] = (unsigned char)n;
    uintptr_t address = (uintptr_t)area;
    assert(address >= f->worker_low && address + sizeof(area) <= f->worker_high);
    if (!n) return 0;
    return native_recurse(f, n - 1) + area[n];
}

#if defined(__x86_64__)
static void check_rounding(int expected) {
    unsigned csr;
    uint16_t cw;
    __asm__ volatile("stmxcsr %0" : "=m"(csr));
    __asm__ volatile("fnstcw %0" : "=m"(cw));
    unsigned control = ((unsigned)expected >> 10) & 3;
    assert(((cw >> 10) & 3) == control);
    assert(((csr >> 13) & 3) == control);
}

static void check_task_rounding(rt_cell *out, rt_cell *env, rt_cell **args) {
    (void)env;
    (void)args;
    check_rounding(((fixture *)out)->rounding);
}
#endif

static void on_native(rt_cell *out, rt_cell *env, rt_cell **args) {
    fixture *f = (void *)out;
    assert(env == (rt_cell *)f->head && args == (rt_cell **)&f->head);
    uint64_t growths = f->stack.growths;
    assert(native_recurse(f, 64) == 64 * 65 / 2);
    assert(f->stack.growths == growths);
#if defined(__x86_64__)
    check_rounding(f->rounding);
    f->rounding = f->rounding == FE_DOWNWARD ? FE_UPWARD : FE_DOWNWARD;
    assert(fesetround(f->rounding) == 0);
#endif
}

/* Clang's final frame sizes for these two functions feed the assembly
   veneers at both optimization levels. Every other external call on the
   success path uses a known assembly entry or the explicit native gate. */
void walk_impl(rt_cell *out, rt_cell *env, rt_cell **args) {
    fixture *f = (void *)out;
    assert(env == (rt_cell *)f && args == (rt_cell **)&f->head);
    unsigned level = f->calls++;
    live frame;
    frame.parent = f->head;
    frame.mark = level;
    frame.data[level] = 123;
    f->head = &frame;
    if (f->calls == depth)
        sl_call_on_stacklet(out, env, args, large);
    else
        sl_call_on_stacklet(out, env, args, walk);
    assert(f->head == &frame && frame.data[level] == 123);
    assert(frame.mark == level + depth);
    f->head = frame.parent;
    ++f->returns;
}

void large_impl(rt_cell *out, rt_cell *env, rt_cell **args) {
    fixture *f = (void *)out;
    assert(env == (rt_cell *)f && args == (rt_cell **)&f->head);
    volatile unsigned char big[6144];
    for (size_t i = 0; i < sizeof(big); ++i) big[i] = (unsigned char)i;
#if defined(__x86_64__)
    float_result fp = mixed(1, 2, 3, 4, 5, 6, 1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5, 8.5);
    assert(fp.a == 24.5 && fp.b == 94.0);
    integer_result pair = word_pair(UINT64_C(0x123456789abcdef0), UINT64_C(0xfedcba9876543210));
    assert(pair.lo == UINT64_C(0x123456789abcdef0) && pair.hi == UINT64_C(0xfedcba9876543210));
#else
    float_result fp = mixed(1, 2, 3, 4, 5, 6, 7, 8, 1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5, 8.5);
    assert(fp.v[0] == 6.5 && fp.v[1] == 28.5 && fp.v[2] == 66.5 && fp.v[3] == 121.5);
#endif
    indirect_result r = indirect(100);
    for (unsigned i = 0; i < 4; ++i) assert(r.v[i] == 100 + i);
    sl_on_worker_stack(out, (rt_cell *)f->head, args, on_native);
    atomic_store_explicit(&arm_signal, true, memory_order_release);
    while (!delivered) {}
    assert(delivered == 1);
    check_registers(&f->stack);
    if (abort_on_resume) sl_on_worker_stack(out, env, args, abort_from_worker);
#if defined(__x86_64__)
    sl_on_worker_stack(out, env, args, check_task_rounding);
#endif
    for (size_t i = 0; i < sizeof(big); ++i) assert(big[i] == (unsigned char)i);
}

static void illegal_borrow(rt_cell *out, rt_cell *env, rt_cell **args) {
    (void)env;
    (void)args;
    sl_stack_suspend(&((fixture *)out)->stack);
}

void bad_park_impl(rt_cell *out, rt_cell *env, rt_cell **args) {
    sl_on_worker_stack(out, env, args, illegal_borrow);
}

static void worker_stack_bounds(uintptr_t *low, uintptr_t *high) {
#if defined(__APPLE__)
    *high = (uintptr_t)pthread_get_stackaddr_np(pthread_self());
    *low = *high - pthread_get_stacksize_np(pthread_self());
#else
    pthread_attr_t attr;
    assert(pthread_getattr_np(pthread_self(), &attr) == 0);
    void *base;
    size_t size;
    assert(pthread_attr_getstack(&attr, &base, &size) == 0);
    assert(pthread_attr_destroy(&attr) == 0);
    *low = (uintptr_t)base;
    *high = *low + size;
#endif
}

int main(int argc, char **argv) {
    abort_on_resume = argc > 1 && strcmp(argv[1], "abort") == 0;
    struct sigaction action = { .sa_handler = handler, .sa_flags = SA_ONSTACK };
    sigemptyset(&action.sa_mask);
    assert(sigaction(SIGUSR1, &action, NULL) == 0);
    sl_worker_stack worker;
    sl_stack_worker_enter(&worker);
    stack_t alt;
    assert(sigaltstack(NULL, &alt) == 0);
    signal_low = (uintptr_t)alt.ss_sp;
    signal_high = signal_low + alt.ss_size;
    receiver = pthread_self();
    pthread_t sender;
    assert(pthread_create(&sender, NULL, send_signal, NULL) == 0);
    fixture tasks[2] = {0};

    for (unsigned i = 0; i < 2; ++i) {
        fixture *f = &tasks[i];
        worker_stack_bounds(&f->worker_low, &f->worker_high);
        sl_func entry = argc > 1 && strcmp(argv[1], "bad-park") == 0 ? bad_park : walk;
#if defined(__x86_64__)
        f->rounding = i == 0 ? FE_DOWNWARD : FE_UPWARD;
        assert(fesetround(f->rounding) == 0);
#endif
        sl_stack_init(&f->stack, entry, (rt_cell *)f, (rt_cell *)f, (rt_cell **)&f->head);
#if defined(__x86_64__)
        assert(fesetround(FE_TONEAREST) == 0);
#endif
        assert((uintptr_t)f->stack.context.sp - (uintptr_t)f->stack.current
               == SL_SEGMENT_DATA + SL_INITIAL_CAPACITY);
        sl_stack_resume(&worker, &f->stack);
#if defined(__x86_64__)
        check_rounding(FE_TONEAREST);
#endif
        assert(!f->stack.finished);
        assert(f->stack.growths >= 3 && f->stack.worker_calls == 1);
        assert(((uintptr_t)f->stack.context.sp & 15) == 0);
        unsigned n = depth;
        for (live *p = f->head; p; p = p->parent) {
            uintptr_t address = (uintptr_t)p;
            assert(address < f->worker_low || address >= f->worker_high);
            assert(p->mark == --n);
            p->mark += depth;
        }
        assert(n == 0);
    }

    for (unsigned i = 0; i < 2; ++i) {
        fixture *f = &tasks[i];
        sl_stack_resume(&worker, &f->stack);
        assert(f->stack.finished && !f->head && f->returns == depth);
        sl_stack_destroy(&f->stack);
    }
    assert(pthread_join(sender, NULL) == 0);
    sl_stack_worker_leave(&worker);
    return 0;
}
