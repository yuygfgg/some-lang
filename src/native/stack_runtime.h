#ifndef SOME_LANG_STACK_RUNTIME_H
#define SOME_LANG_STACK_RUNTIME_H

/* Shared by C and preprocessed assembly. */
#if defined(__ENVIRONMENT_MAC_OS_X_VERSION_MIN_REQUIRED__) && defined(__MACH__)
#define SL_PLATFORM_DARWIN 1
#elif defined(__linux__) && defined(__ELF__)
#define SL_PLATFORM_LINUX 1
#else
#error "The stacklet ABI requires Mach-O or ELF."
#endif

#define SL_CONTEXT_SP 0
#if (defined(__arm64__) || defined(__aarch64__)) && defined(SL_PLATFORM_DARWIN) \
    && !defined(__arm64e__)
#define SL_CONTEXT_FPCR 168
#define SL_CONTEXT_FPSR 176
#define SL_CONTEXT_BYTES 184
#elif defined(__x86_64__)
#define SL_CONTEXT_RBX 8
#define SL_CONTEXT_RBP 16
#define SL_CONTEXT_R12 24
#define SL_CONTEXT_R13 32
#define SL_CONTEXT_R14 40
#define SL_CONTEXT_R15 48
#define SL_CONTEXT_RIP 56
#define SL_CONTEXT_MXCSR 64
#define SL_CONTEXT_X87CW 68
#define SL_CONTEXT_BYTES 72
#else
#error "The stacklet ABI supports macOS arm64, macOS x86-64 and Linux x86-64."
#endif

/* These offsets are checked against the C layouts in stacklet.c. */
#define SL_WORKER_RUNNING SL_CONTEXT_BYTES
#define SL_WORKER_POLL (SL_CONTEXT_BYTES + 8)
#define SL_TASK_CURRENT SL_CONTEXT_BYTES
#define SL_TASK_WORKER (SL_CONTEXT_BYTES + 8)
#define SL_TASK_ENTRY (SL_CONTEXT_BYTES + 16)
#define SL_TASK_OUT (SL_CONTEXT_BYTES + 24)
#define SL_TASK_ENV (SL_CONTEXT_BYTES + 32)
#define SL_TASK_ARGS (SL_CONTEXT_BYTES + 40)
#define SL_TASK_WORKER_CALLS (SL_CONTEXT_BYTES + 48)
#define SL_TASK_FINISHED (SL_CONTEXT_BYTES + 56)
#define SL_TASK_BUDGET (SL_CONTEXT_BYTES + 60)
#define SL_CALL_BUDGET 64
#define SL_SEGMENT_CAPACITY 8
#define SL_SEGMENT_DATA 32
#define SL_THREAD_BUCKET_MASK 63
#define SL_MAX_WORKERS 256
#define SL_INITIAL_CAPACITY 1024

/* Includes the x86-64 red zone and the gate's old/new frame records. */
#define SL_STACK_RESERVE 192

#ifndef __ASSEMBLER__
#include "calls.h"
#include <stdbool.h>
#include <stddef.h>

typedef struct {
#if defined(__x86_64__)
    uint32_t mxcsr;
    uint16_t x87cw;
#else
    uint64_t fpcr, fpsr;
#endif
} sl_fp_state;

typedef struct {
    void *sp;
#if defined(__x86_64__)
    uintptr_t rbx, rbp, r12, r13, r14, r15, rip;
#else
    uintptr_t x[12]; /* x19 through x30 */
    uint64_t d[8];  /* low halves of v8 through v15 */
#endif
    sl_fp_state fp;
} sl_context;

typedef struct sl_stacklet sl_stacklet;
typedef struct sl_worker_stack sl_worker_stack;

typedef struct {
    sl_context context;
    sl_stacklet *current;
    // Valid only during one dispatch. The next dispatch can use another worker.
    sl_worker_stack *worker;
    sl_func entry;
    void *out;
    void *env;
    void **args;
    uint64_t worker_calls;
    bool finished;
    uint32_t budget;
    uint64_t growths;
    sl_stacklet *cached;
    size_t peak_capacity;
} sl_task_stack;

struct sl_worker_stack {
    sl_context scheduler;
    sl_task_stack *running;
    sl_task_stack *(*poll)(void);
    struct sl_stack_registration *registration;
};

void sl_stack_worker_enter(sl_worker_stack *);
void sl_stack_worker_leave(sl_worker_stack *);
void sl_save_fp(sl_fp_state *);
void sl_restore_fp(const sl_fp_state *);
void sl_stack_init(sl_task_stack *, sl_func entry, void *out, void *env, void **args);
void sl_stack_destroy(sl_task_stack *);
void sl_stack_resume(sl_worker_stack *, sl_task_stack *);
void sl_stack_suspend(sl_task_stack *);

/* Each callable entry has a frame gate, including indirect call targets. */
void sl_call_on_stacklet(void *, void *, void **, sl_func);
void sl_on_worker_stack(void *, void *, void **, sl_func);
#endif
#endif
