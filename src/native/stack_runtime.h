#ifndef SOME_LANG_STACK_RUNTIME_H
#define SOME_LANG_STACK_RUNTIME_H

/* Shared by C and preprocessed assembly for aarch64-apple-darwin. */
#if !defined(__ENVIRONMENT_MAC_OS_X_VERSION_MIN_REQUIRED__) || !defined(__arm64__) \
    || defined(__arm64e__) || !defined(__MACH__)
#error "The stacklet ABI requires macOS arm64 Mach-O (excluding arm64e)."
#endif

/* These offsets are checked against the C layouts in stacklet.c. */
#define SL_CONTEXT_SP 0
#define SL_CONTEXT_BYTES 168
#define SL_WORKER_RUNNING 168
#define SL_TASK_CURRENT 168
#define SL_TASK_OWNER 176
#define SL_TASK_ENTRY 184
#define SL_TASK_OUT 192
#define SL_TASK_ENV 200
#define SL_TASK_ARGS 208
#define SL_TASK_WORKER_CALLS 216
#define SL_TASK_FINISHED 224
#define SL_SEGMENT_CAPACITY 8
#define SL_SEGMENT_DATA 32
#define SL_THREAD_BUCKET_MASK 63
#define SL_MAX_WORKERS 256
#define SL_INITIAL_CAPACITY 1024

/* Includes the Darwin red zone and the gate's old/new frame records. */
#define SL_STACK_RESERVE 192

#ifndef __ASSEMBLER__
#include "calls.h"
#include <stdbool.h>
#include <stddef.h>

typedef struct {
    void *sp;
    uintptr_t x[12]; /* x19 through x30 */
    uint64_t d[8];  /* low halves of v8 through v15 */
} sl_context;

typedef struct sl_stacklet sl_stacklet;
typedef struct sl_worker_stack sl_worker_stack;

typedef struct {
    sl_context context;
    sl_stacklet *current;
    sl_worker_stack *owner;
    sl_func entry;
    rt_cell *out;
    rt_cell *env;
    rt_cell **args;
    uint64_t worker_calls;
    bool finished;
    uint64_t growths;
    sl_stacklet *cached;
    size_t peak_capacity;
} sl_task_stack;

struct sl_worker_stack {
    sl_context scheduler;
    sl_task_stack *running;
    struct sl_stack_registration *registration;
};

void sl_stack_worker_enter(sl_worker_stack *);
void sl_stack_worker_leave(sl_worker_stack *);
void sl_stack_init(sl_task_stack *, sl_func entry, rt_cell *out, rt_cell *env, rt_cell **args);
void sl_stack_destroy(sl_task_stack *);
void sl_stack_resume(sl_worker_stack *, sl_task_stack *);
void sl_stack_suspend(sl_task_stack *);

/* Each callable entry has a frame gate, including indirect call targets. */
void sl_call_on_stacklet(rt_cell *, rt_cell *, rt_cell **, sl_func);
void sl_on_worker_stack(rt_cell *, rt_cell *, rt_cell **, sl_func);
#endif
#endif
