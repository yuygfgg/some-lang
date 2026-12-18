#if defined(__APPLE__)
#define _DARWIN_C_SOURCE
#elif defined(__linux__)
#define _GNU_SOURCE
#endif
#include "stack_runtime.h"

#include <pthread.h>
#include <signal.h>
#include <stdalign.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct initial_slab initial_slab;

struct sl_stacklet {
    sl_stacklet *previous;
    size_t capacity;
    initial_slab *slab;
    alignas(16) unsigned char data[];
};

#define CHECK_OFFSET(type, field, offset) _Static_assert(offsetof(type, field) == offset, #field)
CHECK_OFFSET(sl_context, sp, SL_CONTEXT_SP);
#if defined(__x86_64__)
CHECK_OFFSET(sl_context, rbx, SL_CONTEXT_RBX);
CHECK_OFFSET(sl_context, rbp, SL_CONTEXT_RBP);
CHECK_OFFSET(sl_context, r12, SL_CONTEXT_R12);
CHECK_OFFSET(sl_context, r13, SL_CONTEXT_R13);
CHECK_OFFSET(sl_context, r14, SL_CONTEXT_R14);
CHECK_OFFSET(sl_context, r15, SL_CONTEXT_R15);
CHECK_OFFSET(sl_context, rip, SL_CONTEXT_RIP);
CHECK_OFFSET(sl_context, fp.mxcsr, SL_CONTEXT_MXCSR);
CHECK_OFFSET(sl_context, fp.x87cw, SL_CONTEXT_X87CW);
#else
CHECK_OFFSET(sl_context, x, 8);
CHECK_OFFSET(sl_context, d, 104);
CHECK_OFFSET(sl_context, fp.fpcr, SL_CONTEXT_FPCR);
CHECK_OFFSET(sl_context, fp.fpsr, SL_CONTEXT_FPSR);
#endif
_Static_assert(sizeof(sl_context) == SL_CONTEXT_BYTES, "saved context size");
CHECK_OFFSET(sl_worker_stack, running, SL_WORKER_RUNNING);
CHECK_OFFSET(sl_worker_stack, poll, SL_WORKER_POLL);
CHECK_OFFSET(sl_task_stack, current, SL_TASK_CURRENT);
CHECK_OFFSET(sl_task_stack, worker, SL_TASK_WORKER);
CHECK_OFFSET(sl_task_stack, entry, SL_TASK_ENTRY);
CHECK_OFFSET(sl_task_stack, out, SL_TASK_OUT);
CHECK_OFFSET(sl_task_stack, env, SL_TASK_ENV);
CHECK_OFFSET(sl_task_stack, args, SL_TASK_ARGS);
CHECK_OFFSET(sl_task_stack, worker_calls, SL_TASK_WORKER_CALLS);
CHECK_OFFSET(sl_task_stack, finished, SL_TASK_FINISHED);
CHECK_OFFSET(sl_task_stack, budget, SL_TASK_BUDGET);
CHECK_OFFSET(sl_stacklet, capacity, SL_SEGMENT_CAPACITY);
CHECK_OFFSET(sl_stacklet, data, SL_SEGMENT_DATA);

static _Noreturn void fail(const char *message) {
    fprintf(stderr, "some-lang: %s\n", message);
    exit(4);
}

static void *allocate(size_t size) {
    void *p = malloc(size);
    if (!p) fail("cannot allocate task stack");
    return p;
}

/* A full slab is reachable from its live tasks. Partial slabs are also on
   available. Keep one idle slab for the next group of short-lived tasks. */
#define SLOTS_PER_SLAB 16
struct initial_slab {
    initial_slab *next;
    sl_stacklet *free;
    size_t count;
    alignas(16) unsigned char slots[SLOTS_PER_SLAB][SL_SEGMENT_DATA + SL_INITIAL_CAPACITY];
};

static pthread_mutex_t slab_lock = PTHREAD_MUTEX_INITIALIZER;
static initial_slab *available;
static initial_slab *idle;

static sl_stacklet *take_initial(void) {
    pthread_mutex_lock(&slab_lock);
    initial_slab *s = available;
    if (!s) {
        s = allocate(sizeof(*s));
        s->next = NULL;
        s->count = SLOTS_PER_SLAB;
        s->free = NULL;
        for (size_t i = 0; i < SLOTS_PER_SLAB; ++i) {
            sl_stacklet *slot = (void *)s->slots[i];
            slot->slab = s;
            slot->capacity = SL_INITIAL_CAPACITY;
            slot->previous = s->free;
            s->free = slot;
        }
        available = s;
    }
    if (idle == s) idle = NULL;
    sl_stacklet *slot = s->free;
    s->free = slot->previous;
    if (--s->count == 0) available = s->next;
    pthread_mutex_unlock(&slab_lock);
    slot->previous = NULL;
    return slot;
}

static void put_initial(sl_stacklet *slot) {
    initial_slab *s = slot->slab;
    pthread_mutex_lock(&slab_lock);
    if (s->count == 0) {
        s->next = available;
        available = s;
    }
    slot->previous = s->free;
    s->free = slot;
    if (++s->count == SLOTS_PER_SLAB) {
        if (idle) {
            initial_slab **link = &available;
            while (*link != s) link = &(*link)->next;
            *link = s->next;
            free(s);
        } else {
            idle = s;
        }
    }
    pthread_mutex_unlock(&slab_lock);
}

/* The gate performs this lookup before its first store to a task stack.
   A thread-local resolver can allocate on first use, so the gate reads the
   platform thread pointer directly. Slots stay at fixed addresses and are
   reused after thread exit. Only the registered thread reads its worker. */
typedef struct thread_slot {
    _Atomic(uintptr_t) thread;
    sl_worker_stack *worker;
    struct thread_slot *next;
} thread_slot;

CHECK_OFFSET(thread_slot, worker, 8);
CHECK_OFFSET(thread_slot, next, 16);
_Atomic(thread_slot *) sl_stack_threads[SL_THREAD_BUCKET_MASK + 1];
static pthread_mutex_t registry_lock = PTHREAD_MUTEX_INITIALIZER;

struct sl_stack_registration {
    thread_slot *slot;
    stack_t previous;
    void *signal_memory;
};

static uintptr_t thread_token(void) {
#if defined(__x86_64__) && defined(__linux__)
    uintptr_t token;
    __asm__("movq %%fs:0, %0" : "=r"(token));
    return token;
#elif defined(__x86_64__)
    return (uintptr_t)pthread_self();
#else
    uintptr_t token;
    __asm__("mrs %0, TPIDRRO_EL0" : "=r"(token));
    return token & ~(uintptr_t)7;
#endif
}

void sl_stack_worker_enter(sl_worker_stack *worker) {
    struct sl_stack_registration *reg = allocate(sizeof(*reg));
    reg->signal_memory = allocate(SIGSTKSZ);
    stack_t stack = { .ss_sp = reg->signal_memory, .ss_size = SIGSTKSZ };
    if (sigaltstack(&stack, &reg->previous)) fail("cannot install worker signal stack");
    sigset_t mask;
    if (pthread_sigmask(SIG_SETMASK, NULL, &mask)) fail("cannot read worker signal mask");
    for (int signo = 1; signo < NSIG; ++signo) {
        struct sigaction action;
        if (sigismember(&mask, signo) || sigaction(signo, NULL, &action)) continue;
        if (action.sa_handler != SIG_DFL && action.sa_handler != SIG_IGN
            && !(action.sa_flags & SA_ONSTACK))
            fail("worker signal handlers must use SA_ONSTACK");
    }

    uintptr_t token = thread_token();
    size_t bucket = ((token >> 12) ^ (token >> 20)) & SL_THREAD_BUCKET_MASK;
    pthread_mutex_lock(&registry_lock);
    thread_slot *head = atomic_load(&sl_stack_threads[bucket]);
    thread_slot *slot = head;
    while (slot && atomic_load(&slot->thread)) slot = slot->next;
    if (!slot) {
        slot = allocate(sizeof(*slot));
        slot->next = head;
        atomic_init(&slot->thread, 0);
        atomic_store(&sl_stack_threads[bucket], slot);
    }
    reg->slot = slot;
    *worker = (sl_worker_stack){ .registration = reg };
    slot->worker = worker;
    atomic_store_explicit(&slot->thread, token, memory_order_release);
    pthread_mutex_unlock(&registry_lock);
}

void sl_stack_worker_leave(sl_worker_stack *worker) {
    struct sl_stack_registration *reg = worker->registration;
    if (worker->running) fail("worker left with a running task");
    atomic_store_explicit(&reg->slot->thread, 0, memory_order_release);
#if defined(__APPLE__)
    /* Darwin checks the size even when asked to disable the stack. */
    if (reg->previous.ss_flags & SS_DISABLE) reg->previous.ss_size = MINSIGSTKSZ;
#endif
    if (sigaltstack(&reg->previous, NULL)) fail("cannot restore worker signal stack");
    free(reg->signal_memory);
    free(reg);
    worker->registration = NULL;
}

extern void sl_stack_start(void);
extern void sl_swap_context(sl_context *from, sl_context *to);

// Both resumable tasks and direct jobs inherit the creator's FP controls.
void sl_save_fp(sl_fp_state *fp) {
#if defined(__x86_64__)
    __asm__ volatile("stmxcsr %0" : "=m"(fp->mxcsr));
    __asm__ volatile("fnstcw %0" : "=m"(fp->x87cw));
#else
    __asm__ volatile("mrs %0, fpcr" : "=r"(fp->fpcr));
    __asm__ volatile("mrs %0, fpsr" : "=r"(fp->fpsr));
#endif
}

void sl_restore_fp(const sl_fp_state *fp) {
#if defined(__x86_64__)
    __asm__ volatile("ldmxcsr %0" : : "m"(fp->mxcsr));
    __asm__ volatile("fldcw %0" : : "m"(fp->x87cw));
#else
    __asm__ volatile("msr fpcr, %0" : : "r"(fp->fpcr));
    __asm__ volatile("msr fpsr, %0" : : "r"(fp->fpsr));
#endif
}

void sl_stack_init(sl_task_stack *task, sl_func entry, void *out, void *env, void **args) {
    sl_stacklet *segment = take_initial();
    *task = (sl_task_stack){ .current = segment, .entry = entry, .out = out, .env = env, .args = args };
    task->peak_capacity = segment->capacity;
    task->context.sp = segment->data + segment->capacity;
    sl_save_fp(&task->context.fp);
#if defined(__x86_64__)
    task->context.r12 = (uintptr_t)task;
    task->context.rip = (uintptr_t)sl_stack_start;
#else
    task->context.x[0] = (uintptr_t)task;
    task->context.x[11] = (uintptr_t)sl_stack_start;
#endif
}

void sl_stack_destroy(sl_task_stack *task) {
    if (!task->finished || task->current->previous) fail("cannot release an active task stack");
    free(task->cached);
    put_initial(task->current);
    task->current = NULL;
}

void sl_stack_resume(sl_worker_stack *worker, sl_task_stack *task) {
    if (worker->running || task->finished || task->worker) fail("invalid task resume");
    task->worker = worker;
    task->budget = worker->poll ? SL_CALL_BUDGET : 0;
    worker->running = task;
    sl_swap_context(&worker->scheduler, &task->context);
    worker->running = NULL;
    task->worker = NULL;
}

/* These two functions run on the scheduler's native stack. The gate keeps
   the old segment alive until every frame in the new segment has returned. */
void *sl_stack_grow(sl_task_stack *task, size_t frame) {
    if (frame > SIZE_MAX - SL_STACK_RESERVE) fail("task stack frame is too large");
    size_t capacity = SL_INITIAL_CAPACITY;
    while (capacity < frame + SL_STACK_RESERVE) {
        if (capacity > SIZE_MAX / 2) fail("task stack frame is too large");
        capacity *= 2;
    }
    sl_stacklet *segment = task->cached;
    if (segment && segment->capacity == capacity) {
        task->cached = NULL;
    } else {
        segment = allocate(SL_SEGMENT_DATA + capacity);
        segment->capacity = capacity;
        segment->slab = NULL;
    }
    segment->previous = task->current;
    task->current = segment;
    ++task->growths;
    if (capacity > task->peak_capacity) task->peak_capacity = capacity;
    return segment->data + capacity;
}

void sl_stack_shrink(sl_task_stack *task) {
    sl_stacklet *segment = task->current;
    task->current = segment->previous;
    if (!task->cached && segment->capacity <= 16 * SL_INITIAL_CAPACITY)
        task->cached = segment;
    else
        free(segment);
}

_Noreturn void sl_invalid_suspend(void) {
    fail("park requires the running task's stack");
}
