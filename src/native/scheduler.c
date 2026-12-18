// All C in this translation unit runs on a native thread stack.
#include "scheduler.h"
#include "events.h"

#include <inttypes.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct worker worker;
typedef struct scheduler scheduler;

typedef enum { READY, RUNNING, PARKING, WAITING, RESCHEDULE, COMPLETED } task_state;

typedef struct {
    sl_task *head, *tail;
} ready_queue;

// A handle waits for one publication. A scope registers all of its children
// with the same counter before making them runnable.
typedef struct {
    size_t pending;
    sl_task *waiter;
} completion;

struct sl_scope {
    sl_task *owner;
    completion children;
};

struct sl_task {
    scheduler *pool;
    worker *affinity;
    sl_task *next;
    uint64_t order;
    task_state state;
    atomic_bool cancel;
    bool direct;
    completion done, *target;
    size_t result_size;
    void *result;
};

// The common header, execution state and result share one allocation.
// Direct jobs need neither a saved continuation nor an event waiter.
typedef struct {
    sl_task task;
    sl_task_stack stack;
    sl_event_waiter event;
    _Alignas(8) unsigned char result[];
} resumable_task;

typedef struct {
    sl_task task;
    sl_func entry;
    void *work;
    sl_fp_state fp;
    _Alignas(8) unsigned char result[];
} direct_job;

struct worker {
    sl_worker_stack stack;
    pthread_t thread;
    scheduler *pool;
    ready_queue pinned;
    pthread_cond_t has_work;
    worker *next_idle, **idle_link;
};

struct scheduler {
    pthread_mutex_t lock;
    worker *workers, *idle;
    size_t count;
    ready_queue ready;
    size_t queued, peak_queue;
    uint64_t next_order;
    size_t live, waiting_for_join, max_segment_bytes;
    uint64_t created, completed, direct_jobs, join_parks, event_parks, wakes, budget_yields;
    uint64_t growths, worker_calls;
};

static _Thread_local worker *executor;
static _Thread_local sl_task *running;

static _Noreturn void fail(int code, const char *message) {
    fprintf(stderr, "some-lang: %s\n", message);
    exit(code);
}

static void checked(int error) {
    if (error) fail(2, strerror(error));
}

static void *allocate(size_t count, size_t size) {
    void *memory = calloc(count, size);
    if (!memory) rt_abort("task allocation failed");
    return memory;
}

// Queue policy. The pool lock covers eligibility, publication and sleep.
// Any idle worker can take shared work. A pinned wake must reach its thread.
static void notify_worker(worker *w) {
    if (!w || !w->idle_link) return;
    *w->idle_link = w->next_idle;
    if (w->next_idle) w->next_idle->idle_link = w->idle_link;
    w->idle_link = NULL;
    checked(pthread_cond_signal(&w->has_work));
}

static void idle_until_notified(worker *w) {
    scheduler *pool = w->pool;
    w->next_idle = pool->idle;
    w->idle_link = &pool->idle;
    if (pool->idle) pool->idle->idle_link = &w->next_idle;
    pool->idle = w;
    do {
        checked(pthread_cond_wait(&w->has_work, &pool->lock));
    } while (w->idle_link);
}

static void enqueue(sl_task *task) {
    scheduler *pool = task->pool;
    worker *bound = task->affinity;
    ready_queue *queue = bound ? &bound->pinned : &pool->ready;
    task->state = READY;
    task->order = pool->next_order++;
    if (queue->tail) queue->tail->next = task;
    else queue->head = task;
    queue->tail = task;
    if (++pool->queued > pool->peak_queue) pool->peak_queue = pool->queued;
    notify_worker(bound ? bound : pool->idle);
}

// Only this worker can run its pinned tasks. If another worker can take
// shared work, let it do so. Otherwise pick the oldest eligible task.
static ready_queue *eligible(worker *w) {
    ready_queue *shared = &w->pool->ready;
    ready_queue *local = &w->pinned;
    if (local->head && (!shared->head || w->pool->idle || local->head->order < shared->head->order))
        return local;
    return shared;
}

static sl_task *acquire(worker *w) {
    scheduler *pool = w->pool;
    pthread_mutex_lock(&pool->lock);
    ready_queue *queue;
    while (!(queue = eligible(w))->head && pool->live)
        idle_until_notified(w);
    sl_task *task = queue->head;
    if (task) {
        queue->head = task->next;
        if (!queue->head) queue->tail = NULL;
        --pool->queued;
        task->next = NULL;
        task->state = RUNNING;
        if (queue == &w->pinned && pool->ready.head) notify_worker(pool->idle);
    }
    pthread_mutex_unlock(&pool->lock);
    return task;
}

// Execution and publication. Never take the event lock under the pool lock.
static void check_progress(const scheduler *pool) {
    if (pool->live && pool->live == pool->waiting_for_join)
        fail(2, "execution stalled: every unfinished task is waiting for a join");
}

static sl_task *new_task(sl_func entry, void *out, void *env, void **args, size_t result_size,
                         bool direct) {
    size_t header = direct ? sizeof(direct_job) : sizeof(resumable_task);
    if (result_size > SIZE_MAX - header) rt_abort("task result size overflow");
    void *storage = allocate(1, header + result_size);
    sl_task *task = storage;
    task->direct = direct;
    task->result_size = result_size;
    atomic_init(&task->cancel, false);
    if (direct) {
        direct_job *job = storage;
        job->entry = entry;
        job->work = env;
        sl_save_fp(&job->fp);
        task->result = job->result;
    } else {
        resumable_task *frame = storage;
        task->result = frame->result;
        sl_stack_init(&frame->stack, entry, result_size ? task->result : out, env, args);
    }
    return task;
}

static sl_task *start(scheduler *pool, sl_task *task, sl_scope *scope) {
    task->pool = pool;
    task->target = scope ? &scope->children : &task->done;
    pthread_mutex_lock(&pool->lock);
    ++task->target->pending;
    ++pool->live;
    ++pool->created;
    enqueue(task);
    pthread_mutex_unlock(&pool->lock);
    // A scoped child can already have completed and released its storage.
    return scope ? NULL : task;
}

static resumable_task *current_frame(void) {
    if (!running) fail(4, "waiting requires a running task");
    if (running->direct) fail(4, "a NoPark job attempted to suspend");
    return (resumable_task *)running;
}

// Registration can race with a wake before the running worker saves its
// stack. Only that worker can publish a PARKING task, after sl_stack_resume
// returns. A later wake owns the handoff from WAITING to READY.
static void begin_park(sl_task *task) {
    if (task->state != RUNNING) fail(4, "invalid task wait");
    task->state = PARKING;
}

static void wake(sl_task *task) {
    ++task->pool->wakes;
    if (task->state == PARKING) task->state = RESCHEDULE;
    else if (task->state == WAITING) enqueue(task);
    else fail(4, "invalid task wake");
}

static void commit_suspend(sl_task *task) {
    scheduler *pool = task->pool;
    pthread_mutex_lock(&pool->lock);
    if (task->state == RESCHEDULE) enqueue(task);
    else if (task->state == PARKING) task->state = WAITING;
    else fail(4, "invalid task suspension");
    pthread_mutex_unlock(&pool->lock);
}

static sl_task_stack *join_locked(scheduler *pool, completion *target) {
    if (!target->pending) return NULL;
    if (target->waiter) fail(4, "invalid task join");
    begin_park(running);
    target->waiter = running;
    ++pool->waiting_for_join;
    ++pool->join_parks;
    check_progress(pool);
    return &current_frame()->stack;
}

static void park_event(sl_event_waiter *waiter) {
    sl_task *task = waiter->context;
    scheduler *pool = task->pool;
    pthread_mutex_lock(&pool->lock);
    begin_park(task);
    ++pool->event_parks;
    pthread_mutex_unlock(&pool->lock);
}

static void wake_event(sl_event_waiter *waiter) {
    sl_task *task = waiter->context;
    scheduler *pool = task->pool;
    pthread_mutex_lock(&pool->lock);
    wake(task);
    pthread_mutex_unlock(&pool->lock);
}

static sl_event_waiter *task_waiter(resumable_task *frame) {
    frame->event = (sl_event_waiter){.context = running, .park = park_event, .wake = wake_event};
    return &frame->event;
}

sl_task_stack *sl_scheduler_wait_event(void *handle) {
    resumable_task *frame = current_frame();
    return sl_event_subscribe(task_waiter(frame), handle) ? &frame->stack : NULL;
}

sl_task_stack *sl_scheduler_select(void *selector, int64_t *winner) {
    resumable_task *frame = current_frame();
    return sl_selector_subscribe(task_waiter(frame), selector, winner) ? &frame->stack : NULL;
}

static void finish(sl_task *task, sl_task_stack *stack) {
    scheduler *pool = task->pool;
    completion *target = task->target;
    bool scoped = target != &task->done;
    if (stack) sl_stack_destroy(stack);
    pthread_mutex_lock(&pool->lock);
    task->state = COMPLETED;
    if (stack) {
        pool->growths += stack->growths;
        pool->worker_calls += stack->worker_calls;
        if (stack->peak_capacity > pool->max_segment_bytes)
            pool->max_segment_bytes = stack->peak_capacity;
    } else {
        ++pool->direct_jobs;
    }
    ++pool->completed;
    --pool->live;
    if (--target->pending == 0 && target->waiter) {
        --pool->waiting_for_join;
        wake(target->waiter);
        target->waiter = NULL;
    }
    check_progress(pool);
    if (!pool->live)
        while (pool->idle) notify_worker(pool->idle);
    // A joiner can consume the result as soon as the lock is released.
    pthread_mutex_unlock(&pool->lock);
    if (scoped) free(task);
}

static void run_direct(direct_job *job) {
    sl_fp_state saved;
    sl_save_fp(&saved);
    sl_restore_fp(&job->fp);
    job->entry(job->task.result, job->work, NULL);
    sl_restore_fp(&saved);
}

// The gate only calls this on the worker stack after the task spends its
// budget. It restores the task stack before suspending the continuation.
static sl_task_stack *poll_budget(void) {
    resumable_task *frame = current_frame();
    frame->stack.budget = SL_CALL_BUDGET;
    scheduler *pool = running->pool;
    pthread_mutex_lock(&pool->lock);
    bool rotate = eligible(executor)->head != NULL;
    if (rotate) {
        running->state = RESCHEDULE;
        ++pool->budget_yields;
    }
    pthread_mutex_unlock(&pool->lock);
    return rotate ? &frame->stack : NULL;
}

static void *worker_loop(void *arg) {
    worker *w = arg;
    executor = w;
    sl_stack_worker_enter(&w->stack);
    w->stack.poll = poll_budget;
    sl_task *task;
    while ((task = acquire(w))) {
        running = task;
        sl_task_stack *stack = NULL;
        if (task->direct) {
            run_direct((direct_job *)task);
        } else {
            stack = &current_frame()->stack;
            sl_stack_resume(&w->stack, stack);
        }
        running = NULL;
        if (!stack || stack->finished) finish(task, stack);
        else commit_suspend(task);
    }
    sl_stack_worker_leave(&w->stack);
    executor = NULL;
    return NULL;
}

void sl_scheduler_pin(void) {
    if (!running) fail(4, "pin requires a running task");
    running->affinity = executor;
}

sl_task *sl_scheduler_spawn(sl_func entry, size_t result_size, void *work) {
    if (!running) fail(4, "spawn requires a running task");
    return start(running->pool, new_task(entry, NULL, work, NULL, result_size, false), NULL);
}

sl_task *sl_scheduler_spawn_sync(sl_func entry, size_t result_size, void *work) {
    if (!running) fail(4, "spawn requires a running task");
    return start(running->pool, new_task(entry, NULL, work, NULL, result_size, true), NULL);
}

static sl_task_stack *wait_for(completion *target) {
    scheduler *pool = running->pool;
    pthread_mutex_lock(&pool->lock);
    sl_task_stack *stack = join_locked(pool, target);
    pthread_mutex_unlock(&pool->lock);
    return stack;
}

sl_task_stack *sl_scheduler_wait(sl_task *child) {
    if (!running) fail(4, "join requires a running task");
    return wait_for(&child->done);
}

sl_scope *sl_scheduler_scope_new(void) {
    if (!running) fail(4, "scope requires a running task");
    sl_scope *scope = allocate(1, sizeof(*scope));
    scope->owner = running;
    return scope;
}

void sl_scheduler_scope_spawn(sl_scope *scope, sl_func entry, void *work, bool direct) {
    if (!running || running != scope->owner) fail(4, "invalid scope owner");
    // The erased callable ABI stores a one-byte unit result.
    start(running->pool, new_task(entry, NULL, work, NULL, 1, direct), scope);
}

sl_task_stack *sl_scheduler_scope_wait(sl_scope *scope) {
    if (!running || running != scope->owner) fail(4, "invalid scope owner");
    return wait_for(&scope->children);
}

void sl_scheduler_take_result(sl_task *child, void *out) {
    scheduler *pool = child->pool;
    pthread_mutex_lock(&pool->lock);
    if (child->state != COMPLETED) fail(4, "task result is not ready");
    pthread_mutex_unlock(&pool->lock);
    // Completion publishes the bytes to the sole joiner. Moving into the
    // vacant result slot and freeing the task transfers all owned resources.
    if (child->result_size) memcpy(out, child->result, child->result_size);
    free(child);
}

void sl_scheduler_cancel(sl_task *task) { atomic_store(&task->cancel, true); }

int32_t sl_scheduler_cancel_requested(void) {
    return running && atomic_load(&running->cancel);
}

static size_t worker_count(void) {
    const char *setting = getenv("SOME_WORKERS");
    if (!setting) return 2;
    char *end;
    unsigned long n = strtoul(setting, &end, 10);
    if (end == setting || *end || !n || n > SL_MAX_WORKERS)
        fail(2, "SOME_WORKERS is outside the supported range");
    return n;
}

void sl_run_root(void *out, void *env, void **args, sl_func entry) {
    scheduler pool = { .count = worker_count() };
    checked(pthread_mutex_init(&pool.lock, NULL));
    pool.workers = allocate(pool.count, sizeof(*pool.workers));
    for (size_t i = 0; i < pool.count; ++i) {
        worker *w = &pool.workers[i];
        w->pool = &pool;
        checked(pthread_cond_init(&w->has_work, NULL));
    }
    sl_task *root = start(&pool, new_task(entry, out, env, args, 0, false), NULL);
    pthread_attr_t attr;
    checked(pthread_attr_init(&attr));
    checked(pthread_attr_setstacksize(&attr, 8 * 1024 * 1024));
    for (size_t i = 0; i < pool.count; ++i) {
        worker *w = &pool.workers[i];
        checked(pthread_create(&w->thread, &attr, worker_loop, w));
    }
    pthread_attr_destroy(&attr);
    for (size_t i = 0; i < pool.count; ++i) {
        worker *w = &pool.workers[i];
        checked(pthread_join(w->thread, NULL));
        checked(pthread_cond_destroy(&w->has_work));
    }
    const char *stats = getenv("SOME_SCHEDULER_STATS");
    if (stats && strcmp(stats, "1") == 0)
        fprintf(stderr, "some-lang scheduler workers=%zu created=%" PRIu64
                " completed=%" PRIu64 " parks=%" PRIu64 " wakes=%" PRIu64
                " peak_queue=%zu growths=%" PRIu64 " worker_calls=%" PRIu64 " max_segment_bytes=%zu"
                " join_parks=%" PRIu64 " event_parks=%" PRIu64 " budget_yields=%" PRIu64
                " direct_jobs=%" PRIu64 "\n",
                pool.count, pool.created, pool.completed, pool.join_parks + pool.event_parks,
                pool.wakes, pool.peak_queue, pool.growths, pool.worker_calls, pool.max_segment_bytes,
                pool.join_parks, pool.event_parks, pool.budget_yields, pool.direct_jobs);
    pthread_mutex_destroy(&pool.lock);
    free(root);
    free(pool.workers);
}
