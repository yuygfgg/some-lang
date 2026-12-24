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

// A scope has one producer. It can enroll children while earlier ones finish.
// Only the pool lock protects the waiter and the final completion.
typedef struct {
    atomic_size_t pending;
    sl_task *waiter;
} completion;

struct sl_scope {
    sl_task *owner;
    completion children;
};

struct sl_task {
    scheduler *pool;
    worker *affinity, *last;
    sl_task *next;
    uint64_t order;
    _Atomic(task_state) state;
    uint64_t event_parks, wakes;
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
    pthread_mutex_t queue_lock;
    ready_queue ready, pinned;
    atomic_bool stealable;
    uint64_t next_order;
    size_t victim;
    unsigned local_runs;
    sl_task *reserved;
    uint64_t budget_yields;
    pthread_cond_t has_work;
    worker *next_idle, **idle_link;
};

struct scheduler {
    pthread_mutex_t lock;
    // The entry thread runs only the root. It never joins the idle list.
    sl_task *root;
    pthread_cond_t root_ready;
    worker *workers, *idle;
    _Atomic(worker *) thief;
    size_t count;
    atomic_bool searching_or_idle;
    bool collect_stats;
    atomic_size_t queued, peak_queue;
    atomic_size_t live;
    size_t waiting_for_join, max_segment_bytes;
    _Atomic(uint64_t) created;
    uint64_t completed, direct_jobs, join_parks, event_parks, wakes, budget_yields;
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

// The pool lock protects sleepers and joins. Each worker owns
// two FIFOs under one queue lock. Thieves can take only unpinned tasks.
// A worker never takes the pool lock while holding a queue lock.
static void notify_worker(worker *w) {
    if (!w || !w->idle_link) return;
    *w->idle_link = w->next_idle;
    if (w->next_idle) w->next_idle->idle_link = w->idle_link;
    w->idle_link = NULL;
    if (!w->pool->idle) atomic_store(&w->pool->searching_or_idle, false);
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
    if (pool->thief == w) pool->thief = NULL;
}

// Coalesce notifications until the designated thief starts its search.
// It wakes another worker if work remains after it takes a task.
static void wake_thief(scheduler *pool) {
    if (pool->thief || !pool->idle) return;
    pool->thief = pool->idle;
    notify_worker(pool->idle);
}

static bool has_stealable_work(scheduler *pool) {
    for (size_t i = 0; i < pool->count; ++i)
        if (atomic_load(&pool->workers[i].stealable)) return true;
    return false;
}

// Return true if this is the first job in the worker's combined FIFO.
static bool push(worker *w, sl_task *task) {
    scheduler *pool = w->pool;
    ready_queue *queue = task->affinity ? &w->pinned : &w->ready;
    pthread_mutex_lock(&w->queue_lock);
    bool first = !w->ready.head && !w->pinned.head;
    atomic_store_explicit(&task->state, READY, memory_order_relaxed);
    task->order = w->next_order++;
    if (queue->tail) queue->tail->next = task;
    else {
        queue->head = task;
        if (queue == &w->ready) atomic_store(&w->stealable, true);
    }
    queue->tail = task;
    if (pool->collect_stats) {
        size_t n = atomic_fetch_add_explicit(&pool->queued, 1, memory_order_relaxed) + 1;
        size_t peak = atomic_load_explicit(&pool->peak_queue, memory_order_relaxed);
        while (peak < n && !atomic_compare_exchange_weak(&pool->peak_queue, &peak, n)) {}
    }
    pthread_mutex_unlock(&w->queue_lock);
    return first;
}

// Called with the pool lock for remote joins and external notifications.
static void enqueue_locked(sl_task *task) {
    scheduler *pool = task->pool;
    if (task == pool->root) {
        task->state = READY;
        checked(pthread_cond_signal(&pool->root_ready));
        return;
    }
    worker *bound = task->affinity;
    worker *target = bound ? bound : pool->idle;
    if (!target) target = task->last ? task->last : &pool->workers[0];
    push(target, task);
    notify_worker(bound ? bound : pool->idle);
}

// A worker keeps a peer it just woke local. A producer outside the pool
// must keep the pool alive through its last access after publication.
static void publish(sl_task *task) {
    scheduler *pool = task->pool;
    if (!executor || executor->pool != pool || task == pool->root) {
        pthread_mutex_lock(&pool->lock);
        enqueue_locked(task);
        pthread_mutex_unlock(&pool->lock);
        return;
    }
    worker *bound = task->affinity;
    push(bound ? bound : executor, task);
    // A notified thief clears its designation before checking the queues.
    // A pinned task needs its own worker, even during that search.
    if (atomic_load(&pool->searching_or_idle) && (bound || !atomic_load(&pool->thief))) {
        pthread_mutex_lock(&pool->lock);
        if (bound) notify_worker(bound);
        else wake_thief(pool);
        pthread_mutex_unlock(&pool->lock);
    }
}

static sl_task *take(worker *w, worker *from) {
    if (from != w && !atomic_load(&from->stealable)) return NULL;
    pthread_mutex_lock(&from->queue_lock);
    ready_queue *q = &from->ready;
    if (from == w && w->pinned.head && (!q->head || w->pinned.head->order < q->head->order))
        q = &w->pinned;
    sl_task *task = q->head;
    if (task) {
        q->head = task->next;
        if (!q->head) {
            q->tail = NULL;
            if (q == &from->ready) atomic_store(&from->stealable, false);
        }
        if (w->pool->collect_stats)
            atomic_fetch_sub_explicit(&w->pool->queued, 1, memory_order_relaxed);
        task->next = NULL;
        task->last = w;
        atomic_store_explicit(&task->state, RUNNING, memory_order_relaxed);
    }
    pthread_mutex_unlock(&from->queue_lock);
    return task;
}

static worker *next_queue(worker *w) {
    if (++w->victim == w->pool->count) w->victim = 0;
    return &w->pool->workers[w->victim];
}

// A busy local queue must not strand work behind a blocked peer. Visit
// one other queue periodically, and search all queues before sleeping.
static sl_task *find_work(worker *w) {
    if (++w->local_runs == SL_CALL_BUDGET) {
        w->local_runs = 0;
        sl_task *peer = take(w, next_queue(w));
        if (peer) return peer;
    }
    sl_task *task = take(w, w);
    if (task) return task;
    for (size_t i = 1; i < w->pool->count; ++i) {
        worker *from = next_queue(w);
        if (from == w) from = next_queue(w);
        task = take(w, from);
        if (task) return task;
    }
    return NULL;
}

static sl_task *acquire(worker *w) {
    if (w->reserved) {
        sl_task *next = w->reserved;
        w->reserved = NULL;
        return next;
    }
    sl_task *task = find_work(w);
    if (task) return task;

    scheduler *pool = w->pool;
    pthread_mutex_lock(&pool->lock);
    while (pool->live) {
        // Announce the search before rechecking every queue. The stealable
        // flag and this announcement use sequentially consistent ordering.
        // A concurrent publisher either precedes that check or sees the
        // announcement and takes the pool lock before attempting a wake.
        atomic_store(&pool->searching_or_idle, true);
        task = find_work(w);
        if (task) {
            if (!pool->idle) atomic_store(&pool->searching_or_idle, false);
            else if (!pool->thief && has_stealable_work(pool)) wake_thief(pool);
            break;
        }
        idle_until_notified(w);
    }
    pthread_mutex_unlock(&pool->lock);
    return task;
}

// Execution and publication. Never take the event lock under the pool lock.
static void check_progress(const scheduler *pool) {
    size_t live = atomic_load(&pool->live);
    if (live && live == pool->waiting_for_join)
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
    atomic_init(&task->state, READY);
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
    // The owner cannot join until start returns. Count the child before
    // publication. The queue lock publishes its initialized state.
    if (scope) atomic_fetch_add_explicit(&scope->children.pending, 1, memory_order_relaxed);
    else atomic_init(&task->done.pending, 1);
    atomic_fetch_add_explicit(&pool->live, 1, memory_order_relaxed);
    if (pool->collect_stats)
        atomic_fetch_add_explicit(&pool->created, 1, memory_order_relaxed);
    publish(task);
    // A scoped child can already have completed and released its storage.
    return scope ? NULL : task;
}

static resumable_task *current_frame(void) {
    if (!running) fail(4, "waiting requires a running task");
    if (running->direct) fail(4, "a NoPark job attempted to suspend");
    return (resumable_task *)running;
}

// The notifier and the worker saving the stack meet at PARKING. Only
// the second participant publishes. An early wake leaves RESCHEDULE for
// the worker. A late wake acquires the stack saved before WAITING.
static void begin_park(sl_task *task) {
    if (atomic_load_explicit(&task->state, memory_order_relaxed) != RUNNING)
        fail(4, "invalid task wait");
    atomic_store_explicit(&task->state, PARKING, memory_order_relaxed);
}

static bool wake(sl_task *task) {
    ++task->wakes;
    task_state prior = atomic_exchange(&task->state, RESCHEDULE);
    if (prior != PARKING && prior != WAITING) fail(4, "invalid task wake");
    return prior == WAITING;
}

static void commit_suspend(sl_task *task) {
    task_state prior = PARKING;
    if (atomic_compare_exchange_strong(&task->state, &prior, WAITING)) return;
    if (prior != RESCHEDULE) fail(4, "invalid task suspension");
    publish(task);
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

static void begin_event_wait(sl_task *task) {
    begin_park(task);
    ++task->event_parks;
}

static void park_event(sl_event_waiter *waiter) {
    begin_event_wait(waiter->context);
}

bool sl_scheduler_is_parallel(void) {
    return running->pool->count > 1;
}

// A single producer owns the only wake. PARKING already handles a
// completion racing the stack save, so no event or subscription is needed.
sl_task_stack *sl_scheduler_park(void **ticket) {
    resumable_task *frame = current_frame();
    begin_event_wait(running);
    *ticket = running;
    return &frame->stack;
}

void sl_scheduler_resume(void *const *tickets, size_t count) {
    // Each outstanding ticket keeps its pool alive. Release the pool
    // lock before switching pools, and never revisit a published task.
    size_t i = 0;
    while (i < count) {
        sl_task *task = tickets[i];
        scheduler *pool = task->pool;
        pthread_mutex_lock(&pool->lock);
        for (; i < count; ++i) {
            task = tickets[i];
            if (task->pool != pool) break;
            if (wake(task)) enqueue_locked(task);
        }
        pthread_mutex_unlock(&pool->lock);
    }
}

static void wake_event(sl_event_waiter *waiter) {
    sl_task *task = waiter->context;
    if (wake(task)) publish(task);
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
    pool->event_parks += task->event_parks;
    pool->wakes += task->wakes;
    ++pool->completed;
    --pool->live;
    if (--target->pending == 0 && target->waiter) {
        --pool->waiting_for_join;
        sl_task *parent = target->waiter;
        target->waiter = NULL;
        // The parent may release the scope as soon as it resumes.
        if (wake(parent)) {
            // We can run the parent next without waking an idle worker.
            // Respect affinity and let a thief help with a local backlog.
            if (parent == pool->root || (parent->affinity && parent->affinity != executor))
                enqueue_locked(parent);
            else if (!push(executor, parent))
                wake_thief(pool);
        }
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

// Claim the next turn before offering the current task to other workers.
// A pinned task on another worker cannot cause an empty rotation.
static sl_task_stack *poll_budget(void) {
    resumable_task *frame = current_frame();
    frame->stack.budget = SL_CALL_BUDGET;
    executor->reserved = find_work(executor);
    if (!executor->reserved) return NULL;
    ++executor->budget_yields;
    atomic_store_explicit(&running->state, RESCHEDULE, memory_order_relaxed);
    return &frame->stack;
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

// Only the root runs on this thread. Leave the budget poll disabled and
// executor unset so each child goes straight to the pool.
static void run_root(scheduler *pool) {
    sl_worker_stack thread;
    sl_stack_worker_enter(&thread);
    running = pool->root;
    sl_task_stack *stack = &current_frame()->stack;
    for (;;) {
        running->state = RUNNING;
        sl_stack_resume(&thread, stack);
        if (stack->finished) break;
        commit_suspend(running);
        pthread_mutex_lock(&pool->lock);
        while (running->state != READY)
            checked(pthread_cond_wait(&pool->root_ready, &pool->lock));
        pthread_mutex_unlock(&pool->lock);
    }
    running = NULL;
    finish(pool->root, stack);
    sl_stack_worker_leave(&thread);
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
    atomic_init(&scope->children.pending, 0);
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
    const char *stats = getenv("SOME_SCHEDULER_STATS");
    scheduler pool = { .count = worker_count(), .collect_stats = stats && !strcmp(stats, "1") };
    checked(pthread_mutex_init(&pool.lock, NULL));
    checked(pthread_cond_init(&pool.root_ready, NULL));
    pool.workers = allocate(pool.count, sizeof(*pool.workers));
    for (size_t i = 0; i < pool.count; ++i) {
        worker *w = &pool.workers[i];
        w->pool = &pool;
        atomic_init(&w->stealable, false);
        checked(pthread_mutex_init(&w->queue_lock, NULL));
        checked(pthread_cond_init(&w->has_work, NULL));
    }
    pool.root = new_task(entry, out, env, args, 0, false);
    start(&pool, pool.root, NULL);
    pthread_attr_t attr;
    checked(pthread_attr_init(&attr));
    checked(pthread_attr_setstacksize(&attr, 8 * 1024 * 1024));
    for (size_t i = 0; i < pool.count; ++i) {
        worker *w = &pool.workers[i];
        checked(pthread_create(&w->thread, &attr, worker_loop, w));
    }
    pthread_attr_destroy(&attr);
    run_root(&pool);
    // A thief can still consult a peer's queue after that peer has exited.
    for (size_t i = 0; i < pool.count; ++i)
        checked(pthread_join(pool.workers[i].thread, NULL));
    for (size_t i = 0; i < pool.count; ++i) {
        worker *w = &pool.workers[i];
        pool.budget_yields += w->budget_yields;
        checked(pthread_cond_destroy(&w->has_work));
        checked(pthread_mutex_destroy(&w->queue_lock));
    }
    if (pool.collect_stats)
        fprintf(stderr, "some-lang scheduler workers=%zu created=%" PRIu64
                " completed=%" PRIu64 " parks=%" PRIu64 " wakes=%" PRIu64
                " peak_queue=%zu growths=%" PRIu64 " worker_calls=%" PRIu64 " max_segment_bytes=%zu"
                " join_parks=%" PRIu64 " event_parks=%" PRIu64 " budget_yields=%" PRIu64
                " direct_jobs=%" PRIu64 "\n",
                pool.count, pool.created, pool.completed, pool.join_parks + pool.event_parks,
                pool.wakes, pool.peak_queue, pool.growths, pool.worker_calls, pool.max_segment_bytes,
                pool.join_parks, pool.event_parks, pool.budget_yields, pool.direct_jobs);
    checked(pthread_cond_destroy(&pool.root_ready));
    pthread_mutex_destroy(&pool.lock);
    free(pool.root);
    free(pool.workers);
}
