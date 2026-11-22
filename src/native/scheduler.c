// Darwin arm64. All C in this translation unit runs on a native thread stack.
#include "scheduler.h"
#include "some_event.h"

#include <inttypes.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct worker worker;
typedef struct scheduler scheduler;

typedef enum { READY, RUNNING, WAIT_JOIN, WAIT_EVENT, COMPLETED } task_state;

typedef struct subscription subscription;
typedef struct {
    atomic_size_t refs;
    bool ready;
    subscription *head;
} external_event;

struct subscription {
    external_event *source;
    sl_task *task;
    subscription **previous, *next;
    int64_t index;
};

typedef struct {
    atomic_size_t refs;
    external_event *cancel;
    external_event **members;
    size_t count, capacity;
} selector;

// External producers can outlive all workers. Event lists never store a
// scheduler pointer after wake. Lock order: event lists, scheduler, worker.
static pthread_mutex_t event_lock = PTHREAD_MUTEX_INITIALIZER;

struct sl_task {
    sl_task_stack stack;
    worker *owner;
    sl_task *next;
    task_state state;
    sl_task *joiner;
    atomic_bool cancel;
    rt_cell *result;
    subscription single, *subscriptions;
    size_t subscribed;
    int64_t *winner;
};

struct worker {
    sl_worker_stack stack;
    pthread_t thread;
    scheduler *pool;
    pthread_mutex_t lock;
    pthread_cond_t has_work;
    sl_task *head, *tail;
    size_t queued, peak_queue;
    bool stop;
};

struct scheduler {
    pthread_mutex_t lock;
    worker *workers;
    size_t count, next_worker;
    size_t live, waiting_for_join, max_segment_bytes;
    uint64_t created, completed, join_parks, event_parks, wakes, growths, worker_calls;
};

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
    if (!memory) fail(3, "task allocation failed");
    return memory;
}

// When both locks are needed, acquire the scheduler lock first.
static void enqueue(sl_task *task) {
    worker *w = task->owner;
    task->state = READY;
    pthread_mutex_lock(&w->lock);
    if (w->tail) w->tail->next = task;
    else w->head = task;
    w->tail = task;
    if (++w->queued > w->peak_queue) w->peak_queue = w->queued;
    pthread_cond_signal(&w->has_work);
    pthread_mutex_unlock(&w->lock);
}

static sl_task *dequeue(worker *w) {
    pthread_mutex_lock(&w->lock);
    while (!w->head && !w->stop) checked(pthread_cond_wait(&w->has_work, &w->lock));
    sl_task *task = w->head;
    if (task) {
        w->head = task->next;
        task->next = NULL;
        if (!w->head) w->tail = NULL;
        --w->queued;
    }
    pthread_mutex_unlock(&w->lock);
    return task;
}

static void check_progress(const scheduler *pool) {
    if (pool->live && pool->live == pool->waiting_for_join)
        fail(2, "execution stalled: every unfinished task is waiting for a join");
}

static sl_task *start(scheduler *pool, sl_func entry, rt_cell *out, rt_cell *env, rt_cell **args) {
    sl_task *task = allocate(1, sizeof(*task));
    task->result = out;
    atomic_init(&task->cancel, false);
    sl_stack_init(&task->stack, entry, out, env, args);
    pthread_mutex_lock(&pool->lock);
    task->owner = &pool->workers[pool->next_worker];
    pool->next_worker = (pool->next_worker + 1) % pool->count;
    ++pool->live;
    ++pool->created;
    enqueue(task);
    pthread_mutex_unlock(&pool->lock);
    return task;
}

// The caller holds the scheduler lock. The owner cannot dispatch its waiting
// task until the task has switched back to that very worker's scheduler stack.
static sl_task_stack *join_locked(scheduler *pool, sl_task *child) {
    if (child->state == COMPLETED) return NULL;
    if (child->joiner || running->state != RUNNING) fail(4, "invalid task join");
    child->joiner = running;
    running->state = WAIT_JOIN;
    ++pool->waiting_for_join;
    ++pool->join_parks;
    check_progress(pool);
    return &running->stack;
}

void *some_event_new(void) {
    external_event *e = allocate(1, sizeof(*e));
    atomic_init(&e->refs, 1);
    return e;
}

void *some_event_retain(void *handle) {
    external_event *e = handle;
    atomic_fetch_add_explicit(&e->refs, 1, memory_order_relaxed);
    return e;
}

void some_event_release(void *handle) {
    external_event *e = handle;
    if (atomic_fetch_sub(&e->refs, 1) == 1) free(e);
}

static void subscribe(sl_task *task, external_event *source, int64_t index) {
    subscription *sub = &task->subscriptions[task->subscribed++];
    *sub = (subscription){
        .source = some_event_retain(source), .task = task, .index = index,
        .previous = &source->head, .next = source->head,
    };
    if (sub->next) sub->next->previous = &sub->next;
    source->head = sub;
}

static void unsubscribe_all(sl_task *task) {
    for (size_t i = 0; i < task->subscribed; ++i) {
        subscription *sub = &task->subscriptions[i];
        *sub->previous = sub->next;
        if (sub->next) sub->next->previous = sub->previous;
        some_event_release(sub->source);
    }
    if (task->subscriptions != &task->single) free(task->subscriptions);
    task->subscriptions = NULL;
    task->subscribed = 0;
    task->winner = NULL;
}

void some_event_signal(void *handle) {
    external_event *source = handle;
    pthread_mutex_lock(&event_lock);
    source->ready = true;
    while (source->head) {
        subscription *sub = source->head;
        sl_task *task = sub->task;
        if (task->winner) *task->winner = sub->index;
        unsubscribe_all(task);
        scheduler *pool = task->owner->pool;
        pthread_mutex_lock(&pool->lock);
        ++pool->wakes;
        enqueue(task);
        pthread_mutex_unlock(&pool->lock);
    }
    pthread_mutex_unlock(&event_lock);
}

static sl_task_stack *wait_sources(external_event **members, size_t count,
                                   external_event *cancel, int64_t *winner) {
    if (!running) fail(4, "waiting on an event requires a running task");
    if (!count || (cancel && cancel->ready)) return NULL;
    for (size_t i = 0; i < count; ++i) {
        if (members[i]->ready) {
            if (winner) *winner = (int64_t)i;
            return NULL;
        }
    }
    size_t n = count + (cancel != NULL);
    running->subscriptions = n == 1 ? &running->single : allocate(n, sizeof(subscription));
    running->winner = winner;
    // Prepend in reverse order so duplicate members choose the first index.
    for (size_t i = count; i > 0; --i) subscribe(running, members[i - 1], (int64_t)(i - 1));
    if (cancel) subscribe(running, cancel, -1);
    scheduler *pool = running->owner->pool;
    pthread_mutex_lock(&pool->lock);
    running->state = WAIT_EVENT;
    ++pool->event_parks;
    pthread_mutex_unlock(&pool->lock);
    return &running->stack;
}

sl_task_stack *sl_scheduler_wait_event(void *handle) {
    external_event *e = handle;
    pthread_mutex_lock(&event_lock);
    sl_task_stack *ticket = wait_sources(&e, 1, NULL, NULL);
    pthread_mutex_unlock(&event_lock);
    return ticket;
}

void *some_selector_new(void) {
    selector *s = allocate(1, sizeof(*s));
    atomic_init(&s->refs, 1);
    s->cancel = some_event_new();
    return s;
}

void *some_selector_retain(void *handle) {
    selector *s = handle;
    atomic_fetch_add_explicit(&s->refs, 1, memory_order_relaxed);
    return s;
}

void some_selector_cancel(void *handle) {
    some_event_signal(((selector *)handle)->cancel);
}

void some_selector_release(void *handle) {
    selector *s = handle;
    if (atomic_fetch_sub(&s->refs, 1) != 1) return;
    some_selector_cancel(s);
    some_event_release(s->cancel);
    for (size_t i = 0; i < s->count; ++i) some_event_release(s->members[i]);
    free(s->members);
    free(s);
}

int64_t some_selector_add(void *handle, void *source) {
    selector *s = handle;
    pthread_mutex_lock(&event_lock);
    int64_t index = -1;
    if (!s->cancel->ready) {
        if (s->count == s->capacity) {
            if (s->capacity > SIZE_MAX / 2 / sizeof(*s->members)) fail(3, "selector is too large");
            size_t n = s->capacity ? s->capacity * 2 : 4;
            external_event **members = realloc(s->members, n * sizeof(*members));
            if (!members) fail(3, "selector allocation failed");
            s->members = members;
            s->capacity = n;
        }
        index = (int64_t)s->count;
        s->members[s->count++] = some_event_retain(source);
    }
    pthread_mutex_unlock(&event_lock);
    return index;
}

sl_task_stack *sl_scheduler_select(void *handle, int64_t *winner) {
    selector *s = handle;
    *winner = -1;
    pthread_mutex_lock(&event_lock);
    sl_task_stack *ticket = wait_sources(s->members, s->count, s->cancel, winner);
    pthread_mutex_unlock(&event_lock);
    return ticket;
}

/* Keep the language's private, movable owner distinct from an arbitrary
   foreign handle. Only the wait library converts its own handles. */
uintptr_t some_wait_key(void *handle) { return (uintptr_t)handle; }
void *some_wait_handle(uintptr_t key) { return (void *)key; }

static void stop_workers(scheduler *pool) {
    for (size_t i = 0; i < pool->count; ++i) {
        worker *w = &pool->workers[i];
        pthread_mutex_lock(&w->lock);
        w->stop = true;
        pthread_cond_signal(&w->has_work);
        pthread_mutex_unlock(&w->lock);
    }
}

static void finish(sl_task *task) {
    scheduler *pool = task->owner->pool;
    uint64_t growths = task->stack.growths;
    uint64_t calls = task->stack.worker_calls;
    size_t peak = task->stack.peak_capacity;
    sl_stack_destroy(&task->stack);
    pthread_mutex_lock(&pool->lock);
    task->state = COMPLETED;
    pool->growths += growths;
    pool->worker_calls += calls;
    if (peak > pool->max_segment_bytes) pool->max_segment_bytes = peak;
    ++pool->completed;
    --pool->live;
    if (task->joiner) {
        --pool->waiting_for_join;
        ++pool->wakes;
        enqueue(task->joiner);
        task->joiner = NULL;
    }
    check_progress(pool);
    if (!pool->live) stop_workers(pool);
    // A waiter can release the task as soon as we release this lock.
    pthread_mutex_unlock(&pool->lock);
}

static void *worker_loop(void *arg) {
    worker *w = arg;
    sl_stack_worker_enter(&w->stack);
    sl_task *task;
    while ((task = dequeue(w))) {
        pthread_mutex_lock(&w->pool->lock);
        task->state = RUNNING;
        pthread_mutex_unlock(&w->pool->lock);
        running = task;
        sl_stack_resume(&w->stack, &task->stack);
        running = NULL;
        if (task->stack.finished) finish(task);
    }
    sl_stack_worker_leave(&w->stack);
    return NULL;
}

sl_task *sl_scheduler_spawn(sl_func entry, rt_cell *result, rt_cell *work) {
    if (!running) fail(4, "spawn requires a running task");
    return start(running->owner->pool, entry, result, work, NULL);
}

sl_task_stack *sl_scheduler_wait(sl_task *child) {
    if (!running) fail(4, "join requires a running task");
    scheduler *pool = running->owner->pool;
    pthread_mutex_lock(&pool->lock);
    sl_task_stack *stack = join_locked(pool, child);
    pthread_mutex_unlock(&pool->lock);
    return stack;
}

rt_cell *sl_scheduler_take_result(sl_task *child) {
    scheduler *pool = child->owner->pool;
    pthread_mutex_lock(&pool->lock);
    if (child->state != COMPLETED) fail(4, "task result is not ready");
    rt_cell *result = child->result;
    pthread_mutex_unlock(&pool->lock);
    free(child);
    return result;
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

void sl_run_root(rt_cell *out, rt_cell *env, rt_cell **args, sl_func entry) {
    scheduler pool = { .count = worker_count() };
    checked(pthread_mutex_init(&pool.lock, NULL));
    pool.workers = allocate(pool.count, sizeof(*pool.workers));
    for (size_t i = 0; i < pool.count; ++i) {
        worker *w = &pool.workers[i];
        w->pool = &pool;
        checked(pthread_mutex_init(&w->lock, NULL));
        checked(pthread_cond_init(&w->has_work, NULL));
    }
    sl_task *root = start(&pool, entry, out, env, args);
    pthread_attr_t attr;
    checked(pthread_attr_init(&attr));
    checked(pthread_attr_setstacksize(&attr, 8 * 1024 * 1024));
    for (size_t i = 0; i < pool.count; ++i) {
        worker *w = &pool.workers[i];
        checked(pthread_create(&w->thread, &attr, worker_loop, w));
    }
    pthread_attr_destroy(&attr);
    size_t peak = 0;
    for (size_t i = 0; i < pool.count; ++i) {
        worker *w = &pool.workers[i];
        checked(pthread_join(w->thread, NULL));
        if (w->peak_queue > peak) peak = w->peak_queue;
        pthread_cond_destroy(&w->has_work);
        pthread_mutex_destroy(&w->lock);
    }
    const char *stats = getenv("SOME_SCHEDULER_STATS");
    if (stats && strcmp(stats, "1") == 0)
        fprintf(stderr, "some-lang scheduler workers=%zu created=%" PRIu64
                " completed=%" PRIu64 " parks=%" PRIu64 " wakes=%" PRIu64
                " peak_queue=%zu growths=%" PRIu64 " worker_calls=%" PRIu64 " max_segment_bytes=%zu"
                " join_parks=%" PRIu64 " event_parks=%" PRIu64 "\n",
                pool.count, pool.created, pool.completed, pool.join_parks + pool.event_parks,
                pool.wakes, peak, pool.growths, pool.worker_calls, pool.max_segment_bytes,
                pool.join_parks, pool.event_parks);
    pthread_mutex_destroy(&pool.lock);
    free(root);
    free(pool.workers);
}
