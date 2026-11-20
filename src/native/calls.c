#include "calls.h"

#include <pthread.h>
#include <stdbool.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static _Noreturn void fail(int code, const char *message) {
    fprintf(stderr, "some-lang: %s\n", message);
    exit(code);
}

static void *allocate(size_t count, size_t size) {
    void *p = calloc(count, size);
    if (!p && count) fail(3, "allocation failed");
    return p;
}

typedef struct {
    int32_t count;
    rt_cell **cells;
} slots;

static slots make_slots(int32_t count) {
    if (count < 0) fail(4, "invalid frame layout");
    slots s = { count, allocate((size_t)count, sizeof(rt_cell *)) };
    for (int32_t i = 0; i < count; ++i) s.cells[i] = rt_new();
    return s;
}

static rt_cell *get_slot(slots *s, int32_t index) {
    if (index < 0 || index >= s->count) fail(4, "invalid frame projection");
    return s->cells[index];
}

static void release_slots(slots *s) {
    rt_cleanup_components((uint64_t)s->count, s->cells);
    for (int32_t i = 0; i < s->count; ++i) rt_free(s->cells[i]);
    free(s->cells);
    *s = (slots){0};
}

static void visit_slots(slots *s, void (*visit)(rt_cell *, void *), void *context) {
    for (int32_t i = 0; i < s->count; ++i) visit(s->cells[i], context);
}

typedef struct {
    sl_func body;
    slots captures;
    int32_t copyable;
} closure;

static closure *make_closure(sl_func body, int32_t count, int32_t copyable) {
    closure *c = allocate(1, sizeof(*c));
    c->body = body;
    c->copyable = copyable;
    c->captures = make_slots(count);
    return c;
}

static void drop_closure(void *p) {
    closure *c = p;
    release_slots(&c->captures);
    free(c);
}

static void *clone_closure(void *p) {
    closure *source = p;
    if (!source->copyable) fail(4, "copy of a move-only closure");
    closure *copy = make_closure(source->body, source->captures.count, 1);
    for (int32_t i = 0; i < source->captures.count; ++i) {
        rt_copy(copy->captures.cells[i], source->captures.cells[i]);
    }
    return copy;
}

static void visit_closure(void *p, void (*visit)(rt_cell *, void *), void *context) {
    visit_slots(&((closure *)p)->captures, visit, context);
}

static const rt_ops closure_ops = { drop_closure, clone_closure, visit_closure };

void sl_closure(rt_cell *dst, sl_func body, int32_t count, rt_cell **captures, int32_t copyable) {
    closure *c = make_closure(body, count, copyable);
    for (int32_t i = 0; i < count; ++i) rt_move(c->captures.cells[i], captures[i]);
    rt_external_set(dst, c, &closure_ops);
}

rt_cell *sl_capture(rt_cell *env, int32_t field) {
    closure *c = rt_external_get(rt_unwrap_ref(env), &closure_ops);
    return get_slot(&c->captures, field);
}

void sl_call(rt_cell *out, rt_cell *env, rt_cell **args) {
    rt_cell *owner = rt_unwrap_ref(env);
    closure *c = rt_external_get(owner, &closure_ops);
    c->body(out, owner, args);
}

typedef struct {
    sl_step step;
    sl_frame_cleanup cleanup;
    slots locals;
    int32_t state;
} generator;

static void finish_frame(generator *g) {
    if (g->state < 0) return;
    if (g->cleanup) g->cleanup(g);
    release_slots(&g->locals);
    g->state = -1;
}

static void drop_frame(void *p) {
    generator *g = p;
    finish_frame(g);
    free(g);
}

static void visit_frame(void *p, void (*visit)(rt_cell *, void *), void *context) {
    visit_slots(&((generator *)p)->locals, visit, context);
}

static const rt_ops frame_ops = { drop_frame, NULL, visit_frame };

void *sl_generator(rt_cell *dst, sl_step step, sl_frame_cleanup cleanup, int32_t count) {
    generator *g = allocate(1, sizeof(*g));
    g->step = step;
    g->cleanup = cleanup;
    g->locals = make_slots(count);
    rt_external_set(dst, g, &frame_ops);
    return g;
}

rt_cell *sl_frame_local(void *frame, int32_t local) {
    return get_slot(&((generator *)frame)->locals, local);
}

int32_t sl_frame_state(void *frame) { return ((generator *)frame)->state; }

void sl_frame_set_state(void *frame, int32_t state) {
    if (state < 0) fail(4, "invalid generator resume state");
    ((generator *)frame)->state = state;
}

void sl_resume(rt_cell *out, rt_cell *receiver) {
    rt_cell *owner = rt_unwrap_ref(receiver);
    generator *g = rt_external_get(owner, &frame_ops);
    if (owner != receiver) rt_drop(receiver);
    if (g->state < 0) {
        rt_opt(out, NULL);
        return;
    }
    rt_cell *item = rt_new();
    if (g->step(g, item)) {
        rt_opt(out, item);
    } else {
        finish_frame(g);
        rt_opt(out, NULL);
    }
    rt_free(item);
}

typedef struct task {
    pthread_t thread;
    atomic_bool cancel;
    pthread_cond_t completion;
    bool completed, has_waiter;
    rt_cell *work;
    rt_cell *result;
} task;

static _Thread_local task *current_task;
static pthread_mutex_t waits = PTHREAD_MUTEX_INITIALIZER;
// Includes the root thread. Only join suspends a language task.
static size_t runnable = 1;

static void park_task(void) {
    if (--runnable == 0) fail(2, "execution stalled: every unfinished task is waiting for a join");
}

static void *run_worker(void *p) {
    task *t = p;
    current_task = t;
    sl_call(t->result, t->work, NULL);
    rt_free(t->work);
    current_task = NULL;
    pthread_mutex_lock(&waits);
    t->completed = true;
    // Completion transfers this runnable slot to an existing waiter.
    if (t->has_waiter) pthread_cond_signal(&t->completion);
    else park_task();
    pthread_mutex_unlock(&waits);
    return NULL;
}

static void unjoined_task(void *p) {
    (void)p;
    fail(4, "dropping an unjoined task");
}

static const rt_ops task_ops = { unjoined_task, NULL, NULL };

void sl_spawn(rt_cell *out, rt_cell *work) {
    task *t = allocate(1, sizeof(*t));
    t->work = rt_new();
    t->result = rt_new();
    atomic_init(&t->cancel, 0);
    rt_move(t->work, work);
    int error = pthread_cond_init(&t->completion, NULL);
    if (error) fail(2, strerror(error));
    pthread_mutex_lock(&waits);
    ++runnable;
    pthread_mutex_unlock(&waits);
    error = pthread_create(&t->thread, NULL, run_worker, t);
    if (error) fail(2, strerror(error));
    rt_external_set(out, t, &task_ops);
}

void sl_request_cancel(rt_cell *handle) {
    task *t = rt_external_get(rt_unwrap_ref(handle), &task_ops);
    atomic_store(&t->cancel, 1);
}

int32_t sl_cancel_requested(void) {
    return current_task && atomic_load(&current_task->cancel);
}

void sl_join(rt_cell *out, rt_cell *handle) {
    task *t = rt_take_external(handle, &task_ops);
    pthread_mutex_lock(&waits);
    if (!t->completed) {
        t->has_waiter = true;
        park_task();
        while (!t->completed) {
            int error = pthread_cond_wait(&t->completion, &waits);
            if (error) fail(2, strerror(error));
        }
    }
    pthread_mutex_unlock(&waits);
    int error = pthread_join(t->thread, NULL);
    if (error) fail(2, strerror(error));
    pthread_cond_destroy(&t->completion);
    rt_move(out, t->result);
    rt_free(t->result);
    free(t);
}
