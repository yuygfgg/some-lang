#include "calls.h"
#include "scheduler.h"

#include <stdio.h>
#include <stdlib.h>

static _Noreturn void fail(const char *message) {
    fprintf(stderr, "some-lang: %s\n", message);
    exit(4);
}

// One stable allocation holds the control data and the compiler-laid-out
// fields. Only the owning handle moves when passed between language slots.
typedef struct {
    sl_func body;
    const sl_type *layout;
    int32_t copyable;
    _Alignas(8) unsigned char captures[];
} closure;

typedef struct {
    sl_step step;
    sl_frame_cleanup cleanup;
    const sl_type *layout;
    int32_t state;
    _Alignas(8) unsigned char locals[];
} generator;

static void *allocate(size_t header, const sl_type *layout) {
    if (layout->size > SIZE_MAX - header) rt_abort("allocation size overflow");
    void *p = calloc(1, header + layout->size);
    if (!p) rt_abort("allocation failed");
    return p;
}

static void *field_at(unsigned char *data, const sl_type *layout, int32_t index) {
    if ((uint32_t)index >= layout->count) fail("invalid frame projection");
    return data + layout->fields[index].offset;
}

static closure *make_closure(sl_func body, const sl_type *layout, int32_t copyable) {
    closure *c = allocate(sizeof(*c), layout);
    c->body = body;
    c->layout = layout;
    c->copyable = copyable;
    return c;
}

void sl_closure(void *dst, sl_func body, const sl_type *layout, void **captures, int32_t copyable) {
    closure *c = make_closure(body, layout, copyable);
    for (uint32_t i = 0; i < layout->count; ++i) {
        const sl_field *field = &layout->fields[i];
        rt_move(c->captures + field->offset, captures[i], field->type);
    }
    *(void **)dst = c;
}

void *sl_capture(void *env, int32_t field) {
    closure *c = *(void **)env;
    return field_at(c->captures, c->layout, field);
}

void sl_call(void *out, void *closure_slot, void **args) {
    closure *c = *(void **)closure_slot;
    c->body(out, closure_slot, args);
}

static void finish_frame(generator *g) {
    if (g->state < 0) return;
    // The suspension state fixes the order of live roots. Any remaining
    // temporaries are cleaned with the same layout used to construct the frame.
    if (g->cleanup) g->cleanup(g);
    rt_drop(g->locals, g->layout);
    g->state = -1;
}

void *sl_generator(void *dst, sl_step step, sl_frame_cleanup cleanup, const sl_type *layout) {
    generator *g = allocate(sizeof(*g), layout);
    g->step = step;
    g->cleanup = cleanup;
    g->layout = layout;
    *(void **)dst = g;
    return g;
}

void *sl_frame_local(void *frame, int32_t local) {
    generator *g = frame;
    return field_at(g->locals, g->layout, local);
}

int32_t sl_frame_state(void *frame) { return ((generator *)frame)->state; }

void sl_frame_set_state(void *frame, int32_t state) {
    if (state < 0) fail("invalid generator resume state");
    ((generator *)frame)->state = state;
}

void sl_resume(void *out, void *generator_slot, void *item, const sl_type *out_ty) {
    generator *g = *(void **)generator_slot;
    if (g->state >= 0 && g->step(g, item)) {
        rt_opt(out, out_ty, item);
    } else {
        finish_frame(g);
        rt_opt(out, out_ty, NULL);
    }
}

void sl_handle_drop(void *slot, uint32_t kind) {
    void *value = *(void **)slot;
    if (!value) return;
    switch (kind) {
    case SL_CLOSURE: {
        closure *c = value;
        rt_drop(c->captures, c->layout);
        break;
    }
    case SL_GENERATOR:
        finish_frame(value);
        break;
    case SL_TASK:
        fail("dropping an unjoined task");
    default:
        fail("invalid handle type");
    }
    free(value);
    *(void **)slot = NULL;
}

void sl_handle_copy(void *dst, void *src, uint32_t kind) {
    closure *source = *(void **)src;
    if (!source) {
        *(void **)dst = NULL;
        return;
    }
    if (kind != SL_CLOSURE || !source->copyable) fail("copy of a move-only handle");
    closure *copy = make_closure(source->body, source->layout, 1);
    rt_copy(copy->captures, source->captures, source->layout);
    *(void **)dst = copy;
}

void sl_handle_visit(void *slot, uint32_t kind, sl_visit visit, void *context) {
    void *value = *(void **)slot;
    if (!value) return;
    if (kind == SL_CLOSURE) {
        closure *c = value;
        visit(c->captures, c->layout, context);
    } else if (kind == SL_GENERATOR) {
        generator *g = value;
        if (g->state >= 0) visit(g->locals, g->layout, context);
    }
}

// A child owns the closure through cleanup. The direct entry requires a
// NoPark proof for both its invocation and destruction.
static void sl_run_child(void *out, void *work, void **args) {
    sl_call(out, &work, args);
    sl_handle_drop(&work, SL_CLOSURE);
}

static void *take_work(void *work) {
    void *owned = *(void **)work;
    *(void **)work = NULL;
    return owned;
}

void sl_spawn(void *out, void *work, const sl_type *result_ty) {
    *(void **)out = sl_scheduler_spawn(sl_run_child, result_ty->size, take_work(work));
}

void sl_spawn_sync(void *out, void *work, const sl_type *result_ty) {
    *(void **)out = sl_scheduler_spawn_sync(sl_run_child, result_ty->size, take_work(work));
}

void sl_join(void *out, void *task_slot) {
    sl_task *child = *(void **)task_slot;
    *(void **)task_slot = NULL;
    sl_task_stack *wait = sl_scheduler_wait(child);
    if (wait) sl_stack_suspend(wait);
    sl_scheduler_take_result(child, out);
}

void *sl_scope_new(void) { return sl_scheduler_scope_new(); }

void sl_scope_spawn(void *scope, void *work) {
    sl_scheduler_scope_spawn(scope, sl_run_child, take_work(work), false);
}

void sl_scope_spawn_sync(void *scope, void *work) {
    sl_scheduler_scope_spawn(scope, sl_run_child, take_work(work), true);
}

void sl_scope_close(void *scope) {
    sl_task_stack *wait = sl_scheduler_scope_wait(scope);
    if (wait) sl_stack_suspend(wait);
    free(scope);
}

void sl_request_cancel(void *task_slot) {
    sl_scheduler_cancel(*(void **)task_slot);
}

int32_t sl_cancel_requested(void) {
    return sl_scheduler_cancel_requested();
}
