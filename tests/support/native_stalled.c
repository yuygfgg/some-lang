// The source type system cannot create a handle to the root task. Construct one
// to exercise the global stall rule independently of source reachability.
#include "../../src/native/calls.c"
#include <sched.h>

static task root = { .completion = PTHREAD_COND_INITIALIZER };
static task *child;
static rt_cell *root_handle;

static void join_root(rt_cell *out, rt_cell *env, rt_cell **args) {
    (void)env;
    (void)args;
    sl_join(out, root_handle);
}

static void observe_cycle(rt_cell *out, rt_cell *env, rt_cell **args) {
    (void)out;
    (void)env;
    (void)args;
    for (;;) {
        pthread_mutex_lock(&waits);
        bool cycle = child->has_waiter && root.has_waiter;
        pthread_mutex_unlock(&waits);
        if (cycle) break;
        sched_yield();
    }
    puts("last runnable task");
}

int main(void) {
    root.thread = pthread_self();
    root_handle = rt_new();
    rt_external_set(root_handle, &root, &task_ops);
    rt_cell *work = rt_new(), *handle = rt_new();
    sl_closure(work, join_root, 0, NULL, 0);
    sl_spawn(handle, work);
    child = rt_external_get(handle, &task_ops);
    sl_closure(work, observe_cycle, 0, NULL, 0);
    sl_spawn(rt_new(), work);
    sl_join(rt_new(), handle);
    return 1;
}
