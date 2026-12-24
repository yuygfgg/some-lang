// Exercise wait registration and publication at points that source code cannot
// select. The task entry below uses the same checked assembly gate as a program.
#define _POSIX_C_SOURCE 200809L
#include "scheduler.c"
#include <assert.h>
#include <fenv.h>
#include <time.h>

extern void sl_test_entry(void *, void *, void **);

typedef struct script script;
struct script {
    sl_task_stack *(*step)(script *);
    unsigned calls;
};

void sl_test_step(void *out, void *env, void **args) {
    (void)args;
    script *s = env;
    *(sl_task_stack **)out = s->step(s);
    ++s->calls;
}

static sl_task *spawn_script(script *s) {
    return sl_scheduler_spawn(sl_test_entry, 0, s);
}

// A join cycle is only a stall after its last runnable sibling finishes.
static sl_task_stack *wait_on_root(script *s) {
    assert(s->calls == 0);
    return sl_scheduler_wait(running->pool->root);
}

static sl_task_stack *observe_cycle(script *s) {
    assert(s->calls == 0);
    scheduler *pool = running->pool;
    pthread_mutex_lock(&pool->lock);
    // The entry thread is also waiting for the scenario to finish.
    assert(pool->live == 4 && pool->waiting_for_join == 3);
    pthread_mutex_unlock(&pool->lock);
    puts("last runnable task");
    return NULL;
}

static sl_task_stack *create_cycle(script *s) {
    assert(s->calls == 0);
    static script child = { wait_on_root }, observer = { observe_cycle };
    sl_task *t = spawn_script(&child);
    spawn_script(&observer);
    return sl_scheduler_wait(t);
}

static pthread_t producer;
static void *later_wake(void *arg) {
    struct timespec delay = { .tv_nsec = 5000000 };
    nanosleep(&delay, NULL);
    some_event_signal(arg);
    some_event_signal(arg);
    some_event_release(arg);
    return NULL;
}

static sl_task_stack *event_races(script *s) {
    scheduler *pool = running->pool;
    sl_task_stack *ticket = NULL;
    if (s->calls == 0) {
        void *early = some_event_new();
        some_event_signal(early);
        some_event_signal(early);
        assert(sl_scheduler_wait_event(early) == NULL);
        some_event_release(early);
        assert(running->event_parks == 0 && running->wakes == 0);
        void *immediate = some_event_new();
        ticket = sl_scheduler_wait_event(immediate);
        some_event_signal(immediate);
        some_event_signal(immediate);
        some_event_release(immediate);
        pthread_mutex_lock(&pool->lock);
        assert(ticket && running->event_parks == 1 && running->wakes == 1);
        assert(running->state == RESCHEDULE && !pool->queued);
        pthread_mutex_unlock(&pool->lock);
    } else if (s->calls == 1) {
        void *source = some_event_new();
        ticket = sl_scheduler_wait_event(source);
        assert(ticket);
        checked(pthread_create(&producer, NULL, later_wake, source));
    } else {
        assert(s->calls == 2 && running->event_parks == 2 && running->wakes == 2);
    }
    if (s->calls == 2) checked(pthread_join(producer, NULL));
    return ticket;
}

static pthread_cond_t registered = PTHREAD_COND_INITIALIZER;
static pthread_cond_t started = PTHREAD_COND_INITIALIZER;
static bool child_started;
static unsigned published;
static sl_task *child;
static pthread_t parent_thread;
typedef struct {
    uint8_t tag;
    uint64_t payload[4];
} task_result;

static sl_task_stack *publisher(script *s) {
    assert(s->calls == 0);
    scheduler *pool = running->pool;
    assert(!pthread_equal(pthread_self(), parent_thread));
    pthread_mutex_lock(&pool->lock);
    child_started = true;
    pthread_cond_signal(&started);
    while (!running->done.waiter)
        checked(pthread_cond_wait(&registered, &pool->lock));
    pthread_mutex_unlock(&pool->lock);
    published = 42;
    task_result result = {7, {1, 2, 3, UINT64_MAX}};
    assert((uintptr_t)current_frame()->stack.out % _Alignof(task_result) == 0);
    memcpy(current_frame()->stack.out, &result, sizeof(result));
    return NULL;
}

static sl_task_stack *parallel_join(script *s) {
    if (s->calls == 0) {
        sl_scheduler_pin();
        sl_scheduler_pin();
        parent_thread = pthread_self();
        static script child_script = { publisher };
        child = sl_scheduler_spawn(sl_test_entry, sizeof(task_result), &child_script);
        scheduler *pool = running->pool;
        pthread_mutex_lock(&pool->lock);
        while (!child_started) checked(pthread_cond_wait(&started, &pool->lock));
        sl_task_stack *ticket = join_locked(pool, &child->done);
        pthread_cond_signal(&registered);
        pthread_mutex_unlock(&pool->lock);
        assert(ticket);
        return ticket;
    }
    assert(s->calls == 1 && published == 42);
    assert(pthread_equal(pthread_self(), parent_thread));
    task_result result;
    sl_scheduler_take_result(child, &result);
    assert(result.tag == 7 && result.payload[0] == 1 && result.payload[1] == 2 &&
           result.payload[2] == 3 && result.payload[3] == UINT64_MAX);
    return NULL;
}

// Force the first worker to run a different task across the wake. No timeout
// or scheduling preference participates in the ordering.
static pthread_mutex_t barrier = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t progress = PTHREAD_COND_INITIALIZER;
static unsigned phase;
static void *resume_event;
static sl_task *relay, *blocker;

static void advance(unsigned next) {
    pthread_mutex_lock(&barrier);
    assert(next == phase + 1);
    phase = next;
    checked(pthread_cond_broadcast(&progress));
    pthread_mutex_unlock(&barrier);
}

static void await_phase(unsigned next) {
    pthread_mutex_lock(&barrier);
    while (phase < next) checked(pthread_cond_wait(&progress, &barrier));
    pthread_mutex_unlock(&barrier);
}

static sl_task_stack *wake_on_second_worker(script *s) {
    assert(!s->calls && !pthread_equal(pthread_self(), parent_thread));
    advance(1);
    await_phase(2);
    if (resume_event) {
        some_event_signal(resume_event);
        some_event_signal(resume_event);
    }
    return NULL;
}

static sl_task_stack *occupy_first_worker(script *s) {
    assert(!s->calls && pthread_equal(pthread_self(), parent_thread));
    advance(2);
    await_phase(3);
    return NULL;
}

static void start_handoff(void *out, void *env, void **args) {
    (void)out;
    (void)env;
    (void)args;
    parent_thread = pthread_self();
    static script signal = { wake_on_second_worker }, occupy = { occupy_first_worker };
    relay = spawn_script(&signal);
    await_phase(1);
    blocker = spawn_script(&occupy);
}

static sl_task_stack *finish_handoff(script *s) {
    if (s->calls == 0) {
        assert(!pthread_equal(pthread_self(), parent_thread));
        assert(current_frame()->stack.worker == &executor->stack);
        sl_scheduler_take_result(relay, NULL);
        if (resume_event) some_event_release(resume_event);
        sl_task_stack *ticket = sl_scheduler_wait(blocker);
        assert(ticket);
        advance(3);
        return ticket;
    }
    assert(s->calls == 1);
    sl_scheduler_take_result(blocker, NULL);
    return NULL;
}

static void register_handoff(void *out, void *env, void **args) {
    resume_event = some_event_new();
    start_handoff(NULL, env, args);
    *(sl_task_stack **)out = sl_scheduler_wait_event(resume_event);
}

static void event_handoff(void *out, void *env, void **args) {
    sl_task_stack *wait;
    sl_on_worker_stack(&wait, env, args, register_handoff);
    sl_stack_suspend(wait);
    sl_test_entry(out, env, args);
}

// The first worker gets the blocker. The second worker must resume the
// parent on the same stack after the budget check, without an event wake.
static void budget_handoff(void *out, void *env, void **args) {
    volatile uintptr_t marker = 42;
    sl_on_worker_stack(NULL, env, args, start_handoff);
    for (unsigned i = 0; i < SL_CALL_BUDGET; ++i) sl_poll();
    if (marker != 42) __builtin_trap();
    sl_test_entry(out, env, args);
}

static sl_scope *outer, *inner;
static unsigned finished;
static void *gate;

// Each child occupies one worker until the entire burst has started.
// A thief must wake another idle worker before it enters a blocking job.
static void rendezvous(void *out, void *env, void **args) {
    (void)out;
    (void)env;
    (void)args;
    pthread_mutex_lock(&barrier);
    ++phase;
    checked(pthread_cond_broadcast(&progress));
    pthread_mutex_unlock(&barrier);
    await_phase(running->pool->count);
}

static sl_task_stack *burst(script *s) {
    if (!s->calls) {
        outer = sl_scheduler_scope_new();
        for (size_t i = 0; i < running->pool->count; ++i)
            sl_scheduler_scope_spawn(outer, rendezvous, NULL, true);
        return sl_scheduler_scope_wait(outer);
    }
    assert(s->calls == 1 && phase == running->pool->count);
    free(outer);
    return NULL;
}

// The last child completes the entire batch before saving its own stack.
// The other tickets already refer to suspended stacks on this worker.
static void *tickets[64];
static unsigned parked;

static sl_task_stack *batch_child(script *s) {
    if (!s->calls) {
        sl_task_stack *stack = sl_scheduler_park(&tickets[parked++]);
        if (parked == 64) sl_scheduler_resume(tickets, parked);
        return stack;
    }
    assert(s->calls == 1 && parked == 64);
    ++finished;
    return NULL;
}

static sl_task_stack *batch_wait(script *s) {
    if (!s->calls) {
        static script children[64];
        outer = sl_scheduler_scope_new();
        for (unsigned i = 0; i < 64; ++i) {
            children[i].step = batch_child;
            sl_scheduler_scope_spawn(outer, sl_test_entry, &children[i], false);
        }
        return sl_scheduler_scope_wait(outer);
    }
    assert(s->calls == 1 && finished == 64);
    free(outer);
    return NULL;
}

// The peer cannot drain its queue until the first worker steals its child.
// The first worker has enough local jobs to stay busy across a full scan.
enum { LOCAL_JOBS = 3 * SL_CALL_BUDGET };

static void local_job(void *out, void *work, void **args) {
    (void)out;
    (void)work;
    (void)args;
    assert(pthread_equal(pthread_self(), parent_thread));
    ++finished;
}

static sl_task_stack *stolen_job(script *s) {
    assert(!s->calls && pthread_equal(pthread_self(), parent_thread));
    assert(finished < LOCAL_JOBS);
    return NULL;
}

static sl_task_stack *blocked_owner(script *s) {
    assert(!s->calls && !pthread_equal(pthread_self(), parent_thread));
    static script job = { stolen_job };
    child = spawn_script(&job);
    advance(1);
    await_phase(2);
    return NULL;
}

static sl_task_stack *busy_thief(script *s) {
    if (!s->calls) {
        parent_thread = pthread_self();
        static script owner = { blocked_owner };
        blocker = spawn_script(&owner);
        await_phase(1);
        outer = sl_scheduler_scope_new();
        for (unsigned i = 0; i < LOCAL_JOBS; ++i)
            sl_scheduler_scope_spawn(outer, local_job, NULL, true);
        return sl_scheduler_wait(child);
    }
    if (s->calls == 1) {
        sl_scheduler_take_result(child, NULL);
        assert(finished == LOCAL_JOBS && !sl_scheduler_scope_wait(outer));
        free(outer);
        sl_task_stack *ticket = sl_scheduler_wait(blocker);
        advance(2);
        return ticket;
    }
    assert(s->calls == 2);
    sl_scheduler_take_result(blocker, NULL);
    return NULL;
}

static sl_task_stack *complete_now(script *s) {
    assert(!s->calls);
    assert(current_frame()->stack.out && running->result_size == 1);
    *(unsigned char *)current_frame()->stack.out = 0;
    some_event_signal(gate);
    ++finished;
    return NULL;
}

static sl_task_stack *wait_gate(script *s) {
    if (!s->calls) return sl_scheduler_wait_event(gate);
    assert(s->calls == 1);
    ++finished;
    return NULL;
}

static sl_task_stack *open_gate(script *s) {
    assert(!s->calls);
    some_event_signal(gate);
    ++finished;
    return NULL;
}

static sl_task_stack *nested_scope(script *s) {
    if (!s->calls) {
        inner = sl_scheduler_scope_new();
        static script open = { open_gate };
        sl_scheduler_scope_spawn(inner, sl_test_entry, &open, false);
        return sl_scheduler_scope_wait(inner);
    }
    assert(s->calls == 1 && !inner->children.pending);
    free(inner);
    ++finished;
    return NULL;
}

static sl_task_stack *group_wait(script *s) {
    if (s->calls == 0) {
        sl_scope *empty = sl_scheduler_scope_new();
        assert(!sl_scheduler_scope_wait(empty));
        free(empty);
        gate = some_event_new();
        outer = sl_scheduler_scope_new();
        static script first = { complete_now };
        sl_scheduler_scope_spawn(outer, sl_test_entry, &first, false);
        return sl_scheduler_wait_event(gate);
    }
    if (s->calls == 1) {
        // A completed child releases its storage while enrollment stays open.
        assert(finished == 1 && !outer->children.pending);
        assert(running->pool->live == 2); // The launcher and this task.
        some_event_release(gate);
        gate = some_event_new();
        static script nested = { nested_scope }, wait = { wait_gate };
        sl_scheduler_scope_spawn(outer, sl_test_entry, &nested, false);
        sl_scheduler_scope_spawn(outer, sl_test_entry, &wait, false);
        return sl_scheduler_scope_wait(outer);
    }
    assert(s->calls == 2 && finished == 4 && !outer->children.pending);
    free(outer);
    some_event_release(gate);
    return NULL;
}

static void direct_result(void *out, void *work, void **args) {
    assert(running->direct && !executor->stack.running);
    assert(sl_scheduler_cancel_requested() && fegetround() == FE_DOWNWARD);
    assert(!args && out == running->result);
    *(uint64_t *)out = *(uint64_t *)work;
    assert(fesetround(FE_UPWARD) == 0);
}

static void direct_unit(void *out, void *work, void **args) {
    assert(running->direct && !executor->stack.running);
    assert(!sl_scheduler_cancel_requested() && fegetround() == FE_UPWARD);
    assert(!args && !work && out == running->result);
    *(unsigned char *)out = 0;
}

static sl_task_stack *run_jobs(script *s) {
    if (!s->calls) {
        static uint64_t value = 42;
        assert(fesetround(FE_DOWNWARD) == 0);
        child = sl_scheduler_spawn_sync(direct_result, sizeof(value), &value);
        sl_scheduler_cancel(child);
        outer = sl_scheduler_scope_new();
        assert(fesetround(FE_UPWARD) == 0);
        sl_scheduler_scope_spawn(outer, direct_unit, NULL, true);
        assert(fesetround(FE_TONEAREST) == 0);
        return sl_scheduler_wait(child);
    }
    assert(s->calls == 1 && running->pool->direct_jobs == 2);
    assert(fegetround() == FE_TONEAREST);
    uint64_t value;
    sl_scheduler_take_result(child, &value);
    assert(value == 42);
    assert(!sl_scheduler_scope_wait(outer));
    free(outer);
    return NULL;
}

static void illegal_wait(void *out, void *work, void **args) {
    (void)out;
    (void)work;
    (void)args;
    (void)sl_scheduler_wait_event(gate);
}

static sl_task_stack *reject_park(script *s) {
    assert(!s->calls);
    gate = some_event_new();
    return sl_scheduler_wait(sl_scheduler_spawn_sync(illegal_wait, 0, NULL));
}

// A poll entered from a direct job or synchronous native callback must
// never consume the suspended stacklet's budget.
static void synchronous_polls(void *out, void *work, void **args) {
    (void)out;
    (void)work;
    (void)args;
    for (unsigned i = 0; i < SL_CALL_BUDGET; ++i) sl_poll();
    if (running->direct) ++finished;
}

static void prepare_budget(void *out, void *env, void **args) {
    (void)out;
    (void)env;
    (void)args;
    // The first budget expired without any other work.
    assert(!executor->budget_yields && current_frame()->stack.budget == SL_CALL_BUDGET);
    child = sl_scheduler_spawn_sync(synchronous_polls, 0, NULL);
}

static void check_budget(void *out, void *env, void **args) {
    (void)out;
    (void)env;
    (void)args;
    assert(!finished && current_frame()->stack.budget == 1);
    synchronous_polls(NULL, NULL, NULL);
    assert(!finished && current_frame()->stack.budget == 1);
}

static void finish_budget(void *out, void *env, void **args) {
    (void)out;
    (void)env;
    (void)args;
    assert(finished == 1 && executor->budget_yields == 1);
    assert(current_frame()->stack.budget == SL_CALL_BUDGET);
    sl_scheduler_take_result(child, NULL);
}

// This leaf has a fixed frame and only calls assembly gates.
static void exercise_budget(void *out, void *env, void **args) {
    for (unsigned i = 0; i < SL_CALL_BUDGET; ++i) sl_poll();
    sl_on_worker_stack(out, env, args, prepare_budget);
    for (unsigned i = 1; i < SL_CALL_BUDGET; ++i) sl_poll();
    sl_on_worker_stack(out, env, args, check_budget);
    sl_poll();
    sl_on_worker_stack(out, env, args, finish_budget);
}

static void *set, *left, *right;
static sl_task *observers[2];
static int64_t selected[2];

static sl_task_stack *add_after_wait(script *s) {
    if (!s->calls) {
        set = some_selector_new();
        assert(some_selector_add(set, left) == 0);
        assert(some_selector_add(set, left) == 1);
        sl_task_stack *ticket = sl_scheduler_select(set, &selected[0]);
        assert(ticket);
        some_event_signal(left);
        return ticket;
    }
    assert(s->calls == 1 && selected[0] == 0);
    some_selector_release(set);
    return NULL;
}

static sl_task_stack *mixed_waits(script *s) {
    if (!s->calls) {
        left = some_event_new();
        static script watcher = { add_after_wait };
        child = spawn_script(&watcher);
        return sl_scheduler_wait_event(left);
    }
    if (s->calls == 1) return sl_scheduler_wait(child);
    assert(s->calls == 2);
    sl_scheduler_take_result(child, NULL);
    return NULL;
}

static sl_task_stack *select_one(script *s) {
    if (!s->calls) return sl_scheduler_select(set, &selected[1]);
    assert(s->calls == 1 && selected[1] == 1);
    return NULL;
}

static sl_task_stack *publish_after_registration(script *s) {
    assert(!s->calls);
    checked(pthread_create(&producer, NULL, later_wake, some_event_retain(right)));
    return NULL;
}

static sl_task_stack *select_many(script *s) {
    if (!s->calls) {
        left = some_event_new();
        right = some_event_new();
        set = some_selector_new();
        assert(sl_scheduler_select(set, &selected[0]) == NULL && selected[0] == -1);
        assert(some_selector_add(set, left) == 0);
        assert(some_selector_add(set, right) == 1);
        assert(some_selector_add(set, right) == 2);
        static script watcher = { select_one }, publisher = { publish_after_registration };
        observers[0] = spawn_script(&watcher);
        observers[1] = spawn_script(&publisher);
        return sl_scheduler_select(set, &selected[0]);
    }
    assert(s->calls == 1 && selected[0] == 1);
    sl_scheduler_take_result(observers[0], NULL);
    sl_scheduler_take_result(observers[1], NULL);
    checked(pthread_join(producer, NULL));
    some_selector_cancel(set);
    assert(some_selector_add(set, left) == -1);
    assert(sl_scheduler_select(set, &selected[0]) == NULL && selected[0] == -1);
    some_selector_release(set);
    some_event_release(right);
    return NULL;
}

static pthread_mutex_t race_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t race_start = PTHREAD_COND_INITIALIZER;
static unsigned at_start;
static pthread_t racers[2];

static void *race_wake(void *event) {
    pthread_mutex_lock(&race_lock);
    if (++at_start == 2) pthread_cond_broadcast(&race_start);
    while (at_start != 2) checked(pthread_cond_wait(&race_start, &race_lock));
    pthread_mutex_unlock(&race_lock);
    some_event_signal(event);
    some_event_release(event);
    return NULL;
}

static sl_task_stack *race_two_signals(script *s) {
    if (!s->calls) {
        void *sources[] = {some_event_new(), some_event_new()};
        set = some_selector_new();
        for (unsigned i = 0; i < 2; ++i) some_selector_add(set, sources[i]);
        sl_task_stack *ticket = sl_scheduler_select(set, &selected[0]);
        assert(ticket);
        for (unsigned i = 0; i < 2; ++i)
            checked(pthread_create(&racers[i], NULL, race_wake, sources[i]));
        return ticket;
    }
    assert(s->calls == 1 && (selected[0] == 0 || selected[0] == 1));
    for (unsigned i = 0; i < 2; ++i) checked(pthread_join(racers[i], NULL));
    assert(!current_frame()->event.subscriptions && !current_frame()->event.subscribed);
    assert(sl_scheduler_select(set, &selected[0]) == NULL && selected[0] == 0);
    some_selector_release(set);
    return NULL;
}

// Work stealing, migration and budget rotation require a pool task. Hold
// the start gate until the root has registered its join so that this wrapper
// adds exactly one park, even when the scenario finishes immediately.
static sl_func scenario;
static sl_task *scenario_task;
static pthread_mutex_t launch = PTHREAD_MUTEX_INITIALIZER;

static void await_launch(void *out, void *env, void **args) {
    (void)out;
    (void)env;
    (void)args;
    checked(pthread_mutex_lock(&launch));
    checked(pthread_mutex_unlock(&launch));
}

static void worker_scenario(void *out, void *env, void **args) {
    sl_on_worker_stack(NULL, NULL, NULL, await_launch);
    scenario(out, env, args);
}

static script test;
static sl_task_stack *launch_scenario(script *s) {
    if (!s->calls) {
        checked(pthread_mutex_lock(&launch));
        scenario_task = sl_scheduler_spawn(worker_scenario, 0, &test);
        sl_task_stack *ticket = sl_scheduler_wait(scenario_task);
        checked(pthread_mutex_unlock(&launch));
        assert(ticket);
        return ticket;
    }
    sl_scheduler_take_result(scenario_task, NULL);
    return NULL;
}

int main(int argc, char **argv) {
    assert(argc == 2);
    scenario = sl_test_entry;
    if (strcmp(argv[1], "budget") == 0) {
        sl_poll();
        scenario = exercise_budget;
    } else if (!strcmp(argv[1], "handoff") || !strcmp(argv[1], "budget-handoff")) {
        test.step = finish_handoff;
        scenario = !strcmp(argv[1], "handoff") ? event_handoff : budget_handoff;
    } else if (strcmp(argv[1], "stalled") == 0) test.step = create_cycle;
    else if (strcmp(argv[1], "events") == 0) test.step = event_races;
    else if (strcmp(argv[1], "parallel") == 0) test.step = parallel_join;
    else if (strcmp(argv[1], "group") == 0) test.step = group_wait;
    else if (strcmp(argv[1], "steal") == 0) test.step = busy_thief;
    else if (strcmp(argv[1], "mixed") == 0) test.step = mixed_waits;
    else if (strcmp(argv[1], "batch") == 0) test.step = batch_wait;
    else if (strcmp(argv[1], "burst") == 0) test.step = burst;
    else if (strcmp(argv[1], "direct") == 0) test.step = run_jobs;
    else if (strcmp(argv[1], "bad-direct") == 0) test.step = reject_park;
    else if (strcmp(argv[1], "select") == 0) test.step = select_many;
    else if (strcmp(argv[1], "race") == 0) test.step = race_two_signals;
    else return 1;
    script launcher = { launch_scenario };
    bool on_root = test.step == event_races || test.step == parallel_join || test.step == race_two_signals;
    sl_run_root(NULL, on_root ? &test : &launcher, NULL, sl_test_entry);
    if (left) {
        // The losing event's producer still owns a reference after teardown.
        checked(pthread_create(&producer, NULL, later_wake, left));
        checked(pthread_join(producer, NULL));
    }
    return 0;
}
