// Lane zero runs on the process entry thread. Each pool lane has its own
// persistent OS thread. Synchronous callbacks service nested calls on the
// same thread. Private waits can release a lane while a request is pending.
#include "host.h"
#include "process.h"
#include "events.h"
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdio.h>
#include <unistd.h>

enum { CALL = 1, CALLBACK = 2, STOP = 3, PARKED = 4 };
static int input, output;
static size_t lane_count;
static pthread_mutex_t output_lock = PTHREAD_MUTEX_INITIALIZER;
_Noreturn void rt_abort(const char *reason) {
    fprintf(stderr, "some-lang: %s\n", reason);
    _Exit(3);
}

static void transfer(int writing, void *data, size_t size) {
    uint8_t *p = data;
    while (size) {
        ssize_t n = writing ? write(output, p, size) : read(input, p, size);
        if (n < 0 && errno == EINTR)
            continue;
        if (n <= 0)
            _Exit(4);
        size -= (size_t)n;
        p += n;
    }
}
static uint64_t get(void) {
    uint64_t n;
    transfer(0, &n, sizeof(n));
    return n;
}
static void put(uint64_t n) { transfer(1, &n, sizeof(n)); }
static void *array(size_t n, size_t size) {
    void *p = calloc(n ? n : 1, size);
    if (!p)
        rt_abort("FFI allocation failed");
    return p;
}

typedef struct command {
    uint64_t kind, call, body, count, result;
    sl_host_arg *args;
    struct command *next;
} command;
typedef struct {
    pthread_mutex_t lock;
    pthread_cond_t ready;
    command *head, **tail;
    int started;
} lane;
static _Thread_local lane *current;
static _Thread_local uint64_t waiting_call;

static void init_lane(lane *w) {
    pthread_mutex_init(&w->lock, NULL);
    pthread_cond_init(&w->ready, NULL);
    w->tail = &w->head;
    w->started = 1;
}

static void submit(lane *w, command *cmd) {
    pthread_mutex_lock(&w->lock);
    *w->tail = cmd;
    w->tail = &cmd->next;
    pthread_cond_signal(&w->ready);
    pthread_mutex_unlock(&w->lock);
}

static command *take(lane *w) {
    pthread_mutex_lock(&w->lock);
    while (!w->head)
        pthread_cond_wait(&w->ready, &w->lock);
    command *cmd = w->head;
    w->head = cmd->next;
    if (!w->head)
        w->tail = &w->head;
    pthread_mutex_unlock(&w->lock);
    return cmd;
}

static void invoke(command *cmd) {
    if (cmd->kind != CALL)
        _Exit(4);
    uint64_t result = sl_host_invoke(cmd->body, cmd->args);
    fflush(stdout);
    pthread_mutex_lock(&output_lock);
    put(CALL);
    put(cmd->call);
    put(result);
    size_t written = 0;
    for (size_t i = 0; i < cmd->count; i++)
        written += cmd->args[i].written;
    put(written);
    for (size_t i = 0; i < cmd->count; i++) {
        sl_host_arg *arg = &cmd->args[i];
        if (arg->written) {
            put(i);
            put(arg->size);
            transfer(1, arg->bytes, arg->size);
        }
        if (arg->size)
            free(arg->bytes);
    }
    pthread_mutex_unlock(&output_lock);
    free(cmd->args);
    free(cmd);
}

uint64_t sl_host_callback(sl_host_arg *arg, size_t count, const uint64_t *bits) {
    if (!current)
        _Exit(4);
    fflush(stdout);
    pthread_mutex_lock(&output_lock);
    put(CALLBACK);
    put(arg->call);
    put(arg->parameter);
    put(count);
    transfer(1, (void *)bits, count * sizeof(*bits));
    pthread_mutex_unlock(&output_lock);
    for (;;) {
        command *cmd = take(current);
        if (cmd->kind == CALLBACK) {
            uint64_t result = cmd->result;
            free(cmd);
            return result;
        }
        invoke(cmd);
    }
}

static void *run_lane(void *arg) {
    current = arg;
    for (;;) {
        command *cmd = take(current);
        if (cmd->kind == STOP) {
            free(cmd);
            return NULL;
        }
        invoke(cmd);
    }
}
static void *run_wait(void *arg) {
    command *cmd = arg;
    waiting_call = cmd->call;
    invoke(cmd);
    return NULL;
}
static void start(void *(*run)(void *), void *arg) {
    pthread_t thread;
    if (pthread_create(&thread, NULL, run, arg) || pthread_detach(thread))
        _Exit(2);
}

// The same event subscriptions and I/O reactor also serve native stack waits.
typedef struct {
    pthread_mutex_t lock;
    pthread_cond_t changed;
    int done;
} completion;
static void wake(sl_event_waiter *w) {
    completion *c = w->context;
    pthread_mutex_lock(&c->lock);
    c->done = 1;
    pthread_cond_signal(&c->changed);
    pthread_mutex_unlock(&c->lock);
}
// Announce a free worker only after the subscription and I/O submission
// are visible. An immediate result keeps the task on its original worker.
static void parked(sl_event_waiter *waiter) {
    (void)waiter;
    pthread_mutex_lock(&output_lock);
    put(PARKED);
    put(waiting_call);
    pthread_mutex_unlock(&output_lock);
}
static int64_t wait_for(void *handle, int selector) {
    completion c = {PTHREAD_MUTEX_INITIALIZER, PTHREAD_COND_INITIALIZER, 0};
    sl_event_waiter w = {.context = &c, .park = parked, .wake = wake};
    int64_t winner = -1;
    int pending =
        selector ? sl_selector_subscribe(&w, handle, &winner) : sl_event_subscribe(&w, handle);
    if (pending) {
        pthread_mutex_lock(&c.lock);
        while (!c.done)
            pthread_cond_wait(&c.changed, &c.lock);
        pthread_mutex_unlock(&c.lock);
    }
    pthread_cond_destroy(&c.changed);
    pthread_mutex_destroy(&c.lock);
    return winner;
}
void sl_std_event_wait(void *event) { (void)wait_for(event, 0); }
int64_t sl_std_selector_wait(void *selector) { return wait_for(selector, 1); }

// Keep routing calls and callback replies while the root is inside C.
static void *read_commands(void *arg) {
    lane *lanes = arg;
    for (;;) {
        uint64_t kind = get();
        command *cmd = array(1, sizeof(*cmd));
        cmd->kind = kind;
        if (kind == STOP) {
            submit(&lanes[0], cmd);
            return NULL;
        }
        uint64_t owner = get();
        if (kind == CALLBACK)
            cmd->result = get();
        else if (kind == CALL) {
            cmd->call = get();
            cmd->body = get();
            cmd->count = get();
            cmd->args = array(cmd->count, sizeof(*cmd->args));
            for (size_t i = 0; i < cmd->count; i++) {
                sl_host_arg *arg = &cmd->args[i];
                arg->call = cmd->call;
                arg->parameter = i;
                arg->bits = get();
                arg->size = get();
                arg->bytes = arg->size ? array(arg->size, 1) : &arg->empty;
                transfer(0, arg->bytes, arg->size);
            }
        } else
            _Exit(4);
        if (owner == UINT64_MAX && kind == CALL) {
            start(run_wait, cmd);
            continue;
        }
        if (owner >= lane_count)
            _Exit(4);
        lane *w = &lanes[owner];
        if (!w->started) {
            init_lane(w);
            start(run_lane, w);
        }
        submit(w, cmd);
    }
}

int main(int argc, char **argv) {
    if (argc < 4)
        return 4;
    sl_init_args(argc, argv, 4);
    input = atoi(argv[1]);
    output = atoi(argv[2]);
    if (fcntl(input, F_SETFD, FD_CLOEXEC) || fcntl(output, F_SETFD, FD_CLOEXEC))
        return 4;
    lane_count = 1 + strtoul(argv[3], NULL, 10);
    lane *lanes = array(lane_count, sizeof(*lanes));
    init_lane(&lanes[0]);
    start(read_commands, lanes);
    run_lane(&lanes[0]);
    return 0;
}
