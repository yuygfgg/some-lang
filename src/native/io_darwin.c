#define _DARWIN_C_SOURCE
#include "io.h"
#include "some_event.h"

#include <dispatch/dispatch.h>
#include <errno.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdlib.h>

static dispatch_queue_t reactor;
static dispatch_queue_t file_lanes[2];
static unsigned next_lane;
static pthread_once_t once = PTHREAD_ONCE_INIT;

static void initialize(void) {
    reactor = dispatch_queue_create("some-lang.io.ready", DISPATCH_QUEUE_SERIAL);
    for (unsigned i = 0; i < 2; ++i)
        file_lanes[i] = dispatch_queue_create("some-lang.io.file", DISPATCH_QUEUE_SERIAL);
}

typedef struct {
    sl_io_request *request;
    dispatch_source_t source;
    dispatch_source_t timer;
    unsigned pending;
    bool socket;
} watcher;

static void cancelled(void *context) {
    watcher *w = context;
    // Both sources use the serial reactor. Drain both cancellation handlers
    // before releasing the caller's buffer or letting it reuse the fd.
    if (--w->pending != 0) return;
    sl_io_request *r = w->request;
    dispatch_release(w->source);
    if (w->timer) dispatch_release(w->timer);
    free(w);
    sl_io_complete(r, r->result);
}

static void finish(watcher *w, int64_t result) {
    w->request->result = result;
    dispatch_source_cancel(w->source);
    if (w->timer) dispatch_source_cancel(w->timer);
}

static void ready(void *context) {
    watcher *w = context;
    if (dispatch_source_testcancel(w->source)) return;
    bool retry = false;
    int64_t result = sl_io_try_stream(w->request, w->socket, &retry);
    if (!retry) finish(w, result);
}

static void check_deadline(void *context) {
    watcher *w = context;
    if (dispatch_source_testcancel(w->source)) return;
    uint64_t remaining = sl_io_remaining_ns(w->request->deadline);
    if (remaining == 0) {
        finish(w, SL_IO_TIMED_OUT);
        return;
    }
    // Dispatch may deliver a timer early. Always recheck the absolute time.
    dispatch_time_t when = dispatch_time(DISPATCH_TIME_NOW, (int64_t)remaining);
    dispatch_source_set_timer(w->timer, when, DISPATCH_TIME_FOREVER, 0);
}

static void activate(watcher *w, dispatch_source_t source, dispatch_function_t handler) {
    ++w->pending;
    dispatch_set_context(source, w);
    dispatch_source_set_event_handler_f(source, handler);
    dispatch_source_set_cancel_handler_f(source, cancelled);
    dispatch_resume(source);
}

static void watch(sl_io_request *r, bool socket) {
    dispatch_source_type_t type = r->kind == SL_IO_READ || r->kind == SL_IO_READABLE
        ? DISPATCH_SOURCE_TYPE_READ : DISPATCH_SOURCE_TYPE_WRITE;
    watcher *w = calloc(1, sizeof(*w));
    if (!w) {
        sl_io_complete(r, -ENOMEM);
        return;
    }
    w->source = dispatch_source_create(type, (uintptr_t)r->fd, 0, reactor);
    if (!w->source) {
        free(w);
        sl_io_complete(r, -ENOMEM);
        return;
    }
    w->request = r;
    w->socket = socket;
    activate(w, w->source, ready);
    if (!r->deadline) return;
    w->timer = dispatch_source_create(DISPATCH_SOURCE_TYPE_TIMER, 0, 0, reactor);
    if (!w->timer) {
        finish(w, -ENOMEM);
        return;
    }
    activate(w, w->timer, check_deadline);
    check_deadline(w);
}

static void *blocking_operation(void *context) {
    pthread_detach(pthread_self());
    sl_io_file_operation(context);
    return NULL;
}

static void submit(void *context) {
    sl_io_request *r = context;
    bool socket = false;
    switch (sl_io_begin(r, &socket)) {
    case SL_IO_DONE: return;
    case SL_IO_WATCH: watch(r, socket); return;
    case SL_IO_FILE: dispatch_async_f(file_lanes[next_lane++ % 2], r, sl_io_file_operation); return;
    case SL_IO_PEER: {
        pthread_t thread;
        int error = pthread_create(&thread, NULL, blocking_operation, r);
        if (error) sl_io_complete(r, -error);
        return;
    }
    }
}

void sl_io_submit(sl_io_request *request) {
    some_event_retain(request->done);
    pthread_once(&once, initialize);
    dispatch_async_f(reactor, request, submit);
}

static void timer_elapsed(void *event) {
    some_event_signal(event);
    some_event_release(event);
}

void *some_event_after_ms(uint32_t delay) {
    void *event = some_event_new();
    if (delay == 0) {
        some_event_signal(event);
    } else {
        dispatch_time_t deadline = dispatch_time(DISPATCH_TIME_NOW, (int64_t)delay * NSEC_PER_MSEC);
        dispatch_after_f(deadline, dispatch_get_global_queue(DISPATCH_QUEUE_PRIORITY_DEFAULT, 0),
                         some_event_retain(event), timer_elapsed);
    }
    return event;
}
