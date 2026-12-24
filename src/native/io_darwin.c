// One kqueue owns stream readiness and deadlines. Blocking file operations
// run on dispatch queues outside the task worker pool.
#define _DARWIN_C_SOURCE
#include "io.h"
#include "some_event.h"

#include <dispatch/dispatch.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/event.h>
#include <unistd.h>

static int reactor;
static dispatch_queue_t file_lanes[2];
static pthread_once_t once = PTHREAD_ONCE_INIT;

static _Noreturn void fail(const char *operation, int error) {
    fprintf(stderr, "some-lang: %s: %s\n", operation, strerror(error));
    exit(2);
}

static int change(struct kevent64_s event) {
    int rc;
    do { rc = kevent64(reactor, &event, 1, NULL, 0, 0, NULL); } while (rc < 0 && errno == EINTR);
    return rc < 0 ? errno : 0;
}

// Key each registration by its watch as well as its descriptor and filter.
// Independent readers on the same descriptor can then expire separately.
static int update(sl_io_watch *w, uint16_t flags) {
    sl_io_request *r = w->request;
    bool reading = r->kind == SL_IO_READ || r->kind == SL_IO_READABLE;
    return change((struct kevent64_s){
        .ident = r->fd, .filter = reading ? EVFILT_READ : EVFILT_WRITE,
        .flags = flags | EV_UDATA_SPECIFIC, .udata = (uintptr_t)w
    });
}

static void arm(sl_io_watch *w) {
    int error = update(w, EV_ADD | EV_ONESHOT);
    if (error) sl_io_finish_watch(w, -error);
}

static void ready(sl_io_watch *w) {
    bool retry;
    int64_t result = sl_io_try_stream(w->request, &retry);
    if (retry) arm(w);
    else sl_io_finish_watch(w, result);
}

void sl_io_watch_stream(sl_io_request *r) {
    sl_io_watch *w = sl_io_watch_new(r);
    if (w) arm(w);
    else sl_io_complete(r, -ENOMEM);
}

static void initialize_files(void) {
    for (unsigned i = 0; i < 2; ++i)
        file_lanes[i] = dispatch_queue_create("some-lang.io.file", DISPATCH_QUEUE_SERIAL);
}

void sl_io_queue_file(sl_io_request *r) {
    static pthread_once_t files_once = PTHREAD_ONCE_INIT;
    static atomic_uint next_lane;
    pthread_once(&files_once, initialize_files);
    unsigned lane = atomic_fetch_add_explicit(&next_lane, 1, memory_order_relaxed);
    dispatch_async_f(file_lanes[lane % 2], r, sl_io_file_operation);
}

static void *reactor_loop(void *unused) {
    (void)unused;
    for (;;) {
        struct kevent64_s events[64];
        sl_io_watch *w = sl_io_earliest();
        uint64_t ns = w ? sl_io_remaining_ns(w->request->deadline) : 0;
        struct timespec timeout = { .tv_sec = ns / 1000000000, .tv_nsec = ns % 1000000000 };
        int n = kevent64(reactor, NULL, 0, events, 64, 0, w ? &timeout : NULL);
        if (n < 0 && errno != EINTR) fail("kevent64", errno);
        for (int i = 0; i < n; ++i) {
            if (events[i].filter == EVFILT_USER) sl_io_drain();
            else ready((sl_io_watch *)(uintptr_t)events[i].udata);
        }
        // Drain the batch before removing any watch that it could reference.
        while ((w = sl_io_earliest()) && sl_std_deadline_expired(w->request->deadline)) {
            int error = update(w, EV_DELETE);
            if (error) fail("remove kqueue watch", error);
            sl_io_finish_watch(w, SL_IO_TIMED_OUT);
        }
        sl_io_flush();
    }
    return NULL;
}

static void initialize(void) {
    reactor = kqueue();
    if (reactor < 0 || fcntl(reactor, F_SETFD, FD_CLOEXEC) < 0) fail("kqueue", errno);
    int error = change((struct kevent64_s){ .filter = EVFILT_USER, .flags = EV_ADD | EV_CLEAR });
    if (error) fail("register reactor wakeup", error);
    pthread_t thread;
    error = pthread_create(&thread, NULL, reactor_loop, NULL);
    if (error) fail("start I/O reactor", error);
    pthread_detach(thread);
}

void sl_io_notify(void) {
    pthread_once(&once, initialize);
    int error = change((struct kevent64_s){ .filter = EVFILT_USER, .fflags = NOTE_TRIGGER });
    if (error) fail("wake I/O reactor", error);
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
