#define _DARWIN_C_SOURCE
#include "io_darwin.h"
#include "some_event.h"

#include <dispatch/dispatch.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdlib.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <unistd.h>

static dispatch_queue_t reactor;
static dispatch_queue_t file_lanes[2];
static unsigned next_lane;
static pthread_once_t once = PTHREAD_ONCE_INIT;

static void initialize(void) {
    reactor = dispatch_queue_create("some-lang.io.ready", DISPATCH_QUEUE_SERIAL);
    for (unsigned i = 0; i < 2; ++i)
        file_lanes[i] = dispatch_queue_create("some-lang.io.file", DISPATCH_QUEUE_SERIAL);
}

static void complete(sl_io_request *request, int64_t result) {
    void *done = request->done;
    request->result = result;
    // The waiter can release its request while signal is still running.
    some_event_signal(done);
    some_event_release(done);
}

static void file_operation(void *context) {
    sl_io_request *r = context;
    int64_t result;
    switch (r->kind) {
    case SL_IO_OPEN:  result = some_fd_open(r->bytes, r->size, r->fd); break;
    case SL_IO_CLOSE: result = some_fd_close(r->fd); break;
    case SL_IO_READ:  result = some_fd_read(r->fd, r->bytes, r->size); break;
    case SL_IO_WRITE: result = some_fd_write(r->fd, r->bytes, r->size); break;
    default:          result = -EINVAL;
    }
    complete(r, result);
}

typedef struct {
    sl_io_request *request;
    dispatch_source_t source;
    bool socket;
} watcher;

// Socket options are per operation. Pipe flags belong to the open file
// description. Serialize all runtime probes on the reactor and restore those
// flags before registering a wait or publishing the result.
static int64_t try_io(sl_io_request *r, bool socket, bool *would_wait) {
    int flags = fcntl(r->fd, F_GETFL);
    if (flags < 0) return -errno;
    int64_t result;
    if (socket) {
        size_t size = r->size > SSIZE_MAX ? SSIZE_MAX : r->size;
        ssize_t n;
        do {
            n = r->kind == SL_IO_READ
                ? recv(r->fd, r->bytes, size, MSG_DONTWAIT)
                : send(r->fd, r->bytes, size, MSG_DONTWAIT | MSG_NOSIGNAL);
        } while (n < 0 && errno == EINTR);
        result = n < 0 ? -errno : n;
    } else {
        if (!(flags & O_NONBLOCK) && fcntl(r->fd, F_SETFL, flags | O_NONBLOCK) < 0)
            return -errno;
        result = r->kind == SL_IO_READ
            ? some_fd_read(r->fd, r->bytes, r->size)
            : some_fd_write(r->fd, r->bytes, r->size);
        if (!(flags & O_NONBLOCK) && fcntl(r->fd, F_SETFL, flags) < 0)
            return -errno;
    }
    *would_wait = !(flags & O_NONBLOCK) && result == -EAGAIN;
    return result;
}

static void cancelled(void *context) {
    watcher *w = context;
    // Cancellation is the first point at which the caller can close and
    // reuse the descriptor monitored by this dispatch source.
    sl_io_request *r = w->request;
    dispatch_release(w->source);
    free(w);
    complete(r, r->result);
}

static void ready(void *context) {
    watcher *w = context;
    if (dispatch_source_testcancel(w->source)) return;
    sl_io_request *r = w->request;
    bool retry = false;
    r->result = (r->kind == SL_IO_READABLE || r->kind == SL_IO_WRITABLE)
        ? 0 : try_io(r, w->socket, &retry);
    if (retry) return;
    dispatch_source_cancel(w->source);
}

static void watch(sl_io_request *r, bool socket) {
    dispatch_source_type_t type = r->kind == SL_IO_READ || r->kind == SL_IO_READABLE
        ? DISPATCH_SOURCE_TYPE_READ : DISPATCH_SOURCE_TYPE_WRITE;
    watcher *w = malloc(sizeof(*w));
    if (!w) {
        complete(r, -ENOMEM);
        return;
    }
    w->source = dispatch_source_create(type, (uintptr_t)r->fd, 0, reactor);
    if (!w->source) {
        free(w);
        complete(r, -ENOMEM);
        return;
    }
    w->request = r;
    w->socket = socket;
    dispatch_set_context(w->source, w);
    dispatch_source_set_event_handler_f(w->source, ready);
    dispatch_source_set_cancel_handler_f(w->source, cancelled);
    dispatch_resume(w->source);
}

static void submit_stream(sl_io_request *r, bool socket) {
    bool retry = false;
    int64_t result = try_io(r, socket, &retry);
    if (retry) watch(r, socket);
    else complete(r, result);
}

static void *blocking_operation(void *context) {
    pthread_detach(pthread_self());
    file_operation(context);
    return NULL;
}

static void submit(void *context) {
    sl_io_request *r = context;
    if (r->kind == SL_IO_READABLE || r->kind == SL_IO_WRITABLE) {
        if (fcntl(r->fd, F_GETFD) < 0) complete(r, -errno);
        else watch(r, false);
        return;
    }
    // Any path can resolve to a FIFO. Its blocking open must leave the
    // peer free to open even when all serial file queues are busy.
    bool needs_peer = r->kind == SL_IO_OPEN;
    if (r->kind == SL_IO_READ || r->kind == SL_IO_WRITE) {
        struct stat st;
        if (fstat(r->fd, &st) < 0) {
            complete(r, -errno);
            return;
        }
        bool socket = S_ISSOCK(st.st_mode);
        if (socket || S_ISFIFO(st.st_mode)) {
            submit_stream(r, socket);
            return;
        }
        // Let the kernel enforce terminal VMIN and VTIME on the original fd.
        needs_peer = S_ISCHR(st.st_mode) && isatty(r->fd);
    }
    if (needs_peer) {
        pthread_t thread;
        int error = pthread_create(&thread, NULL, blocking_operation, r);
        if (error) complete(r, -error);
    } else {
        dispatch_async_f(file_lanes[next_lane++ % 2], r, file_operation);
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
