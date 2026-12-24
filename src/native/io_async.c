#define _POSIX_C_SOURCE 200809L
#define _DARWIN_C_SOURCE
#include "io.h"
#ifdef SL_INTERPRETER_HOST
#include "some_event.h"
#else
#include "scheduler.h"
#endif

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdlib.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

static struct timespec read_clock(clockid_t clock) {
    struct timespec value;
    if (clock_gettime(clock, &value) != 0) abort();
    return value;
}

int64_t some_time_unix_ms(void) {
    struct timespec now = read_clock(CLOCK_REALTIME);
    return (int64_t)now.tv_sec * 1000 + now.tv_nsec / 1000000;
}

uint64_t some_time_monotonic_ns(void) {
#ifdef __APPLE__
    // Use the same clock as dispatch_time(DISPATCH_TIME_NOW, ...).
    return clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
#else
    struct timespec now = read_clock(CLOCK_MONOTONIC);
    return (uint64_t)now.tv_sec * 1000000000 + now.tv_nsec;
#endif
}

uint64_t sl_std_deadline_after_ms(uint32_t delay) {
    uint64_t deadline = some_time_monotonic_ns() + (uint64_t)delay * 1000000;
    return deadline ? deadline : 1;
}

uint64_t sl_io_remaining_ns(uint64_t deadline) {
    uint64_t now = some_time_monotonic_ns();
    return deadline > now ? deadline - now : 0;
}

bool sl_std_deadline_expired(uint64_t deadline) {
    return deadline && sl_io_remaining_ns(deadline) == 0;
}

static void resume(void *const *tickets, size_t count) {
#ifdef SL_INTERPRETER_HOST
    for (size_t i = 0; i < count; ++i) {
        some_event_signal(tickets[i]);
        some_event_release(tickets[i]);
    }
#else
    sl_scheduler_resume(tickets, count);
#endif
}

void sl_io_complete(sl_io_request *request, int64_t result) {
    void *done = request->done;
    request->result = result;
    resume(&done, 1);
}

// Copy tickets before waking any caller. A resumed task can immediately
// reuse the request, its buffer and its descriptor.
static void *completed[64];
static size_t completed_count;

void sl_io_flush(void) {
    if (completed_count) {
        resume(completed, completed_count);
        completed_count = 0;
    }
}

void sl_io_finish_watch(sl_io_watch *w, int64_t result) {
    sl_io_request *r = w->request;
    sl_io_watch_free(w);
    r->result = result;
    completed[completed_count++] = r->done;
    if (completed_count == sizeof(completed) / sizeof(*completed)) sl_io_flush();
}

void sl_io_file_operation(void *context) {
    sl_io_request *r = context;
    int64_t result;
    switch (r->kind) {
    case SL_IO_OPEN:  result = some_fd_open(r->bytes, r->size, r->fd); break;
    case SL_IO_CLOSE: result = some_fd_close(r->fd); break;
    case SL_IO_READ:  result = some_fd_read(r->fd, r->bytes, r->size); break;
    case SL_IO_WRITE: result = some_fd_write(r->fd, r->bytes, r->size); break;
    case SL_IO_SEEK: {
        off_t pos = lseek(r->fd, r->offset, r->whence);
        result = pos == (off_t)-1 ? -errno : pos;
        break;
    }
    case SL_IO_LENGTH: {
        struct stat st;
        result = fstat(r->fd, &st) < 0 ? -errno : st.st_size;
        break;
    }
    case SL_IO_TRUNCATE:
    case SL_IO_SYNC: {
        int rc;
        do {
            rc = r->kind == SL_IO_SYNC ? fsync(r->fd) : ftruncate(r->fd, r->offset);
        } while (rc < 0 && errno == EINTR);
        result = rc < 0 ? -errno : 0;
        break;
    }
    case SL_IO_READABLE:
    case SL_IO_WRITABLE: {
        struct pollfd fd = { .fd = r->fd, .events = r->kind == SL_IO_READABLE ? POLLIN : POLLOUT };
        int n;
        do { n = poll(&fd, 1, -1); } while (n < 0 && errno == EINTR);
        result = n < 0 ? -errno : (fd.revents & POLLNVAL) ? -EBADF : 0;
        break;
    }
    default:          result = -EINVAL;
    }
    sl_io_complete(r, result);
}

// XNU's sosendcheck uses MSG_DONTWAIT for the send lock and MSG_NBIO
// for buffer space. The latter is in bsd/sys/socket_private.h only.
// Set both per call so a concurrent user of a dup keeps its blocking mode.
#ifdef __APPLE__
#define SL_MSG_NBIO 0x20000
#else
#define SL_MSG_NBIO 0
#endif

static int64_t transfer_socket(sl_io_request *r, bool *would_wait) {
    size_t size = r->size > SSIZE_MAX ? SSIZE_MAX : r->size;
    ssize_t n;
    do {
        n = r->kind == SL_IO_READ
            ? recv(r->fd, r->bytes, size, MSG_DONTWAIT)
            : send(r->fd, r->bytes, size, MSG_DONTWAIT | SL_MSG_NBIO | MSG_NOSIGNAL);
    } while (n < 0 && errno == EINTR);
    if (n >= 0) return n;
    if (errno != EAGAIN) return -errno;
    // Only a would-block result needs the caller's original blocking mode.
    int flags = fcntl(r->fd, F_GETFL);
    if (flags < 0) return -errno;
    *would_wait = !(flags & O_NONBLOCK);
    return -EAGAIN;
}

int64_t sl_io_try_stream(sl_io_request *r, bool *would_wait) {
    *would_wait = false;
    if (sl_std_deadline_expired(r->deadline)) return SL_IO_TIMED_OUT;
    if (r->kind == SL_IO_READABLE || r->kind == SL_IO_WRITABLE) return 0;
    if (r->socket) return transfer_socket(r, would_wait);

    // Only the reactor changes pipe flags. It serializes duplicate descriptors.
    int flags = fcntl(r->fd, F_GETFL);
    if (flags < 0) return -errno;
    bool blocking = !(flags & O_NONBLOCK);
    if (blocking && fcntl(r->fd, F_SETFL, flags | O_NONBLOCK) < 0) return -errno;
    int64_t result = r->kind == SL_IO_READ
        ? some_fd_read(r->fd, r->bytes, r->size)
        : some_fd_write(r->fd, r->bytes, r->size);
    if (blocking && fcntl(r->fd, F_SETFL, flags) < 0) return -errno;
    *would_wait = blocking && result == -EAGAIN;
    return result;
}

// Only probe sockets here. A device driver can block even in poll with
// a zero timeout. Leave other descriptors to the reactor.
static bool try_ready(sl_io_request *r) {
    if (sl_std_deadline_expired(r->deadline)) {
        r->result = SL_IO_TIMED_OUT;
        return true;
    }
    int type;
    socklen_t size = sizeof(type);
    r->socket = getsockopt(r->fd, SOL_SOCKET, SO_TYPE, &type, &size) == 0;
    if (!r->socket) return false;
    struct pollfd pfd = { .fd = r->fd, .events = r->kind == SL_IO_READABLE ? POLLIN : POLLOUT };
    if (poll(&pfd, 1, 0) <= 0) return false;
    r->result = (pfd.revents & POLLNVAL) ? -EBADF : 0;
    return true;
}

bool sl_io_try_socket(sl_io_request *r) {
    if (r->kind == SL_IO_READABLE || r->kind == SL_IO_WRITABLE) return try_ready(r);
    // A transfer also tests the descriptor type without a blocking file operation.
    bool pending;
    r->socket = true;
    r->result = sl_io_try_stream(r, &pending);
    if (r->result == -ENOTSOCK) r->socket = false;
    return r->socket && !pending;
}

enum sl_io_dispatch { SL_IO_DONE, SL_IO_WATCH, SL_IO_FILE, SL_IO_PEER };

static enum sl_io_dispatch begin(sl_io_request *r) {
    if (sl_std_deadline_expired(r->deadline)) {
        sl_io_complete(r, SL_IO_TIMED_OUT);
        return SL_IO_DONE;
    }
    if (r->socket) return SL_IO_WATCH;
    struct stat st;
    if (fstat(r->fd, &st) < 0) {
        sl_io_complete(r, -errno);
        return SL_IO_DONE;
    }
    r->socket = S_ISSOCK(st.st_mode);
    // Blocking file operations cannot give the caller its buffer back safely
    // until the kernel returns. Only offer deadlines for reactor-managed I/O.
    if (r->deadline && !r->socket && !S_ISFIFO(st.st_mode)) {
        sl_io_complete(r, -ENOTSUP);
        return SL_IO_DONE;
    }
    if (r->kind == SL_IO_READABLE || r->kind == SL_IO_WRITABLE) return SL_IO_WATCH;
    if (r->socket || S_ISFIFO(st.st_mode)) {
        bool retry = false;
        int64_t result = sl_io_try_stream(r, &retry);
        if (retry) return SL_IO_WATCH;
        sl_io_complete(r, result);
        return SL_IO_DONE;
    }
    // Let the kernel enforce terminal VMIN/VTIME on the original descriptor.
    return S_ISCHR(st.st_mode) && isatty(r->fd) ? SL_IO_PEER : SL_IO_FILE;
}

// Keep one idle thread for successive opens. Never queue behind a busy
// thread. A blocking FIFO open may need the next request to make progress.
static pthread_mutex_t peer_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t peer_ready = PTHREAD_COND_INITIALIZER;
static bool idle_peer;
static sl_io_request *handoff;

static void *peer_operation(void *context) {
    pthread_detach(pthread_self());
    for (;;) {
        sl_io_file_operation(context);
        pthread_mutex_lock(&peer_lock);
        if (idle_peer) {
            pthread_mutex_unlock(&peer_lock);
            return NULL;
        }
        idle_peer = true;
        while (!handoff) pthread_cond_wait(&peer_ready, &peer_lock);
        context = handoff;
        handoff = NULL;
        idle_peer = false;
        pthread_mutex_unlock(&peer_lock);
    }
}

void sl_io_start_peer(sl_io_request *r) {
    pthread_mutex_lock(&peer_lock);
    if (idle_peer && !handoff) {
        handoff = r;
        pthread_cond_signal(&peer_ready);
        pthread_mutex_unlock(&peer_lock);
        return;
    }
    pthread_mutex_unlock(&peer_lock);
    pthread_t thread;
    int error = pthread_create(&thread, NULL, peer_operation, r);
    if (error) sl_io_complete(r, -error);
}

// One wake covers the entire batch. Detach the list before processing it
// so that a new first producer always triggers the next wake.
static pthread_mutex_t pending_lock = PTHREAD_MUTEX_INITIALIZER;
static sl_io_request *head, *tail;

void sl_io_submit(sl_io_request *r) {
    // Only transfers and readiness waits need the reactor to classify
    // a descriptor or register a watch.
    switch (r->kind) {
    case SL_IO_READ:
    case SL_IO_WRITE:
    case SL_IO_READABLE:
    case SL_IO_WRITABLE:
        break;
    default:
        if (sl_std_deadline_expired(r->deadline)) sl_io_complete(r, SL_IO_TIMED_OUT);
        else if (r->kind == SL_IO_OPEN) sl_io_start_peer(r);
        else sl_io_queue_file(r);
        return;
    }
    r->next = NULL;
    pthread_mutex_lock(&pending_lock);
    bool first = !head;
    if (tail) tail->next = r;
    else head = r;
    tail = r;
    pthread_mutex_unlock(&pending_lock);
    if (first) sl_io_notify();
}

void sl_io_drain(void) {
    pthread_mutex_lock(&pending_lock);
    sl_io_request *r = head;
    head = tail = NULL;
    pthread_mutex_unlock(&pending_lock);
    while (r) {
        // Completion can release the request immediately.
        sl_io_request *next = r->next;
        switch (begin(r)) {
        case SL_IO_DONE: break;
        case SL_IO_WATCH: sl_io_watch_stream(r); break;
        case SL_IO_FILE: sl_io_queue_file(r); break;
        case SL_IO_PEER: sl_io_start_peer(r); break;
        }
        r = next;
    }
}

// Only the reactor touches this min-heap. A ready watch can leave before
// its deadline, so keep its index up to date on every move.
static struct {
    sl_io_watch **items;
    size_t count, capacity;
} deadlines;

sl_io_watch *sl_io_earliest(void) {
    return deadlines.count ? deadlines.items[0] : NULL;
}

static bool earlier(const sl_io_watch *a, const sl_io_watch *b) {
    return a->request->deadline < b->request->deadline;
}

static void place(size_t index, sl_io_watch *w) {
    deadlines.items[index] = w;
    w->heap_index = index;
}

static void sift_up(size_t index, sl_io_watch *w) {
    while (index) {
        size_t parent = (index - 1) / 2;
        sl_io_watch *above = deadlines.items[parent];
        if (!earlier(w, above)) break;
        place(index, above);
        index = parent;
    }
    place(index, w);
}

static bool schedule(sl_io_watch *w) {
    if (deadlines.count == deadlines.capacity) {
        if (deadlines.capacity > SIZE_MAX / sizeof(sl_io_watch *) / 2) return false;
        size_t capacity = deadlines.capacity ? deadlines.capacity * 2 : 32;
        sl_io_watch **items = realloc(deadlines.items, capacity * sizeof(*items));
        if (!items) return false;
        deadlines.items = items;
        deadlines.capacity = capacity;
    }
    sift_up(deadlines.count++, w);
    return true;
}

static void unschedule(sl_io_watch *w) {
    size_t index = w->heap_index;
    sl_io_watch *last = deadlines.items[--deadlines.count];
    if (last == w) return;
    if (earlier(last, w)) {
        sift_up(index, last);
        return;
    }
    while (index < deadlines.count / 2) {
        size_t child = 2 * index + 1;
        if (child + 1 < deadlines.count && earlier(deadlines.items[child + 1], deadlines.items[child]))
            ++child;
        sl_io_watch *below = deadlines.items[child];
        if (!earlier(below, last)) break;
        place(index, below);
        index = child;
    }
    place(index, last);
}

sl_io_watch *sl_io_watch_new(sl_io_request *r) {
    sl_io_watch *w = malloc(sizeof(*w));
    if (!w) return NULL;
    w->request = r;
    if (r && r->deadline && !schedule(w)) {
        free(w);
        return NULL;
    }
    return w;
}

void sl_io_watch_free(sl_io_watch *w) {
    if (w->request && w->request->deadline) unschedule(w);
    free(w);
}
