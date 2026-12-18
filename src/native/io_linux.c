// Linux readiness and monotonic timers share one epoll reactor. Blocking
// filesystem operations run on native threads, outside the task worker pool.
#define _GNU_SOURCE
#include "io.h"
#include "some_event.h"

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/timerfd.h>
#include <unistd.h>

static pthread_once_t once = PTHREAD_ONCE_INIT;
static int reactor, wake_fd;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t file_ready = PTHREAD_COND_INITIALIZER;

typedef struct {
    sl_io_request *head, *tail;
} queue;
static queue incoming, files;

static void push(queue *q, sl_io_request *r) {
    r->next = NULL;
    if (q->tail) q->tail->next = r;
    else q->head = r;
    q->tail = r;
}

static _Noreturn void fail(const char *operation, int error) {
    fprintf(stderr, "some-lang: %s: %s\n", operation, strerror(error));
    exit(2);
}

static void *file_worker(void *unused) {
    (void)unused;
    for (;;) {
        pthread_mutex_lock(&lock);
        while (!files.head) pthread_cond_wait(&file_ready, &lock);
        sl_io_request *r = files.head;
        files.head = r->next;
        if (!files.head) files.tail = NULL;
        pthread_mutex_unlock(&lock);
        sl_io_file_operation(r);
    }
    return NULL;
}

static void *peer_operation(void *context) {
    pthread_detach(pthread_self());
    sl_io_file_operation(context);
    return NULL;
}

static void start_peer(sl_io_request *r) {
    pthread_t thread;
    int error = pthread_create(&thread, NULL, peer_operation, r);
    if (error) sl_io_complete(r, -error);
}

typedef struct {
    sl_io_request *request;
    void *timer;
    int fd;
    bool socket;
    size_t heap_index;
} watcher;

// Only the reactor touches this min-heap. A ready watch can leave before
// its deadline, so keep its index up to date on every move.
static struct {
    watcher **items;
    size_t count, capacity;
} deadlines;

static watcher *earliest(void) {
    return deadlines.count ? deadlines.items[0] : NULL;
}

static bool earlier(const watcher *a, const watcher *b) {
    return a->request->deadline < b->request->deadline;
}

static void place(size_t index, watcher *w) {
    deadlines.items[index] = w;
    w->heap_index = index;
}

static void sift_up(size_t index, watcher *w) {
    while (index) {
        size_t parent = (index - 1) / 2;
        watcher *above = deadlines.items[parent];
        if (!earlier(w, above)) break;
        place(index, above);
        index = parent;
    }
    place(index, w);
}

static bool schedule(watcher *w) {
    if (deadlines.count == deadlines.capacity) {
        if (deadlines.capacity > SIZE_MAX / sizeof(watcher *) / 2) return false;
        size_t capacity = deadlines.capacity ? deadlines.capacity * 2 : 32;
        watcher **items = realloc(deadlines.items, capacity * sizeof(*items));
        if (!items) return false;
        deadlines.items = items;
        deadlines.capacity = capacity;
    }
    sift_up(deadlines.count++, w);
    return true;
}

static void unschedule(watcher *w) {
    size_t index = w->heap_index;
    watcher *last = deadlines.items[--deadlines.count];
    if (last == w) return;
    if (earlier(last, w)) {
        sift_up(index, last);
        return;
    }
    while (index < deadlines.count / 2) {
        size_t child = 2 * index + 1;
        if (child + 1 < deadlines.count && earlier(deadlines.items[child + 1], deadlines.items[child]))
            ++child;
        watcher *below = deadlines.items[child];
        if (!earlier(below, last)) break;
        place(index, below);
        index = child;
    }
    place(index, last);
}

static int timeout_ms(void) {
    watcher *first = earliest();
    if (!first) return -1;
    uint64_t ns = sl_io_remaining_ns(first->request->deadline);
    uint64_t ms = (ns + 999999) / 1000000;
    return ms > INT_MAX ? INT_MAX : (int)ms;
}

static int add_watch(int fd, uint32_t events, sl_io_request *r, bool socket, void *timer) {
    watcher *w = malloc(sizeof(*w));
    if (!w) return ENOMEM;
    *w = (watcher){ .fd = fd, .request = r, .socket = socket, .timer = timer };
    bool timed = r && r->deadline;
    if (timed && !schedule(w)) {
        free(w);
        return ENOMEM;
    }
    struct epoll_event event = { .events = events, .data.ptr = w };
    if (epoll_ctl(reactor, EPOLL_CTL_ADD, fd, &event) == 0) return 0;
    int error = errno;
    if (timed) unschedule(w);
    free(w);
    return error;
}

static void watch_stream(sl_io_request *r, bool socket) {
    // epoll keys registrations by (fd number, open file description). A
    // duplicate allows independent readers/writers to wait on the same fd.
    int fd = fcntl(r->fd, F_DUPFD_CLOEXEC, 0);
    if (fd < 0) {
        sl_io_complete(r, -errno);
        return;
    }
    uint32_t events = r->kind == SL_IO_READ || r->kind == SL_IO_READABLE ? EPOLLIN : EPOLLOUT;
    int error = add_watch(fd, events, r, socket, NULL);
    if (error) {
        close(fd);
        // epoll refuses some descriptors, including regular files. poll(2)
        // implements readiness on them and can block for some device drivers.
        if (error == EPERM && !r->deadline && (r->kind == SL_IO_READABLE || r->kind == SL_IO_WRITABLE))
            start_peer(r);
        else
            sl_io_complete(r, -error);
    }
}

static void submit(sl_io_request *r) {
    bool socket = false;
    switch (sl_io_begin(r, &socket)) {
    case SL_IO_DONE: break;
    case SL_IO_WATCH: watch_stream(r, socket); break;
    case SL_IO_PEER: start_peer(r); break;
    case SL_IO_FILE:
        pthread_mutex_lock(&lock);
        push(&files, r);
        pthread_cond_signal(&file_ready);
        pthread_mutex_unlock(&lock);
        break;
    }
}

static void submit_incoming(void) {
    eventfd_t count;
    while (eventfd_read(wake_fd, &count) < 0 && errno == EINTR) {}
    pthread_mutex_lock(&lock);
    sl_io_request *r = incoming.head;
    incoming = (queue){0};
    pthread_mutex_unlock(&lock);
    while (r) {
        sl_io_request *next = r->next;
        submit(r);
        r = next;
    }
}

static void finish(watcher *w, int64_t result) {
    sl_io_request *r = w->request;
    // Closing the duplicate alone keeps epoll's registration alive while
    // the caller owns the original fd. Remove it before releasing the waiter.
    if (epoll_ctl(reactor, EPOLL_CTL_DEL, w->fd, NULL) < 0)
        fail("remove epoll watch", errno);
    close(w->fd);
    if (r) {
        if (r->deadline) unschedule(w);
        sl_io_complete(r, result);
    } else {
        some_event_signal(w->timer);
        some_event_release(w->timer);
    }
    free(w);
}

static void ready(watcher *w) {
    bool retry = false;
    int64_t result = w->request ? sl_io_try_stream(w->request, w->socket, &retry) : 0;
    if (!retry) finish(w, result);
}

static void *reactor_loop(void *unused) {
    (void)unused;
    for (;;) {
        struct epoll_event events[64];
        int n = epoll_wait(reactor, events, 64, timeout_ms());
        if (n < 0 && errno != EINTR) fail("epoll_wait", errno);
        for (int i = 0; i < n; ++i) {
            if (events[i].data.ptr) ready(events[i].data.ptr);
            else submit_incoming();
        }
        // Expire only after draining the batch. No pending event can still
        // carry a pointer to the watcher we are about to release.
        watcher *w;
        while ((w = earliest()) && sl_std_deadline_expired(w->request->deadline))
            finish(w, SL_IO_TIMED_OUT);
    }
    return NULL;
}

static void initialize(void) {
    reactor = epoll_create1(EPOLL_CLOEXEC);
    if (reactor < 0) fail("epoll_create1", errno);
    wake_fd = eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK);
    if (wake_fd < 0) fail("eventfd", errno);
    struct epoll_event wake = { .events = EPOLLIN };
    if (epoll_ctl(reactor, EPOLL_CTL_ADD, wake_fd, &wake) < 0)
        fail("register reactor wakeup", errno);
    pthread_t thread;
    for (int i = 0; i < 2; ++i) {
        int error = pthread_create(&thread, NULL, file_worker, NULL);
        if (error) fail("start file worker", error);
        pthread_detach(thread);
    }
    int error = pthread_create(&thread, NULL, reactor_loop, NULL);
    if (error) fail("start I/O reactor", error);
    pthread_detach(thread);
}

void sl_io_submit(sl_io_request *r) {
    pthread_once(&once, initialize);
    some_event_retain(r->done);
    pthread_mutex_lock(&lock);
    push(&incoming, r);
    pthread_mutex_unlock(&lock);
    int n;
    do { n = eventfd_write(wake_fd, 1); } while (n < 0 && errno == EINTR);
    if (n < 0 && errno != EAGAIN) fail("wake I/O reactor", errno);
}

void *some_event_after_ms(uint32_t delay) {
    void *event = some_event_new();
    if (delay == 0) {
        some_event_signal(event);
        return event;
    }
    pthread_once(&once, initialize);
    int fd = timerfd_create(CLOCK_MONOTONIC, TFD_NONBLOCK | TFD_CLOEXEC);
    if (fd < 0) fail("timerfd_create", errno);
    struct itimerspec time = { .it_value = { delay / 1000, (delay % 1000) * 1000000L } };
    if (timerfd_settime(fd, 0, &time, NULL) < 0) fail("timerfd_settime", errno);
    int error = add_watch(fd, EPOLLIN, NULL, false, some_event_retain(event));
    if (error) fail("register timer", error);
    return event;
}
