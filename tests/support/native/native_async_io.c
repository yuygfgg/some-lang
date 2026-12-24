#define _DARWIN_C_SOURCE
#define _DEFAULT_SOURCE
#include "../../../src/native/io.h"
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>
#ifdef __APPLE__
#include <util.h>
#else
#include <pty.h>
#endif

typedef struct {
    bool ready;
    sl_io_request request;
} operation;

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t changed = PTHREAD_COND_INITIALIZER;

// The language fixture covers timer events. This fixture waits on tickets.
void *some_event_retain(void *context) { return context; }
void *some_event_new(void) { abort(); }
void some_event_signal(void *context) { (void)context; abort(); }
void some_event_release(void *context) { (void)context; abort(); }

void sl_scheduler_resume(void *const *tickets, size_t count) {
    pthread_mutex_lock(&lock);
    for (size_t i = 0; i < count; ++i) {
        operation *op = tickets[i];
        assert(!op->ready);
        op->ready = true;
    }
    pthread_cond_broadcast(&changed);
    pthread_mutex_unlock(&lock);
}

static void submit(operation *op, enum sl_io_kind kind, int fd, void *bytes, size_t size) {
    *op = (operation){ .request = { .done = op, .kind = kind, .fd = fd,
                                    .bytes = bytes, .size = size } };
    sl_io_submit(&op->request);
}

static int64_t await_io(operation *op) {
    pthread_mutex_lock(&lock);
    while (!op->ready) pthread_cond_wait(&changed, &lock);
    pthread_mutex_unlock(&lock);
    return op->request.result;
}

static void streams(int *fds) {
    enum { COUNT = 32 };
    operation readers[COUNT], writer;
    char bytes[COUNT], payload[COUNT];
    memset(payload, 'z', sizeof(payload));
    int alias = dup(fds[0]);
    assert(alias != -1);
    for (int i = 0; i < COUNT; ++i)
        submit(&readers[i], SL_IO_READ, i % 2 ? fds[0] : alias, &bytes[i], 1);
    submit(&writer, SL_IO_WRITE, fds[1], payload, sizeof(payload));
    assert(await_io(&writer) == COUNT);
    for (int i = 0; i < COUNT; ++i) {
        assert(await_io(&readers[i]) == 1);
        assert(bytes[i] == 'z');
    }
    assert(!(fcntl(alias, F_GETFL) & O_NONBLOCK));
    assert(!(fcntl(fds[1], F_GETFL) & O_NONBLOCK));
    int flags = fcntl(alias, F_GETFL);
    assert(fcntl(alias, F_SETFL, flags | O_NONBLOCK) == 0);
    submit(&readers[0], SL_IO_READ, alias, bytes, 1);
    assert(await_io(&readers[0]) == -EAGAIN);
    assert(fcntl(alias, F_GETFL) & O_NONBLOCK);
    assert(fcntl(alias, F_SETFL, flags) == 0);
    submit(&readers[0], SL_IO_READ, alias, bytes, 1);
    submit(&writer, SL_IO_CLOSE, fds[1], NULL, 0);
    assert(await_io(&readers[0]) == 0);
    assert(await_io(&writer) == 0);
    close(alias);
    close(fds[0]);
}

typedef struct {
    int alias;
    atomic_bool done;
} mode_check;

static void *check_blocking_mode(void *context) {
    mode_check *check = context;
    do {
        int flags = fcntl(check->alias, F_GETFL);
        assert(flags >= 0 && !(flags & O_NONBLOCK));
    } while (!atomic_load(&check->done));
    return NULL;
}

static void socket_probes(void) {
    int fds[2];
    assert(socketpair(AF_UNIX, SOCK_STREAM, 0, fds) == 0);
    mode_check check = { .alias = dup(fds[0]) };
    assert(check.alias >= 0);
    pthread_t observer;
    assert(pthread_create(&observer, NULL, check_blocking_mode, &check) == 0);
    char byte = 'x';
    sl_io_request probe = { .fd = fds[0], .socket = true, .bytes = &byte, .size = 1 };
    for (int i = 0; i < 4096; ++i) {
        bool retry = false;
        probe.deadline = i % 2 ? sl_std_deadline_after_ms(5000) : 0;
        probe.kind = SL_IO_READ;
        assert(sl_io_try_stream(&probe, &retry) == -EAGAIN && retry);
        probe.kind = SL_IO_WRITE;
        assert(sl_io_try_stream(&probe, &retry) == 1 && !retry);
        assert(read(fds[1], &byte, 1) == 1);
    }
    atomic_store(&check.done, true);
    assert(pthread_join(observer, NULL) == 0);
    close(check.alias);
    close(fds[0]);
    close(fds[1]);
}

static void socket_fast_path(void) {
    int fds[2];
    char byte = 'x';
    assert(socketpair(AF_UNIX, SOCK_STREAM, 0, fds) == 0);
    sl_io_request read_op = { .kind = SL_IO_READ, .fd = fds[0], .bytes = &byte, .size = 1 };
    sl_io_request write_op = { .kind = SL_IO_WRITE, .fd = fds[1], .bytes = &byte, .size = 1 };
    sl_io_request readable = { .kind = SL_IO_READABLE, .fd = fds[0] };
    sl_io_request writable = { .kind = SL_IO_WRITABLE, .fd = fds[1] };
    assert(!sl_io_try_socket(&readable) && readable.socket);
    assert(sl_io_try_socket(&writable) && writable.result == 0);
    assert(!sl_io_try_socket(&read_op) && read_op.socket);
    int flags = fcntl(fds[0], F_GETFL);
    assert(fcntl(fds[0], F_SETFL, flags | O_NONBLOCK) == 0);
    assert(sl_io_try_socket(&read_op) && read_op.result == -EAGAIN);
    assert(fcntl(fds[0], F_SETFL, flags) == 0);
    assert(sl_io_try_socket(&write_op) && write_op.result == 1);
    byte = 0;
    read_op.deadline = sl_std_deadline_after_ms(0);
    readable.deadline = read_op.deadline;
    assert(sl_io_try_socket(&readable) && readable.result == SL_IO_TIMED_OUT);
    readable.deadline = 0;
    assert(sl_io_try_socket(&readable) && readable.result == 0);
    assert(sl_io_try_socket(&read_op) && read_op.result == SL_IO_TIMED_OUT);
    assert(byte == 0);
    read_op.deadline = 0;
    assert(sl_io_try_socket(&read_op) && read_op.result == 1 && byte == 'x');
    close(fds[1]);
    assert(sl_io_try_socket(&read_op) && read_op.result == 0);
    close(fds[0]);

    assert(pipe(fds) == 0);
    sl_io_request pipe_wait = { .kind = SL_IO_WRITABLE, .fd = fds[1] };
    assert(!sl_io_try_socket(&pipe_wait) && !pipe_wait.socket);
    read_op.fd = fds[0];
    write_op.fd = fds[1];
    assert(!sl_io_try_socket(&read_op) && !read_op.socket);
    assert(!sl_io_try_socket(&write_op) && !write_op.socket);
    close(fds[1]);
    assert(read(fds[0], &byte, 1) == 0);
    close(fds[0]);
}

static void mixed_deadlines(void) {
    enum { COUNT = 96 };
    int fds[2];
    assert(socketpair(AF_UNIX, SOCK_STREAM, 0, fds) == 0);
    operation watches[COUNT], writer;
    uint64_t soon = sl_std_deadline_after_ms(100);
    uint64_t later = sl_std_deadline_after_ms(5000);
    for (int i = 0; i < COUNT; ++i) {
        // Mix equal and descending deadlines. Readiness removes watches
        // from the middle of the queue before the remaining waits expire.
        operation *op = &watches[i];
        *op = (operation){ .request = {
            .done = op, .kind = SL_IO_READABLE, .fd = fds[i % 2],
            .deadline = i % 2 ? soon : later - i
        } };
        sl_io_submit(&op->request);
    }
    submit(&writer, SL_IO_WRITE, fds[1], (void *)"x", 1);
    assert(await_io(&writer) == 1);
    for (int i = 0; i < COUNT; ++i)
        assert(await_io(&watches[i]) == (i % 2 ? SL_IO_TIMED_OUT : 0));
    assert(sl_std_deadline_expired(soon));
    close(fds[0]);
    close(fds[1]);
}

static void pipe_backpressure(void) {
    int fds[2];
    assert(pipe(fds) == 0);
    char fill[4096] = {0};
    int flags = fcntl(fds[1], F_GETFL);
    assert(fcntl(fds[1], F_SETFL, flags | O_NONBLOCK) == 0);
    while (write(fds[1], fill, sizeof(fill)) > 0) {}
    assert(errno == EAGAIN);
    assert(fcntl(fds[1], F_SETFL, flags) == 0);
    size_t size = 2 * 1024 * 1024;
    char *large = calloc(1, size);
    assert(large);
    operation writer, reader;
    submit(&writer, SL_IO_WRITE, fds[1], large, size);
    submit(&reader, SL_IO_READ, fds[0], fill, sizeof(fill));
    assert(await_io(&reader) == sizeof(fill));
    int64_t count = await_io(&writer);
    assert(count > 0 && (size_t)count < size);
    free(large);
    close(fds[0]);
    submit(&writer, SL_IO_WRITE, fds[1], fill, 1);
    assert(await_io(&writer) == -EPIPE);
    close(fds[1]);
}

static void fifo_open(int mode, int peer_mode) {
    char path[] = "fifo";
    assert(mkfifo(path, 0600) == 0);
    operation waiting[2], peer;
    for (int i = 0; i < 2; ++i)
        submit(&waiting[i], SL_IO_OPEN, mode, path, strlen(path));
    submit(&peer, SL_IO_OPEN, peer_mode, path, strlen(path));
    int peer_fd = (int)await_io(&peer);
    assert(peer_fd >= 0 && !(fcntl(peer_fd, F_GETFL) & O_NONBLOCK));
    for (int i = 0; i < 2; ++i) {
        int fd = (int)await_io(&waiting[i]);
        assert(fd >= 0 && !(fcntl(fd, F_GETFL) & O_NONBLOCK));
        close(fd);
    }
    close(peer_fd);
    assert(unlink(path) == 0);
}

// Race new submissions against the previous open returning its thread.
static void *repeat_open(void *path) {
    for (int i = 0; i < 32; ++i) {
        operation file;
        submit(&file, SL_IO_OPEN, 0, path, strlen(path));
        int fd = (int)await_io(&file);
        assert(fd >= 0);
        submit(&file, SL_IO_LENGTH, fd, NULL, 0);
        assert(await_io(&file) == 1);
        char byte;
        assert(read(fd, &byte, 1) == 1 && byte == 'x');
        submit(&file, SL_IO_CLOSE, fd, NULL, 0);
        assert(await_io(&file) == 0);
    }
    return NULL;
}

static uint64_t monotonic_ns(void) {
    struct timespec t;
    assert(clock_gettime(CLOCK_MONOTONIC, &t) == 0);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static void terminal_read(void) {
    int master, slave;
    assert(openpty(&master, &slave, NULL, NULL, NULL) == 0);
    struct termios mode;
    assert(tcgetattr(slave, &mode) == 0);
    cfmakeraw(&mode);
    mode.c_cc[VMIN] = 0;
    mode.c_cc[VTIME] = 8;
    assert(tcsetattr(slave, TCSANOW, &mode) == 0);

    operation reader;
    char byte;
    uint64_t start = monotonic_ns();
    submit(&reader, SL_IO_READ, slave, &byte, 1);
    assert(await_io(&reader) == 0);
    assert(monotonic_ns() - start >= 500000000);

    submit(&reader, SL_IO_READ, slave, &byte, 1);
    usleep(100000);
    assert(write(master, "x", 1) == 1);
    assert(await_io(&reader) == 1 && byte == 'x');

    mode.c_cc[VMIN] = 2;
    mode.c_cc[VTIME] = 0;
    assert(tcsetattr(slave, TCSANOW, &mode) == 0);
    char pair[2];
    assert(write(master, "a", 1) == 1);
    submit(&reader, SL_IO_READ, slave, pair, sizeof(pair));
    usleep(100000);
    assert(write(master, "b", 1) == 1);
    assert(await_io(&reader) == 2 && memcmp(pair, "ab", 2) == 0);
    assert(!(fcntl(slave, F_GETFL) & O_NONBLOCK));
    close(slave);
    close(master);
}

int main(void) {
    alarm(10);
    int fds[2];
    assert(pipe(fds) == 0);
    streams(fds);
    assert(socketpair(AF_UNIX, SOCK_STREAM, 0, fds) == 0);
    streams(fds);
    socket_probes();
    socket_fast_path();
    mixed_deadlines();
    pipe_backpressure();
    terminal_read();
    fifo_open(0, 2);
    fifo_open(2, 0);

    char path[] = "/tmp/some-async-XXXXXX";
    int temp = mkstemp(path);
    assert(temp >= 0);
    close(temp);
    operation file;
    submit(&file, SL_IO_OPEN, 1, path, strlen(path));
    int fd = (int)await_io(&file);
    assert(fd >= 0);
#ifdef __linux__
    submit(&file, SL_IO_WRITABLE, fd, NULL, 0);
    assert(await_io(&file) == 0);
#endif
    submit(&file, SL_IO_WRITE, fd, (void *)"x", 1);
    assert(await_io(&file) == 1);
    submit(&file, SL_IO_CLOSE, fd, NULL, 0);
    assert(await_io(&file) == 0);
    pthread_t readers[4];
    for (int i = 0; i < 4; ++i)
        assert(pthread_create(&readers[i], NULL, repeat_open, path) == 0);
    for (int i = 0; i < 4; ++i) assert(pthread_join(readers[i], NULL) == 0);
    submit(&file, SL_IO_OPEN, 0, path, strlen(path));
    fd = (int)await_io(&file);
#ifdef __linux__
    submit(&file, SL_IO_READABLE, fd, NULL, 0);
    assert(await_io(&file) == 0);
#endif
    char got = 0;
    submit(&file, SL_IO_READ, fd, &got, 1);
    assert(await_io(&file) == 1 && got == 'x');
    close(fd);
    unlink(path);
    submit(&file, SL_IO_READ, -1, &got, 1);
    assert(await_io(&file) == -EBADF);
    submit(&file, SL_IO_OPEN, 0, path, strlen(path));
    assert(await_io(&file) == -ENOENT);
    return 0;
}
