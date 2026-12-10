// POSIX byte I/O for the standard library. Return a negative errno on failure.
#define _POSIX_C_SOURCE 200809L
#define _DARWIN_C_SOURCE
#include <sys/socket.h>
#include <sys/stat.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <time.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

void some_fd_store(void *slot, int32_t raw) {
    *(int32_t *)slot = raw;
}

int32_t some_fd_acquire(void (*init)(void *, void *), void *context) {
    int32_t descriptor = -EINVAL;
    init(context, &descriptor);
    return descriptor;
}

int64_t some_fd_read(int32_t fd, uint8_t *dst, size_t size) {
    ssize_t n;
    do {
        n = read(fd, dst, size > SSIZE_MAX ? SSIZE_MAX : size);
    } while (n < 0 && errno == EINTR);
    return n < 0 ? -errno : n;
}

static int64_t write_bytes(int fd, const uint8_t *src, size_t size) {
    ssize_t n;
    do {
        n = write(fd, src, size > SSIZE_MAX ? SSIZE_MAX : size);
    } while (n < 0 && errno == EINTR);
    return n < 0 ? -errno : n;
}

#if defined(__APPLE__)
// Darwin sends SIGPIPE to the process. F_SETNOSIGPIPE covers the open file
// description, including duplicate descriptors. Serialize overlapping writes
// to the same pipe while its option is temporarily enabled.
typedef struct pipe_writer {
    dev_t device;
    ino_t inode;
    struct pipe_writer *next;
} pipe_writer;

static pipe_writer *writers;
static pthread_mutex_t writers_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t writer_done = PTHREAD_COND_INITIALIZER;

static int writing_pipe(dev_t device, ino_t inode) {
    for (pipe_writer *w = writers; w; w = w->next)
        if (w->device == device && w->inode == inode) return 1;
    return 0;
}

static int64_t write_pipe(int fd, const struct stat *st, const uint8_t *src, size_t size) {
    pipe_writer writer = { .device = st->st_dev, .inode = st->st_ino };
    pthread_mutex_lock(&writers_lock);
    while (writing_pipe(writer.device, writer.inode))
        pthread_cond_wait(&writer_done, &writers_lock);
    writer.next = writers;
    writers = &writer;
    pthread_mutex_unlock(&writers_lock);

    int previous = fcntl(fd, F_GETNOSIGPIPE);
    int64_t result;
    if (previous < 0 || (!previous && fcntl(fd, F_SETNOSIGPIPE, 1) < 0)) {
        result = -errno;
    } else {
        result = write_bytes(fd, src, size);
        if (!previous && fcntl(fd, F_SETNOSIGPIPE, 0) < 0 && result >= 0) result = -errno;
    }

    pthread_mutex_lock(&writers_lock);
    pipe_writer **link = &writers;
    while (*link != &writer) link = &(*link)->next;
    *link = writer.next;
    pthread_cond_broadcast(&writer_done);
    pthread_mutex_unlock(&writers_lock);
    return result;
}

#else
// On Linux a pipe write sends SIGPIPE to the writing thread. Leave the
// process disposition and any previously pending signal alone.
static int64_t write_pipe(int fd, const struct stat *st, const uint8_t *src, size_t size) {
    (void)st;
    sigset_t pipe, old, pending;
    sigemptyset(&pipe);
    sigaddset(&pipe, SIGPIPE);
    int error = pthread_sigmask(SIG_BLOCK, &pipe, &old);
    if (error) return -error;
    int64_t result;
    if (sigpending(&pending) < 0) {
        result = -errno;
    } else {
        result = write_bytes(fd, src, size);
        if (result == -EPIPE && !sigismember(&pending, SIGPIPE)) {
            struct timespec immediate = {0};
            while (sigtimedwait(&pipe, NULL, &immediate) < 0 && errno == EINTR) {}
        }
    }
    error = pthread_sigmask(SIG_SETMASK, &old, NULL);
    return error ? -error : result;
}
#endif

int64_t some_fd_write(int32_t fd, const uint8_t *src, size_t size) {
    struct stat st;
    if (fstat(fd, &st) < 0) return -errno;
    if (S_ISFIFO(st.st_mode)) return write_pipe(fd, &st, src, size);
    if (S_ISSOCK(st.st_mode)) {
        ssize_t n;
        do {
            n = send(fd, src, size > SSIZE_MAX ? SSIZE_MAX : size, MSG_NOSIGNAL);
        } while (n < 0 && errno == EINTR);
        return n < 0 ? -errno : n;
    }
    return write_bytes(fd, src, size);
}

int32_t some_fd_open(const uint8_t *path, size_t size, int32_t mode) {
    if (size == SIZE_MAX || memchr(path, '\0', size)) return -EINVAL;
    char *name = malloc(size + 1);
    if (!name) return -ENOMEM;
    memcpy(name, path, size);
    name[size] = '\0';
    const int flags[] = {O_RDONLY, O_WRONLY | O_CREAT | O_TRUNC, O_WRONLY | O_CREAT | O_APPEND};
    int fd = -EINVAL;
    if (mode >= 0 && mode < 3) {
        do {
            fd = open(name, flags[mode] | O_CLOEXEC, 0666);
        } while (fd < 0 && errno == EINTR);
        if (fd < 0) fd = -errno;
    }
    free(name);
    return fd;
}

int32_t some_fd_close(int32_t fd) {
    // A retry could close a descriptor that another thread has acquired.
    return close(fd) < 0 ? -errno : 0;
}
