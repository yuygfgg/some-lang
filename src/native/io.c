// POSIX byte I/O for the standard library. Return a negative errno on failure.
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

int64_t some_fd_read(int32_t fd, uint8_t *dst, size_t size) {
    ssize_t n;
    do {
        n = read(fd, dst, size > SSIZE_MAX ? SSIZE_MAX : size);
    } while (n < 0 && errno == EINTR);
    return n < 0 ? -errno : n;
}

int64_t some_fd_write(int32_t fd, const uint8_t *src, size_t size) {
    sigset_t pipe_signal, previous, pending;
    sigemptyset(&pipe_signal);
    sigaddset(&pipe_signal, SIGPIPE);
    int error = pthread_sigmask(SIG_BLOCK, &pipe_signal, &previous);
    if (error) return -error;

    // Standard signals coalesce. Preserve a SIGPIPE that predates this write.
    sigpending(&pending);
    int already_pending = sigismember(&pending, SIGPIPE);
    ssize_t n;
    do {
        n = write(fd, src, size > SSIZE_MAX ? SSIZE_MAX : size);
    } while (n < 0 && errno == EINTR);
    int64_t result = n < 0 ? -errno : n;
    if (result == -EPIPE && !already_pending) {
        // If the process ignores SIGPIPE, there might be no signal to consume.
        sigpending(&pending);
        if (sigismember(&pending, SIGPIPE)) {
            int received;
            sigwait(&pipe_signal, &received);
        }
    }
    pthread_sigmask(SIG_SETMASK, &previous, NULL);
    return result;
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
