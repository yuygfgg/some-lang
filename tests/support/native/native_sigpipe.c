#define _POSIX_C_SOURCE 200809L
#define _DARWIN_C_SOURCE
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <sys/socket.h>
#include <unistd.h>

int64_t some_fd_write(int32_t fd, const uint8_t *src, size_t size);

static volatile sig_atomic_t received;
static void record(int signal) { received = signal; }

static void *writer(void *arg) {
    int fd = *(int *)arg;
    for (int i = 0; i < 100; ++i)
        assert(some_fd_write(fd, (const uint8_t *)"x", 1) == -EPIPE);
    return NULL;
}

int main(void) {
    struct sigaction action = { .sa_handler = record };
    sigemptyset(&action.sa_mask);
    assert(sigaction(SIGPIPE, &action, NULL) == 0);

    int ends[2];
    assert(pipe(ends) == 0);
    assert(close(ends[0]) == 0);
    int alias = dup(ends[1]);
    assert(alias >= 0);
    for (int preset = 0; preset < 2; ++preset) {
#ifdef __APPLE__
        assert(fcntl(alias, F_SETNOSIGPIPE, preset) == 0);
#else
        sigset_t mask, old;
        sigemptyset(&mask);
        sigaddset(&mask, SIGPIPE);
        assert(pthread_sigmask(preset ? SIG_BLOCK : SIG_UNBLOCK, &mask, &old) == 0);
        if (preset) assert(raise(SIGPIPE) == 0);
#endif
        pthread_t other;
        assert(pthread_create(&other, NULL, writer, &alias) == 0);
        writer(&ends[1]);
        assert(pthread_join(other, NULL) == 0);
#ifdef __APPLE__
        assert(fcntl(alias, F_GETNOSIGPIPE) == preset);
#else
        sigset_t pending, current;
        assert(pthread_sigmask(SIG_SETMASK, NULL, &current) == 0);
        assert(sigismember(&current, SIGPIPE) == preset);
        assert(sigpending(&pending) == 0 && sigismember(&pending, SIGPIPE) == preset);
        if (preset) {
            int signal;
            assert(sigwait(&mask, &signal) == 0 && signal == SIGPIPE);
        }
        assert(pthread_sigmask(SIG_SETMASK, &old, NULL) == 0);
#endif
    }
    assert(received == 0);
#ifdef __APPLE__
    assert(fcntl(alias, F_SETNOSIGPIPE, 0) == 0);
#endif
    assert(write(alias, "x", 1) == -1 && errno == EPIPE);
    assert(received == SIGPIPE);
    close(ends[1]);
    close(alias);

    received = 0;
    assert(socketpair(AF_UNIX, SOCK_STREAM, 0, ends) == 0);
    close(ends[0]);
    assert(some_fd_write(ends[1], (const uint8_t *)"x", 1) == -EPIPE);
    assert(received == 0);
    close(ends[1]);
    return 0;
}
