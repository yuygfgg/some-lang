// Keep native socket layouts and network byte order inside the shim.
#include <stdbool.h>
#include <stdint.h>

#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

typedef union {
    struct sockaddr sa;
    struct sockaddr_in v4;
    struct sockaddr_in6 v6;
} address;

static socklen_t native_address(const SomeNetAddress *src, address *out) {
    *out = (address){0};
    if (src->ipv6) {
        out->v6.sin6_family = AF_INET6;
        out->v6.sin6_port = htons(src->port);
        out->v6.sin6_scope_id = src->scope_id;
        out->v6.sin6_flowinfo = htonl(src->flowinfo);
        memcpy(&out->v6.sin6_addr, src->ip, sizeof(out->v6.sin6_addr));
#ifdef __APPLE__
        out->v6.sin6_len = sizeof(out->v6);
#endif
        return sizeof(out->v6);
    }
    out->v4.sin_family = AF_INET;
    out->v4.sin_port = htons(src->port);
    memcpy(&out->v4.sin_addr, src->ip, sizeof(out->v4.sin_addr));
#ifdef __APPLE__
    out->v4.sin_len = sizeof(out->v4);
#endif
    return sizeof(out->v4);
}

static int read_address(SomeNetAddress *out, const struct sockaddr *sa, socklen_t size) {
    if (sa->sa_family == AF_INET && size == sizeof(struct sockaddr_in)) {
        const struct sockaddr_in *v4 = (const struct sockaddr_in *)sa;
        *out = (SomeNetAddress){.port = ntohs(v4->sin_port)};
        memcpy(out->ip, &v4->sin_addr, sizeof(v4->sin_addr));
    } else if (sa->sa_family == AF_INET6 && size == sizeof(struct sockaddr_in6)) {
        const struct sockaddr_in6 *v6 = (const struct sockaddr_in6 *)sa;
        *out = (SomeNetAddress){
            .ipv6 = true, .port = ntohs(v6->sin6_port), .scope_id = v6->sin6_scope_id,
            .flowinfo = ntohl(v6->sin6_flowinfo)
        };
        memcpy(out->ip, &v6->sin6_addr, sizeof(v6->sin6_addr));
    } else {
        return -EAFNOSUPPORT;
    }
    return 0;
}

// Positive results classify resolver failures. Negative results are errno.
enum { INVALID_NAME = 1, NOT_FOUND, TEMPORARY, FAILED };

static int lookup(const uint8_t *host, size_t length, int flags, struct addrinfo **list) {
    char text[NI_MAXHOST];
    if (length == 0 || length >= sizeof(text) || memchr(host, 0, length)) return INVALID_NAME;
    memcpy(text, host, length);
    text[length] = 0;
    struct addrinfo hints = { .ai_family = AF_UNSPEC, .ai_flags = flags, .ai_socktype = SOCK_STREAM };
    int rc = getaddrinfo(text, NULL, &hints, list);
    if (!rc) return 0;
    if (rc == EAI_SYSTEM) return errno ? -errno : FAILED;
    if (rc == EAI_MEMORY) return -ENOMEM;
    if (rc == EAI_NONAME) return NOT_FOUND;
#ifdef EAI_NODATA
    if (rc == EAI_NODATA) return NOT_FOUND;
#endif
    return rc == EAI_AGAIN ? TEMPORARY : FAILED;
}

int32_t some_net_address(const uint8_t *host, size_t length, uint16_t port,
                         SomeNetAddress *out) {
    struct addrinfo *list;
    int rc = lookup(host, length, AI_NUMERICHOST, &list);
    if (rc) return rc < 0 ? rc : -EINVAL;
    rc = read_address(out, list->ai_addr, list->ai_addrlen);
    freeaddrinfo(list);
    if (!rc) out->port = port;
    return rc;
}

int32_t some_net_resolve(const uint8_t *host, size_t length, uint16_t port,
                         void (*visit)(void *, SomeNetAddress), void *context) {
    struct addrinfo *list;
    int rc = lookup(host, length, 0, &list);
    if (rc) return rc;
    for (struct addrinfo *item = list; item; item = item->ai_next) {
        SomeNetAddress addr;
        if (read_address(&addr, item->ai_addr, item->ai_addrlen)) continue;
        addr.port = port;
        visit(context, addr);
    }
    freeaddrinfo(list);
    return 0;
}

int32_t some_net_ip(const SomeNetAddress *addr, uint8_t *out, size_t capacity) {
    // Allow a percent sign and a decimal uint32_t scope ID after an IPv6 literal.
    char text[INET6_ADDRSTRLEN + 11];
    int family = addr->ipv6 ? AF_INET6 : AF_INET;
    if (!inet_ntop(family, addr->ip, text, sizeof(text))) return -errno;
    size_t length = strlen(text);
    if (addr->ipv6 && addr->scope_id) {
        int n = snprintf(text + length, sizeof(text) - length, "%%%u", addr->scope_id);
        if (n < 0 || (size_t)n >= sizeof(text) - length) return -EINVAL;
        length += (size_t)n;
    }
    if (length > capacity) return -ENOSPC;
    memcpy(out, text, length);
    return (int32_t)length;
}

int32_t some_net_name(int32_t fd, bool peer, SomeNetAddress *out) {
    address addr = {0};
    socklen_t len = sizeof(addr);
    int rc = peer ? getpeername(fd, &addr.sa, &len) : getsockname(fd, &addr.sa, &len);
    if (rc < 0) return -errno;
    return read_address(out, &addr.sa, len);
}

static int close_error(int fd, int error) {
    close(fd);
    return -error;
}

static int configure(int fd, bool nonblocking) {
    if (fd < 0) return -errno;
    if (fcntl(fd, F_SETFD, FD_CLOEXEC) < 0) return close_error(fd, errno);
    int flags = fcntl(fd, F_GETFL);
    if (flags < 0 || fcntl(fd, F_SETFL, nonblocking ? flags | O_NONBLOCK : flags & ~O_NONBLOCK) < 0)
        return close_error(fd, errno);
    return fd;
}

int32_t some_net_bind(const SomeNetAddress *src, bool datagram) {
    address addr;
    socklen_t len = native_address(src, &addr);
    int fd = configure(socket(addr.sa.sa_family, datagram ? SOCK_DGRAM : SOCK_STREAM, 0), true);
    if (fd < 0) return fd;
    if (!datagram) {
        int yes = 1;
        if (setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &yes, sizeof(yes)) < 0)
            return close_error(fd, errno);
    }
    if (bind(fd, &addr.sa, len) < 0 || (!datagram && listen(fd, SOMAXCONN) < 0))
        return close_error(fd, errno);
    return fd;
}

int32_t some_net_stream_socket(const SomeNetAddress *src) {
    return configure(socket(src->ipv6 ? AF_INET6 : AF_INET, SOCK_STREAM, 0), true);
}

static int blocking_stream(int fd) {
    int flags = fcntl(fd, F_GETFL);
    if (flags < 0 || fcntl(fd, F_SETFL, flags & ~O_NONBLOCK) < 0) return -errno;
    return 0;
}

// Return 1 if the caller must wait for writability before checking SO_ERROR.
int32_t some_net_connect(int32_t fd, const SomeNetAddress *src) {
    address addr;
    socklen_t len = native_address(src, &addr);
    if (connect(fd, &addr.sa, len) == 0) return blocking_stream(fd);
    return errno == EINPROGRESS || errno == EINTR ? 1 : -errno;
}

int32_t some_net_finish_connect(int32_t fd) {
    int error;
    socklen_t size = sizeof(error);
    if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &error, &size) < 0) return -errno;
    return error ? -error : blocking_stream(fd);
}

int32_t some_net_shutdown_write(int32_t fd) {
    return shutdown(fd, SHUT_WR) < 0 ? -errno : 0;
}

int32_t some_net_accept(int32_t fd) {
    int client;
    do { client = accept(fd, NULL, NULL); } while (client < 0 && errno == EINTR);
    return configure(client, false);
}

bool some_net_would_block(int64_t code) {
    return code == -EAGAIN || code == -EWOULDBLOCK;
}

int64_t some_net_send_to(int32_t fd, const uint8_t *src, size_t size,
                         const SomeNetAddress *peer) {
    address addr;
    socklen_t len = native_address(peer, &addr);
    ssize_t n;
    do {
        n = sendto(fd, src, size, MSG_NOSIGNAL, &addr.sa, len);
    } while (n < 0 && errno == EINTR);
    return n < 0 ? -errno : n;
}

int64_t some_net_recv_from(int32_t fd, uint8_t *dst, size_t size,
                           SomeNetAddress *peer) {
    address addr = {0};
    socklen_t len;
    ssize_t n;
    do {
        len = sizeof(addr);
        n = recvfrom(fd, dst, size, 0, &addr.sa, &len);
    } while (n < 0 && errno == EINTR);
    if (n < 0) return -errno;
    int rc = read_address(peer, &addr.sa, len);
    return rc ? rc : n;
}
