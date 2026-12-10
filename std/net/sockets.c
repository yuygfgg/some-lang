// The SocketAddr buffer holds one native sockaddr_in or sockaddr_in6.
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

_Static_assert(sizeof(address) == 28, "SocketAddr storage must fit both address families");

static socklen_t address_length(const address *addr) {
    switch (addr->sa.sa_family) {
    case AF_INET:  return sizeof(addr->v4);
    case AF_INET6: return sizeof(addr->v6);
    default:       return 0;
    }
}

static int unpack(address *out, const uint8_t *src, size_t size) {
    if (size != sizeof(*out)) return -EINVAL;
    memcpy(out, src, size);
    socklen_t length = address_length(out);
    if (!length) return -EAFNOSUPPORT;
#ifdef __APPLE__
    if (out->sa.sa_len != length) return -EINVAL;
#endif
    return 0;
}

int32_t some_net_address(const uint8_t *host, size_t length, uint16_t port,
                         uint8_t *out, size_t size) {
    char text[NI_MAXHOST];
    if (size != sizeof(address) || length == 0 || length >= sizeof(text) ||
        memchr(host, 0, length)) return -EINVAL;
    memcpy(text, host, length);
    text[length] = 0;
    struct addrinfo hints = { .ai_flags = AI_NUMERICHOST, .ai_socktype = SOCK_STREAM };
    struct addrinfo *list;
    int rc = getaddrinfo(text, NULL, &hints, &list);
    if (rc) return rc == EAI_SYSTEM ? -errno : rc == EAI_MEMORY ? -ENOMEM : -EINVAL;
    address addr = {0};
    if (list->ai_family == AF_INET && list->ai_addrlen == sizeof(addr.v4)) {
        memcpy(&addr.v4, list->ai_addr, sizeof(addr.v4));
        addr.v4.sin_port = htons(port);
    } else if (list->ai_family == AF_INET6 && list->ai_addrlen == sizeof(addr.v6)) {
        memcpy(&addr.v6, list->ai_addr, sizeof(addr.v6));
        addr.v6.sin6_port = htons(port);
    } else {
        freeaddrinfo(list);
        return -EAFNOSUPPORT;
    }
    freeaddrinfo(list);
    memcpy(out, &addr, size);
    return 0;
}

int32_t some_net_port(const uint8_t *src, size_t size) {
    address addr;
    int rc = unpack(&addr, src, size);
    if (rc < 0) return rc;
    return ntohs(addr.sa.sa_family == AF_INET ? addr.v4.sin_port : addr.v6.sin6_port);
}

int32_t some_net_ip(const uint8_t *src, size_t size, uint8_t *out, size_t capacity) {
    address addr;
    int rc = unpack(&addr, src, size);
    if (rc < 0) return rc;
    // Allow a percent sign and a decimal uint32_t scope ID after an IPv6 literal.
    char text[INET6_ADDRSTRLEN + 11];
    const void *ip = addr.sa.sa_family == AF_INET ? (const void *)&addr.v4.sin_addr
                                                 : (const void *)&addr.v6.sin6_addr;
    if (!inet_ntop(addr.sa.sa_family, ip, text, sizeof(text))) return -errno;
    size_t length = strlen(text);
    if (addr.sa.sa_family == AF_INET6 && addr.v6.sin6_scope_id) {
        int n = snprintf(text + length, sizeof(text) - length, "%%%u", addr.v6.sin6_scope_id);
        if (n < 0 || (size_t)n >= sizeof(text) - length) return -EINVAL;
        length += (size_t)n;
    }
    if (length > capacity) return -ENOSPC;
    memcpy(out, text, length);
    return (int32_t)length;
}

int32_t some_net_name(int32_t fd, bool peer, uint8_t *out, size_t size) {
    address addr = {0};
    if (size != sizeof(addr)) return -EINVAL;
    socklen_t len = sizeof(addr);
    int rc = peer ? getpeername(fd, &addr.sa, &len) : getsockname(fd, &addr.sa, &len);
    if (rc < 0) return -errno;
    memcpy(out, &addr, size);
    return 0;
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

int32_t some_net_bind(const uint8_t *src, size_t size, bool datagram) {
    address addr;
    int rc = unpack(&addr, src, size);
    if (rc < 0) return rc;
    int fd = configure(socket(addr.sa.sa_family, datagram ? SOCK_DGRAM : SOCK_STREAM, 0), true);
    if (fd < 0) return fd;
    if (!datagram) {
        int yes = 1;
        if (setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &yes, sizeof(yes)) < 0)
            return close_error(fd, errno);
    }
    if (bind(fd, &addr.sa, address_length(&addr)) < 0 || (!datagram && listen(fd, SOMAXCONN) < 0))
        return close_error(fd, errno);
    return fd;
}

int32_t some_net_stream_socket(const uint8_t *src, size_t size) {
    address addr;
    int rc = unpack(&addr, src, size);
    if (rc < 0) return rc;
    return configure(socket(addr.sa.sa_family, SOCK_STREAM, 0), true);
}

static int blocking_stream(int fd) {
    int flags = fcntl(fd, F_GETFL);
    if (flags < 0 || fcntl(fd, F_SETFL, flags & ~O_NONBLOCK) < 0) return -errno;
    return 0;
}

// Return 1 if the caller must wait for writability before checking SO_ERROR.
int32_t some_net_connect(int32_t fd, const uint8_t *src, size_t size) {
    address addr;
    int rc = unpack(&addr, src, size);
    if (rc < 0) return rc;
    if (connect(fd, &addr.sa, address_length(&addr)) == 0) return blocking_stream(fd);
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
                         const uint8_t *peer, size_t peer_size) {
    address addr;
    int rc = unpack(&addr, peer, peer_size);
    if (rc < 0) return rc;
    ssize_t n;
    do {
        n = sendto(fd, src, size, MSG_NOSIGNAL, &addr.sa, address_length(&addr));
    } while (n < 0 && errno == EINTR);
    return n < 0 ? -errno : n;
}

int64_t some_net_recv_from(int32_t fd, uint8_t *dst, size_t size,
                           uint8_t *peer, size_t peer_size) {
    address addr = {0};
    if (peer_size != sizeof(addr)) return -EINVAL;
    ssize_t n;
    do {
        socklen_t len = sizeof(addr);
        n = recvfrom(fd, dst, size, 0, &addr.sa, &len);
    } while (n < 0 && errno == EINTR);
    if (n < 0) return -errno;
    memcpy(peer, &addr, sizeof(addr));
    return n;
}
