#include <arpa/inet.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "llhttp.h"

bool some_http_ipv6(const uint8_t *bytes, size_t n) {
    char address[INET6_ADDRSTRLEN];
    struct in6_addr parsed;
    if (!n || n >= sizeof address || memchr(bytes, 0, n)) return false;
    memcpy(address, bytes, n);
    address[n] = 0;
    return inet_pton(AF_INET6, address, &parsed) == 1;
}

// The callback receives offsets into the current input and expires after this call.
typedef int32_t (*some_http_emit_fn)(void *, int32_t, size_t, size_t);

struct some_http_batch {
    some_http_emit_fn emit;
    void *context;
    int32_t error;
};

struct some_http_parser {
    llhttp_t http;
    size_t protocol_length;
    size_t metadata_left;
    size_t body_left;
    size_t capacity;
    bool head;
    // llhttp can retain span and error positions until the next call.
    char input[];
};

enum {
    SOME_HTTP_METHOD = 1, SOME_HTTP_TARGET, SOME_HTTP_REASON, SOME_HTTP_FIELD, SOME_HTTP_VALUE,
    SOME_HTTP_HEADER_END, SOME_HTTP_TRAILER_END, SOME_HTTP_HEADERS_END, SOME_HTTP_BODY,
    SOME_HTTP_COMPLETE
};
enum {
    SOME_HTTP_INVALID = -1, SOME_HTTP_UNSUPPORTED = -2, SOME_HTTP_METADATA_LIMIT = -3,
    SOME_HTTP_BODY_LIMIT = -4, SOME_HTTP_TRUNCATED = -5
};

static int some_http_fail(llhttp_t *p, int32_t error) {
    struct some_http_batch *batch = p->data;
    batch->error = error;
    return -1;
}

static int some_http_emit(llhttp_t *p, int32_t kind, size_t start, size_t length) {
    struct some_http_batch *batch = p->data;
    int32_t error = batch->emit(batch->context, kind, start, length);
    return error ? some_http_fail(p, error) : 0;
}

static int some_http_span(llhttp_t *p, int32_t kind, const char *at, size_t length) {
    struct some_http_parser *state = (struct some_http_parser *)p;
    return length ? some_http_emit(p, kind, at - state->input, length) : 0;
}

static int some_http_method(llhttp_t *p, const char *at, size_t n) {
    return some_http_span(p, SOME_HTTP_METHOD, at, n);
}

static int some_http_target(llhttp_t *p, const char *at, size_t n) {
    return some_http_span(p, SOME_HTTP_TARGET, at, n);
}

static int some_http_reason(llhttp_t *p, const char *at, size_t n) {
    return some_http_span(p, SOME_HTTP_REASON, at, n);
}

static int some_http_field(llhttp_t *p, const char *at, size_t n) {
    return some_http_span(p, SOME_HTTP_FIELD, at, n);
}

static int some_http_value(llhttp_t *p, const char *at, size_t n) {
    return some_http_span(p, SOME_HTTP_VALUE, at, n);
}

static int some_http_protocol(llhttp_t *p, const char *at, size_t n) {
    struct some_http_parser *state = (struct some_http_parser *)p;
    size_t start = state->protocol_length;
    if (n > 4 - start || memcmp(&"HTTP"[start], at, n))
        return some_http_fail(p, SOME_HTTP_UNSUPPORTED);
    state->protocol_length += n;
    return 0;
}

static int some_http_header_end(llhttp_t *p) {
    int kind = (p->flags & F_TRAILING) ? SOME_HTTP_TRAILER_END : SOME_HTTP_HEADER_END;
    return some_http_emit(p, kind, 0, 0);
}

static int some_http_check_length(llhttp_t *p) {
    struct some_http_parser *state = (struct some_http_parser *)p;
    return p->content_length > state->body_left ? some_http_fail(p, SOME_HTTP_BODY_LIMIT) : 0;
}

static int some_http_headers_end(llhttp_t *p) {
    struct some_http_parser *state = (struct some_http_parser *)p;
    if (state->protocol_length != 4 || p->http_major != 1 || p->http_minor != 1 ||
        p->upgrade || p->status_code == 101) return some_http_fail(p, SOME_HTTP_UNSUPPORTED);
    if (some_http_emit(p, SOME_HTTP_HEADERS_END, 0, 0)) return -1;
    if (p->type == HTTP_REQUEST && p->method == HTTP_TRACE &&
        ((p->flags & F_TRANSFER_ENCODING) || p->content_length))
        return some_http_fail(p, SOME_HTTP_INVALID);
    if (p->type == HTTP_RESPONSE) {
        unsigned status = p->status_code;
        if (status < 100 || status > 599) return some_http_fail(p, SOME_HTTP_INVALID);
        if (status < 200 || status == 204) {
            if (p->flags & (F_CONTENT_LENGTH | F_TRANSFER_ENCODING))
                return some_http_fail(p, SOME_HTTP_INVALID);
            return 1;
        }
        // On HEAD and 304 the length describes a hypothetical representation.
        if (state->head || status == 304) return 1;
        if (status == 205 && p->content_length) return some_http_fail(p, SOME_HTTP_INVALID);
    }
    return (p->flags & F_CONTENT_LENGTH) ? some_http_check_length(p) : 0;
}

static int some_http_body(llhttp_t *p, const char *at, size_t n) {
    struct some_http_parser *state = (struct some_http_parser *)p;
    if (n > state->body_left) return some_http_fail(p, SOME_HTTP_BODY_LIMIT);
    if (p->status_code == 205 && n > 0) return some_http_fail(p, SOME_HTTP_INVALID);
    state->body_left -= n;
    return some_http_span(p, SOME_HTTP_BODY, at, n);
}

static int some_http_complete(llhttp_t *p) {
    if (some_http_emit(p, SOME_HTTP_COMPLETE, p->status_code, llhttp_should_keep_alive(p))) return -1;
    return HPE_PAUSED;
}

static const llhttp_settings_t some_http_settings = {
    .on_protocol = some_http_protocol,
    .on_method = some_http_method,
    .on_url = some_http_target,
    .on_status = some_http_reason,
    .on_header_field = some_http_field,
    .on_header_value = some_http_value,
    .on_header_value_complete = some_http_header_end,
    .on_headers_complete = some_http_headers_end,
    .on_chunk_header = some_http_check_length,
    .on_body = some_http_body,
    .on_message_complete = some_http_complete,
};

void *some_http_new(bool request, bool head, size_t metadata, size_t body_limit, size_t capacity) {
    if (capacity > SIZE_MAX - sizeof(struct some_http_parser)) return NULL;
    struct some_http_parser *state = calloc(1, sizeof(*state) + capacity);
    if (!state) return NULL;
    llhttp_init(&state->http, request ? HTTP_REQUEST : HTTP_RESPONSE, &some_http_settings);
    state->capacity = capacity;
    state->head = head;
    state->metadata_left = metadata;
    state->body_left = body_limit;
    return state;
}

void some_http_free(void *parser) { free(parser); }

// Zero needs more input. A positive result is the message boundary plus one.
// At EOF, only a response delimited by closing the connection can complete.
int64_t some_http_feed(void *parser, const uint8_t *bytes, size_t n,
                       some_http_emit_fn emit, void *ctx) {
    struct some_http_parser *state = parser;
    llhttp_t *p = &state->http;
    if (n > state->capacity) return SOME_HTTP_INVALID;
    if (n) memcpy(state->input, bytes, n);
    struct some_http_batch batch = { emit, ctx, 0 };
    size_t before = state->body_left;
    p->data = &batch;
    llhttp_errno_t code = n ? llhttp_execute(p, state->input, n) : llhttp_finish(p);
    p->data = NULL;
    if (batch.error) return batch.error;
    if (!n) return code == HPE_PAUSED ? 1 : SOME_HTTP_TRUNCATED;
    if (code != HPE_OK && code != HPE_PAUSED) return SOME_HTTP_INVALID;
    size_t used = code == HPE_PAUSED ? (size_t)(llhttp_get_error_pos(p) - state->input) : n;
    // Include start lines, whitespace, chunk framing and trailers in this limit.
    size_t metadata = used - (before - state->body_left);
    if (metadata > state->metadata_left) return SOME_HTTP_METADATA_LIMIT;
    state->metadata_left -= metadata;
    return code == HPE_PAUSED ? (int64_t)used + 1 : 0;
}
