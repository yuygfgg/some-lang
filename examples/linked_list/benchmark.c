#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#if defined(LOCAL_RC) || defined(ATOMIC_RC) || defined(PACKED)
#include "shared_nodes.h"
#else
typedef struct Node {
    struct Node *prev;
    int64_t value;
    struct Node *next;
} Node;

typedef struct { Node root; } List;

static void init(List *xs) {
    xs->root = (Node){&xs->root, 0, &xs->root};
}

static void push_back(List *xs, int64_t value) {
    Node *root = &xs->root;
    Node *item = malloc(sizeof(Node));
    if (!item)
        abort();
    *item = (Node){root->prev, value, root};
    root->prev->next = item;
    root->prev = item;
}

static void visit(List *xs, int64_t n) {
    Node *cursor = xs->root.next;
    for (int64_t i = 0; i < n; ++i) {
        if (cursor == &xs->root || cursor->value != i)
            abort();
        cursor = cursor->next;
    }
}

static int64_t pop_back(List *xs) {
    Node *last = xs->root.prev;
    if (last == &xs->root)
        abort();
    int64_t value = last->value;
    last->prev->next = &xs->root;
    xs->root.prev = last->prev;
    free(last);
    return value;
}

static void finish(List *xs) {
    if (xs->root.next != &xs->root || xs->root.prev != &xs->root)
        abort();
}
#endif

static uint64_t now(void) {
#ifdef __APPLE__
    return clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
#else
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) != 0)
        abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
#endif
}

static void exercise(int64_t n, int trial) {
    uint64_t start = now();
    List xs;
    init(&xs);
    for (int64_t i = 0; i < n; ++i)
        push_back(&xs, i);
    uint64_t appended = now();
    visit(&xs, n);
    uint64_t visited = now();
    for (int64_t i = n; i > 0; --i)
        if (pop_back(&xs) != i - 1)
            abort();
    finish(&xs);
    uint64_t end = now();
    if (trial >= 0)
        printf("%" PRId64 " %d %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
               n, trial, end - start, appended - start, visited - appended, end - visited);
}

int main(void) {
    const int sizes[] = {400, 800, 1600, 10000, 100000};
    exercise(50, -1);
    for (size_t i = 0; i < sizeof(sizes) / sizeof(sizes[0]); ++i)
        for (int trial = 0; trial < 9; ++trial)
            exercise(sizes[i], trial);
}
