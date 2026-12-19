// The mutex protects only the permit counter and the FIFO. A task waits
// for its own event after the worker has left this critical section.
#include "some_event.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdlib.h>

typedef struct waiter {
    void *ready;
    struct waiter *next;
} waiter;

typedef struct {
    atomic_size_t refs;
    pthread_mutex_t lock;
    size_t available;
    waiter *head;
    waiter **tail;
} permit_pool;

void *some_sync_pool_new(size_t limit) {
    permit_pool *pool = calloc(1, sizeof(*pool));
    if (!pool) return NULL;
    if (pthread_mutex_init(&pool->lock, NULL)) {
        free(pool);
        return NULL;
    }
    atomic_init(&pool->refs, 1);
    pool->available = limit;
    pool->tail = &pool->head;
    return pool;
}

void *some_sync_pool_retain(void *handle) {
    permit_pool *pool = handle;
    atomic_fetch_add_explicit(&pool->refs, 1, memory_order_relaxed);
    return pool;
}

void some_sync_pool_drop(void *handle) {
    permit_pool *pool = handle;
    if (atomic_fetch_sub(&pool->refs, 1) != 1) return;
    // Each waiter borrows a live handle. Each grant owns a handle.
    pthread_mutex_destroy(&pool->lock);
    free(pool);
}

bool some_sync_try_acquire(void *handle) {
    permit_pool *pool = handle;
    pthread_mutex_lock(&pool->lock);
    bool acquired = pool->available != 0;
    if (acquired) --pool->available;
    pthread_mutex_unlock(&pool->lock);
    return acquired;
}

static void grant(waiter *item) {
    some_event_signal(item->ready);
    some_event_release(item->ready);
    free(item);
}

bool some_sync_enqueue(void *handle, void *ready) {
    permit_pool *pool = handle;
    waiter *item = malloc(sizeof(*item));
    if (!item) return false;
    *item = (waiter){.ready = some_event_retain(ready)};

    pthread_mutex_lock(&pool->lock);
    // A permit may have arrived since try_acquire. Check again under
    // the same lock that guards insertion to avoid a missed wakeup.
    if (pool->available) {
        --pool->available;
        pthread_mutex_unlock(&pool->lock);
        grant(item);
        return true;
    }
    *pool->tail = item;
    pool->tail = &item->next;
    pthread_mutex_unlock(&pool->lock);
    return true;
}

void some_sync_release(void *handle) {
    permit_pool *pool = handle;
    pthread_mutex_lock(&pool->lock);
    waiter *item = pool->head;
    if (item) {
        // Transfer the grant directly. A newcomer cannot take it while
        // the selected task is waiting to resume.
        pool->head = item->next;
        if (!pool->head) pool->tail = &pool->head;
    } else {
        ++pool->available;
    }
    pthread_mutex_unlock(&pool->lock);
    if (item) grant(item);
}
