#include "events.h"
#include <stdlib.h>
#include <stdatomic.h>
#include <pthread.h>

_Noreturn void rt_abort(const char *);
static void *allocate(size_t count, size_t size) {
    void *memory = calloc(count, size);
    if (!memory)
        rt_abort("event allocation failed");
    return memory;
}

typedef struct external_event {
    atomic_size_t refs;
    pthread_mutex_t lock;
    bool shared;
    atomic_bool ready;
    subscription *head;
} external_event;

typedef struct {
    atomic_size_t refs;
    external_event *cancel;
    external_event **members;
    size_t count, capacity;
} selector;

// A selector must unlink a waiter from all its sources atomically. The
// first selector to add an event transfers its list to this common lock.
// Ordinary waits on unrelated events never contend on the selector lock.
static pthread_mutex_t selector_lock = PTHREAD_MUTEX_INITIALIZER;

static pthread_mutex_t *lock_event(external_event *e) {
    pthread_mutex_lock(&e->lock);
    if (!e->shared) return &e->lock;
    pthread_mutex_unlock(&e->lock);
    pthread_mutex_lock(&selector_lock);
    return &selector_lock;
}

void *some_event_new(void) {
    external_event *e = allocate(1, sizeof(*e));
    atomic_init(&e->refs, 1);
    atomic_init(&e->ready, false);
    if (pthread_mutex_init(&e->lock, NULL)) rt_abort("event lock initialization failed");
    return e;
}

void *some_event_retain(void *handle) {
    external_event *e = handle;
    atomic_fetch_add_explicit(&e->refs, 1, memory_order_relaxed);
    return e;
}

void some_event_release(void *handle) {
    external_event *e = handle;
    if (atomic_fetch_sub(&e->refs, 1) == 1) {
        pthread_mutex_destroy(&e->lock);
        free(e);
    }
}

static void subscribe(sl_event_waiter *waiter, external_event *source, int64_t index) {
    subscription *sub = &waiter->subscriptions[waiter->subscribed++];
    *sub = (subscription){
        .source = some_event_retain(source),
        .waiter = waiter,
        .index = index,
        .previous = &source->head,
        .next = source->head,
    };
    if (sub->next)
        sub->next->previous = &sub->next;
    source->head = sub;
}

static void unsubscribe_all(sl_event_waiter *waiter) {
    for (size_t i = 0; i < waiter->subscribed; ++i) {
        subscription *sub = &waiter->subscriptions[i];
        *sub->previous = sub->next;
        if (sub->next)
            sub->next->previous = sub->previous;
        some_event_release(sub->source);
    }
    if (waiter->subscriptions != &waiter->single)
        free(waiter->subscriptions);
    waiter->subscriptions = NULL;
    waiter->subscribed = 0;
    waiter->winner = NULL;
}

void some_event_signal(void *handle) {
    external_event *source = handle;
    pthread_mutex_t *lock = lock_event(source);
    atomic_store_explicit(&source->ready, true, memory_order_release);
    while (source->head) {
        subscription *sub = source->head;
        sl_event_waiter *waiter = sub->waiter;
        if (waiter->winner)
            *waiter->winner = sub->index;
        unsubscribe_all(waiter);
        waiter->wake(waiter);
    }
    pthread_mutex_unlock(lock);
}

static bool wait_sources(sl_event_waiter *waiter, external_event **members, size_t count,
                         external_event *cancel, int64_t *winner) {
    if (!count || (cancel && cancel->ready))
        return false;
    for (size_t i = 0; i < count; ++i) {
        if (members[i]->ready) {
            if (winner)
                *winner = (int64_t)i;
            return false;
        }
    }
    size_t n = count + (cancel != NULL);
    waiter->subscriptions = n == 1 ? &waiter->single : allocate(n, sizeof(subscription));
    waiter->winner = winner;
    // Prepend in reverse order so duplicate members choose the first index.
    for (size_t i = count; i > 0; --i)
        subscribe(waiter, members[i - 1], (int64_t)(i - 1));
    if (cancel)
        subscribe(waiter, cancel, -1);
    if (waiter->park)
        waiter->park(waiter);
    return true;
}

bool sl_event_subscribe(sl_event_waiter *waiter, void *handle) {
    external_event *e = handle;
    // Readiness is permanent. Acquire the producer's writes here, or
    // recheck under the list lock before installing a subscription.
    if (atomic_load_explicit(&e->ready, memory_order_acquire)) return false;
    pthread_mutex_t *lock = lock_event(e);
    bool pending = wait_sources(waiter, &e, 1, NULL, NULL);
    pthread_mutex_unlock(lock);
    return pending;
}

void *some_selector_new(void) {
    selector *s = allocate(1, sizeof(*s));
    atomic_init(&s->refs, 1);
    s->cancel = some_event_new();
    s->cancel->shared = true;
    return s;
}

void *some_selector_retain(void *handle) {
    selector *s = handle;
    atomic_fetch_add_explicit(&s->refs, 1, memory_order_relaxed);
    return s;
}

void some_selector_cancel(void *handle) { some_event_signal(((selector *)handle)->cancel); }

void some_selector_release(void *handle) {
    selector *s = handle;
    if (atomic_fetch_sub(&s->refs, 1) != 1)
        return;
    some_selector_cancel(s);
    some_event_release(s->cancel);
    for (size_t i = 0; i < s->count; ++i)
        some_event_release(s->members[i]);
    free(s->members);
    free(s);
}

int64_t some_selector_add(void *handle, void *source) {
    selector *s = handle;
    external_event *e = source;
    pthread_mutex_lock(&e->lock);
    pthread_mutex_lock(&selector_lock);
    if (!s->cancel->ready) e->shared = true;
    pthread_mutex_unlock(&e->lock);
    int64_t index = -1;
    if (!s->cancel->ready) {
        if (s->count == s->capacity) {
            if (s->capacity > SIZE_MAX / 2 / sizeof(*s->members))
                rt_abort("selector is too large");
            size_t n = s->capacity ? s->capacity * 2 : 4;
            external_event **members = realloc(s->members, n * sizeof(*members));
            if (!members)
                rt_abort("selector allocation failed");
            s->members = members;
            s->capacity = n;
        }
        index = (int64_t)s->count;
        s->members[s->count++] = some_event_retain(source);
    }
    pthread_mutex_unlock(&selector_lock);
    return index;
}

bool sl_selector_subscribe(sl_event_waiter *waiter, void *handle, int64_t *winner) {
    selector *s = handle;
    *winner = -1;
    pthread_mutex_lock(&selector_lock);
    bool ticket = wait_sources(waiter, s->members, s->count, s->cancel, winner);
    pthread_mutex_unlock(&selector_lock);
    return ticket;
}
