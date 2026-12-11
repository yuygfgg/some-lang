#ifndef SOME_LANG_EVENTS_H
#define SOME_LANG_EVENTS_H
#include <stdbool.h>
#include <stddef.h>
#include "some_event.h"

typedef struct sl_event_waiter sl_event_waiter;
typedef struct subscription {
    struct external_event *source;
    sl_event_waiter *waiter;
    struct subscription **previous, *next;
    int64_t index;
} subscription;

struct sl_event_waiter {
    void *context;
    void (*park)(struct sl_event_waiter *);
    void (*wake)(struct sl_event_waiter *);
    subscription single, *subscriptions;
    size_t subscribed;
    int64_t *winner;
};

// Registration, winner selection and removal of sibling subscriptions are atomic.
// Both hooks run under the event lock. A pending waiter must live until wake.
bool sl_event_subscribe(sl_event_waiter *, void *event);
bool sl_selector_subscribe(sl_event_waiter *, void *selector, int64_t *winner);
#endif
