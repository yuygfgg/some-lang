#ifndef SOME_EVENT_H
#define SOME_EVENT_H
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* A new or retained handle owns one reference. Keep a reference for
   each asynchronous producer. Signal publishes all preceding writes. */
void *some_event_new(void);
void *some_event_retain(void *event);
void some_event_release(void *event);
void some_event_signal(void *event);

/* A selector retains its members. A wait uses the members present when it
   starts. If several are already ready, it returns the first added index.
   Cancellation wakes every selector waiter and also affects future waits.
   A canceled or empty selection returns -1. */
void *some_selector_new(void);
void *some_selector_retain(void *selector);
void some_selector_release(void *selector);
int64_t some_selector_add(void *selector, void *event);
void some_selector_cancel(void *selector);

#ifdef __cplusplus
}
#endif
#endif
