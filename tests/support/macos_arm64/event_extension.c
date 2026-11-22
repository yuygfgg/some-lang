#include "some_event.h"

#include <assert.h>
#include <pthread.h>
#include <stdbool.h>

static pthread_t producer;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t start = PTHREAD_COND_INITIALIZER;
static bool ready;
static int64_t result;

static void *publish(void *owned_event) {
    pthread_mutex_lock(&lock);
    while (!ready) pthread_cond_wait(&start, &lock);
    pthread_mutex_unlock(&lock);
    result = 42;
    some_event_signal(owned_event);
    some_event_release(owned_event);
    return NULL;
}

void extension_arm(void *borrowed_event) {
    void *owned = some_event_retain(borrowed_event);
    assert(pthread_create(&producer, NULL, publish, owned) == 0);
}

void extension_trigger(void) {
    pthread_mutex_lock(&lock);
    ready = true;
    pthread_cond_signal(&start);
    pthread_mutex_unlock(&lock);
}

int64_t extension_result(void) {
    int64_t value = result;
    assert(pthread_join(producer, NULL) == 0);
    return value;
}
