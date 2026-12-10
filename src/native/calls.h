#ifndef SOME_LANG_NATIVE_CALLS_H
#define SOME_LANG_NATIVE_CALLS_H

#include "rt.h"
#include <stdint.h>

typedef void (*sl_func)(rt_cell *out, rt_cell *environment, rt_cell **args);
typedef int32_t (*sl_step)(void *frame, rt_cell *item);
typedef void (*sl_frame_cleanup)(void *frame);

void sl_closure(rt_cell *dst, sl_func body, int32_t count, rt_cell **captures, int32_t copyable);
rt_cell *sl_capture(rt_cell *closure, int32_t field);
void sl_call(rt_cell *out, rt_cell *closure, rt_cell **args);

void *sl_generator(rt_cell *dst, sl_step step, sl_frame_cleanup cleanup, int32_t count);
rt_cell *sl_frame_local(void *frame, int32_t local);
int32_t sl_frame_state(void *frame);
void sl_frame_set_state(void *frame, int32_t state);
void sl_resume(rt_cell *out, rt_cell *frame, rt_cell *item);

void sl_spawn(rt_cell *out, rt_cell *work);
void sl_join(rt_cell *out, rt_cell *handle);
void sl_request_cancel(rt_cell *handle);
int32_t sl_cancel_requested(void);

#endif
