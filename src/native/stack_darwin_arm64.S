/* macOS arm64 Mach-O. The layout and target checks also apply to its tests. */
#include "stack_runtime.h"

.text
.p2align 2

/* x0 and x1 point to contexts, with the saved SP at offset zero. This
   routine runs at a normal call boundary and needs no stack of its own. */
.globl _sl_swap_context
_sl_swap_context:
    mov x9, sp
    str x9, [x0]
    stp x19, x20, [x0, #8]
    stp x21, x22, [x0, #24]
    stp x23, x24, [x0, #40]
    stp x25, x26, [x0, #56]
    stp x27, x28, [x0, #72]
    stp x29, x30, [x0, #88]
    stp d8, d9, [x0, #104]
    stp d10, d11, [x0, #120]
    stp d12, d13, [x0, #136]
    stp d14, d15, [x0, #152]
    mrs x9, fpcr
    mrs x10, fpsr
    stp x9, x10, [x0, #SL_CONTEXT_FPCR]
    ldp x19, x20, [x1, #8]
    ldp x21, x22, [x1, #24]
    ldp x23, x24, [x1, #40]
    ldp x25, x26, [x1, #56]
    ldp x27, x28, [x1, #72]
    ldp x29, x30, [x1, #88]
    ldp d8, d9, [x1, #104]
    ldp d10, d11, [x1, #120]
    ldp d12, d13, [x1, #136]
    ldp d14, d15, [x1, #152]
    ldp x9, x10, [x1, #SL_CONTEXT_FPCR]
    msr fpcr, x9
    msr fpsr, x10
    ldr x9, [x1]
    mov sp, x9
    ret

.globl _sl_stack_start
_sl_stack_start:
    .cfi_startproc
    .cfi_undefined x30
    ldr x16, [x19, #SL_TASK_ENTRY]
    ldp x0, x1, [x19, #SL_TASK_OUT]
    ldr x2, [x19, #SL_TASK_ARGS]
    blr x16
    mov w9, #1
    strb w9, [x19, #SL_TASK_FINISHED]
    mov x0, x19
    b _sl_stack_suspend
    .cfi_endproc

.globl _sl_stack_suspend
_sl_stack_suspend:
    cbz x0, Lbad_park
    ldr x1, [x0, #SL_TASK_WORKER]
    cbz x1, Lbad_park
    ldr x9, [x1, #SL_WORKER_RUNNING]
    cmp x9, x0
    b.ne Lbad_park
    ldr x9, [x0, #SL_TASK_CURRENT]
    ldr x10, [x9, #SL_SEGMENT_CAPACITY]
    add x9, x9, #SL_SEGMENT_DATA
    sub x9, sp, x9
    cmp x9, x10
    b.ls _sl_swap_context
Lbad_park:
    adrp x16, _sl_invalid_suspend@PAGE
    add x16, x16, _sl_invalid_suspend@PAGEOFF
    mov x17, #-1
    b _sl_stack_gate

/* The poll has no arguments. A call from outside a task stack returns
   immediately through the ordinary gate's direct path. */
.globl _sl_poll
_sl_poll:
    adr x16, Lpoll_done
    mov x17, #-2
    b _sl_stack_gate
Lpoll_done:
    ret

/* Compiler entry veneers branch here with the real code address in x16.
   x17 is the frame size, -1 for a native-stack call or -2 for a poll.
   The compiler checks that arguments fit the Darwin argument registers. */
.globl _sl_stack_gate
_sl_stack_gate:
    .cfi_startproc
    mrs x11, TPIDRRO_EL0
    and x11, x11, #-8
    lsr x12, x11, #12
    eor x12, x12, x11, lsr #20
    and x12, x12, #SL_THREAD_BUCKET_MASK
    adrp x13, _sl_stack_threads@PAGE
    add x13, x13, _sl_stack_threads@PAGEOFF
    add x13, x13, x12, lsl #3
    ldar x13, [x13]
Llookup:
    cbz x13, Ldirect
    ldar x12, [x13]
    cmp x12, x11
    b.eq Lregistered
    ldr x13, [x13, #16]
    b Llookup
Lregistered:
    ldr x9, [x13, #8]
    ldr x10, [x9, #SL_WORKER_RUNNING]
    cbz x10, Ldirect
    ldr x11, [x10, #SL_TASK_CURRENT]
    ldr x13, [x11, #SL_SEGMENT_CAPACITY]
    add x11, x11, #SL_SEGMENT_DATA
    sub x12, sp, x11
    cmp x12, x13
    b.hi Ldirect
    cmn x17, #2
    b.hs Lspecial
    subs x12, x12, #SL_STACK_RESERVE
    b.lo Lgrow
    cmp x12, x17
    b.lo Lgrow
Ldirect:
    br x16

/* The native allocator can clobber all argument and result registers.
   Save them below the scheduler SP, where libc has the full native stack. */
.macro save_arguments
    sub sp, sp, #208
    stp x0, x1, [sp]
    stp x2, x3, [sp, #16]
    stp x4, x5, [sp, #32]
    stp x6, x7, [sp, #48]
    stp x8, x16, [sp, #64]
    stp q0, q1, [sp, #80]
    stp q2, q3, [sp, #112]
    stp q4, q5, [sp, #144]
    stp q6, q7, [sp, #176]
.endm
.macro restore_arguments
    ldp x0, x1, [sp]
    ldp x2, x3, [sp, #16]
    ldp x4, x5, [sp, #32]
    ldp x6, x7, [sp, #48]
    ldp x8, x16, [sp, #64]
    ldp q0, q1, [sp, #80]
    ldp q2, q3, [sp, #112]
    ldp q4, q5, [sp, #144]
    ldp q6, q7, [sp, #176]
    add sp, sp, #208
.endm

/* The CFA stays on the caller's stack while the target runs on another stack. */
.macro switch_to_worker
    stp x29, x30, [sp, #-32]!
    .cfi_def_cfa sp, 32
    .cfi_offset x29, -32
    .cfi_offset x30, -24
    mov x29, sp
    stp x19, x20, [sp, #16]
    .cfi_offset x19, -16
    .cfi_offset x20, -8
    mov x19, sp
    .cfi_def_cfa x19, 32
    mov x20, x10
    ldr x11, [x9, #SL_CONTEXT_SP]
    mov sp, x11
.endm

.macro switch_to_task
    mov sp, x19
    .cfi_def_cfa sp, 32
    ldp x19, x20, [sp, #16]
    .cfi_restore x19
    .cfi_restore x20
    ldp x29, x30, [sp], #32
    .cfi_def_cfa sp, 0
    .cfi_restore x29
    .cfi_restore x30
.endm

Lspecial:
    b.ne Lborrow
    ldr w11, [x10, #SL_TASK_BUDGET]
    cbz w11, Lpoll_done
    subs w11, w11, #1
    str w11, [x10, #SL_TASK_BUDGET]
    b.ne Lpoll_done

    .cfi_remember_state
    ldr x16, [x9, #SL_WORKER_POLL]
    switch_to_worker
    blr x16
    switch_to_task
    cbz x0, Lpoll_done
    b _sl_stack_suspend
    .cfi_restore_state

Lborrow:
    .cfi_remember_state
    ldr x11, [x10, #SL_TASK_WORKER_CALLS]
    add x11, x11, #1
    str x11, [x10, #SL_TASK_WORKER_CALLS]
    switch_to_worker
    blr x16
    b Lreturn

Lgrow:
    .cfi_restore_state
    switch_to_worker
    save_arguments
    mov x0, x20
    mov x1, x17
    bl _sl_stack_grow
    mov x11, x0
    restore_arguments
    mov sp, x11
    ldr x12, [x19, #8]
    stp x29, x12, [sp, #-16]!
    mov x29, sp
    blr x16
    mov x29, x19
    ldr x9, [x20, #SL_TASK_WORKER]
    ldr x11, [x9, #SL_CONTEXT_SP]
    mov sp, x11
    save_arguments
    mov x0, x20
    bl _sl_stack_shrink
    restore_arguments
Lreturn:
    switch_to_task
    ret
    .cfi_endproc

.globl _sl_call_on_stacklet
_sl_call_on_stacklet:
    br x3

.globl _sl_on_worker_stack
_sl_on_worker_stack:
    mov x16, x3
    mov x17, #-1
    b _sl_stack_gate
