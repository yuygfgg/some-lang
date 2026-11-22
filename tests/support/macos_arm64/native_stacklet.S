/* macOS arm64 Mach-O. Check Apple's nonvolatile registers across a park. */
#include "stack_runtime.h"
.text
.p2align 2
.macro gate name, target, frame
.globl \name
\name:
    adrp x16, \target@PAGE
    add x16, x16, \target@PAGEOFF
    mov x17, #\frame
    b _sl_stack_gate
.endm
gate _walk, _walk_impl, WALK_BYTES
gate _large, _large_impl, LARGE_BYTES
gate _bad_park, _bad_park_impl, BAD_PARK_BYTES
gate _mixed, _mixed_impl, MIXED_BYTES
gate _indirect, _indirect_impl, INDIRECT_BYTES
gate _check_registers, Lregisters, 192

/* Give both tasks distinct values in every preserved register. The correct
   LR is exercised by returning across the switch and all segment gates. */
.macro set_int reg, delta
    add \reg, x9, #\delta
.endm
.macro set_fp reg, delta
    add x10, x9, #\delta
    fmov \reg, x10
.endm
.macro check_int reg, delta
    add x10, x9, #\delta
    cmp \reg, x10
    b.ne Lwrong
.endm
.macro check_fp reg, delta
    fmov x11, \reg
    check_int x11, \delta
.endm

Lregisters:
    sub sp, sp, #192
    stp x19, x20, [sp]
    stp x21, x22, [sp, #16]
    stp x23, x24, [sp, #32]
    stp x25, x26, [sp, #48]
    stp x27, x28, [sp, #64]
    stp d8, d9, [sp, #80]
    stp d10, d11, [sp, #96]
    stp d12, d13, [sp, #112]
    stp d14, d15, [sp, #128]
    stp x29, x30, [sp, #160]
    add x29, sp, #160
    str x0, [sp, #176]
    mov x9, x0
    set_int x19, 19
    set_int x20, 20
    set_int x21, 21
    set_int x22, 22
    set_int x23, 23
    set_int x24, 24
    set_int x25, 25
    set_int x26, 26
    set_int x27, 27
    set_int x28, 28
    set_fp d8, 8
    set_fp d9, 9
    set_fp d10, 10
    set_fp d11, 11
    set_fp d12, 12
    set_fp d13, 13
    set_fp d14, 14
    set_fp d15, 15
    bl _sl_stack_suspend
    mov x10, sp
    tst x10, #15
    b.ne Lwrong
    add x10, x10, #160
    cmp x29, x10
    b.ne Lwrong
    ldr x9, [sp, #176]
    check_int x19, 19
    check_int x20, 20
    check_int x21, 21
    check_int x22, 22
    check_int x23, 23
    check_int x24, 24
    check_int x25, 25
    check_int x26, 26
    check_int x27, 27
    check_int x28, 28
    check_fp d8, 8
    check_fp d9, 9
    check_fp d10, 10
    check_fp d11, 11
    check_fp d12, 12
    check_fp d13, 13
    check_fp d14, 14
    check_fp d15, 15
    ldp x19, x20, [sp]
    ldp x21, x22, [sp, #16]
    ldp x23, x24, [sp, #32]
    ldp x25, x26, [sp, #48]
    ldp x27, x28, [sp, #64]
    ldp d8, d9, [sp, #80]
    ldp d10, d11, [sp, #96]
    ldp d12, d13, [sp, #112]
    ldp d14, d15, [sp, #128]
    ldp x29, x30, [sp, #160]
    add sp, sp, #192
    ret
Lwrong:
    brk #1
