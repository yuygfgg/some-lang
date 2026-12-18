/* Linux x86-64 ELF. All calls made here use a 16-byte aligned outgoing SP. */
#include "stack_runtime.h"
.text
.p2align 4

/* Save the post-return SP and PC separately. The scheduler can lend its
   stack below this SP while its continuation lives in the worker context. */
.globl sl_swap_context
.type sl_swap_context, @function
sl_swap_context:
    leaq 8(%rsp), %rax
    movq %rax, SL_CONTEXT_SP(%rdi)
    movq (%rsp), %rax
    movq %rax, SL_CONTEXT_RIP(%rdi)
    movq %rbx, SL_CONTEXT_RBX(%rdi)
    movq %rbp, SL_CONTEXT_RBP(%rdi)
    movq %r12, SL_CONTEXT_R12(%rdi)
    movq %r13, SL_CONTEXT_R13(%rdi)
    movq %r14, SL_CONTEXT_R14(%rdi)
    movq %r15, SL_CONTEXT_R15(%rdi)
    stmxcsr SL_CONTEXT_MXCSR(%rdi)
    fnstcw SL_CONTEXT_X87CW(%rdi)
    movq SL_CONTEXT_RBX(%rsi), %rbx
    movq SL_CONTEXT_RBP(%rsi), %rbp
    movq SL_CONTEXT_R12(%rsi), %r12
    movq SL_CONTEXT_R13(%rsi), %r13
    movq SL_CONTEXT_R14(%rsi), %r14
    movq SL_CONTEXT_R15(%rsi), %r15
    ldmxcsr SL_CONTEXT_MXCSR(%rsi)
    fldcw SL_CONTEXT_X87CW(%rsi)
    movq SL_CONTEXT_SP(%rsi), %rsp
    jmp *SL_CONTEXT_RIP(%rsi)
.size sl_swap_context, .-sl_swap_context

.globl sl_stack_start
.type sl_stack_start, @function
sl_stack_start:
    .cfi_startproc
    .cfi_undefined %rip
    movq SL_TASK_OUT(%r12), %rdi
    movq SL_TASK_ENV(%r12), %rsi
    movq SL_TASK_ARGS(%r12), %rdx
    call *SL_TASK_ENTRY(%r12)
    movb $1, SL_TASK_FINISHED(%r12)
    movq %r12, %rdi
    call sl_stack_suspend
    ud2
    .cfi_endproc
.size sl_stack_start, .-sl_stack_start

.globl sl_stack_suspend
.type sl_stack_suspend, @function
sl_stack_suspend:
    testq %rdi, %rdi
    jz Lbad_park
    movq SL_TASK_WORKER(%rdi), %rsi
    testq %rsi, %rsi
    jz Lbad_park
    cmpq %rdi, SL_WORKER_RUNNING(%rsi)
    jne Lbad_park
    movq SL_TASK_CURRENT(%rdi), %rax
    leaq SL_SEGMENT_DATA(%rax), %rcx
    movq %rsp, %rdx
    subq %rcx, %rdx
    cmpq SL_SEGMENT_CAPACITY(%rax), %rdx
    jbe sl_swap_context
Lbad_park:
    leaq sl_invalid_suspend(%rip), %r11
    movq $-1, %r10
    jmp sl_stack_gate
.size sl_stack_suspend, .-sl_stack_suspend

/* Outside a task stack, the direct gate path returns immediately. */
.globl sl_poll
.type sl_poll, @function
sl_poll:
    leaq Lpoll_done(%rip), %r11
    movq $-2, %r10
    jmp sl_stack_gate
Lpoll_done:
    ret
.size sl_poll, .-sl_poll

/* r11 holds the target, r10 the frame size, -1 for a worker call or -2 for a poll.
   xmm8..10 are volatile and carry no baseline SysV ABI arguments.
   Keep the argument registers, including the variadic vector count in al,
   intact. No stack space is consumed during lookup and the capacity check. */
.globl sl_stack_gate
.type sl_stack_gate, @function
sl_stack_gate:
    .cfi_startproc
    movq %rax, %xmm8
    movq %r10, %xmm9
    movq %fs:0, %rax              /* Linux x86-64 thread pointer */
    movq %rax, %r10
    shrq $12, %rax
    shrq $20, %r10
    xorq %rax, %r10
    andq $SL_THREAD_BUCKET_MASK, %r10
    movq sl_stack_threads@GOTPCREL(%rip), %rax
    movq (%rax,%r10,8), %r10
    movq %fs:0, %rax
Llookup:
    testq %r10, %r10
    jz Ldirect
    cmpq %rax, (%r10)
    je Lregistered
    movq 16(%r10), %r10
    jmp Llookup
Lregistered:
    movq 8(%r10), %rax
    movq SL_WORKER_RUNNING(%rax), %r10
    testq %r10, %r10
    jz Ldirect
    movq %r10, %xmm10
    movq SL_TASK_CURRENT(%r10), %r10
    movq %rsp, %rax
    subq %r10, %rax
    subq $SL_SEGMENT_DATA, %rax
    cmpq SL_SEGMENT_CAPACITY(%r10), %rax
    ja Ldirect
    movq %xmm9, %r10
    cmpq $-2, %r10
    jae Lspecial
    subq $SL_STACK_RESERVE, %rax
    jb Lgrow
    cmpq %r10, %rax
    jb Lgrow
Ldirect:
    movq %xmm8, %rax
    jmp *%r11

/* The CFA stays on the caller's stack while the target runs on another stack. */
.macro switch_to_worker
    pushq %rbp
    .cfi_def_cfa_offset 16
    .cfi_offset %rbp, -16
    movq %rsp, %rbp
    pushq %r12
    .cfi_def_cfa_offset 24
    .cfi_offset %r12, -24
    pushq %r13
    .cfi_def_cfa_offset 32
    .cfi_offset %r13, -32
    movq %rsp, %r12
    .cfi_def_cfa %r12, 32
    movq %xmm10, %r13
    movq SL_TASK_WORKER(%r13), %rax
    movq SL_CONTEXT_SP(%rax), %rsp
.endm

.macro switch_to_task
    movq %r12, %rsp
    .cfi_def_cfa %rsp, 32
    popq %r13
    .cfi_def_cfa_offset 24
    .cfi_restore %r13
    popq %r12
    .cfi_def_cfa_offset 16
    .cfi_restore %r12
    popq %rbp
    .cfi_def_cfa_offset 8
    .cfi_restore %rbp
.endm

Lspecial:
    jne Lborrow
    movq %xmm10, %r10
    cmpl $0, SL_TASK_BUDGET(%r10)
    je Lpoll_done
    decl SL_TASK_BUDGET(%r10)
    jnz Lpoll_done

    .cfi_remember_state
    switch_to_worker
    movq SL_TASK_WORKER(%r13), %rax
    call *SL_WORKER_POLL(%rax)
    switch_to_task
    testq %rax, %rax
    jz Lpoll_done
    movq %rax, %rdi
    jmp sl_stack_suspend
    .cfi_restore_state

Lborrow:
    .cfi_remember_state
    switch_to_worker
    incq SL_TASK_WORKER_CALLS(%r13)
    movq %xmm8, %rax
    call *%r11
    jmp Lreturn

Lgrow:
    .cfi_restore_state
    switch_to_worker
    /* The allocator may clobber every incoming argument. Save them on
       the worker's stack, then call the target on the new segment. */
    subq $192, %rsp
    movq %rdi, 0(%rsp)
    movq %rsi, 8(%rsp)
    movq %rdx, 16(%rsp)
    movq %rcx, 24(%rsp)
    movq %r8, 32(%rsp)
    movq %r9, 40(%rsp)
    movq %r11, 48(%rsp)
    movq %xmm8, 56(%rsp)
    movaps %xmm0, 64(%rsp)
    movaps %xmm1, 80(%rsp)
    movaps %xmm2, 96(%rsp)
    movaps %xmm3, 112(%rsp)
    movaps %xmm4, 128(%rsp)
    movaps %xmm5, 144(%rsp)
    movaps %xmm6, 160(%rsp)
    movaps %xmm7, 176(%rsp)
    movq %r13, %rdi
    movq %r10, %rsi
    call sl_stack_grow
    movq %rax, %r10
    movq 0(%rsp), %rdi
    movq 8(%rsp), %rsi
    movq 16(%rsp), %rdx
    movq 24(%rsp), %rcx
    movq 32(%rsp), %r8
    movq 40(%rsp), %r9
    movq 48(%rsp), %r11
    movq 56(%rsp), %rax
    movaps 64(%rsp), %xmm0
    movaps 80(%rsp), %xmm1
    movaps 96(%rsp), %xmm2
    movaps 112(%rsp), %xmm3
    movaps 128(%rsp), %xmm4
    movaps 144(%rsp), %xmm5
    movaps 160(%rsp), %xmm6
    movaps 176(%rsp), %xmm7
    movq %r10, %rsp
    call *%r11

    /* Both INTEGER and SSE return registers can carry part of a result. */
    movq SL_TASK_WORKER(%r13), %r10
    movq SL_CONTEXT_SP(%r10), %rsp
    pushq %rax
    pushq %rdx
    subq $32, %rsp
    movaps %xmm0, (%rsp)
    movaps %xmm1, 16(%rsp)
    movq %r13, %rdi
    call sl_stack_shrink
    movaps (%rsp), %xmm0
    movaps 16(%rsp), %xmm1
    addq $32, %rsp
    popq %rdx
    popq %rax
Lreturn:
    switch_to_task
    ret
    .cfi_endproc
.size sl_stack_gate, .-sl_stack_gate

.globl sl_call_on_stacklet
.type sl_call_on_stacklet, @function
sl_call_on_stacklet:
    jmp *%rcx
.size sl_call_on_stacklet, .-sl_call_on_stacklet

.globl sl_on_worker_stack
.type sl_on_worker_stack, @function
sl_on_worker_stack:
    movq %rcx, %r11
    movq $-1, %r10
    jmp sl_stack_gate
.size sl_on_worker_stack, .-sl_on_worker_stack

.section .note.GNU-stack,"",@progbits
