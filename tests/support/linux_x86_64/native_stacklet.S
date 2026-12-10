#include "stack_runtime.h"
.text
.macro gate name, target, frame
.globl \name
\name:
    leaq \target(%rip), %r11
    movq $\frame, %r10
    jmp sl_stack_gate
.endm
gate walk, walk_impl, WALK_BYTES
gate large, large_impl, LARGE_BYTES
gate bad_park, bad_park_impl, BAD_PARK_BYTES
gate mixed, mixed_impl, MIXED_BYTES
gate indirect, indirect_impl, INDIRECT_BYTES
gate check_registers, Lregisters, 72
gate word_pair, Lword_pair, 32768

/* Exercise a leaf's red zone and both INTEGER returns on a new segment. */
Lword_pair:
    leaq 8(%rsp), %rax
    testb $15, %al
    jne Lwrong
    subq $32768, %rsp
    movq %rdi, -128(%rsp)
    movq -128(%rsp), %rax
    movq %rsi, %rdx
    addq $32768, %rsp
    ret

/* Give every nonvolatile register a task-specific value. */
Lregisters:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, (%rsp)
    leaq 1(%rdi), %rbx
    leaq 2(%rdi), %rbp
    leaq 3(%rdi), %r12
    leaq 4(%rdi), %r13
    leaq 5(%rdi), %r14
    leaq 6(%rdi), %r15
    call sl_stack_suspend
    testq $15, %rsp
    jne Lwrong
    movq (%rsp), %rax
.macro verify reg
    incq %rax
    cmpq %rax, \reg
    jne Lwrong
.endm
    verify %rbx
    verify %rbp
    verify %r12
    verify %r13
    verify %r14
    verify %r15
    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
Lwrong:
    ud2

.section .note.GNU-stack,"",@progbits
