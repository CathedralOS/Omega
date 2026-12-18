// invoke(entry, arguments, saved, observed) installs a caller-owned register
// pattern independent of the arguments, then snapshots it before restoring C.
#if defined(__APPLE__)
#define SYMBOL(name) _##name
#else
#define SYMBOL(name) name
#endif
.text
.globl SYMBOL(invoke)
SYMBOL(invoke):
#if defined(__x86_64__)
    push %rbx
    push %r12
    push %r13
    push %r14
    push %r15
    sub $64, %rsp
    mov %rcx, 48(%rsp)
    mov %rdi, %r11
    mov 0(%rdx), %rbx
    mov 8(%rdx), %r12
    mov 16(%rdx), %r13
    mov 24(%rdx), %r14
    mov 32(%rdx), %r15
    mov 0(%rsi), %rdi
    mov 16(%rsi), %rdx
    mov 24(%rsi), %rcx
    mov 32(%rsi), %r8
    mov 40(%rsi), %r9
    movdqu 48(%rsi), %xmm0
    movdqu 64(%rsi), %xmm1
    movdqu 80(%rsi), %xmm2
    movdqa %xmm0, 0(%rsp)
    movdqa %xmm1, 16(%rsp)
    movdqa %xmm2, 32(%rsp)
    mov 8(%rsi), %rsi
    call *%r11
    mov 48(%rsp), %rcx
    mov %rbx, 0(%rcx)
    mov %r12, 8(%rcx)
    mov %r13, 16(%rcx)
    mov %r14, 24(%rcx)
    mov %r15, 32(%rcx)
    add $64, %rsp
    pop %r15
    pop %r14
    pop %r13
    pop %r12
    pop %rbx
    ret
#else
    stp x29, x30, [sp, #-112]!
    stp x19, x20, [sp, #16]
    stp x21, x22, [sp, #32]
    stp x23, x24, [sp, #48]
    stp x25, x26, [sp, #64]
    stp x27, x28, [sp, #80]
    str x3, [sp, #96]
    ldp x19, x20, [x2]
    ldp x21, x22, [x2, #16]
    ldp x23, x24, [x2, #32]
    ldp x25, x26, [x2, #48]
    ldp x27, x28, [x2, #64]
    mov x16, x0
    mov x17, x1
    ldp x0, x1, [x17]
    ldp x2, x3, [x17, #16]
    ldp x4, x5, [x17, #32]
    ldp x6, x7, [x17, #48]
    ldp x8, x9, [x17, #64]
    ldp x10, x11, [x17, #80]
    sub sp, sp, #32
    stp x8, x9, [sp]
    stp x10, x11, [sp, #16]
    blr x16
    add sp, sp, #32
    ldr x3, [sp, #96]
    stp x19, x20, [x3]
    stp x21, x22, [x3, #16]
    stp x23, x24, [x3, #32]
    stp x25, x26, [x3, #48]
    stp x27, x28, [x3, #64]
    ldp x19, x20, [sp, #16]
    ldp x21, x22, [sp, #32]
    ldp x23, x24, [sp, #48]
    ldp x25, x26, [sp, #64]
    ldp x27, x28, [sp, #80]
    ldp x29, x30, [sp], #112
    ret
#endif
#ifndef __APPLE__
.section .note.GNU-stack,"",@progbits
#endif
