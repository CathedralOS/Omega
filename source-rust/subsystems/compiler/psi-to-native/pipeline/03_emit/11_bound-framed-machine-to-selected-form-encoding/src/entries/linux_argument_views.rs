//! Linux kernel stack to a borrowed slice of byte slices. The loader guarantees
//! each of the argc slots names a NUL-terminated string. Leave the string bytes
//! in place and keep the anonymous descriptor mapping live until process exit.
//! An empty argument has length zero. A zero-argument vector needs no allocation.

#[rustfmt::skip]
pub(super) const X86_64: &[u8] = &[
    0x48, 0x8b, 0x34, 0x24,                      // mov rsi, [rsp]  (kernel argc)
    0x48, 0x8d, 0x7c, 0x24, 0x08,                // lea rdi, [rsp+8]  (unused non-null backing if argc is zero)
    0x48, 0x85, 0xf6,                            // test rsi, rsi
    0x74, 0x6d,                                  // jz .Lready
    0x48, 0x89, 0xf0,                            // mov rax, rsi
    0x48, 0xc1, 0xe8, 0x3c,                      // shr rax, 60  (descriptor size is 16 bytes)
    0x75, 0x62,                                  // jnz .Lbad
    0x48, 0xc1, 0xe6, 0x04,                      // shl rsi, 4
    0x31, 0xff,                                  // xor edi, edi  (mmap(addr=NULL, length, PROT_READ|PROT_WRITE,)
    0xba, 0x03, 0x00, 0x00, 0x00,                // mov edx, 3
    0x41, 0xba, 0x22, 0x00, 0x00, 0x00,          // mov r10d, 34  (MAP_PRIVATE|MAP_ANONYMOUS, fd=-1, offset=0))
    0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff,    // mov r8, -1
    0x45, 0x31, 0xc9,                            // xor r9d, r9d
    0xb8, 0x09, 0x00, 0x00, 0x00,                // mov eax, 9
    0x0f, 0x05,                                  // syscall
    0x48, 0x3d, 0x01, 0xf0, 0xff, 0xff,          // cmp rax, -4095
    0x73, 0x38,                                  // jae .Lbad
    0x48, 0x89, 0xc7,                            // mov rdi, rax  (outgoing slice base)
    0x48, 0x8b, 0x34, 0x24,                      // mov rsi, [rsp]  (outgoing slice length)
    0x4c, 0x8d, 0x44, 0x24, 0x08,                // lea r8, [rsp+8]  (input pointer slots)
    0x49, 0x89, 0xf9,                            // mov r9, rdi  (next output descriptor)
    0x48, 0x89, 0xf1,                            // mov rcx, rsi  (remaining slots)
    // Lword:
    0x49, 0x8b, 0x10,                            // mov rdx, [r8]
    0x49, 0x89, 0x11,                            // mov [r9], rdx
    0x31, 0xc0,                                  // xor eax, eax
    // Lbyte:
    0x80, 0x3c, 0x02, 0x00,                      // cmp byte ptr [rdx+rax], 0
    0x74, 0x05,                                  // je .Llength
    0x48, 0xff, 0xc0,                            // inc rax
    0xeb, 0xf5,                                  // jmp .Lbyte
    // Llength:
    0x49, 0x89, 0x41, 0x08,                      // mov [r9+8], rax
    0x49, 0x83, 0xc0, 0x08,                      // add r8, 8
    0x49, 0x83, 0xc1, 0x10,                      // add r9, 16
    0x48, 0xff, 0xc9,                            // dec rcx
    0x75, 0xdc,                                  // jnz .Lword
    0xeb, 0x02,                                  // jmp .Lready
    // Lbad:
    0x0f, 0x0b,                                  // ud2
    // Lready:
    0x56,                                        // push rsi  (length)
    0x57,                                        // push rdi  (base; stack stays 16-byte aligned)
    0x48, 0x89, 0xe7,                            // mov rdi, rsp  (borrow the descriptor)
];

#[rustfmt::skip]
pub(super) const AARCH64: &[u32] = &[
    0xf940_03e1, // ldr x1, [sp]  (kernel argc)
    0x9100_23e0, // add x0, sp, 8  (unused non-null backing if argc is zero)
    0xb400_0381, // cbz x1, .Lready
    0xd37c_fc22, // lsr x2, x1, 60  (descriptor size is 16 bytes)
    0xb500_0322, // cbnz x2, .Lbad
    0xd37c_ec21, // lsl x1, x1, 4
    0xd280_0000, // mov x0, 0  (mmap(addr=NULL, length, PROT_READ|PROT_WRITE,)
    0xd280_0062, // mov x2, 3
    0xd280_0443, // mov x3, 34  (MAP_PRIVATE|MAP_ANONYMOUS, fd=-1, offset=0))
    0x9280_0004, // mov x4, -1
    0xd280_0005, // mov x5, 0
    0xd280_1bc8, // mov x8, 222
    0xd400_0001, // svc 0
    0xb13f_fc1f, // cmn x0, 4095
    0x5400_01e2, // b.cs .Lbad
    0xf940_03e1, // ldr x1, [sp]  (outgoing slice is (x0, x1))
    0x9100_23e2, // add x2, sp, 8  (input pointer slots)
    0xaa00_03e3, // mov x3, x0  (next output descriptor)
    0xaa01_03e4, // mov x4, x1  (remaining slots)
    // Lword:
    0xf840_8445, // ldr x5, [x2], 8
    0xd280_0006, // mov x6, 0
    // Lbyte:
    0x3866_68a7, // ldrb w7, [x5, x6]
    0x3400_0067, // cbz w7, .Llength
    0x9100_04c6, // add x6, x6, 1
    0x17ff_fffd, // b .Lbyte
    // Llength:
    0xa881_1865, // stp x5, x6, [x3], 16
    0xf100_0484, // subs x4, x4, 1
    0x54ff_ff01, // b.ne .Lword
    0x1400_0002, // b .Lready
    // Lbad:
    0xd420_0000, // brk 0
    // Lready:
    0xa9bf_07e0, // stp x0, x1, [sp, #-16]!  (base, length)
    0x9100_03e0, // mov x0, sp  (borrow the descriptor)
];
