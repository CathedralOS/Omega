// Linux ELF process entry only. Preserve the argument view on the initial
// stack, map anonymous RW pages, protect the lowest 64 KiB, then install the
// aligned high end as SP. Both failures exit_group(127) before calling Omega.
// The mapping and initial argv remain live until process exit.
use machine_code::hosted_entry::LinuxStack;
use target::NativeTarget;

pub(super) fn encode(
    target: NativeTarget,
    mapping_bytes: u64,
    bytes: &mut Vec<u8>,
) -> Result<(), &'static str> {
    if mapping_bytes <= LinuxStack::GUARD || !mapping_bytes.is_multiple_of(LinuxStack::GUARD) {
        return Err("invalid Linux process stack extent");
    }
    if target == NativeTarget::linux_x64() {
        x86_64(mapping_bytes, bytes);
    } else if target == NativeTarget::linux_arm64() {
        aarch64(mapping_bytes, bytes);
    } else {
        return Err("stack mapping requires Linux process entry");
    }
    Ok(())
}

#[rustfmt::skip]
fn x86_64(mapping_bytes: u64, bytes: &mut Vec<u8>) {
    bytes.extend_from_slice(&[0x57, 0x56, 0x31, 0xff, 0x48, 0xbe]); // push rdi, push rsi, xor edi,edi, movabs rsi
    bytes.extend_from_slice(&mapping_bytes.to_le_bytes());
    bytes.extend_from_slice(&[
        0xba, 3, 0, 0, 0,                   // mov edx, PROT_READ|PROT_WRITE
        0x41, 0xba, 34, 0, 0, 0,             // mov r10d, MAP_PRIVATE|MAP_ANONYMOUS
        0x49, 0xc7, 0xc0, 255, 255, 255, 255, // mov r8, -1
        0x45, 0x31, 0xc9,                    // xor r9d, r9d
        0xb8, 9, 0, 0, 0, 0x0f, 5,          // mmap
        0x48, 0x3d, 1, 0xf0, 255, 255, 0x73, 33, // cmp rax, -4095 / jae failed
        0x4c, 0x8d, 0x14, 0x30,              // lea r10, [rax+rsi]
        0x48, 0x89, 0xc7,                    // mov rdi, rax
        0xbe, 0, 0, 1, 0, 0x31, 0xd2,        // mov esi, 65536 / xor edx,edx
        0xb8, 10, 0, 0, 0, 0x0f, 5,          // mprotect
        0x48, 0x85, 0xc0, 0x75, 7,           // test rax,rax / jne failed
        0x5e, 0x5f, 0x4c, 0x89, 0xd4,        // pop rsi / pop rdi / mov rsp,r10
        0xeb, 14,                            // jmp ready
        0xbf, 127, 0, 0, 0, 0xb8, 231, 0, 0, 0, 0x0f, 5, 0x0f, 0x0b,
    ]);
}

#[rustfmt::skip]
fn aarch64(mapping_bytes: u64, bytes: &mut Vec<u8>) {
    let half = |shift: u32| ((mapping_bytes >> shift) as u32 & 0xffff) << 5;
    super::words(bytes, &[
        0xa9bf_07e0, // stp x0,x1,[sp,#-16]!
        0xd280_0000, // mov x0,0
        0xd2a0_0001 | half(16), 0xf2c0_0001 | half(32), 0xf2e0_0001 | half(48), // x1 = mapping_bytes
        0xd280_0062, 0xd280_0443, 0x9280_0004, 0xd280_0005, // RW, private anonymous, -1, 0
        0xd280_1bc8, 0xd400_0001, // mmap
        0xb13f_fc1f, 0x5400_0142, // cmn x0,4095 / b.hs failed
        0x8b01_0009, // add x9,x0,x1
        0xd2a0_0021, 0xd280_0002, // mov x1,65536 / mov x2,0
        0xd280_1c48, 0xd400_0001, // mprotect
        0xb500_0080, // cbnz x0,failed
        0xa8c1_07e0, 0x9100_013f, // ldp x0,x1,[sp],16 / mov sp,x9
        0x1400_0005, // b ready
        0xd280_0fe0, 0xd280_0bc8, 0xd400_0001, 0xd420_0000, // failed
    ]);
}
