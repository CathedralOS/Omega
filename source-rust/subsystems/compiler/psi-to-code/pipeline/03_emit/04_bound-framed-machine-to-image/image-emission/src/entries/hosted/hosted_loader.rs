// Verifies the emitted ABI frame, relative body call, and exit sequence of a hosted loader
// entry shim across all six hosted targets (Linux, macOS, and Windows on x86-64 and AArch64).
use target::NativeTarget;

// xor edi, edi; mov eax, __NR_exit_group; syscall; ud2
pub(crate) const LINUX_X64_EXIT_ZERO: &[u8] =
    &[0x31, 0xff, 0xb8, 231, 0, 0, 0, 0x0f, 5, 0x0f, 0x0b];

pub(crate) fn matches_entry(
    target: NativeTarget,
    start: usize,
    entry: usize,
    bytes: &[u8],
) -> bool {
    if target.architecture == target::Architecture::Aarch64 {
        let (prefix, suffix): (&[u32], &[u32]) = if target == NativeTarget::windows_arm64() {
            (&[0xa9bf_7bfd, 0x9100_03fd], &[0x5280_0000, 0x9400_0000])
        } else if target == NativeTarget::macos_arm64() {
            (
                &[0xa9bf_7bfd, 0x9100_03fd],
                &[0xa8c1_7bfd, 0x5280_0000, 0xd65f_03c0],
            )
        } else if target == NativeTarget::linux_arm64() {
            (&[], &[0xd280_0000, 0xd280_0bc8, 0xd400_0001, 0xd420_0000])
        } else {
            return false;
        };
        if !start.is_multiple_of(4) || bytes.len() != 4 * (prefix.len() + suffix.len() + 1) {
            return false;
        }
        let (opening, remaining) = bytes.split_at(4 * prefix.len());
        let (branch, closing) = remaining.split_at(4);
        let word = u32::from_le_bytes(branch.try_into().expect("four-byte AArch64 branch"));
        let words_match = |actual: &[u8], expected: &[u32]| {
            let (words, remainder) = actual.as_chunks::<4>();
            remainder.is_empty()
                && words
                    .iter()
                    .copied()
                    .eq(expected.iter().map(|word| word.to_le_bytes()))
        };
        // AArch64 `BL` (opcode `0b100101` in bits 31..26) is PC-relative to the branch
        // instruction itself (`start + opening.len()`); sign-extend imm26 before scaling by 4.
        let displacement = i64::from(((word << 6) as i32) >> 6) * 4;
        return word >> 26 == 0b100101
            && isize::try_from(displacement).ok().is_some_and(|delta| {
                start
                    .checked_add(opening.len())
                    .and_then(|pc| pc.checked_add_signed(delta))
                    == Some(entry)
            })
            && words_match(opening, prefix)
            && words_match(closing, suffix);
    }

    let (prefix, suffix): (&[u8], &[u8]) = if target == NativeTarget::linux_x64() {
        (&[], LINUX_X64_EXIT_ZERO)
    } else if target == NativeTarget::windows_x64() {
        (&[0x48, 0x83, 0xec, 40], &[0x31, 0xc9, 0xe8, 0, 0, 0, 0])
    } else if target == NativeTarget::macos_x64() {
        (
            &[0x48, 0x83, 0xec, 8],
            &[0x48, 0x83, 0xc4, 8, 0x31, 0xc0, 0xc3],
        )
    } else {
        return false;
    };
    let Some(call) = bytes
        .strip_prefix(prefix)
        .and_then(|rest| rest.strip_suffix(suffix))
    else {
        return false;
    };
    // x86-64 `CALL rel32` (`0xe8`) is PC-relative to the next instruction, 5 bytes after `0xe8`.
    let &[0xe8, a, b, c, d] = call else {
        return false;
    };
    let displacement = i32::from_le_bytes([a, b, c, d]);
    isize::try_from(displacement).ok().is_some_and(|delta| {
        start
            .checked_add(prefix.len() + 5)
            .and_then(|pc| pc.checked_add_signed(delta))
            == Some(entry)
    })
}
