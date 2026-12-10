use super::*;

fn encode_bytes([dst, count, cursor]: [u8; 3]) -> [u8; 54] {
    let sib = ((cursor & 7) << 3) | (dst & 7);
    let cmp_cc = [rex64(count, 0, cursor), 0x39, modrm(3, count, cursor)];
    // 8-byte scalar word loop followed by 1-byte tail.
    // Preserves dst and count; clobbers only condition_flags (no XMM/VEX).
    [
        // mov cursor32, 8 (6B, offsets 0..6)
        rex(false, 0, 0, cursor),
        0xb8 | (cursor & 7),
        8,
        0,
        0,
        0,
        // cmp cursor, count (3B, offsets 6..9)
        cmp_cc[0],
        cmp_cc[1],
        cmp_cc[2],
        // ja word_done (+20 -> 31) (2B, offsets 9..11)
        0x77,
        20,
        // word_loop (11): mov QWORD PTR [dst + cursor - 8], 0 (9B, offsets 11..20)
        rex64(0, cursor, dst),
        0xc7,
        modrm(1, 0, 4),
        sib,
        (-8i8) as u8,
        0,
        0,
        0,
        0,
        // add cursor, 8 (4B, offsets 20..24)
        rex64(0, 0, cursor),
        0x83,
        modrm(3, 0, cursor),
        8,
        // jc word_done (+5 -> 31) (2B, offsets 24..26)
        0x72,
        5,
        // cmp cursor, count (3B, offsets 26..29)
        cmp_cc[0],
        cmp_cc[1],
        cmp_cc[2],
        // jbe word_loop (-20 -> 11) (2B, offsets 29..31)
        0x76,
        (-20i8) as u8,
        // word_done (31): sub cursor, 8 (4B, offsets 31..35)
        rex64(0, 0, cursor),
        0x83,
        modrm(3, 5, cursor),
        8,
        // cmp cursor, count (3B, offsets 35..38)
        cmp_cc[0],
        cmp_cc[1],
        cmp_cc[2],
        // jae done (+14 -> 54) (2B, offsets 38..40)
        0x73,
        14,
        // byte_loop (40): mov BYTE PTR [dst + cursor + 0], 0 (6B, offsets 40..46)
        rex(false, 0, cursor, dst),
        0xc6,
        modrm(1, 0, 4),
        sib,
        0,
        0,
        // inc cursor (3B, offsets 46..49)
        rex64(0, 0, cursor),
        0xff,
        modrm(3, 0, cursor),
        // cmp cursor, count (3B, offsets 49..52)
        cmp_cc[0],
        cmp_cc[1],
        cmp_cc[2],
        // jb byte_loop (-14 -> 40) (2B, offsets 52..54)
        0x72,
        (-14i8) as u8,
    ]
}

fn finish(
    physical: &ValidatedPhysicalRegisterModel,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    canonical_effects_encoding(
        physical,
        operands,
        bytes,
        2,
        MemEff::ZeroBytesV1 {
            destination_pointer_operand: 0,
            count_operand: 1,
        },
    )
}

pub(in super::super) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let regs = byte_loop_registers::<3>(physical, alternative, Family::ZeroBytes, operands, 2)?;
    finish(physical, operands, &encode_bytes(regs))
}

pub(in super::super) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let regs = byte_loop_registers::<3>(physical, alternative, Family::ZeroBytes, operands, 2)?;
    check_canonical(&encode_bytes(regs), bytes)?;
    finish(physical, operands, bytes)
}
