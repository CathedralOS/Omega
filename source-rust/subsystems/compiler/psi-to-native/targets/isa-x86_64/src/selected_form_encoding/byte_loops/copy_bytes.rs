use super::*;

fn encode_bytes([src, dst, count, cursor, tmp]: [u8; 5]) -> [u8; 60] {
    let src_sib = ((cursor & 7) << 3) | (src & 7);
    let dst_sib = ((cursor & 7) << 3) | (dst & 7);
    let cmp_cc = [rex64(count, 0, cursor), 0x39, modrm(3, count, cursor)];
    // 8-byte QWORD loop followed by 1-byte tail; preserves src, dst, and count.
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
        // ja word_done (+21 -> 32) (2B, offsets 9..11)
        0x77,
        21,
        // word_loop (11): mov tmp, QWORD PTR [src + cursor - 8] (5B, offsets 11..16)
        rex64(tmp, cursor, src),
        0x8b,
        modrm(1, tmp, 4),
        src_sib,
        (-8i8) as u8,
        // mov QWORD PTR [dst + cursor - 8], tmp (5B, offsets 16..21)
        rex64(tmp, cursor, dst),
        0x89,
        modrm(1, tmp, 4),
        dst_sib,
        (-8i8) as u8,
        // add cursor, 8 (4B, offsets 21..25)
        rex64(0, 0, cursor),
        0x83,
        modrm(3, 0, cursor),
        8,
        // jc word_done (+5 -> 32) (2B, offsets 25..27)
        0x72,
        5,
        // cmp cursor, count (3B, offsets 27..30)
        cmp_cc[0],
        cmp_cc[1],
        cmp_cc[2],
        // jbe word_loop (-21 -> 11) (2B, offsets 30..32)
        0x76,
        (-21i8) as u8,
        // word_done (32): sub cursor, 8 (4B, offsets 32..36)
        rex64(0, 0, cursor),
        0x83,
        modrm(3, 5, cursor),
        8,
        // cmp cursor, count (3B, offsets 36..39)
        cmp_cc[0],
        cmp_cc[1],
        cmp_cc[2],
        // jae done (+19 -> 60) (2B, offsets 39..41)
        0x73,
        19,
        // byte_loop (41): movzx tmp, BYTE PTR [src + cursor + 0] (6B, offsets 41..47)
        rex64(tmp, cursor, src),
        0x0f,
        0xb6,
        modrm(1, tmp, 4),
        src_sib,
        0,
        // mov BYTE PTR [dst + cursor + 0], tmp_b (5B, offsets 47..52)
        rex(false, tmp, cursor, dst),
        0x88,
        modrm(1, tmp, 4),
        dst_sib,
        0,
        // inc cursor (3B, offsets 52..55)
        rex64(0, 0, cursor),
        0xff,
        modrm(3, 0, cursor),
        // cmp cursor, count (3B, offsets 55..58)
        cmp_cc[0],
        cmp_cc[1],
        cmp_cc[2],
        // jb byte_loop (-19 -> 41) (2B, offsets 58..60)
        0x72,
        (-19i8) as u8,
    ]
}

fn request(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: u32,
) -> Result<[u8; 5], Error> {
    let regs = byte_loop_registers::<5>(physical, alternative, Family::CopyBytes, operands, 3)?;
    if displacement != 0 {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(regs)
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
        3,
        MemEff::CopyBytesV1 {
            source_pointer_operand: 0,
            destination_pointer_operand: 1,
            count_operand: 2,
        },
    )
}

pub(in super::super) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: u32,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let regs = request(physical, alternative, operands, displacement)?;
    finish(physical, operands, &encode_bytes(regs))
}

pub(in super::super) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: u32,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let regs = request(physical, alternative, operands, displacement)?;
    check_canonical(&encode_bytes(regs), bytes)?;
    finish(physical, operands, bytes)
}
