use super::*;

fn append_vmovdqu_store_disp8(bytes: &mut Vec<u8>, dst: u8, cursor: u8, disp8: i8) {
    // 3-byte VEX.128.F3.0F.WIG 7F /r: vmovdqu [dst + cursor + disp8], xmm0
    // Always 7 bytes for every GPR pair `(dst, cursor)`.
    let sib = ((cursor & 7) << 3) | (dst & 7);
    let vex1 = 0x81 | if cursor < 8 { 0x40 } else { 0 } | if dst < 8 { 0x20 } else { 0 };
    bytes.extend([0xc4, vex1, 0x7a, 0x7f, modrm(1, 0, 4), sib, disp8 as u8]);
}

fn encode_bytes([dst, count, cursor]: [u8; 3]) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(105);
    let sib = ((cursor & 7) << 3) | (dst & 7);
    // 32-byte SIMD loop (2x vmovdqu xmm0) followed by 16B, 8B, and 1B tails.
    // Preserves dst and count; clobbers condition_flags and xmm0.
    // vpxor xmm0, xmm0, xmm0 (4B, offsets 0..4)
    bytes.extend([0xc5, 0xf9, 0xef, 0xc0]);
    // mov cursor32, 32 (6B, offsets 4..10)
    bytes.extend([rex(false, 0, 0, cursor), 0xb8 | (cursor & 7), 32, 0, 0, 0]);
    // cmp cursor, count (3B, offsets 10..13)
    rr64(&mut bytes, 0x39, count, cursor);
    // ja check16 (+25 -> 40) (2B, offsets 13..15)
    bytes.extend([0x77, 25]);
    // loop32 (15):
    // vmovdqu [dst + cursor - 32], xmm0 (7B, offsets 15..22)
    append_vmovdqu_store_disp8(&mut bytes, dst, cursor, -32);
    // vmovdqu [dst + cursor - 16], xmm0 (7B, offsets 22..29)
    append_vmovdqu_store_disp8(&mut bytes, dst, cursor, -16);
    // add cursor, 32 (4B, offsets 29..33)
    bytes.extend([rex64(0, 0, cursor), 0x83, modrm(3, 0, cursor), 32]);
    // jc check16 (+5 -> 40) (2B, offsets 33..35)
    bytes.extend([0x72, 5]);
    // cmp cursor, count (3B, offsets 35..38)
    rr64(&mut bytes, 0x39, count, cursor);
    // jbe loop32 (-25 -> 15) (2B, offsets 38..40)
    bytes.extend([0x76, (-25i8) as u8]);
    // check16 (40): cursor == off + 32
    // sub cursor, 16 (4B, offsets 40..44)
    bytes.extend([rex64(0, 0, cursor), 0x83, modrm(3, 5, cursor), 16]);
    // cmp cursor, count (3B, offsets 44..47)
    rr64(&mut bytes, 0x39, count, cursor);
    // ja check8 (+11 -> 60) (2B, offsets 47..49)
    bytes.extend([0x77, 11]);
    // vmovdqu [dst + cursor - 16], xmm0 (7B, offsets 49..56)
    append_vmovdqu_store_disp8(&mut bytes, dst, cursor, -16);
    // add cursor, 16 (4B, offsets 56..60)
    bytes.extend([rex64(0, 0, cursor), 0x83, modrm(3, 0, cursor), 16]);
    // check8 (60): cursor == off + 16
    // sub cursor, 8 (4B, offsets 60..64)
    bytes.extend([rex64(0, 0, cursor), 0x83, modrm(3, 5, cursor), 8]);
    // cmp cursor, count (3B, offsets 64..67)
    rr64(&mut bytes, 0x39, count, cursor);
    // ja check1 (+13 -> 82) (2B, offsets 67..69)
    bytes.extend([0x77, 13]);
    // mov QWORD PTR [dst + cursor - 8], 0 (9B, offsets 69..78)
    bytes.extend([
        rex64(0, cursor, dst),
        0xc7,
        modrm(1, 0, 4),
        sib,
        (-8i8) as u8,
        0,
        0,
        0,
        0,
    ]);
    // add cursor, 8 (4B, offsets 78..82)
    bytes.extend([rex64(0, 0, cursor), 0x83, modrm(3, 0, cursor), 8]);
    // check1 (82): cursor == off + 8
    // sub cursor, 8 (4B, offsets 82..86)
    bytes.extend([rex64(0, 0, cursor), 0x83, modrm(3, 5, cursor), 8]);
    // cmp cursor, count (3B, offsets 86..89)
    rr64(&mut bytes, 0x39, count, cursor);
    // jae done (+14 -> 105) (2B, offsets 89..91)
    bytes.extend([0x73, 14]);
    // byte_loop (91):
    // mov BYTE PTR [dst + cursor + 0], 0 (6B, offsets 91..97)
    bytes.extend([rex(false, 0, cursor, dst), 0xc6, modrm(1, 0, 4), sib, 0, 0]);
    // inc cursor (3B, offsets 97..100)
    append_inc(&mut bytes, cursor);
    // cmp cursor, count (3B, offsets 100..103)
    rr64(&mut bytes, 0x39, count, cursor);
    // jb byte_loop (-14 -> 91) (2B, offsets 103..105)
    bytes.extend([0x72, (-14i8) as u8]);
    debug_assert_eq!(bytes.len(), 105);
    bytes
}

fn finish(
    physical: &ValidatedPhysicalRegisterModel,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let mut encoded = canonical_effects_encoding(
        physical,
        operands,
        bytes,
        2,
        MemEff::ZeroBytesV1 {
            destination_pointer_operand: 0,
            count_operand: 1,
        },
    )?;
    let xmm0 = physical
        .model()
        .view_named("xmm0")
        .ok_or(Error::NonCanonicalPhysicalModel)?;
    encoded
        .footprint
        .encoded
        .implicit_unit_clobbers
        .extend(&xmm0.units);
    encoded
        .footprint
        .encoded
        .implicit_unit_clobbers
        .sort_unstable();
    encoded.footprint.encoded.implicit_unit_clobbers.dedup();
    Ok(encoded)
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
