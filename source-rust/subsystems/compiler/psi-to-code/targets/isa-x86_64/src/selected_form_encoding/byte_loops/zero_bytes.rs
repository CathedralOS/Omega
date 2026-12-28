// Encodes and validates scalar and AVX 32-byte vector byte-zeroing loops.

use super::*;

// Builds the 3-byte VEX prefix for 256-bit `vmovdqu` storing `ymm0` via a SIB base+index address.
fn vex3_ymm0_sib(index: u8, base: u8) -> [u8; 3] {
    let x_inv = u8::from((index >> 3) == 0);
    let b_inv = u8::from((base >> 3) == 0);
    [0xc4, 0x81 | (x_inv << 6) | (b_inv << 5), 0x7e]
}

pub(super) fn encode_bytes([destination, count, cursor]: [u8; 3]) -> [u8; 85] {
    let sib = ((cursor & 7) << 3) | (destination & 7);
    let cmp_cc = [rex64(count, 0, cursor), 0x39, modrm(3, count, cursor)];
    let vex = vex3_ymm0_sib(cursor, destination);
    // 32-byte AVX vector loop followed by 8-byte scalar loop and 1-byte tail.
    // Preserves destination and count; clobbers condition_flags and ymm0.
    // Like `copy_bytes`, we bias `cursor` ahead by the active stride and guard
    // `add cursor, stride` with `jc` so unsigned wraparound near `u64::MAX` exits cleanly.
    [
        // vpxor xmm0, xmm0, xmm0 (zeroes full ymm0) (4B, offsets 0..4)
        0xc5,
        0xf9,
        0xef,
        0xc0,
        // mov cursor32, 32 (6B, offsets 4..10)
        rex(false, 0, 0, cursor),
        0xb8 | (cursor & 7),
        32,
        0,
        0,
        0,
        // cmp cursor, count (3B, offsets 10..13)
        cmp_cc[0],
        cmp_cc[1],
        cmp_cc[2],
        // ja vec_done (+18 -> 33) (2B, offsets 13..15)
        0x77,
        18,
        // vec_loop (15): vmovdqu YMMWORD PTR [destination + cursor - 32], ymm0 (7B, offsets 15..22)
        vex[0],
        vex[1],
        vex[2],
        0x7f,
        modrm(1, 0, 4),
        sib,
        (-32i8) as u8,
        // add cursor, 32 (4B, offsets 22..26)
        rex64(0, 0, cursor),
        0x83,
        modrm(3, 0, cursor),
        32,
        // jc vec_done (+5 -> 33) (2B, offsets 26..28)
        0x72,
        5,
        // cmp cursor, count (3B, offsets 28..31)
        cmp_cc[0],
        cmp_cc[1],
        cmp_cc[2],
        // jbe vec_loop (-18 -> 15) (2B, offsets 31..33)
        0x76,
        (-18i8) as u8,
        // vec_done (33): sub cursor, 24 (4B, offsets 33..37)
        rex64(0, 0, cursor),
        0x83,
        modrm(3, 5, cursor),
        24,
        // cmp cursor, count (3B, offsets 37..40)
        cmp_cc[0],
        cmp_cc[1],
        cmp_cc[2],
        // ja word_done (+20 -> 62) (2B, offsets 40..42)
        0x77,
        20,
        // word_loop (42): mov QWORD PTR [destination + cursor - 8], 0 (9B, offsets 42..51)
        rex64(0, cursor, destination),
        0xc7,
        modrm(1, 0, 4),
        sib,
        (-8i8) as u8,
        0,
        0,
        0,
        0,
        // add cursor, 8 (4B, offsets 51..55)
        rex64(0, 0, cursor),
        0x83,
        modrm(3, 0, cursor),
        8,
        // jc word_done (+5 -> 62) (2B, offsets 55..57)
        0x72,
        5,
        // cmp cursor, count (3B, offsets 57..60)
        cmp_cc[0],
        cmp_cc[1],
        cmp_cc[2],
        // jbe word_loop (-20 -> 42) (2B, offsets 60..62)
        0x76,
        (-20i8) as u8,
        // word_done (62): sub cursor, 8 (4B, offsets 62..66)
        rex64(0, 0, cursor),
        0x83,
        modrm(3, 5, cursor),
        8,
        // cmp cursor, count (3B, offsets 66..69)
        cmp_cc[0],
        cmp_cc[1],
        cmp_cc[2],
        // jae done (+14 -> 85) (2B, offsets 69..71)
        0x73,
        14,
        // byte_loop (71): mov BYTE PTR [destination + cursor + 0], 0 (6B, offsets 71..77)
        rex(false, 0, cursor, destination),
        0xc6,
        modrm(1, 0, 4),
        sib,
        0,
        0,
        // inc cursor (3B, offsets 77..80)
        rex64(0, 0, cursor),
        0xff,
        modrm(3, 0, cursor),
        // cmp cursor, count (3B, offsets 80..83)
        cmp_cc[0],
        cmp_cc[1],
        cmp_cc[2],
        // jb byte_loop (-14 -> 71) (2B, offsets 83..85)
        0x72,
        (-14i8) as u8,
    ]
}

pub(super) fn encode_scalar_bytes([destination, count, cursor]: [u8; 3]) -> [u8; 54] {
    let sib = ((cursor & 7) << 3) | (destination & 7);
    let cmp_cc = [rex64(count, 0, cursor), 0x39, modrm(3, count, cursor)];
    // 8-byte scalar word loop followed by 1-byte tail.
    // Preserves destination and count; clobbers only condition_flags (no XMM/YMM/VEX).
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
        // word_loop (11): mov QWORD PTR [destination + cursor - 8], 0 (9B, offsets 11..20)
        rex64(0, cursor, destination),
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
        // byte_loop (40): mov BYTE PTR [destination + cursor + 0], 0 (6B, offsets 40..46)
        rex(false, 0, cursor, destination),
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
    clobbers_ymm0: bool,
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
    if clobbers_ymm0 {
        let ymm0 = physical
            .model()
            .view_named("ymm0")
            .ok_or(Error::NonCanonicalPhysicalModel)?;
        let clobbers = &mut encoded.footprint.encoded.implicit_unit_clobbers;
        clobbers.extend(&ymm0.units);
        *clobbers = register_model::sorted_units(std::mem::take(clobbers));
    }
    Ok(encoded)
}

pub(in super::super) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let family = alternative.family;
    if !matches!(family, Family::ZeroBytes | Family::VectorZeroBytes) {
        return Err(Error::AlternativeMismatch);
    }
    let registers = byte_loop_registers::<3>(physical, alternative, family, operands, 2)?;
    if family == Family::VectorZeroBytes {
        finish(physical, operands, &encode_bytes(registers), true)
    } else {
        finish(physical, operands, &encode_scalar_bytes(registers), false)
    }
}

pub(in super::super) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let expected = encode(physical, alternative, operands)?;
    check_canonical(expected.bytes(), bytes)?;
    Ok(expected)
}
