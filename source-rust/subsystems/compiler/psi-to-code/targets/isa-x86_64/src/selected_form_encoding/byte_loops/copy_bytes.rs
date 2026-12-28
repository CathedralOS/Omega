// Encodes and validates scalar, AVX 32-byte vector, and SSE2 non-temporal streaming byte-copy loops.

use super::*;

// Builds the 3-byte VEX prefix for 256-bit `vmovdqu` using `ymm0` and a SIB base+index address.
// VEX.X and VEX.B are inverted high bits of the index and base registers; byte 2 (`0x7e`) sets
// `W=0`, `vvvv=1111` (unused), `L=1` (256-bit), and `pp=10` (`F3` prefix).
fn vex3_ymm0_sib(index: u8, base: u8) -> [u8; 3] {
    let x_inv = u8::from((index >> 3) == 0);
    let b_inv = u8::from((base >> 3) == 0);
    [0xc4, 0x81 | (x_inv << 6) | (b_inv << 5), 0x7e]
}

pub(super) fn encode_bytes([source, destination, count, cursor, scratch]: [u8; 5]) -> [u8; 94] {
    let source_sib = ((cursor & 7) << 3) | (source & 7);
    let destination_sib = ((cursor & 7) << 3) | (destination & 7);
    let cmp_cc = [rex64(count, 0, cursor), 0x39, modrm(3, count, cursor)];
    let source_vex = vex3_ymm0_sib(cursor, source);
    let destination_vex = vex3_ymm0_sib(cursor, destination);
    // 32-byte AVX vector loop followed by 8-byte QWORD loop and 1-byte tail;
    // preserves source, destination, and count; clobbers condition_flags and ymm0.
    // We bias `cursor` ahead by the active stride (32, then 8) and index at
    // `[ptr + cursor - stride]` so `add cursor, stride; jc` catches unsigned
    // wraparound before `cmp cursor, count` can loop forever near `u64::MAX`.
    [
        // mov cursor32, 32 (6B, offsets 0..6)
        rex(false, 0, 0, cursor),
        0xb8 | (cursor & 7),
        32,
        0,
        0,
        0,
        // cmp cursor, count (3B, offsets 6..9)
        cmp_cc[0],
        cmp_cc[1],
        cmp_cc[2],
        // ja vec_done (+25 -> 36) (2B, offsets 9..11)
        0x77,
        25,
        // vec_loop (11): vmovdqu ymm0, YMMWORD PTR [source + cursor - 32] (7B, offsets 11..18)
        source_vex[0],
        source_vex[1],
        source_vex[2],
        0x6f,
        modrm(1, 0, 4),
        source_sib,
        (-32i8) as u8,
        // vmovdqu YMMWORD PTR [destination + cursor - 32], ymm0 (7B, offsets 18..25)
        destination_vex[0],
        destination_vex[1],
        destination_vex[2],
        0x7f,
        modrm(1, 0, 4),
        destination_sib,
        (-32i8) as u8,
        // add cursor, 32 (4B, offsets 25..29)
        rex64(0, 0, cursor),
        0x83,
        modrm(3, 0, cursor),
        32,
        // jc vec_done (+5 -> 36) (2B, offsets 29..31)
        0x72,
        5,
        // cmp cursor, count (3B, offsets 31..34)
        cmp_cc[0],
        cmp_cc[1],
        cmp_cc[2],
        // jbe vec_loop (-25 -> 11) (2B, offsets 34..36)
        0x76,
        (-25i8) as u8,
        // vec_done (36): sub cursor, 24 (4B, offsets 36..40)
        rex64(0, 0, cursor),
        0x83,
        modrm(3, 5, cursor),
        24,
        // cmp cursor, count (3B, offsets 40..43)
        cmp_cc[0],
        cmp_cc[1],
        cmp_cc[2],
        // ja word_done (+21 -> 66) (2B, offsets 43..45)
        0x77,
        21,
        // word_loop (45): mov scratch, QWORD PTR [source + cursor - 8] (5B, offsets 45..50)
        rex64(scratch, cursor, source),
        0x8b,
        modrm(1, scratch, 4),
        source_sib,
        (-8i8) as u8,
        // mov QWORD PTR [destination + cursor - 8], scratch (5B, offsets 50..55)
        rex64(scratch, cursor, destination),
        0x89,
        modrm(1, scratch, 4),
        destination_sib,
        (-8i8) as u8,
        // add cursor, 8 (4B, offsets 55..59)
        rex64(0, 0, cursor),
        0x83,
        modrm(3, 0, cursor),
        8,
        // jc word_done (+5 -> 66) (2B, offsets 59..61)
        0x72,
        5,
        // cmp cursor, count (3B, offsets 61..64)
        cmp_cc[0],
        cmp_cc[1],
        cmp_cc[2],
        // jbe word_loop (-21 -> 45) (2B, offsets 64..66)
        0x76,
        (-21i8) as u8,
        // word_done (66): sub cursor, 8 (4B, offsets 66..70)
        rex64(0, 0, cursor),
        0x83,
        modrm(3, 5, cursor),
        8,
        // cmp cursor, count (3B, offsets 70..73)
        cmp_cc[0],
        cmp_cc[1],
        cmp_cc[2],
        // jae done (+19 -> 94) (2B, offsets 73..75)
        0x73,
        19,
        // byte_loop (75): movzx scratch, BYTE PTR [source + cursor + 0] (6B, offsets 75..81)
        rex64(scratch, cursor, source),
        0x0f,
        0xb6,
        modrm(1, scratch, 4),
        source_sib,
        0,
        // mov BYTE PTR [destination + cursor + 0], tmp_b (5B, offsets 81..86)
        rex(false, scratch, cursor, destination),
        0x88,
        modrm(1, scratch, 4),
        destination_sib,
        0,
        // inc cursor (3B, offsets 86..89)
        rex64(0, 0, cursor),
        0xff,
        modrm(3, 0, cursor),
        // cmp cursor, count (3B, offsets 89..92)
        cmp_cc[0],
        cmp_cc[1],
        cmp_cc[2],
        // jb byte_loop (-19 -> 75) (2B, offsets 92..94)
        0x72,
        (-19i8) as u8,
    ]
}

fn request(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: u32,
    family: Family,
) -> Result<[u8; 5], Error> {
    let registers = byte_loop_registers::<5>(physical, alternative, family, operands, 3)?;
    if displacement != 0 {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(registers)
}

fn encode_streaming_bytes(regs: [u8; 5]) -> Result<Vec<u8>, Error> {
    use crate::selected_form_encoding::emit::{
        append_base_displacement, append_jcc_rel32, append_jmp_rel32, assemble_labeled_stream,
    };

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Label {
        Check32,
        Fallback,
        End,
    }
    #[derive(Clone, Copy)]
    enum Step<'a> {
        Bytes(&'a [u8]),
        JumpIfNotEqual(Label),
        Jump(Label),
    }
    let [source, destination, count, _, _] = regs;
    let cmp_count = |value| [rex64(0, 0, count), 0x83, modrm(3, 7, count), value];
    let test_alignment = |mask| {
        [
            rex(false, 0, 0, destination),
            0xf6,
            modrm(3, 0, destination),
            mask,
        ]
    };
    // Hosted x86-64 promises SSE2. We emit non-temporal stores (`movntdq` for 16B,
    // two `movntps` lanes for 32B) only when the exact length and destination
    // alignment match, so we keep the streaming hint without requiring AVX and
    // fall back to the scalar copy loop for all other sizes or alignments.
    let memory = |bytes: &mut Vec<u8>, prefix, opcode, register, base, displacement| {
        if let Some(prefix) = prefix {
            bytes.push(prefix);
        }
        let prefix = rex(false, register, 0, base);
        if prefix != 0x40 {
            bytes.push(prefix);
        }
        bytes.extend([0x0f, opcode]);
        append_base_displacement(bytes, register, base, displacement);
    };
    let mut short = Vec::new();
    memory(&mut short, Some(0xf3), 0x6f, 0, source, 0);
    memory(&mut short, Some(0x66), 0xe7, 0, destination, 0);
    let mut wide = Vec::new();
    memory(&mut wide, None, 0x10, 0, source, 0);
    memory(&mut wide, None, 0x10, 1, source, 16);
    memory(&mut wide, None, 0x2b, 0, destination, 0);
    memory(&mut wide, None, 0x2b, 1, destination, 16);
    // Complete the non-temporal stores before returning to ordinary program memory effects.
    let fence = [0x0f, 0xae, 0xf8];
    short.extend(fence);
    wide.extend(fence);
    assemble_labeled_stream(
        &[
            (None, Step::Bytes(&cmp_count(16))),
            (None, Step::JumpIfNotEqual(Label::Check32)),
            (None, Step::Bytes(&test_alignment(15))),
            (None, Step::JumpIfNotEqual(Label::Fallback)),
            (None, Step::Bytes(&short)),
            (None, Step::Jump(Label::End)),
            (Some(Label::Check32), Step::Bytes(&cmp_count(32))),
            (None, Step::JumpIfNotEqual(Label::Fallback)),
            (None, Step::Bytes(&test_alignment(31))),
            (None, Step::JumpIfNotEqual(Label::Fallback)),
            (None, Step::Bytes(&wide)),
            (None, Step::Jump(Label::End)),
            (
                Some(Label::Fallback),
                Step::Bytes(&encode_scalar_bytes(regs)),
            ),
            (Some(Label::End), Step::Bytes(&[])),
        ],
        |bytes, step, patches| match step {
            Step::Bytes(part) => bytes.extend_from_slice(part),
            Step::JumpIfNotEqual(target) => append_jcc_rel32(bytes, 0x85, target, patches),
            Step::Jump(target) => append_jmp_rel32(bytes, target, patches),
        },
    )
}

fn encode_scalar_bytes([source, destination, count, cursor, scratch]: [u8; 5]) -> [u8; 60] {
    let source_sib = ((cursor & 7) << 3) | (source & 7);
    let destination_sib = ((cursor & 7) << 3) | (destination & 7);
    let cmp_cc = [rex64(count, 0, cursor), 0x39, modrm(3, count, cursor)];
    // 8-byte QWORD loop followed by 1-byte tail; preserves source, destination, and count.
    // Clobbers only condition_flags (no XMM/YMM/VEX).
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
        // word_loop (11): mov scratch, QWORD PTR [source + cursor - 8] (5B, offsets 11..16)
        rex64(scratch, cursor, source),
        0x8b,
        modrm(1, scratch, 4),
        source_sib,
        (-8i8) as u8,
        // mov QWORD PTR [destination + cursor - 8], scratch (5B, offsets 16..21)
        rex64(scratch, cursor, destination),
        0x89,
        modrm(1, scratch, 4),
        destination_sib,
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
        // byte_loop (41): movzx scratch, BYTE PTR [source + cursor + 0] (6B, offsets 41..47)
        rex64(scratch, cursor, source),
        0x0f,
        0xb6,
        modrm(1, scratch, 4),
        source_sib,
        0,
        // mov BYTE PTR [destination + cursor + 0], tmp_b (5B, offsets 47..52)
        rex(false, scratch, cursor, destination),
        0x88,
        modrm(1, scratch, 4),
        destination_sib,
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

fn finish(
    physical: &ValidatedPhysicalRegisterModel,
    operands: &[RegisterViewId],
    bytes: &[u8],
    clobber_names: &[&str],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let mut encoded = canonical_effects_encoding(
        physical,
        operands,
        bytes,
        3,
        MemEff::CopyBytesV1 {
            source_pointer_operand: 0,
            destination_pointer_operand: 1,
            count_operand: 2,
        },
    )?;
    if !clobber_names.is_empty() {
        for name in clobber_names {
            let view = physical
                .model()
                .view_named(name)
                .ok_or(Error::NonCanonicalPhysicalModel)?;
            encoded
                .footprint
                .encoded
                .implicit_unit_clobbers
                .extend(&view.units);
        }
        let clobbers = &mut encoded.footprint.encoded.implicit_unit_clobbers;
        *clobbers = register_model::sorted_units(std::mem::take(clobbers));
    }
    Ok(encoded)
}

pub(in super::super) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: u32,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let family = alternative.family;
    if !matches!(
        family,
        Family::CopyBytes | Family::VectorCopyBytes | Family::StreamingCopy
    ) {
        return Err(Error::AlternativeMismatch);
    }
    let registers = request(physical, alternative, operands, displacement, family)?;
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    match family {
        Family::StreamingCopy => finish(
            physical,
            operands,
            &encode_streaming_bytes(registers)?,
            &["xmm0", "xmm1"],
        ),
        Family::VectorCopyBytes => finish(physical, operands, &encode_bytes(registers), &["ymm0"]),
        _ => finish(physical, operands, &encode_scalar_bytes(registers), &[]),
    }
}

pub(in super::super) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: u32,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let expected = encode(physical, alternative, operands, displacement)?;
    check_canonical(expected.bytes(), bytes)?;
    Ok(expected)
}
