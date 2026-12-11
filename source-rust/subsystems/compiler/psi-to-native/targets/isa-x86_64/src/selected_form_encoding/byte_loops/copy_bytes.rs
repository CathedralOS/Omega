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
    family: Family,
) -> Result<[u8; 5], Error> {
    let regs = byte_loop_registers::<5>(physical, alternative, family, operands, 3)?;
    if displacement != 0 {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(regs)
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
    let [src, dst, count, _, _] = regs;
    let cmp_count = |value| [rex64(0, 0, count), 0x83, modrm(3, 7, count), value];
    let test_alignment = |mask| [rex(false, 0, 0, dst), 0xf6, modrm(3, 0, dst), mask];
    // Hosted x86-64 promises SSE2. The 32-byte store uses two XMM lanes
    // so it can retain the non-temporal hint without an AVX requirement.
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
    memory(&mut short, Some(0xf3), 0x6f, 0, src, 0);
    memory(&mut short, Some(0x66), 0xe7, 0, dst, 0);
    let mut wide = Vec::new();
    memory(&mut wide, None, 0x10, 0, src, 0);
    memory(&mut wide, None, 0x10, 1, src, 16);
    memory(&mut wide, None, 0x2b, 0, dst, 0);
    memory(&mut wide, None, 0x2b, 1, dst, 16);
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
            (Some(Label::Fallback), Step::Bytes(&encode_bytes(regs))),
            (Some(Label::End), Step::Bytes(&[])),
        ],
        |bytes, step, patches| match step {
            Step::Bytes(part) => bytes.extend_from_slice(part),
            Step::JumpIfNotEqual(target) => append_jcc_rel32(bytes, 0x85, target, patches),
            Step::Jump(target) => append_jmp_rel32(bytes, target, patches),
        },
    )
}

fn finish(
    physical: &ValidatedPhysicalRegisterModel,
    operands: &[RegisterViewId],
    bytes: &[u8],
    streaming: bool,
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
    if streaming {
        for name in ["xmm0", "xmm1"] {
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
        encoded
            .footprint
            .encoded
            .implicit_unit_clobbers
            .sort_unstable();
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
    if !matches!(family, Family::CopyBytes | Family::StreamingCopy) {
        return Err(Error::AlternativeMismatch);
    }
    let regs = request(physical, alternative, operands, displacement, family)?;
    if family == Family::StreamingCopy {
        finish(physical, operands, &encode_streaming_bytes(regs)?, true)
    } else {
        finish(physical, operands, &encode_bytes(regs), false)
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
