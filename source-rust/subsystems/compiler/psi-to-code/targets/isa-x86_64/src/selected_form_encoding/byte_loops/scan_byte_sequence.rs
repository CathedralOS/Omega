// Encodes and validates inline x86-64 byte-sequence predicate scans (non-empty, no-NUL, ASCII, UTF-8).

use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Label {
    Loop,
    Done,
    Fail,
    Advance1,
    Cont1,
    Cont2Any,
    E0Path,
    EdPath,
    Lead3,
    Cont3Any,
    F0Path,
    F4Path,
}

#[derive(Clone, Copy)]
enum Op {
    Zero(u8),
    Inc(u8),
    AddImm8(u8, u8),
    Test64(u8),
    Test8(u8),
    TestImm8(u8, u8),
    CmpImm8(u8, u8),
    Cmp64(u8, u8),
    LoadByte(u8, u8, u8, u32),
    SetNe8(u8),
    Lea8(u8, u8, u8),
    Jcc(u8, Label),
    Jmp(Label),
}

fn encode_bytes(predicate: ByteSequencePredicate, regs: [u8; 5]) -> Result<Vec<u8>, Error> {
    let [base, count, cur, byte, res] = regs;
    let cap = match predicate {
        ByteSequencePredicate::NonEmpty => 5,
        ByteSequencePredicate::ValidUtf8 => 160,
        ByteSequencePredicate::NoNul | ByteSequencePredicate::AsciiOnly => 16,
    };
    let mut s: Vec<(Option<Label>, Op)> = Vec::with_capacity(cap);
    s.extend([
        (None, Op::Zero(cur)),
        (None, Op::Zero(byte)),
        (None, Op::Zero(res)),
    ]);
    let cmp_br = |s: &mut Vec<(Option<Label>, Op)>, lbl, r, imm, cc, tgt| {
        s.push((lbl, Op::CmpImm8(r, imm)));
        s.push((None, Op::Jcc(cc, tgt)));
    };
    if predicate == ByteSequencePredicate::NonEmpty {
        s.push((None, Op::Test64(count)));
        s.push((None, Op::SetNe8(res)));
    } else {
        s.extend([
            (None, Op::Inc(res)),
            (None, Op::Test64(count)),
            (None, Op::Jcc(CC_E, Label::Done)),
        ]);
        if predicate == ByteSequencePredicate::ValidUtf8 {
            s.extend([
                (Some(Label::Loop), Op::Cmp64(count, cur)),
                (None, Op::Jcc(CC_AE, Label::Done)),
                (None, Op::LoadByte(byte, base, cur, 0)),
            ]);
            for &(lbl, imm, cc, tgt) in &[
                (None, 0x80, CC_B, Label::Advance1),
                (None, 0xc2, CC_B, Label::Fail),
                (None, 0xe0, CC_B, Label::Cont1),
                (None, 0xf0, CC_AE, Label::Lead3),
                (None, 0xe0, CC_E, Label::E0Path),
                (None, 0xed, CC_E, Label::EdPath),
            ] {
                cmp_br(&mut s, lbl, byte, imm, cc, tgt);
            }
            s.push((None, Op::Jmp(Label::Cont2Any)));
            for &(lbl, imm, cc, tgt) in &[
                (Some(Label::Lead3), 0xf5, CC_AE, Label::Fail),
                (None, 0xf0, CC_E, Label::F0Path),
                (None, 0xf4, CC_E, Label::F4Path),
            ] {
                cmp_br(&mut s, lbl, byte, imm, cc, tgt);
            }
            s.push((None, Op::Jmp(Label::Cont3Any)));
            // Continuation-byte bounds per UTF-8 lead-byte class: `E0Path` rejects overlong 3-byte
            // encodings, `EdPath` rejects UTF-16 surrogates, `F0Path` rejects overlong 4-byte
            // encodings, and `F4Path` caps code points at U+10FFFF.
            for &(lbl, conts, lo, hi) in &[
                (Label::Cont1, 1u8, 0x80u8, 0xbfu8),
                (Label::Cont2Any, 2, 0x80, 0xbf),
                (Label::E0Path, 2, 0xa0, 0xbf),
                (Label::EdPath, 2, 0x80, 0x9f),
                (Label::Cont3Any, 3, 0x80, 0xbf),
                (Label::F0Path, 3, 0x90, 0xbf),
                (Label::F4Path, 3, 0x80, 0x8f),
            ] {
                s.extend([
                    (Some(lbl), Op::Lea8(byte, cur, conts)),
                    (None, Op::Cmp64(count, byte)),
                    (None, Op::Jcc(CC_AE, Label::Fail)),
                ]);
                for off in 1..=u32::from(conts) {
                    s.push((None, Op::LoadByte(byte, base, cur, off)));
                    let (l, h) = if off == 1 { (lo, hi) } else { (0x80, 0xbf) };
                    cmp_br(&mut s, None, byte, l, CC_B, Label::Fail);
                    cmp_br(&mut s, None, byte, h, CC_A, Label::Fail);
                }
                s.push((None, Op::AddImm8(cur, conts + 1)));
                s.push((None, Op::Jmp(Label::Loop)));
            }
            s.push((Some(Label::Advance1), Op::Inc(cur)));
            s.push((None, Op::Jmp(Label::Loop)));
        } else {
            s.push((Some(Label::Loop), Op::LoadByte(byte, base, cur, 0)));
            match predicate {
                ByteSequencePredicate::NoNul => {
                    s.push((None, Op::Test8(byte)));
                    s.push((None, Op::Jcc(CC_E, Label::Fail)));
                }
                ByteSequencePredicate::AsciiOnly => {
                    s.push((None, Op::TestImm8(byte, 0x80)));
                    s.push((None, Op::Jcc(CC_NE, Label::Fail)));
                }
                ByteSequencePredicate::ValidUtf8 | ByteSequencePredicate::NonEmpty => {
                    unreachable!()
                }
            }
            s.extend([
                (None, Op::Inc(cur)),
                (None, Op::Cmp64(count, cur)),
                (None, Op::Jcc(CC_B, Label::Loop)),
                (None, Op::Jmp(Label::Done)),
            ]);
        }
        s.push((Some(Label::Fail), Op::Zero(res)));
        s.push((Some(Label::Done), Op::Zero(cur)));
    }
    assemble_labeled_stream(&s, |bytes, op, patches| match op {
        Op::Zero(r) => append_self_clear(bytes, r),
        Op::Inc(r) => append_inc(bytes, r),
        Op::AddImm8(r, imm) => bytes.extend([rex64(0, 0, r), 0x83, modrm(3, 0, r), imm]),
        Op::Test64(r) => append_self_test(bytes, r),
        Op::Test8(r) => bytes.extend([rex(false, r, 0, r), 0x84, modrm(3, r, r)]),
        Op::TestImm8(r, imm) => bytes.extend([rex(false, 0, 0, r), 0xf6, modrm(3, 0, r), imm]),
        Op::CmpImm8(r, imm) => bytes.extend([rex(false, 0, 0, r), 0x80, modrm(3, 7, r), imm]),
        Op::Cmp64(src, dst) => rr64(bytes, 0x39, src, dst),
        Op::LoadByte(v, b, i, off) => append_indexed_byte_load(bytes, v, b, i, off),
        Op::SetNe8(r) => bytes.extend([rex(false, 0, 0, r), 0x0f, 0x95, modrm(3, 0, r)]),
        Op::Lea8(v, b, off) => {
            bytes.extend([rex64(v, 0, b), 0x8d]);
            // `rsp` and `r12` (low 3 bits == 4) require a SIB byte for `[base + disp8]`.
            if b & 7 == 4 {
                bytes.extend([modrm(1, v, 4), 0x24 | (b & 7), off]);
            } else {
                bytes.extend([modrm(1, v, b), off]);
            }
        }
        Op::Jcc(cc, target) => append_jcc_rel32(bytes, cc, target, patches),
        Op::Jmp(target) => append_jmp_rel32(bytes, target, patches),
    })
}

fn request(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: u32,
) -> Result<[u8; 5], Error> {
    let regs =
        byte_loop_registers::<5>(physical, alternative, Family::ScanByteSequence, operands, 2)?;
    // Reject `rsp` (code 4) for cursor/byte because SIB index 4 encodes "no index".
    if displacement != 0 || regs[2] == 4 || regs[3] == 4 {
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
        2,
        MemEff::ScanByteSequenceV1 {
            base_pointer_operand: 0,
            count_operand: 1,
        },
    )
}

pub(in super::super) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    predicate: ByteSequencePredicate,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: u32,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let regs = request(physical, alternative, operands, displacement)?;
    finish(physical, operands, &encode_bytes(predicate, regs)?)
}

pub(in super::super) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    predicate: ByteSequencePredicate,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: u32,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let regs = request(physical, alternative, operands, displacement)?;
    check_canonical(&encode_bytes(predicate, regs)?, bytes)?;
    finish(physical, operands, bytes)
}
