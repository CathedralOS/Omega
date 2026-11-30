use super::super::plan_words::{self, Step};
use super::super::selected_forms::request_registers;
use super::super::{
    Aarch64SelectedFormEncodingError as Error, ValidatedAarch64SelectedFormEncoding as Encoded,
    enc, nzcv_effects_encoding,
};
use encoded_scalar_plan::{Step as CodecStep, plan as codec_plan};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    ByteSequencePredicate, MachineAlternativeFamily as Fam, MachineAlternativeKey,
    MachineEncodedMemoryEffect as MemEff, SelectedInstructionKind as Kind,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum CmpLabel {
    Loop,
    Equal,
    Done,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ScanLabel {
    Loop,
    Done,
    Fail,
    Advance1,
    Cont1,
    Cont2Any,
    Lead3,
    E0,
    Ed,
    Cont3Any,
    F0,
    F4,
}

fn scan_layout(
    predicate: ByteSequencePredicate,
    regs: [u8; 5],
) -> Vec<(Option<ScanLabel>, Step<ScanLabel>)> {
    use ScanLabel as L;
    let [base, count, cursor, byte, result] = regs;
    let cmp_br = |lbl, imm, cond, target| {
        [
            (lbl, Step::CmpImm(byte, imm)),
            (None, Step::BCond(cond, target)),
        ]
    };
    let mut out = vec![
        (None, Step::Zero(cursor)),
        (None, Step::Zero(byte)),
        (None, Step::Zero(result)),
    ];
    if predicate == ByteSequencePredicate::NonEmpty {
        out.extend([
            (None, Step::Cbz(count, L::Done)),
            (None, Step::One(result)),
            (Some(L::Done), Step::Zero(cursor)),
        ]);
        return out;
    }
    out.push((None, Step::One(result)));
    if matches!(
        predicate,
        ByteSequencePredicate::NoNul | ByteSequencePredicate::AsciiOnly
    ) {
        out.extend([
            (None, Step::Cbz(count, L::Done)),
            (Some(L::Loop), Step::LdrbReg(byte, base, cursor)),
            (
                None,
                if predicate == ByteSequencePredicate::NoNul {
                    Step::Cbz(byte, L::Fail)
                } else {
                    Step::Tbnz7(byte, L::Fail)
                },
            ),
            (None, Step::AddImm(cursor, cursor, 1)),
            (None, Step::CmpReg(cursor, count)),
            (None, Step::BCond(enc::LO, L::Loop)),
            (None, Step::B(L::Done)),
            (Some(L::Fail), Step::Zero(result)),
            (Some(L::Done), Step::Zero(cursor)),
        ]);
        return out;
    }
    out.extend([
        (None, Step::Cbz(count, L::Done)),
        (Some(L::Loop), Step::CmpReg(cursor, count)),
        (None, Step::BCond(enc::HS, L::Done)),
        (None, Step::LdrbReg(byte, base, cursor)),
    ]);
    for (lbl, imm, cond, target) in [
        (None, 0x80, enc::LO, L::Advance1),
        (None, 0xC2, enc::LO, L::Fail),
        (None, 0xE0, enc::LO, L::Cont1),
        (None, 0xF0, enc::HS, L::Lead3),
        (None, 0xE0, enc::EQ, L::E0),
        (None, 0xED, enc::EQ, L::Ed),
    ] {
        out.extend(cmp_br(lbl, imm, cond, target));
    }
    out.push((None, Step::B(L::Cont2Any)));
    out.extend(cmp_br(Some(L::Lead3), 0xF5, enc::HS, L::Fail));
    out.extend(cmp_br(None, 0xF0, enc::EQ, L::F0));
    out.extend(cmp_br(None, 0xF4, enc::EQ, L::F4));
    out.push((None, Step::B(L::Cont3Any)));
    for (label, width, low, high) in [
        (L::Cont1, 1_u16, 0x80_u16, 0xBF_u16),
        (L::Cont2Any, 2, 0x80, 0xBF),
        (L::E0, 2, 0xA0, 0xBF),
        (L::Ed, 2, 0x80, 0x9F),
        (L::Cont3Any, 3, 0x80, 0xBF),
        (L::F0, 3, 0x90, 0xBF),
        (L::F4, 3, 0x80, 0x8F),
    ] {
        out.extend([
            (Some(label), Step::AddImm(byte, cursor, width)),
            (None, Step::CmpReg(byte, count)),
            (None, Step::BCond(enc::HS, L::Fail)),
        ]);
        for off in 1..=width {
            let (lo, hi) = if off == 1 { (low, high) } else { (0x80, 0xBF) };
            out.extend([
                (None, Step::AddImm(byte, cursor, off)),
                (None, Step::LdrbReg(byte, base, byte)),
            ]);
            out.extend(cmp_br(None, lo, enc::LO, L::Fail));
            out.extend(cmp_br(None, hi, enc::HI, L::Fail));
        }
        out.extend([
            (None, Step::AddImm(cursor, cursor, width + 1)),
            (None, Step::B(L::Loop)),
        ]);
    }
    out.extend([
        (Some(L::Advance1), Step::AddImm(cursor, cursor, 1)),
        (None, Step::B(L::Loop)),
        (Some(L::Fail), Step::Zero(result)),
        (Some(L::Done), Step::Zero(cursor)),
    ]);
    out
}

fn encode_codec_word(step: CodecStep, pos: usize) -> Result<u32, Error> {
    let rel = |target: usize, bits: u32| -> Result<u32, Error> {
        let d = target as i64 - pos as i64;
        let bound = 1_i64 << (bits - 1);
        if !(-bound..bound).contains(&d) {
            return Err(Error::MalformedEncoding);
        }
        Ok((d as u32) & ((1 << bits) - 1))
    };
    Ok(match step {
        CodecStep::Zero(rd) => enc::movz(rd, 0, 0),
        CodecStep::Copy(rd, rm) => enc::mov(rd, rm),
        CodecStep::ByteCount(rd, rn) => enc::ubfm(true, rd, rn, 0, 7),
        CodecStep::SubOne(r) => enc::rri12(0xd100_0000, r, r, 1),
        CodecStep::AddOne(r) => enc::rri12(0x9100_0000, r, r, 1),
        CodecStep::LoadByte(rd, rn, rm) => enc::rrr(0x3860_6800, rd, rn, rm),
        CodecStep::StoreByte(rt, rn, rm) => enc::rrr(0x3820_6800, rt, rn, rm),
        CodecStep::SignByte(r) => enc::sbfm(true, r, r, 0, 7),
        CodecStep::ShiftLeft8(r) => enc::ubfm(true, r, r, 56, 55),
        CodecStep::ShiftRight8(r) => enc::ubfm(true, r, r, 8, 63),
        CodecStep::Or(rd, rm) => enc::rrr(0xaa00_0000, rd, rd, rm),
        CodecStep::Compare(rn, rm) => enc::cmp_reg(rn, rm),
        CodecStep::TestSigned(rt, t) => 0x3640_0000 | (rel(t, 14)? << 5) | u32::from(rt),
        CodecStep::ZeroBranch(rt, t) => 0xb400_0000 | (rel(t, 19)? << 5) | u32::from(rt),
        CodecStep::LessBranch(t) => 0x5400_0003 | (rel(t, 19)? << 5),
        CodecStep::Branch(t) => 0x1400_0000 | rel(t, 26)?,
    })
}

pub(in crate::selected_form_encoding) fn try_encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<Encoded, Error>> {
    let (bytes, reads, mem) = match kind {
        Kind::CopyBytes => {
            let [src, dst, count, cur, byte] =
                match request_registers::<5>(physical, alternative, Fam::CopyBytes, operands, 3) {
                    Ok(r) => r,
                    Err(e) => return Some(Err(e)),
                };
            let words = [
                enc::movz(cur, 0, 0),
                enc::cbz(count, 6),
                enc::rrr(0x3860_6800, byte, src, cur),
                enc::rrr(0x3820_6800, byte, dst, cur),
                enc::rri12(0x9100_0000, cur, cur, 1),
                enc::cmp_reg(cur, count),
                enc::b_cond(enc::NE, -4),
            ];
            (
                enc::to_bytes(&words),
                3,
                MemEff::CopyBytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                    count_operand: 2,
                },
            )
        }
        Kind::ZeroBytes => {
            let [dst, count, cur] =
                match request_registers::<3>(physical, alternative, Fam::ZeroBytes, operands, 2) {
                    Ok(r) => r,
                    Err(e) => return Some(Err(e)),
                };
            let words = [
                enc::movz(cur, 0, 0),
                enc::cbz(count, 5),
                enc::rrr(0x3820_6800, enc::ZR, dst, cur),
                enc::rri12(0x9100_0000, cur, cur, 1),
                enc::cmp_reg(cur, count),
                enc::b_cond(enc::NE, -3),
            ];
            (
                enc::to_bytes(&words),
                2,
                MemEff::ZeroBytesV1 {
                    destination_pointer_operand: 0,
                    count_operand: 1,
                },
            )
        }
        Kind::CompareByteSequences => {
            let [lb, lc, rb, rc, cur, lbyte, rbyte, res] = match request_registers::<8>(
                physical,
                alternative,
                Fam::CompareByteSequences,
                operands,
                4,
            ) {
                Ok(r) => r,
                Err(e) => return Some(Err(e)),
            };
            let plan = [
                (None, Step::Zero(cur)),
                (None, Step::Zero(lbyte)),
                (None, Step::Zero(rbyte)),
                (None, Step::Zero(res)),
                (None, Step::CmpReg(lc, rc)),
                (None, Step::BCond(enc::NE, CmpLabel::Done)),
                (None, Step::Cbz(lc, CmpLabel::Equal)),
                (Some(CmpLabel::Loop), Step::LdrbReg(lbyte, lb, cur)),
                (None, Step::LdrbReg(rbyte, rb, cur)),
                (None, Step::CmpReg(lbyte, rbyte)),
                (None, Step::BCond(enc::NE, CmpLabel::Done)),
                (None, Step::AddImm(cur, cur, 1)),
                (None, Step::CmpReg(cur, lc)),
                (None, Step::BCond(enc::NE, CmpLabel::Loop)),
                (Some(CmpLabel::Equal), Step::One(res)),
                (Some(CmpLabel::Done), Step::Zero(cur)),
            ];
            let bytes = match plan_words::assemble(&plan) {
                Ok(b) => b,
                Err(e) => return Some(Err(e)),
            };
            (
                bytes,
                4,
                MemEff::CompareByteSequencesV1 {
                    left_base_operand: 0,
                    left_count_operand: 1,
                    right_base_operand: 2,
                    right_count_operand: 3,
                },
            )
        }
        Kind::ScanByteSequence { predicate } => {
            let regs = match request_registers::<5>(
                physical,
                alternative,
                Fam::ScanByteSequence,
                operands,
                2,
            ) {
                Ok(r) => r,
                Err(e) => return Some(Err(e)),
            };
            let bytes = match plan_words::assemble(&scan_layout(predicate, regs)) {
                Ok(b) => b,
                Err(e) => return Some(Err(e)),
            };
            (
                bytes,
                2,
                MemEff::ScanByteSequenceV1 {
                    base_pointer_operand: 0,
                    count_operand: 1,
                },
            )
        }
        Kind::LoadEncodedScalar | Kind::StoreEncodedScalar => {
            let load = kind == Kind::LoadEncodedScalar;
            let (family, inputs) = if load {
                (Fam::LoadEncodedScalar, 2)
            } else {
                (Fam::StoreEncodedScalar, 3)
            };
            let regs = match request_registers::<6>(physical, alternative, family, operands, inputs)
            {
                Ok(r) => r,
                Err(e) => return Some(Err(e)),
            };
            let steps = codec_plan(load, regs, CodecStep::Compare(regs[2], regs[3]));
            let mut bytes = Vec::with_capacity(steps.len() * 4);
            for (pos, step) in steps.into_iter().enumerate() {
                match encode_codec_word(step, pos) {
                    Ok(w) => bytes.extend_from_slice(&w.to_le_bytes()),
                    Err(e) => return Some(Err(e)),
                }
            }
            let mem = if load {
                MemEff::ReadEncodedScalarV1 {
                    pointer_operand: 0,
                    codec_operand: 1,
                }
            } else {
                MemEff::WriteEncodedScalarV1 {
                    pointer_operand: 0,
                    codec_operand: 1,
                }
            };
            (bytes, inputs, mem)
        }
        _ => return None,
    };
    Some(nzcv_effects_encoding(
        physical, operands, &bytes, reads, mem,
    ))
}
