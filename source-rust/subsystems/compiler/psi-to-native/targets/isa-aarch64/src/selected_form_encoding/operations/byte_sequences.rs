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
            // 8-byte word loop (ldr/str) followed by byte tail (ldrb/strb).
            // Exact multiples of 8 (e.g. 16-byte slice descriptors) skip the byte loop.
            let words = [
                enc::movz(cur, 8, 0),     // 0: cur = 8 (end of first 8B chunk)
                enc::cmp_reg(cur, count), // 1: cur vs count
                enc::b_cond(enc::HI, 7),  // 2: if cur > count -> word_done (9)
                // word_loop (3):
                enc::rri12(0xd100_0000, cur, cur, 8), // 3: cur -= 8
                enc::rrr(0xf860_6800, byte, src, cur), // 4: ldr byte, [src, cur]
                enc::rrr(0xf820_6800, byte, dst, cur), // 5: str byte, [dst, cur]
                enc::rri12(0x9100_0000, cur, cur, 16), // 6: cur += 16
                enc::cmp_reg(cur, count),             // 7: cur vs count
                enc::b_cond(enc::LS, -5),             // 8: if cur <= count -> word_loop (3)
                // word_done (9):
                enc::rri12(0xd100_0000, cur, cur, 8), // 9: cur -= 8 (actual offset copied)
                enc::cmp_reg(cur, count),             // 10: cur vs count
                enc::b_cond(enc::EQ, 6),              // 11: if cur == count -> done (17)
                // byte_loop (12):
                enc::rrr(0x3860_6800, byte, src, cur), // 12: ldrb byte, [src, cur]
                enc::rrr(0x3820_6800, byte, dst, cur), // 13: strb byte, [dst, cur]
                enc::rri12(0x9100_0000, cur, cur, 1),  // 14: cur += 1
                enc::cmp_reg(cur, count),              // 15: cur vs count
                enc::b_cond(enc::NE, -4),              // 16: if cur != count -> byte_loop (12)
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
            // 32-byte SIMD loop (2x str q31) followed by 16-byte, 8-byte, and 1-byte tails.
            // Preserves dst and count; clobbers nzcv and q31.
            let words = [
                0x6f00_e400 | 31,         // 0: movi v31.2d, #0
                enc::movz(cur, 32, 0),    // 1: cur = 32
                enc::cmp_reg(cur, count), // 2: cur vs count
                enc::b_cond(enc::HI, 9),  // 3: if cur > count -> check16 (12)
                // loop32 (4):
                enc::rri12(0xd100_0000, cur, cur, 32), // 4: cur -= 32
                enc::rrr(0x3ca0_6800, 31, dst, cur),   // 5: str q31, [dst, cur]
                enc::rri12(0x9100_0000, cur, cur, 16), // 6: cur += 16
                enc::rrr(0x3ca0_6800, 31, dst, cur),   // 7: str q31, [dst, cur]
                enc::rri12(0xb100_0000, cur, cur, 48), // 8: adds cur, cur, #48
                enc::b_cond(enc::HS, 3),               // 9: b.cs check16 (12) on u64 wrap
                enc::cmp_reg(cur, count),              // 10: cur vs count
                enc::b_cond(enc::LS, -7),              // 11: if cur <= count -> loop32 (4)
                // check16 (12): cur == off + 32
                enc::rri12(0xd100_0000, cur, cur, 16), // 12: cur = off + 16
                enc::cmp_reg(cur, count),              // 13: cur vs count
                enc::b_cond(enc::HI, 4),               // 14: if cur > count -> check8 (18)
                enc::rri12(0xd100_0000, cur, cur, 16), // 15: cur = off
                enc::rrr(0x3ca0_6800, 31, dst, cur),   // 16: str q31, [dst, cur]
                enc::rri12(0x9100_0000, cur, cur, 32), // 17: cur = (off + 16) + 16
                // check8 (18): cur == off + 16
                enc::rri12(0xd100_0000, cur, cur, 8), // 18: cur = off + 8
                enc::cmp_reg(cur, count),             // 19: cur vs count
                enc::b_cond(enc::HI, 4),              // 20: if cur > count -> check1 (24)
                enc::rri12(0xd100_0000, cur, cur, 8), // 21: cur = off
                enc::rrr(0xf820_6800, enc::ZR, dst, cur), // 22: str xzr, [dst, cur]
                enc::rri12(0x9100_0000, cur, cur, 16), // 23: cur = (off + 8) + 8
                // check1 (24): cur == off + 8
                enc::rri12(0xd100_0000, cur, cur, 8), // 24: cur = off
                enc::cmp_reg(cur, count),             // 25: cur vs count
                enc::b_cond(enc::EQ, 5),              // 26: if cur == count -> done (31)
                // byte_loop (27):
                enc::rrr(0x3820_6800, enc::ZR, dst, cur), // 27: strb wzr, [dst, cur]
                enc::rri12(0x9100_0000, cur, cur, 1),     // 28: cur += 1
                enc::cmp_reg(cur, count),                 // 29: cur vs count
                enc::b_cond(enc::NE, -3),                 // 30: if cur != count -> byte_loop (27)
            ];
            let bytes = enc::to_bytes(&words);
            let mut result = match nzcv_effects_encoding(
                physical,
                operands,
                &bytes,
                2,
                MemEff::ZeroBytesV1 {
                    destination_pointer_operand: 0,
                    count_operand: 1,
                },
            ) {
                Ok(encoded) => encoded,
                Err(e) => return Some(Err(e)),
            };
            let Some(q31) = physical.model().view_named("q31") else {
                return Some(Err(Error::EncodedFormMismatch));
            };
            result
                .footprint
                .encoded
                .implicit_unit_clobbers
                .extend(&q31.units);
            result
                .footprint
                .encoded
                .implicit_unit_clobbers
                .sort_unstable();
            result.footprint.encoded.implicit_unit_clobbers.dedup();
            return Some(Ok(result));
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
            let mut words = Vec::with_capacity(32);
            if load {
                let [address, codec, _cursor, count, _byte, result] = regs;
                let slow_steps = codec_plan(true, regs, CodecStep::Compare(regs[2], regs[3]));
                let slow_len = slow_steps.len() as i32;
                // Fast paths for canonical LE 8-byte (signed or unsigned) and unsigned 4/2/1-byte loads.
                words.push(enc::ubfm(true, count, codec, 0, 7)); // 0: count = codec & 0xff
                words.push(enc::cmp_imm(true, count, 8)); // 1: count == 8?
                words.push(enc::b_cond(enc::NE, 3)); // 2: if != 8 -> check 4 (5)
                words.push(enc::ldst_imm(0xf940_0000, result, address, 0)); // 3: ldr result, [address]
                words.push(enc::b(10 + slow_len)); // 4: -> done
                // check_u4 (5):
                words.push(enc::cmp_imm(true, codec, 4)); // 5: codec == 4 (u32 LE)?
                words.push(enc::b_cond(enc::NE, 3)); // 6: -> check u2 (9)
                words.push(enc::ldst_imm(0xb940_0000, result, address, 0)); // 7: ldr w(result), [address]
                words.push(enc::b(6 + slow_len)); // 8: -> done
                // check_u2 (9):
                words.push(enc::cmp_imm(true, codec, 2)); // 9: codec == 2 (u16 LE)?
                words.push(enc::b_cond(enc::NE, 3)); // 10: -> check u1 (13)
                words.push(enc::ldst_imm(0x7940_0000, result, address, 0)); // 11: ldrh w(result), [address]
                words.push(enc::b(2 + slow_len)); // 12: -> done
                // check_u1 (13):
                words.push(enc::cmp_imm(true, codec, 1)); // 13: codec == 1 (u8)?
                words.push(enc::b_cond(enc::NE, 3)); // 14: -> slow (17) -> wait: 14+3=17
                words.push(enc::ldst_imm(0x3940_0000, result, address, 0)); // 15: ldrb w(result), [address]
                words.push(enc::b(1 + slow_len)); // 16: -> done (17 + slow_len)
                // Fix earlier branch offsets to land at 17 + slow_len:
                words[4] = enc::b(13 + slow_len);
                words[8] = enc::b(9 + slow_len);
                words[12] = enc::b(5 + slow_len);
                for (pos, step) in slow_steps.into_iter().enumerate() {
                    match encode_codec_word(step, pos) {
                        Ok(w) => words.push(w),
                        Err(e) => return Some(Err(e)),
                    }
                }
            } else {
                let [address, codec, value, _cursor, count, _payload] = regs;
                let slow_steps = codec_plan(false, regs, CodecStep::Compare(regs[2], regs[3]));
                let slow_len = slow_steps.len() as i32;
                // Fast paths for canonical LE 8/4/2/1-byte stores (CB-01).
                words.push(enc::ubfm(true, count, codec, 0, 7)); // 0: count = codec & 0xff
                words.push(enc::cmp_imm(true, count, 8)); // 1: count == 8?
                words.push(enc::b_cond(enc::NE, 3)); // 2: -> check 4 (5)
                words.push(enc::ldst_imm(0xf900_0000, value, address, 0)); // 3: str value, [address]
                words.push(enc::b(13 + slow_len)); // 4: -> done (17 + slow_len)
                // check 4 (5):
                words.push(enc::cmp_imm(true, count, 4)); // 5
                words.push(enc::b_cond(enc::NE, 3)); // 6: -> check 2 (9)
                words.push(enc::ldst_imm(0xb900_0000, value, address, 0)); // 7: str w(value), [address]
                words.push(enc::b(9 + slow_len)); // 8: -> done
                // check 2 (9):
                words.push(enc::cmp_imm(true, count, 2)); // 9
                words.push(enc::b_cond(enc::NE, 3)); // 10: -> check 1 (13)
                words.push(enc::ldst_imm(0x7900_0000, value, address, 0)); // 11: strh w(value), [address]
                words.push(enc::b(5 + slow_len)); // 12: -> done
                // check 1 (13):
                words.push(enc::cmp_imm(true, count, 1)); // 13
                words.push(enc::b_cond(enc::NE, 3)); // 14: -> slow (17)
                words.push(enc::ldst_imm(0x3900_0000, value, address, 0)); // 15: strb w(value), [address]
                words.push(enc::b(1 + slow_len)); // 16: -> done
                for (pos, step) in slow_steps.into_iter().enumerate() {
                    match encode_codec_word(step, pos) {
                        Ok(w) => words.push(w),
                        Err(e) => return Some(Err(e)),
                    }
                }
            }
            let bytes = enc::to_bytes(&words);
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
