// Encodes AArch64 bulk memory loops (`CopyBytes`, `StreamingCopy`, `ZeroBytes`),
// byte-sequence comparisons/UTF-8 scans, and variable-width scalar codecs.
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
    registers: [u8; 5],
) -> Vec<(Option<ScanLabel>, Step<ScanLabel>)> {
    use ScanLabel as L;
    let [base, count, cursor, byte, result] = registers;
    let cmp_br = |lbl, imm, cond, target| {
        [
            (lbl, Step::CmpImm(byte, imm)),
            (None, Step::BCond(cond, target)),
        ]
    };
    let capacity = match predicate {
        ByteSequencePredicate::NonEmpty => 6,
        ByteSequencePredicate::NoNul | ByteSequencePredicate::AsciiOnly => 13,
        ByteSequencePredicate::ValidUtf8 => 164,
    };
    let mut out = Vec::with_capacity(capacity);
    out.extend([
        (None, Step::Zero(cursor)),
        (None, Step::Zero(byte)),
        (None, Step::Zero(result)),
    ]);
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
        for offset in 1..=width {
            let (low_bound, high_bound) = if offset == 1 {
                (low, high)
            } else {
                (0x80, 0xBF)
            };
            out.extend([
                (None, Step::AddImm(byte, cursor, offset)),
                (None, Step::LdrbReg(byte, base, byte)),
            ]);
            out.extend(cmp_br(None, low_bound, enc::LO, L::Fail));
            out.extend(cmp_br(None, high_bound, enc::HI, L::Fail));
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

fn encode_codec_word(step: CodecStep, instruction_word_index: usize) -> Result<u32, Error> {
    let branch_displacement = |target: usize, bits: u32| -> Result<u32, Error> {
        let displacement_words = target as i64 - instruction_word_index as i64;
        let bound = 1_i64 << (bits - 1);
        if !(-bound..bound).contains(&displacement_words) {
            return Err(Error::MalformedEncoding);
        }
        Ok((displacement_words as u32) & ((1 << bits) - 1))
    };
    Ok(match step {
        CodecStep::Zero(rd) => enc::movz(rd, 0, 0),
        CodecStep::Copy(rd, rm) => enc::mov(rd, rm),
        CodecStep::ByteCount(rd, rn) => enc::ubfm(true, rd, rn, 0, 7),
        CodecStep::SubOne(register) => enc::rri12(0xd100_0000, register, register, 1),
        CodecStep::AddOne(register) => enc::rri12(0x9100_0000, register, register, 1),
        CodecStep::LoadByte(rd, rn, rm) => enc::rrr(0x3860_6800, rd, rn, rm),
        CodecStep::StoreByte(rt, rn, rm) => enc::rrr(0x3820_6800, rt, rn, rm),
        CodecStep::SignByte(register) => enc::sbfm(true, register, register, 0, 7),
        CodecStep::ShiftLeft8(register) => enc::ubfm(true, register, register, 56, 55),
        CodecStep::ShiftRight8(register) => enc::ubfm(true, register, register, 8, 63),
        CodecStep::Or(rd, rm) => enc::rrr(0xaa00_0000, rd, rd, rm),
        CodecStep::Compare(rn, rm) => enc::cmp_reg(rn, rm),
        CodecStep::TestSigned(rt, target) => {
            0x3640_0000 | (branch_displacement(target, 14)? << 5) | (rt as u32)
        }
        CodecStep::ZeroBranch(rt, target) => {
            0xb400_0000 | (branch_displacement(target, 19)? << 5) | (rt as u32)
        }
        CodecStep::LessBranch(target) => 0x5400_0003 | (branch_displacement(target, 19)? << 5),
        CodecStep::Branch(target) => 0x1400_0000 | branch_displacement(target, 26)?,
    })
}

pub(in crate::selected_form_encoding) fn try_encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<Encoded, Error>> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let (bytes, reads, mem) = match kind {
        Kind::CopyBytes | Kind::StreamingCopy => {
            let family = if kind == Kind::StreamingCopy {
                Fam::StreamingCopy
            } else {
                Fam::CopyBytes
            };
            let [source, destination, count, cursor, byte] =
                match request_registers::<5>(physical, alternative, family, operands, 3) {
                    Ok(regs) => regs,
                    Err(error) => return Some(Err(error)),
                };
            // 8-byte word loop (ldr/str) followed by byte tail (ldrb/strb).
            // Exact multiples of 8 (e.g. 16-byte slice descriptors) skip the byte loop.
            let words = [
                enc::movz(cursor, 8, 0),     // 0: cur = 8 (end of first 8B chunk)
                enc::cmp_reg(cursor, count), // 1: cur vs count
                enc::b_cond(enc::HI, 7),     // 2: if cur > count -> word_done (9)
                // word_loop (3):
                enc::rri12(0xd100_0000, cursor, cursor, 8), // 3: cur -= 8
                enc::rrr(0xf860_6800, byte, source, cursor), // 4: ldr byte, [src, cur]
                enc::rrr(0xf820_6800, byte, destination, cursor), // 5: str byte, [dst, cur]
                enc::rri12(0x9100_0000, cursor, cursor, 16), // 6: cur += 16
                enc::cmp_reg(cursor, count),                // 7: cur vs count
                enc::b_cond(enc::LS, -5),                   // 8: if cur <= count -> word_loop (3)
                // word_done (9):
                enc::rri12(0xd100_0000, cursor, cursor, 8), // 9: cur -= 8 (actual offset copied)
                enc::cmp_reg(cursor, count),                // 10: cur vs count
                enc::b_cond(enc::EQ, 6),                    // 11: if cur == count -> done (17)
                // byte_loop (12):
                enc::rrr(0x3860_6800, byte, source, cursor), // 12: ldrb byte, [src, cur]
                enc::rrr(0x3820_6800, byte, destination, cursor), // 13: strb byte, [dst, cur]
                enc::rri12(0x9100_0000, cursor, cursor, 1),  // 14: cur += 1
                enc::cmp_reg(cursor, count),                 // 15: cur vs count
                enc::b_cond(enc::NE, -4), // 16: if cur != count -> byte_loop (12)
            ];
            let bytes = if kind == Kind::StreamingCopy {
                let pair_word = |base, pointer: u8, scaled_offset: u32| {
                    base | (scaled_offset << 15)
                        | ((cursor as u32) << 10)
                        | ((pointer as u32) << 5)
                        | (byte as u32)
                };
                // Fast-path exact 16B and 32B streaming copies with `ldp` +
                // non-temporal `stnp`; other sizes fall through to the 8B loop.
                let prefix = [
                    enc::rri12(0xf100_0000, enc::ZR, count, 16),
                    enc::b_cond(enc::EQ, 5), // 1 -> 6
                    enc::rri12(0xf100_0000, enc::ZR, count, 32),
                    enc::b_cond(enc::NE, 6), // 3 -> 9 (ordinary copy)
                    pair_word(0xa940_0000, source, 2),
                    pair_word(0xa800_0000, destination, 2),
                    pair_word(0xa940_0000, source, 0),
                    pair_word(0xa800_0000, destination, 0),
                    0x1400_0012, // 8 -> 26 (end)
                ];
                let mut bytes = enc::to_bytes(&prefix);
                bytes.extend(enc::to_bytes(&words));
                bytes
            } else {
                enc::to_bytes(&words)
            };
            (
                bytes,
                3,
                MemEff::CopyBytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                    count_operand: 2,
                },
            )
        }
        Kind::VectorCopyBytes => {
            let [source, destination, count, cursor, byte] = match request_registers::<5>(
                physical,
                alternative,
                Fam::VectorCopyBytes,
                operands,
                3,
            ) {
                Ok(regs) => regs,
                Err(error) => return Some(Err(error)),
            };
            let words = encode_vector_copy_bytes_words(source, destination, count, cursor, byte);
            let mut encoded = match nzcv_effects_encoding(
                physical,
                operands,
                enc::to_bytes(&words),
                3,
                MemEff::CopyBytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                    count_operand: 2,
                },
            ) {
                Ok(encoded) => encoded,
                Err(error) => return Some(Err(error)),
            };
            let clobbers = &mut encoded.footprint.encoded.implicit_unit_clobbers;
            for name in ["q0", "q1", "q2", "q3"] {
                let Some(view) = physical.model().view_named(name) else {
                    return Some(Err(Error::EncodedFormMismatch));
                };
                clobbers.extend(view.units.iter().copied());
            }
            if !clobbers.is_sorted() {
                clobbers.sort_unstable();
            }
            clobbers.dedup();
            return Some(Ok(encoded));
        }
        Kind::ZeroBytes => {
            let [destination, count, cursor] =
                match request_registers::<3>(physical, alternative, Fam::ZeroBytes, operands, 2) {
                    Ok(regs) => regs,
                    Err(error) => return Some(Err(error)),
                };
            let words = encode_zero_bytes_words(destination, count, cursor);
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
            let [lb, lc, rb, rc, cursor, lbyte, rbyte, result_register] = match request_registers::<8>(
                physical,
                alternative,
                Fam::CompareByteSequences,
                operands,
                4,
            ) {
                Ok(regs) => regs,
                Err(error) => return Some(Err(error)),
            };
            let plan = [
                (None, Step::Zero(cursor)),
                (None, Step::Zero(lbyte)),
                (None, Step::Zero(rbyte)),
                (None, Step::Zero(result_register)),
                (None, Step::CmpReg(lc, rc)),
                (None, Step::BCond(enc::NE, CmpLabel::Done)),
                (None, Step::Cbz(lc, CmpLabel::Equal)),
                (Some(CmpLabel::Loop), Step::LdrbReg(lbyte, lb, cursor)),
                (None, Step::LdrbReg(rbyte, rb, cursor)),
                (None, Step::CmpReg(lbyte, rbyte)),
                (None, Step::BCond(enc::NE, CmpLabel::Done)),
                (None, Step::AddImm(cursor, cursor, 1)),
                (None, Step::CmpReg(cursor, lc)),
                (None, Step::BCond(enc::NE, CmpLabel::Loop)),
                (Some(CmpLabel::Equal), Step::One(result_register)),
                (Some(CmpLabel::Done), Step::Zero(cursor)),
            ];
            let bytes = match plan_words::assemble(&plan) {
                Ok(assembled) => assembled,
                Err(error) => return Some(Err(error)),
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
                Ok(regs) => regs,
                Err(error) => return Some(Err(error)),
            };
            let bytes = match plan_words::assemble(&scan_layout(predicate, regs)) {
                Ok(assembled) => assembled,
                Err(error) => return Some(Err(error)),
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
                Ok(regs) => regs,
                Err(error) => return Some(Err(error)),
            };
            let mut words = enc::WordBuf::<48>::new();
            if load {
                let [address, codec, _cursor, count, _byte, result] = regs;
                let slow_steps = codec_plan(true, regs, CodecStep::Compare(regs[2], regs[3]));
                let slow_len = slow_steps.len() as i32;
                // Fast paths for canonical LE 8-byte (signed or unsigned) and
                // unsigned 4/2/1-byte loads; 4/2/1 check full `codec` (not just
                // `count`) so signed or big-endian codecs fall into `slow_steps`.
                words.extend_slice(&[
                    enc::ubfm(true, count, codec, 0, 7), // 0: count = codec & 0xff
                    enc::cmp_imm(true, count, 8),        // 1: count == 8?
                    enc::b_cond(enc::NE, 3),             // 2: if != 8 -> check 4 (5)
                    enc::ldst_imm(0xf940_0000, result, address, 0), // 3: ldr result, [address]
                    enc::b(13 + slow_len),               // 4: -> done (17 + slow_len)
                    // check_u4 (5):
                    enc::cmp_imm(true, codec, 4), // 5: codec == 4 (u32 LE)?
                    enc::b_cond(enc::NE, 3),      // 6: -> check u2 (9)
                    enc::ldst_imm(0xb940_0000, result, address, 0), // 7: ldr w(result), [address]
                    enc::b(9 + slow_len),         // 8: -> done
                    // check_u2 (9):
                    enc::cmp_imm(true, codec, 2), // 9: codec == 2 (u16 LE)?
                    enc::b_cond(enc::NE, 3),      // 10: -> check u1 (13)
                    enc::ldst_imm(0x7940_0000, result, address, 0), // 11: ldrh w(result), [address]
                    enc::b(5 + slow_len),         // 12: -> done
                    // check_u1 (13):
                    enc::cmp_imm(true, codec, 1), // 13: codec == 1 (u8)?
                    enc::b_cond(enc::NE, 3),      // 14: -> slow (17)
                    enc::ldst_imm(0x3940_0000, result, address, 0), // 15: ldrb w(result), [address]
                    enc::b(1 + slow_len),         // 16: -> done (17 + slow_len)
                ]);
                for (instruction_word_index, step) in slow_steps.into_iter().enumerate() {
                    match encode_codec_word(step, instruction_word_index) {
                        Ok(word) => words.push(word),
                        Err(error) => return Some(Err(error)),
                    }
                }
            } else {
                let [address, codec, value, _cursor, count, _payload] = regs;
                let slow_steps = codec_plan(false, regs, CodecStep::Compare(regs[2], regs[3]));
                let slow_len = slow_steps.len() as i32;
                // Fast paths for canonical LE 8/4/2/1-byte stores (CB-01).
                words.extend_slice(&[
                    enc::ubfm(true, count, codec, 0, 7), // 0: count = codec & 0xff
                    enc::cmp_imm(true, count, 8),        // 1: count == 8?
                    enc::b_cond(enc::NE, 3),             // 2: -> check 4 (5)
                    enc::ldst_imm(0xf900_0000, value, address, 0), // 3: str value, [address]
                    enc::b(13 + slow_len),               // 4: -> done (17 + slow_len)
                    // check 4 (5):
                    enc::cmp_imm(true, count, 4),                  // 5
                    enc::b_cond(enc::NE, 3),                       // 6: -> check 2 (9)
                    enc::ldst_imm(0xb900_0000, value, address, 0), // 7: str w(value), [address]
                    enc::b(9 + slow_len),                          // 8: -> done
                    // check 2 (9):
                    enc::cmp_imm(true, count, 2),                  // 9
                    enc::b_cond(enc::NE, 3),                       // 10: -> check 1 (13)
                    enc::ldst_imm(0x7900_0000, value, address, 0), // 11: strh w(value), [address]
                    enc::b(5 + slow_len),                          // 12: -> done
                    // check 1 (13):
                    enc::cmp_imm(true, count, 1),                  // 13
                    enc::b_cond(enc::NE, 3),                       // 14: -> slow (17)
                    enc::ldst_imm(0x3900_0000, value, address, 0), // 15: strb w(value), [address]
                    enc::b(1 + slow_len),                          // 16: -> done
                ]);
                for (instruction_word_index, step) in slow_steps.into_iter().enumerate() {
                    match encode_codec_word(step, instruction_word_index) {
                        Ok(word) => words.push(word),
                        Err(error) => return Some(Err(error)),
                    }
                }
            }
            let bytes = words.into_bytes();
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
    Some(nzcv_effects_encoding(physical, operands, bytes, reads, mem))
}

pub(crate) const fn ldp_q_imm(rt1: u8, rt2: u8, rn: u8, imm7: u32) -> u32 {
    0xad40_0000 | ((imm7 & 0x7f) << 15) | ((rt2 as u32) << 10) | ((rn as u32) << 5) | (rt1 as u32)
}

pub(crate) const fn stp_q_imm(rt1: u8, rt2: u8, rn: u8, imm7: u32) -> u32 {
    0xad00_0000 | ((imm7 & 0x7f) << 15) | ((rt2 as u32) << 10) | ((rn as u32) << 5) | (rt1 as u32)
}

/// Canonical 44-word (176-byte) runtime-count AArch64 NEON `VectorCopyBytes`
/// sequence. Shared between selected-form emission and post-allocation
/// constant-count specialization so the byte check stays exact.
pub(crate) const fn encode_vector_copy_bytes_words(
    source: u8,
    destination: u8,
    count: u8,
    cursor: u8,
    scratch: u8,
) -> [u32; 44] {
    let ldur_q0_neg16 = 0x3cc0_0000 | (0x1f0_u32 << 12) | ((scratch as u32) << 5);
    let stur_q0_neg16 = 0x3c80_0000 | (0x1f0_u32 << 12) | ((scratch as u32) << 5);
    // 64-byte NEON pair loop (2x ldp/stp q) followed by 32-byte, 16-byte,
    // 8-byte, and 1-byte tails. Preserves source, destination, count; clobbers nzcv and q0..q3.
    [
        enc::movz(cursor, 64, 0),    //  0: cur = 64
        enc::cmp_reg(cursor, count), //  1: cur vs count
        enc::b_cond(enc::HI, 11),    //  2: if cur > count -> check32 (13)
        // loop64 (3):
        enc::rrr(0x8b00_0000, scratch, source, cursor), //  3: add byte, src, cur
        ldp_q_imm(0, 1, scratch, 0x7c),                 //  4: ldp q0, q1, [byte, #-64]
        ldp_q_imm(2, 3, scratch, 0x7e),                 //  5: ldp q2, q3, [byte, #-32]
        enc::rrr(0x8b00_0000, scratch, destination, cursor), //  6: add byte, dst, cur
        stp_q_imm(0, 1, scratch, 0x7c),                 //  7: stp q0, q1, [byte, #-64]
        stp_q_imm(2, 3, scratch, 0x7e),                 //  8: stp q2, q3, [byte, #-32]
        enc::rri12(0xb100_0000, cursor, cursor, 64),    //  9: adds cur, cur, #64
        enc::b_cond(enc::HS, 3),                        // 10: b.cs check32 (13) on u64 wrap
        enc::cmp_reg(cursor, count),                    // 11: cur vs count
        enc::b_cond(enc::LS, -9),                       // 12: if cur <= count -> loop64 (3)
        // check32 (13): cur == off + 64
        enc::rri12(0xd100_0000, cursor, cursor, 32), // 13: cur = off + 32
        enc::cmp_reg(cursor, count),                 // 14: cur vs count
        enc::b_cond(enc::HI, 6),                     // 15: if cur > count -> check16 (21)
        enc::rrr(0x8b00_0000, scratch, source, cursor), // 16: add byte, src, cur
        ldp_q_imm(0, 1, scratch, 0x7e),              // 17: ldp q0, q1, [byte, #-32]
        enc::rrr(0x8b00_0000, scratch, destination, cursor), // 18: add byte, dst, cur
        stp_q_imm(0, 1, scratch, 0x7e),              // 19: stp q0, q1, [byte, #-32]
        enc::rri12(0x9100_0000, cursor, cursor, 32), // 20: cur = (off + 32) + 32
        // check16 (21): cur == off + 32
        enc::rri12(0xd100_0000, cursor, cursor, 16), // 21: cur = off + 16
        enc::cmp_reg(cursor, count),                 // 22: cur vs count
        enc::b_cond(enc::HI, 6),                     // 23: if cur > count -> check8 (29)
        enc::rrr(0x8b00_0000, scratch, source, cursor), // 24: add byte, src, cur
        ldur_q0_neg16,                               // 25: ldur q0, [byte, #-16]
        enc::rrr(0x8b00_0000, scratch, destination, cursor), // 26: add byte, dst, cur
        stur_q0_neg16,                               // 27: stur q0, [byte, #-16]
        enc::rri12(0x9100_0000, cursor, cursor, 16), // 28: cur = (off + 16) + 16
        // check8 (29): cur == off + 16
        enc::rri12(0xd100_0000, cursor, cursor, 8), // 29: cur = off + 8
        enc::cmp_reg(cursor, count),                // 30: cur vs count
        enc::b_cond(enc::HI, 5),                    // 31: if cur > count -> check1 (36)
        enc::rri12(0xd100_0000, cursor, cursor, 8), // 32: cur = off
        enc::rrr(0xf860_6800, scratch, source, cursor), // 33: ldr byte, [src, cur]
        enc::rrr(0xf820_6800, scratch, destination, cursor), // 34: str byte, [dst, cur]
        enc::rri12(0x9100_0000, cursor, cursor, 16), // 35: cur = (off + 8) + 8
        // check1 (36): cur == off + 8
        enc::rri12(0xd100_0000, cursor, cursor, 8), // 36: cur = off
        enc::cmp_reg(cursor, count),                // 37: cur vs count
        enc::b_cond(enc::EQ, 6),                    // 38: if cur == count -> done (44)
        // byte_loop (39):
        enc::rrr(0x3860_6800, scratch, source, cursor), // 39: ldrb byte, [src, cur]
        enc::rrr(0x3820_6800, scratch, destination, cursor), // 40: strb byte, [dst, cur]
        enc::rri12(0x9100_0000, cursor, cursor, 1),     // 41: cur += 1
        enc::cmp_reg(cursor, count),                    // 42: cur vs count
        enc::b_cond(enc::NE, -4),                       // 43: if cur != count -> byte_loop (39)
    ]
}

/// Canonical 31-word (124-byte) AArch64 scalar `ZeroBytes` loop (`stp xzr, xzr`
/// 32-byte loop + 16/8/1-byte tails). Preserves `destination` and `count`; clobbers
/// only `cursor` and `nzcv` (no vector registers touched).
pub(super) fn encode_zero_bytes_words(destination: u8, count: u8, cursor: u8) -> [u32; 31] {
    let stp_xzr_neg32 = 0xa900_0000 | (0x7c_u32 << 15) | (31 << 10) | ((cursor as u32) << 5) | 31;
    let stp_xzr_neg16 = 0xa900_0000 | (0x7e_u32 << 15) | (31 << 10) | ((cursor as u32) << 5) | 31;
    [
        enc::movz(cursor, 32, 0),    // 0: cur = 32
        enc::cmp_reg(cursor, count), // 1: cur vs count
        enc::b_cond(enc::HI, 9),     // 2: if cur > count -> check16 (11)
        // loop32 (3):
        enc::rrr(0x8b00_0000, cursor, cursor, destination), // 3: add cur, cur, dst
        stp_xzr_neg32,                                      // 4: stp xzr, xzr, [cur, #-32]
        stp_xzr_neg16,                                      // 5: stp xzr, xzr, [cur, #-16]
        enc::rrr(0xcb00_0000, cursor, cursor, destination), // 6: sub cur, cur, dst
        // `adds` + `b.cs` catches u64 wraparound when `count` is near
        // `u64::MAX` so `cur <= count` cannot loop forever.
        enc::rri12(0xb100_0000, cursor, cursor, 32), // 7: adds cur, cur, #32
        enc::b_cond(enc::HS, 3),                     // 8: b.cs check16 (11) on u64 wrap
        enc::cmp_reg(cursor, count),                 // 9: cur vs count
        enc::b_cond(enc::LS, -7),                    // 10: if cur <= count -> loop32 (3)
        // check16 (11): cur == off + 32
        enc::rri12(0xd100_0000, cursor, cursor, 16), // 11: cur = off + 16
        enc::cmp_reg(cursor, count),                 // 12: cur vs count
        enc::b_cond(enc::HI, 5),                     // 13: if cur > count -> check8 (18)
        enc::rrr(0x8b00_0000, cursor, cursor, destination), // 14: add cur, cur, dst
        stp_xzr_neg16,                               // 15: stp xzr, xzr, [cur, #-16]
        enc::rrr(0xcb00_0000, cursor, cursor, destination), // 16: sub cur, cur, dst
        enc::rri12(0x9100_0000, cursor, cursor, 16), // 17: cur = (off + 16) + 16
        // check8 (18): cur == off + 16
        enc::rri12(0xd100_0000, cursor, cursor, 8), // 18: cur = off + 8
        enc::cmp_reg(cursor, count),                // 19: cur vs count
        enc::b_cond(enc::HI, 4),                    // 20: if cur > count -> check1 (24)
        enc::rri12(0xd100_0000, cursor, cursor, 8), // 21: cur = off
        enc::rrr(0xf820_6800, enc::ZR, destination, cursor), // 22: str xzr, [dst, cur]
        enc::rri12(0x9100_0000, cursor, cursor, 16), // 23: cur = (off + 8) + 8
        // check1 (24): cur == off + 8
        enc::rri12(0xd100_0000, cursor, cursor, 8), // 24: cur = off
        enc::cmp_reg(cursor, count),                // 25: cur vs count
        enc::b_cond(enc::EQ, 5),                    // 26: if cur == count -> done (31)
        // byte_loop (27):
        enc::rrr(0x3820_6800, enc::ZR, destination, cursor), // 27: strb wzr, [dst, cur]
        enc::rri12(0x9100_0000, cursor, cursor, 1),          // 28: cur += 1
        enc::cmp_reg(cursor, count),                         // 29: cur vs count
        enc::b_cond(enc::NE, -3), // 30: if cur != count -> byte_loop (27)
    ]
}
