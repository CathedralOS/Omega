// Encodes 128-bit register-to-register XMM arithmetic, bitwise, comparison,
// reduction, lane-shift, FMA, and baseline SSE selected forms.

use super::super::request_validation::byte_loop_registers as loop_regs;
use super::{
    Error, Family, Fast, FloatLanes, Insn, Kind, MINMAX_LEN, MachineAlternativeKey, MemEff,
    PackedSpec, RegisterViewId, Trap, ValidatedPhysicalRegisterModel, carryless_fold, check_alt,
    fast_shuffle_reg, float_minmax_num_insns, mem_spec, pure_spec, resolve_gpr, resolve_xmm,
    signed_word_distance, table_lookup_2_u8x16_seq, table_selectors, width_changes,
};
use calling_conventions::MachineRegister;
use selected_instructions::instructions::{SseIntegerOp, SseUnaryOp};

fn sse_binary(operation: SseIntegerOp, destination_xmm: u8, source_xmm: u8) -> Insn {
    match operation {
        SseIntegerOp::AddBytesUnsignedSaturating => Insn::AddBytesUnsignedSaturating {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::SubBytesUnsignedSaturating => Insn::SubBytesUnsignedSaturating {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::AddWordsSignedSaturating => Insn::AddWordsSignedSaturating {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::SubWordsSignedSaturating => Insn::SubWordsSignedSaturating {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::AddBytes => Insn::AddBytes {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::SubBytes => Insn::SubBytes {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::AddWords => Insn::AddWords {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::SubWords => Insn::SubWords {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MulLowWords => Insn::MulLowWords {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::AddDoublewords => Insn::AddDoublewords {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::SubDoublewords => Insn::SubDoublewords {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MulLowDoublewords => Insn::MulLowDoublewords {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::And => Insn::BitwiseAndPacked {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::Or => Insn::BitwiseOrPacked {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::Xor => Insn::XorPacked {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::AddFloat32 => Insn::AddFloat32 {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::SubFloat32 => Insn::SubFloat32 {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MulFloat32 => Insn::MulFloat32 {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::UnpackLowQuadwords => Insn::UnpackLowQuadwords {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::SadUnsignedBytes => Insn::SadUnsignedBytes {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MinBytesUnsigned => Insn::MinBytesUnsigned {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MaxBytesUnsigned => Insn::MaxBytesUnsigned {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MinWordsSigned => Insn::MinWordsSigned {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MaxWordsSigned => Insn::MaxWordsSigned {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MinWordsUnsigned => Insn::MinWordsUnsigned {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MaxWordsUnsigned => Insn::MaxWordsUnsigned {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MinDoublewordsSigned => Insn::MinDoublewordsSigned {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MaxDoublewordsSigned => Insn::MaxDoublewordsSigned {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MinDoublewordsUnsigned => Insn::MinDoublewordsUnsigned {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MaxDoublewordsUnsigned => Insn::MaxDoublewordsUnsigned {
            destination_xmm,
            source_xmm,
        },
    }
}

fn sse_unary(operation: SseUnaryOp, destination_xmm: u8, source_xmm: u8) -> Insn {
    match operation {
        SseUnaryOp::SplatFloat32 => Insn::ShuffleDoublewords {
            destination_xmm,
            source_xmm,
            control: 0,
        },
        SseUnaryOp::AbsWords => Insn::AbsWordsSigned {
            destination_xmm,
            source_xmm,
        },
        SseUnaryOp::AbsDoublewords => Insn::AbsDoublewordsSigned {
            destination_xmm,
            source_xmm,
        },
        SseUnaryOp::SignExtendWordsToDoublewords => Insn::SignExtendWordsToDoublewords {
            destination_xmm,
            source_xmm,
        },
        SseUnaryOp::ZeroExtendBytesToWords => Insn::ZeroExtendBytesToWords {
            destination_xmm,
            source_xmm,
        },
        SseUnaryOp::ZeroExtendBytesToDoublewords => Insn::ZeroExtendBytesToDoublewords {
            destination_xmm,
            source_xmm,
        },
    }
}

pub(super) fn spec(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<PackedSpec, Error> {
    const BINARY_MEM: MemEff = MemEff::PackedBinary16BytesV1 {
        left_pointer_operand: 0,
        right_pointer_operand: 1,
        destination_pointer_operand: 2,
    };
    const XMM01: &[MachineRegister] = &[MachineRegister::X86Xmm(0), MachineRegister::X86Xmm(1)];

    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    match kind {
        Kind::PackedClmulStepU64x2Reg => {
            check_alt(physical, alternative, Family::PackedClmulStepU64x2Reg)?;
            let &[left, right, result] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let left = resolve_xmm(physical, left)?;
            let right = resolve_xmm(physical, right)?;
            let result = resolve_xmm(physical, result)?;
            if result == left || result == right {
                return Err(Error::EncodedFormMismatch);
            }
            let scratch = u8::from(result == 0);
            let mut spec = pure_spec(
                carryless_fold(left, right, result, scratch).to_vec(),
                operands,
                2,
            );
            spec.clobbers = XMM01;
            Ok(spec)
        }
        Kind::PackedClmulXorU64x2Reg => {
            check_alt(physical, alternative, Family::PackedClmulXorU64x2Reg)?;
            let &[left_id, right_id, xor_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (left, right, third, destination) = (
                resolve_xmm(physical, left_id)?,
                resolve_xmm(physical, right_id)?,
                resolve_xmm(physical, xor_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let mut scratches = (0_u8..6).filter(|&candidate| {
                candidate != left
                    && candidate != right
                    && candidate != third
                    && candidate != destination
            });
            let s0 = scratches
                .next()
                .expect("six candidates minus at most four operands");
            let s1 = scratches
                .next()
                .expect("six candidates minus at most four operands");
            let insns = vec![
                Insn::Vpclmulqdq {
                    destination_xmm: s0,
                    left_xmm: left,
                    right_xmm: right,
                    high: false,
                },
                Insn::Vpclmulqdq {
                    destination_xmm: s1,
                    left_xmm: left,
                    right_xmm: right,
                    high: true,
                },
                Insn::Vpxor {
                    destination_xmm: s0,
                    left_xmm: s0,
                    right_xmm: s1,
                },
                Insn::Vpxor {
                    destination_xmm: destination,
                    left_xmm: s0,
                    right_xmm: third,
                },
            ];
            let mut spec = pure_spec(insns, operands, 3);
            spec.clobbers = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
                MachineRegister::X86Xmm(4),
                MachineRegister::X86Xmm(5),
            ];
            Ok(spec)
        }
        Kind::PackedBitSelectI16x8Reg => {
            check_alt(physical, alternative, Family::PackedBitSelectI16x8Reg)?;
            let &[mask_id, if_true_id, if_false_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (mask, when_true, when_false, destination) = (
                resolve_xmm(physical, mask_id)?,
                resolve_xmm(physical, if_true_id)?,
                resolve_xmm(physical, if_false_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let scratch = (0_u8..5)
                .find(|&candidate| {
                    candidate != mask
                        && candidate != when_true
                        && candidate != when_false
                        && candidate != destination
                })
                .expect("five candidates minus at most four operands");
            let insns = vec![
                Insn::Vpand {
                    destination_xmm: scratch,
                    left_xmm: mask,
                    right_xmm: when_true,
                },
                Insn::Vpandn {
                    destination_xmm: destination,
                    left_xmm: mask,
                    right_xmm: when_false,
                },
                Insn::Vpor {
                    destination_xmm: destination,
                    left_xmm: scratch,
                    right_xmm: destination,
                },
            ];
            let mut spec = pure_spec(insns, operands, 3);
            spec.clobbers = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
                MachineRegister::X86Xmm(4),
            ];
            Ok(spec)
        }
        Kind::PackedShuffleGeneralI16x8Reg { lanes } => {
            if lanes.iter().any(|&lane| lane >= 16) {
                return Err(Error::EncodedFormMismatch);
            }
            check_alt(physical, alternative, Family::PackedShuffleGeneralI16x8Reg)?;
            let &[in0_id, in1_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (in0, in1, destination) = (
                resolve_xmm(physical, in0_id)?,
                resolve_xmm(physical, in1_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            if destination == in0 || destination == in1 {
                return Err(Error::EncodedFormMismatch);
            }
            let mut insns = Vec::with_capacity(17);
            insns.push(Insn::Vpxor {
                destination_xmm: destination,
                left_xmm: destination,
                right_xmm: destination,
            });
            for (dst_lane, &src_lane) in lanes.iter().enumerate() {
                insns.push(Insn::Vpextrw {
                    destination_gpr: 0,
                    source_xmm: if src_lane >= 8 { in1 } else { in0 },
                    lane: src_lane & 7,
                });
                insns.push(Insn::Vpinsrw {
                    destination_xmm: destination,
                    source_xmm: destination,
                    source_gpr: 0,
                    lane: dst_lane as u8,
                });
            }
            let mut spec = pure_spec(insns, operands, 2);
            spec.clobbers = &[MachineRegister::X86Rax];
            Ok(spec)
        }
        Kind::PackedWidenI16x4ToI32x4Reg
        | Kind::PackedWidenLowI16x8ToI32x4Reg
        | Kind::PackedWidenHighI16x8ToI32x4Reg
        | Kind::PackedWidenDupU8x4ToI16x8Reg
        | Kind::PackedNarrowI32x4ToI16x4SaturatingReg
        | Kind::PackedPackI32x4PairToI16x8SaturatingReg
        | Kind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
        | Kind::PackedNarrowPairI16x8ToU8x16SaturatingReg
        | Kind::PackedRoundingShiftRightArithmeticI32x4Reg { .. } => {
            width_changes::register(physical, kind, alternative, operands)
        }
        Kind::PackedAbsDiffI16x8Reg => {
            check_alt(physical, alternative, Family::PackedAbsDiffI16x8Reg)?;
            let &[left, right, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (left, right, destination) = (
                resolve_xmm(physical, left)?,
                resolve_xmm(physical, right)?,
                resolve_xmm(physical, destination)?,
            );
            let scratch = (0..4)
                .find(|&candidate| {
                    candidate != left && candidate != right && candidate != destination
                })
                .expect("four candidates minus at most three operands");
            let mut spec = pure_spec(
                signed_word_distance(left, right, destination, scratch).to_vec(),
                operands,
                2,
            );
            spec.clobbers = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
            ];
            Ok(spec)
        }
        Kind::PackedWidenAddU8x8ToI16x8Reg | Kind::PackedWidenAddHighU8x16ToI16x8Reg => {
            let is_high = matches!(kind, Kind::PackedWidenAddHighU8x16ToI16x8Reg);
            check_alt(
                physical,
                alternative,
                if is_high {
                    Family::PackedWidenAddHighU8x16ToI16x8Reg
                } else {
                    Family::PackedWidenAddU8x8ToI16x8Reg
                },
            )?;
            let &[left, right, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (left, right, destination) = (
                resolve_xmm(physical, left)?,
                resolve_xmm(physical, right)?,
                resolve_xmm(physical, destination)?,
            );
            let scratch = (0..4)
                .find(|&candidate| {
                    candidate != left && candidate != right && candidate != destination
                })
                .expect("four candidates minus at most three operands");
            let mut insns = Vec::with_capacity(if is_high { 5 } else { 3 });
            let (first_dst, first_src, second_dst, second_src) = if destination != right {
                (destination, left, scratch, right)
            } else {
                (scratch, left, destination, right)
            };
            if is_high {
                insns.push(Insn::Vpunpckhqdq {
                    destination_xmm: first_dst,
                    left_xmm: first_src,
                    right_xmm: first_src,
                });
                insns.push(Insn::Vpmovzxbw {
                    destination_xmm: first_dst,
                    source_xmm: first_dst,
                });
                insns.push(Insn::Vpunpckhqdq {
                    destination_xmm: second_dst,
                    left_xmm: second_src,
                    right_xmm: second_src,
                });
                insns.push(Insn::Vpmovzxbw {
                    destination_xmm: second_dst,
                    source_xmm: second_dst,
                });
            } else {
                insns.push(Insn::Vpmovzxbw {
                    destination_xmm: first_dst,
                    source_xmm: first_src,
                });
                insns.push(Insn::Vpmovzxbw {
                    destination_xmm: second_dst,
                    source_xmm: second_src,
                });
            }
            insns.push(Insn::Vpaddw {
                destination_xmm: destination,
                left_xmm: first_dst,
                right_xmm: second_dst,
            });
            let mut spec = pure_spec(insns, operands, 2);
            spec.clobbers = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
            ];
            Ok(spec)
        }
        Kind::PackedWidenMulU8x8ToU16x8Reg => {
            check_alt(physical, alternative, Family::PackedWidenMulU8x8ToU16x8Reg)?;
            let &[left, right, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (left, right, destination) = (
                resolve_xmm(physical, left)?,
                resolve_xmm(physical, right)?,
                resolve_xmm(physical, destination)?,
            );
            let zero = (0..4)
                .find(|&candidate| {
                    candidate != left && candidate != right && candidate != destination
                })
                .expect("four candidates minus at most three operands");
            let insns = if left == right {
                vec![
                    Insn::Vpxor {
                        destination_xmm: zero,
                        left_xmm: zero,
                        right_xmm: zero,
                    },
                    Insn::Vpunpcklbw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: zero,
                    },
                    Insn::Vpmullw {
                        destination_xmm: destination,
                        left_xmm: destination,
                        right_xmm: destination,
                    },
                ]
            } else {
                let (first_src, second_src) = if destination != right {
                    (left, right)
                } else {
                    (right, left)
                };
                vec![
                    Insn::Vpxor {
                        destination_xmm: zero,
                        left_xmm: zero,
                        right_xmm: zero,
                    },
                    Insn::Vpunpcklbw {
                        destination_xmm: destination,
                        left_xmm: first_src,
                        right_xmm: zero,
                    },
                    Insn::Vpunpcklbw {
                        destination_xmm: zero,
                        left_xmm: second_src,
                        right_xmm: zero,
                    },
                    Insn::Vpmullw {
                        destination_xmm: destination,
                        left_xmm: destination,
                        right_xmm: zero,
                    },
                ]
            };
            let mut spec = pure_spec(insns, operands, 2);
            spec.clobbers = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
            ];
            Ok(spec)
        }
        Kind::PackedWidenMulAddU8x8ToU16x8Reg => {
            check_alt(
                physical,
                alternative,
                Family::PackedWidenMulAddU8x8ToU16x8Reg,
            )?;
            let &[a_id, b_id, c_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (first, second, third, destination) = (
                resolve_xmm(physical, a_id)?,
                resolve_xmm(physical, b_id)?,
                resolve_xmm(physical, c_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let insns = if first == second {
                let zero = (0..4)
                    .find(|&cand| cand != first && cand != third)
                    .expect("four candidates minus at most two distinct regs");
                vec![
                    Insn::Vpxor {
                        destination_xmm: zero,
                        left_xmm: zero,
                        right_xmm: zero,
                    },
                    Insn::Vpunpcklbw {
                        destination_xmm: zero,
                        left_xmm: first,
                        right_xmm: zero,
                    },
                    Insn::Vpmullw {
                        destination_xmm: zero,
                        left_xmm: zero,
                        right_xmm: zero,
                    },
                    Insn::Vpaddw {
                        destination_xmm: destination,
                        left_xmm: third,
                        right_xmm: zero,
                    },
                ]
            } else {
                let zero = (0..4)
                    .find(|&cand| cand != first && cand != second && cand != third)
                    .expect("four candidates minus at most three inputs");
                let t1 = (0..4)
                    .find(|&cand| cand != zero && cand != first && cand != second && cand != third)
                    .or_else(|| {
                        (0..4).find(|&cand| cand != zero && cand != second && cand != third)
                    })
                    .expect("four candidates minus at most three distinct regs");
                vec![
                    Insn::Vpxor {
                        destination_xmm: zero,
                        left_xmm: zero,
                        right_xmm: zero,
                    },
                    Insn::Vpunpcklbw {
                        destination_xmm: t1,
                        left_xmm: first,
                        right_xmm: zero,
                    },
                    Insn::Vpunpcklbw {
                        destination_xmm: zero,
                        left_xmm: second,
                        right_xmm: zero,
                    },
                    Insn::Vpmullw {
                        destination_xmm: t1,
                        left_xmm: t1,
                        right_xmm: zero,
                    },
                    Insn::Vpaddw {
                        destination_xmm: destination,
                        left_xmm: third,
                        right_xmm: t1,
                    },
                ]
            };
            let mut spec = pure_spec(insns, operands, 3);
            spec.clobbers = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
            ];
            Ok(spec)
        }
        Kind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { count } => {
            if count > 8 {
                return Err(Error::EncodedFormMismatch);
            }
            check_alt(
                physical,
                alternative,
                Family::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg,
            )?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (source, destination) = (
                resolve_xmm(physical, src_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let bias = (0..4)
                .find(|&cand| cand != source && cand != destination)
                .expect("four candidates minus at most two operands");
            let scratch = (0..4)
                .find(|&cand| cand != source && cand != destination && cand != bias)
                .expect("four candidates minus at most three registers");
            let mut insns = Vec::with_capacity(if count <= 1 { 5 } else { 6 });
            insns.push(Insn::Vpcmpeqw {
                destination_xmm: bias,
                left_xmm: bias,
                right_xmm: bias,
            });
            if count == 0 {
                // Clamp u16 lanes to [0, 255] via saturating add 0xFF00 then sub 0xFF00.
                insns.push(Insn::VpsllwImm {
                    destination_xmm: bias,
                    source_xmm: bias,
                    count: 8,
                });
                insns.push(Insn::Vpaddusw {
                    destination_xmm: scratch,
                    left_xmm: source,
                    right_xmm: bias,
                });
                insns.push(Insn::Vpsubw {
                    destination_xmm: scratch,
                    left_xmm: scratch,
                    right_xmm: bias,
                });
            } else {
                // Materialize 1 << (count - 1) in all 8 u16 lanes, saturating-add, logical-shift.
                insns.push(Insn::VpsrlwImm {
                    destination_xmm: bias,
                    source_xmm: bias,
                    count: 15,
                });
                if count > 1 {
                    insns.push(Insn::VpsllwImm {
                        destination_xmm: bias,
                        source_xmm: bias,
                        count: count - 1,
                    });
                }
                insns.push(Insn::Vpaddusw {
                    destination_xmm: scratch,
                    left_xmm: source,
                    right_xmm: bias,
                });
                insns.push(Insn::VpsrlwImm {
                    destination_xmm: scratch,
                    source_xmm: scratch,
                    count,
                });
            }
            insns.push(Insn::Vpackuswb {
                destination_xmm: destination,
                left_xmm: scratch,
                right_xmm: scratch,
            });
            let mut spec = pure_spec(insns, operands, 1);
            spec.clobbers = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
            ];
            Ok(spec)
        }
        Kind::PackedMulAddI16x8Reg | Kind::PackedMulSubI16x8Reg => {
            let is_sub = matches!(kind, Kind::PackedMulSubI16x8Reg);
            check_alt(
                physical,
                alternative,
                if is_sub {
                    Family::PackedMulSubI16x8Reg
                } else {
                    Family::PackedMulAddI16x8Reg
                },
            )?;
            let &[a_id, b_id, c_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (first, second, third, destination) = (
                resolve_xmm(physical, a_id)?,
                resolve_xmm(physical, b_id)?,
                resolve_xmm(physical, c_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let prod_reg = if destination != third {
                destination
            } else {
                (0..4)
                    .find(|&candidate| {
                        candidate != first && candidate != second && candidate != third
                    })
                    .expect("four candidates minus at most three distinct inputs when d == c")
            };
            let combine = if is_sub {
                Insn::Vpsubw {
                    destination_xmm: destination,
                    left_xmm: third,
                    right_xmm: prod_reg,
                }
            } else {
                Insn::Vpaddw {
                    destination_xmm: destination,
                    left_xmm: third,
                    right_xmm: prod_reg,
                }
            };
            let mut spec = pure_spec(
                vec![
                    Insn::Vpmullw {
                        destination_xmm: prod_reg,
                        left_xmm: first,
                        right_xmm: second,
                    },
                    combine,
                ],
                operands,
                3,
            );
            spec.clobbers = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
            ];
            Ok(spec)
        }
        Kind::PackedMulHighRoundScaleI16x8Reg => {
            check_alt(
                physical,
                alternative,
                Family::PackedMulHighRoundScaleI16x8Reg,
            )?;
            let &[left, right, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (left, right, destination) = (
                resolve_xmm(physical, left)?,
                resolve_xmm(physical, right)?,
                resolve_xmm(physical, destination)?,
            );
            let scratch = (0..4)
                .find(|&candidate| {
                    candidate != left && candidate != right && candidate != destination
                })
                .expect("four candidates minus at most three operands");
            // `vpmulhrsw` matches saturating Q15 (`sqrdmulh`) on every pair except
            // `(-32768, -32768)`, which wraps to `0x8000` and is the only input
            // pair that can produce `0x8000`. XORing with the `== 0x8000` mask
            // flips it to `0x7FFF` (+32767).
            let mut spec = pure_spec(
                vec![
                    Insn::Vpmulhrsw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Insn::Vpcmpeqw {
                        destination_xmm: scratch,
                        left_xmm: scratch,
                        right_xmm: scratch,
                    },
                    Insn::VpsllwImm {
                        destination_xmm: scratch,
                        source_xmm: scratch,
                        count: 15,
                    },
                    Insn::Vpcmpeqw {
                        destination_xmm: scratch,
                        left_xmm: destination,
                        right_xmm: scratch,
                    },
                    Insn::Vpxor {
                        destination_xmm: destination,
                        left_xmm: destination,
                        right_xmm: scratch,
                    },
                ],
                operands,
                2,
            );
            spec.clobbers = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
            ];
            Ok(spec)
        }
        Kind::PackedTblU8x16Reg => {
            check_alt(physical, alternative, Family::PackedTblU8x16Reg)?;
            let &[table, indices, result] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (table, indices, result) = (
                resolve_xmm(physical, table)?,
                resolve_xmm(physical, indices)?,
                resolve_xmm(physical, result)?,
            );
            if result == table || result == indices {
                return Err(Error::EncodedFormMismatch);
            }
            let selectors = table_selectors(result, indices);
            let mut instructions = Vec::with_capacity(selectors.len() + 1);
            instructions.extend(selectors);
            instructions.push(Insn::Vpshufb {
                destination_xmm: result,
                left_xmm: table,
                right_xmm: result,
            });
            Ok(pure_spec(instructions, operands, 2))
        }
        Kind::PackedSanitizeTblIndicesU8x16Reg => {
            check_alt(
                physical,
                alternative,
                Family::PackedSanitizeTblIndicesU8x16Reg,
            )?;
            let &[indices, result] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (indices, result) = (
                resolve_xmm(physical, indices)?,
                resolve_xmm(physical, result)?,
            );
            if result == indices {
                return Err(Error::EncodedFormMismatch);
            }
            Ok(pure_spec(
                Vec::from(table_selectors(result, indices)),
                operands,
                1,
            ))
        }
        Kind::PackedTblU8x16RawReg => {
            check_alt(physical, alternative, Family::PackedTblU8x16RawReg)?;
            let &[table, indices, result] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (table, indices, result) = (
                resolve_xmm(physical, table)?,
                resolve_xmm(physical, indices)?,
                resolve_xmm(physical, result)?,
            );
            Ok(pure_spec(
                vec![Insn::Vpshufb {
                    destination_xmm: result,
                    left_xmm: table,
                    right_xmm: indices,
                }],
                operands,
                2,
            ))
        }
        Kind::PackedMulHighRoundScaleI16x8RawReg => {
            check_alt(
                physical,
                alternative,
                Family::PackedMulHighRoundScaleI16x8RawReg,
            )?;
            let &[left, right, result] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (left, right, result) = (
                resolve_xmm(physical, left)?,
                resolve_xmm(physical, right)?,
                resolve_xmm(physical, result)?,
            );
            Ok(pure_spec(
                vec![Insn::Vpmulhrsw {
                    destination_xmm: result,
                    left_xmm: left,
                    right_xmm: right,
                }],
                operands,
                2,
            ))
        }
        Kind::PackedTableLookup2U8x16Reg => {
            const CLOBBERS: &[MachineRegister] = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
                MachineRegister::X86Xmm(4),
                MachineRegister::X86Xmm(5),
            ];
            check_alt(physical, alternative, Family::PackedTableLookup2U8x16Reg)?;
            let &[
                first_table_register,
                second_table_register,
                indices_register,
                destination_register,
            ] = operands
            else {
                return Err(Error::OperandCountMismatch);
            };
            let (first_table_xmm, second_table_xmm, indices_xmm, destination_xmm) = (
                resolve_xmm(physical, first_table_register)?,
                resolve_xmm(physical, second_table_register)?,
                resolve_xmm(physical, indices_register)?,
                resolve_xmm(physical, destination_register)?,
            );
            let mut scratch_candidates = (0_u8..6).filter(|&register_index| {
                register_index != first_table_xmm
                    && register_index != second_table_xmm
                    && register_index != indices_xmm
            });
            let scratch_registers = [(); 3].map(|_| {
                scratch_candidates
                    .next()
                    .expect("six candidates minus at most three inputs")
            });
            let mut spec = pure_spec(
                table_lookup_2_u8x16_seq(
                    first_table_xmm,
                    second_table_xmm,
                    indices_xmm,
                    destination_xmm,
                    scratch_registers,
                ),
                operands,
                3,
            );
            spec.clobbers = CLOBBERS;
            Ok(spec)
        }
        Kind::PackedLoad64ZeroExtend { byte_offset }
        | Kind::PackedLoad32ZeroExtend { byte_offset }
        | Kind::PackedStore64 { byte_offset }
        | Kind::PackedStore32 { byte_offset } => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, byte_count, is_load) = match kind {
                Kind::PackedLoad64ZeroExtend { .. } => {
                    (Family::PackedLoad64ZeroExtend, 8_u16, true)
                }
                Kind::PackedLoad32ZeroExtend { .. } => {
                    (Family::PackedLoad32ZeroExtend, 4_u16, true)
                }
                Kind::PackedStore64 { .. } => (Family::PackedStore64, 8_u16, false),
                _ => (Family::PackedStore32, 4_u16, false),
            };
            check_alt(physical, alternative, family)?;
            let &[base_id, vec_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let base = resolve_gpr(physical, base_id)?;
            let xmm = resolve_xmm(physical, vec_id)?;
            let disp = i32::try_from(byte_offset).map_err(|_| Error::EncodedFormMismatch)?;
            let insn = match (is_load, byte_count) {
                (true, 8) => Insn::VmovqLoad {
                    destination_xmm: xmm,
                    base,
                    disp,
                },
                (true, 4) => Insn::VmovdLoad {
                    destination_xmm: xmm,
                    base,
                    disp,
                },
                (false, 8) => Insn::VmovqStore {
                    base,
                    disp,
                    source_xmm: xmm,
                },
                _ => Insn::VmovdStore {
                    base,
                    disp,
                    source_xmm: xmm,
                },
            };
            Ok(PackedSpec {
                instructions: vec![insn],
                reads: if is_load {
                    vec![base_id]
                } else {
                    vec![base_id, vec_id]
                },
                writes: if is_load { vec![vec_id] } else { Vec::new() },
                ext_reads: if is_load { vec![0] } else { vec![0, 1] },
                ext_writes: if is_load { vec![1] } else { Vec::new() },
                clobbers: &[],
                memory: if is_load {
                    MemEff::PackedVectorLoadBytesV1 {
                        pointer_operand: 0,
                        byte_count,
                    }
                } else {
                    MemEff::PackedVectorStoreBytesV1 {
                        pointer_operand: 0,
                        byte_count,
                    }
                },
                trap: Trap::MayArchitecturalFaultV1,
            })
        }
        Kind::PackedMaterializeZero => {
            check_alt(physical, alternative, Family::PackedMaterializeZero)?;
            let &[dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let destination = resolve_xmm(physical, dst_id)?;
            Ok(pure_spec(
                vec![Insn::Vpxor {
                    destination_xmm: destination,
                    left_xmm: destination,
                    right_xmm: destination,
                }],
                operands,
                0,
            ))
        }
        Kind::PackedFromGpr64ZeroExtend => {
            check_alt(physical, alternative, Family::PackedFromGpr64ZeroExtend)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            Ok(pure_spec(
                vec![Insn::MoveQuadFromGpr {
                    destination_xmm: resolve_xmm(physical, dst_id)?,
                    source_gpr: resolve_gpr(physical, src_id)?,
                }],
                operands,
                1,
            ))
        }
        Kind::PackedBroadcastGpr {
            lane_bytes,
            half_width,
        } => {
            check_alt(physical, alternative, Family::PackedBroadcastGpr)?;
            let &[source, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source_gpr = resolve_gpr(physical, source)?;
            let destination_xmm = resolve_xmm(physical, destination)?;
            if !matches!((lane_bytes, half_width), (1 | 2 | 4, _) | (8, false)) {
                return Err(Error::MalformedEncoding);
            }
            let mut instructions = Vec::with_capacity(4);
            instructions.push(Insn::MoveQuadFromGpr {
                destination_xmm,
                source_gpr,
            });
            // Duplicate a byte or word until the low dword is a complete tile.
            // Shuffling that dword ignores all higher bits of the source GPR.
            if lane_bytes == 1 {
                instructions.push(Insn::UnpackLowBytes {
                    destination_xmm,
                    source_xmm: destination_xmm,
                });
            }
            if lane_bytes <= 2 {
                instructions.push(Insn::UnpackLowWords {
                    destination_xmm,
                    source_xmm: destination_xmm,
                });
            }
            instructions.push(if lane_bytes == 8 {
                Insn::UnpackLowQuadwords {
                    destination_xmm,
                    source_xmm: destination_xmm,
                }
            } else {
                Insn::ShuffleDoublewords {
                    destination_xmm,
                    source_xmm: destination_xmm,
                    control: 0,
                }
            });
            Ok(pure_spec(instructions, operands, 1))
        }
        Kind::PackedToGpr64 => {
            check_alt(physical, alternative, Family::PackedToGpr64)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            Ok(pure_spec(
                vec![Insn::VmovqToGpr {
                    destination_gpr: resolve_gpr(physical, dst_id)?,
                    source_xmm: resolve_xmm(physical, src_id)?,
                }],
                operands,
                1,
            ))
        }
        Kind::PackedHighToGpr64 => {
            check_alt(physical, alternative, Family::PackedHighToGpr64)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            Ok(pure_spec(
                vec![Insn::Vpextrq {
                    destination_gpr: resolve_gpr(physical, dst_id)?,
                    source_xmm: resolve_xmm(physical, src_id)?,
                    lane: 1,
                }],
                operands,
                1,
            ))
        }
        Kind::PackedMovemaskU8x16Reg => {
            check_alt(physical, alternative, Family::PackedMovemaskU8x16Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            Ok(pure_spec(
                vec![Insn::Vpmovmskb {
                    destination_gpr: resolve_gpr(physical, dst_id)?,
                    source_xmm: resolve_xmm(physical, src_id)?,
                }],
                operands,
                1,
            ))
        }
        Kind::PackedMovemaskU32x4Reg => {
            check_alt(physical, alternative, Family::PackedMovemaskU32x4Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            Ok(pure_spec(
                vec![Insn::Vmovmskps {
                    destination_gpr: resolve_gpr(physical, dst_id)?,
                    source_xmm: resolve_xmm(physical, src_id)?,
                }],
                operands,
                1,
            ))
        }
        Kind::PackedMovemaskU64x2Reg => {
            check_alt(physical, alternative, Family::PackedMovemaskU64x2Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            Ok(pure_spec(
                vec![Insn::Vmovmskpd {
                    destination_gpr: resolve_gpr(physical, dst_id)?,
                    source_xmm: resolve_xmm(physical, src_id)?,
                }],
                operands,
                1,
            ))
        }
        Kind::PackedFromGpr64Pair => {
            check_alt(physical, alternative, Family::PackedFromGpr64Pair)?;
            let &[lo_id, hi_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (low, high, destination) = (
                resolve_gpr(physical, lo_id)?,
                resolve_gpr(physical, hi_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            Ok(pure_spec(
                vec![
                    Insn::VmovqFromGpr {
                        destination_xmm: destination,
                        source_gpr: low,
                    },
                    Insn::Vpinsrq {
                        destination_xmm: destination,
                        source_xmm: destination,
                        source_gpr: high,
                        lane: 1,
                    },
                ],
                operands,
                2,
            ))
        }
        Kind::PackedAddI16x8Reg
        | Kind::PackedSubI16x8Reg
        | Kind::PackedMulI16x8Reg
        | Kind::PackedMulHighI16x8Reg
        | Kind::PackedAddU64x2Reg
        | Kind::PackedSubU64x2Reg
        | Kind::PackedMaxI16x8Reg
        | Kind::PackedCmpEqI16x8Reg
        | Kind::PackedSaturatingAddU8x16Reg
        | Kind::PackedSaturatingSubU8x16Reg
        | Kind::PackedSaturatingAddI8x16Reg
        | Kind::PackedSaturatingSubI8x16Reg
        | Kind::PackedSaturatingAddI16x8Reg
        | Kind::PackedSaturatingSubI16x8Reg
        | Kind::PackedSaturatingAddU16x8Reg
        | Kind::PackedSaturatingSubU16x8Reg
        | Kind::PackedMinI8x16Reg
        | Kind::PackedMaxI8x16Reg
        | Kind::PackedMinU16x8Reg
        | Kind::PackedMaxU16x8Reg
        | Kind::PackedMinI32x4Reg
        | Kind::PackedMaxI32x4Reg
        | Kind::PackedMinU32x4Reg
        | Kind::PackedMaxU32x4Reg
        | Kind::PackedAvgU8x16Reg
        | Kind::PackedAvgU16x8Reg
        | Kind::PackedMulHighU16x8Reg
        | Kind::PackedMulAddWordsToI32x4Reg
        | Kind::PackedMulAddBytesU8I8SatToI16x8Reg
        | Kind::PackedCmpEqU64x2Reg
        | Kind::PackedCmpGtI64x2Reg
        | Kind::PackedAddU8x16Reg
        | Kind::PackedUnpackLowBytesU8x16Reg
        | Kind::PackedUnpackHighBytesU8x16Reg
        | Kind::PackedMinI16x8Reg
        | Kind::PackedCmpGtI16x8Reg
        | Kind::PackedBitAndI16x8Reg
        | Kind::PackedBitAndNotI16x8Reg
        | Kind::PackedAddF32x4Reg
        | Kind::PackedSubF32x4Reg
        | Kind::PackedMulI32x4Reg
        | Kind::PackedSubI32x4Reg
        | Kind::PackedMulF32x4Reg
        | Kind::PackedCmpEqU8x16Reg
        | Kind::PackedCmpGtI8x16Reg
        | Kind::PackedBitAndU8x16Reg
        | Kind::PackedBitAndU32x4Reg
        | Kind::PackedBitAndNotU32x4Reg
        | Kind::PackedBitXorU64x2Reg
        | Kind::PackedBitXorU32x4Reg
        | Kind::PackedBitOrU8x16Reg
        | Kind::PackedBitOrU32x4Reg
        | Kind::PackedSubU8x16Reg
        | Kind::PackedMinU8x16Reg
        | Kind::PackedMaxU8x16Reg
        | Kind::PackedCmpEqU32x4Reg
        | Kind::PackedCmpGtI32x4Reg
        | Kind::PackedDivF32x4Reg
        | Kind::PackedAddF64x2Reg
        | Kind::PackedSubF64x2Reg
        | Kind::PackedMulF64x2Reg
        | Kind::PackedDivF64x2Reg
        | Kind::PackedCmpEqF32x4Reg
        | Kind::PackedCmpLtF32x4Reg
        | Kind::PackedCmpLeF32x4Reg
        | Kind::PackedCmpEqF64x2Reg
        | Kind::PackedCmpLtF64x2Reg
        | Kind::PackedCmpLeF64x2Reg
        | Kind::PackedAddU32x4Reg
        | Kind::PackedConcatU8x8Reg
        | Kind::PackedAlignRightBytesU8x16Reg { .. } => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let family = match kind {
                Kind::PackedAddI16x8Reg => Family::PackedAddI16x8Reg,
                Kind::PackedSubI16x8Reg => Family::PackedSubI16x8Reg,
                Kind::PackedMulI16x8Reg => Family::PackedMulI16x8Reg,
                Kind::PackedMulHighI16x8Reg => Family::PackedMulHighI16x8Reg,
                Kind::PackedAddU64x2Reg => Family::PackedAddU64x2Reg,
                Kind::PackedSubU64x2Reg => Family::PackedSubU64x2Reg,
                Kind::PackedMaxI16x8Reg => Family::PackedMaxI16x8Reg,
                Kind::PackedCmpEqI16x8Reg => Family::PackedCmpEqI16x8Reg,
                Kind::PackedSaturatingAddU8x16Reg => Family::PackedSaturatingAddU8x16Reg,
                Kind::PackedSaturatingSubU8x16Reg => Family::PackedSaturatingSubU8x16Reg,
                Kind::PackedSaturatingAddI8x16Reg => Family::PackedSaturatingAddI8x16Reg,
                Kind::PackedSaturatingSubI8x16Reg => Family::PackedSaturatingSubI8x16Reg,
                Kind::PackedSaturatingAddI16x8Reg => Family::PackedSaturatingAddI16x8Reg,
                Kind::PackedSaturatingSubI16x8Reg => Family::PackedSaturatingSubI16x8Reg,
                Kind::PackedSaturatingAddU16x8Reg => Family::PackedSaturatingAddU16x8Reg,
                Kind::PackedSaturatingSubU16x8Reg => Family::PackedSaturatingSubU16x8Reg,
                Kind::PackedMinI8x16Reg => Family::PackedMinI8x16Reg,
                Kind::PackedMaxI8x16Reg => Family::PackedMaxI8x16Reg,
                Kind::PackedMinU16x8Reg => Family::PackedMinU16x8Reg,
                Kind::PackedMaxU16x8Reg => Family::PackedMaxU16x8Reg,
                Kind::PackedMinI32x4Reg => Family::PackedMinI32x4Reg,
                Kind::PackedMaxI32x4Reg => Family::PackedMaxI32x4Reg,
                Kind::PackedMinU32x4Reg => Family::PackedMinU32x4Reg,
                Kind::PackedMaxU32x4Reg => Family::PackedMaxU32x4Reg,
                Kind::PackedAvgU8x16Reg => Family::PackedAvgU8x16Reg,
                Kind::PackedAvgU16x8Reg => Family::PackedAvgU16x8Reg,
                Kind::PackedMulHighU16x8Reg => Family::PackedMulHighU16x8Reg,
                Kind::PackedMulAddWordsToI32x4Reg => Family::PackedMulAddWordsToI32x4Reg,
                Kind::PackedMulAddBytesU8I8SatToI16x8Reg => {
                    Family::PackedMulAddBytesU8I8SatToI16x8Reg
                }
                Kind::PackedCmpEqU64x2Reg => Family::PackedCmpEqU64x2Reg,
                Kind::PackedCmpGtI64x2Reg => Family::PackedCmpGtI64x2Reg,
                Kind::PackedAddU8x16Reg => Family::PackedAddU8x16Reg,
                Kind::PackedUnpackLowBytesU8x16Reg => Family::PackedUnpackLowBytesU8x16Reg,
                Kind::PackedUnpackHighBytesU8x16Reg => Family::PackedUnpackHighBytesU8x16Reg,
                Kind::PackedMinI16x8Reg => Family::PackedMinI16x8Reg,
                Kind::PackedCmpGtI16x8Reg => Family::PackedCmpGtI16x8Reg,
                Kind::PackedBitAndI16x8Reg => Family::PackedBitAndI16x8Reg,
                Kind::PackedAddF32x4Reg => Family::PackedAddF32x4Reg,
                Kind::PackedSubF32x4Reg => Family::PackedSubF32x4Reg,
                Kind::PackedMulI32x4Reg => Family::PackedMulI32x4Reg,
                Kind::PackedSubI32x4Reg => Family::PackedSubI32x4Reg,

                Kind::PackedMulF32x4Reg => Family::PackedMulF32x4Reg,
                Kind::PackedCmpEqU8x16Reg => Family::PackedCmpEqU8x16Reg,
                Kind::PackedCmpGtI8x16Reg => Family::PackedCmpGtI8x16Reg,
                Kind::PackedBitAndU8x16Reg => Family::PackedBitAndU8x16Reg,
                Kind::PackedBitAndU32x4Reg => Family::PackedBitAndU32x4Reg,
                Kind::PackedBitAndNotU32x4Reg => Family::PackedBitAndNotU32x4Reg,
                Kind::PackedBitXorU64x2Reg => Family::PackedBitXorU64x2Reg,
                Kind::PackedBitXorU32x4Reg => Family::PackedBitXorU32x4Reg,
                Kind::PackedBitOrU8x16Reg => Family::PackedBitOrU8x16Reg,
                Kind::PackedBitOrU32x4Reg => Family::PackedBitOrU32x4Reg,
                Kind::PackedSubU8x16Reg => Family::PackedSubU8x16Reg,
                Kind::PackedMinU8x16Reg => Family::PackedMinU8x16Reg,
                Kind::PackedMaxU8x16Reg => Family::PackedMaxU8x16Reg,
                Kind::PackedCmpEqU32x4Reg => Family::PackedCmpEqU32x4Reg,
                Kind::PackedCmpGtI32x4Reg => Family::PackedCmpGtI32x4Reg,
                Kind::PackedDivF32x4Reg => Family::PackedDivF32x4Reg,
                Kind::PackedAddF64x2Reg => Family::PackedAddF64x2Reg,
                Kind::PackedSubF64x2Reg => Family::PackedSubF64x2Reg,
                Kind::PackedMulF64x2Reg => Family::PackedMulF64x2Reg,
                Kind::PackedDivF64x2Reg => Family::PackedDivF64x2Reg,
                Kind::PackedCmpEqF32x4Reg => Family::PackedCmpEqF32x4Reg,
                Kind::PackedCmpLtF32x4Reg => Family::PackedCmpLtF32x4Reg,
                Kind::PackedCmpLeF32x4Reg => Family::PackedCmpLeF32x4Reg,
                Kind::PackedCmpEqF64x2Reg => Family::PackedCmpEqF64x2Reg,
                Kind::PackedCmpLtF64x2Reg => Family::PackedCmpLtF64x2Reg,
                Kind::PackedCmpLeF64x2Reg => Family::PackedCmpLeF64x2Reg,
                Kind::PackedAddU32x4Reg => Family::PackedAddU32x4Reg,
                Kind::PackedConcatU8x8Reg => Family::PackedConcatU8x8Reg,
                Kind::PackedAlignRightBytesU8x16Reg { .. } => Family::PackedAlignRightBytesU8x16Reg,
                _ => Family::PackedBitAndNotI16x8Reg,
            };
            check_alt(physical, alternative, family)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            if matches!(kind, Kind::PackedAlignRightBytesU8x16Reg { count } if count >= 16) {
                return Err(Error::EncodedFormMismatch);
            }
            let (left, right, destination) = (
                resolve_xmm(physical, lhs_id)?,
                resolve_xmm(physical, rhs_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let insn = match kind {
                Kind::PackedAddI16x8Reg => Insn::Vpaddw {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedSubI16x8Reg => Insn::Vpsubw {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedMulI16x8Reg => Insn::Vpmullw {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedMulHighI16x8Reg => Insn::Vpmulhw {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedAddU64x2Reg => Insn::Vpaddq {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedSubU64x2Reg => Insn::Vpsubq {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedMaxI16x8Reg => Insn::Vpmaxsw {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedCmpEqI16x8Reg => Insn::Vpcmpeqw {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedSaturatingAddU8x16Reg => Insn::Vpaddusb {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedSaturatingSubU8x16Reg => Insn::Vpsubusb {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedSaturatingAddI8x16Reg => Insn::Vpaddsb {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedSaturatingSubI8x16Reg => Insn::Vpsubsb {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedSaturatingAddI16x8Reg => Insn::Vpaddsw {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedSaturatingSubI16x8Reg => Insn::Vpsubsw {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedSaturatingAddU16x8Reg => Insn::Vpaddusw {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedSaturatingSubU16x8Reg => Insn::Vpsubusw {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedMinI8x16Reg => Insn::Vpminsb {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedMaxI8x16Reg => Insn::Vpmaxsb {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedMinU16x8Reg => Insn::Vpminuw {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedMaxU16x8Reg => Insn::Vpmaxuw {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedMinI32x4Reg => Insn::Vpminsd {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedMaxI32x4Reg => Insn::Vpmaxsd {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedMinU32x4Reg => Insn::Vpminud {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedMaxU32x4Reg => Insn::Vpmaxud {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedAvgU8x16Reg => Insn::Vpavgb {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedAvgU16x8Reg => Insn::Vpavgw {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedMulHighU16x8Reg => Insn::Vpmulhuw {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedMulAddWordsToI32x4Reg => Insn::Vpmaddwd {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedMulAddBytesU8I8SatToI16x8Reg => Insn::Vpmaddubsw {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedCmpEqU64x2Reg => Insn::Vpcmpeqq {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedCmpGtI64x2Reg => Insn::Vpcmpgtq {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedAddU8x16Reg => Insn::Vpaddb {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedUnpackLowBytesU8x16Reg => Insn::Vpunpcklbw {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedUnpackHighBytesU8x16Reg => Insn::Vpunpckhbw {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedMinI16x8Reg => Insn::Vpminsw {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedCmpGtI16x8Reg => Insn::Vpcmpgtw {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedBitAndI16x8Reg => Insn::Vpand {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedCmpEqU8x16Reg => Insn::Vpcmpeqb {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedCmpGtI8x16Reg => Insn::Vpcmpgtb {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedSubU8x16Reg => Insn::Vpsubb {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedMinU8x16Reg => Insn::Vpminub {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedMaxU8x16Reg => Insn::Vpmaxub {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedCmpEqU32x4Reg => Insn::Vpcmpeqd {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedCmpGtI32x4Reg => Insn::Vpcmpgtd {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedBitAndU8x16Reg | Kind::PackedBitAndU32x4Reg => Insn::Vpand {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedBitXorU32x4Reg | Kind::PackedBitXorU64x2Reg => Insn::Vpxor {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedBitOrU8x16Reg | Kind::PackedBitOrU32x4Reg => Insn::Vpor {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedAddU32x4Reg => Insn::Vpaddd {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedConcatU8x8Reg => Insn::Vpunpcklqdq {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedAddF32x4Reg => Insn::Vaddps {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedSubF32x4Reg => Insn::Vsubps {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedDivF32x4Reg => Insn::Vdivps {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedAddF64x2Reg => Insn::Vaddpd {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedSubF64x2Reg => Insn::Vsubpd {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedMulF64x2Reg => Insn::Vmulpd {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedDivF64x2Reg => Insn::Vdivpd {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedCmpEqF32x4Reg => Insn::Vcmpps {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                    predicate: 0,
                },
                Kind::PackedCmpLtF32x4Reg => Insn::Vcmpps {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                    predicate: 1,
                },
                Kind::PackedCmpLeF32x4Reg => Insn::Vcmpps {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                    predicate: 2,
                },
                Kind::PackedCmpEqF64x2Reg => Insn::Vcmppd {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                    predicate: 0,
                },
                Kind::PackedCmpLtF64x2Reg => Insn::Vcmppd {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                    predicate: 1,
                },
                Kind::PackedCmpLeF64x2Reg => Insn::Vcmppd {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                    predicate: 2,
                },
                Kind::PackedMulI32x4Reg => Insn::Vpmulld {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedSubI32x4Reg => Insn::Vpsubd {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedMulF32x4Reg => Insn::Vmulps {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
                Kind::PackedAlignRightBytesU8x16Reg { count } => Insn::Vpalignr {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                    count,
                },
                // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
                #[allow(clippy::wildcard_enum_match_arm)]
                _ => Insn::Vpandn {
                    destination_xmm: destination,
                    left_xmm: left,
                    right_xmm: right,
                },
            };
            Ok(pure_spec(vec![insn], operands, 2))
        }
        Kind::PackedNegF32x4Reg => {
            check_alt(physical, alternative, Family::PackedNegF32x4Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_xmm(physical, src_id)?;
            let destination = resolve_xmm(physical, dst_id)?;
            let scratch = if source == 0 { 1 } else { 0 };
            let mut spec = pure_spec(
                vec![
                    Insn::Vpcmpeqd {
                        destination_xmm: scratch,
                        left_xmm: scratch,
                        right_xmm: scratch,
                    },
                    Insn::VpslldImm {
                        destination_xmm: scratch,
                        source_xmm: scratch,
                        count: 31,
                    },
                    Insn::Vpxor {
                        destination_xmm: destination,
                        left_xmm: source,
                        right_xmm: scratch,
                    },
                ],
                operands,
                1,
            );
            spec.clobbers = &[MachineRegister::X86Xmm(0), MachineRegister::X86Xmm(1)];
            Ok(spec)
        }
        Kind::PackedBitSelectF32x4Reg => {
            check_alt(physical, alternative, Family::PackedBitSelectF32x4Reg)?;
            let &[m_id, t_id, f_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (mask, when_true, when_false, destination) = (
                resolve_xmm(physical, m_id)?,
                resolve_xmm(physical, t_id)?,
                resolve_xmm(physical, f_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let insns = if when_true == when_false {
                vec![Insn::VmovapsReg {
                    destination_xmm: destination,
                    source_xmm: when_false,
                }]
            } else if mask != 0 && when_false != 0 {
                vec![
                    Insn::Vpand {
                        destination_xmm: 0,
                        left_xmm: mask,
                        right_xmm: when_true,
                    },
                    Insn::Vpandn {
                        destination_xmm: 1,
                        left_xmm: mask,
                        right_xmm: when_false,
                    },
                    Insn::Vpor {
                        destination_xmm: destination,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ]
            } else if mask != 1 && when_false != 1 {
                vec![
                    Insn::Vpand {
                        destination_xmm: 1,
                        left_xmm: mask,
                        right_xmm: when_true,
                    },
                    Insn::Vpandn {
                        destination_xmm: 0,
                        left_xmm: mask,
                        right_xmm: when_false,
                    },
                    Insn::Vpor {
                        destination_xmm: destination,
                        left_xmm: 1,
                        right_xmm: 0,
                    },
                ]
            } else {
                // {m, f} == {0, 1} and t != f: overwrite f first, then m.
                vec![
                    Insn::Vpandn {
                        destination_xmm: when_false,
                        left_xmm: mask,
                        right_xmm: when_false,
                    },
                    Insn::Vpand {
                        destination_xmm: mask,
                        left_xmm: mask,
                        right_xmm: when_true,
                    },
                    Insn::Vpor {
                        destination_xmm: destination,
                        left_xmm: mask,
                        right_xmm: when_false,
                    },
                ]
            };
            let mut spec = pure_spec(insns, operands, 3);
            spec.clobbers = &[MachineRegister::X86Xmm(0), MachineRegister::X86Xmm(1)];
            Ok(spec)
        }
        Kind::PackedFmaF32x4Reg | Kind::PackedFmaF64x2Reg => {
            let is_f64 = matches!(kind, Kind::PackedFmaF64x2Reg);
            check_alt(
                physical,
                alternative,
                if is_f64 {
                    Family::PackedFmaF64x2Reg
                } else {
                    Family::PackedFmaF32x4Reg
                },
            )?;
            let &[a_id, b_id, c_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (first, second, third, destination) = (
                resolve_xmm(physical, a_id)?,
                resolve_xmm(physical, b_id)?,
                resolve_xmm(physical, c_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let fma231 = |destination_xmm, a_xmm, b_xmm| {
                if is_f64 {
                    Insn::Vfmadd231pd {
                        destination_xmm,
                        a_xmm,
                        b_xmm,
                    }
                } else {
                    Insn::Vfmadd231ps {
                        destination_xmm,
                        a_xmm,
                        b_xmm,
                    }
                }
            };
            let fma132 = |destination_xmm, c_xmm, b_xmm| {
                if is_f64 {
                    Insn::Vfmadd132pd {
                        destination_xmm,
                        c_xmm,
                        b_xmm,
                    }
                } else {
                    Insn::Vfmadd132ps {
                        destination_xmm,
                        c_xmm,
                        b_xmm,
                    }
                }
            };
            let insns = if destination == third {
                vec![fma231(destination, first, second)]
            } else if destination == first {
                vec![fma132(destination, third, second)]
            } else if destination == second {
                vec![fma132(destination, third, first)]
            } else {
                vec![
                    Insn::VmovapsReg {
                        destination_xmm: destination,
                        source_xmm: third,
                    },
                    fma231(destination, first, second),
                ]
            };
            Ok(pure_spec(insns, operands, 3))
        }
        Kind::PackedShuffleI16x8Reg { lanes } => {
            let pattern = Fast::from_lanes(lanes).ok_or(Error::EncodedFormMismatch)?;
            check_alt(physical, alternative, Family::PackedShuffleI16x8Reg)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let insns = fast_shuffle_reg(
                pattern,
                resolve_xmm(physical, dst_id)?,
                resolve_xmm(physical, lhs_id)?,
                resolve_xmm(physical, rhs_id)?,
            );
            Ok(pure_spec(insns, operands, 2))
        }
        Kind::PackedAbsI16x8Reg
        | Kind::PackedAbsI8x16Reg
        | Kind::PackedAbsI32x4Reg
        | Kind::PackedSqrtF32x4Reg
        | Kind::PackedSqrtF64x2Reg
        | Kind::PackedConvertI32x4ToF32x4Reg
        | Kind::PackedConvertF16x4ToF32x4Reg
        | Kind::PackedConvertF32x4ToF16x4Reg
        | Kind::PackedShiftRightArithmeticI16x8Reg { .. }
        | Kind::PackedVexShiftLeftU32x4Reg { .. }
        | Kind::PackedShiftLeftU32x4Reg { .. }
        | Kind::PackedVexShiftRightArithmeticI32x4Reg { .. }
        | Kind::PackedShiftRightArithmeticI32x4Reg { .. }
        | Kind::PackedShiftRightLogicalU32x4Reg { .. }
        | Kind::PackedShiftLeftI16x8Reg { .. }
        | Kind::PackedShiftRightLogicalI16x8Reg { .. }
        | Kind::PackedShiftLeftU64x2Reg { .. }
        | Kind::PackedShiftRightLogicalU64x2Reg { .. }
        | Kind::PackedShiftLeftBytesU8x16Reg { .. }
        | Kind::PackedShiftRightBytesU8x16Reg { .. }
        | Kind::PackedShuffleU32x4Reg { .. }
        | Kind::PackedWidenU8x8ToI16x8Reg
        | Kind::PackedNarrowI16x8ToU8x8SaturatingReg => {
            width_changes::unary_reg_spec(physical, kind, alternative, operands)
        }
        Kind::PackedConvertF32x4ToI32x4SaturatingReg => {
            check_alt(
                physical,
                alternative,
                Family::PackedConvertF32x4ToI32x4SaturatingReg,
            )?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (source, destination) = (
                resolve_xmm(physical, src_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let mut insns = Vec::with_capacity(if source != 0 { 7 } else { 6 });
            if source != 0 {
                insns.push(Insn::VmovapsReg {
                    destination_xmm: 0,
                    source_xmm: source,
                });
            }
            insns.extend(width_changes::saturating_f32x4_to_i32x4_insns(destination));
            let mut spec = pure_spec(insns, operands, 1);
            spec.clobbers = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
            ];
            Ok(spec)
        }
        Kind::PackedMinF32x4
        | Kind::PackedMaxF32x4
        | Kind::PackedMinF64x2
        | Kind::PackedMaxF64x2 => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, is_max, lanes) = match kind {
                Kind::PackedMinF32x4 => (Family::PackedMinF32x4, false, FloatLanes::F32x4),
                Kind::PackedMaxF32x4 => (Family::PackedMaxF32x4, true, FloatLanes::F32x4),
                Kind::PackedMinF64x2 => (Family::PackedMinF64x2, false, FloatLanes::F64x2),
                Kind::PackedMaxF64x2 => (Family::PackedMaxF64x2, true, FloatLanes::F64x2),
                _ => unreachable!(),
            };
            let [left, right, destination] =
                loop_regs::<3>(physical, alternative, family, operands, 3)?;
            let mut insns = Vec::with_capacity(3 + MINMAX_LEN);
            insns.push(Insn::VmovdquLoad {
                destination_xmm: 0,
                base: left,
                disp: 0,
            });
            insns.push(Insn::VmovdquLoad {
                destination_xmm: 1,
                base: right,
                disp: 0,
            });
            insns.extend(float_minmax_num_insns(is_max, lanes, 0));
            insns.push(Insn::VmovdquStore {
                base: destination,
                disp: 0,
                source_xmm: 0,
            });
            Ok(mem_spec(
                insns,
                operands,
                &[
                    MachineRegister::X86Xmm(0),
                    MachineRegister::X86Xmm(1),
                    MachineRegister::X86Xmm(2),
                    MachineRegister::X86Xmm(3),
                ],
                BINARY_MEM,
            ))
        }
        Kind::PackedMinF32x4Reg
        | Kind::PackedMaxF32x4Reg
        | Kind::PackedMinF64x2Reg
        | Kind::PackedMaxF64x2Reg => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, is_max, lanes) = match kind {
                Kind::PackedMinF32x4Reg => (Family::PackedMinF32x4Reg, false, FloatLanes::F32x4),
                Kind::PackedMaxF32x4Reg => (Family::PackedMaxF32x4Reg, true, FloatLanes::F32x4),
                Kind::PackedMinF64x2Reg => (Family::PackedMinF64x2Reg, false, FloatLanes::F64x2),
                Kind::PackedMaxF64x2Reg => (Family::PackedMaxF64x2Reg, true, FloatLanes::F64x2),
                _ => unreachable!(),
            };
            check_alt(physical, alternative, family)?;
            let &[left_id, right_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (left, right, destination) = (
                resolve_xmm(physical, left_id)?,
                resolve_xmm(physical, right_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let mut insns = Vec::with_capacity(pair_to_xmm01_len(left, right) + MINMAX_LEN);
            push_pair_to_xmm01(&mut insns, left, right);
            insns.extend(float_minmax_num_insns(is_max, lanes, destination));
            let mut spec = pure_spec(insns, operands, 2);
            spec.clobbers = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
            ];
            Ok(spec)
        }
        Kind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count } => {
            if count > 8 {
                return Err(Error::EncodedFormMismatch);
            }
            check_alt(
                physical,
                alternative,
                Family::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
            )?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (source, destination) = (
                resolve_xmm(physical, src_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let body_len = if count == 0 {
                1
            } else if count == 1 {
                7
            } else {
                8
            };
            let mut insns = Vec::with_capacity(usize::from(source != 0) + body_len);
            if source != 0 {
                insns.push(Insn::VmovapsReg {
                    destination_xmm: 0,
                    source_xmm: source,
                });
            }
            if count == 0 {
                insns.push(Insn::Vpackuswb {
                    destination_xmm: destination,
                    left_xmm: 0,
                    right_xmm: 0,
                });
            } else {
                insns.push(Insn::Vpxor {
                    destination_xmm: 1,
                    left_xmm: 1,
                    right_xmm: 1,
                });
                insns.push(Insn::Vpmaxsw {
                    destination_xmm: 0,
                    left_xmm: 0,
                    right_xmm: 1,
                });
                insns.push(Insn::Vpcmpeqw {
                    destination_xmm: 2,
                    left_xmm: 2,
                    right_xmm: 2,
                });
                insns.push(Insn::VpsrlwImm {
                    destination_xmm: 2,
                    source_xmm: 2,
                    count: 15,
                });
                if count > 1 {
                    insns.push(Insn::VpsllwImm {
                        destination_xmm: 2,
                        source_xmm: 2,
                        count: count - 1,
                    });
                }
                insns.push(Insn::Vpaddw {
                    destination_xmm: 0,
                    left_xmm: 0,
                    right_xmm: 2,
                });
                insns.push(Insn::VpsrlwImm {
                    destination_xmm: 0,
                    source_xmm: 0,
                    count,
                });
                insns.push(Insn::Vpackuswb {
                    destination_xmm: destination,
                    left_xmm: 0,
                    right_xmm: 0,
                });
            }
            let mut spec = pure_spec(insns, operands, 1);
            spec.clobbers = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
            ];
            Ok(spec)
        }
        Kind::PackedCmpGeU16x8Reg | Kind::PackedCmpGtU16x8Reg | Kind::PackedSubHalvingU16x8Reg => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let fam = match kind {
                Kind::PackedCmpGeU16x8Reg => Family::PackedCmpGeU16x8Reg,
                Kind::PackedCmpGtU16x8Reg => Family::PackedCmpGtU16x8Reg,
                Kind::PackedSubHalvingU16x8Reg => Family::PackedSubHalvingU16x8Reg,
                _ => unreachable!(),
            };
            check_alt(physical, alternative, fam)?;
            let &[left_id, right_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (left, right, destination) = (
                resolve_xmm(physical, left_id)?,
                resolve_xmm(physical, right_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let body_len = match kind {
                Kind::PackedCmpGeU16x8Reg => 3,
                Kind::PackedCmpGtU16x8Reg => 5,
                Kind::PackedSubHalvingU16x8Reg => 7,
                _ => unreachable!(),
            };
            let mut insns = Vec::with_capacity(pair_to_xmm01_len(left, right) + body_len);
            push_pair_to_xmm01(&mut insns, left, right);
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            match kind {
                Kind::PackedCmpGeU16x8Reg => {
                    insns.push(Insn::Vpsubusw {
                        destination_xmm: 2,
                        left_xmm: 1,
                        right_xmm: 0,
                    });
                    insns.push(Insn::Vpxor {
                        destination_xmm: 3,
                        left_xmm: 3,
                        right_xmm: 3,
                    });
                    insns.push(Insn::Vpcmpeqw {
                        destination_xmm: destination,
                        left_xmm: 2,
                        right_xmm: 3,
                    });
                }
                Kind::PackedCmpGtU16x8Reg => {
                    insns.push(Insn::Vpsubusw {
                        destination_xmm: 2,
                        left_xmm: 0,
                        right_xmm: 1,
                    });
                    insns.push(Insn::Vpxor {
                        destination_xmm: 3,
                        left_xmm: 3,
                        right_xmm: 3,
                    });
                    insns.push(Insn::Vpcmpeqw {
                        destination_xmm: 2,
                        left_xmm: 2,
                        right_xmm: 3,
                    });
                    insns.push(Insn::Vpcmpeqw {
                        destination_xmm: 3,
                        left_xmm: 3,
                        right_xmm: 3,
                    });
                    insns.push(Insn::Vpxor {
                        destination_xmm: destination,
                        left_xmm: 2,
                        right_xmm: 3,
                    });
                }
                Kind::PackedSubHalvingU16x8Reg => {
                    insns.push(Insn::VpsrlwImm {
                        destination_xmm: 2,
                        source_xmm: 0,
                        count: 1,
                    });
                    insns.push(Insn::VpsrlwImm {
                        destination_xmm: 3,
                        source_xmm: 1,
                        count: 1,
                    });
                    insns.push(Insn::Vpsubw {
                        destination_xmm: 2,
                        left_xmm: 2,
                        right_xmm: 3,
                    });
                    insns.push(Insn::Vpandn {
                        destination_xmm: 3,
                        left_xmm: 0,
                        right_xmm: 1,
                    });
                    insns.push(Insn::VpsllwImm {
                        destination_xmm: 3,
                        source_xmm: 3,
                        count: 15,
                    });
                    insns.push(Insn::VpsrlwImm {
                        destination_xmm: 3,
                        source_xmm: 3,
                        count: 15,
                    });
                    insns.push(Insn::Vpsubw {
                        destination_xmm: destination,
                        left_xmm: 2,
                        right_xmm: 3,
                    });
                }
                _ => unreachable!(),
            }
            let mut spec = pure_spec(insns, operands, 2);
            spec.clobbers = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
            ];
            Ok(spec)
        }
        Kind::PackedSseMaterializeZero => {
            check_alt(physical, alternative, Family::PackedSseMaterializeZero)?;
            let &[dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let destination = resolve_xmm(physical, dst_id)?;
            Ok(pure_spec(
                vec![Insn::XorPacked {
                    destination_xmm: destination,
                    source_xmm: destination,
                }],
                operands,
                0,
            ))
        }
        Kind::PackedSseUnary128Reg { operation } => {
            check_alt(physical, alternative, Family::PackedSseUnary128Reg)?;
            let &[source, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source_xmm = resolve_xmm(physical, source)?;
            let destination_xmm = resolve_xmm(physical, destination)?;
            Ok(pure_spec(
                vec![sse_unary(operation, destination_xmm, source_xmm)],
                operands,
                1,
            ))
        }
        Kind::PackedVexShiftLeftUniformI16x8Reg => {
            check_alt(
                physical,
                alternative,
                Family::PackedVexShiftLeftUniformI16x8Reg,
            )?;
            let &[source, count, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            Ok(pure_spec(
                vec![Insn::VpsllwUniform {
                    destination_xmm: resolve_xmm(physical, destination)?,
                    source_xmm: resolve_xmm(physical, source)?,
                    count_xmm: resolve_xmm(physical, count)?,
                }],
                operands,
                2,
            ))
        }
        Kind::PackedSseBinary128Reg { .. } | Kind::PackedShiftLeftUniformI16x8Reg => {
            let family = if matches!(kind, Kind::PackedSseBinary128Reg { .. }) {
                Family::PackedSseBinary128Reg
            } else {
                Family::PackedShiftLeftUniformI16x8Reg
            };
            check_alt(physical, alternative, family)?;
            let &[left, right, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            if destination != left {
                return Err(Error::EncodedFormMismatch);
            }
            let destination_xmm = resolve_xmm(physical, destination)?;
            let source_xmm = resolve_xmm(physical, right)?;
            let instruction = if let Kind::PackedSseBinary128Reg { operation } = kind {
                sse_binary(operation, destination_xmm, source_xmm)
            } else {
                Insn::ShiftLeftWordsUniform {
                    destination_xmm,
                    count_xmm: source_xmm,
                }
            };
            Ok(pure_spec(vec![instruction], operands, 2))
        }
        Kind::PackedNarrowI32x4ToI16x4WrappingReg => {
            check_alt(
                physical,
                alternative,
                Family::PackedNarrowI32x4ToI16x4WrappingReg,
            )?;
            let &[source, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source_xmm = resolve_xmm(physical, source)?;
            let destination_xmm = resolve_xmm(physical, destination)?;
            // Keep the even words in each half, then the even doublewords.
            // MOVQ clears the upper half as required by the narrow result.
            // No arithmetic conversion can saturate an out-of-range input.
            Ok(pure_spec(
                vec![
                    Insn::ShuffleLowWords {
                        destination_xmm,
                        source_xmm,
                        control: 0x88,
                    },
                    Insn::ShuffleHighWords {
                        destination_xmm,
                        source_xmm: destination_xmm,
                        control: 0x88,
                    },
                    Insn::ShuffleDoublewords {
                        destination_xmm,
                        source_xmm: destination_xmm,
                        control: 0x88,
                    },
                    Insn::CopyLowQuadZeroExtend {
                        destination_xmm,
                        source_xmm: destination_xmm,
                    },
                ],
                operands,
                1,
            ))
        }
        Kind::PackedShiftLanesI16x8Reg | Kind::PackedShiftLanesU16x8Reg => {
            let signed = matches!(kind, Kind::PackedShiftLanesI16x8Reg);
            let fam = if signed {
                Family::PackedShiftLanesI16x8Reg
            } else {
                Family::PackedShiftLanesU16x8Reg
            };
            check_alt(physical, alternative, fam)?;
            let &[left_id, right_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (left, right, destination) = (
                resolve_xmm(physical, left_id)?,
                resolve_xmm(physical, right_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let mut insns =
                Vec::with_capacity(pair_to_xmm01_len(left, right) + if signed { 64 } else { 65 });
            push_pair_to_xmm01(&mut insns, left, right);
            // Sign-extend low byte of shift lanes (matches AArch64 sshl/ushl).
            insns.push(Insn::VpsllwImm {
                destination_xmm: 1,
                source_xmm: 1,
                count: 8,
            });
            insns.push(Insn::VpsrawImm {
                destination_xmm: 1,
                source_xmm: 1,
                count: 8,
            });
            // Left-shift path in xmm2.
            insns.push(Insn::VmovapsReg {
                destination_xmm: 2,
                source_xmm: 0,
            });
            insns.push(Insn::Vpcmpeqw {
                destination_xmm: 3,
                left_xmm: 3,
                right_xmm: 3,
            });
            insns.push(Insn::VpsrlwImm {
                destination_xmm: 3,
                source_xmm: 3,
                count: 12,
            });
            insns.push(Insn::Vpcmpgtw {
                destination_xmm: 3,
                left_xmm: 1,
                right_xmm: 3,
            });
            insns.push(Insn::Vpandn {
                destination_xmm: 2,
                left_xmm: 3,
                right_xmm: 2,
            });
            for (bit, shift_amount) in [(0u8, 1u8), (1, 2), (2, 4), (3, 8)] {
                insns.push(Insn::VpsllwImm {
                    destination_xmm: 4,
                    source_xmm: 1,
                    count: 15 - bit,
                });
                insns.push(Insn::VpsrawImm {
                    destination_xmm: 4,
                    source_xmm: 4,
                    count: 15,
                });
                insns.push(Insn::VpsllwImm {
                    destination_xmm: 5,
                    source_xmm: 2,
                    count: shift_amount,
                });
                insns.push(Insn::Vpand {
                    destination_xmm: 5,
                    left_xmm: 4,
                    right_xmm: 5,
                });
                insns.push(Insn::Vpandn {
                    destination_xmm: 2,
                    left_xmm: 4,
                    right_xmm: 2,
                });
                insns.push(Insn::Vpor {
                    destination_xmm: 2,
                    left_xmm: 2,
                    right_xmm: 5,
                });
            }
            // Right-shift path in xmm0 (rshift = -s in xmm3).
            insns.push(Insn::Vpxor {
                destination_xmm: 4,
                left_xmm: 4,
                right_xmm: 4,
            });
            insns.push(Insn::Vpsubw {
                destination_xmm: 3,
                left_xmm: 4,
                right_xmm: 1,
            });
            insns.push(Insn::Vpcmpeqw {
                destination_xmm: 4,
                left_xmm: 4,
                right_xmm: 4,
            });
            insns.push(Insn::VpsrlwImm {
                destination_xmm: 4,
                source_xmm: 4,
                count: 12,
            });
            if signed {
                insns.push(Insn::Vpminsw {
                    destination_xmm: 3,
                    left_xmm: 3,
                    right_xmm: 4,
                });
            } else {
                insns.push(Insn::Vpcmpgtw {
                    destination_xmm: 4,
                    left_xmm: 3,
                    right_xmm: 4,
                });
                insns.push(Insn::Vpandn {
                    destination_xmm: 0,
                    left_xmm: 4,
                    right_xmm: 0,
                });
            }
            for (bit, shift_amount) in [(0u8, 1u8), (1, 2), (2, 4), (3, 8)] {
                insns.push(Insn::VpsllwImm {
                    destination_xmm: 4,
                    source_xmm: 3,
                    count: 15 - bit,
                });
                insns.push(Insn::VpsrawImm {
                    destination_xmm: 4,
                    source_xmm: 4,
                    count: 15,
                });
                insns.push(if signed {
                    Insn::VpsrawImm {
                        destination_xmm: 5,
                        source_xmm: 0,
                        count: shift_amount,
                    }
                } else {
                    Insn::VpsrlwImm {
                        destination_xmm: 5,
                        source_xmm: 0,
                        count: shift_amount,
                    }
                });
                insns.push(Insn::Vpand {
                    destination_xmm: 5,
                    left_xmm: 4,
                    right_xmm: 5,
                });
                insns.push(Insn::Vpandn {
                    destination_xmm: 0,
                    left_xmm: 4,
                    right_xmm: 0,
                });
                insns.push(Insn::Vpor {
                    destination_xmm: 0,
                    left_xmm: 0,
                    right_xmm: 5,
                });
            }
            // Select right-shift when s < 0, left-shift when s >= 0.
            insns.push(Insn::VpsrawImm {
                destination_xmm: 4,
                source_xmm: 1,
                count: 15,
            });
            insns.push(Insn::Vpand {
                destination_xmm: 0,
                left_xmm: 4,
                right_xmm: 0,
            });
            insns.push(Insn::Vpandn {
                destination_xmm: 2,
                left_xmm: 4,
                right_xmm: 2,
            });
            insns.push(Insn::Vpor {
                destination_xmm: destination,
                left_xmm: 0,
                right_xmm: 2,
            });
            let mut spec = pure_spec(insns, operands, 2);
            spec.clobbers = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
                MachineRegister::X86Xmm(4),
                MachineRegister::X86Xmm(5),
            ];
            Ok(spec)
        }
        Kind::PackedAbsF32x4Reg | Kind::PackedAbsF64x2Reg | Kind::PackedNegF64x2Reg => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let fam = match kind {
                Kind::PackedAbsF32x4Reg => Family::PackedAbsF32x4Reg,
                Kind::PackedAbsF64x2Reg => Family::PackedAbsF64x2Reg,
                Kind::PackedNegF64x2Reg => Family::PackedNegF64x2Reg,
                _ => unreachable!(),
            };
            check_alt(physical, alternative, fam)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (source, destination) = (
                resolve_xmm(physical, src_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let mut insns = Vec::with_capacity(if source != 0 { 4 } else { 3 });
            if source != 0 {
                insns.push(Insn::VmovapsReg {
                    destination_xmm: 0,
                    source_xmm: source,
                });
            }
            insns.push(Insn::Vpcmpeqd {
                destination_xmm: 1,
                left_xmm: 1,
                right_xmm: 1,
            });
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            match kind {
                Kind::PackedAbsF32x4Reg => {
                    insns.push(Insn::VpsrldImm {
                        destination_xmm: 1,
                        source_xmm: 1,
                        count: 1,
                    });
                    insns.push(Insn::Vpand {
                        destination_xmm: destination,
                        left_xmm: 0,
                        right_xmm: 1,
                    });
                }
                Kind::PackedAbsF64x2Reg => {
                    insns.push(Insn::VpsrlqImm {
                        destination_xmm: 1,
                        source_xmm: 1,
                        count: 1,
                    });
                    insns.push(Insn::Vpand {
                        destination_xmm: destination,
                        left_xmm: 0,
                        right_xmm: 1,
                    });
                }
                Kind::PackedNegF64x2Reg => {
                    insns.push(Insn::VpsllqImm {
                        destination_xmm: 1,
                        source_xmm: 1,
                        count: 63,
                    });
                    insns.push(Insn::Vpxor {
                        destination_xmm: destination,
                        left_xmm: 0,
                        right_xmm: 1,
                    });
                }
                _ => unreachable!(),
            }
            let mut spec = pure_spec(insns, operands, 1);
            spec.clobbers = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
            ];
            Ok(spec)
        }
        Kind::PackedReduceIntReg { op: reduce_op } => {
            use selected_instructions::PackedIntReduceOp as R;
            check_alt(physical, alternative, Family::PackedReduceIntReg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_xmm(physical, src_id)?;
            let destination = resolve_gpr(physical, dst_id)?;
            let body_len = match reduce_op {
                R::AddU8x16 | R::MinU8x16 | R::MaxU8x16 => 13,
                R::AddI16x8 | R::MinI16x8 | R::MaxI16x8 => 10,
                R::MinU16x8 | R::MaxU16x8 => 13,
                R::AddI32x4 => 7,
                R::MinI32x4 | R::MaxI32x4 => 13,
                R::MinU32x4 | R::MaxU32x4 => 17,
                R::SseAddI32x4 => 6,
                R::WidenAddU16x8 => return Err(Error::EncodedFormMismatch),
            };
            if reduce_op == R::SseAddI32x4 {
                let mut insns = Vec::with_capacity(usize::from(source != 0) + 5);
                if source != 0 {
                    insns.push(Insn::CopyPacked {
                        destination_xmm: 0,
                        source_xmm: source,
                    });
                }
                insns.push(Insn::ShuffleDoublewords {
                    destination_xmm: 1,
                    source_xmm: 0,
                    control: 0x4e,
                });
                insns.push(Insn::AddDoublewords {
                    destination_xmm: 0,
                    source_xmm: 1,
                });
                insns.push(Insn::ShuffleDoublewords {
                    destination_xmm: 1,
                    source_xmm: 0,
                    control: 0xb1,
                });
                insns.push(Insn::AddDoublewords {
                    destination_xmm: 0,
                    source_xmm: 1,
                });
                insns.push(Insn::MoveDwordToGpr {
                    destination_gpr: destination,
                    source_xmm: 0,
                });
                let mut spec = pure_spec(insns, operands, 1);
                spec.clobbers = &[
                    MachineRegister::X86Xmm(0),
                    MachineRegister::X86Xmm(1),
                    MachineRegister::X86Xmm(2),
                    MachineRegister::X86Xmm(3),
                ];
                return Ok(spec);
            }
            let mut insns = Vec::with_capacity(usize::from(source != 0) + body_len);
            if source != 0 {
                insns.push(Insn::VmovapsReg {
                    destination_xmm: 0,
                    source_xmm: source,
                });
            }
            match reduce_op {
                R::WidenAddU16x8 | R::SseAddI32x4 => return Err(Error::EncodedFormMismatch),
                R::AddU8x16 | R::MinU8x16 | R::MaxU8x16 => {
                    for shift in [8u8, 4, 2, 1] {
                        insns.push(Insn::VpsrldqImm {
                            destination_xmm: 1,
                            source_xmm: 0,
                            count: shift,
                        });
                        insns.push(match reduce_op {
                            R::AddU8x16 => Insn::Vpaddb {
                                destination_xmm: 0,
                                left_xmm: 0,
                                right_xmm: 1,
                            },
                            R::MinU8x16 => Insn::Vpminub {
                                destination_xmm: 0,
                                left_xmm: 0,
                                right_xmm: 1,
                            },
                            R::MaxU8x16 => Insn::Vpmaxub {
                                destination_xmm: 0,
                                left_xmm: 0,
                                right_xmm: 1,
                            },
                            R::AddI16x8
                            | R::MinI16x8
                            | R::MaxI16x8
                            | R::MinU16x8
                            | R::MaxU16x8
                            | R::AddI32x4
                            | R::MinI32x4
                            | R::MaxI32x4
                            | R::MinU32x4
                            | R::MaxU32x4
                            | R::WidenAddU16x8
                            | R::SseAddI32x4 => unreachable!(),
                        });
                    }
                    insns.push(Insn::Vpxor {
                        destination_xmm: 1,
                        left_xmm: 1,
                        right_xmm: 1,
                    });
                    insns.push(Insn::Vpunpcklbw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    });
                    insns.push(Insn::Vpunpcklwd {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    });
                    insns.push(Insn::Vpunpckldq {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    });
                }
                R::AddI16x8 | R::MinI16x8 | R::MaxI16x8 | R::MinU16x8 | R::MaxU16x8 => {
                    for shift in [8u8, 4, 2] {
                        insns.push(Insn::VpsrldqImm {
                            destination_xmm: 1,
                            source_xmm: 0,
                            count: shift,
                        });
                        match reduce_op {
                            R::AddI16x8 => insns.push(Insn::Vpaddw {
                                destination_xmm: 0,
                                left_xmm: 0,
                                right_xmm: 1,
                            }),
                            R::MinI16x8 => insns.push(Insn::Vpminsw {
                                destination_xmm: 0,
                                left_xmm: 0,
                                right_xmm: 1,
                            }),
                            R::MaxI16x8 => insns.push(Insn::Vpmaxsw {
                                destination_xmm: 0,
                                left_xmm: 0,
                                right_xmm: 1,
                            }),
                            R::MinU16x8 => {
                                insns.push(Insn::Vpsubusw {
                                    destination_xmm: 2,
                                    left_xmm: 0,
                                    right_xmm: 1,
                                });
                                insns.push(Insn::Vpsubw {
                                    destination_xmm: 0,
                                    left_xmm: 0,
                                    right_xmm: 2,
                                });
                            }
                            R::MaxU16x8 => {
                                insns.push(Insn::Vpsubusw {
                                    destination_xmm: 2,
                                    left_xmm: 0,
                                    right_xmm: 1,
                                });
                                insns.push(Insn::Vpaddw {
                                    destination_xmm: 0,
                                    left_xmm: 1,
                                    right_xmm: 2,
                                });
                            }
                            R::AddU8x16
                            | R::MinU8x16
                            | R::MaxU8x16
                            | R::AddI32x4
                            | R::MinI32x4
                            | R::MaxI32x4
                            | R::MinU32x4
                            | R::MaxU32x4
                            | R::WidenAddU16x8
                            | R::SseAddI32x4 => unreachable!(),
                        }
                    }
                    insns.push(Insn::Vpxor {
                        destination_xmm: 1,
                        left_xmm: 1,
                        right_xmm: 1,
                    });
                    insns.push(Insn::Vpunpcklwd {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    });
                    insns.push(Insn::Vpunpckldq {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    });
                }
                R::AddI32x4 | R::MinI32x4 | R::MaxI32x4 | R::MinU32x4 | R::MaxU32x4 => {
                    let unsigned = matches!(reduce_op, R::MinU32x4 | R::MaxU32x4);
                    if unsigned {
                        insns.push(Insn::Vpcmpeqd {
                            destination_xmm: 3,
                            left_xmm: 3,
                            right_xmm: 3,
                        });
                        insns.push(Insn::VpslldImm {
                            destination_xmm: 3,
                            source_xmm: 3,
                            count: 31,
                        });
                        insns.push(Insn::Vpxor {
                            destination_xmm: 0,
                            left_xmm: 0,
                            right_xmm: 3,
                        });
                    }
                    for shift in [8u8, 4] {
                        insns.push(Insn::VpsrldqImm {
                            destination_xmm: 1,
                            source_xmm: 0,
                            count: shift,
                        });
                        match reduce_op {
                            R::AddI32x4 => insns.push(Insn::Vpaddd {
                                destination_xmm: 0,
                                left_xmm: 0,
                                right_xmm: 1,
                            }),
                            R::MinI32x4 | R::MinU32x4 => {
                                insns.push(Insn::Vpcmpgtd {
                                    destination_xmm: 2,
                                    left_xmm: 1,
                                    right_xmm: 0,
                                });
                                insns.push(Insn::Vpand {
                                    destination_xmm: 0,
                                    left_xmm: 2,
                                    right_xmm: 0,
                                });
                                insns.push(Insn::Vpandn {
                                    destination_xmm: 1,
                                    left_xmm: 2,
                                    right_xmm: 1,
                                });
                                insns.push(Insn::Vpor {
                                    destination_xmm: 0,
                                    left_xmm: 0,
                                    right_xmm: 1,
                                });
                            }
                            R::MaxI32x4 | R::MaxU32x4 => {
                                insns.push(Insn::Vpcmpgtd {
                                    destination_xmm: 2,
                                    left_xmm: 0,
                                    right_xmm: 1,
                                });
                                insns.push(Insn::Vpand {
                                    destination_xmm: 0,
                                    left_xmm: 2,
                                    right_xmm: 0,
                                });
                                insns.push(Insn::Vpandn {
                                    destination_xmm: 1,
                                    left_xmm: 2,
                                    right_xmm: 1,
                                });
                                insns.push(Insn::Vpor {
                                    destination_xmm: 0,
                                    left_xmm: 0,
                                    right_xmm: 1,
                                });
                            }
                            R::AddU8x16
                            | R::MinU8x16
                            | R::MaxU8x16
                            | R::AddI16x8
                            | R::MinI16x8
                            | R::MaxI16x8
                            | R::MinU16x8
                            | R::MaxU16x8
                            | R::WidenAddU16x8
                            | R::SseAddI32x4 => unreachable!(),
                        }
                    }
                    if unsigned {
                        insns.push(Insn::Vpxor {
                            destination_xmm: 0,
                            left_xmm: 0,
                            right_xmm: 3,
                        });
                    }
                    insns.push(Insn::Vpxor {
                        destination_xmm: 1,
                        left_xmm: 1,
                        right_xmm: 1,
                    });
                    insns.push(Insn::Vpunpckldq {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    });
                }
            }
            insns.push(Insn::VmovqToGpr {
                destination_gpr: destination,
                source_xmm: 0,
            });
            let mut spec = pure_spec(insns, operands, 1);
            spec.clobbers = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
            ];
            Ok(spec)
        }
        Kind::PackedReduceFloatReg { op: reduce_op } => {
            use selected_instructions::PackedFloatReduceOp as R;
            check_alt(physical, alternative, Family::PackedReduceFloatReg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (source, destination) = (
                resolve_xmm(physical, src_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let body_len = match reduce_op {
                R::SumF32x4 => 4,
                R::MinF32x4 | R::MaxF32x4 => 2 * (1 + MINMAX_LEN),
                R::SumF64x2 => 2,
                R::MinF64x2 | R::MaxF64x2 => 1 + MINMAX_LEN,
            };
            let mut insns = Vec::with_capacity(usize::from(source != 0) + body_len);
            if source != 0 {
                insns.push(Insn::VmovapsReg {
                    destination_xmm: 0,
                    source_xmm: source,
                });
            }
            match reduce_op {
                R::SumF32x4 => {
                    insns.push(Insn::Vpshufd {
                        destination_xmm: 1,
                        source_xmm: 0,
                        control: 0xB1,
                    });
                    insns.push(Insn::Vaddps {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    });
                    insns.push(Insn::Vpshufd {
                        destination_xmm: 1,
                        source_xmm: 0,
                        control: 0x4E,
                    });
                    insns.push(Insn::Vaddps {
                        destination_xmm: destination,
                        left_xmm: 0,
                        right_xmm: 1,
                    });
                }
                R::MinF32x4 | R::MaxF32x4 => {
                    let is_max = matches!(reduce_op, R::MaxF32x4);
                    insns.push(Insn::Vpshufd {
                        destination_xmm: 1,
                        source_xmm: 0,
                        control: 0xB1,
                    });
                    insns.extend(float_minmax_num_insns(is_max, FloatLanes::F32x4, 0));
                    insns.push(Insn::Vpshufd {
                        destination_xmm: 1,
                        source_xmm: 0,
                        control: 0x4E,
                    });
                    insns.extend(float_minmax_num_insns(
                        is_max,
                        FloatLanes::F32x4,
                        destination,
                    ));
                }
                R::SumF64x2 => {
                    insns.push(Insn::Vpshufd {
                        destination_xmm: 1,
                        source_xmm: 0,
                        control: 0x4E,
                    });
                    insns.push(Insn::Vaddpd {
                        destination_xmm: destination,
                        left_xmm: 0,
                        right_xmm: 1,
                    });
                }
                R::MinF64x2 | R::MaxF64x2 => {
                    let is_max = matches!(reduce_op, R::MaxF64x2);
                    insns.push(Insn::Vpshufd {
                        destination_xmm: 1,
                        source_xmm: 0,
                        control: 0x4E,
                    });
                    insns.extend(float_minmax_num_insns(
                        is_max,
                        FloatLanes::F64x2,
                        destination,
                    ));
                }
            }
            let mut spec = pure_spec(insns, operands, 1);
            spec.clobbers = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
            ];
            Ok(spec)
        }
        Kind::PackedCopy128Reg => {
            check_alt(physical, alternative, Family::PackedCopy128Reg)?;
            let &[source, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source_xmm = resolve_xmm(physical, source)?;
            let destination_xmm = resolve_xmm(physical, destination)?;
            let instructions = if destination_xmm == source_xmm {
                Vec::new()
            } else {
                vec![Insn::CopyPacked {
                    destination_xmm,
                    source_xmm,
                }]
            };
            Ok(pure_spec(instructions, operands, 1))
        }
        _ => Err(Error::EncodedFormMismatch),
    }
}

fn pair_to_xmm01_len(left: u8, right: u8) -> usize {
    if left == 1 && right == 0 {
        3
    } else if left == 1 {
        1 + usize::from(right != 1)
    } else if right == 0 {
        1 + usize::from(left != 0)
    } else {
        usize::from(left != 0) + usize::from(right != 1)
    }
}

// Moves `(l, r)` into fixed scratch inputs `(xmm0, xmm1)` in the fewest moves
// without clobbering either input; uses `xmm2` as a swap temp only for `(1, 0)`.
fn push_pair_to_xmm01(insns: &mut Vec<Insn>, left: u8, right: u8) {
    if left == 1 && right == 0 {
        insns.push(Insn::VmovapsReg {
            destination_xmm: 2,
            source_xmm: 0,
        });
        insns.push(Insn::VmovapsReg {
            destination_xmm: 0,
            source_xmm: 1,
        });
        insns.push(Insn::VmovapsReg {
            destination_xmm: 1,
            source_xmm: 2,
        });
    } else if left == 1 {
        insns.push(Insn::VmovapsReg {
            destination_xmm: 0,
            source_xmm: 1,
        });
        if right != 1 {
            insns.push(Insn::VmovapsReg {
                destination_xmm: 1,
                source_xmm: right,
            });
        }
    } else if right == 0 {
        insns.push(Insn::VmovapsReg {
            destination_xmm: 1,
            source_xmm: 0,
        });
        if left != 0 {
            insns.push(Insn::VmovapsReg {
                destination_xmm: 0,
                source_xmm: left,
            });
        }
    } else {
        if left != 0 {
            insns.push(Insn::VmovapsReg {
                destination_xmm: 0,
                source_xmm: left,
            });
        }
        if right != 1 {
            insns.push(Insn::VmovapsReg {
                destination_xmm: 1,
                source_xmm: right,
            });
        }
    }
}
