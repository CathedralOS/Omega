use calling_conventions::MachineRegister;

use super::super::{
    Error, Family, Insn, Kind, MachineAlternativeKey, PackedSpec, RegisterViewId,
    ValidatedPhysicalRegisterModel, carryless_fold, check_alt, pure_spec, resolve_xmm,
    signed_word_distance, table_lookup_2_u8x16_seq, table_selectors, width_changes,
};
use super::XMM01;

pub(super) fn try_spec(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<PackedSpec, Error>> {
    let mut handled = true;
    let result = (|| -> Result<PackedSpec, Error> {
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
                        .find(|&cand| {
                            cand != zero && cand != first && cand != second && cand != third
                        })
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
            _ => {
                handled = false;
                Err(Error::EncodedFormMismatch)
            }
        }
    })();
    handled.then_some(result)
}
