use calling_conventions::MachineRegister;

use super::super::{
    Error, Family, Insn, Kind, MachineAlternativeKey, PackedSpec, RegisterViewId,
    ValidatedPhysicalRegisterModel, XMM0_TO_3, XMM0_TO_4, XMM0_TO_5, XMM01, carryless_fold,
    check_alt, pure_spec, resolve_xmm, signed_word_distance, table_lookup_2_u8x16_seq,
    table_selectors, width_changes,
};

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
                    xmm3!(Vpclmulqdq, s0, left, right, high = false),
                    xmm3!(Vpclmulqdq, s1, left, right, high = true),
                    xmm3!(Vpxor, s0, s0, s1),
                    xmm3!(Vpxor, destination, s0, third),
                ];
                let mut spec = pure_spec(insns, operands, 3);
                spec.clobbers = XMM0_TO_5;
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
                    xmm3!(Vpand, scratch, mask, when_true),
                    xmm3!(Vpandn, destination, mask, when_false),
                    xmm3!(Vpor, destination, scratch, destination),
                ];
                let mut spec = pure_spec(insns, operands, 3);
                spec.clobbers = XMM0_TO_4;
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
                insns.push(xmm3!(Vpxor, destination, destination, destination));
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
                spec.clobbers = XMM0_TO_3;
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
                    insns.push(xmm3!(Vpunpckhqdq, first_dst, first_src, first_src));
                    insns.push(xmm2!(Vpmovzxbw, first_dst, first_dst));
                    insns.push(xmm3!(Vpunpckhqdq, second_dst, second_src, second_src));
                    insns.push(xmm2!(Vpmovzxbw, second_dst, second_dst));
                } else {
                    insns.push(xmm2!(Vpmovzxbw, first_dst, first_src));
                    insns.push(xmm2!(Vpmovzxbw, second_dst, second_src));
                }
                insns.push(xmm3!(Vpaddw, destination, first_dst, second_dst));
                let mut spec = pure_spec(insns, operands, 2);
                spec.clobbers = XMM0_TO_3;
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
                        xmm3!(Vpxor, zero, zero, zero),
                        xmm3!(Vpunpcklbw, destination, left, zero),
                        xmm3!(Vpmullw, destination, destination, destination),
                    ]
                } else {
                    let (first_src, second_src) = if destination != right {
                        (left, right)
                    } else {
                        (right, left)
                    };
                    vec![
                        xmm3!(Vpxor, zero, zero, zero),
                        xmm3!(Vpunpcklbw, destination, first_src, zero),
                        xmm3!(Vpunpcklbw, zero, second_src, zero),
                        xmm3!(Vpmullw, destination, destination, zero),
                    ]
                };
                let mut spec = pure_spec(insns, operands, 2);
                spec.clobbers = XMM0_TO_3;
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
                        xmm3!(Vpxor, zero, zero, zero),
                        xmm3!(Vpunpcklbw, zero, first, zero),
                        xmm3!(Vpmullw, zero, zero, zero),
                        xmm3!(Vpaddw, destination, third, zero),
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
                        xmm3!(Vpxor, zero, zero, zero),
                        xmm3!(Vpunpcklbw, t1, first, zero),
                        xmm3!(Vpunpcklbw, zero, second, zero),
                        xmm3!(Vpmullw, t1, t1, zero),
                        xmm3!(Vpaddw, destination, third, t1),
                    ]
                };
                let mut spec = pure_spec(insns, operands, 3);
                spec.clobbers = XMM0_TO_3;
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
                insns.push(xmm3!(Vpcmpeqw, bias, bias, bias));
                if count == 0 {
                    // Clamp u16 lanes to [0, 255] via saturating add 0xFF00 then sub 0xFF00.
                    insns.push(xmm2!(VpsllwImm, bias, bias, count = 8));
                    insns.push(xmm3!(Vpaddusw, scratch, source, bias));
                    insns.push(xmm3!(Vpsubw, scratch, scratch, bias));
                } else {
                    // Materialize 1 << (count - 1) in all 8 u16 lanes, saturating-add, logical-shift.
                    insns.push(xmm2!(VpsrlwImm, bias, bias, count = 15));
                    if count > 1 {
                        insns.push(xmm2!(VpsllwImm, bias, bias, count = count - 1));
                    }
                    insns.push(xmm3!(Vpaddusw, scratch, source, bias));
                    insns.push(xmm2!(VpsrlwImm, scratch, scratch, count = count));
                }
                insns.push(xmm3!(Vpackuswb, destination, scratch, scratch));
                let mut spec = pure_spec(insns, operands, 1);
                spec.clobbers = XMM0_TO_3;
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
                let prod_register = if destination != third {
                    destination
                } else {
                    (0..4)
                        .find(|&candidate| {
                            candidate != first && candidate != second && candidate != third
                        })
                        .expect("four candidates minus at most three distinct inputs when d == c")
                };
                let combine = if is_sub {
                    xmm3!(Vpsubw, destination, third, prod_register)
                } else {
                    xmm3!(Vpaddw, destination, third, prod_register)
                };
                let mut spec = pure_spec(
                    vec![xmm3!(Vpmullw, prod_register, first, second), combine],
                    operands,
                    3,
                );
                spec.clobbers = XMM0_TO_3;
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
                        xmm3!(Vpmulhrsw, destination, left, right),
                        xmm3!(Vpcmpeqw, scratch, scratch, scratch),
                        xmm2!(VpsllwImm, scratch, scratch, count = 15),
                        xmm3!(Vpcmpeqw, scratch, destination, scratch),
                        xmm3!(Vpxor, destination, destination, scratch),
                    ],
                    operands,
                    2,
                );
                spec.clobbers = XMM0_TO_3;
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
                instructions.push(xmm3!(Vpshufb, result, table, result));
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
                    vec![xmm3!(Vpshufb, result, table, indices)],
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
                    vec![xmm3!(Vpmulhrsw, result, left, right)],
                    operands,
                    2,
                ))
            }
            Kind::PackedTableLookup2U8x16Reg => {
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
                spec.clobbers = XMM0_TO_5;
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
