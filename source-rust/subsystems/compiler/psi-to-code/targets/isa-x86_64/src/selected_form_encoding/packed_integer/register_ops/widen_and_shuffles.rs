use crate::x86_64_encoding::crypto::{CryptoInstruction, CryptoOperation};
use calling_conventions::MachineRegister;

use super::super::{
    Error, Family, Insn, Kind, MachineAlternativeKey, PackedSpec, RegisterViewId,
    ValidatedPhysicalRegisterModel, XMM0_TO_3, XMM0_TO_4, XMM0_TO_5, carryless_fold, check_alt,
    pick_xmm_scratches, pure_spec, resolve_xmms, signed_word_distance, table_lookup_2_u8x16_seq,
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
            Kind::PackedUnaryRoundReg { round } => {
                use selected_instructions::PackedUnaryRound::*;
                check_alt(physical, alternative, Family::PackedUnaryRoundReg)?;
                let [source_xmm, destination_xmm] = resolve_xmms::<2>(physical, operands)?;
                let operation = match round {
                    AesInverseMixColumns => CryptoOperation::AesInverseMixColumns,
                    AesMixColumns => return Err(Error::EncodedFormMismatch),
                };
                Ok(pure_spec(
                    vec![Insn::Crypto(CryptoInstruction {
                        operation,
                        destination_xmm,
                        source_xmm,
                    })],
                    operands,
                    1,
                ))
            }
            Kind::PackedBinaryRoundReg { round } => {
                use selected_instructions::PackedBinaryRound::*;
                check_alt(physical, alternative, Family::PackedBinaryRoundReg)?;
                let [state, source_xmm, destination_xmm] = resolve_xmms::<3>(physical, operands)?;
                let operation = match round {
                    AesEncryptRound => CryptoOperation::AesEncryptRound,
                    AesEncryptLastRound => CryptoOperation::AesEncryptLastRound,
                    AesDecryptRound => CryptoOperation::AesDecryptRound,
                    AesDecryptLastRound => CryptoOperation::AesDecryptLastRound,
                    Sha256Message1 => CryptoOperation::Sha256Message1,
                    Sha256Message2 => CryptoOperation::Sha256Message2,
                    AesEncryptAfterKey | AesDecryptAfterKey | RotateAndExclusiveOr1 => {
                        return Err(Error::EncodedFormMismatch);
                    }
                };
                let mut sequence = Vec::with_capacity(2);
                if state != destination_xmm {
                    if source_xmm == destination_xmm {
                        return Err(Error::EncodedFormMismatch);
                    }
                    sequence.push(xmm2!(CopyPacked, destination_xmm, state));
                }
                sequence.push(Insn::Crypto(CryptoInstruction {
                    operation,
                    destination_xmm,
                    source_xmm,
                }));
                Ok(pure_spec(sequence, operands, 2))
            }
            Kind::PackedTernaryRoundReg { round } => {
                use selected_instructions::PackedTernaryRound::*;
                check_alt(physical, alternative, Family::PackedTernaryRoundReg)?;
                let [state, source_xmm, words, result] = resolve_xmms::<4>(physical, operands)?;
                match round {
                    Sha256Rounds2 => {
                        // The allocator can use any of the four clobbers
                        // as an input on its last use. Save the right input
                        // if loading the implicit message would destroy it.
                        let mut sequence = Vec::with_capacity(5);
                        let source_xmm = if source_xmm == 0 && words != 0 {
                            let [saved] = pick_xmm_scratches(4, &[0, state, words]);
                            sequence.push(xmm2!(CopyPacked, saved, source_xmm));
                            saved
                        } else {
                            source_xmm
                        };
                        // Capture the old state before writing XMM0. At most
                        // three registers are excluded at either choice.
                        let [working] = pick_xmm_scratches(4, &[0, source_xmm, words]);
                        if state != working {
                            sequence.push(xmm2!(CopyPacked, working, state));
                        }
                        if words != 0 {
                            sequence.push(xmm2!(CopyPacked, 0, words));
                        }
                        sequence.push(Insn::Crypto(CryptoInstruction {
                            operation: CryptoOperation::Sha256Rounds2,
                            destination_xmm: working,
                            source_xmm,
                        }));
                        if result != working {
                            sequence.push(xmm2!(CopyPacked, result, working));
                        }
                        Ok(pure_spec(sequence, operands, 3).with_regs(XMM0_TO_3))
                    }
                    Sha256HashUpper | Sha256HashLower | Sha256Schedule1 | ExclusiveOr3
                    | BitClearExclusiveOr => Err(Error::EncodedFormMismatch),
                }
            }
            Kind::PackedClmulProductU64x2Reg { lanes } => {
                check_alt(physical, alternative, Family::PackedClmulProductU64x2Reg)?;
                let [left, right, result] = resolve_xmms::<3>(physical, operands)?;
                if lanes >= 4 {
                    return Err(Error::EncodedFormMismatch);
                }
                let immediate = (lanes & 1) | ((lanes & 2) << 3);
                Ok(pure_spec(
                    vec![xmm3!(
                        Vpclmulqdq,
                        result,
                        left,
                        right,
                        immediate = immediate
                    )],
                    operands,
                    2,
                ))
            }
            Kind::PackedClmulStepU64x2Reg => {
                check_alt(physical, alternative, Family::PackedClmulStepU64x2Reg)?;
                let [left, right, result] = resolve_xmms::<3>(physical, operands)?;
                let [scratch] = pick_xmm_scratches::<1>(4, &[left, right, result]);
                Ok(pure_spec(
                    carryless_fold(left, right, result, scratch).to_vec(),
                    operands,
                    2,
                )
                .with_regs(XMM0_TO_3))
            }
            Kind::PackedClmulXorU64x2Reg => {
                check_alt(physical, alternative, Family::PackedClmulXorU64x2Reg)?;
                let [left, right, third, destination] = resolve_xmms::<4>(physical, operands)?;
                let [first_scratch, second_scratch] =
                    pick_xmm_scratches::<2>(6, &[left, right, third, destination]);
                let instructions = vec![
                    xmm3!(Vpclmulqdq, first_scratch, left, right, immediate = 0x00),
                    xmm3!(Vpclmulqdq, second_scratch, left, right, immediate = 0x11),
                    xmm3!(Vpxor, first_scratch, first_scratch, second_scratch),
                    xmm3!(Vpxor, destination, first_scratch, third),
                ];
                Ok(pure_spec(instructions, operands, 3).with_regs(XMM0_TO_5))
            }
            Kind::PackedBitSelectI16x8Reg => {
                check_alt(physical, alternative, Family::PackedBitSelectI16x8Reg)?;
                let [mask, when_true, when_false, destination] =
                    resolve_xmms::<4>(physical, operands)?;
                let [scratch] =
                    pick_xmm_scratches::<1>(5, &[mask, when_true, when_false, destination]);
                let instructions = vec![
                    xmm3!(Vpand, scratch, mask, when_true),
                    xmm3!(Vpandn, destination, mask, when_false),
                    xmm3!(Vpor, destination, scratch, destination),
                ];
                Ok(pure_spec(instructions, operands, 3).with_regs(XMM0_TO_4))
            }
            Kind::PackedShuffleGeneralI16x8Reg { lanes } => {
                if lanes.iter().any(|&lane| lane >= 16) {
                    return Err(Error::EncodedFormMismatch);
                }
                check_alt(physical, alternative, Family::PackedShuffleGeneralI16x8Reg)?;
                let [first_input, second_input, destination] =
                    resolve_xmms::<3>(physical, operands)?;
                if destination == first_input || destination == second_input {
                    return Err(Error::EncodedFormMismatch);
                }
                let mut instructions = Vec::with_capacity(17);
                instructions.push(xmm3!(Vpxor, destination, destination, destination));
                for (destination_lane, &source_lane) in lanes.iter().enumerate() {
                    instructions.push(Insn::Vpextrw {
                        destination_gpr: 0,
                        source_xmm: if source_lane >= 8 {
                            second_input
                        } else {
                            first_input
                        },
                        lane: source_lane & 7,
                    });
                    instructions.push(Insn::Vpinsrw {
                        destination_xmm: destination,
                        source_xmm: destination,
                        source_gpr: 0,
                        lane: destination_lane as u8,
                    });
                }
                Ok(pure_spec(instructions, operands, 2).with_regs(&[MachineRegister::X86Rax]))
            }
            Kind::PackedWidenI16x4ToI32x4Reg
            | Kind::PackedWidenLowI16x8ToI32x4Reg
            | Kind::PackedWidenHighI16x8ToI32x4Reg
            | Kind::PackedWidenDupU8x4ToI16x8Reg
            | Kind::PackedNarrowI32x4ToI16x4SaturatingReg
            | Kind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
            | Kind::PackedRoundingShiftRightArithmeticI32x4Reg { .. } => {
                width_changes::register(physical, kind, alternative, operands)
            }
            Kind::PackedAbsDiffI16x8Reg => {
                check_alt(physical, alternative, Family::PackedAbsDiffI16x8Reg)?;
                let [left, right, destination] = resolve_xmms::<3>(physical, operands)?;
                let [scratch] = pick_xmm_scratches::<1>(4, &[left, right, destination]);
                Ok(pure_spec(
                    signed_word_distance(left, right, destination, scratch).to_vec(),
                    operands,
                    2,
                )
                .with_regs(XMM0_TO_3))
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
                let [left, right, destination] = resolve_xmms::<3>(physical, operands)?;
                let [scratch] = pick_xmm_scratches::<1>(4, &[left, right, destination]);
                let mut instructions = Vec::with_capacity(if is_high { 5 } else { 3 });
                let (first_dst, first_src, second_dst, second_src) = if destination != right {
                    (destination, left, scratch, right)
                } else {
                    (scratch, left, destination, right)
                };
                if is_high {
                    instructions.extend([
                        xmm3!(Vpunpckhqdq, first_dst, first_src, first_src),
                        xmm2!(Vpmovzxbw, first_dst, first_dst),
                        xmm3!(Vpunpckhqdq, second_dst, second_src, second_src),
                        xmm2!(Vpmovzxbw, second_dst, second_dst),
                    ]);
                } else {
                    instructions.extend([
                        xmm2!(Vpmovzxbw, first_dst, first_src),
                        xmm2!(Vpmovzxbw, second_dst, second_src),
                    ]);
                }
                instructions.push(xmm3!(Vpaddw, destination, first_dst, second_dst));
                Ok(pure_spec(instructions, operands, 2).with_regs(XMM0_TO_3))
            }
            Kind::PackedWidenMulU8x8ToU16x8Reg => {
                check_alt(physical, alternative, Family::PackedWidenMulU8x8ToU16x8Reg)?;
                let [left, right, destination] = resolve_xmms::<3>(physical, operands)?;
                let [zero] = pick_xmm_scratches::<1>(4, &[left, right, destination]);
                let instructions = if left == right {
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
                Ok(pure_spec(instructions, operands, 2).with_regs(XMM0_TO_3))
            }
            Kind::PackedWidenMulAddU8x8ToU16x8Reg => {
                check_alt(
                    physical,
                    alternative,
                    Family::PackedWidenMulAddU8x8ToU16x8Reg,
                )?;
                let [first, second, third, destination] = resolve_xmms::<4>(physical, operands)?;
                let instructions = if first == second {
                    let [zero] = pick_xmm_scratches::<1>(4, &[first, third]);
                    vec![
                        xmm3!(Vpxor, zero, zero, zero),
                        xmm3!(Vpunpcklbw, zero, first, zero),
                        xmm3!(Vpmullw, zero, zero, zero),
                        xmm3!(Vpaddw, destination, third, zero),
                    ]
                } else {
                    let [zero] = pick_xmm_scratches::<1>(4, &[first, second, third]);
                    let scratch = (0..4)
                        .find(|&candidate| {
                            candidate != zero
                                && candidate != first
                                && candidate != second
                                && candidate != third
                        })
                        .or_else(|| {
                            (0..4).find(|&candidate| {
                                candidate != zero && candidate != second && candidate != third
                            })
                        })
                        .expect("four candidates minus at most three distinct regs");
                    vec![
                        xmm3!(Vpxor, zero, zero, zero),
                        xmm3!(Vpunpcklbw, scratch, first, zero),
                        xmm3!(Vpunpcklbw, zero, second, zero),
                        xmm3!(Vpmullw, scratch, scratch, zero),
                        xmm3!(Vpaddw, destination, third, scratch),
                    ]
                };
                Ok(pure_spec(instructions, operands, 3).with_regs(XMM0_TO_3))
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
                let [source, destination] = resolve_xmms::<2>(physical, operands)?;
                let [bias, scratch] = pick_xmm_scratches::<2>(4, &[source, destination]);
                let mut instructions = Vec::with_capacity(if count <= 1 { 5 } else { 6 });
                instructions.push(xmm3!(Vpcmpeqw, bias, bias, bias));
                if count == 0 {
                    // Clamp u16 lanes to [0, 255] via saturating add 0xFF00 then sub 0xFF00.
                    instructions.extend([
                        xmm2!(VpsllwImm, bias, bias, count = 8),
                        xmm3!(Vpaddusw, scratch, source, bias),
                        xmm3!(Vpsubw, scratch, scratch, bias),
                    ]);
                } else {
                    // Materialize 1 << (count - 1) in all 8 u16 lanes, saturating-add, logical-shift.
                    instructions.push(xmm2!(VpsrlwImm, bias, bias, count = 15));
                    if count > 1 {
                        instructions.push(xmm2!(VpsllwImm, bias, bias, count = count - 1));
                    }
                    instructions.extend([
                        xmm3!(Vpaddusw, scratch, source, bias),
                        xmm2!(VpsrlwImm, scratch, scratch, count = count),
                    ]);
                }
                instructions.push(xmm3!(Vpackuswb, destination, scratch, scratch));
                Ok(pure_spec(instructions, operands, 1).with_regs(XMM0_TO_3))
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
                let [first, second, third, destination] = resolve_xmms::<4>(physical, operands)?;
                let product_register = if destination != third {
                    destination
                } else {
                    pick_xmm_scratches::<1>(4, &[first, second, third])[0]
                };
                let combine = if is_sub {
                    xmm3!(Vpsubw, destination, third, product_register)
                } else {
                    xmm3!(Vpaddw, destination, third, product_register)
                };
                Ok(pure_spec(
                    vec![xmm3!(Vpmullw, product_register, first, second), combine],
                    operands,
                    3,
                )
                .with_regs(XMM0_TO_3))
            }
            Kind::PackedMulHighRoundScaleI16x8Reg => {
                check_alt(
                    physical,
                    alternative,
                    Family::PackedMulHighRoundScaleI16x8Reg,
                )?;
                let [left, right, destination] = resolve_xmms::<3>(physical, operands)?;
                let [scratch] = pick_xmm_scratches::<1>(4, &[left, right, destination]);
                // `vpmulhrsw` matches saturating Q15 (`sqrdmulh`) on every pair except
                // `(-32768, -32768)`, which wraps to `0x8000` and is the only input
                // pair that can produce `0x8000`. XORing with the `== 0x8000` mask
                // flips it to `0x7FFF` (+32767).
                Ok(pure_spec(
                    vec![
                        xmm3!(Vpmulhrsw, destination, left, right),
                        xmm3!(Vpcmpeqw, scratch, scratch, scratch),
                        xmm2!(VpsllwImm, scratch, scratch, count = 15),
                        xmm3!(Vpcmpeqw, scratch, destination, scratch),
                        xmm3!(Vpxor, destination, destination, scratch),
                    ],
                    operands,
                    2,
                )
                .with_regs(XMM0_TO_3))
            }
            Kind::PackedTblU8x16Reg => {
                check_alt(physical, alternative, Family::PackedTblU8x16Reg)?;
                let [table, indices, result] = resolve_xmms::<3>(physical, operands)?;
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
                let [indices, result] = resolve_xmms::<2>(physical, operands)?;
                if result == indices {
                    return Err(Error::EncodedFormMismatch);
                }
                Ok(pure_spec(
                    Vec::from(table_selectors(result, indices)),
                    operands,
                    1,
                ))
            }
            Kind::PackedTableLookup2U8x16Reg => {
                check_alt(physical, alternative, Family::PackedTableLookup2U8x16Reg)?;
                let [
                    first_table_xmm,
                    second_table_xmm,
                    indices_xmm,
                    destination_xmm,
                ] = resolve_xmms::<4>(physical, operands)?;
                let scratch_registers =
                    pick_xmm_scratches::<3>(6, &[first_table_xmm, second_table_xmm, indices_xmm]);
                Ok(pure_spec(
                    table_lookup_2_u8x16_seq(
                        first_table_xmm,
                        second_table_xmm,
                        indices_xmm,
                        destination_xmm,
                        scratch_registers,
                    ),
                    operands,
                    3,
                )
                .with_regs(XMM0_TO_5))
            }
            _ => {
                handled = false;
                Err(Error::EncodedFormMismatch)
            }
        }
    })();
    handled.then_some(result)
}
