use super::super::{
    Error, Family, Insn, Kind, MachineAlternativeKey, PackedSpec, RegisterViewId,
    ValidatedPhysicalRegisterModel, XMM0_TO_3, XMM0_TO_5, check_alt, pure_spec, resolve_xmms,
};
use super::{pair_to_xmm01_len, push_pair_to_xmm01, sse_binary, sse_unary};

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
            Kind::PackedSseMaterializeZero => {
                check_alt(physical, alternative, Family::PackedSseMaterializeZero)?;
                let [destination] = resolve_xmms::<1>(physical, operands)?;
                Ok(pure_spec(
                    vec![xmm2!(XorPacked, destination, destination)],
                    operands,
                    0,
                ))
            }
            Kind::PackedSseUnary128Reg { operation } => {
                check_alt(physical, alternative, Family::PackedSseUnary128Reg)?;
                let [source_xmm, destination_xmm] = resolve_xmms::<2>(physical, operands)?;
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
                let [source_xmm, count_xmm, destination_xmm] =
                    resolve_xmms::<3>(physical, operands)?;
                Ok(pure_spec(
                    vec![Insn::VpsllwUniform {
                        destination_xmm,
                        source_xmm,
                        count_xmm,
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
                let &[left, _, destination] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                if destination != left {
                    return Err(Error::EncodedFormMismatch);
                }
                let [_, source_xmm, destination_xmm] = resolve_xmms::<3>(physical, operands)?;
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
                let [source_xmm, destination_xmm] = resolve_xmms::<2>(physical, operands)?;
                // Keep the even words in each half, then the even doublewords.
                // MOVQ clears the upper half as required by the narrow result.
                // No arithmetic conversion can saturate an out-of-range input.
                Ok(pure_spec(
                    vec![
                        xmm2!(ShuffleLowWords, destination_xmm, source_xmm, control = 0x88),
                        xmm2!(
                            ShuffleHighWords,
                            destination_xmm,
                            destination_xmm,
                            control = 0x88
                        ),
                        xmm2!(
                            ShuffleDoublewords,
                            destination_xmm,
                            destination_xmm,
                            control = 0x88
                        ),
                        xmm2!(CopyLowQuadZeroExtend, destination_xmm, destination_xmm),
                    ],
                    operands,
                    1,
                ))
            }
            Kind::PackedShiftLanesI16x8Reg | Kind::PackedShiftLanesU16x8Reg => {
                let signed = matches!(kind, Kind::PackedShiftLanesI16x8Reg);
                let family = if signed {
                    Family::PackedShiftLanesI16x8Reg
                } else {
                    Family::PackedShiftLanesU16x8Reg
                };
                check_alt(physical, alternative, family)?;
                let [left, right, destination] = resolve_xmms::<3>(physical, operands)?;
                let mut instructions = Vec::with_capacity(
                    pair_to_xmm01_len(left, right) + if signed { 64 } else { 65 },
                );
                push_pair_to_xmm01(&mut instructions, left, right);
                // Sign-extend low byte of shift lanes (matches AArch64 sshl/ushl).
                instructions.extend([
                    xmm2!(VpsllwImm, 1, 1, count = 8),
                    xmm2!(VpsrawImm, 1, 1, count = 8),
                    // Left-shift path in xmm2.
                    xmm2!(VmovapsReg, 2, 0),
                    xmm3!(Vpcmpeqw, 3, 3, 3),
                    xmm2!(VpsrlwImm, 3, 3, count = 12),
                    xmm3!(Vpcmpgtw, 3, 1, 3),
                    xmm3!(Vpandn, 2, 3, 2),
                ]);
                for (bit, shift_amount) in [(0u8, 1u8), (1, 2), (2, 4), (3, 8)] {
                    instructions.extend([
                        xmm2!(VpsllwImm, 4, 1, count = 15 - bit),
                        xmm2!(VpsrawImm, 4, 4, count = 15),
                        xmm2!(VpsllwImm, 5, 2, count = shift_amount),
                        xmm3!(Vpand, 5, 4, 5),
                        xmm3!(Vpandn, 2, 4, 2),
                        xmm3!(Vpor, 2, 2, 5),
                    ]);
                }
                // Right-shift path in xmm0 (rshift = -s in xmm3).
                instructions.extend([
                    xmm3!(Vpxor, 4, 4, 4),
                    xmm3!(Vpsubw, 3, 4, 1),
                    xmm3!(Vpcmpeqw, 4, 4, 4),
                    xmm2!(VpsrlwImm, 4, 4, count = 12),
                ]);
                if signed {
                    instructions.push(xmm3!(Vpminsw, 3, 3, 4));
                } else {
                    instructions.extend([xmm3!(Vpcmpgtw, 4, 3, 4), xmm3!(Vpandn, 0, 4, 0)]);
                }
                for (bit, shift_amount) in [(0u8, 1u8), (1, 2), (2, 4), (3, 8)] {
                    instructions.extend([
                        xmm2!(VpsllwImm, 4, 3, count = 15 - bit),
                        xmm2!(VpsrawImm, 4, 4, count = 15),
                        if signed {
                            xmm2!(VpsrawImm, 5, 0, count = shift_amount)
                        } else {
                            xmm2!(VpsrlwImm, 5, 0, count = shift_amount)
                        },
                        xmm3!(Vpand, 5, 4, 5),
                        xmm3!(Vpandn, 0, 4, 0),
                        xmm3!(Vpor, 0, 0, 5),
                    ]);
                }
                // Select right-shift when s < 0, left-shift when s >= 0.
                instructions.extend([
                    xmm2!(VpsrawImm, 4, 1, count = 15),
                    xmm3!(Vpand, 0, 4, 0),
                    xmm3!(Vpandn, 2, 4, 2),
                    xmm3!(Vpor, destination, 0, 2),
                ]);
                Ok(pure_spec(instructions, operands, 2).with_regs(XMM0_TO_5))
            }
            _ => {
                // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
                #[allow(clippy::wildcard_enum_match_arm)]
                let (family, shift_instruction, negate) = match kind {
                    Kind::PackedAbsF32x4Reg => (
                        Family::PackedAbsF32x4Reg,
                        xmm2!(VpsrldImm, 1, 1, count = 1),
                        false,
                    ),
                    Kind::PackedAbsF64x2Reg => (
                        Family::PackedAbsF64x2Reg,
                        xmm2!(VpsrlqImm, 1, 1, count = 1),
                        false,
                    ),
                    Kind::PackedNegF64x2Reg => (
                        Family::PackedNegF64x2Reg,
                        xmm2!(VpsllqImm, 1, 1, count = 63),
                        true,
                    ),
                    _ => {
                        handled = false;
                        return Err(Error::EncodedFormMismatch);
                    }
                };
                check_alt(physical, alternative, family)?;
                let [source, destination] = resolve_xmms::<2>(physical, operands)?;
                let mut instructions = Vec::with_capacity(if source != 0 { 4 } else { 3 });
                if source != 0 {
                    instructions.push(xmm2!(VmovapsReg, 0, source));
                }
                instructions.extend([
                    xmm3!(Vpcmpeqd, 1, 1, 1),
                    shift_instruction,
                    if negate {
                        xmm3!(Vpxor, destination, 0, 1)
                    } else {
                        xmm3!(Vpand, destination, 0, 1)
                    },
                ]);
                Ok(pure_spec(instructions, operands, 1).with_regs(XMM0_TO_3))
            }
        }
    })();
    handled.then_some(result)
}
