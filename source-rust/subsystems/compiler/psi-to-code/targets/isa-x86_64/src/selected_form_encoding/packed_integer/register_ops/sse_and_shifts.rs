use calling_conventions::MachineRegister;

use super::super::{
    Error, Family, Insn, Kind, MachineAlternativeKey, PackedSpec, RegisterViewId,
    ValidatedPhysicalRegisterModel, check_alt, pure_spec, resolve_xmm,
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
                let &[dst_id] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let destination = resolve_xmm(physical, dst_id)?;
                Ok(pure_spec(
                    vec![xmm2!(XorPacked, destination, destination)],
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
                let mut insns = Vec::with_capacity(
                    pair_to_xmm01_len(left, right) + if signed { 64 } else { 65 },
                );
                push_pair_to_xmm01(&mut insns, left, right);
                // Sign-extend low byte of shift lanes (matches AArch64 sshl/ushl).
                insns.push(xmm2!(VpsllwImm, 1, 1, count = 8));
                insns.push(xmm2!(VpsrawImm, 1, 1, count = 8));
                // Left-shift path in xmm2.
                insns.push(xmm2!(VmovapsReg, 2, 0));
                insns.push(xmm3!(Vpcmpeqw, 3, 3, 3));
                insns.push(xmm2!(VpsrlwImm, 3, 3, count = 12));
                insns.push(xmm3!(Vpcmpgtw, 3, 1, 3));
                insns.push(xmm3!(Vpandn, 2, 3, 2));
                for (bit, shift_amount) in [(0u8, 1u8), (1, 2), (2, 4), (3, 8)] {
                    insns.push(xmm2!(VpsllwImm, 4, 1, count = 15 - bit));
                    insns.push(xmm2!(VpsrawImm, 4, 4, count = 15));
                    insns.push(xmm2!(VpsllwImm, 5, 2, count = shift_amount));
                    insns.push(xmm3!(Vpand, 5, 4, 5));
                    insns.push(xmm3!(Vpandn, 2, 4, 2));
                    insns.push(xmm3!(Vpor, 2, 2, 5));
                }
                // Right-shift path in xmm0 (rshift = -s in xmm3).
                insns.push(xmm3!(Vpxor, 4, 4, 4));
                insns.push(xmm3!(Vpsubw, 3, 4, 1));
                insns.push(xmm3!(Vpcmpeqw, 4, 4, 4));
                insns.push(xmm2!(VpsrlwImm, 4, 4, count = 12));
                if signed {
                    insns.push(xmm3!(Vpminsw, 3, 3, 4));
                } else {
                    insns.push(xmm3!(Vpcmpgtw, 4, 3, 4));
                    insns.push(xmm3!(Vpandn, 0, 4, 0));
                }
                for (bit, shift_amount) in [(0u8, 1u8), (1, 2), (2, 4), (3, 8)] {
                    insns.push(xmm2!(VpsllwImm, 4, 3, count = 15 - bit));
                    insns.push(xmm2!(VpsrawImm, 4, 4, count = 15));
                    insns.push(if signed {
                        xmm2!(VpsrawImm, 5, 0, count = shift_amount)
                    } else {
                        xmm2!(VpsrlwImm, 5, 0, count = shift_amount)
                    });
                    insns.push(xmm3!(Vpand, 5, 4, 5));
                    insns.push(xmm3!(Vpandn, 0, 4, 0));
                    insns.push(xmm3!(Vpor, 0, 0, 5));
                }
                // Select right-shift when s < 0, left-shift when s >= 0.
                insns.push(xmm2!(VpsrawImm, 4, 1, count = 15));
                insns.push(xmm3!(Vpand, 0, 4, 0));
                insns.push(xmm3!(Vpandn, 2, 4, 2));
                insns.push(xmm3!(Vpor, destination, 0, 2));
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
                let &[source_id, destination_id] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let source = resolve_xmm(physical, source_id)?;
                let destination = resolve_xmm(physical, destination_id)?;
                let mut instructions = Vec::with_capacity(if source != 0 { 4 } else { 3 });
                if source != 0 {
                    instructions.push(xmm2!(VmovapsReg, 0, source));
                }
                instructions.push(xmm3!(Vpcmpeqd, 1, 1, 1));
                instructions.push(shift_instruction);
                instructions.push(if negate {
                    xmm3!(Vpxor, destination, 0, 1)
                } else {
                    xmm3!(Vpand, destination, 0, 1)
                });
                let mut spec = pure_spec(instructions, operands, 1);
                spec.clobbers = &[
                    MachineRegister::X86Xmm(0),
                    MachineRegister::X86Xmm(1),
                    MachineRegister::X86Xmm(2),
                    MachineRegister::X86Xmm(3),
                ];
                Ok(spec)
            }
        }
    })();
    handled.then_some(result)
}
