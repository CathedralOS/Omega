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
                let mut insns = Vec::with_capacity(
                    pair_to_xmm01_len(left, right) + if signed { 64 } else { 65 },
                );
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
            _ => {
                handled = false;
                Err(Error::EncodedFormMismatch)
            }
        }
    })();
    handled.then_some(result)
}
