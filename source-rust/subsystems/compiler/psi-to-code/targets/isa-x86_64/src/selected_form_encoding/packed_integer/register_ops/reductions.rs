use calling_conventions::MachineRegister;

use super::super::{
    Error, Family, FloatLanes, Insn, Kind, MINMAX_LEN, MachineAlternativeKey, PackedSpec,
    RegisterViewId, ValidatedPhysicalRegisterModel, check_alt, float_minmax_num_insns, pure_spec,
    resolve_gpr, resolve_xmm,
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
            _ => {
                handled = false;
                Err(Error::EncodedFormMismatch)
            }
        }
    })();
    handled.then_some(result)
}
