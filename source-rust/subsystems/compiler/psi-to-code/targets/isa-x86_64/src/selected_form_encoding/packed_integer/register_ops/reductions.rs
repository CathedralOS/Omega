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
                use selected_instructions::PackedIntReduceOp as ReduceOp;

                enum IntReduceStage {
                    Byte(Insn),
                    Word(Insn, Option<Insn>),
                    Dword {
                        unsigned: bool,
                        compare_order: Option<(u8, u8)>,
                    },
                }

                check_alt(physical, alternative, Family::PackedReduceIntReg)?;
                let &[source_id, destination_id] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let source = resolve_xmm(physical, source_id)?;
                let destination = resolve_gpr(physical, destination_id)?;
                macro_rules! xmm3 {
                    ($insn:ident, $dest:expr, $left:expr, $right:expr) => {
                        Insn::$insn {
                            destination_xmm: $dest,
                            left_xmm: $left,
                            right_xmm: $right,
                        }
                    };
                }
                let (stage, body_len) = match reduce_op {
                    ReduceOp::AddU8x16 => (IntReduceStage::Byte(xmm3!(Vpaddb, 0, 0, 1)), 13),
                    ReduceOp::MinU8x16 => (IntReduceStage::Byte(xmm3!(Vpminub, 0, 0, 1)), 13),
                    ReduceOp::MaxU8x16 => (IntReduceStage::Byte(xmm3!(Vpmaxub, 0, 0, 1)), 13),
                    ReduceOp::AddI16x8 => (IntReduceStage::Word(xmm3!(Vpaddw, 0, 0, 1), None), 10),
                    ReduceOp::MinI16x8 => (IntReduceStage::Word(xmm3!(Vpminsw, 0, 0, 1), None), 10),
                    ReduceOp::MaxI16x8 => (IntReduceStage::Word(xmm3!(Vpmaxsw, 0, 0, 1), None), 10),
                    ReduceOp::MinU16x8 => (
                        IntReduceStage::Word(
                            xmm3!(Vpsubusw, 2, 0, 1),
                            Some(xmm3!(Vpsubw, 0, 0, 2)),
                        ),
                        13,
                    ),
                    ReduceOp::MaxU16x8 => (
                        IntReduceStage::Word(
                            xmm3!(Vpsubusw, 2, 0, 1),
                            Some(xmm3!(Vpaddw, 0, 1, 2)),
                        ),
                        13,
                    ),
                    ReduceOp::AddI32x4 => (
                        IntReduceStage::Dword {
                            unsigned: false,
                            compare_order: None,
                        },
                        7,
                    ),
                    ReduceOp::MinI32x4 => (
                        IntReduceStage::Dword {
                            unsigned: false,
                            compare_order: Some((1, 0)),
                        },
                        13,
                    ),
                    ReduceOp::MaxI32x4 => (
                        IntReduceStage::Dword {
                            unsigned: false,
                            compare_order: Some((0, 1)),
                        },
                        13,
                    ),
                    ReduceOp::MinU32x4 => (
                        IntReduceStage::Dword {
                            unsigned: true,
                            compare_order: Some((1, 0)),
                        },
                        17,
                    ),
                    ReduceOp::MaxU32x4 => (
                        IntReduceStage::Dword {
                            unsigned: true,
                            compare_order: Some((0, 1)),
                        },
                        17,
                    ),
                    ReduceOp::SseAddI32x4 => {
                        let mut instructions = Vec::with_capacity(usize::from(source != 0) + 5);
                        if source != 0 {
                            instructions.push(Insn::CopyPacked {
                                destination_xmm: 0,
                                source_xmm: source,
                            });
                        }
                        instructions.extend([
                            Insn::ShuffleDoublewords {
                                destination_xmm: 1,
                                source_xmm: 0,
                                control: 0x4e,
                            },
                            Insn::AddDoublewords {
                                destination_xmm: 0,
                                source_xmm: 1,
                            },
                            Insn::ShuffleDoublewords {
                                destination_xmm: 1,
                                source_xmm: 0,
                                control: 0xb1,
                            },
                            Insn::AddDoublewords {
                                destination_xmm: 0,
                                source_xmm: 1,
                            },
                            Insn::MoveDwordToGpr {
                                destination_gpr: destination,
                                source_xmm: 0,
                            },
                        ]);
                        let mut spec = pure_spec(instructions, operands, 1);
                        spec.clobbers = &[
                            MachineRegister::X86Xmm(0),
                            MachineRegister::X86Xmm(1),
                            MachineRegister::X86Xmm(2),
                            MachineRegister::X86Xmm(3),
                        ];
                        return Ok(spec);
                    }
                    ReduceOp::WidenAddU16x8 => return Err(Error::EncodedFormMismatch),
                };
                let mut instructions = Vec::with_capacity(usize::from(source != 0) + body_len);
                if source != 0 {
                    instructions.push(Insn::VmovapsReg {
                        destination_xmm: 0,
                        source_xmm: source,
                    });
                }
                match stage {
                    IntReduceStage::Byte(combine) => {
                        for shift in [8u8, 4, 2, 1] {
                            instructions.push(Insn::VpsrldqImm {
                                destination_xmm: 1,
                                source_xmm: 0,
                                count: shift,
                            });
                            instructions.push(combine);
                        }
                        instructions.extend([
                            Insn::Vpxor {
                                destination_xmm: 1,
                                left_xmm: 1,
                                right_xmm: 1,
                            },
                            Insn::Vpunpcklbw {
                                destination_xmm: 0,
                                left_xmm: 0,
                                right_xmm: 1,
                            },
                            Insn::Vpunpcklwd {
                                destination_xmm: 0,
                                left_xmm: 0,
                                right_xmm: 1,
                            },
                            Insn::Vpunpckldq {
                                destination_xmm: 0,
                                left_xmm: 0,
                                right_xmm: 1,
                            },
                        ]);
                    }
                    IntReduceStage::Word(first, second) => {
                        for shift in [8u8, 4, 2] {
                            instructions.push(Insn::VpsrldqImm {
                                destination_xmm: 1,
                                source_xmm: 0,
                                count: shift,
                            });
                            instructions.push(first);
                            if let Some(follow_up) = second {
                                instructions.push(follow_up);
                            }
                        }
                        instructions.extend([
                            Insn::Vpxor {
                                destination_xmm: 1,
                                left_xmm: 1,
                                right_xmm: 1,
                            },
                            Insn::Vpunpcklwd {
                                destination_xmm: 0,
                                left_xmm: 0,
                                right_xmm: 1,
                            },
                            Insn::Vpunpckldq {
                                destination_xmm: 0,
                                left_xmm: 0,
                                right_xmm: 1,
                            },
                        ]);
                    }
                    IntReduceStage::Dword {
                        unsigned,
                        compare_order,
                    } => {
                        if unsigned {
                            instructions.extend([
                                Insn::Vpcmpeqd {
                                    destination_xmm: 3,
                                    left_xmm: 3,
                                    right_xmm: 3,
                                },
                                Insn::VpslldImm {
                                    destination_xmm: 3,
                                    source_xmm: 3,
                                    count: 31,
                                },
                                Insn::Vpxor {
                                    destination_xmm: 0,
                                    left_xmm: 0,
                                    right_xmm: 3,
                                },
                            ]);
                        }
                        for shift in [8u8, 4] {
                            instructions.push(Insn::VpsrldqImm {
                                destination_xmm: 1,
                                source_xmm: 0,
                                count: shift,
                            });
                            if let Some((left_xmm, right_xmm)) = compare_order {
                                instructions.extend([
                                    Insn::Vpcmpgtd {
                                        destination_xmm: 2,
                                        left_xmm,
                                        right_xmm,
                                    },
                                    Insn::Vpand {
                                        destination_xmm: 0,
                                        left_xmm: 2,
                                        right_xmm: 0,
                                    },
                                    Insn::Vpandn {
                                        destination_xmm: 1,
                                        left_xmm: 2,
                                        right_xmm: 1,
                                    },
                                    Insn::Vpor {
                                        destination_xmm: 0,
                                        left_xmm: 0,
                                        right_xmm: 1,
                                    },
                                ]);
                            } else {
                                instructions.push(Insn::Vpaddd {
                                    destination_xmm: 0,
                                    left_xmm: 0,
                                    right_xmm: 1,
                                });
                            }
                        }
                        if unsigned {
                            instructions.push(Insn::Vpxor {
                                destination_xmm: 0,
                                left_xmm: 0,
                                right_xmm: 3,
                            });
                        }
                        instructions.push(Insn::Vpxor {
                            destination_xmm: 1,
                            left_xmm: 1,
                            right_xmm: 1,
                        });
                        instructions.push(Insn::Vpunpckldq {
                            destination_xmm: 0,
                            left_xmm: 0,
                            right_xmm: 1,
                        });
                    }
                }
                instructions.push(Insn::VmovqToGpr {
                    destination_gpr: destination,
                    source_xmm: 0,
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
