use calling_conventions::MachineRegister;

use super::super::super::request_validation::byte_loop_registers as loop_regs;
use super::super::{
    Error, Family, Fast, FloatLanes, Insn, Kind, MINMAX_LEN, MachineAlternativeKey, PackedSpec,
    RegisterViewId, ValidatedPhysicalRegisterModel, check_alt, fast_shuffle_reg,
    float_minmax_num_insns, mem_spec, pure_spec, resolve_xmm, width_changes,
};
use super::{BINARY_MEM, pair_to_xmm01_len, push_pair_to_xmm01};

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
                    Kind::PackedMinF32x4Reg => {
                        (Family::PackedMinF32x4Reg, false, FloatLanes::F32x4)
                    }
                    Kind::PackedMaxF32x4Reg => (Family::PackedMaxF32x4Reg, true, FloatLanes::F32x4),
                    Kind::PackedMinF64x2Reg => {
                        (Family::PackedMinF64x2Reg, false, FloatLanes::F64x2)
                    }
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
            Kind::PackedCmpGeU16x8Reg
            | Kind::PackedCmpGtU16x8Reg
            | Kind::PackedSubHalvingU16x8Reg => {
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
            _ => {
                handled = false;
                Err(Error::EncodedFormMismatch)
            }
        }
    })();
    handled.then_some(result)
}
