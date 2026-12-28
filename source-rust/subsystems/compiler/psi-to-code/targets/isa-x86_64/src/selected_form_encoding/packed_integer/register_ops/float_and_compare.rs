use super::super::super::request_validation::byte_loop_registers as loop_regs;
use super::super::{
    BINARY_MEM, Error, Family, Fast, FloatLanes, Insn, Kind, MINMAX_LEN, MachineAlternativeKey,
    PackedSpec, RegisterViewId, ValidatedPhysicalRegisterModel, XMM0_TO_3, XMM01, check_alt,
    fast_shuffle_reg, float_minmax_num_insns, mem_spec, pure_spec, resolve_xmm, vmovdqu_load,
    vmovdqu_store, width_changes,
};
use super::{pair_to_xmm01_len, push_pair_to_xmm01};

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
                        xmm3!(Vpcmpeqd, scratch, scratch, scratch),
                        xmm2!(VpslldImm, scratch, scratch, count = 31),
                        xmm3!(Vpxor, destination, source, scratch),
                    ],
                    operands,
                    1,
                );
                spec.clobbers = XMM01;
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
                let instructions = if when_true == when_false {
                    vec![xmm2!(VmovapsReg, destination, when_false)]
                } else if mask != 0 && when_false != 0 {
                    vec![
                        xmm3!(Vpand, 0, mask, when_true),
                        xmm3!(Vpandn, 1, mask, when_false),
                        xmm3!(Vpor, destination, 0, 1),
                    ]
                } else if mask != 1 && when_false != 1 {
                    vec![
                        xmm3!(Vpand, 1, mask, when_true),
                        xmm3!(Vpandn, 0, mask, when_false),
                        xmm3!(Vpor, destination, 1, 0),
                    ]
                } else {
                    // {m, f} == {0, 1} and t != f: overwrite f first, then m.
                    vec![
                        xmm3!(Vpandn, when_false, mask, when_false),
                        xmm3!(Vpand, mask, mask, when_true),
                        xmm3!(Vpor, destination, mask, when_false),
                    ]
                };
                let mut spec = pure_spec(instructions, operands, 3);
                spec.clobbers = XMM01;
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
                let instructions = if destination == third {
                    vec![fma231(destination, first, second)]
                } else if destination == first {
                    vec![fma132(destination, third, second)]
                } else if destination == second {
                    vec![fma132(destination, third, first)]
                } else {
                    vec![
                        xmm2!(VmovapsReg, destination, third),
                        fma231(destination, first, second),
                    ]
                };
                Ok(pure_spec(instructions, operands, 3))
            }
            Kind::PackedShuffleI16x8Reg { lanes } => {
                let pattern = Fast::from_lanes(lanes).ok_or(Error::EncodedFormMismatch)?;
                check_alt(physical, alternative, Family::PackedShuffleI16x8Reg)?;
                let &[lhs_id, rhs_id, dst_id] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let instructions = fast_shuffle_reg(
                    pattern,
                    resolve_xmm(physical, dst_id)?,
                    resolve_xmm(physical, lhs_id)?,
                    resolve_xmm(physical, rhs_id)?,
                );
                Ok(pure_spec(instructions, operands, 2))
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
                let mut instructions = Vec::with_capacity(if source != 0 { 7 } else { 6 });
                if source != 0 {
                    instructions.push(xmm2!(VmovapsReg, 0, source));
                }
                instructions.extend(width_changes::saturating_f32x4_to_i32x4_insns(destination));
                let mut spec = pure_spec(instructions, operands, 1);
                spec.clobbers = XMM0_TO_3;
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
                let mut instructions = Vec::with_capacity(usize::from(source != 0) + body_len);
                if source != 0 {
                    instructions.push(xmm2!(VmovapsReg, 0, source));
                }
                if count == 0 {
                    instructions.push(xmm3!(Vpackuswb, destination, 0, 0));
                } else {
                    instructions.push(xmm3!(Vpxor, 1, 1, 1));
                    instructions.push(xmm3!(Vpmaxsw, 0, 0, 1));
                    instructions.push(xmm3!(Vpcmpeqw, 2, 2, 2));
                    instructions.push(xmm2!(VpsrlwImm, 2, 2, count = 15));
                    if count > 1 {
                        instructions.push(xmm2!(VpsllwImm, 2, 2, count = count - 1));
                    }
                    instructions.push(xmm3!(Vpaddw, 0, 0, 2));
                    instructions.push(xmm2!(VpsrlwImm, 0, 0, count = count));
                    instructions.push(xmm3!(Vpackuswb, destination, 0, 0));
                }
                let mut spec = pure_spec(instructions, operands, 1);
                spec.clobbers = XMM0_TO_3;
                Ok(spec)
            }
            _ => {
                if let Some(result) = try_float_minmax_op(physical, kind, alternative, operands)
                    .or_else(|| try_u16x8_extra_op(physical, kind, alternative, operands))
                {
                    return result;
                }
                handled = false;
                Err(Error::EncodedFormMismatch)
            }
        }
    })();
    handled.then_some(result)
}

fn try_float_minmax_op(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<PackedSpec, Error>> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let (family, is_max, lanes, is_reg) = match kind {
        Kind::PackedMinF32x4 => (Family::PackedMinF32x4, false, FloatLanes::F32x4, false),
        Kind::PackedMaxF32x4 => (Family::PackedMaxF32x4, true, FloatLanes::F32x4, false),
        Kind::PackedMinF64x2 => (Family::PackedMinF64x2, false, FloatLanes::F64x2, false),
        Kind::PackedMaxF64x2 => (Family::PackedMaxF64x2, true, FloatLanes::F64x2, false),
        Kind::PackedMinF32x4Reg => (Family::PackedMinF32x4Reg, false, FloatLanes::F32x4, true),
        Kind::PackedMaxF32x4Reg => (Family::PackedMaxF32x4Reg, true, FloatLanes::F32x4, true),
        Kind::PackedMinF64x2Reg => (Family::PackedMinF64x2Reg, false, FloatLanes::F64x2, true),
        Kind::PackedMaxF64x2Reg => (Family::PackedMaxF64x2Reg, true, FloatLanes::F64x2, true),
        _ => return None,
    };
    Some((|| {
        if !is_reg {
            let [left, right, destination] =
                loop_regs::<3>(physical, alternative, family, operands, 3)?;
            let mut instructions = Vec::with_capacity(3 + MINMAX_LEN);
            instructions.push(vmovdqu_load(0, left, 0));
            instructions.push(vmovdqu_load(1, right, 0));
            instructions.extend(float_minmax_num_insns(is_max, lanes, 0));
            instructions.push(vmovdqu_store(destination, 0, 0));
            return Ok(mem_spec(instructions, operands, XMM0_TO_3, BINARY_MEM));
        }
        check_alt(physical, alternative, family)?;
        let &[left_id, right_id, destination_id] = operands else {
            return Err(Error::OperandCountMismatch);
        };
        let (left, right, destination) = (
            resolve_xmm(physical, left_id)?,
            resolve_xmm(physical, right_id)?,
            resolve_xmm(physical, destination_id)?,
        );
        let mut instructions = Vec::with_capacity(pair_to_xmm01_len(left, right) + MINMAX_LEN);
        push_pair_to_xmm01(&mut instructions, left, right);
        instructions.extend(float_minmax_num_insns(is_max, lanes, destination));
        let mut spec = pure_spec(instructions, operands, 2);
        spec.clobbers = XMM0_TO_3;
        Ok(spec)
    })())
}

fn try_u16x8_extra_op(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<PackedSpec, Error>> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let (family, body_len) = match kind {
        Kind::PackedCmpGeU16x8Reg => (Family::PackedCmpGeU16x8Reg, 3),
        Kind::PackedCmpGtU16x8Reg => (Family::PackedCmpGtU16x8Reg, 5),
        Kind::PackedSubHalvingU16x8Reg => (Family::PackedSubHalvingU16x8Reg, 7),
        _ => return None,
    };
    Some((|| {
        check_alt(physical, alternative, family)?;
        let &[left_id, right_id, destination_id] = operands else {
            return Err(Error::OperandCountMismatch);
        };
        let (left, right, destination) = (
            resolve_xmm(physical, left_id)?,
            resolve_xmm(physical, right_id)?,
            resolve_xmm(physical, destination_id)?,
        );
        let mut instructions = Vec::with_capacity(pair_to_xmm01_len(left, right) + body_len);
        push_pair_to_xmm01(&mut instructions, left, right);
        if family == Family::PackedSubHalvingU16x8Reg {
            instructions.extend([
                xmm2!(VpsrlwImm, 2, 0, count = 1),
                xmm2!(VpsrlwImm, 3, 1, count = 1),
                xmm3!(Vpsubw, 2, 2, 3),
                xmm3!(Vpandn, 3, 0, 1),
                xmm2!(VpsllwImm, 3, 3, count = 15),
                xmm2!(VpsrlwImm, 3, 3, count = 15),
                xmm3!(Vpsubw, destination, 2, 3),
            ]);
        } else {
            let greater_than = family == Family::PackedCmpGtU16x8Reg;
            let (first, second) = if greater_than { (0, 1) } else { (1, 0) };
            instructions.extend([
                xmm3!(Vpsubusw, 2, first, second),
                xmm3!(Vpxor, 3, 3, 3),
                Insn::Vpcmpeqw {
                    destination_xmm: if greater_than { 2 } else { destination },
                    left_xmm: 2,
                    right_xmm: 3,
                },
            ]);
            if greater_than {
                instructions.extend([xmm3!(Vpcmpeqw, 3, 3, 3), xmm3!(Vpxor, destination, 2, 3)]);
            }
        }
        let mut spec = pure_spec(instructions, operands, 2);
        spec.clobbers = XMM0_TO_3;
        Ok(spec)
    })())
}
