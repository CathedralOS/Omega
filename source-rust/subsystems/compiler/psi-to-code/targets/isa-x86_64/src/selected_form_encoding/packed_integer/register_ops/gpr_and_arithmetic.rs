use super::super::{
    Error, Family, Insn, Kind, MachineAlternativeKey, MemEff, PackedSpec, RegisterViewId, Trap,
    ValidatedPhysicalRegisterModel, check_alt, pure_spec, resolve_gpr, resolve_xmm,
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
            Kind::PackedLoad64ZeroExtend { byte_offset }
            | Kind::PackedLoad32ZeroExtend { byte_offset }
            | Kind::PackedStore64 { byte_offset }
            | Kind::PackedStore32 { byte_offset } => {
                // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
                #[allow(clippy::wildcard_enum_match_arm)]
                let (family, byte_count, is_load) = match kind {
                    Kind::PackedLoad64ZeroExtend { .. } => {
                        (Family::PackedLoad64ZeroExtend, 8_u16, true)
                    }
                    Kind::PackedLoad32ZeroExtend { .. } => {
                        (Family::PackedLoad32ZeroExtend, 4_u16, true)
                    }
                    Kind::PackedStore64 { .. } => (Family::PackedStore64, 8_u16, false),
                    _ => (Family::PackedStore32, 4_u16, false),
                };
                check_alt(physical, alternative, family)?;
                let &[base_id, vec_id] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let base = resolve_gpr(physical, base_id)?;
                let xmm = resolve_xmm(physical, vec_id)?;
                let disp = i32::try_from(byte_offset).map_err(|_| Error::EncodedFormMismatch)?;
                let insn = match (is_load, byte_count) {
                    (true, 8) => Insn::VmovqLoad {
                        destination_xmm: xmm,
                        base,
                        disp,
                    },
                    (true, 4) => Insn::VmovdLoad {
                        destination_xmm: xmm,
                        base,
                        disp,
                    },
                    (false, 8) => Insn::VmovqStore {
                        base,
                        disp,
                        source_xmm: xmm,
                    },
                    _ => Insn::VmovdStore {
                        base,
                        disp,
                        source_xmm: xmm,
                    },
                };
                Ok(PackedSpec {
                    instructions: vec![insn],
                    reads: if is_load {
                        vec![base_id]
                    } else {
                        vec![base_id, vec_id]
                    },
                    writes: if is_load { vec![vec_id] } else { Vec::new() },
                    ext_reads: if is_load { vec![0] } else { vec![0, 1] },
                    ext_writes: if is_load { vec![1] } else { Vec::new() },
                    clobbers: &[],
                    memory: if is_load {
                        MemEff::PackedVectorLoadBytesV1 {
                            pointer_operand: 0,
                            byte_count,
                        }
                    } else {
                        MemEff::PackedVectorStoreBytesV1 {
                            pointer_operand: 0,
                            byte_count,
                        }
                    },
                    trap: Trap::MayArchitecturalFaultV1,
                })
            }
            Kind::PackedMaterializeZero => {
                check_alt(physical, alternative, Family::PackedMaterializeZero)?;
                let &[dst_id] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let destination = resolve_xmm(physical, dst_id)?;
                Ok(pure_spec(
                    vec![Insn::Vpxor {
                        destination_xmm: destination,
                        left_xmm: destination,
                        right_xmm: destination,
                    }],
                    operands,
                    0,
                ))
            }
            Kind::PackedFromGpr64ZeroExtend => {
                check_alt(physical, alternative, Family::PackedFromGpr64ZeroExtend)?;
                let &[src_id, dst_id] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                Ok(pure_spec(
                    vec![Insn::MoveQuadFromGpr {
                        destination_xmm: resolve_xmm(physical, dst_id)?,
                        source_gpr: resolve_gpr(physical, src_id)?,
                    }],
                    operands,
                    1,
                ))
            }
            Kind::PackedBroadcastGpr {
                lane_bytes,
                half_width,
            } => {
                check_alt(physical, alternative, Family::PackedBroadcastGpr)?;
                let &[source, destination] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let source_gpr = resolve_gpr(physical, source)?;
                let destination_xmm = resolve_xmm(physical, destination)?;
                if !matches!((lane_bytes, half_width), (1 | 2 | 4, _) | (8, false)) {
                    return Err(Error::MalformedEncoding);
                }
                let mut instructions = Vec::with_capacity(4);
                instructions.push(Insn::MoveQuadFromGpr {
                    destination_xmm,
                    source_gpr,
                });
                // Duplicate a byte or word until the low dword is a complete tile.
                // Shuffling that dword ignores all higher bits of the source GPR.
                if lane_bytes == 1 {
                    instructions.push(Insn::UnpackLowBytes {
                        destination_xmm,
                        source_xmm: destination_xmm,
                    });
                }
                if lane_bytes <= 2 {
                    instructions.push(Insn::UnpackLowWords {
                        destination_xmm,
                        source_xmm: destination_xmm,
                    });
                }
                instructions.push(if lane_bytes == 8 {
                    Insn::UnpackLowQuadwords {
                        destination_xmm,
                        source_xmm: destination_xmm,
                    }
                } else {
                    Insn::ShuffleDoublewords {
                        destination_xmm,
                        source_xmm: destination_xmm,
                        control: 0,
                    }
                });
                Ok(pure_spec(instructions, operands, 1))
            }
            Kind::PackedToGpr64 => {
                check_alt(physical, alternative, Family::PackedToGpr64)?;
                let &[src_id, dst_id] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                Ok(pure_spec(
                    vec![Insn::VmovqToGpr {
                        destination_gpr: resolve_gpr(physical, dst_id)?,
                        source_xmm: resolve_xmm(physical, src_id)?,
                    }],
                    operands,
                    1,
                ))
            }
            Kind::PackedHighToGpr64 => {
                check_alt(physical, alternative, Family::PackedHighToGpr64)?;
                let &[src_id, dst_id] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                Ok(pure_spec(
                    vec![Insn::Vpextrq {
                        destination_gpr: resolve_gpr(physical, dst_id)?,
                        source_xmm: resolve_xmm(physical, src_id)?,
                        lane: 1,
                    }],
                    operands,
                    1,
                ))
            }
            Kind::PackedFromGpr64Pair => {
                check_alt(physical, alternative, Family::PackedFromGpr64Pair)?;
                let &[lo_id, hi_id, dst_id] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let (low, high, destination) = (
                    resolve_gpr(physical, lo_id)?,
                    resolve_gpr(physical, hi_id)?,
                    resolve_xmm(physical, dst_id)?,
                );
                Ok(pure_spec(
                    vec![
                        Insn::VmovqFromGpr {
                            destination_xmm: destination,
                            source_gpr: low,
                        },
                        Insn::Vpinsrq {
                            destination_xmm: destination,
                            source_xmm: destination,
                            source_gpr: high,
                            lane: 1,
                        },
                    ],
                    operands,
                    2,
                ))
            }
            _ => {
                if let Some(result) = try_movemask_reg_op(physical, kind, alternative, operands)
                    .or_else(|| try_binary_xmm_reg_op(physical, kind, alternative, operands))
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

fn try_movemask_reg_op(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<PackedSpec, Error>> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let (family, make_instruction): (Family, fn(u8, u8) -> Insn) = match kind {
        Kind::PackedMovemaskU8x16Reg => (
            Family::PackedMovemaskU8x16Reg,
            |destination_gpr, source_xmm| Insn::Vpmovmskb {
                destination_gpr,
                source_xmm,
            },
        ),
        Kind::PackedMovemaskU32x4Reg => (
            Family::PackedMovemaskU32x4Reg,
            |destination_gpr, source_xmm| Insn::Vmovmskps {
                destination_gpr,
                source_xmm,
            },
        ),
        Kind::PackedMovemaskU64x2Reg => (
            Family::PackedMovemaskU64x2Reg,
            |destination_gpr, source_xmm| Insn::Vmovmskpd {
                destination_gpr,
                source_xmm,
            },
        ),
        _ => return None,
    };
    Some((|| {
        check_alt(physical, alternative, family)?;
        let &[source_id, destination_id] = operands else {
            return Err(Error::OperandCountMismatch);
        };
        let destination_gpr = resolve_gpr(physical, destination_id)?;
        let source_xmm = resolve_xmm(physical, source_id)?;
        Ok(pure_spec(
            vec![make_instruction(destination_gpr, source_xmm)],
            operands,
            1,
        ))
    })())
}

fn finish_binary_xmm_reg(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    family: Family,
    reject_immediate: bool,
    make_instruction: impl FnOnce(u8, u8, u8) -> Insn,
) -> Result<PackedSpec, Error> {
    check_alt(physical, alternative, family)?;
    let &[left_id, right_id, destination_id] = operands else {
        return Err(Error::OperandCountMismatch);
    };
    if reject_immediate {
        return Err(Error::EncodedFormMismatch);
    }
    let left_xmm = resolve_xmm(physical, left_id)?;
    let right_xmm = resolve_xmm(physical, right_id)?;
    let destination_xmm = resolve_xmm(physical, destination_id)?;
    Ok(pure_spec(
        vec![make_instruction(destination_xmm, left_xmm, right_xmm)],
        operands,
        2,
    ))
}

fn try_binary_xmm_reg_op(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<PackedSpec, Error>> {
    macro_rules! binary_xmm_reg_ops {
        (
            plain: { $($plain_kind:ident => $plain_insn:ident),+ $(,)? }
            cmp_f32: { $($f32_kind:ident => $f32_pred:expr),+ $(,)? }
            cmp_f64: { $($f64_kind:ident => $f64_pred:expr),+ $(,)? }
        ) => {{
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            match kind {
                $(
                    Kind::$plain_kind => Some(finish_binary_xmm_reg(
                        physical,
                        alternative,
                        operands,
                        Family::$plain_kind,
                        false,
                        |destination_xmm, left_xmm, right_xmm| Insn::$plain_insn {
                            destination_xmm,
                            left_xmm,
                            right_xmm,
                        },
                    )),
                )+
                $(
                    Kind::$f32_kind => Some(finish_binary_xmm_reg(
                        physical,
                        alternative,
                        operands,
                        Family::$f32_kind,
                        false,
                        |destination_xmm, left_xmm, right_xmm| Insn::Vcmpps {
                            destination_xmm,
                            left_xmm,
                            right_xmm,
                            predicate: $f32_pred,
                        },
                    )),
                )+
                $(
                    Kind::$f64_kind => Some(finish_binary_xmm_reg(
                        physical,
                        alternative,
                        operands,
                        Family::$f64_kind,
                        false,
                        |destination_xmm, left_xmm, right_xmm| Insn::Vcmppd {
                            destination_xmm,
                            left_xmm,
                            right_xmm,
                            predicate: $f64_pred,
                        },
                    )),
                )+
                Kind::PackedAlignRightBytesU8x16Reg { count } => Some(finish_binary_xmm_reg(
                    physical,
                    alternative,
                    operands,
                    Family::PackedAlignRightBytesU8x16Reg,
                    count >= 16,
                    |destination_xmm, left_xmm, right_xmm| Insn::Vpalignr {
                        destination_xmm,
                        left_xmm,
                        right_xmm,
                        count,
                    },
                )),
                _ => None,
            }
        }};
    }

    binary_xmm_reg_ops! {
        plain: {
            PackedAddI16x8Reg => Vpaddw,
            PackedSubI16x8Reg => Vpsubw,
            PackedMulI16x8Reg => Vpmullw,
            PackedMulHighI16x8Reg => Vpmulhw,
            PackedAddU64x2Reg => Vpaddq,
            PackedSubU64x2Reg => Vpsubq,
            PackedMaxI16x8Reg => Vpmaxsw,
            PackedCmpEqI16x8Reg => Vpcmpeqw,
            PackedSaturatingAddU8x16Reg => Vpaddusb,
            PackedSaturatingSubU8x16Reg => Vpsubusb,
            PackedSaturatingAddI8x16Reg => Vpaddsb,
            PackedSaturatingSubI8x16Reg => Vpsubsb,
            PackedSaturatingAddI16x8Reg => Vpaddsw,
            PackedSaturatingSubI16x8Reg => Vpsubsw,
            PackedSaturatingAddU16x8Reg => Vpaddusw,
            PackedSaturatingSubU16x8Reg => Vpsubusw,
            PackedMinI8x16Reg => Vpminsb,
            PackedMaxI8x16Reg => Vpmaxsb,
            PackedMinU16x8Reg => Vpminuw,
            PackedMaxU16x8Reg => Vpmaxuw,
            PackedMinI32x4Reg => Vpminsd,
            PackedMaxI32x4Reg => Vpmaxsd,
            PackedMinU32x4Reg => Vpminud,
            PackedMaxU32x4Reg => Vpmaxud,
            PackedAvgU8x16Reg => Vpavgb,
            PackedAvgU16x8Reg => Vpavgw,
            PackedMulHighU16x8Reg => Vpmulhuw,
            PackedMulAddWordsToI32x4Reg => Vpmaddwd,
            PackedMulAddBytesU8I8SatToI16x8Reg => Vpmaddubsw,
            PackedCmpEqU64x2Reg => Vpcmpeqq,
            PackedCmpGtI64x2Reg => Vpcmpgtq,
            PackedAddU8x16Reg => Vpaddb,
            PackedUnpackLowBytesU8x16Reg => Vpunpcklbw,
            PackedUnpackHighBytesU8x16Reg => Vpunpckhbw,
            PackedMinI16x8Reg => Vpminsw,
            PackedCmpGtI16x8Reg => Vpcmpgtw,
            PackedBitAndI16x8Reg => Vpand,
            PackedBitAndNotI16x8Reg => Vpandn,
            PackedAddF32x4Reg => Vaddps,
            PackedSubF32x4Reg => Vsubps,
            PackedMulI32x4Reg => Vpmulld,
            PackedSubI32x4Reg => Vpsubd,
            PackedMulF32x4Reg => Vmulps,
            PackedCmpEqU8x16Reg => Vpcmpeqb,
            PackedCmpGtI8x16Reg => Vpcmpgtb,
            PackedBitAndU8x16Reg => Vpand,
            PackedBitAndU32x4Reg => Vpand,
            PackedBitAndNotU32x4Reg => Vpandn,
            PackedBitXorU64x2Reg => Vpxor,
            PackedBitXorU32x4Reg => Vpxor,
            PackedBitOrU8x16Reg => Vpor,
            PackedBitOrU32x4Reg => Vpor,
            PackedSubU8x16Reg => Vpsubb,
            PackedMinU8x16Reg => Vpminub,
            PackedMaxU8x16Reg => Vpmaxub,
            PackedCmpEqU32x4Reg => Vpcmpeqd,
            PackedCmpGtI32x4Reg => Vpcmpgtd,
            PackedDivF32x4Reg => Vdivps,
            PackedAddF64x2Reg => Vaddpd,
            PackedSubF64x2Reg => Vsubpd,
            PackedMulF64x2Reg => Vmulpd,
            PackedDivF64x2Reg => Vdivpd,
            PackedAddU32x4Reg => Vpaddd,
            PackedConcatU8x8Reg => Vpunpcklqdq,
        }
        cmp_f32: {
            PackedCmpEqF32x4Reg => 0,
            PackedCmpLtF32x4Reg => 1,
            PackedCmpLeF32x4Reg => 2,
        }
        cmp_f64: {
            PackedCmpEqF64x2Reg => 0,
            PackedCmpLtF64x2Reg => 1,
            PackedCmpLeF64x2Reg => 2,
        }
    }
}
