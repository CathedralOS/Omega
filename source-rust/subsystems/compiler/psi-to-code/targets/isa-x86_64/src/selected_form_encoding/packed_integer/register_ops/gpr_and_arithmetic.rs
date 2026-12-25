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
            Kind::PackedMovemaskU8x16Reg => {
                check_alt(physical, alternative, Family::PackedMovemaskU8x16Reg)?;
                let &[src_id, dst_id] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                Ok(pure_spec(
                    vec![Insn::Vpmovmskb {
                        destination_gpr: resolve_gpr(physical, dst_id)?,
                        source_xmm: resolve_xmm(physical, src_id)?,
                    }],
                    operands,
                    1,
                ))
            }
            Kind::PackedMovemaskU32x4Reg => {
                check_alt(physical, alternative, Family::PackedMovemaskU32x4Reg)?;
                let &[src_id, dst_id] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                Ok(pure_spec(
                    vec![Insn::Vmovmskps {
                        destination_gpr: resolve_gpr(physical, dst_id)?,
                        source_xmm: resolve_xmm(physical, src_id)?,
                    }],
                    operands,
                    1,
                ))
            }
            Kind::PackedMovemaskU64x2Reg => {
                check_alt(physical, alternative, Family::PackedMovemaskU64x2Reg)?;
                let &[src_id, dst_id] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                Ok(pure_spec(
                    vec![Insn::Vmovmskpd {
                        destination_gpr: resolve_gpr(physical, dst_id)?,
                        source_xmm: resolve_xmm(physical, src_id)?,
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
            Kind::PackedAddI16x8Reg
            | Kind::PackedSubI16x8Reg
            | Kind::PackedMulI16x8Reg
            | Kind::PackedMulHighI16x8Reg
            | Kind::PackedAddU64x2Reg
            | Kind::PackedSubU64x2Reg
            | Kind::PackedMaxI16x8Reg
            | Kind::PackedCmpEqI16x8Reg
            | Kind::PackedSaturatingAddU8x16Reg
            | Kind::PackedSaturatingSubU8x16Reg
            | Kind::PackedSaturatingAddI8x16Reg
            | Kind::PackedSaturatingSubI8x16Reg
            | Kind::PackedSaturatingAddI16x8Reg
            | Kind::PackedSaturatingSubI16x8Reg
            | Kind::PackedSaturatingAddU16x8Reg
            | Kind::PackedSaturatingSubU16x8Reg
            | Kind::PackedMinI8x16Reg
            | Kind::PackedMaxI8x16Reg
            | Kind::PackedMinU16x8Reg
            | Kind::PackedMaxU16x8Reg
            | Kind::PackedMinI32x4Reg
            | Kind::PackedMaxI32x4Reg
            | Kind::PackedMinU32x4Reg
            | Kind::PackedMaxU32x4Reg
            | Kind::PackedAvgU8x16Reg
            | Kind::PackedAvgU16x8Reg
            | Kind::PackedMulHighU16x8Reg
            | Kind::PackedMulAddWordsToI32x4Reg
            | Kind::PackedMulAddBytesU8I8SatToI16x8Reg
            | Kind::PackedCmpEqU64x2Reg
            | Kind::PackedCmpGtI64x2Reg
            | Kind::PackedAddU8x16Reg
            | Kind::PackedUnpackLowBytesU8x16Reg
            | Kind::PackedUnpackHighBytesU8x16Reg
            | Kind::PackedMinI16x8Reg
            | Kind::PackedCmpGtI16x8Reg
            | Kind::PackedBitAndI16x8Reg
            | Kind::PackedBitAndNotI16x8Reg
            | Kind::PackedAddF32x4Reg
            | Kind::PackedSubF32x4Reg
            | Kind::PackedMulI32x4Reg
            | Kind::PackedSubI32x4Reg
            | Kind::PackedMulF32x4Reg
            | Kind::PackedCmpEqU8x16Reg
            | Kind::PackedCmpGtI8x16Reg
            | Kind::PackedBitAndU8x16Reg
            | Kind::PackedBitAndU32x4Reg
            | Kind::PackedBitAndNotU32x4Reg
            | Kind::PackedBitXorU64x2Reg
            | Kind::PackedBitXorU32x4Reg
            | Kind::PackedBitOrU8x16Reg
            | Kind::PackedBitOrU32x4Reg
            | Kind::PackedSubU8x16Reg
            | Kind::PackedMinU8x16Reg
            | Kind::PackedMaxU8x16Reg
            | Kind::PackedCmpEqU32x4Reg
            | Kind::PackedCmpGtI32x4Reg
            | Kind::PackedDivF32x4Reg
            | Kind::PackedAddF64x2Reg
            | Kind::PackedSubF64x2Reg
            | Kind::PackedMulF64x2Reg
            | Kind::PackedDivF64x2Reg
            | Kind::PackedCmpEqF32x4Reg
            | Kind::PackedCmpLtF32x4Reg
            | Kind::PackedCmpLeF32x4Reg
            | Kind::PackedCmpEqF64x2Reg
            | Kind::PackedCmpLtF64x2Reg
            | Kind::PackedCmpLeF64x2Reg
            | Kind::PackedAddU32x4Reg
            | Kind::PackedConcatU8x8Reg
            | Kind::PackedAlignRightBytesU8x16Reg { .. } => {
                // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
                #[allow(clippy::wildcard_enum_match_arm)]
                let family = match kind {
                    Kind::PackedAddI16x8Reg => Family::PackedAddI16x8Reg,
                    Kind::PackedSubI16x8Reg => Family::PackedSubI16x8Reg,
                    Kind::PackedMulI16x8Reg => Family::PackedMulI16x8Reg,
                    Kind::PackedMulHighI16x8Reg => Family::PackedMulHighI16x8Reg,
                    Kind::PackedAddU64x2Reg => Family::PackedAddU64x2Reg,
                    Kind::PackedSubU64x2Reg => Family::PackedSubU64x2Reg,
                    Kind::PackedMaxI16x8Reg => Family::PackedMaxI16x8Reg,
                    Kind::PackedCmpEqI16x8Reg => Family::PackedCmpEqI16x8Reg,
                    Kind::PackedSaturatingAddU8x16Reg => Family::PackedSaturatingAddU8x16Reg,
                    Kind::PackedSaturatingSubU8x16Reg => Family::PackedSaturatingSubU8x16Reg,
                    Kind::PackedSaturatingAddI8x16Reg => Family::PackedSaturatingAddI8x16Reg,
                    Kind::PackedSaturatingSubI8x16Reg => Family::PackedSaturatingSubI8x16Reg,
                    Kind::PackedSaturatingAddI16x8Reg => Family::PackedSaturatingAddI16x8Reg,
                    Kind::PackedSaturatingSubI16x8Reg => Family::PackedSaturatingSubI16x8Reg,
                    Kind::PackedSaturatingAddU16x8Reg => Family::PackedSaturatingAddU16x8Reg,
                    Kind::PackedSaturatingSubU16x8Reg => Family::PackedSaturatingSubU16x8Reg,
                    Kind::PackedMinI8x16Reg => Family::PackedMinI8x16Reg,
                    Kind::PackedMaxI8x16Reg => Family::PackedMaxI8x16Reg,
                    Kind::PackedMinU16x8Reg => Family::PackedMinU16x8Reg,
                    Kind::PackedMaxU16x8Reg => Family::PackedMaxU16x8Reg,
                    Kind::PackedMinI32x4Reg => Family::PackedMinI32x4Reg,
                    Kind::PackedMaxI32x4Reg => Family::PackedMaxI32x4Reg,
                    Kind::PackedMinU32x4Reg => Family::PackedMinU32x4Reg,
                    Kind::PackedMaxU32x4Reg => Family::PackedMaxU32x4Reg,
                    Kind::PackedAvgU8x16Reg => Family::PackedAvgU8x16Reg,
                    Kind::PackedAvgU16x8Reg => Family::PackedAvgU16x8Reg,
                    Kind::PackedMulHighU16x8Reg => Family::PackedMulHighU16x8Reg,
                    Kind::PackedMulAddWordsToI32x4Reg => Family::PackedMulAddWordsToI32x4Reg,
                    Kind::PackedMulAddBytesU8I8SatToI16x8Reg => {
                        Family::PackedMulAddBytesU8I8SatToI16x8Reg
                    }
                    Kind::PackedCmpEqU64x2Reg => Family::PackedCmpEqU64x2Reg,
                    Kind::PackedCmpGtI64x2Reg => Family::PackedCmpGtI64x2Reg,
                    Kind::PackedAddU8x16Reg => Family::PackedAddU8x16Reg,
                    Kind::PackedUnpackLowBytesU8x16Reg => Family::PackedUnpackLowBytesU8x16Reg,
                    Kind::PackedUnpackHighBytesU8x16Reg => Family::PackedUnpackHighBytesU8x16Reg,
                    Kind::PackedMinI16x8Reg => Family::PackedMinI16x8Reg,
                    Kind::PackedCmpGtI16x8Reg => Family::PackedCmpGtI16x8Reg,
                    Kind::PackedBitAndI16x8Reg => Family::PackedBitAndI16x8Reg,
                    Kind::PackedAddF32x4Reg => Family::PackedAddF32x4Reg,
                    Kind::PackedSubF32x4Reg => Family::PackedSubF32x4Reg,
                    Kind::PackedMulI32x4Reg => Family::PackedMulI32x4Reg,
                    Kind::PackedSubI32x4Reg => Family::PackedSubI32x4Reg,

                    Kind::PackedMulF32x4Reg => Family::PackedMulF32x4Reg,
                    Kind::PackedCmpEqU8x16Reg => Family::PackedCmpEqU8x16Reg,
                    Kind::PackedCmpGtI8x16Reg => Family::PackedCmpGtI8x16Reg,
                    Kind::PackedBitAndU8x16Reg => Family::PackedBitAndU8x16Reg,
                    Kind::PackedBitAndU32x4Reg => Family::PackedBitAndU32x4Reg,
                    Kind::PackedBitAndNotU32x4Reg => Family::PackedBitAndNotU32x4Reg,
                    Kind::PackedBitXorU64x2Reg => Family::PackedBitXorU64x2Reg,
                    Kind::PackedBitXorU32x4Reg => Family::PackedBitXorU32x4Reg,
                    Kind::PackedBitOrU8x16Reg => Family::PackedBitOrU8x16Reg,
                    Kind::PackedBitOrU32x4Reg => Family::PackedBitOrU32x4Reg,
                    Kind::PackedSubU8x16Reg => Family::PackedSubU8x16Reg,
                    Kind::PackedMinU8x16Reg => Family::PackedMinU8x16Reg,
                    Kind::PackedMaxU8x16Reg => Family::PackedMaxU8x16Reg,
                    Kind::PackedCmpEqU32x4Reg => Family::PackedCmpEqU32x4Reg,
                    Kind::PackedCmpGtI32x4Reg => Family::PackedCmpGtI32x4Reg,
                    Kind::PackedDivF32x4Reg => Family::PackedDivF32x4Reg,
                    Kind::PackedAddF64x2Reg => Family::PackedAddF64x2Reg,
                    Kind::PackedSubF64x2Reg => Family::PackedSubF64x2Reg,
                    Kind::PackedMulF64x2Reg => Family::PackedMulF64x2Reg,
                    Kind::PackedDivF64x2Reg => Family::PackedDivF64x2Reg,
                    Kind::PackedCmpEqF32x4Reg => Family::PackedCmpEqF32x4Reg,
                    Kind::PackedCmpLtF32x4Reg => Family::PackedCmpLtF32x4Reg,
                    Kind::PackedCmpLeF32x4Reg => Family::PackedCmpLeF32x4Reg,
                    Kind::PackedCmpEqF64x2Reg => Family::PackedCmpEqF64x2Reg,
                    Kind::PackedCmpLtF64x2Reg => Family::PackedCmpLtF64x2Reg,
                    Kind::PackedCmpLeF64x2Reg => Family::PackedCmpLeF64x2Reg,
                    Kind::PackedAddU32x4Reg => Family::PackedAddU32x4Reg,
                    Kind::PackedConcatU8x8Reg => Family::PackedConcatU8x8Reg,
                    Kind::PackedAlignRightBytesU8x16Reg { .. } => {
                        Family::PackedAlignRightBytesU8x16Reg
                    }
                    _ => Family::PackedBitAndNotI16x8Reg,
                };
                check_alt(physical, alternative, family)?;
                let &[lhs_id, rhs_id, dst_id] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                if matches!(kind, Kind::PackedAlignRightBytesU8x16Reg { count } if count >= 16) {
                    return Err(Error::EncodedFormMismatch);
                }
                let (left, right, destination) = (
                    resolve_xmm(physical, lhs_id)?,
                    resolve_xmm(physical, rhs_id)?,
                    resolve_xmm(physical, dst_id)?,
                );
                let insn = match kind {
                    Kind::PackedAddI16x8Reg => Insn::Vpaddw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedSubI16x8Reg => Insn::Vpsubw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedMulI16x8Reg => Insn::Vpmullw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedMulHighI16x8Reg => Insn::Vpmulhw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedAddU64x2Reg => Insn::Vpaddq {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedSubU64x2Reg => Insn::Vpsubq {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedMaxI16x8Reg => Insn::Vpmaxsw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedCmpEqI16x8Reg => Insn::Vpcmpeqw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedSaturatingAddU8x16Reg => Insn::Vpaddusb {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedSaturatingSubU8x16Reg => Insn::Vpsubusb {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedSaturatingAddI8x16Reg => Insn::Vpaddsb {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedSaturatingSubI8x16Reg => Insn::Vpsubsb {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedSaturatingAddI16x8Reg => Insn::Vpaddsw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedSaturatingSubI16x8Reg => Insn::Vpsubsw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedSaturatingAddU16x8Reg => Insn::Vpaddusw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedSaturatingSubU16x8Reg => Insn::Vpsubusw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedMinI8x16Reg => Insn::Vpminsb {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedMaxI8x16Reg => Insn::Vpmaxsb {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedMinU16x8Reg => Insn::Vpminuw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedMaxU16x8Reg => Insn::Vpmaxuw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedMinI32x4Reg => Insn::Vpminsd {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedMaxI32x4Reg => Insn::Vpmaxsd {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedMinU32x4Reg => Insn::Vpminud {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedMaxU32x4Reg => Insn::Vpmaxud {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedAvgU8x16Reg => Insn::Vpavgb {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedAvgU16x8Reg => Insn::Vpavgw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedMulHighU16x8Reg => Insn::Vpmulhuw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedMulAddWordsToI32x4Reg => Insn::Vpmaddwd {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedMulAddBytesU8I8SatToI16x8Reg => Insn::Vpmaddubsw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedCmpEqU64x2Reg => Insn::Vpcmpeqq {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedCmpGtI64x2Reg => Insn::Vpcmpgtq {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedAddU8x16Reg => Insn::Vpaddb {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedUnpackLowBytesU8x16Reg => Insn::Vpunpcklbw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedUnpackHighBytesU8x16Reg => Insn::Vpunpckhbw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedMinI16x8Reg => Insn::Vpminsw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedCmpGtI16x8Reg => Insn::Vpcmpgtw {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedBitAndI16x8Reg => Insn::Vpand {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedCmpEqU8x16Reg => Insn::Vpcmpeqb {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedCmpGtI8x16Reg => Insn::Vpcmpgtb {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedSubU8x16Reg => Insn::Vpsubb {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedMinU8x16Reg => Insn::Vpminub {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedMaxU8x16Reg => Insn::Vpmaxub {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedCmpEqU32x4Reg => Insn::Vpcmpeqd {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedCmpGtI32x4Reg => Insn::Vpcmpgtd {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedBitAndU8x16Reg | Kind::PackedBitAndU32x4Reg => Insn::Vpand {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedBitXorU32x4Reg | Kind::PackedBitXorU64x2Reg => Insn::Vpxor {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedBitOrU8x16Reg | Kind::PackedBitOrU32x4Reg => Insn::Vpor {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedAddU32x4Reg => Insn::Vpaddd {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedConcatU8x8Reg => Insn::Vpunpcklqdq {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedAddF32x4Reg => Insn::Vaddps {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedSubF32x4Reg => Insn::Vsubps {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedDivF32x4Reg => Insn::Vdivps {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedAddF64x2Reg => Insn::Vaddpd {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedSubF64x2Reg => Insn::Vsubpd {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedMulF64x2Reg => Insn::Vmulpd {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedDivF64x2Reg => Insn::Vdivpd {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedCmpEqF32x4Reg => Insn::Vcmpps {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                        predicate: 0,
                    },
                    Kind::PackedCmpLtF32x4Reg => Insn::Vcmpps {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                        predicate: 1,
                    },
                    Kind::PackedCmpLeF32x4Reg => Insn::Vcmpps {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                        predicate: 2,
                    },
                    Kind::PackedCmpEqF64x2Reg => Insn::Vcmppd {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                        predicate: 0,
                    },
                    Kind::PackedCmpLtF64x2Reg => Insn::Vcmppd {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                        predicate: 1,
                    },
                    Kind::PackedCmpLeF64x2Reg => Insn::Vcmppd {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                        predicate: 2,
                    },
                    Kind::PackedMulI32x4Reg => Insn::Vpmulld {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedSubI32x4Reg => Insn::Vpsubd {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedMulF32x4Reg => Insn::Vmulps {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                    Kind::PackedAlignRightBytesU8x16Reg { count } => Insn::Vpalignr {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                        count,
                    },
                    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
                    #[allow(clippy::wildcard_enum_match_arm)]
                    _ => Insn::Vpandn {
                        destination_xmm: destination,
                        left_xmm: left,
                        right_xmm: right,
                    },
                };
                Ok(pure_spec(vec![insn], operands, 2))
            }
            _ => {
                handled = false;
                Err(Error::EncodedFormMismatch)
            }
        }
    })();
    handled.then_some(result)
}
