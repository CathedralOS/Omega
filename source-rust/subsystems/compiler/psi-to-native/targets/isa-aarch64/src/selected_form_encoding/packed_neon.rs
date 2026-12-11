use super::selected_forms::resolve_gpr64;
use super::{
    Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint as Footprint,
    ValidatedAarch64SelectedFormEncoding as Encoded, enc,
};
use crate::aarch64_physical_register_model_ref;
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineAlternativeFamily as Fam, MachineAlternativeKey, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedMemoryEffect as MemEff, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior as Trap, PackedShuffleFastPattern as Fast,
    SelectedInstructionKind as Kind,
};

mod register_ops;
pub(super) fn try_encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<Encoded, Error>> {
    if !is_packed_neon(kind) {
        return None;
    }
    Some(encode(physical, kind, alternative, operands))
}

fn is_packed_neon(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::PackedAddI16x8
            | Kind::PackedSubI16x8
            | Kind::PackedShuffleI16x8 { .. }
            | Kind::PackedShuffleGeneralI16x8 { .. }
            | Kind::PackedShiftRightArithmeticI16x8 { .. }
            | Kind::PackedWidenU8x8ToI16x8
            | Kind::PackedNarrowI16x8ToU8x8Saturating
            | Kind::PackedLoadI16x4ZeroExtend
            | Kind::PackedWidenU8x4ToI16x8
            | Kind::PackedNarrowI16x8ToU8x4Saturating
            | Kind::PackedAddU8x16
            | Kind::PackedMinI16x8
            | Kind::PackedCmpGtI16x8
            | Kind::PackedBitAndI16x8
            | Kind::PackedBitAndNotI16x8
            | Kind::PackedAbsI16x8
            | Kind::PackedAbsI8x16
            | Kind::PackedAbsI32x4
            | Kind::PackedSqrtF32x4
            | Kind::PackedNegF32x4
            | Kind::PackedSqrtF64x2
            | Kind::PackedConvertI32x4ToF32x4
            | Kind::PackedConvertF32x4ToI32x4Saturating
            | Kind::PackedShiftLeftI16x8 { .. }
            | Kind::PackedShiftRightLogicalI16x8 { .. }
            | Kind::PackedShiftLeftU64x2 { .. }
            | Kind::PackedShiftRightLogicalU64x2 { .. }
            | Kind::PackedShiftLeftBytesU8x16 { .. }
            | Kind::PackedShiftRightBytesU8x16 { .. }
            | Kind::PackedShuffleU32x4 { .. }
            | Kind::PackedAddU32x4
            | Kind::PackedUdotU8x16ToU32x4
            | Kind::PackedBitXorU64x2
            | Kind::PackedClmulStepU64x2
            | Kind::PackedAddF32x4
            | Kind::PackedSubF32x4
            | Kind::PackedMulF32x4
            | Kind::PackedFmaF32x4
            | Kind::PackedFmaF64x2
            | Kind::PackedBitSelectF32x4
            | Kind::PackedTableLookup2U8x16
            | Kind::PackedAbsDiffI16x8
            | Kind::PackedMulI16x8
            | Kind::PackedTblU8x16
            | Kind::PackedAlignRightBytesU8x16 { .. }
            | Kind::PackedBitOrU8x16
            | Kind::PackedMulI32x4
            | Kind::PackedShiftRightArithmeticI32x4 { .. }
            | Kind::PackedWidenI16x4ToI32x4
            | Kind::PackedNarrowI32x4ToI16x4Saturating
            | Kind::PackedSubI32x4
            | Kind::PackedPackI32x4PairToI16x8Saturating
            | Kind::PackedDeinterleave3U8x16
            | Kind::PackedInterleave3U8x16
            | Kind::PackedDeinterleave4U8x16
            | Kind::PackedInterleave4U8x16
            | Kind::PackedInterleave4U8x8
            | Kind::PackedConcatU8x8
            | Kind::PackedWidenAddU8x8ToI16x8
            | Kind::PackedWidenAddLowU8x16ToI16x8
            | Kind::PackedWidenAddHighU8x16ToI16x8
            | Kind::PackedNarrowPairI16x8ToU8x16Saturating
            | Kind::PackedWidenDupU8x4ToI16x8
            | Kind::PackedRoundingShiftRightArithmeticI32x4 { .. }
            | Kind::PackedWidenLowI16x8ToI32x4
            | Kind::PackedWidenHighI16x8ToI32x4
            | Kind::PackedCmpEqU8x16
            | Kind::PackedCmpGtI8x16
            | Kind::PackedBitAndU8x16
            | Kind::PackedMovemaskU8x16
            | Kind::PackedMovemaskU32x4
            | Kind::PackedMovemaskU64x2
            | Kind::PackedShiftLeftU32x4 { .. }
            | Kind::PackedShiftRightLogicalU32x4 { .. }
            | Kind::PackedBitAndU32x4
            | Kind::PackedBitAndNotU32x4
            | Kind::PackedBitXorU32x4
            | Kind::PackedBitOrU32x4
            | Kind::PackedSubU8x16
            | Kind::PackedMinU8x16
            | Kind::PackedMaxU8x16
            | Kind::PackedCmpEqU32x4
            | Kind::PackedCmpGtI32x4
            | Kind::PackedDivF32x4
            | Kind::PackedAddF64x2
            | Kind::PackedSubF64x2
            | Kind::PackedMulF64x2
            | Kind::PackedDivF64x2
            | Kind::PackedMinF32x4
            | Kind::PackedMaxF32x4
            | Kind::PackedMinF64x2
            | Kind::PackedMaxF64x2
            | Kind::PackedCmpEqF32x4
            | Kind::PackedCmpLtF32x4
            | Kind::PackedCmpLeF32x4
            | Kind::PackedCmpEqF64x2
            | Kind::PackedCmpLtF64x2
            | Kind::PackedCmpLeF64x2
            | Kind::PackedMulHighI16x8
            | Kind::PackedMulHighRoundScaleI16x8
            | Kind::PackedAddU64x2
            | Kind::PackedSubU64x2
            | Kind::PackedMaxI16x8
            | Kind::PackedCmpEqI16x8
            | Kind::PackedSaturatingAddU8x16
            | Kind::PackedSaturatingSubU8x16
            | Kind::PackedSaturatingAddI8x16
            | Kind::PackedSaturatingSubI8x16
            | Kind::PackedSaturatingAddI16x8
            | Kind::PackedSaturatingSubI16x8
            | Kind::PackedSaturatingAddU16x8
            | Kind::PackedSaturatingSubU16x8
            | Kind::PackedMinI8x16
            | Kind::PackedMaxI8x16
            | Kind::PackedMinU16x8
            | Kind::PackedMaxU16x8
            | Kind::PackedMinI32x4
            | Kind::PackedMaxI32x4
            | Kind::PackedMinU32x4
            | Kind::PackedMaxU32x4
            | Kind::PackedAvgU8x16
            | Kind::PackedAvgU16x8
            | Kind::PackedMulHighU16x8
            | Kind::PackedMulAddWordsToI32x4
            | Kind::PackedMulAddBytesU8I8SatToI16x8
            | Kind::PackedCmpEqU64x2
            | Kind::PackedCmpGtI64x2
            | Kind::PackedLoad128 { .. }
            | Kind::PackedStore128 { .. }
            | Kind::PackedUdotAddU8x16ToU32x4
            | Kind::PackedSdotAddI8x16ToI32x4
            | Kind::PackedUsdotAddU8I8x16ToI32x4
            | Kind::PackedLoad64ZeroExtend { .. }
            | Kind::PackedStore64 { .. }
            | Kind::PackedLoad32ZeroExtend { .. }
            | Kind::PackedStore32 { .. }
            | Kind::PackedLoad32ZeroExtendIndexed
            | Kind::PackedStore32Indexed
            | Kind::PackedLoad128Indexed { .. }
            | Kind::PackedStore128Indexed { .. }
            | Kind::PackedLoad128Pair { .. }
            | Kind::PackedStore128Pair { .. }
            | Kind::PackedMaterializeZero
            | Kind::PackedFromGpr64ZeroExtend
            | Kind::PackedBroadcastGpr { .. }
            | Kind::PackedToGpr64
            | Kind::PackedHighToGpr64
            | Kind::PackedMovemaskU8x16Reg
            | Kind::PackedMovemaskU32x4Reg
            | Kind::PackedMovemaskU64x2Reg
            | Kind::Float64ToVector128
            | Kind::Vector128ToFloat64
            | Kind::CopyFloat64
            | Kind::MaterializeScalarFloatImmediate { .. }
            | Kind::PackedFromGpr64Pair
            | Kind::PackedAddI16x8Reg
            | Kind::PackedSubI16x8Reg
            | Kind::PackedShiftRightArithmeticI16x8Reg { .. }
            | Kind::PackedShuffleI16x8Reg { .. }
            | Kind::PackedWidenU8x8ToI16x8Reg
            | Kind::PackedNarrowI16x8ToU8x8SaturatingReg
            | Kind::PackedAddU8x16Reg
            | Kind::PackedUnpackLowBytesU8x16Reg
            | Kind::PackedUnpackHighBytesU8x16Reg
            | Kind::PackedMinI16x8Reg
            | Kind::PackedCmpGtI16x8Reg
            | Kind::PackedBitAndI16x8Reg
            | Kind::PackedBitAndNotI16x8Reg
            | Kind::PackedAbsI16x8Reg
            | Kind::PackedAbsI8x16Reg
            | Kind::PackedAbsI32x4Reg
            | Kind::PackedSqrtF32x4Reg
            | Kind::PackedNegF32x4Reg
            | Kind::PackedSqrtF64x2Reg
            | Kind::PackedConvertI32x4ToF32x4Reg
            | Kind::PackedConvertF16x4ToF32x4Reg
            | Kind::PackedConvertF32x4ToF16x4Reg
            | Kind::PackedConvertF32x4ToI32x4SaturatingReg
            | Kind::PackedShiftLeftI16x8Reg { .. }
            | Kind::PackedShiftRightLogicalI16x8Reg { .. }
            | Kind::PackedShiftLeftU64x2Reg { .. }
            | Kind::PackedShiftRightLogicalU64x2Reg { .. }
            | Kind::PackedShiftLeftBytesU8x16Reg { .. }
            | Kind::PackedShiftRightBytesU8x16Reg { .. }
            | Kind::PackedShuffleU32x4Reg { .. }
            | Kind::PackedAddU32x4Reg
            | Kind::PackedUdotU8x16ToU32x4Reg
            | Kind::PackedBitXorU64x2Reg
            | Kind::PackedClmulStepU64x2Reg
            | Kind::PackedClmulXorU64x2Reg
            | Kind::PackedAddF32x4Reg
            | Kind::PackedSubF32x4Reg
            | Kind::PackedMulF32x4Reg
            | Kind::PackedFmaF32x4Reg
            | Kind::PackedFmaF64x2Reg
            | Kind::PackedBitSelectF32x4Reg
            | Kind::PackedTableLookup2U8x16Reg
            | Kind::PackedAbsDiffI16x8Reg
            | Kind::PackedBitSelectI16x8Reg
            | Kind::PackedMulI16x8Reg
            | Kind::PackedTblU8x16RawReg
            | Kind::PackedTblU8x16Reg
            | Kind::PackedAlignRightBytesU8x16Reg { .. }
            | Kind::PackedBitOrU8x16Reg
            | Kind::PackedMulI32x4Reg
            | Kind::PackedShiftRightArithmeticI32x4Reg { .. }
            | Kind::PackedWidenI16x4ToI32x4Reg
            | Kind::PackedNarrowI32x4ToI16x4SaturatingReg
            | Kind::PackedSubI32x4Reg
            | Kind::PackedPackI32x4PairToI16x8SaturatingReg
            | Kind::PackedNarrowPairI16x8ToU8x16SaturatingReg
            | Kind::PackedWidenDupU8x4ToI16x8Reg
            | Kind::PackedRoundingShiftRightArithmeticI32x4Reg { .. }
            | Kind::PackedWidenLowI16x8ToI32x4Reg
            | Kind::PackedWidenHighI16x8ToI32x4Reg
            | Kind::PackedCmpEqU8x16Reg
            | Kind::PackedCmpGtI8x16Reg
            | Kind::PackedBitAndU8x16Reg
            | Kind::PackedShiftLeftU32x4Reg { .. }
            | Kind::PackedShiftRightLogicalU32x4Reg { .. }
            | Kind::PackedBitAndU32x4Reg
            | Kind::PackedBitAndNotU32x4Reg
            | Kind::PackedBitXorU32x4Reg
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
            | Kind::PackedMinF32x4Reg
            | Kind::PackedMaxF32x4Reg
            | Kind::PackedMinF64x2Reg
            | Kind::PackedMaxF64x2Reg
            | Kind::PackedCmpEqF32x4Reg
            | Kind::PackedCmpLtF32x4Reg
            | Kind::PackedCmpLeF32x4Reg
            | Kind::PackedCmpEqF64x2Reg
            | Kind::PackedCmpLtF64x2Reg
            | Kind::PackedCmpLeF64x2Reg
            | Kind::PackedMulHighI16x8Reg
            | Kind::PackedMulHighRoundScaleI16x8Reg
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
            | Kind::PackedMulAddI32x4Reg
            | Kind::PackedMulAddI16x8Reg
            | Kind::PackedMulSubI16x8Reg
            | Kind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
            | Kind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { .. }
            | Kind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | Kind::PackedCopy128Reg
            | Kind::PackedConcatU8x8Reg
            | Kind::PackedWidenAddU8x8ToI16x8Reg
            | Kind::PackedWidenAddHighU8x16ToI16x8Reg
            | Kind::PackedWidenMulU8x8ToU16x8Reg
            | Kind::PackedWidenMulAddU8x8ToU16x8Reg
            | Kind::PackedUdotAddU8x16ToU32x4Reg
            | Kind::PackedSdotAddI8x16ToI32x4Reg
            | Kind::PackedUsdotAddU8I8x16ToI32x4Reg
            | Kind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. }
            | Kind::PackedCmpGeU16x8Reg
            | Kind::PackedCmpGtU16x8Reg
            | Kind::PackedSubHalvingU16x8Reg
            | Kind::PackedShiftLanesI16x8Reg
            | Kind::PackedShiftLanesU16x8Reg
            | Kind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | Kind::PackedAbsF32x4Reg
            | Kind::PackedAbsF64x2Reg
            | Kind::PackedNegF64x2Reg
            | Kind::PackedReduceIntReg { .. }
            | Kind::PackedReduceFloatReg { .. }
            | Kind::PackedShuffleGeneralI16x8Reg { .. }
            | Kind::PackedDeinterleave3U8x16MemToRegs
            | Kind::PackedInterleave3U8x16RegsToMem
            | Kind::PackedDeinterleave4U8x16MemToRegs
            | Kind::PackedInterleave4U8x16RegsToMem
            | Kind::PackedInterleave4U8x8RegsToMem
    )
}

fn check_alt(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    family: Fam,
) -> Result<(), Error> {
    if physical.identity() != crate::canonical_aarch64_physical_register_model_identity() {
        return Err(Error::NonCanonicalPhysicalModel);
    }
    if alternative != (MachineAlternativeKey { family, variant: 0 }) {
        return Err(Error::AlternativeMismatch);
    }
    Ok(())
}

fn resolve_gpr(physical: &ValidatedPhysicalRegisterModel, id: RegisterViewId) -> Result<u8, Error> {
    resolve_gpr64(physical, id)
}

fn resolve_exact_gprs<const N: usize>(
    physical: &ValidatedPhysicalRegisterModel,
    operands: &[RegisterViewId],
) -> Result<[u8; N], Error> {
    let mut out = [0u8; N];
    for (index, &id) in operands.iter().enumerate() {
        let reg = resolve_gpr64(physical, id)?;
        if index < N {
            out[index] = reg;
        }
    }
    if operands.len() != N {
        return Err(Error::OperandCountMismatch);
    }
    Ok(out)
}

fn resolve_vec(physical: &ValidatedPhysicalRegisterModel, id: RegisterViewId) -> Result<u8, Error> {
    let view = physical
        .model()
        .view(id)
        .ok_or(Error::EncodedFormMismatch)?;
    view.name
        .strip_prefix('q')
        .and_then(|s| s.parse::<u8>().ok())
        .filter(|&i| i <= 31 && view.bits == 128 && view.allocatable)
        .ok_or(Error::EncodedFormMismatch)
}

fn resolve_float64(
    physical: &ValidatedPhysicalRegisterModel,
    id: RegisterViewId,
) -> Result<u8, Error> {
    let view = physical
        .model()
        .view(id)
        .ok_or(Error::EncodedFormMismatch)?;
    view.name
        .strip_prefix('d')
        .and_then(|s| s.parse::<u8>().ok())
        .filter(|&i| i <= 31 && view.bits == 64 && view.allocatable)
        .ok_or(Error::EncodedFormMismatch)
}

fn q_register_units() -> &'static [Vec<register_model::RegisterUnitId>; 32] {
    static UNITS: std::sync::OnceLock<[Vec<register_model::RegisterUnitId>; 32]> =
        std::sync::OnceLock::new();
    UNITS.get_or_init(|| {
        let physical = aarch64_physical_register_model_ref();
        std::array::from_fn(|index| {
            let name = format!("q{index}");
            physical.view_named(&name).unwrap().units.clone()
        })
    })
}

fn clobber_units(names: &[&str]) -> Vec<register_model::RegisterUnitId> {
    if names.is_empty() {
        return Vec::new();
    }
    let table = q_register_units();
    let mut out = Vec::with_capacity(names.len() * 2);
    for name in names {
        if let Some(idx) = name
            .strip_prefix('q')
            .and_then(|rest| rest.parse::<usize>().ok())
            .filter(|&i| i < 32)
        {
            out.extend_from_slice(&table[idx]);
        } else {
            let physical = aarch64_physical_register_model_ref();
            out.extend(physical.view_named(name).unwrap().units.iter().copied());
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

fn make_encoded_bytes(
    bytes: Vec<u8>,
    operands: &[RegisterViewId],
    read_idx: Vec<u16>,
    write_idx: Vec<u16>,
    clobbers: &[&str],
    memory: MemEff,
    trap: Trap,
) -> Encoded {
    let register_reads = read_idx.iter().map(|&i| operands[usize::from(i)]).collect();
    let register_writes = write_idx
        .iter()
        .map(|&i| operands[usize::from(i)])
        .collect();
    Encoded {
        bytes,
        footprint: Footprint {
            register_reads,
            register_writes,
            writes_nzcv: false,
            encoded: MachineEncodedEffects {
                external_operand_reads: read_idx,
                external_operand_writes: write_idx,
                implicit_unit_uses: Vec::new(),
                implicit_unit_defs: Vec::new(),
                implicit_unit_clobbers: clobber_units(clobbers),
                memory,
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap,
                control: MachineEncodedControlEffect::FallThroughV1,
            },
        },
    }
}

fn make_encoded(
    words: &[u32],
    operands: &[RegisterViewId],
    read_idx: Vec<u16>,
    write_idx: Vec<u16>,
    clobbers: &[&str],
    memory: MemEff,
    trap: Trap,
) -> Encoded {
    make_encoded_bytes(
        enc::to_bytes(words),
        operands,
        read_idx,
        write_idx,
        clobbers,
        memory,
        trap,
    )
}

fn mixed_dot_words(a: u8, b: u8, acc: u8, dst: u8, [lo, hi, signed]: [u8; 3]) -> [u32; 10] {
    [
        neon_rr(0x2f08_a400, lo, a),           // uxtl   vLo.8h, va.8b
        neon_rr(0x0f08_a400, signed, b),       // sxtl   vSigned.8h, vb.8b
        neon_rrr(0x4e60_9c00, lo, lo, signed), // mul    vLo.8h, vLo.8h, vSigned.8h
        neon_rr(0x6f08_a400, hi, a),           // uxtl2  vHi.8h, va.16b
        neon_rr(0x4f08_a400, signed, b),       // sxtl2  vSigned.8h, vb.16b
        neon_rrr(0x4e60_9c00, hi, hi, signed), // mul    vHi.8h, vHi.8h, vSigned.8h
        neon_rr(0x4e60_2800, lo, lo),          // saddlp vLo.4s, vLo.8h
        neon_rr(0x4e60_2800, hi, hi),          // saddlp vHi.4s, vHi.8h
        neon_rrr(0x4ea0_bc00, lo, lo, hi),     // addp   vLo.4s, vLo.4s, vHi.4s
        neon_rrr(0x4ea0_8400, dst, acc, lo),   // add    vDst.4s, vAcc.4s, vLo.4s
    ]
}

fn neon_rrr(base: u32, vd: u8, vn: u8, vm: u8) -> u32 {
    base | (u32::from(vm) << 16) | (u32::from(vn) << 5) | u32::from(vd)
}

fn neon_rr(base: u32, vd: u8, vn: u8) -> u32 {
    base | (u32::from(vn) << 5) | u32::from(vd)
}

fn append_fast_shuffle<const N: usize>(
    words: &mut enc::WordBuf<N>,
    pattern: Fast,
    vd: u8,
    lhs: u8,
    rhs: u8,
) {
    match pattern {
        Fast::InterleaveLowWords => words.push(neon_rrr(0x4e40_3800, vd, lhs, rhs)),
        Fast::InterleaveHighWords => words.push(neon_rrr(0x4e40_7800, vd, lhs, rhs)),
        Fast::InterleaveLowDoublewords => words.push(neon_rrr(0x4e80_3800, vd, lhs, rhs)),
        Fast::InterleaveHighDoublewords => words.push(neon_rrr(0x4e80_7800, vd, lhs, rhs)),
        Fast::InterleaveLowQuadwords => words.push(neon_rrr(0x4ec0_3800, vd, lhs, rhs)),
        Fast::InterleaveHighQuadwords => words.push(neon_rrr(0x4ec0_7800, vd, lhs, rhs)),
        Fast::LowPairDuplicateLow => {
            words.push(neon_rrr(0x4e80_3800, vd, lhs, rhs));
            words.push(neon_rr(0x4e08_0400, vd, vd));
        }
        Fast::LowPairDuplicateHigh => {
            words.push(neon_rrr(0x4e80_3800, vd, lhs, rhs));
            words.push(neon_rr(0x4e18_0400, vd, vd));
        }
        Fast::HighPairDuplicateLow => {
            words.push(neon_rrr(0x4e80_7800, vd, lhs, rhs));
            words.push(neon_rr(0x4e08_0400, vd, vd));
        }
        Fast::HighPairDuplicateHigh => {
            words.push(neon_rrr(0x4e80_7800, vd, lhs, rhs));
            words.push(neon_rr(0x4e18_0400, vd, vd));
        }
    }
}

fn encode_vector_mem_word(
    is_load: bool,
    byte_count: u16,
    base: u8,
    vec: u8,
    byte_offset: u32,
) -> Result<u32, Error> {
    let scale = u32::from(byte_count);
    let (scaled_op, unscaled_op) = match (is_load, byte_count) {
        (true, 16) => (0x3dc0_0000_u32, 0x3cc0_0000_u32),
        (false, 16) => (0x3d80_0000_u32, 0x3c80_0000_u32),
        (true, 8) => (0xfd40_0000_u32, 0xfc40_0000_u32),
        (false, 8) => (0xfd00_0000_u32, 0xfc00_0000_u32),
        (true, 4) => (0xbd40_0000_u32, 0xbc40_0000_u32),
        (false, 4) => (0xbd00_0000_u32, 0xbc00_0000_u32),
        _ => return Err(Error::EncodedFormMismatch),
    };
    if byte_offset.is_multiple_of(scale) && byte_offset / scale <= 4095 {
        Ok(enc::ldst_imm(scaled_op, vec, base, byte_offset / scale))
    } else if byte_offset <= 255 {
        Ok(unscaled_op | (byte_offset << 12) | (u32::from(base) << 5) | u32::from(vec))
    } else {
        Err(Error::EncodedFormMismatch)
    }
}

fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<Encoded, Error> {
    const BINARY_MEM: MemEff = MemEff::PackedBinary16BytesV1 {
        left_pointer_operand: 0,
        right_pointer_operand: 1,
        destination_pointer_operand: 2,
    };

    match kind {
        Kind::PackedAddU8x16
        | Kind::PackedAddI16x8
        | Kind::PackedSubI16x8
        | Kind::PackedMinI16x8
        | Kind::PackedCmpGtI16x8
        | Kind::PackedBitAndI16x8
        | Kind::PackedBitAndNotI16x8
        | Kind::PackedAddU32x4
        | Kind::PackedBitXorU64x2
        | Kind::PackedAddF32x4
        | Kind::PackedSubF32x4
        | Kind::PackedMulF32x4
        | Kind::PackedAbsDiffI16x8
        | Kind::PackedMulI16x8
        | Kind::PackedTblU8x16
        | Kind::PackedBitOrU8x16
        | Kind::PackedMulI32x4
        | Kind::PackedSubI32x4
        | Kind::PackedCmpEqU8x16
        | Kind::PackedCmpGtI8x16
        | Kind::PackedBitAndU8x16
        | Kind::PackedBitAndU32x4
        | Kind::PackedBitAndNotU32x4
        | Kind::PackedBitXorU32x4
        | Kind::PackedBitOrU32x4
        | Kind::PackedSubU8x16
        | Kind::PackedMinU8x16
        | Kind::PackedMaxU8x16
        | Kind::PackedCmpEqU32x4
        | Kind::PackedCmpGtI32x4
        | Kind::PackedDivF32x4
        | Kind::PackedAddF64x2
        | Kind::PackedSubF64x2
        | Kind::PackedMulF64x2
        | Kind::PackedDivF64x2
        | Kind::PackedMinF32x4
        | Kind::PackedMaxF32x4
        | Kind::PackedMinF64x2
        | Kind::PackedMaxF64x2
        | Kind::PackedCmpEqF32x4
        | Kind::PackedCmpLtF32x4
        | Kind::PackedCmpLeF32x4
        | Kind::PackedCmpEqF64x2
        | Kind::PackedCmpLtF64x2
        | Kind::PackedCmpLeF64x2
        | Kind::PackedMulHighRoundScaleI16x8
        | Kind::PackedAddU64x2
        | Kind::PackedSubU64x2
        | Kind::PackedMaxI16x8
        | Kind::PackedCmpEqI16x8
        | Kind::PackedSaturatingAddU8x16
        | Kind::PackedSaturatingSubU8x16
        | Kind::PackedSaturatingAddI8x16
        | Kind::PackedSaturatingSubI8x16
        | Kind::PackedSaturatingAddI16x8
        | Kind::PackedSaturatingSubI16x8
        | Kind::PackedSaturatingAddU16x8
        | Kind::PackedSaturatingSubU16x8
        | Kind::PackedMinI8x16
        | Kind::PackedMaxI8x16
        | Kind::PackedMinU16x8
        | Kind::PackedMaxU16x8
        | Kind::PackedMinI32x4
        | Kind::PackedMaxI32x4
        | Kind::PackedMinU32x4
        | Kind::PackedMaxU32x4
        | Kind::PackedAvgU8x16
        | Kind::PackedAvgU16x8
        | Kind::PackedCmpEqU64x2
        | Kind::PackedCmpGtI64x2
        | Kind::PackedAlignRightBytesU8x16 { .. } => {
            let (family, op) = match kind {
                Kind::PackedAddU8x16 => (Fam::PackedAddU8x16, 0x4e21_8400_u32),
                Kind::PackedAddI16x8 => (Fam::PackedAddI16x8, 0x4e61_8400_u32),
                Kind::PackedSubI16x8 => (Fam::PackedSubI16x8, 0x6e61_8400_u32),
                Kind::PackedMinI16x8 => (Fam::PackedMinI16x8, 0x4e61_6c00_u32),
                Kind::PackedCmpGtI16x8 => (Fam::PackedCmpGtI16x8, 0x4e61_3400_u32),
                Kind::PackedBitAndI16x8 => (Fam::PackedBitAndI16x8, 0x4e21_1c00_u32),
                Kind::PackedBitAndNotI16x8 => (Fam::PackedBitAndNotI16x8, 0x4e60_1c20_u32),
                Kind::PackedAddU32x4 => (Fam::PackedAddU32x4, 0x4ea1_8400_u32),
                Kind::PackedBitXorU64x2 => (Fam::PackedBitXorU64x2, 0x6e21_1c00_u32),
                Kind::PackedAddF32x4 => (Fam::PackedAddF32x4, 0x4e21_d400_u32),
                Kind::PackedSubF32x4 => (Fam::PackedSubF32x4, 0x4ea1_d400_u32),
                Kind::PackedMulF32x4 => (Fam::PackedMulF32x4, 0x6e21_dc00_u32),
                Kind::PackedAbsDiffI16x8 => (Fam::PackedAbsDiffI16x8, 0x4e61_7400_u32),
                Kind::PackedMulI16x8 => (Fam::PackedMulI16x8, 0x4e61_9c00_u32),
                Kind::PackedTblU8x16 => (Fam::PackedTblU8x16, 0x4e01_0000_u32),
                Kind::PackedBitOrU8x16 => (Fam::PackedBitOrU8x16, 0x4ea1_1c00_u32),
                Kind::PackedCmpEqU8x16 => (Fam::PackedCmpEqU8x16, 0x6e21_8c00_u32),
                Kind::PackedCmpGtI8x16 => (Fam::PackedCmpGtI8x16, 0x4e21_3400_u32),
                Kind::PackedBitAndU8x16 => (Fam::PackedBitAndU8x16, 0x4e21_1c00_u32),
                Kind::PackedBitAndU32x4 => (Fam::PackedBitAndU32x4, 0x4e21_1c00_u32),
                // pandn(mask, value) = (~mask) & value = bic v0.16b, v1.16b, v0.16b
                Kind::PackedBitAndNotU32x4 => (Fam::PackedBitAndNotU32x4, 0x4e60_1c20_u32),
                Kind::PackedBitXorU32x4 => (Fam::PackedBitXorU32x4, 0x6e21_1c00_u32),
                Kind::PackedBitOrU32x4 => (Fam::PackedBitOrU32x4, 0x4ea1_1c00_u32),
                Kind::PackedMulI32x4 => (Fam::PackedMulI32x4, 0x4ea1_9c00_u32),
                Kind::PackedSubI32x4 => (Fam::PackedSubI32x4, 0x6ea1_8400_u32),
                Kind::PackedSubU8x16 => (Fam::PackedSubU8x16, 0x6e21_8400_u32),
                Kind::PackedMinU8x16 => (Fam::PackedMinU8x16, 0x6e21_6c00_u32),
                Kind::PackedMaxU8x16 => (Fam::PackedMaxU8x16, 0x6e21_6400_u32),
                Kind::PackedCmpEqU32x4 => (Fam::PackedCmpEqU32x4, 0x6ea1_8c00_u32),
                Kind::PackedCmpGtI32x4 => (Fam::PackedCmpGtI32x4, 0x4ea1_3400_u32),
                Kind::PackedDivF32x4 => (Fam::PackedDivF32x4, 0x6e21_fc00_u32),
                Kind::PackedAddF64x2 => (Fam::PackedAddF64x2, 0x4e61_d400_u32),
                Kind::PackedSubF64x2 => (Fam::PackedSubF64x2, 0x4ee1_d400_u32),
                Kind::PackedMulF64x2 => (Fam::PackedMulF64x2, 0x6e61_dc00_u32),
                Kind::PackedDivF64x2 => (Fam::PackedDivF64x2, 0x6e61_fc00_u32),
                Kind::PackedMinF32x4 => (Fam::PackedMinF32x4, 0x4ea1_c400_u32),
                Kind::PackedMaxF32x4 => (Fam::PackedMaxF32x4, 0x4e21_c400_u32),
                Kind::PackedMinF64x2 => (Fam::PackedMinF64x2, 0x4ee1_c400_u32),
                Kind::PackedMaxF64x2 => (Fam::PackedMaxF64x2, 0x4e61_c400_u32),
                Kind::PackedCmpEqF32x4 => (Fam::PackedCmpEqF32x4, 0x4e21_e400_u32),
                Kind::PackedCmpLtF32x4 => (Fam::PackedCmpLtF32x4, 0x6ea0_e420_u32),
                Kind::PackedCmpLeF32x4 => (Fam::PackedCmpLeF32x4, 0x6e20_e420_u32),
                Kind::PackedCmpEqF64x2 => (Fam::PackedCmpEqF64x2, 0x4e61_e400_u32),
                Kind::PackedCmpLtF64x2 => (Fam::PackedCmpLtF64x2, 0x6ee0_e420_u32),
                Kind::PackedCmpLeF64x2 => (Fam::PackedCmpLeF64x2, 0x6e60_e420_u32),
                Kind::PackedMulHighRoundScaleI16x8 => {
                    (Fam::PackedMulHighRoundScaleI16x8, 0x6e61_b400_u32)
                }
                Kind::PackedAddU64x2 => (Fam::PackedAddU64x2, 0x4ee1_8400_u32),
                Kind::PackedSubU64x2 => (Fam::PackedSubU64x2, 0x6ee1_8400_u32),
                Kind::PackedMaxI16x8 => (Fam::PackedMaxI16x8, 0x4e61_6400_u32),
                Kind::PackedCmpEqI16x8 => (Fam::PackedCmpEqI16x8, 0x6e61_8c00_u32),
                Kind::PackedSaturatingAddU8x16 => (Fam::PackedSaturatingAddU8x16, 0x6e21_0c00_u32),
                Kind::PackedSaturatingSubU8x16 => (Fam::PackedSaturatingSubU8x16, 0x6e21_2c00_u32),
                Kind::PackedSaturatingAddI8x16 => (Fam::PackedSaturatingAddI8x16, 0x4e21_0c00_u32),
                Kind::PackedSaturatingSubI8x16 => (Fam::PackedSaturatingSubI8x16, 0x4e21_2c00_u32),
                Kind::PackedSaturatingAddI16x8 => (Fam::PackedSaturatingAddI16x8, 0x4e61_0c00_u32),
                Kind::PackedSaturatingSubI16x8 => (Fam::PackedSaturatingSubI16x8, 0x4e61_2c00_u32),
                Kind::PackedSaturatingAddU16x8 => (Fam::PackedSaturatingAddU16x8, 0x6e61_0c00_u32),
                Kind::PackedSaturatingSubU16x8 => (Fam::PackedSaturatingSubU16x8, 0x6e61_2c00_u32),
                Kind::PackedMinI8x16 => (Fam::PackedMinI8x16, 0x4e21_6c00_u32),
                Kind::PackedMaxI8x16 => (Fam::PackedMaxI8x16, 0x4e21_6400_u32),
                Kind::PackedMinU16x8 => (Fam::PackedMinU16x8, 0x6e61_6c00_u32),
                Kind::PackedMaxU16x8 => (Fam::PackedMaxU16x8, 0x6e61_6400_u32),
                Kind::PackedMinI32x4 => (Fam::PackedMinI32x4, 0x4ea1_6c00_u32),
                Kind::PackedMaxI32x4 => (Fam::PackedMaxI32x4, 0x4ea1_6400_u32),
                Kind::PackedMinU32x4 => (Fam::PackedMinU32x4, 0x6ea1_6c00_u32),
                Kind::PackedMaxU32x4 => (Fam::PackedMaxU32x4, 0x6ea1_6400_u32),
                Kind::PackedAvgU8x16 => (Fam::PackedAvgU8x16, 0x6e21_1400_u32),
                Kind::PackedAvgU16x8 => (Fam::PackedAvgU16x8, 0x6e61_1400_u32),
                Kind::PackedCmpEqU64x2 => (Fam::PackedCmpEqU64x2, 0x6ee1_8c00_u32),
                Kind::PackedCmpGtI64x2 => (Fam::PackedCmpGtI64x2, 0x4ee1_3400_u32),
                // ext v0.16b, v1.16b (low=right), v0.16b (high=left), #count
                Kind::PackedAlignRightBytesU8x16 { count } => {
                    if count >= 16 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    (
                        Fam::PackedAlignRightBytesU8x16,
                        0x6e00_0020_u32 | (u32::from(count) << 11),
                    )
                }
                _ => unreachable!(),
            };
            check_alt(physical, alternative, family)?;
            let r = resolve_exact_gprs::<3>(physical, operands)?;
            let words = [
                0x3dc0_0000 | (u32::from(r[0]) << 5),
                0x3dc0_0001 | (u32::from(r[1]) << 5),
                op,
                0x3d80_0000 | (u32::from(r[2]) << 5),
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                Vec::new(),
                &["q0", "q1"],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedMovemaskU8x16 => {
            check_alt(physical, alternative, Fam::PackedMovemaskU8x16)?;
            let r = resolve_exact_gprs::<3>(physical, operands)?;
            let (src, dst, scratch) = (r[0], r[1], r[2]);
            let s = u32::from(scratch);
            let words = [
                0x3dc0_0000 | (u32::from(src) << 5), // ldr q0, [src]
                0x4f09_0400,                         // sshr v0.16b, v0.16b, #7
                0xd280_0000 | (0x0201 << 5) | s,     // movz x_scr, #0x0201
                0xf2a0_0000 | (0x0804 << 5) | s,     // movk x_scr, #0x0804, lsl #16
                0xf2c0_0000 | (0x2010 << 5) | s,     // movk x_scr, #0x2010, lsl #32
                0xf2e0_0000 | (0x8040 << 5) | s,     // movk x_scr, #0x8040, lsl #48
                0x4e08_0c01 | (s << 5),              // dup v1.2d, x_scr
                0x4e21_1c00,                         // and v0.16b, v0.16b, v1.16b
                0x4f00_0401,                         // movi v1.4s, #0
                0x4e21_bc00,                         // addp v0.16b, v0.16b, v1.16b
                0x4e21_bc00,                         // addp v0.16b, v0.16b, v1.16b
                0x4e21_bc00,                         // addp v0.16b, v0.16b, v1.16b
                0xbd00_0000 | (u32::from(dst) << 5), // str s0, [dst]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                &["q0", "q1"],
                MemEff::PackedUnary16To4BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedMovemaskU32x4 => {
            check_alt(physical, alternative, Fam::PackedMovemaskU32x4)?;
            let r = resolve_exact_gprs::<3>(physical, operands)?;
            let (src, dst, scratch) = (r[0], r[1], r[2]);
            let s = u32::from(scratch);
            let words = [
                0x3dc0_0000 | (u32::from(src) << 5), // ldr q0, [src]
                0x4f21_0400,                         // sshr v0.4s, v0.4s, #31
                0xd280_0000 | (1 << 5) | s,          // movz x_scr, #1
                0xf2c0_0000 | (2 << 5) | s,          // movk x_scr, #2, lsl #32
                0x4e08_1c01 | (s << 5),              // ins v1.d[0], x_scr
                0xd280_0000 | (4 << 5) | s,          // movz x_scr, #4
                0xf2c0_0000 | (8 << 5) | s,          // movk x_scr, #8, lsl #32
                0x4e18_1c01 | (s << 5),              // ins v1.d[1], x_scr
                0x4e21_1c00,                         // and v0.16b, v0.16b, v1.16b
                0x4eb1_b800,                         // addv s0, v0.4s
                0xbd00_0000 | (u32::from(dst) << 5), // str s0, [dst]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                &["q0", "q1"],
                MemEff::PackedUnary16To4BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedMovemaskU64x2 => {
            check_alt(physical, alternative, Fam::PackedMovemaskU64x2)?;
            let r = resolve_exact_gprs::<3>(physical, operands)?;
            let (src, dst, scratch) = (r[0], r[1], r[2]);
            let s = u32::from(scratch);
            let words = [
                0x3dc0_0000 | (u32::from(src) << 5), // ldr q0, [src]
                0x4f41_0400,                         // sshr v0.2d, v0.2d, #63
                0xd280_0000 | (1 << 5) | s,          // movz x_scr, #1
                0x4e08_1c01 | (s << 5),              // ins v1.d[0], x_scr
                0xd280_0000 | (2 << 5) | s,          // movz x_scr, #2
                0x4e18_1c01 | (s << 5),              // ins v1.d[1], x_scr
                0x4e21_1c00,                         // and v0.16b, v0.16b, v1.16b
                0x4ee0_bc00,                         // addp v0.2d, v0.2d, v0.2d
                0xbd00_0000 | (u32::from(dst) << 5), // str s0, [dst]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                &["q0", "q1"],
                MemEff::PackedUnary16To4BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedTableLookup2U8x16 => {
            check_alt(physical, alternative, Fam::PackedTableLookup2U8x16)?;
            let r = resolve_exact_gprs::<4>(physical, operands)?;
            let words = [
                0x3dc0_0000 | (u32::from(r[0]) << 5), // ldr q0, [t0]
                0x3dc0_0001 | (u32::from(r[1]) << 5), // ldr q1, [t1]
                0x3dc0_0002 | (u32::from(r[2]) << 5), // ldr q2, [idx]
                neon_rrr(0x4e00_2000, 0, 0, 2),       // tbl v0.16b, {v0.16b, v1.16b}, v2.16b
                0x3d80_0000 | (u32::from(r[3]) << 5), // str q0, [dst]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2, 3],
                Vec::new(),
                &["q0", "q1", "q2"],
                MemEff::PackedTernary16BytesV1 {
                    a_pointer_operand: 0,
                    b_pointer_operand: 1,
                    c_pointer_operand: 2,
                    destination_pointer_operand: 3,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedFmaF32x4 | Kind::PackedFmaF64x2 => {
            let (fam, fmla_word) = match kind {
                Kind::PackedFmaF32x4 => (Fam::PackedFmaF32x4, 0x4e22_cc20_u32), // fmla v0.4s, v1.4s, v2.4s
                Kind::PackedFmaF64x2 => (Fam::PackedFmaF64x2, 0x4e62_cc20_u32), // fmla v0.2d, v1.2d, v2.2d
                _ => unreachable!(),
            };
            check_alt(physical, alternative, fam)?;
            let r = resolve_exact_gprs::<4>(physical, operands)?;
            let words = [
                0x3dc0_0000 | (u32::from(r[2]) << 5), // ldr q0, [c]
                0x3dc0_0001 | (u32::from(r[0]) << 5), // ldr q1, [a]
                0x3dc0_0002 | (u32::from(r[1]) << 5), // ldr q2, [b]
                fmla_word,
                0x3d80_0000 | (u32::from(r[3]) << 5), // str q0, [dst]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2, 3],
                Vec::new(),
                &["q0", "q1", "q2"],
                MemEff::PackedTernary16BytesV1 {
                    a_pointer_operand: 0,
                    b_pointer_operand: 1,
                    c_pointer_operand: 2,
                    destination_pointer_operand: 3,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedBitSelectF32x4 => {
            check_alt(physical, alternative, Fam::PackedBitSelectF32x4)?;
            let r = resolve_exact_gprs::<4>(physical, operands)?;
            let words = [
                0x3dc0_0000 | (u32::from(r[0]) << 5), // ldr q0, [mask]
                0x3dc0_0001 | (u32::from(r[1]) << 5), // ldr q1, [when_true]
                0x3dc0_0002 | (u32::from(r[2]) << 5), // ldr q2, [when_false]
                0x6e62_1c20,                          // bsl v0.16b, v1.16b, v2.16b
                0x3d80_0000 | (u32::from(r[3]) << 5), // str q0, [dst]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2, 3],
                Vec::new(),
                &["q0", "q1", "q2"],
                MemEff::PackedTernary16BytesV1 {
                    a_pointer_operand: 0,
                    b_pointer_operand: 1,
                    c_pointer_operand: 2,
                    destination_pointer_operand: 3,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedPackI32x4PairToI16x8Saturating => {
            check_alt(
                physical,
                alternative,
                Fam::PackedPackI32x4PairToI16x8Saturating,
            )?;
            let r = resolve_exact_gprs::<3>(physical, operands)?;
            let words = [
                0x3dc0_0000 | (u32::from(r[0]) << 5), // ldr q0, [r0]
                0x3dc0_0001 | (u32::from(r[1]) << 5), // ldr q1, [r1]
                0x0e61_4800,                          // sqxtn.4h v0, v0
                0x4e61_4820,                          // sqxtn2.8h v0, v1
                0x3d80_0000 | (u32::from(r[2]) << 5), // str q0, [r2]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                Vec::new(),
                &["q0", "q1"],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedConcatU8x8 => {
            check_alt(physical, alternative, Fam::PackedConcatU8x8)?;
            let r = resolve_exact_gprs::<3>(physical, operands)?;
            let words = [
                0xfd40_0000 | (u32::from(r[0]) << 5), // ldr d0, [r0]
                0xfd40_0001 | (u32::from(r[1]) << 5), // ldr d1, [r1]
                0x6e18_0420,                          // mov.d v0[1], v1[0]
                0x3d80_0000 | (u32::from(r[2]) << 5), // str q0, [r2]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                Vec::new(),
                &["q0", "q1"],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedWidenAddU8x8ToI16x8
        | Kind::PackedWidenAddLowU8x16ToI16x8
        | Kind::PackedWidenAddHighU8x16ToI16x8 => {
            let (fam, load_base, op) = match kind {
                Kind::PackedWidenAddU8x8ToI16x8 => (
                    Fam::PackedWidenAddU8x8ToI16x8,
                    0xfd40_0000_u32,
                    0x2e20_0000_u32,
                ),
                Kind::PackedWidenAddLowU8x16ToI16x8 => (
                    Fam::PackedWidenAddLowU8x16ToI16x8,
                    0x3dc0_0000_u32,
                    0x2e20_0000_u32,
                ),
                Kind::PackedWidenAddHighU8x16ToI16x8 => (
                    Fam::PackedWidenAddHighU8x16ToI16x8,
                    0x3dc0_0000_u32,
                    0x6e20_0000_u32,
                ),
                _ => unreachable!(),
            };
            check_alt(physical, alternative, fam)?;
            let r = resolve_exact_gprs::<3>(physical, operands)?;
            let words = [
                load_base | (u32::from(r[0]) << 5),
                (load_base | 1) | (u32::from(r[1]) << 5),
                neon_rrr(op, 0, 0, 1), // uaddl.8h / uaddl2.8h v0, v0, v1
                0x3d80_0000 | (u32::from(r[2]) << 5), // str q0, [r2]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                Vec::new(),
                &["q0", "q1"],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedWidenLowI16x8ToI32x4 | Kind::PackedWidenHighI16x8ToI32x4 => {
            let is_high = matches!(kind, Kind::PackedWidenHighI16x8ToI32x4);
            check_alt(
                physical,
                alternative,
                if is_high {
                    Fam::PackedWidenHighI16x8ToI32x4
                } else {
                    Fam::PackedWidenLowI16x8ToI32x4
                },
            )?;
            let r = resolve_exact_gprs::<2>(physical, operands)?;
            let op = if is_high { 0x4f10_a400 } else { 0x0f10_a400 };
            let words = [
                0x3dc0_0000 | (u32::from(r[0]) << 5), // ldr q0, [r0]
                op,                                   // sshll/sshll2.4s v0, v0, #0
                0x3d80_0000 | (u32::from(r[1]) << 5), // str q0, [r1]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                Vec::new(),
                &["q0"],
                MemEff::PackedUnary16To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedDeinterleave3U8x16
        | Kind::PackedInterleave3U8x16
        | Kind::PackedDeinterleave4U8x16
        | Kind::PackedInterleave4U8x16
        | Kind::PackedInterleave4U8x8 => {
            let (fam, load_op, store_op, clobbers): (Fam, u32, u32, &[&str]) = match kind {
                Kind::PackedDeinterleave3U8x16 => (
                    Fam::PackedDeinterleave3U8x16,
                    0x4c40_4000, // ld3.16b {v0, v1, v2}, [r0]
                    0x4c00_6000, // st1.16b {v0, v1, v2}, [r1]
                    &["q0", "q1", "q2"],
                ),
                Kind::PackedInterleave3U8x16 => (
                    Fam::PackedInterleave3U8x16,
                    0x4c40_6000, // ld1.16b {v0, v1, v2}, [r0]
                    0x4c00_4000, // st3.16b {v0, v1, v2}, [r1]
                    &["q0", "q1", "q2"],
                ),
                Kind::PackedDeinterleave4U8x16 => (
                    Fam::PackedDeinterleave4U8x16,
                    0x4c40_0000, // ld4.16b {v0, v1, v2, v3}, [r0]
                    0x4c00_2000, // st1.16b {v0, v1, v2, v3}, [r1]
                    &["q0", "q1", "q2", "q3"],
                ),
                Kind::PackedInterleave4U8x16 => (
                    Fam::PackedInterleave4U8x16,
                    0x4c40_2000, // ld1.16b {v0, v1, v2, v3}, [r0]
                    0x4c00_0000, // st4.16b {v0, v1, v2, v3}, [r1]
                    &["q0", "q1", "q2", "q3"],
                ),
                Kind::PackedInterleave4U8x8 => (
                    Fam::PackedInterleave4U8x8,
                    0x0c40_2000, // ld1.8b {v0, v1, v2, v3}, [r0]
                    0x0c00_0000, // st4.8b {v0, v1, v2, v3}, [r1]
                    &["q0", "q1", "q2", "q3"],
                ),
                _ => unreachable!(),
            };
            check_alt(physical, alternative, fam)?;
            let r = resolve_exact_gprs::<2>(physical, operands)?;
            let words = [
                load_op | (u32::from(r[0]) << 5),
                store_op | (u32::from(r[1]) << 5),
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                Vec::new(),
                clobbers,
                MemEff::PackedUnary16To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedNarrowPairI16x8ToU8x16Saturating => {
            check_alt(
                physical,
                alternative,
                Fam::PackedNarrowPairI16x8ToU8x16Saturating,
            )?;
            let r = resolve_exact_gprs::<3>(physical, operands)?;
            let words = [
                0x3dc0_0000 | (u32::from(r[0]) << 5), // ldr q0, [r0]
                0x3dc0_0001 | (u32::from(r[1]) << 5), // ldr q1, [r1]
                0x2e21_2800,                          // sqxtun.8b v0, v0
                0x6e21_2820,                          // sqxtun2.16b v0, v1
                0x3d80_0000 | (u32::from(r[2]) << 5), // str q0, [r2]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                Vec::new(),
                &["q0", "q1"],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedWidenDupU8x4ToI16x8 => {
            check_alt(physical, alternative, Fam::PackedWidenDupU8x4ToI16x8)?;
            let r = resolve_exact_gprs::<2>(physical, operands)?;
            let words = [
                0xbd40_0000 | (u32::from(r[0]) << 5), // ldr s0, [r0]
                0x0e00_3800,                          // zip1.8b v0, v0, v0
                0x2f08_a400,                          // ushll.8h v0, v0, #0
                0x3d80_0000 | (u32::from(r[1]) << 5), // str q0, [r1]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                Vec::new(),
                &["q0"],
                MemEff::PackedUnary4To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedRoundingShiftRightArithmeticI32x4 { count } => {
            if count >= 32 {
                return Err(Error::EncodedFormMismatch);
            }
            check_alt(
                physical,
                alternative,
                Fam::PackedRoundingShiftRightArithmeticI32x4,
            )?;
            let r = resolve_exact_gprs::<2>(physical, operands)?;
            let op = if count == 0 {
                0x4ea0_1c00 // mov.16b v0, v0
            } else {
                0x4f20_2400 | (u32::from(32 - count) << 16) // srshr.4s v0, v0, #count
            };
            let words = [
                0x3dc0_0000 | (u32::from(r[0]) << 5), // ldr q0, [r0]
                op,
                0x3d80_0000 | (u32::from(r[1]) << 5), // str q0, [r1]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                Vec::new(),
                &["q0"],
                MemEff::PackedUnary16To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedUdotU8x16ToU32x4 => {
            check_alt(physical, alternative, Fam::PackedUdotU8x16ToU32x4)?;
            let r = resolve_exact_gprs::<3>(physical, operands)?;
            let words = [
                0x3dc0_0000 | (u32::from(r[0]) << 5), // ldr q0, [r0]
                0x3dc0_0001 | (u32::from(r[1]) << 5), // ldr q1, [r1]
                0x4f00_0402,                          // movi.4s v2, #0
                0x6e81_9402,                          // udot.4s v2, v0, v1
                0x3d80_0002 | (u32::from(r[2]) << 5), // str q2, [r2]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                Vec::new(),
                &["q0", "q1", "q2"],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedUsdotAddU8I8x16ToI32x4 => {
            check_alt(physical, alternative, Fam::PackedUsdotAddU8I8x16ToI32x4)?;
            let [a, b, acc, dst] = resolve_exact_gprs::<4>(physical, operands)?;
            let mut words = enc::WordBuf::<14>::new();
            words.push(0x3dc0_0000 | (u32::from(a) << 5));
            words.push(0x3dc0_0001 | (u32::from(b) << 5));
            words.push(0x3dc0_0002 | (u32::from(acc) << 5));
            for word in mixed_dot_words(0, 1, 2, 2, [3, 4, 5]) {
                words.push(word);
            }
            words.push(0x3d80_0002 | (u32::from(dst) << 5));
            Ok(make_encoded_bytes(
                words.into_bytes(),
                operands,
                vec![0, 1, 2, 3],
                Vec::new(),
                &["q0", "q1", "q2", "q3", "q4", "q5"],
                MemEff::PackedTernary16BytesV1 {
                    a_pointer_operand: 0,
                    b_pointer_operand: 1,
                    c_pointer_operand: 2,
                    destination_pointer_operand: 3,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedUdotAddU8x16ToU32x4 | Kind::PackedSdotAddI8x16ToI32x4 => {
            let signed = kind == Kind::PackedSdotAddI8x16ToI32x4;
            let fam = if signed {
                Fam::PackedSdotAddI8x16ToI32x4
            } else {
                Fam::PackedUdotAddU8x16ToU32x4
            };
            if physical.identity() != crate::canonical_aarch64_physical_register_model_identity()
                || alternative.family != fam
                || alternative.variant > 1
            {
                return Err(Error::EncodedFormMismatch);
            }
            let r = resolve_exact_gprs::<4>(physical, operands)?;
            let mem = MemEff::PackedTernary16BytesV1 {
                a_pointer_operand: 0,
                b_pointer_operand: 1,
                c_pointer_operand: 2,
                destination_pointer_operand: 3,
            };
            if alternative.variant == 0 {
                // DotProd hardware path (`macos_arm64`): udot.4s / sdot.4s
                let dot_op = if signed {
                    0x4e80_9400_u32
                } else {
                    0x6e80_9400_u32
                };
                let words = [
                    0x3dc0_0000 | (u32::from(r[0]) << 5), // ldr q0, [a]
                    0x3dc0_0001 | (u32::from(r[1]) << 5), // ldr q1, [b]
                    0x3dc0_0002 | (u32::from(r[2]) << 5), // ldr q2, [acc]
                    neon_rrr(dot_op, 2, 0, 1),            // udot/sdot.4s v2, v0, v1
                    0x3d80_0002 | (u32::from(r[3]) << 5), // str q2, [dst]
                ];
                Ok(make_encoded(
                    &words,
                    operands,
                    vec![0, 1, 2, 3],
                    Vec::new(),
                    &["q0", "q1", "q2"],
                    mem,
                    Trap::MayArchitecturalFaultV1,
                ))
            } else {
                // Baseline ARMv8.0-A NEON fallback (`linux_arm64`/`windows_arm64`):
                // {u,s}mull.8h + {u,s}mull2.8h + 2x {u,s}addlp.4s + addp.4s + add.4s
                let (mull_lo, mull_hi, addlp) = if signed {
                    (0x0e20_c000_u32, 0x4e20_c000_u32, 0x4e60_2800_u32)
                } else {
                    (0x2e20_c000_u32, 0x6e20_c000_u32, 0x6e60_2800_u32)
                };
                let words = [
                    0x3dc0_0000 | (u32::from(r[0]) << 5), // ldr q0, [a]
                    0x3dc0_0001 | (u32::from(r[1]) << 5), // ldr q1, [b]
                    0x3dc0_0002 | (u32::from(r[2]) << 5), // ldr q2, [acc]
                    neon_rrr(mull_lo, 3, 0, 1),           // {u,s}mull.8h  v3, v0, v1
                    neon_rrr(mull_hi, 4, 0, 1),           // {u,s}mull2.8h v4, v0, v1
                    neon_rr(addlp, 3, 3),                 // {u,s}addlp.4s v3, v3
                    neon_rr(addlp, 4, 4),                 // {u,s}addlp.4s v4, v4
                    neon_rrr(0x4ea0_bc00, 3, 3, 4),       // addp.4s       v3, v3, v4
                    neon_rrr(0x4ea0_8400, 2, 2, 3),       // add.4s        v2, v2, v3
                    0x3d80_0002 | (u32::from(r[3]) << 5), // str q2, [dst]
                ];
                Ok(make_encoded(
                    &words,
                    operands,
                    vec![0, 1, 2, 3],
                    Vec::new(),
                    &["q0", "q1", "q2", "q3", "q4"],
                    mem,
                    Trap::MayArchitecturalFaultV1,
                ))
            }
        }
        Kind::PackedClmulStepU64x2 => {
            check_alt(physical, alternative, Fam::PackedClmulStepU64x2)?;
            let r = resolve_exact_gprs::<3>(physical, operands)?;
            let words = [
                0x3dc0_0000 | (u32::from(r[0]) << 5), // ldr q0, [r0]
                0x3dc0_0001 | (u32::from(r[1]) << 5), // ldr q1, [r1]
                0x0ee1_e002,                          // pmull.1q v2, v0, v1
                0x4ee1_e000,                          // pmull2.1q v0, v0, v1
                0x6e22_1c00,                          // eor.16b v0, v0, v2
                0x3d80_0000 | (u32::from(r[2]) << 5), // str q0, [r2]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                Vec::new(),
                &["q0", "q1", "q2"],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedShuffleI16x8 { lanes } => {
            let pattern = Fast::from_lanes(lanes).ok_or(Error::EncodedFormMismatch)?;
            check_alt(physical, alternative, Fam::PackedShuffleI16x8)?;
            let r = resolve_exact_gprs::<3>(physical, operands)?;
            let mut words = enc::WordBuf::<8>::new();
            words.push(0x3dc0_0000 | (u32::from(r[0]) << 5)); // ldr q0, [r0]
            words.push(0x3dc0_0001 | (u32::from(r[1]) << 5)); // ldr q1, [r1]
            append_fast_shuffle(&mut words, pattern, 0, 0, 1);
            words.push(0x3d80_0000 | (u32::from(r[2]) << 5)); // str q0, [r2]
            Ok(make_encoded_bytes(
                words.into_bytes(),
                operands,
                vec![0, 1, 2],
                Vec::new(),
                &["q0", "q1"],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedShuffleGeneralI16x8 { lanes } => {
            if lanes.iter().any(|&lane| lane >= 16) {
                return Err(Error::EncodedFormMismatch);
            }
            check_alt(physical, alternative, Fam::PackedShuffleGeneralI16x8)?;
            let r = resolve_exact_gprs::<4>(physical, operands)?;
            if r[..3].contains(&r[3]) {
                return Err(Error::EncodedFormMismatch);
            }
            let mut words = enc::WordBuf::<12>::new();
            words.push(0x3dc0_0000 | (u32::from(r[0]) << 5)); // ldr q0, [r0]
            words.push(0x3dc0_0001 | (u32::from(r[1]) << 5)); // ldr q1, [r1]
            for (dst_lane, &src_lane) in lanes.iter().enumerate() {
                let src_vec = u32::from(src_lane >= 8);
                let src_idx = u32::from(src_lane & 7);
                let dst_idx = dst_lane as u32;
                // ins v2.h[dst_idx], v(src_vec).h[src_idx]
                words.push(0x6e02_0402 | (dst_idx << 18) | (src_idx << 12) | (src_vec << 5));
            }
            words.push(0x3d80_0002 | (u32::from(r[2]) << 5)); // str q2, [r2]
            Ok(make_encoded_bytes(
                words.into_bytes(),
                operands,
                vec![0, 1, 2],
                vec![3],
                &["q0", "q1", "q2"],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedAbsI16x8
        | Kind::PackedAbsI8x16
        | Kind::PackedAbsI32x4
        | Kind::PackedSqrtF32x4
        | Kind::PackedNegF32x4
        | Kind::PackedSqrtF64x2
        | Kind::PackedConvertI32x4ToF32x4
        | Kind::PackedConvertF32x4ToI32x4Saturating
        | Kind::PackedShiftRightArithmeticI16x8 { .. }
        | Kind::PackedWidenU8x8ToI16x8
        | Kind::PackedNarrowI16x8ToU8x8Saturating
        | Kind::PackedLoadI16x4ZeroExtend
        | Kind::PackedWidenU8x4ToI16x8
        | Kind::PackedNarrowI16x8ToU8x4Saturating
        | Kind::PackedShiftRightArithmeticI32x4 { .. }
        | Kind::PackedShiftLeftU32x4 { .. }
        | Kind::PackedShiftRightLogicalU32x4 { .. }
        | Kind::PackedShiftLeftI16x8 { .. }
        | Kind::PackedShiftRightLogicalI16x8 { .. }
        | Kind::PackedShiftLeftU64x2 { .. }
        | Kind::PackedShiftRightLogicalU64x2 { .. }
        | Kind::PackedWidenI16x4ToI32x4
        | Kind::PackedNarrowI32x4ToI16x4Saturating => {
            let (family, memory) = match kind {
                Kind::PackedAbsI16x8 => (
                    Fam::PackedAbsI16x8,
                    MemEff::PackedUnary16To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedAbsI8x16 => (
                    Fam::PackedAbsI8x16,
                    MemEff::PackedUnary16To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedAbsI32x4 => (
                    Fam::PackedAbsI32x4,
                    MemEff::PackedUnary16To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedSqrtF32x4 => (
                    Fam::PackedSqrtF32x4,
                    MemEff::PackedUnary16To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedNegF32x4 => (
                    Fam::PackedNegF32x4,
                    MemEff::PackedUnary16To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedSqrtF64x2 => (
                    Fam::PackedSqrtF64x2,
                    MemEff::PackedUnary16To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedConvertI32x4ToF32x4 => (
                    Fam::PackedConvertI32x4ToF32x4,
                    MemEff::PackedUnary16To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedConvertF32x4ToI32x4Saturating => (
                    Fam::PackedConvertF32x4ToI32x4Saturating,
                    MemEff::PackedUnary16To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedShiftRightArithmeticI16x8 { .. } => (
                    Fam::PackedShiftRightArithmeticI16x8,
                    MemEff::PackedUnary16To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedShiftRightArithmeticI32x4 { .. } => (
                    Fam::PackedShiftRightArithmeticI32x4,
                    MemEff::PackedUnary16To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedShiftLeftU32x4 { .. } => (
                    Fam::PackedShiftLeftU32x4,
                    MemEff::PackedUnary16To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedShiftRightLogicalU32x4 { .. } => (
                    Fam::PackedShiftRightLogicalU32x4,
                    MemEff::PackedUnary16To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedShiftLeftI16x8 { .. } => (
                    Fam::PackedShiftLeftI16x8,
                    MemEff::PackedUnary16To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedShiftRightLogicalI16x8 { .. } => (
                    Fam::PackedShiftRightLogicalI16x8,
                    MemEff::PackedUnary16To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedShiftLeftU64x2 { .. } => (
                    Fam::PackedShiftLeftU64x2,
                    MemEff::PackedUnary16To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedShiftRightLogicalU64x2 { .. } => (
                    Fam::PackedShiftRightLogicalU64x2,
                    MemEff::PackedUnary16To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedWidenI16x4ToI32x4 => (
                    Fam::PackedWidenI16x4ToI32x4,
                    MemEff::PackedUnary8To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedNarrowI32x4ToI16x4Saturating => (
                    Fam::PackedNarrowI32x4ToI16x4Saturating,
                    MemEff::PackedUnary16To8BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedWidenU8x8ToI16x8 => (
                    Fam::PackedWidenU8x8ToI16x8,
                    MemEff::PackedUnary8To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedLoadI16x4ZeroExtend => (
                    Fam::PackedLoadI16x4ZeroExtend,
                    MemEff::PackedUnary8To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedNarrowI16x8ToU8x8Saturating => (
                    Fam::PackedNarrowI16x8ToU8x8Saturating,
                    MemEff::PackedUnary16To8BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedWidenU8x4ToI16x8 => (
                    Fam::PackedWidenU8x4ToI16x8,
                    MemEff::PackedUnary4To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedNarrowI16x8ToU8x4Saturating => (
                    Fam::PackedNarrowI16x8ToU8x4Saturating,
                    MemEff::PackedUnary16To4BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                _ => unreachable!(),
            };
            check_alt(physical, alternative, family)?;
            let r = resolve_exact_gprs::<2>(physical, operands)?;
            let mut words = enc::WordBuf::<4>::new();
            match kind {
                Kind::PackedAbsI16x8 => words.extend_slice(&[
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x4e60_b800,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedAbsI8x16 => words.extend_slice(&[
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x4e20_b800,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedAbsI32x4 => words.extend_slice(&[
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x4ea0_b800,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedSqrtF32x4 => words.extend_slice(&[
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x6ea1_f800,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedNegF32x4 => words.extend_slice(&[
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x6ea0_f800, // fneg v0.4s, v0.4s
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedSqrtF64x2 => words.extend_slice(&[
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x6ee1_f800,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedConvertI32x4ToF32x4 => words.extend_slice(&[
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    // scvtf v0.4s, v0.4s
                    0x4e21_d800,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedConvertF32x4ToI32x4Saturating => words.extend_slice(&[
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    // fcvtzs v0.4s, v0.4s
                    0x4ea1_b800,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedShiftRightArithmeticI16x8 { count } => {
                    if count >= 16 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    let shift_op = if count == 0 {
                        0xd503_201f_u32
                    } else {
                        0x4f10_0400 | (u32::from(16 - count) << 16)
                    };
                    words.extend_slice(&[
                        0x3dc0_0000 | (u32::from(r[0]) << 5),
                        shift_op,
                        0x3d80_0000 | (u32::from(r[1]) << 5),
                    ]);
                }
                Kind::PackedShiftRightArithmeticI32x4 { count } => {
                    if count >= 32 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    let shift_op = if count == 0 {
                        0xd503_201f_u32
                    } else {
                        0x4f20_0400 | (u32::from(32 - count) << 16)
                    };
                    words.extend_slice(&[
                        0x3dc0_0000 | (u32::from(r[0]) << 5),
                        shift_op,
                        0x3d80_0000 | (u32::from(r[1]) << 5),
                    ]);
                }
                Kind::PackedShiftLeftU32x4 { count } => {
                    if count >= 32 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    let shift_op = if count == 0 {
                        0xd503_201f_u32
                    } else {
                        // shl v0.4s, v0.4s, #count
                        0x4f20_5400 | (u32::from(count) << 16)
                    };
                    words.extend_slice(&[
                        0x3dc0_0000 | (u32::from(r[0]) << 5),
                        shift_op,
                        0x3d80_0000 | (u32::from(r[1]) << 5),
                    ]);
                }
                Kind::PackedShiftLeftI16x8 { count } => {
                    if count >= 16 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    let shift_op = if count == 0 {
                        0xd503_201f_u32
                    } else {
                        // shl v0.8h, v0.8h, #count
                        0x4f10_5400 | (u32::from(count) << 16)
                    };
                    words.extend_slice(&[
                        0x3dc0_0000 | (u32::from(r[0]) << 5),
                        shift_op,
                        0x3d80_0000 | (u32::from(r[1]) << 5),
                    ]);
                }
                Kind::PackedShiftRightLogicalI16x8 { count } => {
                    if count >= 16 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    let shift_op = if count == 0 {
                        0xd503_201f_u32
                    } else {
                        // ushr v0.8h, v0.8h, #count
                        0x6f10_0400 | (u32::from(16 - count) << 16)
                    };
                    words.extend_slice(&[
                        0x3dc0_0000 | (u32::from(r[0]) << 5),
                        shift_op,
                        0x3d80_0000 | (u32::from(r[1]) << 5),
                    ]);
                }
                Kind::PackedShiftLeftU64x2 { count } => {
                    if count >= 64 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    let shift_op = if count == 0 {
                        0xd503_201f_u32
                    } else {
                        // shl v0.2d, v0.2d, #count
                        0x4f40_5400 | (u32::from(count) << 16)
                    };
                    words.extend_slice(&[
                        0x3dc0_0000 | (u32::from(r[0]) << 5),
                        shift_op,
                        0x3d80_0000 | (u32::from(r[1]) << 5),
                    ]);
                }
                Kind::PackedShiftRightLogicalU64x2 { count } => {
                    if count >= 64 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    let shift_op = if count == 0 {
                        0xd503_201f_u32
                    } else {
                        // ushr v0.2d, v0.2d, #count
                        0x6f40_0400 | (u32::from(64 - count) << 16)
                    };
                    words.extend_slice(&[
                        0x3dc0_0000 | (u32::from(r[0]) << 5),
                        shift_op,
                        0x3d80_0000 | (u32::from(r[1]) << 5),
                    ]);
                }
                Kind::PackedShiftRightLogicalU32x4 { count } => {
                    if count >= 32 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    let shift_op = if count == 0 {
                        0xd503_201f_u32
                    } else {
                        // ushr v0.4s, v0.4s, #count
                        0x6f20_0400 | (u32::from(32 - count) << 16)
                    };
                    words.extend_slice(&[
                        0x3dc0_0000 | (u32::from(r[0]) << 5),
                        shift_op,
                        0x3d80_0000 | (u32::from(r[1]) << 5),
                    ]);
                }
                Kind::PackedWidenI16x4ToI32x4 => words.extend_slice(&[
                    0xfd40_0000 | (u32::from(r[0]) << 5),
                    0x0f10_a400,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedNarrowI32x4ToI16x4Saturating => words.extend_slice(&[
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x0e61_4800,
                    0xfd00_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedWidenU8x8ToI16x8 => words.extend_slice(&[
                    0xfd40_0000 | (u32::from(r[0]) << 5),
                    0x2f08_a400,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedNarrowI16x8ToU8x8Saturating => words.extend_slice(&[
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x2e21_2800,
                    0xfd00_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedLoadI16x4ZeroExtend => words.extend_slice(&[
                    0xfd40_0000 | (u32::from(r[0]) << 5),
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedWidenU8x4ToI16x8 => words.extend_slice(&[
                    0xbd40_0000 | (u32::from(r[0]) << 5),
                    0x2f08_a400,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedNarrowI16x8ToU8x4Saturating => words.extend_slice(&[
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x2e21_2800,
                    0xbd00_0000 | (u32::from(r[1]) << 5),
                ]),
                _ => unreachable!(),
            }
            Ok(make_encoded_bytes(
                words.into_bytes(),
                operands,
                vec![0, 1],
                Vec::new(),
                &["q0"],
                memory,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedShiftLeftBytesU8x16 { count } | Kind::PackedShiftRightBytesU8x16 { count } => {
            if count >= 16 {
                return Err(Error::EncodedFormMismatch);
            }
            let (family, is_left) = match kind {
                Kind::PackedShiftLeftBytesU8x16 { .. } => (Fam::PackedShiftLeftBytesU8x16, true),
                _ => (Fam::PackedShiftRightBytesU8x16, false),
            };
            check_alt(physical, alternative, family)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let r = [
                resolve_gpr(physical, src_id)?,
                resolve_gpr(physical, dst_id)?,
            ];
            let (vn, vm, imm4) = if is_left && count > 0 {
                (1u32, 0u32, u32::from(16 - count))
            } else {
                (0u32, 1u32, u32::from(count))
            };
            let words = [
                0x3dc0_0000 | (u32::from(r[0]) << 5), // ldr q0, [x(r0)]
                0x6f00_e401,                          // movi v1.2d, #0
                0x6e00_0000 | (vm << 16) | (imm4 << 11) | (vn << 5), // ext v0.16b, vn, vm, #imm4
                0x3d80_0000 | (u32::from(r[1]) << 5), // str q0, [x(r1)]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                Vec::new(),
                &["q0", "q1"],
                MemEff::PackedUnary16To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedShuffleU32x4 { control } => {
            check_alt(physical, alternative, Fam::PackedShuffleU32x4)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let r = [
                resolve_gpr(physical, src_id)?,
                resolve_gpr(physical, dst_id)?,
            ];
            let mut words = enc::WordBuf::<8>::new();
            words.push(0x3dc0_0000 | (u32::from(r[0]) << 5)); // ldr q0, [x(r0)]
            append_shuffle_u32x4(&mut words, 1, 0, control);
            words.push(0x3d80_0001 | (u32::from(r[1]) << 5)); // str q1, [x(r1)]
            Ok(make_encoded_bytes(
                words.into_bytes(),
                operands,
                vec![0, 1],
                Vec::new(),
                &["q0", "q1"],
                MemEff::PackedUnary16To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        _ => register_ops::encode(physical, kind, alternative, operands),
    }
}

fn append_shuffle_u32x4<const N: usize>(words: &mut enc::WordBuf<N>, d: u8, s: u8, control: u8) {
    let lanes = [
        control & 3,
        (control >> 2) & 3,
        (control >> 4) & 3,
        (control >> 6) & 3,
    ];
    let d32 = u32::from(d);
    let s32 = u32::from(s);
    if lanes[0] == lanes[1] && lanes[1] == lanes[2] && lanes[2] == lanes[3] {
        // dup vd.4s, vs.s[lane]
        words.push(0x4e04_0400 | (u32::from(lanes[0]) << 19) | (s32 << 5) | d32);
    } else if control == 0x44 {
        // dup vd.2d, vs.d[0]
        words.push(0x4e08_0400 | (s32 << 5) | d32);
    } else if control == 0xee {
        // dup vd.2d, vs.d[1]
        words.push(0x4e18_0400 | (s32 << 5) | d32);
    } else if control == 0xe4 {
        // mov vd.16b, vs.16b
        words.push(neon_rrr(0x4ea0_1c00, d, s, s));
    } else if control == 0xb1 {
        // rev64 vd.4s, vs.4s
        words.push(0x4ea0_0800 | (s32 << 5) | d32);
    } else if control == 0x4e {
        // ext vd.16b, vs.16b, vs.16b, #8
        words.push(0x6e00_4000 | (s32 << 16) | (s32 << 5) | d32);
    } else if control == 0x1b {
        // rev64 vd.4s, vs.4s; ext vd.16b, vd.16b, vd.16b, #8
        words.push(0x4ea0_0800 | (s32 << 5) | d32);
        words.push(0x6e00_4000 | (d32 << 16) | (d32 << 5) | d32);
    } else {
        for (dst_idx, &src_idx) in lanes.iter().enumerate() {
            // ins vd.s[dst_idx], vs.s[src_idx]
            words.push(
                0x6e04_0400
                    | ((dst_idx as u32) << 19)
                    | (u32::from(src_idx) << 13)
                    | (s32 << 5)
                    | d32,
            );
        }
    }
}
