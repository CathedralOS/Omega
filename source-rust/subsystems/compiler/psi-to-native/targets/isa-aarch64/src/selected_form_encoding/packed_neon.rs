use super::selected_forms::resolve_registers;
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
            | Kind::PackedNarrowPairI16x8ToU8x16Saturating
            | Kind::PackedWidenDupU8x4ToI16x8
            | Kind::PackedRoundingShiftRightArithmeticI32x4 { .. }
            | Kind::PackedWidenLowI16x8ToI32x4
            | Kind::PackedWidenHighI16x8ToI32x4
            | Kind::PackedCmpEqU8x16
            | Kind::PackedCmpGtI8x16
            | Kind::PackedBitAndU8x16
            | Kind::PackedMovemaskU8x16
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
            | Kind::PackedCmpEqU64x2
            | Kind::PackedCmpGtI64x2
            | Kind::PackedLoad128 { .. }
            | Kind::PackedStore128 { .. }
            | Kind::PackedLoad64ZeroExtend { .. }
            | Kind::PackedStore64 { .. }
            | Kind::PackedLoad32ZeroExtend { .. }
            | Kind::PackedStore32 { .. }
            | Kind::PackedMaterializeZero
            | Kind::PackedFromGpr64ZeroExtend
            | Kind::PackedToGpr64
            | Kind::PackedHighToGpr64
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
            | Kind::PackedMinI16x8Reg
            | Kind::PackedCmpGtI16x8Reg
            | Kind::PackedBitAndI16x8Reg
            | Kind::PackedBitAndNotI16x8Reg
            | Kind::PackedAbsI16x8Reg
            | Kind::PackedAbsI8x16Reg
            | Kind::PackedAbsI32x4Reg
            | Kind::PackedSqrtF32x4Reg
            | Kind::PackedSqrtF64x2Reg
            | Kind::PackedConvertI32x4ToF32x4Reg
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
            | Kind::PackedTableLookup2U8x16Reg
            | Kind::PackedAbsDiffI16x8Reg
            | Kind::PackedBitSelectI16x8Reg
            | Kind::PackedMulI16x8Reg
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
            | Kind::PackedCmpEqU64x2Reg
            | Kind::PackedCmpGtI64x2Reg
            | Kind::PackedMulAddI32x4Reg
            | Kind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
            | Kind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { .. }
            | Kind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | Kind::PackedCopy128Reg
            | Kind::PackedConcatU8x8Reg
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
    Ok(resolve_registers(physical, &[id])?[0])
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

fn clobber_units(names: &[&str]) -> Vec<register_model::RegisterUnitId> {
    let physical = aarch64_physical_register_model_ref();
    let mut out = Vec::new();
    for name in names {
        out.extend(physical.view_named(name).unwrap().units.iter().copied());
    }
    out.sort_unstable();
    out.dedup();
    out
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
    let register_reads = read_idx.iter().map(|&i| operands[usize::from(i)]).collect();
    let register_writes = write_idx
        .iter()
        .map(|&i| operands[usize::from(i)])
        .collect();
    Encoded {
        bytes: enc::to_bytes(words),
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

fn neon_rrr(base: u32, vd: u8, vn: u8, vm: u8) -> u32 {
    base | (u32::from(vm) << 16) | (u32::from(vn) << 5) | u32::from(vd)
}

fn neon_rr(base: u32, vd: u8, vn: u8) -> u32 {
    base | (u32::from(vn) << 5) | u32::from(vd)
}

fn append_fast_shuffle(words: &mut Vec<u32>, pattern: Fast, vd: u8, lhs: u8, rhs: u8) {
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
            let r: [u8; 3] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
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
            let r: [u8; 3] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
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
        Kind::PackedTableLookup2U8x16 => {
            check_alt(physical, alternative, Fam::PackedTableLookup2U8x16)?;
            let r: [u8; 4] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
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
            let r: [u8; 4] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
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
        Kind::PackedPackI32x4PairToI16x8Saturating => {
            check_alt(
                physical,
                alternative,
                Fam::PackedPackI32x4PairToI16x8Saturating,
            )?;
            let r: [u8; 3] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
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
            let r: [u8; 3] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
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
            let r: [u8; 2] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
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
            let r: [u8; 2] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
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
            let r: [u8; 3] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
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
            let r: [u8; 2] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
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
            let r: [u8; 2] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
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
            let r: [u8; 3] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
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
        Kind::PackedClmulStepU64x2 => {
            check_alt(physical, alternative, Fam::PackedClmulStepU64x2)?;
            let r: [u8; 3] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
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
            let r: [u8; 3] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let mut words = Vec::with_capacity(5);
            words.push(0x3dc0_0000 | (u32::from(r[0]) << 5)); // ldr q0, [r0]
            words.push(0x3dc0_0001 | (u32::from(r[1]) << 5)); // ldr q1, [r1]
            append_fast_shuffle(&mut words, pattern, 0, 0, 1);
            words.push(0x3d80_0000 | (u32::from(r[2]) << 5)); // str q0, [r2]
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
        Kind::PackedShuffleGeneralI16x8 { lanes } => {
            if lanes.iter().any(|&lane| lane >= 16) {
                return Err(Error::EncodedFormMismatch);
            }
            check_alt(physical, alternative, Fam::PackedShuffleGeneralI16x8)?;
            let r: [u8; 4] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            if r[..3].contains(&r[3]) {
                return Err(Error::EncodedFormMismatch);
            }
            let mut words = Vec::with_capacity(11);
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
            Ok(make_encoded(
                &words,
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
            let r: [u8; 2] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let mut words = Vec::with_capacity(3);
            match kind {
                Kind::PackedAbsI16x8 => words.extend([
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x4e60_b800,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedAbsI8x16 => words.extend([
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x4e20_b800,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedAbsI32x4 => words.extend([
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x4ea0_b800,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedSqrtF32x4 => words.extend([
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x6ea1_f800,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedSqrtF64x2 => words.extend([
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x6ee1_f800,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedConvertI32x4ToF32x4 => words.extend([
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    // scvtf v0.4s, v0.4s
                    0x4e21_d800,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedConvertF32x4ToI32x4Saturating => words.extend([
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
                    words.extend([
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
                    words.extend([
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
                    words.extend([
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
                    words.extend([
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
                    words.extend([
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
                    words.extend([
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
                    words.extend([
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
                    words.extend([
                        0x3dc0_0000 | (u32::from(r[0]) << 5),
                        shift_op,
                        0x3d80_0000 | (u32::from(r[1]) << 5),
                    ]);
                }
                Kind::PackedWidenI16x4ToI32x4 => words.extend([
                    0xfd40_0000 | (u32::from(r[0]) << 5),
                    0x0f10_a400,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedNarrowI32x4ToI16x4Saturating => words.extend([
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x0e61_4800,
                    0xfd00_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedWidenU8x8ToI16x8 => words.extend([
                    0xfd40_0000 | (u32::from(r[0]) << 5),
                    0x2f08_a400,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedNarrowI16x8ToU8x8Saturating => words.extend([
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x2e21_2800,
                    0xfd00_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedLoadI16x4ZeroExtend => words.extend([
                    0xfd40_0000 | (u32::from(r[0]) << 5),
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedWidenU8x4ToI16x8 => words.extend([
                    0xbd40_0000 | (u32::from(r[0]) << 5),
                    0x2f08_a400,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedNarrowI16x8ToU8x4Saturating => words.extend([
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x2e21_2800,
                    0xbd00_0000 | (u32::from(r[1]) << 5),
                ]),
                _ => unreachable!(),
            }
            Ok(make_encoded(
                &words,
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
            let mut words = Vec::with_capacity(6);
            words.push(0x3dc0_0000 | (u32::from(r[0]) << 5)); // ldr q0, [x(r0)]
            append_shuffle_u32x4(&mut words, 1, 0, control);
            words.push(0x3d80_0001 | (u32::from(r[1]) << 5)); // str q1, [x(r1)]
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
        Kind::PackedLoad128 { byte_offset }
        | Kind::PackedLoad64ZeroExtend { byte_offset }
        | Kind::PackedLoad32ZeroExtend { byte_offset }
        | Kind::PackedStore128 { byte_offset }
        | Kind::PackedStore64 { byte_offset }
        | Kind::PackedStore32 { byte_offset } => {
            let (family, byte_count, is_load) = match kind {
                Kind::PackedLoad128 { .. } => (Fam::PackedLoad128, 16_u16, true),
                Kind::PackedLoad64ZeroExtend { .. } => (Fam::PackedLoad64ZeroExtend, 8_u16, true),
                Kind::PackedLoad32ZeroExtend { .. } => (Fam::PackedLoad32ZeroExtend, 4_u16, true),
                Kind::PackedStore128 { .. } => (Fam::PackedStore128, 16_u16, false),
                Kind::PackedStore64 { .. } => (Fam::PackedStore64, 8_u16, false),
                _ => (Fam::PackedStore32, 4_u16, false),
            };
            check_alt(physical, alternative, family)?;
            let &[base_id, vec_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let base = resolve_gpr(physical, base_id)?;
            let vec = resolve_vec(physical, vec_id)?;
            let word = encode_vector_mem_word(is_load, byte_count, base, vec, byte_offset)?;
            let (reads, writes, mem) = if is_load {
                (
                    vec![0],
                    vec![1],
                    MemEff::PackedVectorLoadBytesV1 {
                        pointer_operand: 0,
                        byte_count,
                    },
                )
            } else {
                (
                    vec![0, 1],
                    Vec::new(),
                    MemEff::PackedVectorStoreBytesV1 {
                        pointer_operand: 0,
                        byte_count,
                    },
                )
            };
            Ok(make_encoded(
                &[word],
                operands,
                reads,
                writes,
                &[],
                mem,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedMaterializeZero => {
            check_alt(physical, alternative, Fam::PackedMaterializeZero)?;
            let &[dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let d = resolve_vec(physical, dst_id)?;
            // movi v(d).2d, #0
            Ok(make_encoded(
                &[0x6f00_e400 | u32::from(d)],
                operands,
                Vec::new(),
                vec![0],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedFromGpr64ZeroExtend => {
            check_alt(physical, alternative, Fam::PackedFromGpr64ZeroExtend)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let s = resolve_gpr(physical, src_id)?;
            let d = resolve_vec(physical, dst_id)?;
            // fmov d(d), x(s) — writes low 64 bits and zeroes upper 64 bits
            Ok(make_encoded(
                &[neon_rr(0x9e67_0000, d, s)],
                operands,
                vec![0],
                vec![1],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedToGpr64 => {
            check_alt(physical, alternative, Fam::PackedToGpr64)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let s = resolve_vec(physical, src_id)?;
            let d = resolve_gpr(physical, dst_id)?;
            // fmov x(d), d(s) — copies low 64 bits from NEON register to GPR
            Ok(make_encoded(
                &[enc::fmov_to_g(true, d, s)],
                operands,
                vec![0],
                vec![1],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedHighToGpr64 => {
            check_alt(physical, alternative, Fam::PackedHighToGpr64)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let s = resolve_vec(physical, src_id)?;
            let d = resolve_gpr(physical, dst_id)?;
            // umov x(d), v(s).d[1] — copies high 64 bits from NEON register to GPR
            Ok(make_encoded(
                &[0x4e18_3c00 | ((s as u32) << 5) | (d as u32)],
                operands,
                vec![0],
                vec![1],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::Float64ToVector128 => {
            check_alt(physical, alternative, Fam::Float64ToVector128)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let s = resolve_float64(physical, src_id)?;
            let d = resolve_vec(physical, dst_id)?;
            // `dN` is the low 64 bits of `qN`; same register number elides to 0 bytes,
            // otherwise `fmov d(d), d(s)` copies within the FP register bank.
            let words: Vec<u32> = if d == s {
                Vec::new()
            } else {
                vec![0x1e60_4000 | ((s as u32) << 5) | (d as u32)]
            };
            Ok(make_encoded(
                &words,
                operands,
                vec![0],
                vec![1],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::Vector128ToFloat64 => {
            check_alt(physical, alternative, Fam::Vector128ToFloat64)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let s = resolve_vec(physical, src_id)?;
            let d = resolve_float64(physical, dst_id)?;
            let words: Vec<u32> = if d == s {
                Vec::new()
            } else {
                vec![0x1e60_4000 | ((s as u32) << 5) | (d as u32)]
            };
            Ok(make_encoded(
                &words,
                operands,
                vec![0],
                vec![1],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::CopyFloat64 => {
            check_alt(physical, alternative, Fam::CopyFloat64)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let s = resolve_float64(physical, src_id)?;
            let d = resolve_float64(physical, dst_id)?;
            let words: Vec<u32> = if d == s {
                Vec::new()
            } else {
                vec![0x1e60_4000 | ((s as u32) << 5) | (d as u32)]
            };
            Ok(make_encoded(
                &words,
                operands,
                vec![0],
                vec![1],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::MaterializeScalarFloatImmediate { format, bits } => {
            check_alt(physical, alternative, Fam::MaterializeScalarFloatImmediate)?;
            let &[dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let d = resolve_float64(physical, dst_id)?;
            let immediate =
                selected_instructions::instructions::aarch64_scalar_float_immediate_encoding(
                    format, bits,
                )
                .ok_or(Error::EncodedFormMismatch)?;
            let word = match immediate {
                selected_instructions::instructions::Aarch64ScalarFloatImmediate::Zero => {
                    // `movi d(d), #0` zeros both the low 64-bit scalar lane and upper 64 bits.
                    0x2f00_e400 | u32::from(d)
                }
                selected_instructions::instructions::Aarch64ScalarFloatImmediate::FmovImm8(
                    imm8,
                ) => {
                    let base = match format {
                        semantic_vocabulary::IeeeFloatFormat::Binary64 => 0x1e60_1000_u32,
                        semantic_vocabulary::IeeeFloatFormat::Binary32 => 0x1e20_1000_u32,
                    };
                    base | (u32::from(imm8) << 13) | u32::from(d)
                }
            };
            Ok(make_encoded(
                &[word],
                operands,
                vec![],
                vec![0],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedFromGpr64Pair => {
            check_alt(physical, alternative, Fam::PackedFromGpr64Pair)?;
            let &[lo_id, hi_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let lo = resolve_gpr(physical, lo_id)?;
            let hi = resolve_gpr(physical, hi_id)?;
            let d = resolve_vec(physical, dst_id)?;
            // fmov d(d), x(lo); ins v(d).d[1], x(hi)
            Ok(make_encoded(
                &[neon_rr(0x9e67_0000, d, lo), neon_rr(0x4e18_1c00, d, hi)],
                operands,
                vec![0, 1],
                vec![2],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedAddI16x8Reg
        | Kind::PackedSubI16x8Reg
        | Kind::PackedAddU8x16Reg
        | Kind::PackedMinI16x8Reg
        | Kind::PackedCmpGtI16x8Reg
        | Kind::PackedBitAndI16x8Reg
        | Kind::PackedBitAndNotI16x8Reg
        | Kind::PackedAddU32x4Reg
        | Kind::PackedBitXorU64x2Reg
        | Kind::PackedAddF32x4Reg
        | Kind::PackedSubF32x4Reg
        | Kind::PackedMulF32x4Reg
        | Kind::PackedAbsDiffI16x8Reg
        | Kind::PackedMulI16x8Reg
        | Kind::PackedTblU8x16Reg
        | Kind::PackedBitOrU8x16Reg
        | Kind::PackedMulI32x4Reg
        | Kind::PackedSubI32x4Reg
        | Kind::PackedCmpEqU8x16Reg
        | Kind::PackedCmpGtI8x16Reg
        | Kind::PackedBitAndU8x16Reg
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
        | Kind::PackedCmpEqU64x2Reg
        | Kind::PackedCmpGtI64x2Reg
        | Kind::PackedAlignRightBytesU8x16Reg { .. } => {
            let family = match kind {
                Kind::PackedAddI16x8Reg => Fam::PackedAddI16x8Reg,
                Kind::PackedSubI16x8Reg => Fam::PackedSubI16x8Reg,
                Kind::PackedAddU8x16Reg => Fam::PackedAddU8x16Reg,
                Kind::PackedMinI16x8Reg => Fam::PackedMinI16x8Reg,
                Kind::PackedCmpGtI16x8Reg => Fam::PackedCmpGtI16x8Reg,
                Kind::PackedBitAndI16x8Reg => Fam::PackedBitAndI16x8Reg,
                Kind::PackedAddU32x4Reg => Fam::PackedAddU32x4Reg,
                Kind::PackedBitXorU64x2Reg => Fam::PackedBitXorU64x2Reg,
                Kind::PackedAddF32x4Reg => Fam::PackedAddF32x4Reg,
                Kind::PackedSubF32x4Reg => Fam::PackedSubF32x4Reg,
                Kind::PackedMulF32x4Reg => Fam::PackedMulF32x4Reg,
                Kind::PackedAbsDiffI16x8Reg => Fam::PackedAbsDiffI16x8Reg,
                Kind::PackedMulI16x8Reg => Fam::PackedMulI16x8Reg,
                Kind::PackedTblU8x16Reg => Fam::PackedTblU8x16Reg,
                Kind::PackedBitOrU8x16Reg => Fam::PackedBitOrU8x16Reg,
                Kind::PackedCmpEqU8x16Reg => Fam::PackedCmpEqU8x16Reg,
                Kind::PackedCmpGtI8x16Reg => Fam::PackedCmpGtI8x16Reg,
                Kind::PackedBitAndU8x16Reg => Fam::PackedBitAndU8x16Reg,
                Kind::PackedBitAndU32x4Reg => Fam::PackedBitAndU32x4Reg,
                Kind::PackedBitAndNotU32x4Reg => Fam::PackedBitAndNotU32x4Reg,
                Kind::PackedBitXorU32x4Reg => Fam::PackedBitXorU32x4Reg,
                Kind::PackedBitOrU32x4Reg => Fam::PackedBitOrU32x4Reg,
                Kind::PackedMulI32x4Reg => Fam::PackedMulI32x4Reg,
                Kind::PackedSubI32x4Reg => Fam::PackedSubI32x4Reg,
                Kind::PackedSubU8x16Reg => Fam::PackedSubU8x16Reg,
                Kind::PackedMinU8x16Reg => Fam::PackedMinU8x16Reg,
                Kind::PackedMaxU8x16Reg => Fam::PackedMaxU8x16Reg,
                Kind::PackedCmpEqU32x4Reg => Fam::PackedCmpEqU32x4Reg,
                Kind::PackedCmpGtI32x4Reg => Fam::PackedCmpGtI32x4Reg,
                Kind::PackedDivF32x4Reg => Fam::PackedDivF32x4Reg,
                Kind::PackedAddF64x2Reg => Fam::PackedAddF64x2Reg,
                Kind::PackedSubF64x2Reg => Fam::PackedSubF64x2Reg,
                Kind::PackedMulF64x2Reg => Fam::PackedMulF64x2Reg,
                Kind::PackedDivF64x2Reg => Fam::PackedDivF64x2Reg,
                Kind::PackedMinF32x4Reg => Fam::PackedMinF32x4Reg,
                Kind::PackedMaxF32x4Reg => Fam::PackedMaxF32x4Reg,
                Kind::PackedMinF64x2Reg => Fam::PackedMinF64x2Reg,
                Kind::PackedMaxF64x2Reg => Fam::PackedMaxF64x2Reg,
                Kind::PackedCmpEqF32x4Reg => Fam::PackedCmpEqF32x4Reg,
                Kind::PackedCmpLtF32x4Reg => Fam::PackedCmpLtF32x4Reg,
                Kind::PackedCmpLeF32x4Reg => Fam::PackedCmpLeF32x4Reg,
                Kind::PackedCmpEqF64x2Reg => Fam::PackedCmpEqF64x2Reg,
                Kind::PackedCmpLtF64x2Reg => Fam::PackedCmpLtF64x2Reg,
                Kind::PackedCmpLeF64x2Reg => Fam::PackedCmpLeF64x2Reg,
                Kind::PackedMulHighRoundScaleI16x8Reg => Fam::PackedMulHighRoundScaleI16x8Reg,
                Kind::PackedAddU64x2Reg => Fam::PackedAddU64x2Reg,
                Kind::PackedSubU64x2Reg => Fam::PackedSubU64x2Reg,
                Kind::PackedMaxI16x8Reg => Fam::PackedMaxI16x8Reg,
                Kind::PackedCmpEqI16x8Reg => Fam::PackedCmpEqI16x8Reg,
                Kind::PackedSaturatingAddU8x16Reg => Fam::PackedSaturatingAddU8x16Reg,
                Kind::PackedSaturatingSubU8x16Reg => Fam::PackedSaturatingSubU8x16Reg,
                Kind::PackedSaturatingAddI8x16Reg => Fam::PackedSaturatingAddI8x16Reg,
                Kind::PackedSaturatingSubI8x16Reg => Fam::PackedSaturatingSubI8x16Reg,
                Kind::PackedSaturatingAddI16x8Reg => Fam::PackedSaturatingAddI16x8Reg,
                Kind::PackedSaturatingSubI16x8Reg => Fam::PackedSaturatingSubI16x8Reg,
                Kind::PackedSaturatingAddU16x8Reg => Fam::PackedSaturatingAddU16x8Reg,
                Kind::PackedSaturatingSubU16x8Reg => Fam::PackedSaturatingSubU16x8Reg,
                Kind::PackedMinI8x16Reg => Fam::PackedMinI8x16Reg,
                Kind::PackedMaxI8x16Reg => Fam::PackedMaxI8x16Reg,
                Kind::PackedMinU16x8Reg => Fam::PackedMinU16x8Reg,
                Kind::PackedMaxU16x8Reg => Fam::PackedMaxU16x8Reg,
                Kind::PackedMinI32x4Reg => Fam::PackedMinI32x4Reg,
                Kind::PackedMaxI32x4Reg => Fam::PackedMaxI32x4Reg,
                Kind::PackedMinU32x4Reg => Fam::PackedMinU32x4Reg,
                Kind::PackedMaxU32x4Reg => Fam::PackedMaxU32x4Reg,
                Kind::PackedAvgU8x16Reg => Fam::PackedAvgU8x16Reg,
                Kind::PackedAvgU16x8Reg => Fam::PackedAvgU16x8Reg,
                Kind::PackedCmpEqU64x2Reg => Fam::PackedCmpEqU64x2Reg,
                Kind::PackedCmpGtI64x2Reg => Fam::PackedCmpGtI64x2Reg,
                Kind::PackedAlignRightBytesU8x16Reg { .. } => Fam::PackedAlignRightBytesU8x16Reg,
                _ => Fam::PackedBitAndNotI16x8Reg,
            };
            check_alt(physical, alternative, family)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let l = resolve_vec(physical, lhs_id)?;
            let r = resolve_vec(physical, rhs_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let word = match kind {
                Kind::PackedAddU8x16Reg => neon_rrr(0x4e20_8400, d, l, r),
                Kind::PackedAddI16x8Reg => neon_rrr(0x4e60_8400, d, l, r),
                Kind::PackedSubI16x8Reg => neon_rrr(0x6e60_8400, d, l, r),
                Kind::PackedMinI16x8Reg => neon_rrr(0x4e60_6c00, d, l, r),
                Kind::PackedCmpGtI16x8Reg => neon_rrr(0x4e60_3400, d, l, r),
                Kind::PackedBitAndI16x8Reg => neon_rrr(0x4e20_1c00, d, l, r),
                // pandn(lhs, rhs) = (~lhs) & rhs = bic(rhs, lhs)
                Kind::PackedBitAndNotI16x8Reg => neon_rrr(0x4e60_1c00, d, r, l),
                Kind::PackedAddU32x4Reg => neon_rrr(0x4ea0_8400, d, l, r),
                Kind::PackedBitXorU64x2Reg => neon_rrr(0x6e20_1c00, d, l, r),
                Kind::PackedAddF32x4Reg => neon_rrr(0x4e20_d400, d, l, r),
                Kind::PackedSubF32x4Reg => neon_rrr(0x4ea0_d400, d, l, r),
                Kind::PackedMulF32x4Reg => neon_rrr(0x6e20_dc00, d, l, r),
                Kind::PackedAbsDiffI16x8Reg => neon_rrr(0x4e60_7400, d, l, r),
                Kind::PackedMulI16x8Reg => neon_rrr(0x4e60_9c00, d, l, r),
                Kind::PackedTblU8x16Reg => neon_rrr(0x4e00_0000, d, l, r),
                Kind::PackedBitOrU8x16Reg => neon_rrr(0x4ea0_1c00, d, l, r),
                Kind::PackedCmpEqU8x16Reg => neon_rrr(0x6e20_8c00, d, l, r),
                Kind::PackedCmpGtI8x16Reg => neon_rrr(0x4e20_3400, d, l, r),
                Kind::PackedBitAndU8x16Reg | Kind::PackedBitAndU32x4Reg => {
                    neon_rrr(0x4e20_1c00, d, l, r)
                }
                // pandn(mask, value) = (~mask) & value = bic(value, mask)
                Kind::PackedBitAndNotU32x4Reg => neon_rrr(0x4e60_1c00, d, r, l),
                Kind::PackedBitXorU32x4Reg => neon_rrr(0x6e20_1c00, d, l, r),
                Kind::PackedBitOrU32x4Reg => neon_rrr(0x4ea0_1c00, d, l, r),
                Kind::PackedMulI32x4Reg => neon_rrr(0x4ea0_9c00, d, l, r),
                Kind::PackedSubI32x4Reg => neon_rrr(0x6ea0_8400, d, l, r),
                Kind::PackedSubU8x16Reg => neon_rrr(0x6e20_8400, d, l, r),
                Kind::PackedMinU8x16Reg => neon_rrr(0x6e20_6c00, d, l, r),
                Kind::PackedMaxU8x16Reg => neon_rrr(0x6e20_6400, d, l, r),
                Kind::PackedCmpEqU32x4Reg => neon_rrr(0x6ea0_8c00, d, l, r),
                Kind::PackedCmpGtI32x4Reg => neon_rrr(0x4ea0_3400, d, l, r),
                Kind::PackedDivF32x4Reg => neon_rrr(0x6e20_fc00, d, l, r),
                Kind::PackedAddF64x2Reg => neon_rrr(0x4e60_d400, d, l, r),
                Kind::PackedSubF64x2Reg => neon_rrr(0x4ee0_d400, d, l, r),
                Kind::PackedMulF64x2Reg => neon_rrr(0x6e60_dc00, d, l, r),
                Kind::PackedDivF64x2Reg => neon_rrr(0x6e60_fc00, d, l, r),
                Kind::PackedMinF32x4Reg => neon_rrr(0x4ea0_c400, d, l, r),
                Kind::PackedMaxF32x4Reg => neon_rrr(0x4e20_c400, d, l, r),
                Kind::PackedMinF64x2Reg => neon_rrr(0x4ee0_c400, d, l, r),
                Kind::PackedMaxF64x2Reg => neon_rrr(0x4e60_c400, d, l, r),
                Kind::PackedCmpEqF32x4Reg => neon_rrr(0x4e20_e400, d, l, r),
                Kind::PackedCmpLtF32x4Reg => neon_rrr(0x6ea0_e400, d, r, l),
                Kind::PackedCmpLeF32x4Reg => neon_rrr(0x6e20_e400, d, r, l),
                Kind::PackedCmpEqF64x2Reg => neon_rrr(0x4e60_e400, d, l, r),
                Kind::PackedCmpLtF64x2Reg => neon_rrr(0x6ee0_e400, d, r, l),
                Kind::PackedCmpLeF64x2Reg => neon_rrr(0x6e60_e400, d, r, l),
                Kind::PackedMulHighRoundScaleI16x8Reg => neon_rrr(0x6e60_b400, d, l, r),
                Kind::PackedAddU64x2Reg => neon_rrr(0x4ee0_8400, d, l, r),
                Kind::PackedSubU64x2Reg => neon_rrr(0x6ee0_8400, d, l, r),
                Kind::PackedMaxI16x8Reg => neon_rrr(0x4e60_6400, d, l, r),
                Kind::PackedCmpEqI16x8Reg => neon_rrr(0x6e60_8c00, d, l, r),
                Kind::PackedSaturatingAddU8x16Reg => neon_rrr(0x6e20_0c00, d, l, r),
                Kind::PackedSaturatingSubU8x16Reg => neon_rrr(0x6e20_2c00, d, l, r),
                Kind::PackedSaturatingAddI8x16Reg => neon_rrr(0x4e20_0c00, d, l, r),
                Kind::PackedSaturatingSubI8x16Reg => neon_rrr(0x4e20_2c00, d, l, r),
                Kind::PackedSaturatingAddI16x8Reg => neon_rrr(0x4e60_0c00, d, l, r),
                Kind::PackedSaturatingSubI16x8Reg => neon_rrr(0x4e60_2c00, d, l, r),
                Kind::PackedSaturatingAddU16x8Reg => neon_rrr(0x6e60_0c00, d, l, r),
                Kind::PackedSaturatingSubU16x8Reg => neon_rrr(0x6e60_2c00, d, l, r),
                Kind::PackedMinI8x16Reg => neon_rrr(0x4e20_6c00, d, l, r),
                Kind::PackedMaxI8x16Reg => neon_rrr(0x4e20_6400, d, l, r),
                Kind::PackedMinU16x8Reg => neon_rrr(0x6e60_6c00, d, l, r),
                Kind::PackedMaxU16x8Reg => neon_rrr(0x6e60_6400, d, l, r),
                Kind::PackedMinI32x4Reg => neon_rrr(0x4ea0_6c00, d, l, r),
                Kind::PackedMaxI32x4Reg => neon_rrr(0x4ea0_6400, d, l, r),
                Kind::PackedMinU32x4Reg => neon_rrr(0x6ea0_6c00, d, l, r),
                Kind::PackedMaxU32x4Reg => neon_rrr(0x6ea0_6400, d, l, r),
                Kind::PackedAvgU8x16Reg => neon_rrr(0x6e20_1400, d, l, r),
                Kind::PackedAvgU16x8Reg => neon_rrr(0x6e60_1400, d, l, r),
                Kind::PackedCmpEqU64x2Reg => neon_rrr(0x6ee0_8c00, d, l, r),
                Kind::PackedCmpGtI64x2Reg => neon_rrr(0x4ee0_3400, d, l, r),
                // ext vd.16b, vr.16b (low=right), vl.16b (high=left), #count
                Kind::PackedAlignRightBytesU8x16Reg { count } => {
                    if count >= 16 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    0x6e00_0000
                        | (u32::from(l) << 16)
                        | (u32::from(count) << 11)
                        | (u32::from(r) << 5)
                        | u32::from(d)
                }
                _ => unreachable!(),
            };
            Ok(make_encoded(
                &[word],
                operands,
                vec![0, 1],
                vec![2],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedTableLookup2U8x16Reg => {
            check_alt(physical, alternative, Fam::PackedTableLookup2U8x16Reg)?;
            let &[t0_id, t1_id, idx_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let t0 = resolve_vec(physical, t0_id)?;
            let t1 = resolve_vec(physical, t1_id)?;
            let idx = resolve_vec(physical, idx_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let mut words = Vec::with_capacity(5);
            if t1 == (t0 + 1) % 32 {
                words.push(neon_rrr(0x4e00_2000, d, t0, idx));
            } else {
                let mut cur = [t0, t1, idx];
                let dst = [29_u8, 30, if idx == 29 || idx == 30 { 28 } else { idx }];
                while let Some(ready_idx) = (0..3).find(|&i| {
                    cur[i] != dst[i] && !cur.iter().enumerate().any(|(j, &r)| j != i && r == dst[i])
                }) {
                    let target = dst[ready_idx];
                    let src = cur[ready_idx];
                    words.push(neon_rrr(0x4ea0_1c00, target, src, src));
                    cur[ready_idx] = target;
                }
                while let Some(cycle_idx) = (0..3).find(|&i| cur[i] != dst[i]) {
                    let free = (28_u8..=31)
                        .find(|r| !cur.contains(r))
                        .ok_or(Error::EncodedFormMismatch)?;
                    let old = cur[cycle_idx];
                    words.push(neon_rrr(0x4ea0_1c00, free, old, old));
                    for slot in &mut cur {
                        if *slot == old {
                            *slot = free;
                        }
                    }
                    while let Some(ready_idx) = (0..3).find(|&i| {
                        cur[i] != dst[i]
                            && !cur.iter().enumerate().any(|(j, &r)| j != i && r == dst[i])
                    }) {
                        let target = dst[ready_idx];
                        let src = cur[ready_idx];
                        words.push(neon_rrr(0x4ea0_1c00, target, src, src));
                        cur[ready_idx] = target;
                    }
                }
                words.push(neon_rrr(0x4e00_2000, d, 29, cur[2]));
            }
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                vec![3],
                &["q28", "q29", "q30", "q31"],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedFmaF32x4Reg | Kind::PackedFmaF64x2Reg | Kind::PackedMulAddI32x4Reg => {
            let (fam, acc_op) = match kind {
                Kind::PackedMulAddI32x4Reg => (Fam::PackedMulAddI32x4Reg, 0x4ea0_9400_u32), // mla vd.4s, va.4s, vb.4s
                Kind::PackedFmaF32x4Reg => (Fam::PackedFmaF32x4Reg, 0x4e20_cc00_u32), // fmla vd.4s, va.4s, vb.4s
                Kind::PackedFmaF64x2Reg => (Fam::PackedFmaF64x2Reg, 0x4e60_cc00_u32), // fmla vd.2d, va.2d, vb.2d
                _ => unreachable!(),
            };
            check_alt(physical, alternative, fam)?;
            let &[a_id, b_id, c_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let a = resolve_vec(physical, a_id)?;
            let b = resolve_vec(physical, b_id)?;
            let c = resolve_vec(physical, c_id)?;
            let d = resolve_vec(physical, dst_id)?;
            if d == a || d == b {
                return Err(Error::EncodedFormMismatch);
            }
            let words = [
                neon_rrr(0x4ea0_1c00, d, c, c), // orr vd.16b, vc.16b, vc.16b
                neon_rrr(acc_op, d, a, b),
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                vec![3],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { count } => {
            check_alt(
                physical,
                alternative,
                Fam::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg,
            )?;
            if count == 0 || count > 16 {
                return Err(Error::EncodedFormMismatch);
            }
            let &[left_id, right_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let l = resolve_vec(physical, left_id)?;
            let r = resolve_vec(physical, right_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let imm = u32::from(32 - count) << 16;
            let lo = 0x0f00_9c00 | imm | (u32::from(l) << 5) | u32::from(d);
            let words: Vec<u32> = if d != r {
                let hi = 0x4f00_9c00 | imm | (u32::from(r) << 5) | u32::from(d);
                vec![lo, hi]
            } else {
                let hi = 0x4f00_9c00 | imm | (31u32 << 5) | u32::from(d);
                vec![
                    neon_rrr(0x4ea0_1c00, 31, r, r), // mov.16b v31, vr
                    lo,                              // sqrshrn.4h vd, vl, #count
                    hi,                              // sqrshrn2.8h vd, v31, #count
                ]
            };
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                &["q31"],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count } => {
            check_alt(
                physical,
                alternative,
                Fam::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg,
            )?;
            if count == 0 || count > 8 {
                return Err(Error::EncodedFormMismatch);
            }
            let &[left_id, right_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let l = resolve_vec(physical, left_id)?;
            let r = resolve_vec(physical, right_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let imm = u32::from(16 - count) << 16;
            let lo = 0x2f00_8400 | imm | (u32::from(l) << 5) | u32::from(d);
            let words: Vec<u32> = if d != r {
                let hi = 0x6f00_8400 | imm | (u32::from(r) << 5) | u32::from(d);
                vec![lo, hi]
            } else {
                let hi = 0x6f00_8400 | imm | (31u32 << 5) | u32::from(d);
                vec![
                    neon_rrr(0x4ea0_1c00, 31, r, r), // mov.16b v31, vr
                    lo,                              // sqshrun.8b vd, vl, #count
                    hi,                              // sqshrun2.16b vd, v31, #count
                ]
            };
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                &["q31"],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedMulHighI16x8 | Kind::PackedMulHighU16x8 | Kind::PackedMulAddWordsToI32x4 => {
            let (fam, lo_op, hi_op, combine_op) = match kind {
                Kind::PackedMulHighI16x8 => (
                    Fam::PackedMulHighI16x8,
                    0x0e60_c000,
                    0x4e60_c000,
                    0x4e40_5800,
                ),
                Kind::PackedMulHighU16x8 => (
                    Fam::PackedMulHighU16x8,
                    0x2e60_c000,
                    0x6e60_c000,
                    0x4e40_5800,
                ),
                Kind::PackedMulAddWordsToI32x4 => (
                    Fam::PackedMulAddWordsToI32x4,
                    0x0e60_c000,
                    0x4e60_c000,
                    0x4ea0_bc00,
                ),
                _ => unreachable!(),
            };
            check_alt(physical, alternative, fam)?;
            let &[left, right, dst] = resolve_registers(physical, operands)?.as_slice() else {
                return Err(Error::OperandCountMismatch);
            };
            let words = [
                0x3dc0_0000 | (u32::from(left) << 5),
                0x3dc0_0001 | (u32::from(right) << 5),
                neon_rrr(lo_op, 2, 0, 1),
                neon_rrr(hi_op, 3, 0, 1),
                neon_rrr(combine_op, 0, 2, 3),
                0x3d80_0000 | (u32::from(dst) << 5),
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                vec![],
                &["q0", "q1", "q2", "q3"],
                MemEff::PackedBinary16BytesV1 {
                    left_pointer_operand: 0,
                    right_pointer_operand: 1,
                    destination_pointer_operand: 2,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedMulHighI16x8Reg
        | Kind::PackedMulHighU16x8Reg
        | Kind::PackedMulAddWordsToI32x4Reg => {
            let (fam, lo_op, hi_op, combine_op) = match kind {
                Kind::PackedMulHighI16x8Reg => (
                    Fam::PackedMulHighI16x8Reg,
                    0x0e60_c000,
                    0x4e60_c000,
                    0x4e40_5800,
                ),
                Kind::PackedMulHighU16x8Reg => (
                    Fam::PackedMulHighU16x8Reg,
                    0x2e60_c000,
                    0x6e60_c000,
                    0x4e40_5800,
                ),
                Kind::PackedMulAddWordsToI32x4Reg => (
                    Fam::PackedMulAddWordsToI32x4Reg,
                    0x0e60_c000,
                    0x4e60_c000,
                    0x4ea0_bc00,
                ),
                _ => unreachable!(),
            };
            check_alt(physical, alternative, fam)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let l = resolve_vec(physical, lhs_id)?;
            let r = resolve_vec(physical, rhs_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let mut scratches = [28u8, 29, 30, 31]
                .into_iter()
                .filter(|&reg| reg != l && reg != r);
            let t1 = scratches
                .next()
                .expect("4 scratches minus at most 2 inputs");
            let t2 = scratches
                .next()
                .expect("4 scratches minus at most 2 inputs");
            let words = [
                neon_rrr(lo_op, t1, l, r),
                neon_rrr(hi_op, t2, l, r),
                neon_rrr(combine_op, d, t1, t2),
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                &["q28", "q29", "q30", "q31"],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedPackI32x4PairToI16x8SaturatingReg => {
            check_alt(
                physical,
                alternative,
                Fam::PackedPackI32x4PairToI16x8SaturatingReg,
            )?;
            let &[left_id, right_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let l = resolve_vec(physical, left_id)?;
            let r = resolve_vec(physical, right_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let words: Vec<u32> = if d != r {
                vec![neon_rr(0x0e61_4800, d, l), neon_rr(0x4e61_4800, d, r)]
            } else {
                vec![
                    neon_rrr(0x4ea0_1c00, 31, r, r), // mov.16b v31, vr
                    neon_rr(0x0e61_4800, d, l),      // sqxtn.4h vd, vl
                    neon_rr(0x4e61_4800, d, 31),     // sqxtn2.8h vd, v31
                ]
            };
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                &["q31"],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedBitSelectI16x8Reg => {
            check_alt(physical, alternative, Fam::PackedBitSelectI16x8Reg)?;
            let &[mask_id, if_true_id, if_false_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let m = resolve_vec(physical, mask_id)?;
            let t = resolve_vec(physical, if_true_id)?;
            let f = resolve_vec(physical, if_false_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let mut words = Vec::with_capacity(2);
            if d == m {
                words.push(neon_rrr(0x6e60_1c00, d, t, f)); // bsl.16b vd, vt, vf
            } else if d == t {
                words.push(neon_rrr(0x6ee0_1c00, d, f, m)); // bif.16b vd, vf, vm
            } else if d == f {
                words.push(neon_rrr(0x6ea0_1c00, d, t, m)); // bit.16b vd, vt, vm
            } else {
                words.push(neon_rrr(0x4ea0_1c00, d, m, m)); // mov.16b vd, vm
                words.push(neon_rrr(0x6e60_1c00, d, t, f)); // bsl.16b vd, vt, vf
            }
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                vec![3],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedUdotU8x16ToU32x4Reg => {
            check_alt(physical, alternative, Fam::PackedUdotU8x16ToU32x4Reg)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let l = resolve_vec(physical, lhs_id)?;
            let r = resolve_vec(physical, rhs_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let words = [
                0x4f00_0400 | u32::from(d),     // movi.4s vd, #0
                neon_rrr(0x6e80_9400, d, l, r), // udot.4s vd, vl, vr
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedClmulStepU64x2Reg => {
            check_alt(physical, alternative, Fam::PackedClmulStepU64x2Reg)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let l = resolve_vec(physical, lhs_id)?;
            let r = resolve_vec(physical, rhs_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let tmp = 16 + (l & 7);
            let words = [
                neon_rrr(0x0ee0_e000, tmp, l, r), // pmull.1q  v_tmp, vl, vr
                neon_rrr(0x4ee0_e000, d, l, r),   // pmull2.1q vd,    vl, vr
                neon_rrr(0x6e20_1c00, d, d, tmp), // eor.16b   vd,    vd, v_tmp
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                &["q16", "q17", "q18", "q19", "q20", "q21", "q22", "q23"],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedClmulXorU64x2Reg => {
            check_alt(physical, alternative, Fam::PackedClmulXorU64x2Reg)?;
            let &[lhs_id, rhs_id, xor_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let l = resolve_vec(physical, lhs_id)?;
            let r = resolve_vec(physical, rhs_id)?;
            let x = resolve_vec(physical, xor_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let tmp = 16 + (l & 7);
            let eor3 = 0xce00_0000
                | (u32::from(tmp & 31) << 16)
                | (u32::from(x & 31) << 10)
                | (u32::from(d & 31) << 5)
                | u32::from(d & 31);
            let words = [
                neon_rrr(0x0ee0_e000, tmp, l, r), // pmull.1q  v_tmp, vl, vr
                neon_rrr(0x4ee0_e000, d, l, r),   // pmull2.1q vd,    vl, vr
                eor3,                             // eor3.16b  vd,    vd, v_tmp, vx
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                vec![3],
                &["q16", "q17", "q18", "q19", "q20", "q21", "q22", "q23"],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedShuffleI16x8Reg { lanes } => {
            let pattern = Fast::from_lanes(lanes).ok_or(Error::EncodedFormMismatch)?;
            check_alt(physical, alternative, Fam::PackedShuffleI16x8Reg)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let l = resolve_vec(physical, lhs_id)?;
            let r = resolve_vec(physical, rhs_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let mut words = Vec::with_capacity(2);
            append_fast_shuffle(&mut words, pattern, d, l, r);
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedNarrowPairI16x8ToU8x16SaturatingReg => {
            check_alt(
                physical,
                alternative,
                Fam::PackedNarrowPairI16x8ToU8x16SaturatingReg,
            )?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let l = resolve_vec(physical, lhs_id)?;
            let r = resolve_vec(physical, rhs_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let words: Vec<u32> = if d != r {
                vec![neon_rr(0x2e21_2800, d, l), neon_rr(0x6e21_2800, d, r)]
            } else {
                vec![
                    neon_rrr(0x4ea0_1c00, 31, r, r), // mov.16b v31, vr
                    neon_rr(0x2e21_2800, d, l),      // sqxtun.8b vd, vl
                    neon_rr(0x6e21_2800, d, 31),     // sqxtun2.16b vd, v31
                ]
            };
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                &["q31"],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedShiftLeftBytesU8x16Reg { count }
        | Kind::PackedShiftRightBytesU8x16Reg { count } => {
            if count >= 16 {
                return Err(Error::EncodedFormMismatch);
            }
            let (family, is_left) = match kind {
                Kind::PackedShiftLeftBytesU8x16Reg { .. } => {
                    (Fam::PackedShiftLeftBytesU8x16Reg, true)
                }
                _ => (Fam::PackedShiftRightBytesU8x16Reg, false),
            };
            check_alt(physical, alternative, family)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let s = resolve_vec(physical, src_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let (vn, vm, imm4) = if is_left && count > 0 {
                (31u32, u32::from(s), u32::from(16 - count))
            } else {
                (u32::from(s), 31u32, u32::from(count))
            };
            let words = [
                0x6f00_e41f, // movi v31.2d, #0
                0x6e00_0000 | (vm << 16) | (imm4 << 11) | (vn << 5) | u32::from(d),
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0],
                vec![1],
                &["q31"],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedShuffleU32x4Reg { control } => {
            check_alt(physical, alternative, Fam::PackedShuffleU32x4Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let s = resolve_vec(physical, src_id)?;
            let d = resolve_vec(physical, dst_id)?;
            if d == s {
                return Err(Error::EncodedFormMismatch);
            }
            let mut words = Vec::with_capacity(4);
            append_shuffle_u32x4(&mut words, d, s, control);
            Ok(make_encoded(
                &words,
                operands,
                vec![0],
                vec![1],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedWidenDupU8x4ToI16x8Reg => {
            check_alt(physical, alternative, Fam::PackedWidenDupU8x4ToI16x8Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let s = resolve_vec(physical, src_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let words = [
                neon_rrr(0x0e00_3800, d, s, s), // zip1.8b vd, vs, vs
                neon_rr(0x2f08_a400, d, d),     // ushll.8h vd, vd, #0
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0],
                vec![1],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedAbsI16x8Reg
        | Kind::PackedAbsI8x16Reg
        | Kind::PackedAbsI32x4Reg
        | Kind::PackedSqrtF32x4Reg
        | Kind::PackedSqrtF64x2Reg
        | Kind::PackedConvertI32x4ToF32x4Reg
        | Kind::PackedConvertF32x4ToI32x4SaturatingReg
        | Kind::PackedShiftRightArithmeticI16x8Reg { .. }
        | Kind::PackedShiftRightArithmeticI32x4Reg { .. }
        | Kind::PackedRoundingShiftRightArithmeticI32x4Reg { .. }
        | Kind::PackedShiftLeftU32x4Reg { .. }
        | Kind::PackedShiftRightLogicalU32x4Reg { .. }
        | Kind::PackedShiftLeftI16x8Reg { .. }
        | Kind::PackedShiftRightLogicalI16x8Reg { .. }
        | Kind::PackedShiftLeftU64x2Reg { .. }
        | Kind::PackedShiftRightLogicalU64x2Reg { .. }
        | Kind::PackedWidenU8x8ToI16x8Reg
        | Kind::PackedWidenI16x4ToI32x4Reg
        | Kind::PackedWidenLowI16x8ToI32x4Reg
        | Kind::PackedWidenHighI16x8ToI32x4Reg
        | Kind::PackedNarrowI16x8ToU8x8SaturatingReg
        | Kind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
        | Kind::PackedNarrowI32x4ToI16x4SaturatingReg => {
            let family = match kind {
                Kind::PackedAbsI16x8Reg => Fam::PackedAbsI16x8Reg,
                Kind::PackedAbsI8x16Reg => Fam::PackedAbsI8x16Reg,
                Kind::PackedAbsI32x4Reg => Fam::PackedAbsI32x4Reg,
                Kind::PackedSqrtF32x4Reg => Fam::PackedSqrtF32x4Reg,
                Kind::PackedSqrtF64x2Reg => Fam::PackedSqrtF64x2Reg,
                Kind::PackedConvertI32x4ToF32x4Reg => Fam::PackedConvertI32x4ToF32x4Reg,
                Kind::PackedConvertF32x4ToI32x4SaturatingReg => {
                    Fam::PackedConvertF32x4ToI32x4SaturatingReg
                }
                Kind::PackedShiftRightArithmeticI16x8Reg { .. } => {
                    Fam::PackedShiftRightArithmeticI16x8Reg
                }
                Kind::PackedShiftRightArithmeticI32x4Reg { .. } => {
                    Fam::PackedShiftRightArithmeticI32x4Reg
                }
                Kind::PackedRoundingShiftRightArithmeticI32x4Reg { .. } => {
                    Fam::PackedRoundingShiftRightArithmeticI32x4Reg
                }
                Kind::PackedShiftLeftU32x4Reg { .. } => Fam::PackedShiftLeftU32x4Reg,
                Kind::PackedShiftRightLogicalU32x4Reg { .. } => {
                    Fam::PackedShiftRightLogicalU32x4Reg
                }
                Kind::PackedShiftLeftI16x8Reg { .. } => Fam::PackedShiftLeftI16x8Reg,
                Kind::PackedShiftRightLogicalI16x8Reg { .. } => {
                    Fam::PackedShiftRightLogicalI16x8Reg
                }
                Kind::PackedShiftLeftU64x2Reg { .. } => Fam::PackedShiftLeftU64x2Reg,
                Kind::PackedShiftRightLogicalU64x2Reg { .. } => {
                    Fam::PackedShiftRightLogicalU64x2Reg
                }
                Kind::PackedWidenU8x8ToI16x8Reg => Fam::PackedWidenU8x8ToI16x8Reg,
                Kind::PackedWidenI16x4ToI32x4Reg => Fam::PackedWidenI16x4ToI32x4Reg,
                Kind::PackedWidenLowI16x8ToI32x4Reg => Fam::PackedWidenLowI16x8ToI32x4Reg,
                Kind::PackedWidenHighI16x8ToI32x4Reg => Fam::PackedWidenHighI16x8ToI32x4Reg,
                Kind::PackedNarrowI16x8ToU8x8SaturatingReg => {
                    Fam::PackedNarrowI16x8ToU8x8SaturatingReg
                }
                Kind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. } => {
                    Fam::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg
                }
                _ => Fam::PackedNarrowI32x4ToI16x4SaturatingReg,
            };
            check_alt(physical, alternative, family)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let s = resolve_vec(physical, src_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let word = match kind {
                Kind::PackedAbsI16x8Reg => neon_rr(0x4e60_b800, d, s),
                Kind::PackedAbsI8x16Reg => neon_rr(0x4e20_b800, d, s),
                Kind::PackedAbsI32x4Reg => neon_rr(0x4ea0_b800, d, s),
                Kind::PackedSqrtF32x4Reg => neon_rr(0x6ea1_f800, d, s),
                Kind::PackedSqrtF64x2Reg => neon_rr(0x6ee1_f800, d, s),
                // scvtf v(d).4s, v(s).4s
                Kind::PackedConvertI32x4ToF32x4Reg => neon_rr(0x4e21_d800, d, s),
                // fcvtzs v(d).4s, v(s).4s
                Kind::PackedConvertF32x4ToI32x4SaturatingReg => neon_rr(0x4ea1_b800, d, s),
                Kind::PackedShiftRightArithmeticI16x8Reg { count } => {
                    if count >= 16 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        // orr v(d).16b, v(s).16b, v(s).16b (mov v(d).16b, v(s).16b)
                        neon_rrr(0x4ea0_1c00, d, s, s)
                    } else {
                        // sshr v(d).8h, v(s).8h, #count
                        0x4f10_0400
                            | (u32::from(16 - count) << 16)
                            | (u32::from(s) << 5)
                            | u32::from(d)
                    }
                }
                Kind::PackedShiftRightArithmeticI32x4Reg { count } => {
                    if count >= 32 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        neon_rrr(0x4ea0_1c00, d, s, s)
                    } else {
                        // sshr v(d).4s, v(s).4s, #count
                        0x4f20_0400
                            | (u32::from(32 - count) << 16)
                            | (u32::from(s) << 5)
                            | u32::from(d)
                    }
                }
                Kind::PackedShiftLeftU32x4Reg { count } => {
                    if count >= 32 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        // mov v(d).16b, v(s).16b
                        neon_rrr(0x4ea0_1c00, d, s, s)
                    } else {
                        // shl v(d).4s, v(s).4s, #count
                        0x4f20_5400 | (u32::from(count) << 16) | (u32::from(s) << 5) | u32::from(d)
                    }
                }
                Kind::PackedShiftRightLogicalU32x4Reg { count } => {
                    if count >= 32 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        // mov v(d).16b, v(s).16b
                        neon_rrr(0x4ea0_1c00, d, s, s)
                    } else {
                        // ushr v(d).4s, v(s).4s, #count
                        0x6f20_0400
                            | (u32::from(32 - count) << 16)
                            | (u32::from(s) << 5)
                            | u32::from(d)
                    }
                }
                Kind::PackedShiftLeftI16x8Reg { count } => {
                    if count >= 16 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        neon_rrr(0x4ea0_1c00, d, s, s)
                    } else {
                        // shl v(d).8h, v(s).8h, #count
                        0x4f10_5400 | (u32::from(count) << 16) | (u32::from(s) << 5) | u32::from(d)
                    }
                }
                Kind::PackedShiftRightLogicalI16x8Reg { count } => {
                    if count >= 16 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        neon_rrr(0x4ea0_1c00, d, s, s)
                    } else {
                        // ushr v(d).8h, v(s).8h, #count
                        0x6f10_0400
                            | (u32::from(16 - count) << 16)
                            | (u32::from(s) << 5)
                            | u32::from(d)
                    }
                }
                Kind::PackedShiftLeftU64x2Reg { count } => {
                    if count >= 64 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        neon_rrr(0x4ea0_1c00, d, s, s)
                    } else {
                        // shl v(d).2d, v(s).2d, #count
                        0x4f40_5400 | (u32::from(count) << 16) | (u32::from(s) << 5) | u32::from(d)
                    }
                }
                Kind::PackedShiftRightLogicalU64x2Reg { count } => {
                    if count >= 64 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        neon_rrr(0x4ea0_1c00, d, s, s)
                    } else {
                        // ushr v(d).2d, v(s).2d, #count
                        0x6f40_0400
                            | (u32::from(64 - count) << 16)
                            | (u32::from(s) << 5)
                            | u32::from(d)
                    }
                }
                Kind::PackedRoundingShiftRightArithmeticI32x4Reg { count } => {
                    if count >= 32 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        neon_rrr(0x4ea0_1c00, d, s, s)
                    } else {
                        // srshr v(d).4s, v(s).4s, #count
                        0x4f20_2400
                            | (u32::from(32 - count) << 16)
                            | (u32::from(s) << 5)
                            | u32::from(d)
                    }
                }
                Kind::PackedWidenU8x8ToI16x8Reg => neon_rr(0x2f08_a400, d, s),
                Kind::PackedWidenI16x4ToI32x4Reg | Kind::PackedWidenLowI16x8ToI32x4Reg => {
                    neon_rr(0x0f10_a400, d, s)
                }
                Kind::PackedWidenHighI16x8ToI32x4Reg => neon_rr(0x4f10_a400, d, s),
                Kind::PackedNarrowI16x8ToU8x8SaturatingReg => neon_rr(0x2e21_2800, d, s),
                Kind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count } => {
                    if count == 0 || count > 8 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    // sqshrun v(d).8b, v(s).8h, #count
                    0x2f00_8400 | (u32::from(16 - count) << 16) | (u32::from(s) << 5) | u32::from(d)
                }
                Kind::PackedNarrowI32x4ToI16x4SaturatingReg => neon_rr(0x0e61_4800, d, s),
                _ => unreachable!(),
            };
            Ok(make_encoded(
                &[word],
                operands,
                vec![0],
                vec![1],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedCopy128Reg => {
            check_alt(physical, alternative, Fam::PackedCopy128Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let s = resolve_vec(physical, src_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let words: Vec<u32> = if d == s {
                Vec::new()
            } else {
                vec![neon_rrr(0x4ea0_1c00, d, s, s)]
            };
            Ok(make_encoded(
                &words,
                operands,
                vec![0],
                vec![1],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedConcatU8x8Reg => {
            check_alt(physical, alternative, Fam::PackedConcatU8x8Reg)?;
            let &[lo_id, hi_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let lo = resolve_vec(physical, lo_id)?;
            let hi = resolve_vec(physical, hi_id)?;
            let dst = resolve_vec(physical, dst_id)?;
            if dst == lo || dst == hi {
                return Err(Error::EncodedFormMismatch);
            }
            let words = [
                neon_rrr(0x4ea0_1c00, dst, lo, lo),
                0x6e18_0400 | (u32::from(hi) << 5) | u32::from(dst),
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedShuffleGeneralI16x8Reg { lanes } => {
            if lanes.iter().any(|&lane| lane >= 16) {
                return Err(Error::EncodedFormMismatch);
            }
            check_alt(physical, alternative, Fam::PackedShuffleGeneralI16x8Reg)?;
            let &[in0_id, in1_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let in0 = resolve_vec(physical, in0_id)?;
            let in1 = resolve_vec(physical, in1_id)?;
            let dst = resolve_vec(physical, dst_id)?;
            if dst == in0 || dst == in1 {
                return Err(Error::EncodedFormMismatch);
            }
            let mut words = Vec::with_capacity(8);
            for (dst_lane, &src_lane) in lanes.iter().enumerate() {
                let src_reg = u32::from(if src_lane >= 8 { in1 } else { in0 });
                let src_idx = u32::from(src_lane & 7);
                let dst_idx = dst_lane as u32;
                words.push(
                    0x6e02_0400
                        | (dst_idx << 18)
                        | (src_idx << 12)
                        | (src_reg << 5)
                        | u32::from(dst),
                );
            }
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedDeinterleave3U8x16MemToRegs | Kind::PackedDeinterleave4U8x16MemToRegs => {
            let (fam, op, count, byte_count, clobbers): (Fam, u32, usize, u16, &[&str]) =
                if matches!(kind, Kind::PackedDeinterleave3U8x16MemToRegs) {
                    (
                        Fam::PackedDeinterleave3U8x16MemToRegs,
                        0x4c40_4000,
                        3,
                        48,
                        &["q28", "q29", "q30"],
                    )
                } else {
                    (
                        Fam::PackedDeinterleave4U8x16MemToRegs,
                        0x4c40_0000,
                        4,
                        64,
                        &["q28", "q29", "q30", "q31"],
                    )
                };
            check_alt(physical, alternative, fam)?;
            if operands.len() != 1 + count {
                return Err(Error::OperandCountMismatch);
            }
            let base = resolve_gpr(physical, operands[0])?;
            let mut outs = Vec::with_capacity(count);
            for &op_id in &operands[1..] {
                let r = resolve_vec(physical, op_id)?;
                if r >= 28 || outs.contains(&r) {
                    return Err(Error::EncodedFormMismatch);
                }
                outs.push(r);
            }
            let consecutive = outs
                .iter()
                .enumerate()
                .all(|(i, &r)| r == (outs[0] + i as u8) % 32);
            let mut words = Vec::with_capacity(1 + count);
            if consecutive {
                words.push(op | (u32::from(base) << 5) | u32::from(outs[0]));
            } else {
                words.push(op | (u32::from(base) << 5) | 28);
                for (i, &out) in outs.iter().enumerate() {
                    let s = 28 + i as u8;
                    words.push(neon_rrr(0x4ea0_1c00, out, s, s));
                }
            }
            Ok(make_encoded(
                &words,
                operands,
                vec![0],
                (1..=count as u16).collect(),
                clobbers,
                MemEff::PackedVectorLoadBytesV1 {
                    pointer_operand: 0,
                    byte_count,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedInterleave3U8x16RegsToMem
        | Kind::PackedInterleave4U8x16RegsToMem
        | Kind::PackedInterleave4U8x8RegsToMem => {
            let (fam, op, count, byte_count) = match kind {
                Kind::PackedInterleave3U8x16RegsToMem => {
                    (Fam::PackedInterleave3U8x16RegsToMem, 0x4c00_4000, 3, 48_u16)
                }
                Kind::PackedInterleave4U8x16RegsToMem => {
                    (Fam::PackedInterleave4U8x16RegsToMem, 0x4c00_0000, 4, 64_u16)
                }
                _ => (Fam::PackedInterleave4U8x8RegsToMem, 0x0c00_0000, 4, 32_u16),
            };
            check_alt(physical, alternative, fam)?;
            if operands.len() != 1 + count {
                return Err(Error::OperandCountMismatch);
            }
            let base = resolve_gpr(physical, operands[0])?;
            let mut cur = Vec::with_capacity(count);
            for &op_id in &operands[1..] {
                cur.push(resolve_vec(physical, op_id)?);
            }
            let consecutive = cur
                .iter()
                .enumerate()
                .all(|(i, &r)| r == (cur[0] + i as u8) % 32);
            let mut words = Vec::with_capacity(2 + count);
            if consecutive {
                words.push(op | (u32::from(base) << 5) | u32::from(cur[0]));
            } else {
                while let Some(ready_idx) = (0..count).find(|&i| {
                    let dst = 28 + i as u8;
                    cur[i] != dst && !cur.iter().enumerate().any(|(j, &r)| j != i && r == dst)
                }) {
                    let dst = 28 + ready_idx as u8;
                    let src = cur[ready_idx];
                    words.push(neon_rrr(0x4ea0_1c00, dst, src, src));
                    cur[ready_idx] = dst;
                }
                while let Some(cycle_idx) = (0..count).find(|&i| cur[i] != 28 + i as u8) {
                    let free = (27_u8..=31)
                        .find(|r| !cur.contains(r))
                        .ok_or(Error::EncodedFormMismatch)?;
                    let old = cur[cycle_idx];
                    words.push(neon_rrr(0x4ea0_1c00, free, old, old));
                    for slot in &mut cur {
                        if *slot == old {
                            *slot = free;
                        }
                    }
                    while let Some(ready_idx) = (0..count).find(|&i| {
                        let dst = 28 + i as u8;
                        cur[i] != dst && !cur.iter().enumerate().any(|(j, &r)| j != i && r == dst)
                    }) {
                        let dst = 28 + ready_idx as u8;
                        let src = cur[ready_idx];
                        words.push(neon_rrr(0x4ea0_1c00, dst, src, src));
                        cur[ready_idx] = dst;
                    }
                }
                words.push(op | (u32::from(base) << 5) | 28);
            }
            Ok(make_encoded(
                &words,
                operands,
                (0..=count as u16).collect(),
                Vec::new(),
                &["q27", "q28", "q29", "q30", "q31"],
                MemEff::PackedVectorStoreBytesV1 {
                    pointer_operand: 0,
                    byte_count,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        _ => Err(Error::EncodedFormMismatch),
    }
}

fn append_shuffle_u32x4(words: &mut Vec<u32>, d: u8, s: u8, control: u8) {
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
