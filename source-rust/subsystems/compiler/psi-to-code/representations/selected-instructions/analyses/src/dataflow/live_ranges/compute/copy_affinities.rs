// Extracts coalescing `CopyAffinity` hints from copies and tied-destination SIMD ops, plus `ConsecutiveRegisterTuple` constraints from multi-register SIMD ops.

use crate::LiveRangeError;
use selected_instructions::{
    ConsecutiveRegisterTuple, CopyAffinity, SelectedFunction, SelectedInstructionKind,
    VirtualRegisterId,
};

pub(super) fn derive_consecutive_tuples(
    selected: &SelectedFunction,
) -> Vec<ConsecutiveRegisterTuple> {
    let mut tuples = Vec::new();
    for block in &selected.blocks {
        for instruction in &block.instructions {
            push_consecutive_tuple(instruction, &mut tuples);
        }
    }
    finalize_consecutive_tuples(&mut tuples);
    tuples
}

#[inline]
pub(super) fn push_consecutive_tuple(
    instruction: &selected_instructions::SelectedInstruction,
    tuples: &mut Vec<ConsecutiveRegisterTuple>,
) {
    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for lane-group ops.
    #[allow(clippy::wildcard_enum_match_arm)]
    let (start_operand, count, expected_len) = match instruction.kind {
        SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs
        | SelectedInstructionKind::PackedInterleave3U8x16RegsToMem => (1usize, 3usize, 4usize),
        SelectedInstructionKind::PackedDeinterleave4U8x16MemToRegs
        | SelectedInstructionKind::PackedInterleave4U8x16RegsToMem
        | SelectedInstructionKind::PackedInterleave4U8x8RegsToMem => (1usize, 4usize, 5usize),
        SelectedInstructionKind::PackedTableLookup2U8x16Reg => (0usize, 2usize, 4usize),
        _ => return,
    };
    if instruction.operands.len() != expected_len {
        return;
    }
    let mut registers = [VirtualRegisterId(0); 4];
    let mut distinct = true;
    for operand_offset in 0..count {
        let register = instruction.operands[start_operand + operand_offset].virtual_register;
        if registers[..operand_offset].contains(&register) {
            distinct = false;
            break;
        }
        registers[operand_offset] = register;
    }
    if distinct {
        tuples.push(ConsecutiveRegisterTuple {
            count: count as u8,
            registers,
        });
    }
}

pub(super) fn finalize_consecutive_tuples(tuples: &mut Vec<ConsecutiveRegisterTuple>) {
    if tuples.len() > 1 {
        tuples.sort_unstable();
        tuples.dedup();
    }
}

#[inline]
pub(super) fn push_instruction_affinity(
    function_index: usize,
    block_id: selected_instructions::SelectedBlockId,
    instruction: &selected_instructions::SelectedInstruction,
    rows: &mut Vec<CopyAffinity>,
) -> Result<(), LiveRangeError> {
    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for copy-affinity forms.
    match instruction.kind {
        SelectedInstructionKind::CopyI64
        | SelectedInstructionKind::CopyFloat64
        | SelectedInstructionKind::Float64ToVector128
        | SelectedInstructionKind::Vector128ToFloat64
        | SelectedInstructionKind::PackedCopy128Reg
        | SelectedInstructionKind::PackedCopy512Reg
        | SelectedInstructionKind::PackedCopy256Reg => {
            let [source, destination] = instruction.operands.as_slice() else {
                return Err(LiveRangeError::FunctionMismatch {
                    function: function_index,
                });
            };
            if source.virtual_register != destination.virtual_register {
                rows.push(CopyAffinity {
                    block: block_id,
                    instruction: instruction.id,
                    source: source.virtual_register,
                    destination: destination.virtual_register,
                });
            }
        }
        SelectedInstructionKind::Vpternlogd128 { .. }
        | SelectedInstructionKind::Vpternlogd256 { .. }
        | SelectedInstructionKind::Vpternlogd512 { .. }
        | SelectedInstructionKind::PackedFmaF32x16
        | SelectedInstructionKind::PackedUsdotAddU8I8x64ToI32x16
        | SelectedInstructionKind::PackedFmaF32x4Reg
        | SelectedInstructionKind::PackedFmaF64x2Reg
        | SelectedInstructionKind::PackedMulAddI32x4Reg
        | SelectedInstructionKind::PackedMulSubI32x4Reg
        | SelectedInstructionKind::PackedMulAddI16x8Reg
        | SelectedInstructionKind::PackedMulSubI16x8Reg
        | SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg
        | SelectedInstructionKind::PackedWidenMulAddHighU8x16ToU16x8Reg
        | SelectedInstructionKind::PackedWidenMulAddI16x4ToI32x4Reg
        | SelectedInstructionKind::PackedWidenMulAddHighI16x8ToI32x4Reg
        | SelectedInstructionKind::PackedWidenMulAddI32x2ToI64x2Reg
        | SelectedInstructionKind::PackedWidenMulAddHighI32x4ToI64x2Reg
        | SelectedInstructionKind::PackedWidenMulAddU32x2ToU64x2Reg
        | SelectedInstructionKind::PackedWidenMulAddHighU32x4ToU64x2Reg
        | SelectedInstructionKind::PackedUdotAddU8x16ToU32x4Reg
        | SelectedInstructionKind::PackedSdotAddI8x16ToI32x4Reg
        | SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4Reg => {
            if let [_, _, source, destination] = instruction.operands.as_slice()
                && source.virtual_register != destination.virtual_register
            {
                rows.push(CopyAffinity {
                    block: block_id,
                    instruction: instruction.id,
                    source: source.virtual_register,
                    destination: destination.virtual_register,
                });
            }
        }
        SelectedInstructionKind::PackedFmaF32x8Reg
        | SelectedInstructionKind::PackedBitSelectF32x4Reg
        | SelectedInstructionKind::PackedBitSelectI16x8Reg => {
            if let [source, _, _, destination] = instruction.operands.as_slice()
                && source.virtual_register != destination.virtual_register
            {
                rows.push(CopyAffinity {
                    block: block_id,
                    instruction: instruction.id,
                    source: source.virtual_register,
                    destination: destination.virtual_register,
                });
            }
        }
        SelectedInstructionKind::NearestIeeeFloatArithmetic { .. }
        | SelectedInstructionKind::ScalarFloatBinaryReg { .. }
        | SelectedInstructionKind::ScalarFloatUnaryReg { .. }
        | SelectedInstructionKind::ScalarFloatCompareReg { .. }
        | SelectedInstructionKind::ScalarFloatCompareFlags { .. }
        | SelectedInstructionKind::FloatResultPolicy { .. }
        | SelectedInstructionKind::PackedAesEncryptRound
        | SelectedInstructionKind::PackedAesEncryptLastRound
        | SelectedInstructionKind::PackedAesDecryptRound
        | SelectedInstructionKind::PackedAesDecryptLastRound
        | SelectedInstructionKind::PackedSha256Message1
        | SelectedInstructionKind::PackedSha256Message2
        | SelectedInstructionKind::PackedIntegerBinary512 { .. }
        | SelectedInstructionKind::PackedIntegerUnary512 { .. }
        | SelectedInstructionKind::PackedWidenU8x32ToI16x32Reg
        | SelectedInstructionKind::PackedBroadcastGpr512 { .. }
        | SelectedInstructionKind::PackedAddF32x16
        | SelectedInstructionKind::PackedMulF32x16
        | SelectedInstructionKind::PackedSha256Rounds2
        | SelectedInstructionKind::PackedCmpEqU8x16
        | SelectedInstructionKind::PackedMovemaskU8x16
        | SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4
        | SelectedInstructionKind::PackedMaterializeZero
        | SelectedInstructionKind::PackedFromGpr64ZeroExtend
        | SelectedInstructionKind::PackedBroadcastGpr { .. }
        | SelectedInstructionKind::PackedToGpr64
        | SelectedInstructionKind::PackedHighToGpr64
        | SelectedInstructionKind::PackedLaneToGpr { .. }
        | SelectedInstructionKind::PackedMovemaskU8x16Reg
        | SelectedInstructionKind::PackedMovemaskU8x32Reg
        | SelectedInstructionKind::PackedMovemaskU32x4Reg
        | SelectedInstructionKind::PackedMovemaskU64x2Reg
        | SelectedInstructionKind::MaterializeScalarFloatImmediate { .. }
        | SelectedInstructionKind::PackedFromGpr64Pair
        | SelectedInstructionKind::PackedAddI16x8Reg
        | SelectedInstructionKind::PackedSubI16x8Reg
        | SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg
        | SelectedInstructionKind::PackedWidenHighU8x16ToI16x8Reg
        | SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg
        | SelectedInstructionKind::PackedAddU8x16Reg
        | SelectedInstructionKind::PackedMinI16x8Reg
        | SelectedInstructionKind::PackedCmpGtI16x8Reg
        | SelectedInstructionKind::PackedBitAndI16x8Reg
        | SelectedInstructionKind::PackedBitAndNotI16x8Reg
        | SelectedInstructionKind::PackedAddU32x4Reg
        | SelectedInstructionKind::PackedUdotU8x16ToU32x4Reg
        | SelectedInstructionKind::PackedBitXorU64x2Reg
        | SelectedInstructionKind::PackedClmulStepU64x2Reg
        | SelectedInstructionKind::PackedClmulProductU64x2Reg { .. }
        | SelectedInstructionKind::PackedUnaryRoundReg { .. }
        | SelectedInstructionKind::PackedBinaryRoundReg { .. }
        | SelectedInstructionKind::PackedTernaryRoundReg { .. }
        | SelectedInstructionKind::PackedClmulXorU64x2Reg
        | SelectedInstructionKind::PackedAddF32x4Reg
        | SelectedInstructionKind::PackedSubF32x4Reg
        | SelectedInstructionKind::PackedMulF32x4Reg
        | SelectedInstructionKind::PackedAbsDiffI16x8Reg
        | SelectedInstructionKind::PackedDifferenceReg { .. }
        | SelectedInstructionKind::PackedMulI16x8Reg
        | SelectedInstructionKind::PackedSanitizeTblIndicesU8x16Reg
        | SelectedInstructionKind::PackedBitOrU8x16Reg
        | SelectedInstructionKind::PackedMulI32x4Reg
        | SelectedInstructionKind::PackedWidenI16x4ToI32x4Reg
        | SelectedInstructionKind::PackedNarrowI32x4ToI16x4SaturatingReg
        | SelectedInstructionKind::PackedNarrowI32x4ToI16x4WrappingReg
        | SelectedInstructionKind::PackedSubI32x4Reg
        | SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg
        | SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg
        | SelectedInstructionKind::PackedWidenDupU8x4ToI16x8Reg
        | SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg
        | SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg
        | SelectedInstructionKind::PackedCmpEqU8x16Reg
        | SelectedInstructionKind::PackedCmpGtI8x16Reg
        | SelectedInstructionKind::PackedBitAndU8x16Reg
        | SelectedInstructionKind::PackedBitAndU32x4Reg
        | SelectedInstructionKind::PackedBitAndNotU32x4Reg
        | SelectedInstructionKind::PackedBitXorU32x4Reg
        | SelectedInstructionKind::PackedBitOrU32x4Reg
        | SelectedInstructionKind::PackedSubU8x16Reg
        | SelectedInstructionKind::PackedMinU8x16Reg
        | SelectedInstructionKind::PackedMaxU8x16Reg
        | SelectedInstructionKind::PackedCmpEqU32x4Reg
        | SelectedInstructionKind::PackedCmpGtI32x4Reg
        | SelectedInstructionKind::PackedDivF32x4Reg
        | SelectedInstructionKind::PackedAddF64x2Reg
        | SelectedInstructionKind::PackedSubF64x2Reg
        | SelectedInstructionKind::PackedMulF64x2Reg
        | SelectedInstructionKind::PackedDivF64x2Reg
        | SelectedInstructionKind::PackedMinF32x4Reg
        | SelectedInstructionKind::PackedMaxF32x4Reg
        | SelectedInstructionKind::PackedMinF64x2Reg
        | SelectedInstructionKind::PackedMaxF64x2Reg
        | SelectedInstructionKind::PackedNegF32x4Reg
        | SelectedInstructionKind::PackedCmpEqF32x4Reg
        | SelectedInstructionKind::PackedCmpLtF32x4Reg
        | SelectedInstructionKind::PackedCmpLeF32x4Reg
        | SelectedInstructionKind::PackedCmpEqF64x2Reg
        | SelectedInstructionKind::PackedCmpLtF64x2Reg
        | SelectedInstructionKind::PackedCmpLeF64x2Reg
        | SelectedInstructionKind::PackedMulHighI16x8Reg
        | SelectedInstructionKind::PackedMulHighRoundScaleI16x8Reg
        | SelectedInstructionKind::PackedMulHighRoundScaleI16x8RawReg
        | SelectedInstructionKind::PackedAddU64x2Reg
        | SelectedInstructionKind::PackedSubU64x2Reg
        | SelectedInstructionKind::PackedMaxI16x8Reg
        | SelectedInstructionKind::PackedCmpEqI16x8Reg
        | SelectedInstructionKind::PackedSaturatingAddU8x16Reg
        | SelectedInstructionKind::PackedSaturatingSubU8x16Reg
        | SelectedInstructionKind::PackedSaturatingAddI8x16Reg
        | SelectedInstructionKind::PackedSaturatingSubI8x16Reg
        | SelectedInstructionKind::PackedSaturatingAddI16x8Reg
        | SelectedInstructionKind::PackedSaturatingSubI16x8Reg
        | SelectedInstructionKind::PackedSaturatingAddU16x8Reg
        | SelectedInstructionKind::PackedSaturatingSubU16x8Reg
        | SelectedInstructionKind::PackedMinI8x16Reg
        | SelectedInstructionKind::PackedMaxI8x16Reg
        | SelectedInstructionKind::PackedMinU16x8Reg
        | SelectedInstructionKind::PackedMaxU16x8Reg
        | SelectedInstructionKind::PackedMinI32x4Reg
        | SelectedInstructionKind::PackedMaxI32x4Reg
        | SelectedInstructionKind::PackedMinU32x4Reg
        | SelectedInstructionKind::PackedMaxU32x4Reg
        | SelectedInstructionKind::PackedAvgU8x16Reg
        | SelectedInstructionKind::PackedAvgU16x8Reg
        | SelectedInstructionKind::PackedMulHighU16x8Reg
        | SelectedInstructionKind::PackedMulAddWordsToI32x4Reg
        | SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8Reg
        | SelectedInstructionKind::PackedCmpEqU64x2Reg
        | SelectedInstructionKind::PackedCmpGtI64x2Reg
        | SelectedInstructionKind::PackedAbsI16x8Reg
        | SelectedInstructionKind::PackedAbsI8x16Reg
        | SelectedInstructionKind::PackedAbsI32x4Reg
        | SelectedInstructionKind::PackedSqrtF32x4Reg
        | SelectedInstructionKind::PackedSqrtF64x2Reg
        | SelectedInstructionKind::PackedConvertI32x4ToF32x4Reg
        | SelectedInstructionKind::PackedConvertF16x4ToF32x4Reg
        | SelectedInstructionKind::PackedConvertF32x4ToF16x4Reg
        | SelectedInstructionKind::PackedConvertF32x4ToI32x4SaturatingReg
        | SelectedInstructionKind::VZeroUpper
        | SelectedInstructionKind::PackedMaterializeZero256
        | SelectedInstructionKind::PackedMaterializeZero512
        | SelectedInstructionKind::PackedBroadcastGpr256 { .. }
        | SelectedInstructionKind::PackedBroadcastLoad64To256 { .. }
        | SelectedInstructionKind::PackedBroadcastLoad128To256 { .. }
        | SelectedInstructionKind::PackedSplatF32x8Reg
        | SelectedInstructionKind::PackedAddF32x8Reg
        | SelectedInstructionKind::PackedSubF32x8Reg
        | SelectedInstructionKind::PackedMulF32x8Reg
        | SelectedInstructionKind::PackedSdotAddI8x32ToI32x8Reg { .. }
        | SelectedInstructionKind::PackedUsdotAddU8I8x32ToI32x8Reg
        | SelectedInstructionKind::PackedAvxVnniDotAddU8I8x32Reg { .. }
        | SelectedInstructionKind::PackedConvertF16x8ToF32x8Reg
        | SelectedInstructionKind::PackedConvertF32x8ToF16x8Reg
        | SelectedInstructionKind::PackedHsumF32x8ToF32Reg
        | SelectedInstructionKind::PackedAddI16x16Reg
        | SelectedInstructionKind::PackedSubI16x16Reg
        | SelectedInstructionKind::PackedMaddI16x16ToI32x8Reg
        | SelectedInstructionKind::PackedAddI32x8Reg
        | SelectedInstructionKind::PackedSubI32x8Reg
        | SelectedInstructionKind::PackedMulI32x8Reg
        | SelectedInstructionKind::PackedPackI32x8ToI16x16Reg
        | SelectedInstructionKind::PackedNarrowI16x16ToU8x32Reg
        | SelectedInstructionKind::PackedMinI32x8Reg
        | SelectedInstructionKind::PackedMaxI32x8Reg
        | SelectedInstructionKind::PackedMinI16x16Reg
        | SelectedInstructionKind::PackedMaxI16x16Reg
        | SelectedInstructionKind::PackedMinF32x8Reg
        | SelectedInstructionKind::PackedMaxF32x8Reg
        | SelectedInstructionKind::PackedConvertF32x8ToI32x8SaturatingReg
        | SelectedInstructionKind::PackedConvertI32x8ToF32x8Reg
        | SelectedInstructionKind::PackedCmpGtI16x16Reg
        | SelectedInstructionKind::PackedCmpF32x8Reg { .. }
        | SelectedInstructionKind::PackedAndNotU8x32Reg
        | SelectedInstructionKind::PackedAbsDiffI16x16Reg
        | SelectedInstructionKind::PackedWidenU8x16ToI16x16Reg
        | SelectedInstructionKind::PackedWidenI16x8ToI32x8Reg
        | SelectedInstructionKind::PackedAddU8x32Reg
        | SelectedInstructionKind::PackedSubU8x32Reg
        | SelectedInstructionKind::PackedSaturatingAddU8x32Reg
        | SelectedInstructionKind::PackedSaturatingSubU8x32Reg
        | SelectedInstructionKind::PackedSaturatingAddI16x16Reg
        | SelectedInstructionKind::PackedSaturatingSubI16x16Reg
        | SelectedInstructionKind::PackedXorU8x32Reg
        | SelectedInstructionKind::PackedAndU8x32Reg
        | SelectedInstructionKind::PackedOrU8x32Reg
        | SelectedInstructionKind::PackedSaturatingAddI8x32Reg
        | SelectedInstructionKind::PackedSaturatingAddU16x16Reg
        | SelectedInstructionKind::PackedSaturatingSubU16x16Reg
        | SelectedInstructionKind::PackedCmpEqI16x16Reg
        | SelectedInstructionKind::PackedAddI64x4Reg
        | SelectedInstructionKind::PackedSubI64x4Reg
        | SelectedInstructionKind::PackedCmpEqI64x4Reg
        | SelectedInstructionKind::PackedCmpGtI64x4Reg
        | SelectedInstructionKind::PackedSaturatingSubI8x32Reg
        | SelectedInstructionKind::PackedMinI8x32Reg
        | SelectedInstructionKind::PackedMaxI8x32Reg
        | SelectedInstructionKind::PackedCmpGtI8x32Reg
        | SelectedInstructionKind::PackedMinU8x32Reg
        | SelectedInstructionKind::PackedMaxU8x32Reg
        | SelectedInstructionKind::PackedEqualU8x32Reg
        | SelectedInstructionKind::PackedUnpackLowWordsI16x16Reg
        | SelectedInstructionKind::PackedUnpackHighWordsI16x16Reg
        | SelectedInstructionKind::PackedPackInLanesI32x8ToI16x16Reg
        | SelectedInstructionKind::PackedUnpackLowDoublewordsI16x16Reg
        | SelectedInstructionKind::PackedUnpackHighDoublewordsI16x16Reg
        | SelectedInstructionKind::PackedUnpackLowQuadwordsI16x16Reg
        | SelectedInstructionKind::PackedUnpackHighQuadwordsI16x16Reg
        | SelectedInstructionKind::PackedNarrowPairInLanesI16x16ToU8x32Reg
        | SelectedInstructionKind::PackedWidenLowInLanesU8x32Reg
        | SelectedInstructionKind::PackedWidenHighInLanesU8x32Reg
        | SelectedInstructionKind::PackedMulI16x16Reg
        | SelectedInstructionKind::PackedMulHighI16x16Reg
        | SelectedInstructionKind::PackedMulHighRoundScaleI16x16Reg
        | SelectedInstructionKind::PackedMulHighRoundScaleI16x16RawReg
        | SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x16Reg
        | SelectedInstructionKind::PackedWidenU8x8ToI32x8Reg
        | SelectedInstructionKind::PackedUnpackLowBytesU8x32Reg
        | SelectedInstructionKind::PackedUnpackHighBytesU8x32Reg
        | SelectedInstructionKind::PackedUnpackLowBytesU8x16Reg
        | SelectedInstructionKind::PackedUnpackHighBytesU8x16Reg
        | SelectedInstructionKind::PackedConcatU8x8Reg
        | SelectedInstructionKind::PackedWidenAddU8x8ToI16x8Reg
        | SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8Reg
        | SelectedInstructionKind::PackedWidenMulU8x8ToU16x8Reg
        | SelectedInstructionKind::PackedWidenMulHighU8x16ToU16x8Reg
        | SelectedInstructionKind::PackedWidenMulI16x4ToI32x4Reg
        | SelectedInstructionKind::PackedWidenMulHighI16x8ToI32x4Reg
        | SelectedInstructionKind::PackedWidenMulI32x2ToI64x2Reg
        | SelectedInstructionKind::PackedWidenMulHighI32x4ToI64x2Reg
        | SelectedInstructionKind::PackedWidenMulU32x2ToU64x2Reg
        | SelectedInstructionKind::PackedWidenMulHighU32x4ToU64x2Reg
        | SelectedInstructionKind::PackedCmpGeU16x8Reg
        | SelectedInstructionKind::PackedCmpGtU16x8Reg
        | SelectedInstructionKind::PackedSubHalvingU16x8Reg
        | SelectedInstructionKind::PackedSseBinary128Reg { .. }
        | SelectedInstructionKind::PackedSseUnary128Reg { .. }
        | SelectedInstructionKind::PackedSseMaterializeZero
        | SelectedInstructionKind::PackedSadU8x32Reg
        | SelectedInstructionKind::PackedAbsI8x32Reg
        | SelectedInstructionKind::PackedAbsI16x16Reg
        | SelectedInstructionKind::PackedAbsI32x8Reg
        | SelectedInstructionKind::PackedMinU16x16Reg
        | SelectedInstructionKind::PackedMaxU16x16Reg
        | SelectedInstructionKind::PackedMinU32x8Reg
        | SelectedInstructionKind::PackedMaxU32x8Reg
        | SelectedInstructionKind::PackedAbsF32x4Reg
        | SelectedInstructionKind::PackedAbsF64x2Reg
        | SelectedInstructionKind::PackedNegF64x2Reg
        | SelectedInstructionKind::PackedReduceIntReg { .. }
        | SelectedInstructionKind::PackedReduceFloatReg { .. }
        | SelectedInstructionKind::MaterializeI64 { .. }
        | SelectedInstructionKind::Float32ToBits
        | SelectedInstructionKind::Float64ToBits
        | SelectedInstructionKind::BitsToFloat32
        | SelectedInstructionKind::BitsToFloat64
        | SelectedInstructionKind::SaveFloatingControl { .. }
        | SelectedInstructionKind::RestoreFloatingControl { .. }
        | selected_instructions::selected_instruction_family!(packed_memory)
        | selected_instructions::selected_instruction_family!(packed_shifts)
        | selected_instructions::selected_instruction_family!(packed_permutation)
        | selected_instructions::selected_instruction_family!(system)
        | selected_instructions::selected_instruction_family!(byte_sequence)
        | selected_instructions::selected_instruction_family!(frame_access)
        | selected_instructions::selected_instruction_family!(memory)
        | selected_instructions::selected_instruction_family!(branch)
        | selected_instructions::selected_instruction_family!(call_return)
        | selected_instructions::selected_instruction_family!(comparison)
        | selected_instructions::selected_instruction_family!(bit_count)
        | selected_instructions::selected_instruction_family!(shift)
        | selected_instructions::selected_instruction_family!(extension)
        | selected_instructions::selected_instruction_family!(bitwise)
        | selected_instructions::selected_instruction_family!(division)
        | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
    }
    Ok(())
}

pub(super) fn finalize_affinities(rows: &mut [CopyAffinity]) {
    if rows.windows(2).any(|pair| pair[0] > pair[1]) {
        rows.sort_unstable();
    }
}

pub(super) fn derive(
    function_index: usize,
    selected: &SelectedFunction,
) -> Result<Vec<CopyAffinity>, LiveRangeError> {
    let mut rows = Vec::new();
    for (block_index, block) in selected.blocks.iter().enumerate() {
        if let Some((block_affinities, has_malformed_copy)) =
            selected.blocks.block_copy_affinities(block_index)
        {
            if has_malformed_copy {
                return Err(LiveRangeError::FunctionMismatch {
                    function: function_index,
                });
            }
            rows.extend_from_slice(block_affinities);
            continue;
        }
        for instruction in &block.instructions {
            push_instruction_affinity(function_index, block.id, instruction, &mut rows)?;
        }
    }
    finalize_affinities(&mut rows);
    Ok(rows)
}
