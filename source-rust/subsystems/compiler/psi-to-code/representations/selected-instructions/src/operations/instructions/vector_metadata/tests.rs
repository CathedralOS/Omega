use super::super::*;
use SelectedInstructionKind::*;

fn check(
    instructions: &[SelectedInstructionKind],
    width_bits: VectorWidthBits,
    memory_role: VectorMemoryRole,
    requires_avx512: bool,
) {
    for instruction in instructions {
        assert_eq!(
            instruction.vector_metadata(),
            Some(VectorOpMetadata {
                width_bits,
                memory_role,
                requires_avx512
            }),
            "{instruction:?}"
        );
        match memory_role {
            VectorMemoryRole::Load | VectorMemoryRole::FrameLoad => assert_eq!(
                instruction.memory_effect(),
                MemoryEffect::Read,
                "{instruction:?}"
            ),
            VectorMemoryRole::Store | VectorMemoryRole::FrameStore => assert_eq!(
                instruction.memory_effect(),
                MemoryEffect::Write,
                "{instruction:?}"
            ),
            VectorMemoryRole::None => {
                assert!(
                    !matches!(
                        instruction.memory_effect(),
                        MemoryEffect::Read | MemoryEffect::CallOrBarrier
                    ),
                    "{instruction:?}"
                );
            }
        }
    }
}

#[test]
fn scalar_and_variable_width_operations_have_no_vector_descriptor() {
    for instruction in [
        CopyI64,
        CopyFloat64,
        VectorCopyBytes,
        VectorZeroBytes,
        VZeroUpper,
    ] {
        assert_eq!(instruction.vector_metadata(), None);
    }
}

#[test]
fn optional_high_register_support_is_distinct_from_required_evex() {
    use target::X86TargetFeature;
    for instruction in [
        PackedLoad128 { byte_offset: 0 },
        PackedCopy256Reg,
        PackedInsertHigh256Of512Reg,
    ] {
        assert_eq!(
            instruction.evex_vl_requirement(),
            Some(X86TargetFeature::Avx512vl)
        );
        assert_eq!(
            instruction.vector_metadata().unwrap().requires_avx512,
            instruction == PackedInsertHigh256Of512Reg
        );
    }
    assert_eq!(PackedLoad512 { byte_offset: 0 }.evex_vl_requirement(), None);
}

#[test]
fn packed_64_forms() {
    check(
        &[
            PackedLoadI16x4ZeroExtend,
            PackedLoad64ZeroExtend { byte_offset: 0 },
            PackedLoad64ZeroExtendIndexed {
                byte_offset: 0,
                scale: 1,
            },
        ],
        VectorWidthBits::Bits64,
        VectorMemoryRole::Load,
        false,
    );
    check(
        &[
            PackedInterleave4U8x8,
            PackedBroadcastGpr {
                lane_bytes: 4,
                half_width: true,
            },
        ],
        VectorWidthBits::Bits64,
        VectorMemoryRole::None,
        false,
    );
    check(
        &[
            PackedStore64 { byte_offset: 0 },
            PackedStore64Indexed {
                byte_offset: 0,
                scale: 1,
            },
            PackedInterleave4U8x8RegsToMem,
        ],
        VectorWidthBits::Bits64,
        VectorMemoryRole::Store,
        false,
    );
}

#[test]
fn packed_128_forms() {
    let slot = crate::FrameStorageSlotId::Local(crate::LocalStorageSlotId::Spill {
        register: crate::VirtualRegisterId(0),
    });
    check(
        &[
            PackedAddI16x8,
            PackedSubI16x8,
            PackedShuffleI16x8 {
                lanes: [0, 1, 2, 3, 4, 5, 6, 7],
            },
            PackedShuffleGeneralI16x8 {
                lanes: [0, 1, 2, 3, 4, 5, 6, 7],
            },
            PackedShiftRightArithmeticI16x8 { count: 1 },
            PackedWidenU8x8ToI16x8,
            PackedNarrowI16x8ToU8x8Saturating,
            PackedWidenU8x4ToI16x8,
            PackedNarrowI16x8ToU8x4Saturating,
            PackedAddU8x16,
            PackedMinI16x8,
            PackedCmpGtI16x8,
            PackedBitAndI16x8,
            PackedBitAndNotI16x8,
            PackedAddU32x4,
            PackedUdotU8x16ToU32x4,
            PackedBitXorU64x2,
            PackedClmulStepU64x2,
            PackedAesEncryptRound,
            PackedAesEncryptLastRound,
            PackedAesDecryptRound,
            PackedAesDecryptLastRound,
            PackedSha256Message1,
            PackedSha256Message2,
            PackedAddF32x4,
            PackedSubF32x4,
            PackedMulF32x4,
            PackedFmaF32x4,
            PackedSha256Rounds2,
            PackedFmaF64x2,
            PackedTableLookup2U8x16,
            PackedAbsDiffI16x8,
            PackedMulI16x8,
            PackedTblU8x16,
            PackedBitOrU8x16,
            PackedMulI32x4,
            PackedShiftRightArithmeticI32x4 { count: 1 },
            PackedWidenI16x4ToI32x4,
            PackedNarrowI32x4ToI16x4Saturating,
            PackedSubI32x4,
            PackedPackI32x4PairToI16x8Saturating,
            PackedDeinterleave3U8x16,
            PackedInterleave3U8x16,
            PackedDeinterleave4U8x16,
            PackedInterleave4U8x16,
            PackedConcatU8x8,
            PackedWidenAddU8x8ToI16x8,
            PackedWidenAddLowU8x16ToI16x8,
            PackedWidenAddHighU8x16ToI16x8,
            PackedNarrowPairI16x8ToU8x16Saturating,
            PackedWidenDupU8x4ToI16x8,
            PackedRoundingShiftRightArithmeticI32x4 { count: 1 },
            PackedWidenLowI16x8ToI32x4,
            PackedWidenHighI16x8ToI32x4,
            PackedCmpEqU8x16,
            PackedCmpGtI8x16,
            PackedBitAndU8x16,
            PackedMovemaskU8x16,
            PackedMovemaskU32x4,
            PackedMovemaskU64x2,
            PackedShiftLeftU32x4 { count: 1 },
            PackedShiftRightLogicalU32x4 { count: 1 },
            PackedShiftLeftI16x8 { count: 1 },
            PackedShiftRightLogicalI16x8 { count: 1 },
            PackedShiftLeftU64x2 { count: 1 },
            PackedShiftRightLogicalU64x2 { count: 1 },
            PackedShiftLeftBytesU8x16 { count: 1 },
            PackedShiftRightBytesU8x16 { count: 1 },
            PackedAlignRightBytesU8x16 { count: 1 },
            PackedShuffleU32x4 { control: 1 },
            PackedBitAndU32x4,
            PackedBitAndNotU32x4,
            PackedBitXorU32x4,
            PackedBitOrU32x4,
            PackedSubU8x16,
            PackedMinU8x16,
            PackedMaxU8x16,
            PackedCmpEqU32x4,
            PackedCmpGtI32x4,
            PackedDivF32x4,
            PackedAddF64x2,
            PackedSubF64x2,
            PackedMulF64x2,
            PackedDivF64x2,
            PackedMinF32x4,
            PackedMaxF32x4,
            PackedMinF64x2,
            PackedMaxF64x2,
            PackedNegF32x4,
            PackedBitSelectF32x4,
            PackedCmpEqF32x4,
            PackedCmpLtF32x4,
            PackedCmpLeF32x4,
            PackedCmpEqF64x2,
            PackedCmpLtF64x2,
            PackedCmpLeF64x2,
            PackedMulHighI16x8,
            PackedMulHighRoundScaleI16x8,
            PackedAddU64x2,
            PackedSubU64x2,
            PackedMaxI16x8,
            PackedCmpEqI16x8,
            PackedSaturatingAddU8x16,
            PackedSaturatingSubU8x16,
            PackedSaturatingAddI8x16,
            PackedSaturatingSubI8x16,
            PackedSaturatingAddI16x8,
            PackedSaturatingSubI16x8,
            PackedSaturatingAddU16x8,
            PackedSaturatingSubU16x8,
            PackedMinI8x16,
            PackedMaxI8x16,
            PackedMinU16x8,
            PackedMaxU16x8,
            PackedMinI32x4,
            PackedMaxI32x4,
            PackedMinU32x4,
            PackedMaxU32x4,
            PackedAvgU8x16,
            PackedAvgU16x8,
            PackedMulHighU16x8,
            PackedMulAddWordsToI32x4,
            PackedMulAddBytesU8I8SatToI16x8,
            PackedCmpEqU64x2,
            PackedCmpGtI64x2,
            PackedAbsI16x8,
            PackedAbsI8x16,
            PackedAbsI32x4,
            PackedSqrtF32x4,
            PackedSqrtF64x2,
            PackedConvertI32x4ToF32x4,
            PackedConvertF32x4ToI32x4Saturating,
            PackedUdotAddU8x16ToU32x4,
            PackedSdotAddI8x16ToI32x4,
            PackedUsdotAddU8I8x16ToI32x4,
            PackedMaterializeZero,
            PackedFromGpr64ZeroExtend,
            PackedToGpr64,
            PackedHighToGpr64,
            PackedLaneToGpr {
                lane_bytes: 2,
                lane_index: 7,
                sign_extend: true,
            },
            PackedMovemaskU8x16Reg,
            PackedMovemaskU32x4Reg,
            PackedMovemaskU64x2Reg,
            Float64ToVector128,
            Vector128ToFloat64,
            PackedFromGpr64Pair,
            PackedAddI16x8Reg,
            PackedSubI16x8Reg,
            PackedShiftRightArithmeticI16x8Reg { count: 1 },
            PackedShuffleI16x8Reg {
                lanes: [0, 1, 2, 3, 4, 5, 6, 7],
            },
            PackedWidenU8x8ToI16x8Reg,
            PackedWidenHighU8x16ToI16x8Reg,
            PackedNarrowI16x8ToU8x8SaturatingReg,
            PackedAddU8x16Reg,
            PackedMinI16x8Reg,
            PackedCmpGtI16x8Reg,
            PackedBitAndI16x8Reg,
            PackedBitAndNotI16x8Reg,
            PackedAddU32x4Reg,
            PackedUdotU8x16ToU32x4Reg,
            PackedBitXorU64x2Reg,
            PackedClmulStepU64x2Reg,
            PackedClmulXorU64x2Reg,
            PackedAddF32x4Reg,
            PackedSubF32x4Reg,
            PackedMulF32x4Reg,
            PackedFmaF32x4Reg,
            PackedFmaF64x2Reg,
            PackedTableLookup2U8x16Reg,
            PackedAbsDiffI16x8Reg,
            PackedDifferenceReg {
                op: PackedDifferenceOp::AbsDiffU8x16,
            },
            PackedBitSelectI16x8Reg,
            PackedMulI16x8Reg,
            PackedTblU8x16Reg,
            PackedSanitizeTblIndicesU8x16Reg,
            PackedTblU8x16RawReg,
            PackedBitOrU8x16Reg,
            PackedMulI32x4Reg,
            PackedShiftRightArithmeticI32x4Reg { count: 1 },
            PackedWidenI16x4ToI32x4Reg,
            PackedNarrowI32x4ToI16x4SaturatingReg,
            PackedNarrowI32x4ToI16x4WrappingReg,
            PackedSubI32x4Reg,
            PackedPackI32x4PairToI16x8SaturatingReg,
            PackedNarrowPairI16x8ToU8x16SaturatingReg,
            PackedWidenDupU8x4ToI16x8Reg,
            PackedRoundingShiftRightArithmeticI32x4Reg { count: 1 },
            PackedWidenLowI16x8ToI32x4Reg,
            PackedWidenHighI16x8ToI32x4Reg,
            PackedCmpEqU8x16Reg,
            PackedCmpGtI8x16Reg,
            PackedBitAndU8x16Reg,
            PackedVexShiftLeftU32x4Reg { count: 1 },
            PackedVexShiftRightArithmeticI32x4Reg { count: 1 },
            PackedShiftLeftU32x4Reg { count: 1 },
            PackedShiftRightLogicalU32x4Reg { count: 1 },
            PackedShiftLeftI16x8Reg { count: 1 },
            PackedShiftRightLogicalI16x8Reg { count: 1 },
            PackedShiftLeftU64x2Reg { count: 1 },
            PackedShiftRightLogicalU64x2Reg { count: 1 },
            PackedShiftLeftBytesU8x16Reg { count: 1 },
            PackedShiftRightBytesU8x16Reg { count: 1 },
            PackedAlignRightBytesU8x16Reg { count: 1 },
            PackedShuffleU32x4Reg { control: 1 },
            PackedBitAndU32x4Reg,
            PackedBitAndNotU32x4Reg,
            PackedBitXorU32x4Reg,
            PackedBitOrU32x4Reg,
            PackedSubU8x16Reg,
            PackedMinU8x16Reg,
            PackedMaxU8x16Reg,
            PackedCmpEqU32x4Reg,
            PackedCmpGtI32x4Reg,
            PackedDivF32x4Reg,
            PackedAddF64x2Reg,
            PackedSubF64x2Reg,
            PackedMulF64x2Reg,
            PackedDivF64x2Reg,
            PackedMinF32x4Reg,
            PackedMaxF32x4Reg,
            PackedMinF64x2Reg,
            PackedMaxF64x2Reg,
            PackedNegF32x4Reg,
            PackedBitSelectF32x4Reg,
            PackedCmpEqF32x4Reg,
            PackedCmpLtF32x4Reg,
            PackedCmpLeF32x4Reg,
            PackedCmpEqF64x2Reg,
            PackedCmpLtF64x2Reg,
            PackedCmpLeF64x2Reg,
            PackedMulHighI16x8Reg,
            PackedMulHighRoundScaleI16x8Reg,
            PackedMulHighRoundScaleI16x8RawReg,
            PackedAddU64x2Reg,
            PackedSubU64x2Reg,
            PackedMaxI16x8Reg,
            PackedCmpEqI16x8Reg,
            PackedSaturatingAddU8x16Reg,
            PackedSaturatingSubU8x16Reg,
            PackedSaturatingAddI8x16Reg,
            PackedSaturatingSubI8x16Reg,
            PackedSaturatingAddI16x8Reg,
            PackedSaturatingSubI16x8Reg,
            PackedSaturatingAddU16x8Reg,
            PackedSaturatingSubU16x8Reg,
            PackedMinI8x16Reg,
            PackedMaxI8x16Reg,
            PackedMinU16x8Reg,
            PackedMaxU16x8Reg,
            PackedMinI32x4Reg,
            PackedMaxI32x4Reg,
            PackedMinU32x4Reg,
            PackedMaxU32x4Reg,
            PackedAvgU8x16Reg,
            PackedAvgU16x8Reg,
            PackedMulHighU16x8Reg,
            PackedMulAddWordsToI32x4Reg,
            PackedMulAddBytesU8I8SatToI16x8Reg,
            PackedCmpEqU64x2Reg,
            PackedCmpGtI64x2Reg,
            PackedAbsI16x8Reg,
            PackedAbsI8x16Reg,
            PackedAbsI32x4Reg,
            PackedSqrtF32x4Reg,
            PackedSqrtF64x2Reg,
            PackedConvertI32x4ToF32x4Reg,
            PackedConvertF16x4ToF32x4Reg,
            PackedConvertF32x4ToF16x4Reg,
            PackedConvertF32x4ToI32x4SaturatingReg,
            PackedMulAddI32x4Reg,
            PackedMulSubI32x4Reg,
            PackedMulAddI16x8Reg,
            PackedMulSubI16x8Reg,
            PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { count: 1 },
            PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count: 1 },
            PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count: 1 },
            PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: 1 },
            PackedCopy128Reg,
            PackedUnpackLowBytesU8x16Reg,
            PackedUnpackHighBytesU8x16Reg,
            PackedConcatU8x8Reg,
            PackedWidenAddU8x8ToI16x8Reg,
            PackedWidenAddHighU8x16ToI16x8Reg,
            PackedWidenMulU8x8ToU16x8Reg,
            PackedWidenMulHighU8x16ToU16x8Reg,
            PackedWidenMulAddU8x8ToU16x8Reg,
            PackedWidenMulAddHighU8x16ToU16x8Reg,
            PackedWidenMulI16x4ToI32x4Reg,
            PackedWidenMulHighI16x8ToI32x4Reg,
            PackedWidenMulAddI16x4ToI32x4Reg,
            PackedWidenMulAddHighI16x8ToI32x4Reg,
            PackedWidenMulI32x2ToI64x2Reg,
            PackedWidenMulHighI32x4ToI64x2Reg,
            PackedWidenMulU32x2ToU64x2Reg,
            PackedWidenMulHighU32x4ToU64x2Reg,
            PackedWidenMulAddI32x2ToI64x2Reg,
            PackedWidenMulAddHighI32x4ToI64x2Reg,
            PackedWidenMulAddU32x2ToU64x2Reg,
            PackedWidenMulAddHighU32x4ToU64x2Reg,
            PackedUdotAddU8x16ToU32x4Reg,
            PackedSdotAddI8x16ToI32x4Reg,
            PackedUsdotAddU8I8x16ToI32x4Reg,
            PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { count: 1 },
            PackedCmpGeU16x8Reg,
            PackedCmpGtU16x8Reg,
            PackedSubHalvingU16x8Reg,
            PackedShiftLanesI16x8Reg,
            PackedShiftLanesU16x8Reg,
            PackedShiftLeftUniformI16x8Reg,
            PackedVexShiftLeftUniformI16x8Reg,
            PackedSseBinary128Reg {
                operation: SseIntegerOp::AddBytes,
            },
            PackedSseUnary128Reg {
                operation: SseUnaryOp::AbsWords,
            },
            PackedSseMaterializeZero,
            PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: 1 },
            PackedAbsF32x4Reg,
            PackedAbsF64x2Reg,
            PackedNegF64x2Reg,
            PackedReduceIntReg {
                op: PackedIntReduceOp::AddU8x16,
            },
            PackedReduceFloatReg {
                op: PackedFloatReduceOp::SumF32x4,
            },
            PackedShuffleGeneralI16x8Reg {
                lanes: [0, 1, 2, 3, 4, 5, 6, 7],
            },
            PackedBroadcastGpr {
                lane_bytes: 4,
                half_width: false,
            },
        ],
        VectorWidthBits::Bits128,
        VectorMemoryRole::None,
        false,
    );
    check(
        &[
            PackedLoad128 { byte_offset: 0 },
            PackedLoad32ZeroExtend { byte_offset: 0 },
            PackedLoad32ZeroExtendIndexed,
            PackedLoad32ScaledIndexed {
                byte_offset: 0,
                scale: 1,
            },
            PackedLoad128Indexed {
                byte_offset: 0,
                scale: 1,
            },
            PackedLoad128Pair { byte_offset: 0 },
            PackedDeinterleave3U8x16MemToRegs,
            PackedDeinterleave4U8x16MemToRegs,
        ],
        VectorWidthBits::Bits128,
        VectorMemoryRole::Load,
        false,
    );
    check(
        &[
            PackedStore128 { byte_offset: 0 },
            PackedStore32 { byte_offset: 0 },
            PackedStore32Indexed,
            PackedStore128Indexed {
                byte_offset: 0,
                scale: 1,
            },
            PackedStore128Pair {
                byte_offset: 0,
                streaming: false,
            },
            PackedInterleave3U8x16RegsToMem,
            PackedInterleave4U8x16RegsToMem,
        ],
        VectorWidthBits::Bits128,
        VectorMemoryRole::Store,
        false,
    );
    check(
        &[
            PackedLoad128Frame {
                slot,
                byte_offset: 0,
            },
            PackedLoad128FramePair {
                slot,
                byte_offset: 0,
            },
        ],
        VectorWidthBits::Bits128,
        VectorMemoryRole::FrameLoad,
        false,
    );
    check(
        &[
            PackedStore128Frame {
                slot,
                byte_offset: 0,
            },
            PackedStore128FramePair {
                slot,
                byte_offset: 0,
            },
        ],
        VectorWidthBits::Bits128,
        VectorMemoryRole::FrameStore,
        false,
    );
}

#[test]
fn packed_256_forms() {
    let slot = crate::FrameStorageSlotId::Local(crate::LocalStorageSlotId::Spill {
        register: crate::VirtualRegisterId(0),
    });
    check(
        &[
            PackedLoad256Indexed {
                byte_offset: 0,
                scale: 1,
            },
            PackedLoad256 { byte_offset: 0 },
            PackedBroadcastLoad64To256 { byte_offset: 0 },
            PackedBroadcastLoad128To256 { byte_offset: 0 },
        ],
        VectorWidthBits::Bits256,
        VectorMemoryRole::Load,
        false,
    );
    check(
        &[
            PackedStore256Indexed {
                byte_offset: 0,
                scale: 1,
            },
            PackedStore256 { byte_offset: 0 },
        ],
        VectorWidthBits::Bits256,
        VectorMemoryRole::Store,
        false,
    );
    check(
        &[
            PackedMaterializeZero256,
            PackedBroadcastGpr256 { lane_bytes: 4 },
            PackedCopy256Reg,
            PackedSplatF32x8Reg,
            PackedAddF32x8Reg,
            PackedSubF32x8Reg,
            PackedMulF32x8Reg,
            PackedFmaF32x8Reg,
            PackedUsdotAddU8I8x32ToI32x8Reg,
            PackedConvertF16x8ToF32x8Reg,
            PackedConvertF32x8ToF16x8Reg,
            PackedHsumF32x8ToF32Reg,
            PackedAddI16x16Reg,
            PackedSubI16x16Reg,
            PackedMaddI16x16ToI32x8Reg,
            PackedAddI32x8Reg,
            PackedSubI32x8Reg,
            PackedMulI32x8Reg,
            PackedPackI32x8ToI16x16Reg,
            PackedNarrowI16x16ToU8x32Reg,
            PackedSraI16x16Reg { count: 1 },
            PackedSraI32x8Reg { count: 1 },
            PackedSllI32x8Reg { count: 1 },
            PackedMinI32x8Reg,
            PackedMaxI32x8Reg,
            PackedSrlI32x8Reg { count: 1 },
            PackedPermuteVarI32x8Reg,
            PackedMinI16x16Reg,
            PackedMaxI16x16Reg,
            PackedSllI16x16Reg { count: 1 },
            PackedSrlI16x16Reg { count: 1 },
            PackedMovemaskU8x32Reg,
            PackedMinF32x8Reg,
            PackedMaxF32x8Reg,
            PackedConvertF32x8ToI32x8SaturatingReg,
            PackedConvertI32x8ToF32x8Reg,
            PackedCmpGtI16x16Reg,
            PackedCmpF32x8Reg { predicate: 1 },
            PackedAndNotU8x32Reg,
            PackedAbsDiffI16x16Reg,
            PackedWidenU8x16ToI16x16Reg,
            PackedWidenI16x8ToI32x8Reg,
            PackedAddU8x32Reg,
            PackedSubU8x32Reg,
            PackedSaturatingAddU8x32Reg,
            PackedSaturatingSubU8x32Reg,
            PackedSaturatingAddI16x16Reg,
            PackedSaturatingSubI16x16Reg,
            PackedXorU8x32Reg,
            PackedAndU8x32Reg,
            PackedOrU8x32Reg,
            PackedSaturatingAddI8x32Reg,
            PackedSaturatingAddU16x16Reg,
            PackedSaturatingSubU16x16Reg,
            PackedCmpEqI16x16Reg,
            PackedAddI64x4Reg,
            PackedSubI64x4Reg,
            PackedCmpEqI64x4Reg,
            PackedCmpGtI64x4Reg,
            PackedSaturatingSubI8x32Reg,
            PackedMinI8x32Reg,
            PackedMaxI8x32Reg,
            PackedCmpGtI8x32Reg,
            PackedMinU8x32Reg,
            PackedShuffleBytesU8x32Reg,
            PackedMaxU8x32Reg,
            PackedEqualU8x32Reg,
            PackedUnpackLowWordsI16x16Reg,
            PackedUnpackHighWordsI16x16Reg,
            PackedPackInLanesI32x8ToI16x16Reg,
            PackedUnpackLowDoublewordsI16x16Reg,
            PackedUnpackHighDoublewordsI16x16Reg,
            PackedUnpackLowQuadwordsI16x16Reg,
            PackedUnpackHighQuadwordsI16x16Reg,
            PackedNarrowPairInLanesI16x16ToU8x32Reg,
            PackedBlendHalvesI256Reg,
            PackedInsertHigh128Of256Reg,
            PackedExtractLow128Of256Reg,
            PackedExtractHigh128Of256Reg,
            PackedWidenLowInLanesU8x32Reg,
            PackedWidenHighInLanesU8x32Reg,
            PackedMulI16x16Reg,
            PackedMulHighI16x16Reg,
            PackedMulHighRoundScaleI16x16Reg,
            PackedMulHighRoundScaleI16x16RawReg,
            PackedMulAddBytesU8I8SatToI16x16Reg,
            PackedAlignRightBytesU8x32Reg { count: 1 },
            PackedPermute2x128I16x16Reg { imm: 1 },
            PackedWidenU8x8ToI32x8Reg,
            PackedUnpackLowBytesU8x32Reg,
            PackedUnpackHighBytesU8x32Reg,
            PackedSadU8x32Reg,
            PackedAbsI8x32Reg,
            PackedAbsI16x16Reg,
            PackedAbsI32x8Reg,
            PackedMinU16x16Reg,
            PackedMaxU16x16Reg,
            PackedMinU32x8Reg,
            PackedMaxU32x8Reg,
            PackedSdotAddI8x32ToI32x8Reg {
                vnni_encoding: None,
            },
            PackedSdotAddI8x32ToI32x8Reg {
                vnni_encoding: Some(VnniEncoding::Vex),
            },
            PackedAvxVnniDotAddU8I8x32Reg {
                encoding: VnniEncoding::Vex,
            },
        ],
        VectorWidthBits::Bits256,
        VectorMemoryRole::None,
        false,
    );
    check(
        &[PackedLoad256Frame {
            slot,
            byte_offset: 0,
        }],
        VectorWidthBits::Bits256,
        VectorMemoryRole::FrameLoad,
        false,
    );
    check(
        &[PackedStore256Frame {
            slot,
            byte_offset: 0,
        }],
        VectorWidthBits::Bits256,
        VectorMemoryRole::FrameStore,
        false,
    );
    check(
        &[
            PackedSdotAddI8x32ToI32x8Reg {
                vnni_encoding: Some(VnniEncoding::Evex),
            },
            PackedAvxVnniDotAddU8I8x32Reg {
                encoding: VnniEncoding::Evex,
            },
        ],
        VectorWidthBits::Bits256,
        VectorMemoryRole::None,
        true,
    );
}

#[test]
fn packed_512_forms() {
    let slot = crate::FrameStorageSlotId::Local(crate::LocalStorageSlotId::Spill {
        register: crate::VirtualRegisterId(0),
    });
    check(
        &[
            PackedIntegerBinary512 {
                operation: IntegerBinary512::AddByte,
            },
            PackedIntegerUnary512 {
                operation: IntegerUnary512::AbsByte,
            },
            PackedInsertHigh256Of512Reg,
            PackedExtract256Of512Reg {
                high: false,
                linear_pack: false,
            },
            PackedWidenU8x32ToI16x32Reg,
            PackedMaterializeZero512,
            PackedBroadcastGpr512 { lane_bytes: 4 },
            PackedAddF32x16,
            PackedMulF32x16,
            PackedUsdotAddU8I8x64ToI32x16,
            PackedFmaF32x16,
            PackedCopy512Reg,
            PackedExtract256Of512Reg {
                high: true,
                linear_pack: true,
            },
        ],
        VectorWidthBits::Bits512,
        VectorMemoryRole::None,
        true,
    );
    check(
        &[
            PackedLoadInteger512 { lane_bytes: 4 },
            PackedLoad512 { byte_offset: 0 },
        ],
        VectorWidthBits::Bits512,
        VectorMemoryRole::Load,
        true,
    );
    check(
        &[
            PackedStoreInteger512 { lane_bytes: 4 },
            PackedStore512 { byte_offset: 0 },
        ],
        VectorWidthBits::Bits512,
        VectorMemoryRole::Store,
        true,
    );
    check(
        &[PackedLoad512Frame {
            slot,
            byte_offset: 0,
        }],
        VectorWidthBits::Bits512,
        VectorMemoryRole::FrameLoad,
        true,
    );
    check(
        &[PackedStore512Frame {
            slot,
            byte_offset: 0,
        }],
        VectorWidthBits::Bits512,
        VectorMemoryRole::FrameStore,
        true,
    );
}

#[test]
fn ternary_logic_requires_evex_at_every_width() {
    for imm8 in 0..=255 {
        check(
            &[Vpternlogd128 { imm8 }],
            VectorWidthBits::Bits128,
            VectorMemoryRole::None,
            true,
        );
        check(
            &[Vpternlogd256 { imm8 }],
            VectorWidthBits::Bits256,
            VectorMemoryRole::None,
            true,
        );
        check(
            &[Vpternlogd512 { imm8 }],
            VectorWidthBits::Bits512,
            VectorMemoryRole::None,
            true,
        );
    }
}
