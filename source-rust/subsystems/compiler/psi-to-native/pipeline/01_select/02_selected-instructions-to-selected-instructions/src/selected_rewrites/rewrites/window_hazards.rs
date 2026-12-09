use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedInstruction, SelectedInstructionKind,
};
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum UnrosteredReach {
    Private,
    Store,
    Unaccounted,
}

pub(crate) fn unrostered_reach(instruction: &SelectedInstruction) -> UnrosteredReach {
    use SelectedInstructionKind::*;
    match instruction.kind {
        Store64 {
            slot:
                FrameStorageSlotId::Local(
                    LocalStorageSlotId::Spill { .. } | LocalStorageSlotId::Boundary { .. },
                ),
            ..
        }
        | StoreFloat64Frame {
            slot:
                FrameStorageSlotId::Local(
                    LocalStorageSlotId::Spill { .. } | LocalStorageSlotId::Boundary { .. },
                ),
            ..
        }
        | Load8 { .. }
        | Load16 { .. }
        | Load32 { .. }
        | Load64 { .. }
        | Load64Pair { .. }
        | Load8Frame { .. }
        | Load16Frame { .. }
        | Load32Frame { .. }
        | Load64Frame { .. }
        | LoadFloat64Frame { .. }
        | PackedLoad128Frame { .. }
        | Load8Indexed
        | Load16Indexed
        | Load32Indexed
        | Load64Indexed
        | LoadPacked { .. }
        | FrameAddress { .. }
        | AddressOffset { .. }
        | ByteViewAddress
        | AddShiftedLeftI64 { .. }
        | MultiplyAddI64
        | ShiftedAluI64 { .. }
        | CopyI64
        | MaterializeI64 { .. }
        | CompareI64
        | CompareI64Zero
        | CompareI64Immediate { .. }
        | ConditionalCompareI64 { .. }
        | ConditionalCompareI64Immediate { .. }
        | ExactAddI64 { .. }
        | ExactSubtractI64 { .. }
        | ExactMultiplyI64 { .. }
        | ExactAddI64Immediate { .. }
        | ExactSubtractI64Immediate { .. }
        | WrappingSubtractI64Immediate { .. }
        | ShiftLeftI64Immediate { .. }
        | ShiftRightU64Immediate { .. }
        | ShiftRightI64Immediate { .. }
        | RotateRightI64Immediate { .. }
        | BitwiseAndI64Mask { .. }
        | ExtractBitsU64 { .. }
        | WrappingAddI64Immediate { .. }
        | BitwiseAndI64Immediate { .. }
        | BitwiseOrI64Immediate { .. }
        | BitwiseXorI64Immediate { .. }
        | SaturatingAdd { .. }
        | WrappingAddI64
        | WrappingSubtractI64
        | WrappingMultiplyI64
        | SaturatingSubtract { .. }
        | SaturatingDivide { .. }
        | SaturatingRemainder { .. }
        | SaturatingMultiply { .. }
        | ExactDivideU64 { .. }
        | ExactRemainderU64 { .. }
        | WrappingRemainderI64 { .. }
        | WrappingDivideI64 { .. }
        | ExactDivideI64 { .. }
        | ExactRemainderI64 { .. }
        | BitwiseAndI64
        | BitwiseOrI64
        | BitwiseNotI64
        | TrailingZerosU64
        | TrailingZerosU32
        | LeadingZerosU64
        | LeadingZerosU32
        | SwapBytesU64
        | SwapBytesU32
        | BitwiseXorI64
        | ZeroExtendU8
        | ZeroExtendU16
        | ZeroExtendU32
        | SignExtendI8
        | SignExtendI16
        | SignExtendI32
        | Float32ToBits
        | Float64ToBits
        | BitsToFloat32
        | BitsToFloat64
        | MaterializeBooleanEqual
        | MaterializeBooleanU64LessThan
        | MaterializeBooleanI64LessThan
        | MaterializeBooleanU64LessOrEqual
        | MaterializeBooleanI64LessOrEqual
        | PackedLoad128 { .. }
        | PackedLoad64ZeroExtend { .. }
        | PackedLoad32ZeroExtend { .. }
        | PackedLoad32ZeroExtendIndexed
        | PackedLoad128Indexed { .. }
        | PackedLoad128Pair { .. }
        | PackedMaterializeZero
        | PackedFromGpr64ZeroExtend
        | PackedBroadcastGpr { .. }
        | PackedToGpr64
        | PackedHighToGpr64
        | PackedMovemaskU8x16Reg
        | PackedMovemaskU32x4Reg
        | PackedMovemaskU64x2Reg
        | Float64ToVector128
        | Vector128ToFloat64
        | MaterializeScalarFloatImmediate { .. }
        | PackedFromGpr64Pair
        | PackedAddI16x8Reg
        | PackedSubI16x8Reg
        | PackedShiftRightArithmeticI16x8Reg { .. }
        | PackedShuffleI16x8Reg { .. }
        | PackedWidenU8x8ToI16x8Reg
        | PackedNarrowI16x8ToU8x8SaturatingReg
        | PackedAddU8x16Reg
        | PackedMinI16x8Reg
        | PackedCmpGtI16x8Reg
        | PackedBitAndI16x8Reg
        | PackedBitAndNotI16x8Reg
        | PackedAbsI16x8Reg
        | PackedAbsI8x16Reg
        | PackedAbsI32x4Reg
        | PackedSqrtF32x4Reg
        | PackedNegF32x4Reg
        | PackedSqrtF64x2Reg
        | PackedAddU32x4Reg
        | PackedUdotU8x16ToU32x4Reg
        | PackedBitXorU64x2Reg
        | PackedClmulStepU64x2Reg
        | PackedClmulXorU64x2Reg
        | PackedAddF32x4Reg
        | ScalarFloatBinaryReg { .. }
        | ScalarFloatUnaryReg { .. }
        | ScalarFloatCompareReg { .. }
        | ScalarFloatCompareFlags { .. }
        | SelectI64 { .. }
        | CopyFloat64
        | PackedSubF32x4Reg
        | PackedMulF32x4Reg
        | PackedFmaF32x4Reg
        | PackedFmaF64x2Reg
        | PackedBitSelectF32x4Reg
        | PackedTableLookup2U8x16Reg => UnrosteredReach::Private,
        PackedAbsDiffI16x8Reg
        | PackedBitSelectI16x8Reg
        | PackedMulI16x8Reg
        | PackedTblU8x16Reg
        | PackedSanitizeTblIndicesU8x16Reg
        | PackedTblU8x16RawReg
        | PackedAlignRightBytesU8x16Reg { .. }
        | PackedBitOrU8x16Reg
        | PackedCmpEqU8x16Reg
        | PackedCmpGtI8x16Reg
        | PackedBitAndU8x16Reg
        | PackedShiftLeftU32x4Reg { .. }
        | PackedShiftRightLogicalU32x4Reg { .. }
        | PackedShiftLeftI16x8Reg { .. }
        | PackedShiftRightLogicalI16x8Reg { .. }
        | PackedShiftLeftU64x2Reg { .. }
        | PackedShiftRightLogicalU64x2Reg { .. }
        | PackedShiftLeftBytesU8x16Reg { .. }
        | PackedShiftRightBytesU8x16Reg { .. }
        | PackedShuffleU32x4Reg { .. }
        | PackedBitAndU32x4Reg
        | PackedBitAndNotU32x4Reg
        | PackedBitXorU32x4Reg
        | PackedBitOrU32x4Reg
        | PackedSubU8x16Reg
        | PackedMinU8x16Reg
        | PackedMaxU8x16Reg
        | PackedCmpEqU32x4Reg
        | PackedCmpGtI32x4Reg
        | PackedDivF32x4Reg
        | PackedAddF64x2Reg
        | PackedSubF64x2Reg
        | PackedMulF64x2Reg
        | PackedDivF64x2Reg
        | PackedMinF32x4Reg
        | PackedMaxF32x4Reg
        | PackedMinF64x2Reg
        | PackedMaxF64x2Reg
        | PackedCmpEqF32x4Reg
        | PackedCmpLtF32x4Reg
        | PackedCmpLeF32x4Reg
        | PackedCmpEqF64x2Reg
        | PackedCmpLtF64x2Reg
        | PackedCmpLeF64x2Reg
        | PackedMulHighI16x8Reg
        | PackedMulHighRoundScaleI16x8Reg
        | PackedAddU64x2Reg
        | PackedSubU64x2Reg
        | PackedMaxI16x8Reg
        | PackedCmpEqI16x8Reg
        | PackedSaturatingAddU8x16Reg
        | PackedSaturatingSubU8x16Reg
        | PackedSaturatingAddI8x16Reg
        | PackedSaturatingSubI8x16Reg
        | PackedSaturatingAddI16x8Reg
        | PackedSaturatingSubI16x8Reg
        | PackedSaturatingAddU16x8Reg
        | PackedSaturatingSubU16x8Reg
        | PackedMinI8x16Reg
        | PackedMaxI8x16Reg
        | PackedMinU16x8Reg
        | PackedMaxU16x8Reg
        | PackedMinI32x4Reg
        | PackedMaxI32x4Reg
        | PackedMinU32x4Reg
        | PackedMaxU32x4Reg
        | PackedAvgU8x16Reg
        | PackedAvgU16x8Reg
        | PackedMulHighU16x8Reg
        | PackedMulAddWordsToI32x4Reg
        | PackedCmpEqU64x2Reg
        | PackedCmpGtI64x2Reg
        | PackedMulI32x4Reg
        | PackedShiftRightArithmeticI32x4Reg { .. }
        | PackedRoundingShiftRightArithmeticI32x4Reg { .. }
        | PackedWidenI16x4ToI32x4Reg
        | PackedNarrowI32x4ToI16x4SaturatingReg
        | PackedSubI32x4Reg
        | PackedPackI32x4PairToI16x8SaturatingReg
        | PackedNarrowPairI16x8ToU8x16SaturatingReg
        | PackedWidenDupU8x4ToI16x8Reg
        | PackedMulAddI32x4Reg
        | PackedMulAddI16x8Reg
        | PackedMulSubI16x8Reg
        | PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
        | PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { .. }
        | PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
        | PackedCopy128Reg
        | VZeroUpper
        | PackedLoad256 { .. }
        | PackedCopy256Reg
        | PackedSplatF32x8Reg
        | PackedAddF32x8Reg
        | PackedSubF32x8Reg
        | PackedMulF32x8Reg
        | PackedFmaF32x8Reg
        | PackedHsumF32x8ToF32Reg
        | PackedAddI16x16Reg
        | PackedSubI16x16Reg
        | PackedMaddI16x16ToI32x8Reg
        | PackedAddI32x8Reg
        | PackedSubI32x8Reg
        | PackedMulI32x8Reg
        | PackedPackI32x8ToI16x16Reg
        | PackedNarrowI16x16ToU8x32Reg
        | PackedSraI16x16Reg { .. }
        | PackedSraI32x8Reg { .. }
        | PackedWidenU8x16ToI16x16Reg
        | PackedWidenI16x8ToI32x8Reg
        | PackedConcatU8x8Reg
        | PackedWidenAddU8x8ToI16x8Reg
        | PackedWidenAddHighU8x16ToI16x8Reg
        | PackedWidenMulU8x8ToU16x8Reg
        | PackedWidenMulAddU8x8ToU16x8Reg
        | PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. }
        | PackedShuffleGeneralI16x8Reg { .. }
        | PackedDeinterleave3U8x16MemToRegs
        | PackedDeinterleave4U8x16MemToRegs => UnrosteredReach::Private,
        Store { .. }
        | Store64Pair { .. }
        | StorePacked { .. }
        | Store64 { .. }
        | CopyBytes
        | ZeroBytes
        | PackedAddI16x8
        | PackedSubI16x8
        | PackedShuffleI16x8 { .. }
        | PackedShuffleGeneralI16x8 { .. }
        | PackedShiftRightArithmeticI16x8 { .. }
        | PackedWidenU8x8ToI16x8
        | PackedNarrowI16x8ToU8x8Saturating
        | PackedLoadI16x4ZeroExtend
        | PackedWidenU8x4ToI16x8
        | PackedNarrowI16x8ToU8x4Saturating
        | PackedMovemaskU8x16
        | PackedMovemaskU32x4
        | PackedMovemaskU64x2
        | PackedAddU8x16
        | PackedMinI16x8
        | PackedAbsDiffI16x8
        | PackedMulI16x8
        | PackedTblU8x16
        | PackedAlignRightBytesU8x16 { .. }
        | PackedBitOrU8x16
        | PackedCmpEqU8x16
        | PackedCmpGtI8x16
        | PackedBitAndU8x16
        | PackedShiftLeftU32x4 { .. }
        | PackedShiftRightLogicalU32x4 { .. }
        | PackedShiftLeftI16x8 { .. }
        | PackedShiftRightLogicalI16x8 { .. }
        | PackedShiftLeftU64x2 { .. }
        | PackedShiftRightLogicalU64x2 { .. }
        | PackedShiftLeftBytesU8x16 { .. }
        | PackedShiftRightBytesU8x16 { .. }
        | PackedShuffleU32x4 { .. }
        | PackedBitAndU32x4
        | PackedBitAndNotU32x4
        | PackedBitXorU32x4
        | PackedBitOrU32x4
        | PackedSubU8x16
        | PackedMinU8x16
        | PackedMaxU8x16
        | PackedCmpEqU32x4
        | PackedCmpGtI32x4
        | PackedDivF32x4
        | PackedAddF64x2
        | PackedSubF64x2
        | PackedMulF64x2
        | PackedDivF64x2
        | PackedMinF32x4
        | PackedMaxF32x4
        | PackedMinF64x2
        | PackedMaxF64x2
        | PackedMulHighI16x8
        | PackedMulHighRoundScaleI16x8
        | PackedAddU64x2
        | PackedSubU64x2
        | PackedMaxI16x8
        | PackedCmpEqI16x8
        | PackedSaturatingAddU8x16
        | PackedSaturatingSubU8x16
        | PackedSaturatingAddI8x16
        | PackedSaturatingSubI8x16
        | PackedSaturatingAddI16x8
        | PackedSaturatingSubI16x8
        | PackedSaturatingAddU16x8
        | PackedSaturatingSubU16x8
        | PackedMinI8x16
        | PackedMaxI8x16
        | PackedMinU16x8
        | PackedMaxU16x8
        | PackedMinI32x4
        | PackedMaxI32x4
        | PackedMinU32x4
        | PackedMaxU32x4
        | PackedAvgU8x16
        | PackedAvgU16x8
        | PackedMulHighU16x8
        | PackedMulAddWordsToI32x4
        | PackedCmpEqU64x2
        | PackedCmpGtI64x2
        | PackedMulI32x4
        | PackedShiftRightArithmeticI32x4 { .. }
        | PackedWidenI16x4ToI32x4
        | PackedNarrowI32x4ToI16x4Saturating
        | PackedSubI32x4
        | PackedPackI32x4PairToI16x8Saturating
        | PackedDeinterleave3U8x16
        | PackedInterleave3U8x16
        | PackedDeinterleave4U8x16
        | PackedInterleave4U8x16
        | PackedInterleave4U8x8
        | PackedConcatU8x8
        | PackedWidenAddU8x8ToI16x8
        | PackedWidenAddLowU8x16ToI16x8
        | PackedWidenAddHighU8x16ToI16x8
        | PackedNarrowPairI16x8ToU8x16Saturating
        | PackedWidenDupU8x4ToI16x8
        | PackedRoundingShiftRightArithmeticI32x4 { .. }
        | PackedWidenLowI16x8ToI32x4
        | PackedWidenHighI16x8ToI32x4
        | PackedCmpGtI16x8
        | PackedBitAndI16x8
        | PackedBitAndNotI16x8
        | PackedAbsI16x8
        | PackedAbsI8x16
        | PackedAbsI32x4
        | PackedSqrtF32x4
        | PackedNegF32x4
        | PackedSqrtF64x2
        | PackedConvertI32x4ToF32x4
        | PackedConvertF32x4ToI32x4Saturating
        | PackedAddU32x4
        | PackedUdotU8x16ToU32x4
        | PackedBitXorU64x2
        | PackedClmulStepU64x2
        | PackedAddF32x4
        | PackedSubF32x4
        | PackedMulF32x4
        | PackedFmaF32x4
        | PackedFmaF64x2
        | PackedBitSelectF32x4
        | PackedTableLookup2U8x16
        | PackedStore128 { .. }
        | PackedStore256 { .. }
        | PackedStore64 { .. }
        | PackedStore32 { .. }
        | PackedStore32Indexed
        | PackedStore128Indexed { .. }
        | PackedStore128Pair { .. }
        | PackedInterleave3U8x16RegsToMem
        | PackedInterleave4U8x16RegsToMem
        | PackedInterleave4U8x8RegsToMem => UnrosteredReach::Store,
        _ => UnrosteredReach::Unaccounted,
    }
}
