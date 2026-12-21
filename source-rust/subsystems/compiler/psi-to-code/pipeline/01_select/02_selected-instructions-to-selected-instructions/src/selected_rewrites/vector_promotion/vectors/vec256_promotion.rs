// 256-bit (YMM) and 512-bit (ZMM) wide-vector slot promotion for
// `vector_promotion`: promotes non-escaping local slots across loops via wide
// `BlockParameter`s, forwards repeated loads and splat runs in registers, and
// flushes pending chunks before opaque calls or `VZeroUpper`.

use super::*;

const MAX_WIDE_PARAMETERS_PER_BLOCK: usize = 8;

fn wide_promotion_barrier(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::VZeroUpper | SelectedInstructionKind::NormalizedForeignCall { .. }
    ) || (super::is_call_like_inst(kind) && kind.machine_callee().is_none())
}

/// The scalar type of every `VECTOR256` register this pass creates. A promoted
/// register holds 32 raw bytes of lanes, so it carries an unsigned 256-bit type:
/// Stage 07 reads the width from this type when it spills the register, and a
/// 256-bit width selects a 32-byte spill slot.
pub(super) fn packed_vec256_scalar_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 256).expect("u256 integer type"))
}

pub(super) fn is_vec256_instruction(kind: &SelectedInstructionKind) -> bool {
    use SelectedInstructionKind as Kind;
    // Require a width decision whenever selection gains an instruction.
    match kind {
        Kind::PackedLoad256Indexed { .. }
        | Kind::PackedStore256Indexed { .. }
        | Kind::PackedLoad256 { .. }
        | Kind::PackedStore256 { .. }
        | Kind::PackedLoad256Frame { .. }
        | Kind::PackedStore256Frame { .. }
        | Kind::PackedMaterializeZero256
        | Kind::PackedBroadcastGpr256 { .. }
        | Kind::PackedBroadcastLoad64To256 { .. }
        | Kind::PackedBroadcastLoad128To256 { .. }
        | Kind::PackedCopy256Reg
        | Kind::PackedSplatF32x8Reg
        | Kind::PackedAddF32x8Reg
        | Kind::PackedSubF32x8Reg
        | Kind::PackedMulF32x8Reg
        | Kind::PackedFmaF32x8Reg
        | Kind::PackedSdotAddI8x32ToI32x8Reg { .. }
        | Kind::PackedUsdotAddU8I8x32ToI32x8Reg
        | Kind::PackedAvxVnniDotAddU8I8x32Reg { .. }
        | Kind::PackedConvertF16x8ToF32x8Reg
        | Kind::PackedConvertF32x8ToF16x8Reg
        | Kind::PackedHsumF32x8ToF32Reg
        | Kind::PackedAddI16x16Reg
        | Kind::PackedSubI16x16Reg
        | Kind::PackedMaddI16x16ToI32x8Reg
        | Kind::PackedAddI32x8Reg
        | Kind::PackedSubI32x8Reg
        | Kind::PackedMulI32x8Reg
        | Kind::PackedPackI32x8ToI16x16Reg
        | Kind::PackedNarrowI16x16ToU8x32Reg
        | Kind::PackedSraI16x16Reg { .. }
        | Kind::PackedSraI32x8Reg { .. }
        | Kind::PackedSllI32x8Reg { .. }
        | Kind::PackedMinI32x8Reg
        | Kind::PackedMaxI32x8Reg
        | Kind::PackedSrlI32x8Reg { .. }
        | Kind::PackedPermuteVarI32x8Reg
        | Kind::PackedMinI16x16Reg
        | Kind::PackedMaxI16x16Reg
        | Kind::PackedSllI16x16Reg { .. }
        | Kind::PackedMinF32x8Reg
        | Kind::PackedMaxF32x8Reg
        | Kind::PackedConvertF32x8ToI32x8SaturatingReg
        | Kind::PackedConvertI32x8ToF32x8Reg
        | Kind::PackedCmpGtI16x16Reg
        | Kind::PackedCmpF32x8Reg { .. }
        | Kind::PackedAndNotU8x32Reg
        | Kind::PackedAbsDiffI16x16Reg
        | Kind::PackedWidenU8x16ToI16x16Reg
        | Kind::PackedWidenI16x8ToI32x8Reg
        | Kind::PackedAddU8x32Reg
        | Kind::PackedSubU8x32Reg
        | Kind::PackedSaturatingAddU8x32Reg
        | Kind::PackedSaturatingSubU8x32Reg
        | Kind::PackedSaturatingAddI16x16Reg
        | Kind::PackedSaturatingSubI16x16Reg
        | Kind::PackedXorU8x32Reg
        | Kind::PackedAndU8x32Reg
        | Kind::PackedOrU8x32Reg
        | Kind::PackedSaturatingAddU16x16Reg
        | Kind::PackedSaturatingSubU16x16Reg
        | Kind::PackedCmpEqI16x16Reg
        | Kind::PackedAddI64x4Reg
        | Kind::PackedSubI64x4Reg
        | Kind::PackedCmpEqI64x4Reg
        | Kind::PackedCmpGtI64x4Reg
        | Kind::PackedSaturatingAddI8x32Reg
        | Kind::PackedSaturatingSubI8x32Reg
        | Kind::PackedMinI8x32Reg
        | Kind::PackedMaxI8x32Reg
        | Kind::PackedCmpGtI8x32Reg
        | Kind::PackedMinU8x32Reg
        | Kind::PackedShuffleBytesU8x32Reg
        | Kind::PackedMaxU8x32Reg
        | Kind::PackedEqualU8x32Reg
        | Kind::PackedUnpackLowWordsI16x16Reg
        | Kind::PackedUnpackHighWordsI16x16Reg
        | Kind::PackedPackInLanesI32x8ToI16x16Reg
        | Kind::PackedUnpackLowDoublewordsI16x16Reg
        | Kind::PackedUnpackHighDoublewordsI16x16Reg
        | Kind::PackedUnpackLowQuadwordsI16x16Reg
        | Kind::PackedUnpackHighQuadwordsI16x16Reg
        | Kind::PackedNarrowPairInLanesI16x16ToU8x32Reg
        | Kind::PackedBlendHalvesI256Reg
        | Kind::PackedInsertHigh128Of256Reg
        | Kind::PackedExtractLow128Of256Reg
        | Kind::PackedExtractHigh128Of256Reg
        | Kind::PackedWidenLowInLanesU8x32Reg
        | Kind::PackedWidenHighInLanesU8x32Reg
        | Kind::PackedMulI16x16Reg
        | Kind::PackedMulHighI16x16Reg
        | Kind::PackedMulHighRoundScaleI16x16Reg
        | Kind::PackedMulHighRoundScaleI16x16RawReg
        | Kind::PackedMulAddBytesU8I8SatToI16x16Reg
        | Kind::PackedAlignRightBytesU8x32Reg { .. }
        | Kind::PackedPermute2x128I16x16Reg { .. }
        | Kind::PackedWidenU8x8ToI32x8Reg
        | Kind::PackedUnpackLowBytesU8x32Reg
        | Kind::PackedUnpackHighBytesU8x32Reg
        | Kind::PackedSadU8x32Reg
        | Kind::PackedAbsI8x32Reg
        | Kind::PackedAbsI16x16Reg
        | Kind::PackedAbsI32x8Reg
        | Kind::PackedMinU16x16Reg
        | Kind::PackedMaxU16x16Reg
        | Kind::PackedMinU32x8Reg
        | Kind::PackedMaxU32x8Reg => true,
        Kind::InvokeNoNormal { .. }
        | Kind::TailCall { .. }
        | Kind::RegisterAccess { .. }
        | Kind::InstalledInterruptCpuCheck { .. }
        | Kind::InstalledInterruptTaskCommit { .. }
        | Kind::InstalledInterruptTablePublication { .. }
        | Kind::PortWrite { .. }
        | Kind::AccessorScalarAccess { .. }
        | Kind::AtomicFence
        | Kind::AtomicAccess { .. }
        | Kind::NearestIeeeFloatArithmetic { .. }
        | Kind::ScalarFloatBinaryReg { .. }
        | Kind::ScalarFloatUnaryReg { .. }
        | Kind::ScalarFloatCompareReg { .. }
        | Kind::CopyFloat64
        | Kind::ScalarFloatCompareFlags { .. }
        | Kind::FloatResultPolicy { .. }
        | Kind::Crash
        | Kind::PrivilegedCrash
        | Kind::PackedAddI16x8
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
        | Kind::PackedAddU32x4
        | Kind::PackedUdotU8x16ToU32x4
        | Kind::PackedBitXorU64x2
        | Kind::PackedClmulStepU64x2
        | Kind::PackedAesEncryptRound
        | Kind::PackedAesEncryptLastRound
        | Kind::PackedAesDecryptRound
        | Kind::PackedAesDecryptLastRound
        | Kind::PackedSha256Message1
        | Kind::PackedSha256Message2
        | Kind::PackedAddF32x4
        | Kind::PackedIntegerBinary512 { .. }
        | Kind::PackedIntegerUnary512 { .. }
        | Kind::PackedInsertHigh256Of512Reg
        | Kind::PackedExtract256Of512Reg { .. }
        | Kind::PackedWidenU8x32ToI16x32Reg
        | Kind::PackedBroadcastGpr512 { .. }
        | Kind::PackedAddF32x16
        | Kind::PackedSubF32x4
        | Kind::PackedMulF32x4
        | Kind::PackedMulF32x16
        | Kind::PackedFmaF32x4
        | Kind::PackedUsdotAddU8I8x64ToI32x16
        | Kind::PackedFmaF32x16
        | Kind::PackedSha256Rounds2
        | Kind::PackedFmaF64x2
        | Kind::PackedTableLookup2U8x16
        | Kind::PackedAbsDiffI16x8
        | Kind::PackedMulI16x8
        | Kind::PackedTblU8x16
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
        | Kind::PackedShiftLeftI16x8 { .. }
        | Kind::PackedShiftRightLogicalI16x8 { .. }
        | Kind::PackedShiftLeftU64x2 { .. }
        | Kind::PackedShiftRightLogicalU64x2 { .. }
        | Kind::PackedShiftLeftBytesU8x16 { .. }
        | Kind::PackedShiftRightBytesU8x16 { .. }
        | Kind::PackedAlignRightBytesU8x16 { .. }
        | Kind::PackedShuffleU32x4 { .. }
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
        | Kind::PackedNegF32x4
        | Kind::PackedBitSelectF32x4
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
        | Kind::PackedAbsI16x8
        | Kind::PackedAbsI8x16
        | Kind::PackedAbsI32x4
        | Kind::PackedSqrtF32x4
        | Kind::PackedSqrtF64x2
        | Kind::PackedConvertI32x4ToF32x4
        | Kind::PackedConvertF32x4ToI32x4Saturating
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
        | Kind::PackedLoad32ScaledIndexed { .. }
        | Kind::PackedStore32Indexed
        | Kind::PackedLoad64ZeroExtendIndexed { .. }
        | Kind::PackedLoad128Indexed { .. }
        | Kind::PackedStore128Indexed { .. }
        | Kind::PackedStore64Indexed { .. }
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
        | Kind::MaterializeScalarFloatImmediate { .. }
        | Kind::PackedFromGpr64Pair
        | Kind::PackedAddI16x8Reg
        | Kind::PackedSubI16x8Reg
        | Kind::PackedShiftRightArithmeticI16x8Reg { .. }
        | Kind::PackedShuffleI16x8Reg { .. }
        | Kind::PackedWidenU8x8ToI16x8Reg
        | Kind::PackedWidenHighU8x16ToI16x8Reg
        | Kind::PackedNarrowI16x8ToU8x8SaturatingReg
        | Kind::PackedAddU8x16Reg
        | Kind::PackedMinI16x8Reg
        | Kind::PackedCmpGtI16x8Reg
        | Kind::PackedBitAndI16x8Reg
        | Kind::PackedBitAndNotI16x8Reg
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
        | Kind::PackedDifferenceReg { .. }
        | Kind::PackedBitSelectI16x8Reg
        | Kind::PackedMulI16x8Reg
        | Kind::PackedTblU8x16Reg
        | Kind::PackedSanitizeTblIndicesU8x16Reg
        | Kind::PackedTblU8x16RawReg
        | Kind::PackedBitOrU8x16Reg
        | Kind::PackedMulI32x4Reg
        | Kind::PackedShiftRightArithmeticI32x4Reg { .. }
        | Kind::PackedWidenI16x4ToI32x4Reg
        | Kind::PackedNarrowI32x4ToI16x4SaturatingReg
        | Kind::PackedNarrowI32x4ToI16x4WrappingReg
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
        | Kind::PackedVexShiftLeftU32x4Reg { .. }
        | Kind::PackedVexShiftRightArithmeticI32x4Reg { .. }
        | Kind::PackedShiftLeftU32x4Reg { .. }
        | Kind::PackedShiftRightLogicalU32x4Reg { .. }
        | Kind::PackedShiftLeftI16x8Reg { .. }
        | Kind::PackedShiftRightLogicalI16x8Reg { .. }
        | Kind::PackedShiftLeftU64x2Reg { .. }
        | Kind::PackedShiftRightLogicalU64x2Reg { .. }
        | Kind::PackedShiftLeftBytesU8x16Reg { .. }
        | Kind::PackedShiftRightBytesU8x16Reg { .. }
        | Kind::PackedAlignRightBytesU8x16Reg { .. }
        | Kind::PackedShuffleU32x4Reg { .. }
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
        | Kind::PackedNegF32x4Reg
        | Kind::PackedBitSelectF32x4Reg
        | Kind::PackedCmpEqF32x4Reg
        | Kind::PackedCmpLtF32x4Reg
        | Kind::PackedCmpLeF32x4Reg
        | Kind::PackedCmpEqF64x2Reg
        | Kind::PackedCmpLtF64x2Reg
        | Kind::PackedCmpLeF64x2Reg
        | Kind::PackedMulHighI16x8Reg
        | Kind::PackedMulHighRoundScaleI16x8Reg
        | Kind::PackedMulHighRoundScaleI16x8RawReg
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
        | Kind::PackedAbsI16x8Reg
        | Kind::PackedAbsI8x16Reg
        | Kind::PackedAbsI32x4Reg
        | Kind::PackedSqrtF32x4Reg
        | Kind::PackedSqrtF64x2Reg
        | Kind::PackedConvertI32x4ToF32x4Reg
        | Kind::PackedConvertF16x4ToF32x4Reg
        | Kind::PackedConvertF32x4ToF16x4Reg
        | Kind::PackedConvertF32x4ToI32x4SaturatingReg
        | Kind::PackedMulAddI32x4Reg
        | Kind::PackedMulAddI16x8Reg
        | Kind::PackedMulSubI16x8Reg
        | Kind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
        | Kind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { .. }
        | Kind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
        | Kind::PackedCopy128Reg
        | Kind::VZeroUpper
        | Kind::PackedLoadInteger512 { .. }
        | Kind::PackedStoreInteger512 { .. }
        | Kind::PackedLoad512 { .. }
        | Kind::PackedStore512 { .. }
        | Kind::PackedLoad512Frame { .. }
        | Kind::PackedStore512Frame { .. }
        | Kind::PackedCopy512Reg
        | Kind::PackedUnpackLowBytesU8x16Reg
        | Kind::PackedUnpackHighBytesU8x16Reg
        | Kind::PackedConcatU8x8Reg
        | Kind::PackedWidenAddU8x8ToI16x8Reg
        | Kind::PackedWidenAddHighU8x16ToI16x8Reg
        | Kind::PackedWidenMulU8x8ToU16x8Reg
        | Kind::PackedWidenMulHighU8x16ToU16x8Reg
        | Kind::PackedWidenMulAddU8x8ToU16x8Reg
        | Kind::PackedWidenMulAddHighU8x16ToU16x8Reg
        | Kind::PackedWidenMulI16x4ToI32x4Reg
        | Kind::PackedWidenMulHighI16x8ToI32x4Reg
        | Kind::PackedWidenMulAddI16x4ToI32x4Reg
        | Kind::PackedWidenMulAddHighI16x8ToI32x4Reg
        | Kind::PackedUdotAddU8x16ToU32x4Reg
        | Kind::PackedSdotAddI8x16ToI32x4Reg
        | Kind::PackedUsdotAddU8I8x16ToI32x4Reg
        | Kind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. }
        | Kind::PackedCmpGeU16x8Reg
        | Kind::PackedCmpGtU16x8Reg
        | Kind::PackedSubHalvingU16x8Reg
        | Kind::PackedShiftLanesI16x8Reg
        | Kind::PackedShiftLanesU16x8Reg
        | Kind::PackedShiftLeftUniformI16x8Reg
        | Kind::PackedVexShiftLeftUniformI16x8Reg
        | Kind::PackedSseBinary128Reg { .. }
        | Kind::PackedSseUnary128Reg { .. }
        | Kind::PackedSseMaterializeZero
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
        | Kind::CopyBytes
        | Kind::VectorCopyBytes
        | Kind::StreamingCopy
        | Kind::ZeroBytes
        | Kind::VectorZeroBytes
        | Kind::LoadEncodedScalar
        | Kind::StoreEncodedScalar
        | Kind::ScanByteSequence { .. }
        | Kind::CompareByteSequences
        | Kind::LoadPacked { .. }
        | Kind::StorePacked { .. }
        | Kind::HostedExitProcessI32
        | Kind::HostedWriteByteI32 { .. }
        | Kind::Store { .. }
        | Kind::AddressOffset { .. }
        | Kind::ByteViewAddress
        | Kind::AddShiftedLeftI64 { .. }
        | Kind::MultiplyAddI64
        | Kind::ShiftedAluI64 { .. }
        | Kind::ShiftedAluI32 { .. }
        | Kind::Load8Indexed
        | Kind::Load16Indexed
        | Kind::Load32Indexed
        | Kind::Load64Indexed
        | Kind::LoadIndexed { .. }
        | Kind::StoreIndexed { .. }
        | Kind::CompareMemI64 { .. }
        | Kind::CompareMemI64Immediate { .. }
        | Kind::AddMemI64 { .. }
        | Kind::Load64 { .. }
        | Kind::Load64Pair { .. }
        | Kind::Store64Pair { .. }
        | Kind::Load8 { .. }
        | Kind::Load16 { .. }
        | Kind::Load32 { .. }
        | Kind::Store64 { .. }
        | Kind::Load8Frame { .. }
        | Kind::Load16Frame { .. }
        | Kind::Load32Frame { .. }
        | Kind::Load64Frame { .. }
        | Kind::Store8Frame { .. }
        | Kind::Store16Frame { .. }
        | Kind::Store32Frame { .. }
        | Kind::PackedLoad128Frame { .. }
        | Kind::PackedStore128Frame { .. }
        | Kind::PackedLoad128FramePair { .. }
        | Kind::PackedStore128FramePair { .. }
        | Kind::LoadFloat64Frame { .. }
        | Kind::StoreFloat64Frame { .. }
        | Kind::FrameAddress { .. }
        | Kind::ImageAddress { .. }
        | Kind::CallUnit { .. }
        | Kind::CompareI64Zero
        | Kind::CompareI64
        | Kind::CompareShiftedI64 { .. }
        | Kind::CompareShiftedI32 { .. }
        | Kind::TestShiftedI64 { .. }
        | Kind::TestShiftedI32 { .. }
        | Kind::CompareI64Immediate { .. }
        | Kind::ConditionalCompareI64 { .. }
        | Kind::ConditionalCompareI64Immediate { .. }
        | Kind::MaterializeI64 { .. }
        | Kind::ExactDivideU64 { .. }
        | Kind::ExactRemainderU64 { .. }
        | Kind::WrappingRemainderI64 { .. }
        | Kind::WrappingDivideI64 { .. }
        | Kind::ExactDivideI64 { .. }
        | Kind::ExactRemainderI64 { .. }
        | Kind::MultiplyHighU64
        | Kind::MultiplyHighI64
        | Kind::SaturatingAdd { .. }
        | Kind::SaturatingSubtract { .. }
        | Kind::SaturatingDivide { .. }
        | Kind::SaturatingRemainder { .. }
        | Kind::SaturatingMultiply { .. }
        | Kind::TrappingInteger { .. }
        | Kind::WrappingAddI64
        | Kind::WrappingSubtractI64
        | Kind::WrappingMultiplyI64
        | Kind::CopyI64
        | Kind::BitwiseAndI64
        | Kind::BitwiseOrI64
        | Kind::BitwiseXorI64
        | Kind::BitwiseNotI64
        | Kind::Bmi1TrailingZerosU64
        | Kind::Bmi1TrailingZerosU32
        | Kind::TrailingZerosU64
        | Kind::TrailingZerosU32
        | Kind::LeadingZerosU64
        | Kind::LeadingZerosU32
        | Kind::SwapBytesU64
        | Kind::SwapBytesU32
        | Kind::WrappingShiftLeftI64
        | Kind::WrappingShiftRightI64
        | Kind::WrappingShiftRightU64
        | Kind::Bmi2WrappingShiftI64 { .. }
        | Kind::Bmi2ExactShiftI64 { .. }
        | Kind::ExactShiftLeftI64 { .. }
        | Kind::ExactShiftRightI64 { .. }
        | Kind::ExactShiftRightU64 { .. }
        | Kind::Float32ToBits
        | Kind::Float64ToBits
        | Kind::BitsToFloat32
        | Kind::BitsToFloat64
        | Kind::ZeroExtendU8
        | Kind::ZeroExtendU32
        | Kind::ZeroExtendU16
        | Kind::ExtendIntegerWord(..)
        | Kind::SignExtendI8
        | Kind::SignExtendI16
        | Kind::SignExtendI32
        | Kind::ExactAddI64 { .. }
        | Kind::ExactSubtractI64 { .. }
        | Kind::ExactMultiplyI64 { .. }
        | Kind::ExactAddI64Immediate { .. }
        | Kind::ExactMultiplyI64Immediate { .. }
        | Kind::WrappingMultiplyI64Immediate { .. }
        | Kind::ExactSubtractI64Immediate { .. }
        | Kind::WrappingSubtractI64Immediate { .. }
        | Kind::ShiftLeftI64Immediate { .. }
        | Kind::ShiftRightU64Immediate { .. }
        | Kind::ShiftRightI64Immediate { .. }
        | Kind::RotateRightI64Immediate { .. }
        | Kind::RotateRightI32Immediate { .. }
        | Kind::BitwiseAndI64Mask { .. }
        | Kind::ExtractBitsU64 { .. }
        | Kind::WrappingAddI64Immediate { .. }
        | Kind::BitwiseAndI64Immediate { .. }
        | Kind::BitwiseOrI64Immediate { .. }
        | Kind::BitwiseXorI64Immediate { .. }
        | Kind::ConditionalBranchNonZero
        | Kind::ConditionalBranchZero
        | Kind::BranchIfNonZeroI64
        | Kind::BranchIfZeroI64
        | Kind::ConditionalBranchU64LessThan
        | Kind::ConditionalBranchI64LessThan
        | Kind::ConditionalBranchU64GreaterOrEqual
        | Kind::ConditionalBranchI64GreaterOrEqual
        | Kind::ConditionalBranchU64LessOrEqual
        | Kind::ConditionalBranchU64GreaterThan
        | Kind::Jump
        | Kind::ReturnScalar
        | Kind::ReturnAggregate { .. }
        | Kind::ReturnUnit
        | Kind::CallScalar { .. }
        | Kind::NormalizedForeignCall { .. }
        | Kind::CallAggregate { .. }
        | Kind::MaterializeBooleanEqual
        | Kind::MaterializeBooleanNotEqual
        | Kind::MaterializeBooleanU64LessThan
        | Kind::MaterializeBooleanI64LessThan
        | Kind::MaterializeBooleanU64LessOrEqual
        | Kind::MaterializeBooleanI64LessOrEqual
        | Kind::SelectTransformedI64 { .. }
        | Kind::SelectI64 { .. }
        | Kind::SaveFloatingControl { .. }
        | Kind::RestoreFloatingControl { .. } => false,
    }
}

#[derive(Clone, Copy)]
struct WideVectorKeys<'a> {
    load_key: RegisterConstraintKey,
    load_row: &'a RegisterInstructionConstraint,
    store_key: RegisterConstraintKey,
    store_row: &'a RegisterInstructionConstraint,
    copy_key: RegisterConstraintKey,
    copy_row: &'a RegisterInstructionConstraint,
    materialize_zero_256_key: Option<RegisterConstraintKey>,
    materialize_zero_256_row: Option<&'a RegisterInstructionConstraint>,
    frame_address_key: RegisterConstraintKey,
    frame_address_row: &'a RegisterInstructionConstraint,
    vector_class: RegisterClassId,
    gpr64_class: RegisterClassId,
}

impl<'a> WideVectorKeys<'a> {
    fn resolve(
        environment: &'a ValidatedTargetRegisterEnvironment,
        keys: &SelectedConstraintKeys,
        use_zmm: bool,
    ) -> Option<Self> {
        let (load_key, store_key, copy_key) = if use_zmm {
            (
                keys.packed_load_512?,
                keys.packed_store_512?,
                keys.packed_copy_512_reg?,
            )
        } else {
            (
                keys.packed_load_256?,
                keys.packed_store_256?,
                keys.packed_copy_256_reg?,
            )
        };
        let frame_address_key = keys.frame_address?;

        let load_row = environment.constraint(load_key)?;
        let store_row = environment.constraint(store_key)?;
        let copy_row = environment.constraint(copy_key)?;
        let frame_address_row = environment.constraint(frame_address_key)?;
        if !load_row.implicit_uses.is_empty()
            || !load_row.implicit_defs.is_empty()
            || !load_row.clobbers.is_empty()
            || !store_row.implicit_uses.is_empty()
            || !store_row.implicit_defs.is_empty()
            || !store_row.clobbers.is_empty()
            || !copy_row.implicit_uses.is_empty()
            || !copy_row.implicit_defs.is_empty()
            || !copy_row.clobbers.is_empty()
        {
            return None;
        }
        let materialize_zero_256_key = keys.packed_materialize_zero_256;
        let materialize_zero_256_row = materialize_zero_256_key
            .and_then(|k| environment.constraint(k))
            .filter(|row| {
                row.implicit_uses.is_empty()
                    && row.implicit_defs.is_empty()
                    && row.clobbers.is_empty()
            });
        if !use_zmm {
            environment.constraint(keys.packed_splat_f32x8_reg?)?;
            environment.constraint(keys.packed_add_f32x8_reg?)?;
            environment.constraint(keys.packed_sub_f32x8_reg?)?;
            environment.constraint(keys.packed_mul_f32x8_reg?)?;
            environment.constraint(keys.packed_fma_f32x8_reg?)?;
            environment.constraint(keys.packed_hsum_f32x8_to_f32_reg?)?;
        }

        let vector_class = load_row.operands.get(1)?.class;
        let gpr64_class = frame_address_row.operands.first()?.class;

        Some(Self {
            load_key,
            load_row,
            store_key,
            store_row,
            copy_key,
            copy_row,
            materialize_zero_256_key,
            materialize_zero_256_row,
            frame_address_key,
            frame_address_row,
            vector_class,
            gpr64_class,
        })
    }
}

use selected_instructions::scratch::StampMap;

#[inline]
fn sorted_set_contains<K: Copy + Ord>(set: &[K], key: K) -> bool {
    set.binary_search(&key).is_ok()
}

#[inline]
fn sorted_set_insert<K: Copy + Ord>(set: &mut Vec<K>, key: K) -> bool {
    if set.last().is_none_or(|&last_key| last_key < key) {
        set.push(key);
        return true;
    }
    match set.binary_search(&key) {
        Ok(_) => false,
        Err(pos) => {
            set.insert(pos, key);
            true
        }
    }
}

#[inline]
fn sorted_set_remove<K: Copy + Ord>(set: &mut Vec<K>, key: K) -> bool {
    match set.binary_search(&key) {
        Ok(pos) => {
            set.remove(pos);
            true
        }
        Err(_) => false,
    }
}

#[inline]
fn sorted_map_get<K: Copy + Ord, V>(map: &[(K, V)], key: K) -> Option<&V> {
    map.binary_search_by_key(&key, |&(k, _)| k)
        .ok()
        .map(|pos| &map[pos].1)
}

#[inline]
fn sorted_map_insert<K: Copy + Ord, V>(map: &mut Vec<(K, V)>, key: K, value: V) {
    if map.last().is_none_or(|&(last_key, _)| last_key < key) {
        map.push((key, value));
        return;
    }
    match map.binary_search_by_key(&key, |&(k, _)| k) {
        Ok(pos) => map[pos].1 = value,
        Err(pos) => map.insert(pos, (key, value)),
    }
}

#[inline]
fn sorted_map_insert_if_vacant<K: Copy + Ord, V>(map: &mut Vec<(K, V)>, key: K, value: V) {
    if map.last().is_none_or(|&(last_key, _)| last_key < key) {
        map.push((key, value));
        return;
    }
    if let Err(pos) = map.binary_search_by_key(&key, |&(k, _)| k) {
        map.insert(pos, (key, value));
    }
}

#[inline]
fn sorted_map_get_or_insert<K: Copy + Ord, V>(map: &mut Vec<(K, V)>, key: K, default: V) -> &mut V {
    if map.last().is_none_or(|&(last_key, _)| last_key < key) {
        map.push((key, default));
        return &mut map.last_mut().expect("just pushed").1;
    }
    match map.binary_search_by_key(&key, |&(k, _)| k) {
        Ok(pos) => &mut map[pos].1,
        Err(pos) => {
            map.insert(pos, (key, default));
            &mut map[pos].1
        }
    }
}

#[inline]
fn sorted_map_remove<K: Copy + Ord, V>(map: &mut Vec<(K, V)>, key: K) -> Option<V> {
    map.binary_search_by_key(&key, |&(k, _)| k)
        .ok()
        .map(|pos| map.remove(pos).1)
}

struct WideSlotAnalysis {
    non_escaping_slots: Vec<LocalStorageSlotId>, // sorted set of local slots safe for wide-vector promotion
    ptr_to_slot_global: VregMap<(usize, LocalStorageSlotId, u32)>, // SSA pointer vreg -> `(defining_block_idx, slot, byte_offset)`
    structural_edge_read_slots: Vec<(usize, LocalStorageSlotId)>, // sorted `(block_idx, slot)` pairs read by outgoing direct structural edges
    structural_edge_written_slots: Vec<(usize, LocalStorageSlotId)>, // sorted `(target_block_idx, slot)` pairs written by incoming direct structural edges
}

impl WideSlotAnalysis {
    #[inline]
    fn edge_read_slots_for_block(&self, block_index: usize) -> &[(usize, LocalStorageSlotId)] {
        if self.structural_edge_read_slots.is_empty() {
            return &[];
        }
        let start = self
            .structural_edge_read_slots
            .partition_point(|&(b, _)| b < block_index);
        let mut end = start;
        while end < self.structural_edge_read_slots.len()
            && self.structural_edge_read_slots[end].0 == block_index
        {
            end += 1;
        }
        &self.structural_edge_read_slots[start..end]
    }

    #[inline]
    fn is_edge_read_slot(&self, block_index: usize, slot: LocalStorageSlotId) -> bool {
        !self.structural_edge_read_slots.is_empty()
            && self
                .structural_edge_read_slots
                .binary_search(&(block_index, slot))
                .is_ok()
    }

    #[inline]
    fn is_edge_written_slot(&self, block_index: usize, slot: LocalStorageSlotId) -> bool {
        !self.structural_edge_written_slots.is_empty()
            && self
                .structural_edge_written_slots
                .binary_search(&(block_index, slot))
                .is_ok()
    }
}

struct WideBlockParameterTable {
    params: Vec<WideBlockParameter>,
    block_ranges: Vec<(usize, usize, usize)>, // sorted `(block_idx, start, end)` slices into `params`
}

impl WideBlockParameterTable {
    fn empty() -> Self {
        Self {
            params: Vec::new(),
            block_ranges: Vec::new(),
        }
    }

    #[inline]
    fn block_slice(&self, block_index: usize) -> &[WideBlockParameter] {
        match self.block_ranges.as_slice() {
            [] => &[],
            [(single_block, start, end)] => {
                if *single_block == block_index {
                    &self.params[*start..*end]
                } else {
                    &[]
                }
            }
            ranges => match ranges.binary_search_by_key(&block_index, |&(b, _, _)| b) {
                Ok(position) => {
                    let (_, start, end) = ranges[position];
                    &self.params[start..end]
                }
                Err(_) => &[],
            },
        }
    }

    #[inline]
    fn block_range(&self, block_index: usize) -> std::ops::Range<usize> {
        match self.block_ranges.as_slice() {
            [] => 0..0,
            [(single_block, start, end)] => {
                if *single_block == block_index {
                    *start..*end
                } else {
                    0..0
                }
            }
            ranges => match ranges.binary_search_by_key(&block_index, |&(b, _, _)| b) {
                Ok(position) => {
                    let (_, start, end) = ranges[position];
                    start..end
                }
                Err(_) => 0..0,
            },
        }
    }

    #[inline]
    fn begin_block(&self) -> usize {
        self.params.len()
    }

    #[inline]
    fn push_param(&mut self, param: WideBlockParameter) {
        self.params.push(param);
    }

    #[inline]
    fn finish_block(&mut self, block_index: usize, block_start: usize) {
        let block_end = self.params.len();
        if block_end > block_start {
            debug_assert!(
                self.block_ranges
                    .last()
                    .is_none_or(|&(prev_block, _, _)| prev_block < block_index)
            );
            self.block_ranges
                .push((block_index, block_start, block_end));
        }
    }
}

fn lookup_block_pos(
    blocks: &selected_instructions::SelectedBlocks,
    block_id: selected_instructions::SelectedBlockId,
) -> Option<usize> {
    let direct = block_id.0 as usize;
    if let Some(block) = blocks.get(direct)
        && block.id == block_id
    {
        return Some(direct);
    }
    let mut low = 0usize;
    let mut high = blocks.len();
    while low < high {
        let mid = low + (high - low) / 2;
        match blocks[mid].id.cmp(&block_id) {
            std::cmp::Ordering::Less => low = mid + 1,
            std::cmp::Ordering::Greater => high = mid,
            std::cmp::Ordering::Equal => return Some(mid),
        }
    }
    None
}

/// Analyze local slots that can safely be promoted to wide registers.
/// Unlike the 128-bit slot analysis, this also admits `StructuralBlockParameter`
/// and `EdgeSnapshot` slots so loop-carried `[f32; 8]` state parameters and
/// edge-transfer copies stay in registers across loop backedges.
fn analyze_wide_slots(
    function: &SelectedFunction,
    slot_sizes: &SlotMap<usize>,
    multi_def_vregs: &VregSet,
) -> WideSlotAnalysis {
    let n = function.blocks.len();
    let mut touched_slots: Vec<LocalStorageSlotId> = Vec::new();
    let mut escaped: Vec<LocalStorageSlotId> = Vec::new();
    let mut structural_edge_read_slots: Vec<(usize, LocalStorageSlotId)> = Vec::new();
    let mut structural_edge_written_slots: Vec<(usize, LocalStorageSlotId)> = Vec::new();
    let blocks_sorted = function.blocks.iter().is_sorted_by_key(|block| block.id);
    let mut block_id_to_idx: StampMap<usize> = StampMap::new();
    if !blocks_sorted {
        block_id_to_idx.prepare_len(n);
        for (block_index, block) in function.blocks.iter().enumerate() {
            block_id_to_idx.insert(block.id.0, block_index);
        }
    }

    for (&slot, &size) in slot_sizes.iter() {
        let candidate = matches!(
            slot,
            LocalStorageSlotId::Structural { .. }
                | LocalStorageSlotId::Inlined { .. }
                | LocalStorageSlotId::StructuralBlockParameter { .. }
                | LocalStorageSlotId::EdgeSnapshot { .. }
        );
        if !candidate || !(32..=MAX_TRACKED_SLOT_BYTES).contains(&size) {
            sorted_set_insert(&mut escaped, slot);
        }
    }

    for record in &function.normalized_foreign_calls {
        if let Some((operation, result)) = record
            .call
            .result
            .structural_home()
            .and_then(|home| home.operation_result())
        {
            sorted_set_insert(
                &mut escaped,
                LocalStorageSlotId::Structural {
                    operation,
                    place: result.place,
                },
            );
        }
    }

    for (block_idx, block) in function.blocks.iter().enumerate() {
        for inst in &block.instructions {
            match inst.kind.slot_ref() {
                Some(selected_instructions::InstructionSlotRef::Frame(
                    selected_instructions::FrameSlotAccess {
                        slot: FrameStorageSlotId::Local(s),
                        byte_offset,
                        access: selected_instructions::FrameSlotAccessKind::Address,
                    },
                )) => {
                    sorted_set_insert(&mut touched_slots, s);
                    let size = slot_sizes.get(&s).copied().unwrap_or(0);
                    if (byte_offset as usize) > size
                        || inst.operands.len() != 1
                        || multi_def_vregs.contains(&inst.operands[0].virtual_register)
                    {
                        sorted_set_insert(&mut escaped, s);
                    }
                }
                Some(selected_instructions::InstructionSlotRef::Frame(
                    selected_instructions::FrameSlotAccess {
                        slot: FrameStorageSlotId::Local(s),
                        byte_offset,
                        access:
                            selected_instructions::FrameSlotAccessKind::Load { byte_width }
                            | selected_instructions::FrameSlotAccessKind::Store { byte_width },
                    },
                )) => {
                    sorted_set_insert(&mut touched_slots, s);
                    let size = slot_sizes.get(&s).copied().unwrap_or(0);
                    if (byte_offset as usize).saturating_add(usize::from(byte_width)) > size {
                        sorted_set_insert(&mut escaped, s);
                    }
                }
                Some(selected_instructions::InstructionSlotRef::DedicatedLocal {
                    slot, ..
                }) => {
                    sorted_set_insert(&mut escaped, slot);
                }
                Some(selected_instructions::InstructionSlotRef::Frame(_)) | None => {}
            }
        }
        let term = terminator_instruction(&block.terminator);
        if let Some(s) = term.kind.local_slot() {
            sorted_set_insert(&mut escaped, s);
        }
        for succ in terminator_successors(&block.terminator) {
            if matches!(succ.role, SelectedSuccessorRole::EdgeTransferContinuation) {
                // EdgeTransfer blocks have already materialized their structural_bindings
                // and structural_case loads as explicit instructions in the block body.
                continue;
            }
            if let Some(case) = &succ.structural_case
                && let selected_instructions::SelectedCaseDispatchSource::Local { slot } =
                    case.source
            {
                sorted_set_insert(&mut escaped, slot);
            }
            if succ.structural_bindings.is_empty() {
                continue;
            }
            let target_idx = if blocks_sorted {
                lookup_block_pos(&function.blocks, succ.block)
            } else {
                block_id_to_idx.get(succ.block.0).copied()
            };
            for sb in &succ.structural_bindings {
                match sb.transport {
                    selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Local(s),
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Local(s),
                        destination,
                        ..
                    } => {
                        sorted_set_insert(&mut escaped, s);
                        structural_edge_read_slots.push((block_idx, s));
                        if let Some(t) = target_idx {
                            structural_edge_written_slots.push((t, destination));
                        } else {
                            sorted_set_insert(&mut escaped, destination);
                        }
                    }
                    selected_instructions::SelectedStructuralTransport::WholeValue {
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::Address {
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        destination,
                        ..
                    } => {
                        if let Some(t) = target_idx {
                            structural_edge_written_slots.push((t, destination));
                        } else {
                            sorted_set_insert(&mut escaped, destination);
                        }
                    }
                    selected_instructions::SelectedStructuralTransport::Unused => {}
                }
            }
        }
    }

    let mut ptr_to_slot_global: VregMap<(usize, LocalStorageSlotId, u32)> = VregMap::new();
    let mut ptr_roots: Vec<VirtualRegisterId> = Vec::new();
    let mut ptr_copies: Vec<(usize, VirtualRegisterId, VirtualRegisterId, Option<u32>)> =
        Vec::new();
    for (block_idx, block) in function.blocks.iter().enumerate() {
        for inst in &block.instructions {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Pointer roots and propagation inspect only FrameAddress, CopyI64, and AddressOffset.
            match &inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(s),
                    byte_offset,
                } if !sorted_set_contains(&escaped, *s)
                    && inst.operands.len() == 1
                    && !multi_def_vregs.contains(&inst.operands[0].virtual_register) =>
                {
                    let dst = inst.operands[0].virtual_register;
                    if ptr_to_slot_global.get(&dst).is_none() {
                        ptr_roots.push(dst);
                    }
                    ptr_to_slot_global.insert(dst, (block_idx, *s, *byte_offset));
                }
                SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                    ptr_copies.push((
                        block_idx,
                        inst.operands[0].virtual_register,
                        inst.operands[1].virtual_register,
                        None,
                    ));
                }
                SelectedInstructionKind::AddressOffset { byte_offset }
                    if inst.operands.len() == 2 =>
                {
                    ptr_copies.push((
                        block_idx,
                        inst.operands[0].virtual_register,
                        inst.operands[1].virtual_register,
                        Some(*byte_offset),
                    ));
                }
                _ => {}
            }
        }
    }
    propagate_wide_ptr_copies_worklist(
        ptr_roots,
        &mut ptr_copies,
        slot_sizes,
        multi_def_vregs,
        &mut ptr_to_slot_global,
        &mut escaped,
    );

    for block in &function.blocks {
        for inst in &block.instructions {
            for (op_pos, op) in inst.operands.iter().enumerate() {
                if matches!(op.access, RegisterOperandAccess::Def) {
                    continue;
                }
                let Some(&(_, s, off)) = ptr_to_slot_global.get(&op.virtual_register) else {
                    continue;
                };
                let size = slot_sizes.get(&s).copied().unwrap_or(0);
                #[allow(clippy::wildcard_enum_match_arm)]
                // Escape check delegates to exhaustive pointer_access/packed_op_spec and fails closed (`false`) on unknown uses.
                let ok = match &inst.kind {
                    SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::AddressOffset { .. } => op_pos == 0,
                    _ => {
                        if let Some((_, byte_offset, width)) = pointer_access(&inst.kind) {
                            op_pos == 0
                                && width > 0
                                && (off as usize)
                                    .checked_add(byte_offset as usize)
                                    .and_then(|start| start.checked_add(width))
                                    .is_some_and(|end| end <= size)
                        } else if let Some(spec) = packed_op_spec(&inst.kind) {
                            if op_pos < spec.in_count {
                                (off as usize)
                                    .checked_add(spec.in_widths[op_pos] as usize)
                                    .is_some_and(|end| end <= size)
                            } else if op_pos == spec.in_count {
                                (off as usize)
                                    .checked_add(spec.out_bytes as usize)
                                    .is_some_and(|end| end <= size)
                            } else {
                                false
                            }
                        } else {
                            false
                        }
                    }
                };
                if !ok {
                    sorted_set_insert(&mut escaped, s);
                }
            }
        }
        let term = terminator_instruction(&block.terminator);
        for op in &term.operands {
            if let Some(&(_, s, _)) = ptr_to_slot_global.get(&op.virtual_register) {
                sorted_set_insert(&mut escaped, s);
            }
        }
        for succ in terminator_successors(&block.terminator) {
            let is_et_cont = matches!(succ.role, SelectedSuccessorRole::EdgeTransferContinuation);
            successor_registers(succ, |role, register| {
                let escapes = match role {
                    EdgeRegister::Argument | EdgeRegister::Case => true,
                    EdgeRegister::Structural => !is_et_cont,
                    EdgeRegister::Parameter | EdgeRegister::CaseParameter => false,
                };
                if escapes && let Some(&(_, s, _)) = ptr_to_slot_global.get(&register) {
                    sorted_set_insert(&mut escaped, s);
                }
            });
        }
    }

    if structural_edge_read_slots.len() > 1 {
        if !structural_edge_read_slots.is_sorted() {
            structural_edge_read_slots.sort_unstable();
        }
        structural_edge_read_slots.dedup();
    }
    if structural_edge_written_slots.len() > 1 {
        if !structural_edge_written_slots.is_sorted() {
            structural_edge_written_slots.sort_unstable();
        }
        structural_edge_written_slots.dedup();
    }

    let non_escaping_slots: Vec<LocalStorageSlotId> = touched_slots
        .into_iter()
        .filter(|slot| !sorted_set_contains(&escaped, *slot))
        .collect();
    ptr_to_slot_global.retain(|_, (_, s, _)| sorted_set_contains(&non_escaping_slots, *s));

    WideSlotAnalysis {
        non_escaping_slots,
        ptr_to_slot_global,
        structural_edge_read_slots,
        structural_edge_written_slots,
    }
}

#[inline]
fn overlap_mask(chunk_offset: u32, offset: u32, length: u32, vector_bytes: u32) -> u64 {
    let start = chunk_offset.max(offset);
    let end = chunk_offset
        .saturating_add(vector_bytes)
        .min(offset.saturating_add(length));
    if start >= end {
        return 0;
    }
    (u64::MAX >> (64 - (end - start))) << (start - chunk_offset)
}

struct ChunkLiveBitset {
    words: Vec<u64>,
    words_per_block: usize,
}

impl ChunkLiveBitset {
    #[inline]
    fn empty() -> Self {
        Self {
            words: Vec::new(),
            words_per_block: 0,
        }
    }

    #[inline]
    fn is_live(&self, block_index: usize, chunk_index: usize) -> bool {
        let word_index = chunk_index >> 6;
        let bit = 1u64 << (chunk_index & 63);
        (self.words[block_index * self.words_per_block + word_index] & bit) != 0
    }
}

fn compute_wide_chunk_liveness(
    vector_bytes: u32,
    function: &SelectedFunction,
    slot_sizes: &SlotMap<usize>,
    analysis: &WideSlotAnalysis,
    cfg: &CfgInfo,
) -> (Vec<(LocalStorageSlotId, u32)>, ChunkLiveBitset) {
    let mut chunks: Vec<(LocalStorageSlotId, u32)> = Vec::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Only seed chunks for the width being promoted.
            let byte_offset = match inst.kind {
                SelectedInstructionKind::PackedLoad256 { byte_offset }
                | SelectedInstructionKind::PackedStore256 { byte_offset }
                    if vector_bytes == 32 =>
                {
                    byte_offset
                }
                SelectedInstructionKind::PackedLoad512 { byte_offset }
                | SelectedInstructionKind::PackedStore512 { byte_offset }
                    if vector_bytes == 64 =>
                {
                    byte_offset
                }
                _ => continue,
            };
            let Some(op0) = inst.operands.first() else {
                continue;
            };
            let Some(&(_, slot, base_off)) = analysis.ptr_to_slot_global.get(&op0.virtual_register)
            else {
                continue;
            };
            let Some(total_off) = base_off.checked_add(byte_offset) else {
                continue;
            };
            let size = slot_sizes.get(&slot).copied().unwrap_or(0);
            if (total_off as usize) + vector_bytes as usize <= size {
                chunks.push((slot, total_off));
            }
        }
    }
    if !chunks.is_sorted() {
        chunks.sort_unstable();
    }
    chunks.dedup();
    let m = chunks.len();
    let n = function.blocks.len();
    if m == 0 || n == 0 {
        return (chunks, ChunkLiveBitset::empty());
    }
    // `chunks` is sorted by `(slot, offset)`, so each slot's chunk indices form one contiguous range.
    let mut slot_chunk_ranges: Vec<(LocalStorageSlotId, usize, usize)> = Vec::new();
    let mut ci = 0usize;
    while ci < m {
        let slot = chunks[ci].0;
        let start = ci;
        while ci < m && chunks[ci].0 == slot {
            ci += 1;
        }
        slot_chunk_ranges.push((slot, start, ci));
    }
    let chunk_range_for = |slot: LocalStorageSlotId| -> Option<std::ops::Range<usize>> {
        slot_chunk_ranges
            .binary_search_by_key(&slot, |&(s, _, _)| s)
            .ok()
            .map(|pos| slot_chunk_ranges[pos].1..slot_chunk_ranges[pos].2)
    };

    let words_per_block = m.div_ceil(64);
    let mut chunk_use = vec![0u64; n * words_per_block];
    let mut chunk_kill = vec![0u64; n * words_per_block];
    let mut edge_read_bits = vec![0u64; n * words_per_block];
    let full_mask = u64::MAX >> (64 - vector_bytes);
    let mut written_mask = vec![0u64; m];

    for (b_idx, block) in function.blocks.iter().enumerate() {
        written_mask.fill(0);
        let row_base = b_idx * words_per_block;
        for &(_, s) in analysis.edge_read_slots_for_block(b_idx) {
            if let Some(range) = chunk_range_for(s) {
                for ci in range {
                    edge_read_bits[row_base + (ci >> 6)] |= 1u64 << (ci & 63);
                }
            }
        }
        for inst in &block.instructions {
            if let Some((FrameStorageSlotId::Local(s), writes, byte_offset, width)) =
                direct_frame_access(&inst.kind)
            {
                if let Some(range) = chunk_range_for(s) {
                    for ci in range {
                        let mask =
                            overlap_mask(chunks[ci].1, byte_offset, width as u32, vector_bytes);
                        if mask != 0 {
                            if writes {
                                written_mask[ci] |= mask;
                                if written_mask[ci] == full_mask {
                                    chunk_kill[row_base + (ci >> 6)] |= 1u64 << (ci & 63);
                                }
                            } else if (mask & !written_mask[ci]) != 0 {
                                chunk_use[row_base + (ci >> 6)] |= 1u64 << (ci & 63);
                            }
                        }
                    }
                }
                continue;
            }
            if let Some((writes, byte_offset, width)) = pointer_access(&inst.kind) {
                if let Some(op0) = inst.operands.first()
                    && let Some(&(_, s, off)) =
                        analysis.ptr_to_slot_global.get(&op0.virtual_register)
                    && let Some(range) = chunk_range_for(s)
                {
                    if let Some(total_off) = off.checked_add(byte_offset) {
                        for ci in range {
                            let mask =
                                overlap_mask(chunks[ci].1, total_off, width as u32, vector_bytes);
                            if mask != 0 {
                                if writes {
                                    written_mask[ci] |= mask;
                                    if written_mask[ci] == full_mask {
                                        chunk_kill[row_base + (ci >> 6)] |= 1u64 << (ci & 63);
                                    }
                                } else if (mask & !written_mask[ci]) != 0 {
                                    chunk_use[row_base + (ci >> 6)] |= 1u64 << (ci & 63);
                                }
                            }
                        }
                    } else {
                        for ci in range {
                            if written_mask[ci] != full_mask {
                                chunk_use[row_base + (ci >> 6)] |= 1u64 << (ci & 63);
                            }
                        }
                    }
                }
                continue;
            }
            if !matches!(
                inst.kind,
                SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::AddressOffset { .. }
                    | SelectedInstructionKind::FrameAddress { .. }
            ) {
                for op in &inst.operands {
                    if !matches!(op.access, RegisterOperandAccess::Def)
                        && let Some(&(_, s, _)) =
                            analysis.ptr_to_slot_global.get(&op.virtual_register)
                        && let Some(range) = chunk_range_for(s)
                    {
                        for ci in range {
                            if written_mask[ci] != full_mask {
                                chunk_use[row_base + (ci >> 6)] |= 1u64 << (ci & 63);
                            }
                        }
                    }
                }
            }
        }
    }

    let live_in = solve_wide_chunk_liveness_worklist(
        n,
        words_per_block,
        cfg,
        &edge_read_bits,
        &chunk_use,
        &chunk_kill,
    );

    (
        chunks,
        ChunkLiveBitset {
            words: live_in,
            words_per_block,
        },
    )
}

fn solve_wide_chunk_liveness_worklist(
    block_count: usize,
    words_per_block: usize,
    cfg: &CfgInfo,
    edge_read_bits: &[u64],
    chunk_use: &[u64],
    chunk_kill: &[u64],
) -> Vec<u64> {
    let mut live_in = vec![0u64; block_count * words_per_block];
    if block_count == 0 || words_per_block == 0 {
        return live_in;
    }
    let mut out_row = vec![0u64; words_per_block];
    // Seed reachable blocks in RPO order so LIFO pops visit reverse-RPO first (1 pass on DAGs).
    let mut worklist: Vec<usize> = cfg.rpo.clone();
    let mut in_worklist = vec![false; block_count];
    for &block_index in &cfg.rpo {
        in_worklist[block_index] = true;
    }
    while let Some(block_index) = worklist.pop() {
        in_worklist[block_index] = false;
        let row_base = block_index * words_per_block;
        out_row.copy_from_slice(&edge_read_bits[row_base..row_base + words_per_block]);
        for &(_, succ_block) in cfg.succs(block_index) {
            let succ_base = succ_block * words_per_block;
            for word_index in 0..words_per_block {
                out_row[word_index] |= live_in[succ_base + word_index];
            }
        }
        let mut live_in_changed = false;
        for word_index in 0..words_per_block {
            let next_in = chunk_use[row_base + word_index]
                | (out_row[word_index] & !chunk_kill[row_base + word_index]);
            if next_in != live_in[row_base + word_index] {
                live_in[row_base + word_index] = next_in;
                live_in_changed = true;
            }
        }
        if live_in_changed {
            for &(pred_block, _) in cfg.incoming_edges(block_index) {
                if cfg.reachable[pred_block] && !in_worklist[pred_block] {
                    in_worklist[pred_block] = true;
                    worklist.push(pred_block);
                }
            }
        }
    }
    live_in
}

#[derive(Clone)]
struct WideBlockParameter {
    slot: LocalStorageSlotId,
    offset: u32,
    param_vreg: VirtualRegisterId,
    param_source_value: ValueId,
    parameter_index: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct SlotSplatRun {
    lane_bytes: u8,
    /// `None` for constant zero; `Some(v)` for a runtime or non-zero constant GPR.
    value: Option<VirtualRegisterId>,
    /// Masked constant lane value when known, so distinct `MaterializeI64` vregs
    /// carrying the same constant lane still coalesce into one splat.
    const_lane: Option<u64>,
    /// Bitmask of written lanes `0..(32 / lane_bytes)` starting at `base_off`.
    written_mask: u32,
}

#[inline]
fn splat_lane_mask(lane_bytes: u8) -> u64 {
    match lane_bytes {
        1 => 0xFF,
        2 => 0xFFFF,
        4 => 0xFFFF_FFFF,
        _ => u64::MAX,
    }
}

#[inline]
fn splat_full_mask(lane_bytes: u8) -> u32 {
    match lane_bytes {
        1 => u32::MAX,
        2 => 0x0000_FFFF,
        4 => 0x0000_00FF,
        _ => 0x0000_000F,
    }
}

#[derive(Clone)]
struct SavedVectorState<const WORDS: usize> {
    slot_vectors: Vec<((LocalStorageSlotId, u32), VirtualRegisterId)>,
    slot_qwords: Vec<(
        (LocalStorageSlotId, u32),
        [Option<VirtualRegisterId>; WORDS],
    )>,
    slot_splats: Vec<((LocalStorageSlotId, u32), SlotSplatRun)>,
    gpr_qword: Vec<(VirtualRegisterId, (VirtualRegisterId, u8))>,
    pending_flush: Vec<(LocalStorageSlotId, u32)>,
    ptr_origin: Vec<(VirtualRegisterId, (LocalStorageSlotId, u32))>,
}

fn has_fixed_or_tied(inst: &SelectedInstruction) -> bool {
    inst.operands
        .iter()
        .any(|o| o.fixed_view.is_some() || o.tied_to.is_some())
}

fn alloc_scratch_vreg(
    next_vreg_id: &mut u32,
    added_vregs: &mut Vec<VirtualRegister>,
    scalar_type: ScalarType,
    class: RegisterClassId,
    inst_id: SelectedInstructionId,
    operand: u16,
) -> VirtualRegisterId {
    let id = VirtualRegisterId(*next_vreg_id);
    *next_vreg_id = next_vreg_id.saturating_add(1);
    added_vregs.push(VirtualRegister {
        id,
        scalar_type,
        class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: inst_id,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    id
}

fn gpr_u64_scalar_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type"))
}

fn build_inst(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    key: RegisterConstraintKey,
    row: &RegisterInstructionConstraint,
    vregs: &[VirtualRegisterId],
    provenance: SelectedInstructionProvenance,
) -> SelectedInstruction {
    SelectedInstruction {
        id,
        kind,
        constraint: key,
        operands: make_operands(row, vregs),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance,
    }
}

/// Promote loop-carried slots to YMM or ZMM block parameters. Each pass
/// tracks one vector width and treats accesses at other widths as overlapping
/// memory operations. WORDS counts the eight-byte transfers in a full copy.
///
/// Returns the set of non-escaping local slots (including
/// `StructuralBlockParameter` and `EdgeSnapshot` slots) so the subsequent
/// `dce_and_copy_prop` pass can eliminate dead local stores into them.
pub(super) fn promote_wide_vectors<const WORDS: usize>(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    slot_sizes: &SlotMap<usize>,
    multi_def_vregs: &VregSet,
    next_inst_id: &mut u32,
    next_vreg_id: &mut u32,
    next_value_id: &mut u64,
    parameter_budget: &mut VectorParameterBudget,
    mem_delete: &mut InstSet,
) -> Result<(Vec<LocalStorageSlotId>, Vec<(usize, LocalStorageSlotId)>), StructuralRewriteError> {
    let use_zmm = WORDS == 8;
    let vector_bytes = (WORDS * 8) as u32;
    let vector_type = if use_zmm {
        ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 512).expect("u512 integer type"),
        )
    } else {
        packed_vec256_scalar_type()
    };
    let copy_kind = if use_zmm {
        SelectedInstructionKind::PackedCopy512Reg
    } else {
        SelectedInstructionKind::PackedCopy256Reg
    };
    if !function.boundary_settlements.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let Some(vector_keys) = WideVectorKeys::resolve(environment, keys, use_zmm) else {
        return Ok((Vec::new(), Vec::new()));
    };
    if !function.blocks.iter().any(|block| {
        block.instructions.iter().any(|instruction| {
            if use_zmm {
                matches!(
                    instruction.kind,
                    SelectedInstructionKind::PackedLoad512 { .. }
                        | SelectedInstructionKind::PackedStore512 { .. }
                )
            } else {
                is_vec256_instruction(&instruction.kind)
            }
        })
    }) {
        return Ok((Vec::new(), Vec::new()));
    }

    let analysis = analyze_wide_slots(function, slot_sizes, multi_def_vregs);
    let cfg = analyze_cfg(function, wide_promotion_barrier);
    let n = function.blocks.len();
    let entry_idx = function.block_index(function.entry_block).unwrap_or(0);
    let flag_units: &[register_model::RegisterUnitId] = environment
        .physical()
        .model()
        .view_named("condition_flags")
        .map_or(&[], |view| view.units.as_slice());
    let frame_address_clobbers_flags = !flag_units.is_empty()
        && vector_keys
            .frame_address_row
            .clobbers
            .iter()
            .any(|unit| flag_units.contains(unit));
    let flags_live_on_entry = if frame_address_clobbers_flags {
        super::strength_reduce::compute_flags_live_on_entry(&function.blocks, flag_units)
    } else {
        vec![false; n]
    };
    let mut obligation_read_insts = InstSet::new();
    for access in &function.memory_accesses {
        if super::licm::is_obligation_read_role(&access.role) {
            obligation_read_insts.insert(access.instruction);
        }
    }

    // Any reachable non-entry block with a single incoming edge (even from a
    // ConditionalBranch) is strictly dominated by its unique predecessor and can
    // inherit its symbolic vector state directly without BlockParameters.
    const NO_INDEX: u32 = u32::MAX;
    let mut inherits_from_pred: Vec<u32> = vec![NO_INDEX; n];
    for p in 0..n {
        if !cfg.reachable[p] {
            continue;
        }
        let succs = terminator_successors(&function.blocks[p].terminator);
        for &(edge_ord, s) in cfg.succs(p) {
            let Some(edge) = succs.get(edge_ord) else {
                continue;
            };
            let structural_ok = edge.structural_case.is_none()
                && (matches!(edge.role, SelectedSuccessorRole::EdgeTransferContinuation)
                    || edge.structural_bindings.iter().all(|sb| {
                        matches!(
                            sb.transport,
                            selected_instructions::SelectedStructuralTransport::Unused
                        )
                    }));
            if cfg.reachable[s]
                && s != entry_idx
                && s != p
                && cfg.incoming_edges(s).len() == 1
                && structural_ok
                && (!frame_address_clobbers_flags || !flags_live_on_entry[s])
                && let Ok(p_u32) = u32::try_from(p)
                && p_u32 != NO_INDEX
            {
                inherits_from_pred[s] = p_u32;
            }
        }
    }

    let any_param_candidate_block = analysis.ptr_to_slot_global.len() > 0
        && (0..n).any(|block_index| {
            cfg.reachable[block_index]
                && block_index != entry_idx
                && inherits_from_pred[block_index] == NO_INDEX
                && !cfg.incoming_edges(block_index).is_empty()
                && !cfg.in_call_cycle[block_index]
                && matches!(
                    function.blocks[block_index].origin,
                    SelectedBlockOrigin::Source(_)
                )
        });
    let (chunks, chunk_live_in) = if any_param_candidate_block {
        compute_wide_chunk_liveness(vector_bytes, function, slot_sizes, &analysis, &cfg)
    } else {
        (Vec::new(), ChunkLiveBitset::empty())
    };

    let initial_next_vreg_id = *next_vreg_id;
    let mut added_vregs: Vec<VirtualRegister> = Vec::new();
    let mut block_vector_parameters = WideBlockParameterTable::empty();
    let mut param_chunk_by_vreg: Vec<(VirtualRegisterId, (LocalStorageSlotId, u32))> = Vec::new();

    if !chunks.is_empty() {
        let mut max_existing_param_by_block: Vec<u32> = vec![NO_INDEX; n];
        for r in &function.virtual_registers {
            if let VirtualRegisterOrigin::BlockParameter {
                block,
                parameter_index,
                ..
            } = r.origin
                && let Some(block_pos) = function.block_index(block)
            {
                let param_u32 = u32::try_from(parameter_index).unwrap_or(NO_INDEX - 1);
                let slot_entry = &mut max_existing_param_by_block[block_pos];
                *slot_entry = if *slot_entry == NO_INDEX {
                    param_u32
                } else {
                    (*slot_entry).max(param_u32)
                };
            }
        }
        for b in 0..n {
            let b_u32 = u32::try_from(b).unwrap_or(NO_INDEX);
            let empty_pass_through = function.blocks[b].instructions.is_empty()
                && !cfg.succs(b).is_empty()
                && b_u32 != NO_INDEX
                && cfg
                    .succs(b)
                    .iter()
                    .all(|&(_, succ_idx)| inherits_from_pred[succ_idx] == b_u32);
            if !cfg.reachable[b]
                || b == entry_idx
                || inherits_from_pred[b] != NO_INDEX
                || cfg.incoming_edges(b).is_empty()
                || cfg.in_call_cycle[b]
                || (frame_address_clobbers_flags && flags_live_on_entry[b] && !empty_pass_through)
            {
                continue;
            }
            if !matches!(function.blocks[b].origin, SelectedBlockOrigin::Source(_)) {
                continue;
            }
            let source_block = function.blocks[b].source_block();
            let mut base_len: Option<usize> = None;
            let mut edges_ok = true;
            for &(p, edge_ord) in cfg.incoming_edges(b) {
                let succs = terminator_successors(&function.blocks[p].terminator);
                let Some(edge) = succs.get(edge_ord) else {
                    edges_ok = false;
                    break;
                };
                let structural_ok = edge.structural_case.is_none()
                    && (matches!(edge.role, SelectedSuccessorRole::EdgeTransferContinuation)
                        || edge.structural_bindings.iter().all(|sb| {
                            matches!(
                                sb.transport,
                                selected_instructions::SelectedStructuralTransport::Unused
                            )
                        }));
                if !cfg.reachable[p]
                    || (frame_address_clobbers_flags && flags_live_on_entry[p])
                    || edge.psi_edge.is_none()
                    || matches!(edge.role, SelectedSuccessorRole::CaseDispatchContinuation)
                    || !structural_ok
                {
                    edges_ok = false;
                    break;
                }
                if let Some(prev_len) = base_len {
                    if prev_len != edge.bindings.len() {
                        edges_ok = false;
                        break;
                    }
                } else {
                    base_len = Some(edge.bindings.len());
                }
            }
            let Some(base_len) = base_len.filter(|_| edges_ok) else {
                continue;
            };
            let max_slot = max_existing_param_by_block[b];
            let existing_params_ok = max_slot == NO_INDEX || (max_slot as usize) < base_len;
            if !existing_params_ok {
                continue;
            }

            let param_block_start = block_vector_parameters.begin_block();
            let mut block_param_count = 0usize;
            let mut param_idx = base_len;
            for (ci, &(slot, offset)) in chunks.iter().enumerate() {
                if block_param_count >= MAX_WIDE_PARAMETERS_PER_BLOCK {
                    break;
                }
                if !chunk_live_in.is_live(b, ci) || analysis.is_edge_written_slot(b, slot) {
                    continue;
                }
                if !parameter_budget.reserve(b) {
                    break;
                }
                let param_vreg = VirtualRegisterId(*next_vreg_id);
                *next_vreg_id = next_vreg_id.saturating_add(1);
                let param_source_value = alloc_value_id(next_value_id);
                let position =
                    u32::try_from(param_idx).map_err(|_| StructuralRewriteError::custody())?;
                added_vregs.push(VirtualRegister {
                    id: param_vreg,
                    scalar_type: vector_type,
                    class: vector_keys.vector_class,
                    origin: VirtualRegisterOrigin::BlockParameter {
                        source_value: param_source_value,
                        block: function.blocks[b].id,
                        parameter_index: param_idx,
                    },
                    definition_site: Some(ValueDefinitionSite::BlockParameter {
                        block: source_block,
                        position,
                    }),
                    entry_fixed_view: None,
                });
                block_vector_parameters.push_param(WideBlockParameter {
                    slot,
                    offset,
                    param_vreg,
                    param_source_value,
                    parameter_index: param_idx,
                });
                param_chunk_by_vreg.push((param_vreg, (slot, offset)));
                block_param_count += 1;
                param_idx += 1;
            }
            block_vector_parameters.finish_block(b, param_block_start);
        }
    }

    let mut const_gprs: StampMap<u64> = StampMap::new();
    if !use_zmm && !analysis.non_escaping_slots.is_empty() {
        for block in &function.blocks {
            for inst in &block.instructions {
                if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                    && inst.operands.len() == 1
                    && let Some(bits) = integer_value_to_u64(value)
                {
                    let dst = inst.operands[0].virtual_register;
                    if !multi_def_vregs.contains(&dst) {
                        const_gprs.insert(dst.0, bits);
                    }
                } else if let SelectedInstructionKind::CopyI64 = inst.kind
                    && inst.operands.len() == 2
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if !multi_def_vregs.contains(&dst)
                        && let Some(&value) = const_gprs.get(src.0)
                    {
                        const_gprs.insert(dst.0, value);
                    }
                }
            }
        }
    }

    let mut forwarded_state: Vec<Option<SavedVectorState<WORDS>>> = vec![None; n];
    let mut def_info: StampMap<(usize, bool)> = StampMap::new();
    let mut last_use: StampMap<usize> = StampMap::new();
    let mut flush_offsets_scratch: Vec<u32> = Vec::new();
    let mut pending_scratch: Vec<(LocalStorageSlotId, u32)> = Vec::new();
    let mut inheriting_succs: Vec<usize> = Vec::new();
    let mut resolved_edge_spans: Vec<(usize, usize, usize)> = Vec::new();
    let mut resolved_edge_pairs: Vec<(usize, VirtualRegisterId)> = Vec::new();
    let mut chunk_final_arg: Vec<((LocalStorageSlotId, u32), VirtualRegisterId)> = Vec::new();
    let mut used_arg_chunk: Vec<(VirtualRegisterId, (LocalStorageSlotId, u32))> = Vec::new();
    let mut final_bindings_scratch: Vec<(usize, VirtualRegisterId, ValueId)> = Vec::new();

    for &block_idx in &cfg.rpo {
        let mut slot_vectors: Vec<((LocalStorageSlotId, u32), VirtualRegisterId)> = Vec::new();
        let mut slot_qwords: Vec<(
            (LocalStorageSlotId, u32),
            [Option<VirtualRegisterId>; WORDS],
        )> = Vec::new();
        let mut slot_splats: Vec<((LocalStorageSlotId, u32), SlotSplatRun)> = Vec::new();
        let mut gpr_qword: Vec<(VirtualRegisterId, (VirtualRegisterId, u8))> = Vec::new();
        let mut pending_flush: Vec<(LocalStorageSlotId, u32)> = Vec::new();
        let mut external_vectors: Vec<((VirtualRegisterId, u32), VirtualRegisterId)> = Vec::new();
        let mut ptr_origin: Vec<(VirtualRegisterId, (LocalStorageSlotId, u32))> = Vec::new();
        let mut local_addr: Vec<((LocalStorageSlotId, u32), VirtualRegisterId)> = Vec::new();

        if let Some(saved) = forwarded_state[block_idx].take() {
            slot_vectors = saved.slot_vectors;
            slot_qwords = saved.slot_qwords;
            slot_splats = saved.slot_splats;
            gpr_qword = saved.gpr_qword;
            pending_flush = saved.pending_flush;
            ptr_origin = saved.ptr_origin;
        } else {
            if block_idx != entry_idx && analysis.ptr_to_slot_global.len() > 0 {
                for (vreg, &(def_b, slot, offset)) in analysis.ptr_to_slot_global.iter() {
                    if def_b != block_idx && cfg.dom.dominates(def_b, block_idx) {
                        // `VregMap::iter()` yields keys in strictly ascending `VirtualRegisterId` order.
                        ptr_origin.push((vreg, (slot, offset)));
                    }
                }
            }
            for vp in block_vector_parameters.block_slice(block_idx) {
                sorted_map_insert(&mut slot_vectors, (vp.slot, vp.offset), vp.param_vreg);
                sorted_set_insert(&mut pending_flush, (vp.slot, vp.offset));
            }
        }

        let orig_instructions = std::mem::take(&mut function.blocks[block_idx].instructions);
        let orig_len = orig_instructions.len();
        let flags_live_before: Vec<bool> = if frame_address_clobbers_flags {
            let mut live_before = vec![false; orig_len + 1];
            let term = terminator_instruction(&function.blocks[block_idx].terminator);
            let term_reads_flags = term.implicit_uses.iter().any(|u| flag_units.contains(u));
            let term_kills_flags = term
                .implicit_defs
                .iter()
                .chain(&term.clobbers)
                .any(|u| flag_units.contains(u));
            let mut live = term_reads_flags
                || (!term_kills_flags
                    && !super::strength_reduce::flags_dead_into_successors(
                        &function.blocks[block_idx].terminator,
                        &flags_live_on_entry,
                    ));
            live_before[orig_len] = live;
            for idx in (0..orig_len).rev() {
                let inst = &orig_instructions[idx];
                if inst
                    .implicit_defs
                    .iter()
                    .chain(&inst.clobbers)
                    .any(|u| flag_units.contains(u))
                {
                    live = false;
                }
                if inst.implicit_uses.iter().any(|u| flag_units.contains(u)) {
                    live = true;
                }
                live_before[idx] = live;
            }
            live_before
        } else {
            Vec::new()
        };

        let mut out: Vec<SelectedInstruction> = Vec::with_capacity(orig_len);

        let emit_local_addr =
            |slot: LocalStorageSlotId,
             offset: u32,
             flags_live_here: bool,
             out: &mut Vec<SelectedInstruction>,
             local_addr: &mut Vec<((LocalStorageSlotId, u32), VirtualRegisterId)>,
             next_inst_id: &mut u32,
             next_vreg_id: &mut u32,
             added_vregs: &mut Vec<VirtualRegister>|
             -> VirtualRegisterId {
                if let Some(&address) = sorted_map_get(local_addr, (slot, offset)) {
                    return address;
                }
                let id = SelectedInstructionId(*next_inst_id);
                *next_inst_id = next_inst_id.saturating_add(1);
                let vreg = alloc_scratch_vreg(
                    next_vreg_id,
                    added_vregs,
                    gpr_u64_scalar_type(),
                    vector_keys.gpr64_class,
                    id,
                    0,
                );
                let frame_addr_inst = build_inst(
                    id,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: offset,
                    },
                    vector_keys.frame_address_key,
                    vector_keys.frame_address_row,
                    &[vreg],
                    SelectedInstructionProvenance::default(),
                );
                if frame_address_clobbers_flags && flags_live_here {
                    // `FrameAddress` has no input registers and may clobber
                    // `condition_flags` (e.g. over-aligned 32/64-byte stack
                    // slots on x86-64). Hoist it above the live flag producer
                    // so we never clobber live flags before a branch/select.
                    let mut insert_pos = 0usize;
                    for pos in (1..=out.len()).rev() {
                        let prev = &out[pos - 1];
                        let kills_flags = prev
                            .implicit_defs
                            .iter()
                            .chain(&prev.clobbers)
                            .any(|u| flag_units.contains(u));
                        let reads_flags = prev.implicit_uses.iter().any(|u| flag_units.contains(u));
                        if kills_flags && !reads_flags {
                            insert_pos = pos - 1;
                            break;
                        }
                    }
                    out.insert(insert_pos, frame_addr_inst);
                } else {
                    out.push(frame_addr_inst);
                }
                sorted_map_insert(local_addr, (slot, offset), vreg);
                vreg
            };

        let flush_chunk = |slot: LocalStorageSlotId,
                           off: u32,
                           flags_live_here: bool,
                           out: &mut Vec<SelectedInstruction>,
                           slot_vectors: &[((LocalStorageSlotId, u32), VirtualRegisterId)],
                           pending_flush: &mut Vec<(LocalStorageSlotId, u32)>,
                           local_addr: &mut Vec<((LocalStorageSlotId, u32), VirtualRegisterId)>,
                           next_inst_id: &mut u32,
                           next_vreg_id: &mut u32,
                           added_vregs: &mut Vec<VirtualRegister>| {
            if !sorted_set_remove(pending_flush, (slot, off)) {
                return;
            }
            let Some(&vector_register) = sorted_map_get(slot_vectors, (slot, off)) else {
                return;
            };
            let address = emit_local_addr(
                slot,
                off,
                flags_live_here,
                out,
                local_addr,
                next_inst_id,
                next_vreg_id,
                added_vregs,
            );
            let store_id = SelectedInstructionId(*next_inst_id);
            *next_inst_id = next_inst_id.saturating_add(1);
            out.push(build_inst(
                store_id,
                if use_zmm {
                    SelectedInstructionKind::PackedStore512 { byte_offset: 0 }
                } else {
                    SelectedInstructionKind::PackedStore256 { byte_offset: 0 }
                },
                vector_keys.store_key,
                vector_keys.store_row,
                &[address, vector_register],
                SelectedInstructionProvenance::default(),
            ));
        };

        let mut flush_overlapping =
            |slot: LocalStorageSlotId,
             start: u32,
             len: u32,
             flags_live_here: bool,
             out: &mut Vec<SelectedInstruction>,
             slot_vectors: &[((LocalStorageSlotId, u32), VirtualRegisterId)],
             pending_flush: &mut Vec<(LocalStorageSlotId, u32)>,
             local_addr: &mut Vec<((LocalStorageSlotId, u32), VirtualRegisterId)>,
             next_inst_id: &mut u32,
             next_vreg_id: &mut u32,
             added_vregs: &mut Vec<VirtualRegister>| {
                if pending_flush.is_empty() {
                    return;
                }
                let end = start.saturating_add(len);
                // `pending_flush` is already sorted by `(slot, offset)`.
                flush_offsets_scratch.clear();
                flush_offsets_scratch.extend(pending_flush.iter().filter_map(|&(s, off)| {
                    (s == slot && off < end && start < off.saturating_add(vector_bytes))
                        .then_some(off)
                }));
                for &off in &flush_offsets_scratch {
                    flush_chunk(
                        slot,
                        off,
                        flags_live_here,
                        out,
                        slot_vectors,
                        pending_flush,
                        local_addr,
                        next_inst_id,
                        next_vreg_id,
                        added_vregs,
                    );
                }
            };

        let invalidate_overlapping =
            |slot: LocalStorageSlotId,
             start: u32,
             len: u32,
             slot_vectors: &mut Vec<((LocalStorageSlotId, u32), VirtualRegisterId)>,
             slot_qwords: &mut Vec<(
                (LocalStorageSlotId, u32),
                [Option<VirtualRegisterId>; WORDS],
            )>,
             slot_splats: &mut Vec<((LocalStorageSlotId, u32), SlotSplatRun)>,
             pending_flush: &mut Vec<(LocalStorageSlotId, u32)>| {
                let end = start.saturating_add(len);
                slot_vectors.retain(|&((s, off), _)| {
                    !(s == slot && off < end && start < off.saturating_add(vector_bytes))
                });
                slot_qwords.retain(|&((s, off), _)| {
                    !(s == slot && off < end && start < off.saturating_add(vector_bytes))
                });
                slot_splats.retain(|&((s, off), _)| {
                    !(s == slot && off < end && start < off.saturating_add(vector_bytes))
                });
                pending_flush.retain(|&(s, off)| {
                    !(s == slot && off < end && start < off.saturating_add(vector_bytes))
                });
            };

        let record_splat_store =
            |slot: LocalStorageSlotId,
             total_off: u32,
             lane_bytes: u8,
             val: VirtualRegisterId,
             out: &mut Vec<SelectedInstruction>,
             slot_vectors: &mut Vec<((LocalStorageSlotId, u32), VirtualRegisterId)>,
             slot_qwords: &mut Vec<(
                (LocalStorageSlotId, u32),
                [Option<VirtualRegisterId>; WORDS],
            )>,
             slot_splats: &mut Vec<((LocalStorageSlotId, u32), SlotSplatRun)>,
             pending_flush: &mut Vec<(LocalStorageSlotId, u32)>,
             next_inst_id: &mut u32,
             next_vreg_id: &mut u32,
             added_vregs: &mut Vec<VirtualRegister>| {
                // Only the 256-bit forms have scalar broadcast constraints.
                if use_zmm {
                    invalidate_overlapping(
                        slot,
                        total_off,
                        u32::from(lane_bytes),
                        slot_vectors,
                        slot_qwords,
                        slot_splats,
                        pending_flush,
                    );
                    return;
                }
                let const_lane = const_gprs
                    .get(val.0)
                    .copied()
                    .map(|c| c & splat_lane_mask(lane_bytes));
                let is_zero = const_lane == Some(0);
                let matched_pos = slot_splats.iter().position(|&((s, base_off), run)| {
                    s == slot
                        && run.lane_bytes == lane_bytes
                        && total_off >= base_off
                        && total_off - base_off < 32
                        && (total_off - base_off).is_multiple_of(u32::from(lane_bytes))
                        && if is_zero {
                            run.value.is_none()
                        } else {
                            run.value == Some(val)
                                || (const_lane.is_some() && run.const_lane == const_lane)
                        }
                });
                if let Some(pos) = matched_pos {
                    let base_off = slot_splats[pos].0.1;
                    let lane_idx = (total_off - base_off) / u32::from(lane_bytes);
                    slot_splats[pos].1.written_mask |= 1u32 << lane_idx;
                    if slot_splats[pos].1.written_mask == splat_full_mask(lane_bytes) {
                        slot_splats.remove(pos);
                        invalidate_overlapping(
                            slot,
                            base_off,
                            vector_bytes,
                            slot_vectors,
                            slot_qwords,
                            slot_splats,
                            pending_flush,
                        );
                        let synth_id = SelectedInstructionId(*next_inst_id);
                        *next_inst_id = next_inst_id.saturating_add(1);
                        let vector_register = if is_zero
                            && let (Some(z_key), Some(z_row)) = (
                                vector_keys.materialize_zero_256_key,
                                vector_keys.materialize_zero_256_row,
                            ) {
                            let vreg = alloc_scratch_vreg(
                                next_vreg_id,
                                added_vregs,
                                vector_type,
                                vector_keys.vector_class,
                                synth_id,
                                0,
                            );
                            out.push(build_inst(
                                synth_id,
                                SelectedInstructionKind::PackedMaterializeZero256,
                                z_key,
                                z_row,
                                &[vreg],
                                SelectedInstructionProvenance::default(),
                            ));
                            vreg
                        } else {
                            let vreg = alloc_scratch_vreg(
                                next_vreg_id,
                                added_vregs,
                                vector_type,
                                vector_keys.vector_class,
                                synth_id,
                                1,
                            );
                            out.push(build_inst(
                                synth_id,
                                SelectedInstructionKind::PackedBroadcastGpr256 { lane_bytes },
                                vector_keys.load_key,
                                vector_keys.load_row,
                                &[val, vreg],
                                SelectedInstructionProvenance::default(),
                            ));
                            vreg
                        };
                        sorted_map_insert(slot_vectors, (slot, base_off), vector_register);
                    } else {
                        // Invalidate any cached vector, qword, pending flush, or other splat
                        // run overlapping this lane write so subsequent loads never forward
                        // stale pre-store contents.
                        let end = total_off.saturating_add(u32::from(lane_bytes));
                        slot_vectors.retain(|&((s, off), _)| {
                            !(s == slot
                                && off < end
                                && total_off < off.saturating_add(vector_bytes))
                        });
                        slot_qwords.retain(|&((s, off), _)| {
                            !(s == slot
                                && off < end
                                && total_off < off.saturating_add(vector_bytes))
                        });
                        slot_splats.retain(|&((s, off), _)| {
                            !(s == slot
                                && off != base_off
                                && off < end
                                && total_off < off.saturating_add(vector_bytes))
                        });
                        pending_flush.retain(|&(s, off)| {
                            !(s == slot
                                && off < end
                                && total_off < off.saturating_add(vector_bytes))
                        });
                    }
                } else {
                    invalidate_overlapping(
                        slot,
                        total_off,
                        u32::from(lane_bytes),
                        slot_vectors,
                        slot_qwords,
                        slot_splats,
                        pending_flush,
                    );
                    if (total_off as usize) + vector_bytes as usize
                        <= slot_sizes.get(&slot).copied().unwrap_or(0)
                        && (is_zero || !multi_def_vregs.contains(&val))
                    {
                        sorted_map_insert(
                            slot_splats,
                            (slot, total_off),
                            SlotSplatRun {
                                lane_bytes,
                                value: if is_zero { None } else { Some(val) },
                                const_lane,
                                written_mask: 1,
                            },
                        );
                    }
                }
            };

        for (orig_idx, mut inst) in orig_instructions.into_iter().enumerate() {
            let flags_live_here = flags_live_before.get(orig_idx).copied().unwrap_or(false);
            if !has_fixed_or_tied(&inst) {
                #[allow(clippy::wildcard_enum_match_arm)]
                // Specialized wide vector fast paths; unmatched instructions fall through to general direct_frame_access/pointer_access/effect fallback below.
                match inst.kind {
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset,
                    } if inst.operands.len() == 1 => {
                        let dst = inst.operands[0].virtual_register;
                        sorted_map_remove(&mut gpr_qword, dst);
                        if sorted_set_contains(&analysis.non_escaping_slots, slot)
                            && !multi_def_vregs.contains(&dst)
                        {
                            sorted_map_insert(&mut ptr_origin, dst, (slot, byte_offset));
                            sorted_map_insert_if_vacant(&mut local_addr, (slot, byte_offset), dst);
                        }
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        sorted_map_remove(&mut gpr_qword, dst);
                        if !multi_def_vregs.contains(&dst) {
                            if let Some(&orig) = sorted_map_get(&ptr_origin, src) {
                                sorted_map_insert(&mut ptr_origin, dst, orig);
                            }
                            if let Some(&qw) = sorted_map_get(&gpr_qword, src) {
                                sorted_map_insert(&mut gpr_qword, dst, qw);
                            }
                        }
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::AddressOffset { byte_offset }
                        if inst.operands.len() == 2 =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        sorted_map_remove(&mut gpr_qword, dst);
                        if !multi_def_vregs.contains(&dst)
                            && let Some(&(slot, base_off)) = sorted_map_get(&ptr_origin, src)
                            && let Some(sum) = base_off.checked_add(byte_offset)
                        {
                            sorted_map_insert(&mut ptr_origin, dst, (slot, sum));
                        }
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::PackedLoad256 { byte_offset }
                    | SelectedInstructionKind::PackedLoad512 { byte_offset }
                        if inst.operands.len() == 2 && inst.constraint == vector_keys.load_key =>
                    {
                        let ptr = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let can_forward_load = !obligation_read_insts.contains(&inst.id)
                            && !inst.provenance.has_any_obligations()
                            && !inst.operands.iter().any(|o| o.early_clobber)
                            && inst.implicit_uses.is_empty()
                            && inst.implicit_defs.is_empty();
                        if let Some(&(slot, base_off)) = sorted_map_get(&ptr_origin, ptr) {
                            if let Some(total_off) = base_off.checked_add(byte_offset) {
                                if can_forward_load
                                    && let Some(&cached) =
                                        sorted_map_get(&slot_vectors, (slot, total_off))
                                {
                                    inst.kind = copy_kind;
                                    inst.constraint = vector_keys.copy_key;
                                    inst.operands =
                                        make_operands(vector_keys.copy_row, &[cached, dst]);
                                    inst.implicit_uses = vector_keys.copy_row.implicit_uses.clone();
                                    inst.implicit_defs = vector_keys.copy_row.implicit_defs.clone();
                                    inst.clobbers = vector_keys.copy_row.clobbers.clone();
                                    mem_delete.insert(inst.id);
                                    out.push(inst);
                                    continue;
                                }
                                flush_overlapping(
                                    slot,
                                    total_off,
                                    vector_bytes,
                                    flags_live_here,
                                    &mut out,
                                    &slot_vectors,
                                    &mut pending_flush,
                                    &mut local_addr,
                                    next_inst_id,
                                    next_vreg_id,
                                    &mut added_vregs,
                                );
                                if !multi_def_vregs.contains(&dst) {
                                    sorted_map_insert(&mut slot_vectors, (slot, total_off), dst);
                                }
                            } else {
                                let sz = slot_sizes.get(&slot).copied().unwrap_or(0) as u32;
                                flush_overlapping(
                                    slot,
                                    0,
                                    sz,
                                    flags_live_here,
                                    &mut out,
                                    &slot_vectors,
                                    &mut pending_flush,
                                    &mut local_addr,
                                    next_inst_id,
                                    next_vreg_id,
                                    &mut added_vregs,
                                );
                            }
                            out.push(inst);
                            continue;
                        }
                        if !multi_def_vregs.contains(&ptr) {
                            if can_forward_load
                                && let Some(&cached) =
                                    sorted_map_get(&external_vectors, (ptr, byte_offset))
                            {
                                inst.kind = copy_kind;
                                inst.constraint = vector_keys.copy_key;
                                inst.operands = make_operands(vector_keys.copy_row, &[cached, dst]);
                                inst.implicit_uses = vector_keys.copy_row.implicit_uses.clone();
                                inst.implicit_defs = vector_keys.copy_row.implicit_defs.clone();
                                inst.clobbers = vector_keys.copy_row.clobbers.clone();
                                mem_delete.insert(inst.id);
                                out.push(inst);
                                continue;
                            }
                            if !multi_def_vregs.contains(&dst) {
                                sorted_map_insert(&mut external_vectors, (ptr, byte_offset), dst);
                            }
                        }
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::PackedStore256 { byte_offset }
                    | SelectedInstructionKind::PackedStore512 { byte_offset }
                        if inst.operands.len() == 2 && inst.constraint == vector_keys.store_key =>
                    {
                        let ptr = inst.operands[0].virtual_register;
                        let val = inst.operands[1].virtual_register;
                        if let Some(&(slot, base_off)) = sorted_map_get(&ptr_origin, ptr) {
                            if let Some(total_off) = base_off.checked_add(byte_offset) {
                                // Flush any partially overlapping pending chunks (not exact match).
                                if !pending_flush.is_empty() {
                                    let end = total_off.saturating_add(vector_bytes);
                                    pending_scratch.clear();
                                    pending_scratch.extend(pending_flush.iter().copied().filter(
                                        |&(s, off)| {
                                            s == slot
                                                && off != total_off
                                                && off < end
                                                && total_off < off.saturating_add(vector_bytes)
                                        },
                                    ));
                                    for &(flush_slot, off) in &pending_scratch {
                                        flush_chunk(
                                            flush_slot,
                                            off,
                                            flags_live_here,
                                            &mut out,
                                            &slot_vectors,
                                            &mut pending_flush,
                                            &mut local_addr,
                                            next_inst_id,
                                            next_vreg_id,
                                            &mut added_vregs,
                                        );
                                    }
                                }
                                invalidate_overlapping(
                                    slot,
                                    total_off,
                                    vector_bytes,
                                    &mut slot_vectors,
                                    &mut slot_qwords,
                                    &mut slot_splats,
                                    &mut pending_flush,
                                );
                                if !multi_def_vregs.contains(&val) {
                                    sorted_map_insert(&mut slot_vectors, (slot, total_off), val);
                                }
                            } else {
                                let sz = slot_sizes.get(&slot).copied().unwrap_or(0) as u32;
                                flush_overlapping(
                                    slot,
                                    0,
                                    sz,
                                    flags_live_here,
                                    &mut out,
                                    &slot_vectors,
                                    &mut pending_flush,
                                    &mut local_addr,
                                    next_inst_id,
                                    next_vreg_id,
                                    &mut added_vregs,
                                );
                                invalidate_overlapping(
                                    slot,
                                    0,
                                    sz,
                                    &mut slot_vectors,
                                    &mut slot_qwords,
                                    &mut slot_splats,
                                    &mut pending_flush,
                                );
                            }
                        } else {
                            external_vectors.clear();
                        }
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::Load64 { byte_offset } if inst.operands.len() == 2 => {
                        let ptr = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        sorted_map_remove(&mut gpr_qword, dst);
                        if let Some(&(slot, base_off)) = sorted_map_get(&ptr_origin, ptr) {
                            if let Some(total_off) = base_off.checked_add(byte_offset) {
                                if !multi_def_vregs.contains(&dst) {
                                    let min_chunk_offset =
                                        total_off.saturating_sub(vector_bytes.saturating_sub(1));
                                    let start_index =
                                        slot_vectors.partition_point(|&((s, c_off), _)| {
                                            (s, c_off) < (slot, min_chunk_offset)
                                        });
                                    let matched = slot_vectors[start_index..]
                                        .iter()
                                        .take_while(|&&((s, c_off), _)| {
                                            s == slot && c_off <= total_off
                                        })
                                        .find_map(|&((_, c_off), vector_register)| {
                                            let delta = total_off - c_off;
                                            (delta < vector_bytes && delta.is_multiple_of(8))
                                                .then_some((vector_register, (delta / 8) as u8))
                                        });
                                    if let Some(qw) = matched {
                                        sorted_map_insert(&mut gpr_qword, dst, qw);
                                    }
                                }
                                flush_overlapping(
                                    slot,
                                    total_off,
                                    8,
                                    flags_live_here,
                                    &mut out,
                                    &slot_vectors,
                                    &mut pending_flush,
                                    &mut local_addr,
                                    next_inst_id,
                                    next_vreg_id,
                                    &mut added_vregs,
                                );
                            } else {
                                let sz = slot_sizes.get(&slot).copied().unwrap_or(0) as u32;
                                flush_overlapping(
                                    slot,
                                    0,
                                    sz,
                                    flags_live_here,
                                    &mut out,
                                    &slot_vectors,
                                    &mut pending_flush,
                                    &mut local_addr,
                                    next_inst_id,
                                    next_vreg_id,
                                    &mut added_vregs,
                                );
                            }
                        }
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::Store {
                        byte_offset,
                        byte_size,
                    } if matches!(byte_size, 1 | 2 | 4 | 8) && inst.operands.len() == 2 => {
                        let ptr = inst.operands[0].virtual_register;
                        let val = inst.operands[1].virtual_register;
                        if let Some(&(slot, base_off)) = sorted_map_get(&ptr_origin, ptr) {
                            if let Some(total_off) = base_off.checked_add(byte_offset) {
                                flush_overlapping(
                                    slot,
                                    total_off,
                                    u32::from(byte_size),
                                    flags_live_here,
                                    &mut out,
                                    &slot_vectors,
                                    &mut pending_flush,
                                    &mut local_addr,
                                    next_inst_id,
                                    next_vreg_id,
                                    &mut added_vregs,
                                );
                                out.push(inst);
                                if byte_size == 8
                                    && let Some(&(vector_register, q)) =
                                        sorted_map_get(&gpr_qword, val)
                                    && let Some(chunk_off) = total_off.checked_sub(u32::from(q) * 8)
                                    && (chunk_off as usize) + vector_bytes as usize
                                        <= slot_sizes.get(&slot).copied().unwrap_or(0)
                                {
                                    let end = total_off.saturating_add(8);
                                    slot_vectors.retain(|&((s, off), _)| {
                                        !(s == slot
                                            && off < end
                                            && total_off < off.saturating_add(vector_bytes))
                                    });
                                    slot_splats.retain(|&((s, off), _)| {
                                        !(s == slot
                                            && off < end
                                            && total_off < off.saturating_add(vector_bytes))
                                    });
                                    slot_qwords.retain(|&((s, off), _)| {
                                        !(s == slot
                                            && off != chunk_off
                                            && off < end
                                            && total_off < off.saturating_add(vector_bytes))
                                    });
                                    let entry = sorted_map_get_or_insert(
                                        &mut slot_qwords,
                                        (slot, chunk_off),
                                        [None; WORDS],
                                    );
                                    entry[q as usize] = Some(vector_register);
                                    if *entry == [Some(vector_register); WORDS] {
                                        sorted_map_insert(
                                            &mut slot_vectors,
                                            (slot, chunk_off),
                                            vector_register,
                                        );
                                    }
                                } else {
                                    record_splat_store(
                                        slot,
                                        total_off,
                                        byte_size,
                                        val,
                                        &mut out,
                                        &mut slot_vectors,
                                        &mut slot_qwords,
                                        &mut slot_splats,
                                        &mut pending_flush,
                                        next_inst_id,
                                        next_vreg_id,
                                        &mut added_vregs,
                                    );
                                }
                            } else {
                                let sz = slot_sizes.get(&slot).copied().unwrap_or(0) as u32;
                                flush_overlapping(
                                    slot,
                                    0,
                                    sz,
                                    flags_live_here,
                                    &mut out,
                                    &slot_vectors,
                                    &mut pending_flush,
                                    &mut local_addr,
                                    next_inst_id,
                                    next_vreg_id,
                                    &mut added_vregs,
                                );
                                invalidate_overlapping(
                                    slot,
                                    0,
                                    sz,
                                    &mut slot_vectors,
                                    &mut slot_qwords,
                                    &mut slot_splats,
                                    &mut pending_flush,
                                );
                                out.push(inst);
                            }
                        } else {
                            external_vectors.clear();
                            out.push(inst);
                        }
                        continue;
                    }
                    SelectedInstructionKind::Store8Frame {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset,
                    }
                    | SelectedInstructionKind::Store16Frame {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset,
                    }
                    | SelectedInstructionKind::Store32Frame {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset,
                    }
                    | SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset,
                    } if !inst.operands.is_empty() => {
                        let byte_size: u8 = match inst.kind {
                            SelectedInstructionKind::Store8Frame { .. } => 1,
                            SelectedInstructionKind::Store16Frame { .. } => 2,
                            SelectedInstructionKind::Store32Frame { .. } => 4,
                            _ => 8,
                        };
                        let val = inst.operands[0].virtual_register;
                        if sorted_set_contains(&analysis.non_escaping_slots, slot) {
                            flush_overlapping(
                                slot,
                                byte_offset,
                                u32::from(byte_size),
                                flags_live_here,
                                &mut out,
                                &slot_vectors,
                                &mut pending_flush,
                                &mut local_addr,
                                next_inst_id,
                                next_vreg_id,
                                &mut added_vregs,
                            );
                            out.push(inst);
                            if byte_size == 8
                                && let Some(&(vector_register, q)) = sorted_map_get(&gpr_qword, val)
                                && let Some(chunk_off) = byte_offset.checked_sub(u32::from(q) * 8)
                                && (chunk_off as usize) + vector_bytes as usize
                                    <= slot_sizes.get(&slot).copied().unwrap_or(0)
                            {
                                let end = byte_offset.saturating_add(8);
                                slot_vectors.retain(|&((s, off), _)| {
                                    !(s == slot
                                        && off < end
                                        && byte_offset < off.saturating_add(vector_bytes))
                                });
                                slot_splats.retain(|&((s, off), _)| {
                                    !(s == slot
                                        && off < end
                                        && byte_offset < off.saturating_add(vector_bytes))
                                });
                                slot_qwords.retain(|&((s, off), _)| {
                                    !(s == slot
                                        && off != chunk_off
                                        && off < end
                                        && byte_offset < off.saturating_add(vector_bytes))
                                });
                                let entry = sorted_map_get_or_insert(
                                    &mut slot_qwords,
                                    (slot, chunk_off),
                                    [None; WORDS],
                                );
                                entry[q as usize] = Some(vector_register);
                                if *entry == [Some(vector_register); WORDS] {
                                    sorted_map_insert(
                                        &mut slot_vectors,
                                        (slot, chunk_off),
                                        vector_register,
                                    );
                                }
                            } else {
                                record_splat_store(
                                    slot,
                                    byte_offset,
                                    byte_size,
                                    val,
                                    &mut out,
                                    &mut slot_vectors,
                                    &mut slot_qwords,
                                    &mut slot_splats,
                                    &mut pending_flush,
                                    next_inst_id,
                                    next_vreg_id,
                                    &mut added_vregs,
                                );
                            }
                        } else {
                            // Direct frame stores to an escaped local slot may alias
                            // pointers cached in `external_vectors`.
                            external_vectors.clear();
                            out.push(inst);
                        }
                        continue;
                    }
                    // Fall through to the general exhaustive fallback below.
                    _ => {}
                }
            }

            // General fallback for all other instructions.
            if let Some((FrameStorageSlotId::Local(slot), writes, byte_offset, width)) =
                direct_frame_access(&inst.kind)
            {
                if sorted_set_contains(&analysis.non_escaping_slots, slot) {
                    flush_overlapping(
                        slot,
                        byte_offset,
                        width as u32,
                        flags_live_here,
                        &mut out,
                        &slot_vectors,
                        &mut pending_flush,
                        &mut local_addr,
                        next_inst_id,
                        next_vreg_id,
                        &mut added_vregs,
                    );
                    if writes {
                        invalidate_overlapping(
                            slot,
                            byte_offset,
                            width as u32,
                            &mut slot_vectors,
                            &mut slot_qwords,
                            &mut slot_splats,
                            &mut pending_flush,
                        );
                    }
                } else if writes {
                    // Direct frame writes to an escaped local slot may alias
                    // pointers cached in `external_vectors`.
                    external_vectors.clear();
                }
            } else if let Some((writes, byte_offset, width)) = pointer_access(&inst.kind) {
                if let Some(op0) = inst.operands.first()
                    && let Some(&(slot, base_off)) =
                        sorted_map_get(&ptr_origin, op0.virtual_register)
                {
                    if let Some(total_off) = base_off.checked_add(byte_offset) {
                        flush_overlapping(
                            slot,
                            total_off,
                            width as u32,
                            flags_live_here,
                            &mut out,
                            &slot_vectors,
                            &mut pending_flush,
                            &mut local_addr,
                            next_inst_id,
                            next_vreg_id,
                            &mut added_vregs,
                        );
                        // A scalar observation after a promoted loop can use the
                        // address just materialized for its flush. This releases
                        // the otherwise loop-live address of the original slot.
                        if use_zmm
                            && !writes
                            && !has_fixed_or_tied(&inst)
                            && !inst.operands[0].early_clobber
                            && matches!(op0.access, RegisterOperandAccess::Use)
                            && let Some(&address) = sorted_map_get(&local_addr, (slot, base_off))
                        {
                            inst.operands[0].virtual_register = address;
                        }
                        if writes {
                            invalidate_overlapping(
                                slot,
                                total_off,
                                width as u32,
                                &mut slot_vectors,
                                &mut slot_qwords,
                                &mut slot_splats,
                                &mut pending_flush,
                            );
                        }
                    } else {
                        let sz = slot_sizes.get(&slot).copied().unwrap_or(0) as u32;
                        flush_overlapping(
                            slot,
                            0,
                            sz,
                            flags_live_here,
                            &mut out,
                            &slot_vectors,
                            &mut pending_flush,
                            &mut local_addr,
                            next_inst_id,
                            next_vreg_id,
                            &mut added_vregs,
                        );
                        if writes {
                            invalidate_overlapping(
                                slot,
                                0,
                                sz,
                                &mut slot_vectors,
                                &mut slot_qwords,
                                &mut slot_splats,
                                &mut pending_flush,
                            );
                        }
                    }
                } else if writes {
                    external_vectors.clear();
                }
            } else if wide_promotion_barrier(&inst.kind) {
                if !pending_flush.is_empty() {
                    pending_scratch.clear();
                    pending_scratch.extend_from_slice(&pending_flush);
                    for &(slot, off) in &pending_scratch {
                        flush_chunk(
                            slot,
                            off,
                            flags_live_here,
                            &mut out,
                            &slot_vectors,
                            &mut pending_flush,
                            &mut local_addr,
                            next_inst_id,
                            next_vreg_id,
                            &mut added_vregs,
                        );
                    }
                }
                slot_vectors.clear();
                slot_qwords.clear();
                slot_splats.clear();
                gpr_qword.clear();
                external_vectors.clear();
            } else if inst.kind.machine_callee().is_some() {
                // analyze_wide_slots rejects every local whose address reaches a call.
                // Keep those private values virtual. Allocation sees late VZeroUpper
                // and uses IPRA (or full ABI clobbers) to choose safe homes or spill.
                external_vectors.clear();
            } else if register_op_purity(&inst.kind).is_none() {
                // An unknown memory op invalidates external vector cache, and
                // defensively flushes any local slot whose pointer it consumes.
                external_vectors.clear();
                for op in &inst.operands {
                    if !matches!(op.access, RegisterOperandAccess::Def)
                        && let Some(&(slot, _)) = sorted_map_get(&ptr_origin, op.virtual_register)
                    {
                        let sz = slot_sizes.get(&slot).copied().unwrap_or(0) as u32;
                        flush_overlapping(
                            slot,
                            0,
                            sz,
                            flags_live_here,
                            &mut out,
                            &slot_vectors,
                            &mut pending_flush,
                            &mut local_addr,
                            next_inst_id,
                            next_vreg_id,
                            &mut added_vregs,
                        );
                        invalidate_overlapping(
                            slot,
                            0,
                            sz,
                            &mut slot_vectors,
                            &mut slot_qwords,
                            &mut slot_splats,
                            &mut pending_flush,
                        );
                    }
                }
            }

            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    sorted_map_remove(&mut gpr_qword, op.virtual_register);
                    external_vectors.retain(|&((base, _), v)| {
                        base != op.virtual_register && v != op.virtual_register
                    });
                }
            }
            out.push(inst);
        }

        let block_idx_u32 = u32::try_from(block_idx).unwrap_or(NO_INDEX);
        inheriting_succs.clear();
        inheriting_succs.extend(cfg.succs(block_idx).iter().filter_map(|&(_, s)| {
            (block_idx_u32 != NO_INDEX && inherits_from_pred[s] == block_idx_u32).then_some(s)
        }));
        let all_succs_inherit = !cfg.succs(block_idx).is_empty()
            && inheriting_succs.len() == cfg.succs(block_idx).len();

        if all_succs_inherit {
            let saved = SavedVectorState {
                slot_vectors,
                slot_qwords,
                slot_splats,
                gpr_qword,
                pending_flush,
                ptr_origin,
            };
            if inheriting_succs.len() == 1 {
                forwarded_state[inheriting_succs[0]] = Some(saved);
            } else {
                for &target_idx in &inheriting_succs {
                    forwarded_state[target_idx] = Some(saved.clone());
                }
            }
        } else {
            let flags_live_at_terminator =
                flags_live_before.get(orig_len).copied().unwrap_or(false);
            // 1. Resolve incoming vector BlockParameter arguments for every promoted successor.
            resolved_edge_spans.clear();
            resolved_edge_pairs.clear();
            for &(edge_ord, succ_idx) in cfg.succs(block_idx) {
                let param_range = block_vector_parameters.block_range(succ_idx);
                if param_range.is_empty() {
                    continue;
                }
                let pair_start = resolved_edge_pairs.len();
                for param_pos in param_range {
                    let vp = &block_vector_parameters.params[param_pos];
                    let arg_vreg = if let Some(&existing_vreg) =
                        sorted_map_get(&slot_vectors, (vp.slot, vp.offset))
                    {
                        existing_vreg
                    } else {
                        flush_overlapping(
                            vp.slot,
                            vp.offset,
                            vector_bytes,
                            flags_live_at_terminator,
                            &mut out,
                            &slot_vectors,
                            &mut pending_flush,
                            &mut local_addr,
                            next_inst_id,
                            next_vreg_id,
                            &mut added_vregs,
                        );
                        let address = emit_local_addr(
                            vp.slot,
                            vp.offset,
                            flags_live_at_terminator,
                            &mut out,
                            &mut local_addr,
                            next_inst_id,
                            next_vreg_id,
                            &mut added_vregs,
                        );
                        let load_id = SelectedInstructionId(*next_inst_id);
                        *next_inst_id = next_inst_id.saturating_add(1);
                        let vreg = alloc_scratch_vreg(
                            next_vreg_id,
                            &mut added_vregs,
                            vector_type,
                            vector_keys.vector_class,
                            load_id,
                            1,
                        );
                        out.push(build_inst(
                            load_id,
                            if use_zmm {
                                SelectedInstructionKind::PackedLoad512 { byte_offset: 0 }
                            } else {
                                SelectedInstructionKind::PackedLoad256 { byte_offset: 0 }
                            },
                            vector_keys.load_key,
                            vector_keys.load_row,
                            &[address, vreg],
                            SelectedInstructionProvenance::default(),
                        ));
                        sorted_map_insert(&mut slot_vectors, (vp.slot, vp.offset), vreg);
                        vreg
                    };
                    resolved_edge_pairs.push((param_pos, arg_vreg));
                }
                resolved_edge_spans.push((edge_ord, pair_start, resolved_edge_pairs.len()));
            }

            // 2. Flush any pending BlockParameter chunks that may be observed in memory by an
            //    unpromoted non-inheriting successor or a `structural_bindings` edge read.
            //    `pending_flush` is already kept sorted by `(slot, offset)`.
            if !pending_flush.is_empty() {
                pending_scratch.clear();
                pending_scratch.extend_from_slice(&pending_flush);
                for &(slot, offset) in &pending_scratch {
                    let mut needs_flush = analysis.is_edge_read_slot(block_idx, slot);
                    if !needs_flush {
                        if let Ok(ci) = chunks.binary_search(&(slot, offset)) {
                            for &(_, succ_idx) in cfg.succs(block_idx) {
                                if block_idx_u32 != NO_INDEX
                                    && inherits_from_pred[succ_idx] == block_idx_u32
                                {
                                    continue;
                                }
                                if chunk_live_in.is_live(succ_idx, ci)
                                    && !block_vector_parameters
                                        .block_slice(succ_idx)
                                        .iter()
                                        .any(|vp| vp.slot == slot && vp.offset == offset)
                                {
                                    needs_flush = true;
                                    break;
                                }
                            }
                        } else if cfg.succs(block_idx).iter().any(|&(_, s)| {
                            block_idx_u32 == NO_INDEX || inherits_from_pred[s] != block_idx_u32
                        }) {
                            needs_flush = true;
                        }
                    }
                    if needs_flush {
                        flush_chunk(
                            slot,
                            offset,
                            flags_live_at_terminator,
                            &mut out,
                            &slot_vectors,
                            &mut pending_flush,
                            &mut local_addr,
                            next_inst_id,
                            next_vreg_id,
                            &mut added_vregs,
                        );
                    }
                }
            }

            // 3. Attach edge bindings, inserting at most one register copy per
            //    `(slot, offset)` chunk across all outgoing edges when needed to avoid
            //    duplicate edge arguments, `early_clobber`, or `SameHomeComponents`
            //    interference.
            if !resolved_edge_spans.is_empty() {
                def_info.clear();
                last_use.clear();
                for (inst_idx, inst) in out.iter().enumerate() {
                    for op in &inst.operands {
                        if matches!(
                            op.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        ) {
                            def_info.insert(op.virtual_register.0, (inst_idx, op.early_clobber));
                        }
                        if matches!(
                            op.access,
                            RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                        ) {
                            last_use.insert(op.virtual_register.0, inst_idx);
                        }
                    }
                }
                let block_params = block_vector_parameters.block_slice(block_idx);
                chunk_final_arg.clear();
                used_arg_chunk.clear();

                for &(edge_ord, pair_start, pair_end) in &resolved_edge_spans {
                    final_bindings_scratch.clear();
                    for &(param_pos, raw_arg_vreg) in &resolved_edge_pairs[pair_start..pair_end] {
                        let vp = &block_vector_parameters.params[param_pos];
                        let chunk_key = (vp.slot, vp.offset);
                        let arg_vreg = if let Some(&chosen) =
                            sorted_map_get(&chunk_final_arg, chunk_key)
                        {
                            chosen
                        } else {
                            let matching_param_in_b = block_params
                                .iter()
                                .find(|p| p.slot == vp.slot && p.offset == vp.offset)
                                .map(|p| p.param_vreg);
                            let dup_other_chunk = sorted_map_get(&used_arg_chunk, raw_arg_vreg)
                                .is_some_and(|&owner| owner != chunk_key);
                            let param_owner = sorted_map_get(&param_chunk_by_vreg, raw_arg_vreg);
                            let is_same_slot_param = param_owner == Some(&chunk_key);
                            let is_param_mismatch =
                                param_owner.is_some_and(|&owner| owner != chunk_key);
                            let is_ec_or_interferes =
                                if let Some(&(def_idx, is_ec)) = def_info.get(raw_arg_vreg.0) {
                                    is_ec
                                        || matching_param_in_b.is_some_and(|p| {
                                            last_use.get(p.0).is_some_and(|&u| u > def_idx)
                                        })
                                } else {
                                    !is_same_slot_param
                                };
                            let found_vreg = raw_arg_vreg
                                .0
                                .checked_sub(initial_next_vreg_id)
                                .and_then(|offset| added_vregs.get(offset as usize))
                                .filter(|r| r.id == raw_arg_vreg)
                                .or_else(|| {
                                    function
                                        .virtual_registers
                                        .get(raw_arg_vreg.0 as usize)
                                        .filter(|r| r.id == raw_arg_vreg)
                                })
                                .or_else(|| {
                                    added_vregs
                                        .iter()
                                        .chain(function.virtual_registers.iter())
                                        .find(|r| r.id == raw_arg_vreg)
                                });
                            let unsupported_origin = found_vreg.is_some_and(|r| {
                                r.scalar_type != vector_type
                                    || !matches!(
                                        r.origin,
                                        VirtualRegisterOrigin::EntryParameter { .. }
                                            | VirtualRegisterOrigin::BlockParameter { .. }
                                            | VirtualRegisterOrigin::InstructionResult { .. }
                                            | VirtualRegisterOrigin::InstructionScratch { .. }
                                    )
                            });
                            let chosen = if dup_other_chunk
                                || is_param_mismatch
                                || is_ec_or_interferes
                                || unsupported_origin
                            {
                                let copy_id = SelectedInstructionId(*next_inst_id);
                                *next_inst_id = next_inst_id.saturating_add(1);
                                let copied = alloc_scratch_vreg(
                                    next_vreg_id,
                                    &mut added_vregs,
                                    vector_type,
                                    vector_keys.vector_class,
                                    copy_id,
                                    1,
                                );
                                out.push(build_inst(
                                    copy_id,
                                    copy_kind,
                                    vector_keys.copy_key,
                                    vector_keys.copy_row,
                                    &[raw_arg_vreg, copied],
                                    SelectedInstructionProvenance::default(),
                                ));
                                sorted_map_insert(&mut slot_vectors, chunk_key, copied);
                                copied
                            } else {
                                sorted_map_insert(&mut used_arg_chunk, raw_arg_vreg, chunk_key);
                                raw_arg_vreg
                            };
                            sorted_map_insert(&mut chunk_final_arg, chunk_key, chosen);
                            chosen
                        };
                        let arg_sv = ensure_edge_arg_source_value(
                            arg_vreg,
                            &mut added_vregs,
                            &mut function.virtual_registers,
                            next_value_id,
                        )
                        .ok_or_else(StructuralRewriteError::custody)?;
                        final_bindings_scratch.push((param_pos, arg_vreg, arg_sv));
                    }
                    let succ_edge = selected_instructions::terminator_successors_mut(
                        &mut function.blocks[block_idx].terminator,
                    )
                    .into_iter()
                    .nth(edge_ord)
                    .ok_or_else(StructuralRewriteError::custody)?;
                    for &(param_pos, arg_vreg, arg_sv) in &final_bindings_scratch {
                        let vp = &block_vector_parameters.params[param_pos];
                        // An edge transfer has already emitted its copies. If a ZMM
                        // parameter now carries the entire destination, the old
                        // descriptor would keep a redundant frame address live.
                        if use_zmm
                            && vp.offset == 0
                            && slot_sizes.get(&vp.slot).copied() == Some(vector_bytes as usize)
                            && succ_edge.role == SelectedSuccessorRole::EdgeTransferContinuation
                        {
                            for binding in &mut succ_edge.structural_bindings {
                                if matches!(binding.transport, selected_instructions::SelectedStructuralTransport::WholeValue { destination, byte_size, .. } if destination == vp.slot && byte_size == vector_bytes)
                                {
                                    binding.transport =
                                        selected_instructions::SelectedStructuralTransport::Unused;
                                }
                            }
                        }
                        debug_assert_eq!(succ_edge.bindings.len(), vp.parameter_index);
                        succ_edge.bindings.push(SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: arg_sv,
                                parameter: vp.param_source_value,
                                scalar_type: vector_type,
                            },
                            transport: SelectedValueTransport::Registers {
                                argument: arg_vreg,
                                parameter: vp.param_vreg,
                            },
                        });
                    }
                }
            }

            if !inheriting_succs.is_empty() {
                let saved = SavedVectorState {
                    slot_vectors,
                    slot_qwords,
                    slot_splats,
                    gpr_qword,
                    pending_flush,
                    ptr_origin,
                };
                if inheriting_succs.len() == 1 {
                    forwarded_state[inheriting_succs[0]] = Some(saved);
                } else {
                    for &target_idx in &inheriting_succs {
                        forwarded_state[target_idx] = Some(saved.clone());
                    }
                }
            }
        }

        function.blocks[block_idx].instructions = out;
    }

    function.virtual_registers.extend(added_vregs);

    Ok((
        analysis.non_escaping_slots,
        analysis.structural_edge_read_slots,
    ))
}

fn propagate_wide_ptr_copies_worklist(
    mut worklist: Vec<VirtualRegisterId>,
    ptr_copies: &mut [(usize, VirtualRegisterId, VirtualRegisterId, Option<u32>)],
    slot_sizes: &SlotMap<usize>,
    multi_def_vregs: &VregSet,
    ptr_to_slot_global: &mut VregMap<(usize, LocalStorageSlotId, u32)>,
    escaped: &mut Vec<LocalStorageSlotId>,
) {
    if worklist.is_empty() || ptr_copies.is_empty() {
        return;
    }
    ptr_copies.sort_by_key(|edge| edge.1.0);
    let mut head_index = 0usize;
    while head_index < worklist.len() {
        let src_vreg = worklist[head_index];
        head_index += 1;
        let Some(&(_, slot, base_offset)) = ptr_to_slot_global.get(&src_vreg) else {
            continue;
        };
        let start_edge = ptr_copies.partition_point(|edge| edge.1.0 < src_vreg.0);
        for &(block_idx, edge_src, dst_vreg, maybe_offset) in &ptr_copies[start_edge..] {
            if edge_src != src_vreg {
                break;
            }
            match maybe_offset {
                None => {
                    if !multi_def_vregs.contains(&dst_vreg) {
                        if !ptr_to_slot_global.contains_key(&dst_vreg) {
                            ptr_to_slot_global
                                .insert_if_vacant(dst_vreg, (block_idx, slot, base_offset));
                            worklist.push(dst_vreg);
                        }
                    } else {
                        sorted_set_insert(escaped, slot);
                    }
                }
                Some(byte_offset) => {
                    let size = slot_sizes.get(&slot).copied().unwrap_or(0);
                    if !multi_def_vregs.contains(&dst_vreg)
                        && let Some(sum) = base_offset.checked_add(byte_offset)
                        && (sum as usize) <= size
                    {
                        if !ptr_to_slot_global.contains_key(&dst_vreg) {
                            ptr_to_slot_global.insert_if_vacant(dst_vreg, (block_idx, slot, sum));
                            worklist.push(dst_vreg);
                        }
                    } else {
                        sorted_set_insert(escaped, slot);
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod wide_chunk_liveness_worklist_tests {
    // 256-bit (YMM) and 512-bit (ZMM) wide-vector slot promotion for
    // `vector_promotion`: promotes non-escaping local slots across loops via wide
    // `BlockParameter`s, forwards repeated loads and splat runs in registers, and
    // flushes pending chunks before opaque calls or `VZeroUpper`.

    use super::*;

    #[test]
    fn wide_chunk_liveness_worklist_propagates_across_loop_and_respects_kills() {
        // Reachable blocks: 0 -> 1, 1 -> {2, 3}, 2 -> 1 (loop backedge), 3 -> {}
        // Unreachable block 4 -> 1 (must not be visited or updated).
        let cfg = CfgInfo {
            succ_offsets: vec![0, 1, 3, 4, 4, 5],
            succ_edges: vec![(0, 1), (0, 2), (1, 3), (0, 1), (0, 1)],
            in_offsets: vec![0, 0, 3, 4, 5, 5],
            in_edges: vec![(0, 0), (2, 0), (4, 0), (1, 0), (1, 1)],
            rpo: vec![0, 1, 2, 3],
            reachable: vec![true, true, true, true, false],
            dom: DominatorTree {
                tin: vec![0, 1, 2, 4, u32::MAX],
                tout: vec![6, 5, 3, 5, 0],
            },
            in_call_cycle: vec![false; 5],
        };
        // Block 1 kills chunk 1; block 2 uses chunk 0 & 1 and has edge_read chunk 2;
        // block 3 uses chunk 3; unreachable block 4 uses chunk 4 (must stay 0).
        let edge_read_bits = [0u64, 0, 0b100, 0, 0];
        let chunk_use = [0u64, 0, 0b11, 0b1000, 0b10000];
        let chunk_kill = [0u64, 0b10, 0, 0, 0];
        let live_in = solve_wide_chunk_liveness_worklist(
            5,
            1,
            &cfg,
            &edge_read_bits,
            &chunk_use,
            &chunk_kill,
        );
        assert_eq!(live_in, vec![0b1101, 0b1101, 0b1111, 0b1000, 0]);
    }

    #[test]
    fn wide_ptr_copies_worklist_handles_deep_reverse_chains_and_escapes() {
        let slot_ok = LocalStorageSlotId::Boundary {
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        };
        let slot_oob = LocalStorageSlotId::Boundary {
            operation: semantic_vocabulary::OperationId::new(2).unwrap(),
        };
        let mut slot_sizes = SlotMap::new();
        slot_sizes.insert(slot_ok, 128);
        slot_sizes.insert(slot_oob, 32);

        let mut multi_def = VregSet::new();
        multi_def.insert(VirtualRegisterId(20));

        let mut ptr_to_slot = VregMap::new();
        ptr_to_slot.insert(VirtualRegisterId(0), (0, slot_ok, 0));
        ptr_to_slot.insert(VirtualRegisterId(12), (0, slot_oob, 16));

        let mut copies: Vec<(usize, VirtualRegisterId, VirtualRegisterId, Option<u32>)> = (0
            ..10u32)
            .rev()
            .map(|i| {
                (
                    0,
                    VirtualRegisterId(i),
                    VirtualRegisterId(i + 1),
                    if i % 2 == 0 { Some(8) } else { None },
                )
            })
            .collect();
        copies.push((0, VirtualRegisterId(12), VirtualRegisterId(13), Some(32)));

        let mut escaped: Vec<LocalStorageSlotId> = Vec::new();
        propagate_wide_ptr_copies_worklist(
            vec![VirtualRegisterId(0), VirtualRegisterId(12)],
            &mut copies,
            &slot_sizes,
            &multi_def,
            &mut ptr_to_slot,
            &mut escaped,
        );

        assert!(!sorted_set_contains(&escaped, slot_ok));
        assert!(sorted_set_contains(&escaped, slot_oob));
        assert_eq!(
            ptr_to_slot.get(&VirtualRegisterId(10)),
            Some(&(0, slot_ok, 40))
        );
        assert_eq!(ptr_to_slot.get(&VirtualRegisterId(13)), None);
    }
}
