#![deny(clippy::wildcard_enum_match_arm)]

use super::{SelectedInstructionKind, VnniEncoding};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VectorWidthBits {
    Bits64,
    Bits128,
    Bits256,
    Bits512,
}

/// Explicit vector transfers. Use `memory_effect` for all side effects,
/// including the implicit destination of memory-backed arithmetic.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VectorMemoryRole {
    None,
    Load,
    Store,
    FrameLoad,
    FrameStore,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VectorOpMetadata {
    /// Widest vector in a conversion or half transfer, per register for pairs.
    /// A 32-bit lane transfer uses its 128-bit carrier.
    pub width_bits: VectorWidthBits,
    pub memory_role: VectorMemoryRole,
    /// Required by the selected form even with low registers. Optional EVEX
    /// encodings for high registers are covered by `evex_vl_requirement`.
    pub requires_avx512: bool,
}

impl SelectedInstructionKind {
    /// Fixed-width vector operations. Bulk byte operations and upper-state
    /// cleanup have no fixed vector value.
    pub const fn vector_metadata(&self) -> Option<VectorOpMetadata> {
        use VectorMemoryRole as Role;
        use VectorWidthBits::*;
        let (width_bits, memory_role, requires_avx512) = match self {
            Self::Vpternlogd128 { .. } => (Bits128, Role::None, true),
            Self::Vpternlogd256 { .. } => (Bits256, Role::None, true),
            Self::Vpternlogd512 { .. } => (Bits512, Role::None, true),
            Self::Bmi1AndnI64 | Self::Bmi1BlsrI64 => return None,
            Self::Bmi2BzhiU64 => return None,
            Self::PackedBroadcastGpr {
                half_width: true, ..
            } => (Bits64, Role::None, false),
            Self::PackedBroadcastGpr {
                half_width: false, ..
            } => (Bits128, Role::None, false),
            Self::PackedSdotAddI8x32ToI32x8Reg {
                vnni_encoding: Some(VnniEncoding::Evex),
            }
            | Self::PackedAvxVnniDotAddU8I8x32Reg {
                encoding: VnniEncoding::Evex,
            } => (Bits256, Role::None, true),
            Self::PackedSdotAddI8x32ToI32x8Reg {
                vnni_encoding: None | Some(VnniEncoding::Vex),
            }
            | Self::PackedAvxVnniDotAddU8I8x32Reg {
                encoding: VnniEncoding::Vex,
            } => (Bits256, Role::None, false),
            Self::PackedLoadI16x4ZeroExtend
            | Self::PackedLoad64ZeroExtend { .. }
            | Self::PackedLoad64ZeroExtendIndexed { .. } => (Bits64, Role::Load, false),
            Self::PackedInterleave4U8x8 => (Bits64, Role::None, false),
            Self::PackedStore64 { .. }
            | Self::PackedStore64Indexed { .. }
            | Self::PackedInterleave4U8x8RegsToMem => (Bits64, Role::Store, false),
            Self::PackedAddI16x8
            | Self::PackedSubI16x8
            | Self::PackedShuffleI16x8 { .. }
            | Self::PackedShuffleGeneralI16x8 { .. }
            | Self::PackedShiftRightArithmeticI16x8 { .. }
            | Self::PackedWidenU8x8ToI16x8
            | Self::PackedNarrowI16x8ToU8x8Saturating
            | Self::PackedWidenU8x4ToI16x8
            | Self::PackedNarrowI16x8ToU8x4Saturating
            | Self::PackedAddU8x16
            | Self::PackedMinI16x8
            | Self::PackedCmpGtI16x8
            | Self::PackedBitAndI16x8
            | Self::PackedBitAndNotI16x8
            | Self::PackedAddU32x4
            | Self::PackedUdotU8x16ToU32x4
            | Self::PackedBitXorU64x2
            | Self::PackedClmulStepU64x2
            | Self::PackedAesEncryptRound
            | Self::PackedAesEncryptLastRound
            | Self::PackedAesDecryptRound
            | Self::PackedAesDecryptLastRound
            | Self::PackedSha256Message1
            | Self::PackedSha256Message2
            | Self::PackedAddF32x4
            | Self::PackedSubF32x4
            | Self::PackedMulF32x4
            | Self::PackedFmaF32x4
            | Self::PackedSha256Rounds2
            | Self::PackedFmaF64x2
            | Self::PackedTableLookup2U8x16
            | Self::PackedAbsDiffI16x8
            | Self::PackedMulI16x8
            | Self::PackedTblU8x16
            | Self::PackedBitOrU8x16
            | Self::PackedMulI32x4
            | Self::PackedShiftRightArithmeticI32x4 { .. }
            | Self::PackedWidenI16x4ToI32x4
            | Self::PackedNarrowI32x4ToI16x4Saturating
            | Self::PackedSubI32x4
            | Self::PackedPackI32x4PairToI16x8Saturating
            | Self::PackedDeinterleave3U8x16
            | Self::PackedInterleave3U8x16
            | Self::PackedDeinterleave4U8x16
            | Self::PackedInterleave4U8x16
            | Self::PackedConcatU8x8
            | Self::PackedWidenAddU8x8ToI16x8
            | Self::PackedWidenAddLowU8x16ToI16x8
            | Self::PackedWidenAddHighU8x16ToI16x8
            | Self::PackedNarrowPairI16x8ToU8x16Saturating
            | Self::PackedWidenDupU8x4ToI16x8
            | Self::PackedRoundingShiftRightArithmeticI32x4 { .. }
            | Self::PackedWidenLowI16x8ToI32x4
            | Self::PackedWidenHighI16x8ToI32x4
            | Self::PackedCmpEqU8x16
            | Self::PackedCmpGtI8x16
            | Self::PackedBitAndU8x16
            | Self::PackedMovemaskU8x16
            | Self::PackedMovemaskU32x4
            | Self::PackedMovemaskU64x2
            | Self::PackedShiftLeftU32x4 { .. }
            | Self::PackedShiftRightLogicalU32x4 { .. }
            | Self::PackedShiftLeftI16x8 { .. }
            | Self::PackedShiftRightLogicalI16x8 { .. }
            | Self::PackedShiftLeftU64x2 { .. }
            | Self::PackedShiftRightLogicalU64x2 { .. }
            | Self::PackedShiftLeftBytesU8x16 { .. }
            | Self::PackedShiftRightBytesU8x16 { .. }
            | Self::PackedAlignRightBytesU8x16 { .. }
            | Self::PackedShuffleU32x4 { .. }
            | Self::PackedBitAndU32x4
            | Self::PackedBitAndNotU32x4
            | Self::PackedBitXorU32x4
            | Self::PackedBitOrU32x4
            | Self::PackedSubU8x16
            | Self::PackedMinU8x16
            | Self::PackedMaxU8x16
            | Self::PackedCmpEqU32x4
            | Self::PackedCmpGtI32x4
            | Self::PackedDivF32x4
            | Self::PackedAddF64x2
            | Self::PackedSubF64x2
            | Self::PackedMulF64x2
            | Self::PackedDivF64x2
            | Self::PackedMinF32x4
            | Self::PackedMaxF32x4
            | Self::PackedMinF64x2
            | Self::PackedMaxF64x2
            | Self::PackedNegF32x4
            | Self::PackedBitSelectF32x4
            | Self::PackedCmpEqF32x4
            | Self::PackedCmpLtF32x4
            | Self::PackedCmpLeF32x4
            | Self::PackedCmpEqF64x2
            | Self::PackedCmpLtF64x2
            | Self::PackedCmpLeF64x2
            | Self::PackedMulHighI16x8
            | Self::PackedMulHighRoundScaleI16x8
            | Self::PackedAddU64x2
            | Self::PackedSubU64x2
            | Self::PackedMaxI16x8
            | Self::PackedCmpEqI16x8
            | Self::PackedSaturatingAddU8x16
            | Self::PackedSaturatingSubU8x16
            | Self::PackedSaturatingAddI8x16
            | Self::PackedSaturatingSubI8x16
            | Self::PackedSaturatingAddI16x8
            | Self::PackedSaturatingSubI16x8
            | Self::PackedSaturatingAddU16x8
            | Self::PackedSaturatingSubU16x8
            | Self::PackedMinI8x16
            | Self::PackedMaxI8x16
            | Self::PackedMinU16x8
            | Self::PackedMaxU16x8
            | Self::PackedMinI32x4
            | Self::PackedMaxI32x4
            | Self::PackedMinU32x4
            | Self::PackedMaxU32x4
            | Self::PackedAvgU8x16
            | Self::PackedAvgU16x8
            | Self::PackedMulHighU16x8
            | Self::PackedMulAddWordsToI32x4
            | Self::PackedMulAddBytesU8I8SatToI16x8
            | Self::PackedCmpEqU64x2
            | Self::PackedCmpGtI64x2
            | Self::PackedAbsI16x8
            | Self::PackedAbsI8x16
            | Self::PackedAbsI32x4
            | Self::PackedSqrtF32x4
            | Self::PackedSqrtF64x2
            | Self::PackedConvertI32x4ToF32x4
            | Self::PackedConvertF32x4ToI32x4Saturating
            | Self::PackedUdotAddU8x16ToU32x4
            | Self::PackedSdotAddI8x16ToI32x4
            | Self::PackedUsdotAddU8I8x16ToI32x4
            | Self::PackedMaterializeZero
            | Self::PackedFromGpr64ZeroExtend
            | Self::PackedToGpr64
            | Self::PackedHighToGpr64
            | Self::PackedLaneToGpr { .. }
            | Self::PackedMovemaskU8x16Reg
            | Self::PackedMovemaskU32x4Reg
            | Self::PackedMovemaskU64x2Reg
            | Self::Float64ToVector128
            | Self::Vector128ToFloat64
            | Self::PackedFromGpr64Pair
            | Self::PackedAddI16x8Reg
            | Self::PackedSubI16x8Reg
            | Self::PackedShiftRightArithmeticI16x8Reg { .. }
            | Self::PackedShuffleI16x8Reg { .. }
            | Self::PackedWidenU8x8ToI16x8Reg
            | Self::PackedWidenHighU8x16ToI16x8Reg
            | Self::PackedNarrowI16x8ToU8x8SaturatingReg
            | Self::PackedAddU8x16Reg
            | Self::PackedMinI16x8Reg
            | Self::PackedCmpGtI16x8Reg
            | Self::PackedBitAndI16x8Reg
            | Self::PackedBitAndNotI16x8Reg
            | Self::PackedAddU32x4Reg
            | Self::PackedUdotU8x16ToU32x4Reg
            | Self::PackedBitXorU64x2Reg
            | Self::PackedClmulStepU64x2Reg
            | Self::PackedClmulXorU64x2Reg
            | Self::PackedAddF32x4Reg
            | Self::PackedSubF32x4Reg
            | Self::PackedMulF32x4Reg
            | Self::PackedFmaF32x4Reg
            | Self::PackedFmaF64x2Reg
            | Self::PackedTableLookup2U8x16Reg
            | Self::PackedAbsDiffI16x8Reg
            | Self::PackedDifferenceReg { .. }
            | Self::PackedBitSelectI16x8Reg
            | Self::PackedMulI16x8Reg
            | Self::PackedTblU8x16Reg
            | Self::PackedSanitizeTblIndicesU8x16Reg
            | Self::PackedTblU8x16RawReg
            | Self::PackedBitOrU8x16Reg
            | Self::PackedMulI32x4Reg
            | Self::PackedShiftRightArithmeticI32x4Reg { .. }
            | Self::PackedWidenI16x4ToI32x4Reg
            | Self::PackedNarrowI32x4ToI16x4SaturatingReg
            | Self::PackedNarrowI32x4ToI16x4WrappingReg
            | Self::PackedSubI32x4Reg
            | Self::PackedPackI32x4PairToI16x8SaturatingReg
            | Self::PackedNarrowPairI16x8ToU8x16SaturatingReg
            | Self::PackedWidenDupU8x4ToI16x8Reg
            | Self::PackedRoundingShiftRightArithmeticI32x4Reg { .. }
            | Self::PackedWidenLowI16x8ToI32x4Reg
            | Self::PackedWidenHighI16x8ToI32x4Reg
            | Self::PackedCmpEqU8x16Reg
            | Self::PackedCmpGtI8x16Reg
            | Self::PackedBitAndU8x16Reg
            | Self::PackedVexShiftLeftU32x4Reg { .. }
            | Self::PackedVexShiftRightArithmeticI32x4Reg { .. }
            | Self::PackedShiftLeftU32x4Reg { .. }
            | Self::PackedShiftRightLogicalU32x4Reg { .. }
            | Self::PackedShiftLeftI16x8Reg { .. }
            | Self::PackedShiftRightLogicalI16x8Reg { .. }
            | Self::PackedShiftLeftU64x2Reg { .. }
            | Self::PackedShiftRightLogicalU64x2Reg { .. }
            | Self::PackedShiftLeftBytesU8x16Reg { .. }
            | Self::PackedShiftRightBytesU8x16Reg { .. }
            | Self::PackedAlignRightBytesU8x16Reg { .. }
            | Self::PackedShuffleU32x4Reg { .. }
            | Self::PackedBitAndU32x4Reg
            | Self::PackedBitAndNotU32x4Reg
            | Self::PackedBitXorU32x4Reg
            | Self::PackedBitOrU32x4Reg
            | Self::PackedSubU8x16Reg
            | Self::PackedMinU8x16Reg
            | Self::PackedMaxU8x16Reg
            | Self::PackedCmpEqU32x4Reg
            | Self::PackedCmpGtI32x4Reg
            | Self::PackedDivF32x4Reg
            | Self::PackedAddF64x2Reg
            | Self::PackedSubF64x2Reg
            | Self::PackedMulF64x2Reg
            | Self::PackedDivF64x2Reg
            | Self::PackedMinF32x4Reg
            | Self::PackedMaxF32x4Reg
            | Self::PackedMinF64x2Reg
            | Self::PackedMaxF64x2Reg
            | Self::PackedNegF32x4Reg
            | Self::PackedBitSelectF32x4Reg
            | Self::PackedCmpEqF32x4Reg
            | Self::PackedCmpLtF32x4Reg
            | Self::PackedCmpLeF32x4Reg
            | Self::PackedCmpEqF64x2Reg
            | Self::PackedCmpLtF64x2Reg
            | Self::PackedCmpLeF64x2Reg
            | Self::PackedMulHighI16x8Reg
            | Self::PackedMulHighRoundScaleI16x8Reg
            | Self::PackedMulHighRoundScaleI16x8RawReg
            | Self::PackedAddU64x2Reg
            | Self::PackedSubU64x2Reg
            | Self::PackedMaxI16x8Reg
            | Self::PackedCmpEqI16x8Reg
            | Self::PackedSaturatingAddU8x16Reg
            | Self::PackedSaturatingSubU8x16Reg
            | Self::PackedSaturatingAddI8x16Reg
            | Self::PackedSaturatingSubI8x16Reg
            | Self::PackedSaturatingAddI16x8Reg
            | Self::PackedSaturatingSubI16x8Reg
            | Self::PackedSaturatingAddU16x8Reg
            | Self::PackedSaturatingSubU16x8Reg
            | Self::PackedMinI8x16Reg
            | Self::PackedMaxI8x16Reg
            | Self::PackedMinU16x8Reg
            | Self::PackedMaxU16x8Reg
            | Self::PackedMinI32x4Reg
            | Self::PackedMaxI32x4Reg
            | Self::PackedMinU32x4Reg
            | Self::PackedMaxU32x4Reg
            | Self::PackedAvgU8x16Reg
            | Self::PackedAvgU16x8Reg
            | Self::PackedMulHighU16x8Reg
            | Self::PackedMulAddWordsToI32x4Reg
            | Self::PackedMulAddBytesU8I8SatToI16x8Reg
            | Self::PackedCmpEqU64x2Reg
            | Self::PackedCmpGtI64x2Reg
            | Self::PackedAbsI16x8Reg
            | Self::PackedAbsI8x16Reg
            | Self::PackedAbsI32x4Reg
            | Self::PackedSqrtF32x4Reg
            | Self::PackedSqrtF64x2Reg
            | Self::PackedConvertI32x4ToF32x4Reg
            | Self::PackedConvertF16x4ToF32x4Reg
            | Self::PackedConvertF32x4ToF16x4Reg
            | Self::PackedConvertF32x4ToI32x4SaturatingReg
            | Self::PackedMulAddI32x4Reg
            | Self::PackedMulSubI32x4Reg
            | Self::PackedMulAddI16x8Reg
            | Self::PackedMulSubI16x8Reg
            | Self::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
            | Self::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { .. }
            | Self::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg {
                ..
            }
            | Self::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | Self::PackedCopy128Reg
            | Self::PackedUnpackLowBytesU8x16Reg
            | Self::PackedUnpackHighBytesU8x16Reg
            | Self::PackedConcatU8x8Reg
            | Self::PackedWidenAddU8x8ToI16x8Reg
            | Self::PackedWidenAddHighU8x16ToI16x8Reg
            | Self::PackedWidenMulU8x8ToU16x8Reg
            | Self::PackedWidenMulHighU8x16ToU16x8Reg
            | Self::PackedWidenMulAddU8x8ToU16x8Reg
            | Self::PackedWidenMulAddHighU8x16ToU16x8Reg
            | Self::PackedWidenMulI16x4ToI32x4Reg
            | Self::PackedWidenMulHighI16x8ToI32x4Reg
            | Self::PackedWidenMulAddI16x4ToI32x4Reg
            | Self::PackedWidenMulAddHighI16x8ToI32x4Reg
            | Self::PackedWidenMulI32x2ToI64x2Reg
            | Self::PackedWidenMulHighI32x4ToI64x2Reg
            | Self::PackedWidenMulU32x2ToU64x2Reg
            | Self::PackedWidenMulHighU32x4ToU64x2Reg
            | Self::PackedWidenMulAddI32x2ToI64x2Reg
            | Self::PackedWidenMulAddHighI32x4ToI64x2Reg
            | Self::PackedWidenMulAddU32x2ToU64x2Reg
            | Self::PackedWidenMulAddHighU32x4ToU64x2Reg
            | Self::PackedUdotAddU8x16ToU32x4Reg
            | Self::PackedSdotAddI8x16ToI32x4Reg
            | Self::PackedUsdotAddU8I8x16ToI32x4Reg
            | Self::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. }
            | Self::PackedCmpGeU16x8Reg
            | Self::PackedCmpGtU16x8Reg
            | Self::PackedSubHalvingU16x8Reg
            | Self::PackedShiftLanesI16x8Reg
            | Self::PackedShiftLanesU16x8Reg
            | Self::PackedShiftLeftUniformI16x8Reg
            | Self::PackedVexShiftLeftUniformI16x8Reg
            | Self::PackedSseBinary128Reg { .. }
            | Self::PackedSseUnary128Reg { .. }
            | Self::PackedSseMaterializeZero
            | Self::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | Self::PackedAbsF32x4Reg
            | Self::PackedAbsF64x2Reg
            | Self::PackedNegF64x2Reg
            | Self::PackedReduceIntReg { .. }
            | Self::PackedReduceFloatReg { .. }
            | Self::PackedShuffleGeneralI16x8Reg { .. } => (Bits128, Role::None, false),
            Self::PackedLoad128 { .. }
            | Self::PackedLoad32ZeroExtend { .. }
            | Self::PackedLoad32ZeroExtendIndexed
            | Self::PackedLoad32ScaledIndexed { .. }
            | Self::PackedLoad128Indexed { .. }
            | Self::PackedLoad128Pair { .. }
            | Self::PackedDeinterleave3U8x16MemToRegs
            | Self::PackedDeinterleave4U8x16MemToRegs => (Bits128, Role::Load, false),
            Self::PackedStore128 { .. }
            | Self::PackedStore128Streaming { .. }
            | Self::PackedStore32 { .. }
            | Self::PackedStore32Indexed
            | Self::PackedStore128Indexed { .. }
            | Self::PackedStore128Pair { .. }
            | Self::PackedInterleave3U8x16RegsToMem
            | Self::PackedInterleave4U8x16RegsToMem => (Bits128, Role::Store, false),
            Self::PackedLoad128Frame { .. } | Self::PackedLoad128FramePair { .. } => {
                (Bits128, Role::FrameLoad, false)
            }
            Self::PackedStore128Frame { .. } | Self::PackedStore128FramePair { .. } => {
                (Bits128, Role::FrameStore, false)
            }
            Self::PackedLoad256Indexed { .. }
            | Self::PackedLoad256 { .. }
            | Self::PackedBroadcastLoad64To256 { .. }
            | Self::PackedBroadcastLoad128To256 { .. } => (Bits256, Role::Load, false),
            Self::PackedStore256Indexed { .. } | Self::PackedStore256 { .. } => {
                (Bits256, Role::Store, false)
            }
            Self::PackedMaterializeZero256
            | Self::PackedBroadcastGpr256 { .. }
            | Self::PackedCopy256Reg
            | Self::PackedSplatF32x8Reg
            | Self::PackedAddF32x8Reg
            | Self::PackedSubF32x8Reg
            | Self::PackedMulF32x8Reg
            | Self::PackedFmaF32x8Reg
            | Self::PackedUsdotAddU8I8x32ToI32x8Reg
            | Self::PackedConvertF16x8ToF32x8Reg
            | Self::PackedConvertF32x8ToF16x8Reg
            | Self::PackedHsumF32x8ToF32Reg
            | Self::PackedAddI16x16Reg
            | Self::PackedSubI16x16Reg
            | Self::PackedMaddI16x16ToI32x8Reg
            | Self::PackedAddI32x8Reg
            | Self::PackedSubI32x8Reg
            | Self::PackedMulI32x8Reg
            | Self::PackedPackI32x8ToI16x16Reg
            | Self::PackedNarrowI16x16ToU8x32Reg
            | Self::PackedSraI16x16Reg { .. }
            | Self::PackedSraI32x8Reg { .. }
            | Self::PackedSllI32x8Reg { .. }
            | Self::PackedMinI32x8Reg
            | Self::PackedMaxI32x8Reg
            | Self::PackedSrlI32x8Reg { .. }
            | Self::PackedPermuteVarI32x8Reg
            | Self::PackedMinI16x16Reg
            | Self::PackedMaxI16x16Reg
            | Self::PackedSllI16x16Reg { .. }
            | Self::PackedSrlI16x16Reg { .. }
            | Self::PackedMovemaskU8x32Reg
            | Self::PackedMinF32x8Reg
            | Self::PackedMaxF32x8Reg
            | Self::PackedConvertF32x8ToI32x8SaturatingReg
            | Self::PackedConvertI32x8ToF32x8Reg
            | Self::PackedCmpGtI16x16Reg
            | Self::PackedCmpF32x8Reg { .. }
            | Self::PackedAndNotU8x32Reg
            | Self::PackedAbsDiffI16x16Reg
            | Self::PackedWidenU8x16ToI16x16Reg
            | Self::PackedWidenI16x8ToI32x8Reg
            | Self::PackedAddU8x32Reg
            | Self::PackedSubU8x32Reg
            | Self::PackedSaturatingAddU8x32Reg
            | Self::PackedSaturatingSubU8x32Reg
            | Self::PackedSaturatingAddI16x16Reg
            | Self::PackedSaturatingSubI16x16Reg
            | Self::PackedXorU8x32Reg
            | Self::PackedAndU8x32Reg
            | Self::PackedOrU8x32Reg
            | Self::PackedSaturatingAddI8x32Reg
            | Self::PackedSaturatingAddU16x16Reg
            | Self::PackedSaturatingSubU16x16Reg
            | Self::PackedCmpEqI16x16Reg
            | Self::PackedAddI64x4Reg
            | Self::PackedSubI64x4Reg
            | Self::PackedCmpEqI64x4Reg
            | Self::PackedCmpGtI64x4Reg
            | Self::PackedSaturatingSubI8x32Reg
            | Self::PackedMinI8x32Reg
            | Self::PackedMaxI8x32Reg
            | Self::PackedCmpGtI8x32Reg
            | Self::PackedMinU8x32Reg
            | Self::PackedShuffleBytesU8x32Reg
            | Self::PackedMaxU8x32Reg
            | Self::PackedEqualU8x32Reg
            | Self::PackedUnpackLowWordsI16x16Reg
            | Self::PackedUnpackHighWordsI16x16Reg
            | Self::PackedPackInLanesI32x8ToI16x16Reg
            | Self::PackedUnpackLowDoublewordsI16x16Reg
            | Self::PackedUnpackHighDoublewordsI16x16Reg
            | Self::PackedUnpackLowQuadwordsI16x16Reg
            | Self::PackedUnpackHighQuadwordsI16x16Reg
            | Self::PackedNarrowPairInLanesI16x16ToU8x32Reg
            | Self::PackedBlendHalvesI256Reg
            | Self::PackedInsertHigh128Of256Reg
            | Self::PackedExtractLow128Of256Reg
            | Self::PackedExtractHigh128Of256Reg
            | Self::PackedWidenLowInLanesU8x32Reg
            | Self::PackedWidenHighInLanesU8x32Reg
            | Self::PackedMulI16x16Reg
            | Self::PackedMulHighI16x16Reg
            | Self::PackedMulHighRoundScaleI16x16Reg
            | Self::PackedMulHighRoundScaleI16x16RawReg
            | Self::PackedMulAddBytesU8I8SatToI16x16Reg
            | Self::PackedAlignRightBytesU8x32Reg { .. }
            | Self::PackedPermute2x128I16x16Reg { .. }
            | Self::PackedWidenU8x8ToI32x8Reg
            | Self::PackedUnpackLowBytesU8x32Reg
            | Self::PackedUnpackHighBytesU8x32Reg
            | Self::PackedSadU8x32Reg
            | Self::PackedAbsI8x32Reg
            | Self::PackedAbsI16x16Reg
            | Self::PackedAbsI32x8Reg
            | Self::PackedMinU16x16Reg
            | Self::PackedMaxU16x16Reg
            | Self::PackedMinU32x8Reg
            | Self::PackedMaxU32x8Reg => (Bits256, Role::None, false),
            Self::PackedLoad256Frame { .. } => (Bits256, Role::FrameLoad, false),
            Self::PackedStore256Frame { .. } => (Bits256, Role::FrameStore, false),
            Self::PackedIntegerBinary512 { .. }
            | Self::PackedIntegerUnary512 { .. }
            | Self::PackedInsertHigh256Of512Reg
            | Self::PackedExtract256Of512Reg { .. }
            | Self::PackedWidenU8x32ToI16x32Reg
            | Self::PackedMaterializeZero512
            | Self::PackedBroadcastGpr512 { .. }
            | Self::PackedAddF32x16
            | Self::PackedMulF32x16
            | Self::PackedUsdotAddU8I8x64ToI32x16
            | Self::PackedFmaF32x16
            | Self::PackedCopy512Reg => (Bits512, Role::None, true),
            Self::PackedLoadInteger512 { .. } | Self::PackedLoad512 { .. } => {
                (Bits512, Role::Load, true)
            }
            Self::PackedStoreInteger512 { .. } | Self::PackedStore512 { .. } => {
                (Bits512, Role::Store, true)
            }
            Self::PackedLoad512Frame { .. } => (Bits512, Role::FrameLoad, true),
            Self::PackedStore512Frame { .. } => (Bits512, Role::FrameStore, true),
            Self::InvokeNoNormal { .. }
            | Self::TailCall { .. }
            | Self::RegisterAccess { .. }
            | Self::InstalledInterruptCpuCheck { .. }
            | Self::InstalledInterruptTaskCommit { .. }
            | Self::InstalledInterruptTablePublication { .. }
            | Self::PortWrite { .. }
            | Self::AccessorScalarAccess { .. }
            | Self::AtomicFence
            | Self::AtomicAccess { .. }
            | Self::NearestIeeeFloatArithmetic { .. }
            | Self::ScalarFloatBinaryReg { .. }
            | Self::ScalarFloatUnaryReg { .. }
            | Self::ScalarFloatCompareReg { .. }
            | Self::CopyFloat64
            | Self::ScalarFloatCompareFlags { .. }
            | Self::FloatResultPolicy { .. }
            | Self::Crash
            | Self::PrivilegedCrash
            | Self::MaterializeScalarFloatImmediate { .. }
            | Self::VZeroUpper
            | Self::CopyBytes
            | Self::VectorCopyBytes
            | Self::StreamingCopy
            | Self::ZeroBytes
            | Self::VectorZeroBytes
            | Self::LoadEncodedScalar
            | Self::StoreEncodedScalar
            | Self::ScanByteSequence { .. }
            | Self::CompareByteSequences
            | Self::LoadPacked { .. }
            | Self::StorePacked { .. }
            | Self::HostedExitProcessI32
            | Self::HostedWriteByteI32 { .. }
            | Self::Store { .. }
            | Self::AddressOffset { .. }
            | Self::ByteViewAddress
            | Self::AddShiftedLeftI64 { .. }
            | Self::MultiplyAddI64
            | Self::ShiftedAluI64 { .. }
            | Self::ShiftedAluI32 { .. }
            | Self::Load8Indexed
            | Self::Load16Indexed
            | Self::Load32Indexed
            | Self::Load64Indexed
            | Self::LoadIndexed { .. }
            | Self::StoreIndexed { .. }
            | Self::CompareMemI64 { .. }
            | Self::CompareMemI64Immediate { .. }
            | Self::AddMemI64 { .. }
            | Self::Load64 { .. }
            | Self::Load64Pair { .. }
            | Self::Store64Pair { .. }
            | Self::Load8 { .. }
            | Self::Load16 { .. }
            | Self::Load32 { .. }
            | Self::Store64 { .. }
            | Self::Load8Frame { .. }
            | Self::Load16Frame { .. }
            | Self::Load32Frame { .. }
            | Self::Load64Frame { .. }
            | Self::Store8Frame { .. }
            | Self::Store16Frame { .. }
            | Self::Store32Frame { .. }
            | Self::LoadFloat64Frame { .. }
            | Self::StoreFloat64Frame { .. }
            | Self::FrameAddress { .. }
            | Self::ImageAddress { .. }
            | Self::CallUnit { .. }
            | Self::CompareI64Zero
            | Self::CompareI64
            | Self::CompareShiftedI64 { .. }
            | Self::CompareShiftedI32 { .. }
            | Self::TestShiftedI64 { .. }
            | Self::TestShiftedI32 { .. }
            | Self::CompareI64Immediate { .. }
            | Self::ConditionalCompareI64 { .. }
            | Self::ConditionalCompareI64Immediate { .. }
            | Self::MaterializeI64 { .. }
            | Self::ExactDivideU64 { .. }
            | Self::ExactRemainderU64 { .. }
            | Self::WrappingRemainderI64 { .. }
            | Self::WrappingDivideI64 { .. }
            | Self::ExactDivideI64 { .. }
            | Self::ExactRemainderI64 { .. }
            | Self::MultiplyHighU64
            | Self::MultiplyHighI64
            | Self::SaturatingAdd { .. }
            | Self::SaturatingSubtract { .. }
            | Self::SaturatingDivide { .. }
            | Self::SaturatingRemainder { .. }
            | Self::SaturatingMultiply { .. }
            | Self::TrappingInteger { .. }
            | Self::WrappingAddI64
            | Self::WrappingSubtractI64
            | Self::WrappingMultiplyI64
            | Self::CopyI64
            | Self::BitwiseAndI64
            | Self::BitwiseOrI64
            | Self::BitwiseXorI64
            | Self::BitwiseNotI64
            | Self::LzcntU64
            | Self::LzcntU32
            | Self::LeadingZerosNonZeroU64
            | Self::LeadingZerosNonZeroU32
            | Self::TrailingZerosNonZeroU64
            | Self::TrailingZerosNonZeroU32
            | Self::Bmi1TrailingZerosU64
            | Self::Bmi1TrailingZerosU32
            | Self::CountOnesU64
            | Self::CountOnesU32
            | Self::Sse42CountOnesU64
            | Self::Sse42CountOnesU32
            | Self::TrailingZerosU64
            | Self::TrailingZerosU32
            | Self::LeadingZerosU64
            | Self::LeadingZerosU32
            | Self::SwapBytesU64
            | Self::SwapBytesU32
            | Self::WrappingShiftLeftI64
            | Self::WrappingShiftRightI64
            | Self::WrappingShiftRightU64
            | Self::Bmi2WrappingShiftI64 { .. }
            | Self::Bmi2ExactShiftI64 { .. }
            | Self::ExactShiftLeftI64 { .. }
            | Self::ExactShiftRightI64 { .. }
            | Self::ExactShiftRightU64 { .. }
            | Self::Float32ToBits
            | Self::Float64ToBits
            | Self::BitsToFloat32
            | Self::BitsToFloat64
            | Self::ZeroExtendU8
            | Self::ZeroExtendU32
            | Self::ZeroExtendU16
            | Self::ExtendIntegerWord(..)
            | Self::SignExtendI8
            | Self::SignExtendI16
            | Self::SignExtendI32
            | Self::ExactAddI64 { .. }
            | Self::ExactSubtractI64 { .. }
            | Self::ExactMultiplyI64 { .. }
            | Self::ExactAddI64Immediate { .. }
            | Self::ExactMultiplyI64Immediate { .. }
            | Self::WrappingMultiplyI64Immediate { .. }
            | Self::ExactSubtractI64Immediate { .. }
            | Self::WrappingSubtractI64Immediate { .. }
            | Self::ShiftLeftI64Immediate { .. }
            | Self::ShiftRightU64Immediate { .. }
            | Self::ShiftRightI64Immediate { .. }
            | Self::RotateRightI64Immediate { .. }
            | Self::RotateRightI32Immediate { .. }
            | Self::BitwiseAndI64Mask { .. }
            | Self::ExtractBitsU64 { .. }
            | Self::WrappingAddI64Immediate { .. }
            | Self::BitwiseAndI64Immediate { .. }
            | Self::BitwiseOrI64Immediate { .. }
            | Self::BitwiseXorI64Immediate { .. }
            | Self::ConditionalBranchNonZero
            | Self::ConditionalBranchZero
            | Self::BranchIfNonZeroI64
            | Self::BranchIfZeroI64
            | Self::ConditionalBranchU64LessThan
            | Self::ConditionalBranchI64LessThan
            | Self::ConditionalBranchU64GreaterOrEqual
            | Self::ConditionalBranchI64GreaterOrEqual
            | Self::ConditionalBranchU64LessOrEqual
            | Self::ConditionalBranchU64GreaterThan
            | Self::Jump
            | Self::ReturnScalar
            | Self::ReturnAggregate { .. }
            | Self::ReturnUnit
            | Self::CallScalar { .. }
            | Self::NormalizedForeignCall { .. }
            | Self::CallAggregate { .. }
            | Self::MaterializeBooleanEqual
            | Self::MaterializeBooleanNotEqual
            | Self::MaterializeBooleanU64LessThan
            | Self::MaterializeBooleanI64LessThan
            | Self::MaterializeBooleanU64LessOrEqual
            | Self::MaterializeBooleanI64LessOrEqual
            | Self::SelectTransformedI64 { .. }
            | Self::SelectI64 { .. }
            | Self::SaveFloatingControl { .. }
            | Self::RestoreFloatingControl { .. } => return None,
        };
        Some(VectorOpMetadata {
            width_bits,
            memory_role,
            requires_avx512,
        })
    }

    /// Whether lowering this instruction requires `AVX512DQ` (`vpmovm2d`/`vpmovm2q`).
    pub const fn requires_avx512dq(&self) -> bool {
        matches!(
            self,
            Self::PackedIntegerBinary512 { operation } if operation.requires_avx512dq()
        )
    }
}

#[cfg(test)]
mod tests;
