use super::SelectedInstructionKind;
use target::X86TargetFeature;

impl SelectedInstructionKind {
    /// Additional ISA required to select high XMM/YMM operands. Only admit
    /// forms whose complete expansion can address every vector operand.
    #[allow(clippy::wildcard_enum_match_arm)]
    pub fn evex_vl_requirement(self) -> Option<X86TargetFeature> {
        match self {
            Self::Vpternlogd128 { .. }
            | Self::Vpternlogd256 { .. }
            | Self::PackedLoad256Frame { .. }
            | Self::PackedLoad128Frame { .. }
            | Self::PackedStore256Frame { .. }
            | Self::PackedStore128Frame { .. }
            | Self::PackedInsertHigh256Of512Reg
            | Self::PackedExtract256Of512Reg {
                linear_pack: false, ..
            }
            | Self::PackedAddF32x4Reg
            | Self::PackedAddF32x8Reg
            | Self::PackedAddF64x2Reg
            | Self::PackedAddI32x8Reg
            | Self::PackedAddU32x4Reg
            | Self::PackedAddU64x2Reg
            | Self::PackedBitAndU32x4Reg
            | Self::PackedBitOrU32x4Reg
            | Self::PackedBitXorU32x4Reg
            | Self::PackedBitXorU64x2Reg
            | Self::PackedCopy128Reg
            | Self::PackedCopy256Reg
            | Self::PackedDivF32x4Reg
            | Self::PackedDivF64x2Reg
            | Self::PackedLoad128 { .. }
            | Self::PackedLoad256 { .. }
            | Self::PackedMaterializeZero
            | Self::PackedMaterializeZero256
            | Self::PackedMaxI32x4Reg
            | Self::PackedMaxI32x8Reg
            | Self::PackedMaxU32x4Reg
            | Self::PackedMaxU32x8Reg
            | Self::PackedMinI32x4Reg
            | Self::PackedMinI32x8Reg
            | Self::PackedMinU32x4Reg
            | Self::PackedMinU32x8Reg
            | Self::PackedMulF32x4Reg
            | Self::PackedMulF32x8Reg
            | Self::PackedMulF64x2Reg
            | Self::PackedMulI32x4Reg
            | Self::PackedMulI32x8Reg
            | Self::PackedStore128 { .. }
            | Self::PackedStore256 { .. }
            | Self::PackedSubF32x4Reg
            | Self::PackedSubF32x8Reg
            | Self::PackedSubF64x2Reg
            | Self::PackedSubI32x4Reg
            | Self::PackedSubI32x8Reg
            | Self::PackedSubU64x2Reg => Some(X86TargetFeature::Avx512vl),
            Self::PackedWidenU8x32ToI16x32Reg
            | Self::PackedAddI16x16Reg
            | Self::PackedAddI16x8Reg
            | Self::PackedAddU8x16Reg
            | Self::PackedAddU8x32Reg
            | Self::PackedAndNotU8x32Reg
            | Self::PackedAndU8x32Reg
            | Self::PackedAvgU16x8Reg
            | Self::PackedAvgU8x16Reg
            | Self::PackedBitAndI16x8Reg
            | Self::PackedBitAndNotI16x8Reg
            | Self::PackedBitAndU8x16Reg
            | Self::PackedBitOrU8x16Reg
            | Self::PackedConcatU8x8Reg
            | Self::PackedMaddI16x16ToI32x8Reg
            | Self::PackedMaxI16x16Reg
            | Self::PackedMaxI16x8Reg
            | Self::PackedMaxI8x16Reg
            | Self::PackedMaxU16x16Reg
            | Self::PackedMaxU16x8Reg
            | Self::PackedMaxU8x16Reg
            | Self::PackedMaxU8x32Reg
            | Self::PackedMinI16x16Reg
            | Self::PackedMinI16x8Reg
            | Self::PackedMinI8x16Reg
            | Self::PackedMinU16x16Reg
            | Self::PackedMinU16x8Reg
            | Self::PackedMinU8x16Reg
            | Self::PackedMinU8x32Reg
            | Self::PackedMulAddBytesU8I8SatToI16x16Reg
            | Self::PackedMulAddBytesU8I8SatToI16x8Reg
            | Self::PackedMulAddWordsToI32x4Reg
            | Self::PackedMulHighI16x16Reg
            | Self::PackedMulHighI16x8Reg
            | Self::PackedMulHighRoundScaleI16x16RawReg
            | Self::PackedMulHighU16x8Reg
            | Self::PackedMulI16x16Reg
            | Self::PackedMulI16x8Reg
            | Self::PackedNarrowPairInLanesI16x16ToU8x32Reg
            | Self::PackedOrU8x32Reg
            | Self::PackedPackInLanesI32x8ToI16x16Reg
            | Self::PackedSadU8x32Reg
            | Self::PackedSaturatingAddI16x8Reg
            | Self::PackedSaturatingAddI8x16Reg
            | Self::PackedSaturatingAddU16x8Reg
            | Self::PackedSaturatingAddU8x16Reg
            | Self::PackedSaturatingAddI16x16Reg
            | Self::PackedSaturatingAddU8x32Reg
            | Self::PackedSaturatingSubI16x8Reg
            | Self::PackedSaturatingSubI8x16Reg
            | Self::PackedSaturatingSubU16x8Reg
            | Self::PackedSaturatingSubU8x16Reg
            | Self::PackedSaturatingSubI16x16Reg
            | Self::PackedSaturatingSubU8x32Reg
            | Self::PackedShuffleBytesU8x32Reg
            | Self::PackedSubI16x16Reg
            | Self::PackedSubI16x8Reg
            | Self::PackedSubU8x16Reg
            | Self::PackedSubU8x32Reg
            | Self::PackedUnpackHighBytesU8x16Reg
            | Self::PackedUnpackHighBytesU8x32Reg
            | Self::PackedUnpackHighDoublewordsI16x16Reg
            | Self::PackedUnpackHighQuadwordsI16x16Reg
            | Self::PackedUnpackHighWordsI16x16Reg
            | Self::PackedUnpackLowBytesU8x16Reg
            | Self::PackedUnpackLowBytesU8x32Reg
            | Self::PackedUnpackLowDoublewordsI16x16Reg
            | Self::PackedUnpackLowQuadwordsI16x16Reg
            | Self::PackedUnpackLowWordsI16x16Reg
            | Self::PackedXorU8x32Reg => Some(X86TargetFeature::Avx512bw),
            _ => None,
        }
    }
}
