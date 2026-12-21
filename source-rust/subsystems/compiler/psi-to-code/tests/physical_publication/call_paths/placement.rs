// We replay the straight-line call-path entry over selected instruction IDs and
// physical register units to verify operand bindings and call inputs.
use super::*;

impl Expected {
    pub(super) fn trace(
        &self,
        profile: TargetProfile,
        program: &PostAllocationMachineProgram,
        selected: &SelectedFunction,
        bindings: &[PostAllocationMachineInstruction],
    ) -> Result<Vec<SelectedInstructionId>, &'static str> {
        let model = program.physical().model();
        let abi = call_abi(profile).map(|(name, _)| model.view_named(name).unwrap());
        let mut units = vec![None; model.units.len()];
        let block = &selected.blocks[0];
        if selected.blocks.len() != 1
            || block.id != selected.entry_block
            || bindings.len() != block.instructions.len() + 1
            || !bindings.last().unwrap().operands.is_empty()
            || bindings.last().unwrap().address.is_some()
            || bindings.last().unwrap().alternative.key.family != Family::ReturnUnit
            || bindings.last().unwrap().instruction
                != selected_instructions::terminator_instruction(&block.terminator).id
            || selected_instructions::terminator_instruction(&block.terminator).kind
                != Kind::ReturnUnit
        {
            return Err("entry block");
        }
        let mut values = vec![None; selected.virtual_registers.len()];
        let mut defined = vec![false; values.len()];
        let mut arguments = self.arguments.iter();
        let mut sites = Vec::new();
        for (instruction, physical) in block.instructions.iter().zip(bindings) {
            let (family, uses) = match instruction.kind {
                Kind::MaterializeI64 { .. } => (Family::MaterializeI64, 0),
                Kind::CopyI64 => (Family::CopyI64, 1),
                Kind::CallScalar { .. } => (Family::CallScalar, 2),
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
                | Kind::PackedLoad256Indexed { .. }
                | Kind::PackedStore256Indexed { .. }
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
                | Kind::PackedVexShiftRightArithmeticI32x4Reg { .. }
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
                | Kind::PackedShiftLeftU32x4Reg { .. }
                | Kind::PackedVexShiftLeftU32x4Reg { .. }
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
                | Kind::PackedLoad512 { .. }
                | Kind::PackedLoadInteger512 { .. }
                | Kind::PackedLoad256 { .. }
                | Kind::PackedStore512 { .. }
                | Kind::PackedStoreInteger512 { .. }
                | Kind::PackedStore256 { .. }
                | Kind::PackedMaterializeZero256
                | Kind::PackedBroadcastGpr256 { .. }
                | Kind::PackedBroadcastLoad64To256 { .. }
                | Kind::PackedBroadcastLoad128To256 { .. }
                | Kind::PackedCopy512Reg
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
                | Kind::PackedSaturatingAddI8x32Reg
                | Kind::PackedSaturatingAddU16x16Reg
                | Kind::PackedSaturatingSubU16x16Reg
                | Kind::PackedCmpEqI16x16Reg
                | Kind::PackedAddI64x4Reg
                | Kind::PackedSubI64x4Reg
                | Kind::PackedCmpEqI64x4Reg
                | Kind::PackedCmpGtI64x4Reg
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
                | Kind::PackedSadU8x32Reg
                | Kind::PackedAbsI8x32Reg
                | Kind::PackedAbsI16x16Reg
                | Kind::PackedAbsI32x8Reg
                | Kind::PackedMinU16x16Reg
                | Kind::PackedMaxU16x16Reg
                | Kind::PackedMinU32x8Reg
                | Kind::PackedMaxU32x8Reg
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
                | Kind::PackedLoad256Frame { .. }
                | Kind::PackedStore256Frame { .. }
                | Kind::PackedLoad512Frame { .. }
                | Kind::PackedStore512Frame { .. }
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
                | Kind::Bmi2WrappingShiftI64 { .. }
                | Kind::Bmi2ExactShiftI64 { .. }
                | Kind::WrappingShiftLeftI64
                | Kind::WrappingShiftRightI64
                | Kind::WrappingShiftRightU64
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
                | Kind::ExtendIntegerWord(_)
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
                | Kind::RestoreFloatingControl { .. } => return Err("instruction"),
            };
            if physical.address.is_some()
                || physical.instruction != instruction.id
                || physical.alternative.key.family != family
                || instruction.operands.len() != uses + 1
                || physical.operands.len() != uses + 1
            {
                return Err("form");
            }
            for (index, (operand, placed)) in instruction
                .operands
                .iter()
                .zip(&physical.operands)
                .enumerate()
            {
                let slot = defined
                    .get_mut(operand.virtual_register.0 as usize)
                    .ok_or("register range")?;
                if *slot != (index < uses) {
                    return Err("definition");
                }
                *slot = true;
                let view = model.view(placed.view).ok_or("view")?;
                let register = selected
                    .virtual_registers
                    .iter()
                    .find(|row| row.id == operand.virtual_register)
                    .ok_or("register")?;
                if operand.operand as usize != index
                    || placed.operand != operand.operand
                    || placed.virtual_register != operand.virtual_register
                    || operand.access.reads() != (index < uses)
                    || operand.access.writes() != (index == uses)
                    || placed.access != operand.access
                    || register.scalar_type != word()
                    || register.class != abi[0].class
                    || operand.class != register.class
                    || operand.fixed_view.is_some_and(|fixed| fixed != view.id)
                    || view.bits != 64
                    || placed.write_semantics != (index == uses).then_some(view.write_semantics)
                    || placed.class != operand.class
                    || view.class != placed.class
                    || placed.storage_units != view.units
                    || (index < uses
                        && (placed.read_units != view.units || !placed.write_units.is_empty()))
                    || (index == uses
                        && (placed.write_units != view.units || !placed.read_units.is_empty()))
                    || (family == Family::CallScalar
                        && (view.id != abi[index].id || operand.fixed_view != Some(view.id)))
                {
                    return Err("physical operand");
                }
            }
            let register_index =
                |index: usize| instruction.operands[index].virtual_register.0 as usize;
            // This fixture has no spill or edge transfers. Every read
            // must see its definition in every occupied register unit.
            for (index, read) in physical.operands[..uses].iter().enumerate() {
                if read
                    .read_units
                    .iter()
                    .any(|unit| units[unit.0 as usize] != Some(values[register_index(index)]))
                {
                    return Err("register contents");
                }
            }
            if let Kind::CallScalar {
                target: SelectedCallTarget::Machine(callee),
            } = instruction.kind
            {
                // Direct internal calls may keep live values in volatile
                // registers. Compute a conservative write set over *all*
                // blocks of this leaf. No allocator liveness queries.
                let leaf = program.machine.function(callee).ok_or("callee")?;
                let function = program.function(callee).ok_or("leaf")?;
                if !function.calls.is_empty()
                    || !function.normalized_foreign_calls.is_empty()
                    || !function.boundary_settlements.is_empty()
                {
                    return Err("nested leaf");
                }
                for row in leaf.instructions() {
                    for unit in row
                        .unit_defs
                        .iter()
                        .chain(row.unit_clobbers.iter())
                        .chain(row.implicit_unit_defs.iter())
                        .chain(row.implicit_unit_clobbers.iter())
                        .chain(
                            row.operands
                                .iter()
                                .flat_map(|operand| operand.write_units.iter()),
                        )
                    {
                        units[unit.0 as usize] = None;
                    }
                }
                for name in ["x16", "x17", "x30"] {
                    if let Some(view) = model.view_named(name) {
                        for unit in &view.units {
                            units[unit.0 as usize] = None;
                        }
                    }
                }
            } else {
                for unit in physical
                    .unit_defs
                    .iter()
                    .chain(physical.unit_clobbers.iter())
                    .chain(physical.implicit_unit_clobbers.iter())
                    .chain(physical.implicit_unit_defs.iter())
                {
                    units[unit.0 as usize] = None;
                }
            }
            let result = match instruction.kind {
                Kind::MaterializeI64 { value } => {
                    let [operation] = instruction.provenance.operations[..] else {
                        return Err("literal operation");
                    };
                    let [id] = instruction.provenance.values[..] else {
                        return Err("literal value");
                    };
                    if !self.literals.contains(&(operation, id, value)) {
                        return Err("constant");
                    }
                    Some(id)
                }
                Kind::CopyI64 => {
                    let source = values[register_index(0)];
                    if instruction.provenance.operations.is_empty() && source.is_some() {
                        // Check both sides of the ABI copy against the original argument.
                        let &(id, _) = arguments.next().ok_or("extra argument")?;
                        if instruction.provenance.values != [id] || source != Some(id) {
                            return Err("argument copy");
                        }
                        Some(id)
                    } else {
                        source
                    }
                }
                Kind::CallScalar { target } => {
                    let expected = self.calls.get(sites.len()).ok_or("extra call")?;
                    if target != SelectedCallTarget::Machine(expected.target)
                        || instruction.provenance.operations != [expected.path[0].1]
                        || !expected
                            .inputs
                            .iter()
                            .copied()
                            .map(Some)
                            .eq([values[register_index(0)], values[register_index(1)]])
                    {
                        return Err("call inputs");
                    }
                    sites.push(instruction.id);
                    None
                }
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
                | Kind::PackedLoad256Indexed { .. }
                | Kind::PackedStore256Indexed { .. }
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
                | Kind::PackedVexShiftRightArithmeticI32x4Reg { .. }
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
                | Kind::PackedShiftLeftU32x4Reg { .. }
                | Kind::PackedVexShiftLeftU32x4Reg { .. }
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
                | Kind::PackedLoad512 { .. }
                | Kind::PackedLoadInteger512 { .. }
                | Kind::PackedLoad256 { .. }
                | Kind::PackedStore512 { .. }
                | Kind::PackedStoreInteger512 { .. }
                | Kind::PackedStore256 { .. }
                | Kind::PackedMaterializeZero256
                | Kind::PackedBroadcastGpr256 { .. }
                | Kind::PackedBroadcastLoad64To256 { .. }
                | Kind::PackedBroadcastLoad128To256 { .. }
                | Kind::PackedCopy512Reg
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
                | Kind::PackedSaturatingAddI8x32Reg
                | Kind::PackedSaturatingAddU16x16Reg
                | Kind::PackedSaturatingSubU16x16Reg
                | Kind::PackedCmpEqI16x16Reg
                | Kind::PackedAddI64x4Reg
                | Kind::PackedSubI64x4Reg
                | Kind::PackedCmpEqI64x4Reg
                | Kind::PackedCmpGtI64x4Reg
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
                | Kind::PackedSadU8x32Reg
                | Kind::PackedAbsI8x32Reg
                | Kind::PackedAbsI16x16Reg
                | Kind::PackedAbsI32x8Reg
                | Kind::PackedMinU16x16Reg
                | Kind::PackedMaxU16x16Reg
                | Kind::PackedMinU32x8Reg
                | Kind::PackedMaxU32x8Reg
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
                | Kind::PackedLoad256Frame { .. }
                | Kind::PackedStore256Frame { .. }
                | Kind::PackedLoad512Frame { .. }
                | Kind::PackedStore512Frame { .. }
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
                | Kind::Bmi2WrappingShiftI64 { .. }
                | Kind::Bmi2ExactShiftI64 { .. }
                | Kind::WrappingShiftLeftI64
                | Kind::WrappingShiftRightI64
                | Kind::WrappingShiftRightU64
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
                | Kind::ExtendIntegerWord(_)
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
                | Kind::RestoreFloatingControl { .. } => unreachable!(),
            };
            values[register_index(uses)] = result;
            for unit in physical.operands[uses].write_units.iter() {
                units[unit.0 as usize] = Some(result);
            }
        }
        if arguments.next().is_some() || sites.len() != self.calls.len() {
            return Err("incomplete calls");
        }
        Ok(sites)
    }
}
