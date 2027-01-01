// Encoded operand, implicit-unit, call, and control-effect validation for catalog alternatives.

use register_model::{RegisterInstructionConstraint, RegisterOperandAccess};

use super::encoded_memory::validate_encoded_memory_and_stack;
use super::{
    MachineAlternativeApplicability, MachineBarrier, MachineEffectDeclaration,
    MachineEncodedControlEffect, MachineEncodedEffects, MachineEncodedMemoryEffect,
    MachineEncodedStackEffect, MachineEncodedTrapBehavior, MachineSemanticKind,
    call_roster_matches, has_policy_trap, implicit_roster_matches, touches_external_state,
};
use crate::MachineCallEffect::SupervisorNormalReturnV1;
use crate::MachineTrapBehavior::HostedExitReturnedV1;

pub(super) fn validate_encoded_effects(
    architecture: target::Architecture,
    constraint: &RegisterInstructionConstraint,
    declaration: &MachineEffectDeclaration,
    applicability: MachineAlternativeApplicability,
    encoded: &MachineEncodedEffects,
) -> Result<(), ()> {
    if let MachineSemanticKind::FloatResultPolicy(form) = declaration.semantic {
        let input_count = form.operand_count();
        if constraint.operands.len() != input_count + 1
            || constraint
                .operands
                .iter()
                .enumerate()
                .any(|(position, operand)| {
                    usize::from(operand.operand) != position
                        || operand.access
                            != if position < input_count {
                                RegisterOperandAccess::Use
                            } else {
                                RegisterOperandAccess::Def
                            }
                })
        {
            return Err(());
        }
    }
    if declaration.semantic == MachineSemanticKind::PrivilegedCrash {
        return if constraint.operands.is_empty()
            && !constraint.implicit_uses.is_empty()
            && constraint.implicit_defs == constraint.implicit_uses
            && !constraint.clobbers.is_empty()
            && encoded.external_operand_reads.is_empty()
            && encoded.external_operand_writes.is_empty()
            && encoded.implicit_unit_uses == constraint.implicit_uses
            && encoded.implicit_unit_defs == constraint.implicit_defs
            && encoded.implicit_unit_clobbers == constraint.clobbers
            && encoded.memory == MachineEncodedMemoryEffect::NoneV1
            && encoded.stack == MachineEncodedStackEffect::UnchangedV1
            && encoded.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::PrivilegedStopV1
            && applicability == MachineAlternativeApplicability::Always
        {
            Ok(())
        } else {
            Err(())
        };
    }
    if matches!(
        declaration.semantic,
        MachineSemanticKind::PrivilegeInterruptReturn
            | MachineSemanticKind::PrivilegeInterruptReturnFullContext
            | MachineSemanticKind::PrivilegeSystemReturn
            | MachineSemanticKind::PrivilegeSystemReturnFullContext
    ) {
        // Subset dispatch over the 4 privileged return forms admitted by the enclosing `matches!` guard.
        let (expected_reads, expected_memory): (&[u16], MachineEncodedMemoryEffect) =
            match declaration.semantic {
                MachineSemanticKind::PrivilegeInterruptReturn => {
                    (&[0, 1, 2, 3, 4], MachineEncodedMemoryEffect::NoneV1)
                }
                MachineSemanticKind::PrivilegeInterruptReturnFullContext => (
                    &[0, 1, 2, 3, 4, 5],
                    MachineEncodedMemoryEffect::ReadPointerV1 {
                        pointer_operand: 5,
                        byte_count: 120,
                    },
                ),
                MachineSemanticKind::PrivilegeSystemReturn => {
                    (&[0, 1], MachineEncodedMemoryEffect::NoneV1)
                }
                MachineSemanticKind::PrivilegeSystemReturnFullContext => (
                    &[0, 1, 2, 3],
                    MachineEncodedMemoryEffect::ReadPointerV1 {
                        pointer_operand: 3,
                        byte_count: 120,
                    },
                ),
                MachineSemanticKind::Crash
                | MachineSemanticKind::PrivilegedCrash
                | MachineSemanticKind::PackedLoadI16x4ZeroExtend
                | MachineSemanticKind::PackedLoad128
                | MachineSemanticKind::PackedStore128
                | MachineSemanticKind::PackedStore128Streaming
                | MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4
                | MachineSemanticKind::PackedLoad64ZeroExtend
                | MachineSemanticKind::PackedStore64
                | MachineSemanticKind::PackedLoad32ZeroExtend
                | MachineSemanticKind::PackedStore32
                | MachineSemanticKind::PackedLoad32ZeroExtendIndexed
                | MachineSemanticKind::PackedLoad32ScaledIndexed
                | MachineSemanticKind::PackedStore32Indexed
                | MachineSemanticKind::PackedLoad64ZeroExtendIndexed
                | MachineSemanticKind::PackedLoad128Indexed
                | MachineSemanticKind::PackedStore128Indexed
                | MachineSemanticKind::PackedLoad256Indexed
                | MachineSemanticKind::PackedStore256Indexed
                | MachineSemanticKind::PackedStore64Indexed
                | MachineSemanticKind::PackedLoad128Pair
                | MachineSemanticKind::PackedStore128Pair
                | MachineSemanticKind::PackedMaterializeZero
                | MachineSemanticKind::PackedFromGpr64ZeroExtend
                | MachineSemanticKind::PackedBroadcastGpr
                | MachineSemanticKind::PackedToGpr64
                | MachineSemanticKind::PackedHighToGpr64
                | MachineSemanticKind::PackedLaneToGpr
                | MachineSemanticKind::PackedMovemaskU8x16Reg
                | MachineSemanticKind::PackedMovemaskU8x32Reg
                | MachineSemanticKind::PackedMovemaskU32x4Reg
                | MachineSemanticKind::PackedMovemaskU64x2Reg
                | MachineSemanticKind::Float64ToVector128
                | MachineSemanticKind::Vector128ToFloat64
                | MachineSemanticKind::MaterializeScalarFloatImmediate
                | MachineSemanticKind::PackedFromGpr64Pair
                | MachineSemanticKind::PackedAddI16x8Reg
                | MachineSemanticKind::PackedSubI16x8Reg
                | MachineSemanticKind::PackedShiftRightArithmeticI16x8Reg
                | MachineSemanticKind::PackedShuffleI16x8Reg
                | MachineSemanticKind::PackedWidenU8x8ToI16x8Reg
                | MachineSemanticKind::PackedWidenHighU8x16ToI16x8Reg
                | MachineSemanticKind::PackedNarrowI16x8ToU8x8SaturatingReg
                | MachineSemanticKind::PackedAddU8x16Reg
                | MachineSemanticKind::PackedMinI16x8Reg
                | MachineSemanticKind::PackedCmpGtI16x8Reg
                | MachineSemanticKind::PackedBitAndI16x8Reg
                | MachineSemanticKind::PackedBitAndNotI16x8Reg
                | MachineSemanticKind::PackedAbsI16x8Reg
                | MachineSemanticKind::PackedAbsI8x16Reg
                | MachineSemanticKind::PackedAbsI32x4Reg
                | MachineSemanticKind::PackedSqrtF32x4Reg
                | MachineSemanticKind::PackedSqrtF64x2Reg
                | MachineSemanticKind::PackedConvertI32x4ToF32x4Reg
                | MachineSemanticKind::PackedConvertF16x4ToF32x4Reg
                | MachineSemanticKind::PackedConvertF32x4ToF16x4Reg
                | MachineSemanticKind::PackedConvertF32x4ToI32x4SaturatingReg
                | MachineSemanticKind::PackedAlignRightBytesU8x16Reg
                | MachineSemanticKind::PackedShiftLeftI16x8Reg
                | MachineSemanticKind::PackedShiftRightLogicalI16x8Reg
                | MachineSemanticKind::PackedShiftLeftU64x2Reg
                | MachineSemanticKind::PackedShiftRightLogicalU64x2Reg
                | MachineSemanticKind::PackedShiftLeftBytesU8x16Reg
                | MachineSemanticKind::PackedShiftRightBytesU8x16Reg
                | MachineSemanticKind::PackedShuffleU32x4Reg
                | MachineSemanticKind::PackedAesEncryptRound
                | MachineSemanticKind::PackedAesEncryptLastRound
                | MachineSemanticKind::PackedAesDecryptRound
                | MachineSemanticKind::PackedAesDecryptLastRound
                | MachineSemanticKind::PackedSha256Message1
                | MachineSemanticKind::PackedSha256Message2
                | MachineSemanticKind::PackedIntegerBinary512
                | MachineSemanticKind::PackedIntegerUnary512
                | MachineSemanticKind::PackedInsertHigh256Of512Reg
                | MachineSemanticKind::PackedVexShiftLeftUniformI16x8Reg
                | MachineSemanticKind::PackedExtract256Of512Reg
                | MachineSemanticKind::PackedWidenU8x32ToI16x32Reg
                | MachineSemanticKind::PackedBroadcastGpr512
                | MachineSemanticKind::PackedAddF32x16
                | MachineSemanticKind::PackedMulF32x16
                | MachineSemanticKind::PackedUsdotAddU8I8x64ToI32x16
                | MachineSemanticKind::Vpternlogd128
                | MachineSemanticKind::Vpternlogd256
                | MachineSemanticKind::Vpternlogd512
                | MachineSemanticKind::PackedFmaF32x16
                | MachineSemanticKind::PackedSha256Rounds2
                | MachineSemanticKind::PackedDeinterleave3U8x16
                | MachineSemanticKind::PackedInterleave3U8x16
                | MachineSemanticKind::PackedDeinterleave4U8x16
                | MachineSemanticKind::PackedInterleave4U8x16
                | MachineSemanticKind::PackedInterleave4U8x8
                | MachineSemanticKind::PackedCmpEqU8x16
                | MachineSemanticKind::PackedMovemaskU8x16
                | MachineSemanticKind::PackedAddU32x4Reg
                | MachineSemanticKind::PackedUdotU8x16ToU32x4Reg
                | MachineSemanticKind::PackedBitXorU64x2Reg
                | MachineSemanticKind::PackedClmulStepU64x2Reg
                | MachineSemanticKind::PackedClmulProductU64x2Reg
                | MachineSemanticKind::PackedUnaryRoundReg
                | MachineSemanticKind::PackedBinaryRoundReg
                | MachineSemanticKind::PackedTernaryRoundReg
                | MachineSemanticKind::PackedClmulXorU64x2Reg
                | MachineSemanticKind::PackedAddF32x4Reg
                | MachineSemanticKind::ScalarFloatBinaryReg
                | MachineSemanticKind::ScalarFloatUnaryReg
                | MachineSemanticKind::ScalarFloatCompareReg
                | MachineSemanticKind::ScalarFloatCompareFlags
                | MachineSemanticKind::SelectI64
                | MachineSemanticKind::CopyFloat64
                | MachineSemanticKind::PackedSubF32x4Reg
                | MachineSemanticKind::PackedMulF32x4Reg
                | MachineSemanticKind::PackedFmaF32x4Reg
                | MachineSemanticKind::PackedFmaF64x2Reg
                | MachineSemanticKind::PackedTableLookup2U8x16Reg
                | MachineSemanticKind::PackedAbsDiffI16x8Reg
                | MachineSemanticKind::PackedDifferenceReg
                | MachineSemanticKind::PackedBitSelectI16x8Reg
                | MachineSemanticKind::PackedMulI16x8Reg
                | MachineSemanticKind::PackedTblU8x16Reg
                | MachineSemanticKind::PackedSanitizeTblIndicesU8x16Reg
                | MachineSemanticKind::PackedTblU8x16RawReg
                | MachineSemanticKind::PackedBitOrU8x16Reg
                | MachineSemanticKind::PackedMulI32x4Reg
                | MachineSemanticKind::PackedShiftRightArithmeticI32x4Reg
                | MachineSemanticKind::PackedWidenI16x4ToI32x4Reg
                | MachineSemanticKind::PackedNarrowI32x4ToI16x4SaturatingReg
                | MachineSemanticKind::PackedNarrowI32x4ToI16x4WrappingReg
                | MachineSemanticKind::PackedSubI32x4Reg
                | MachineSemanticKind::PackedPackI32x4PairToI16x8SaturatingReg
                | MachineSemanticKind::PackedNarrowPairI16x8ToU8x16SaturatingReg
                | MachineSemanticKind::PackedWidenDupU8x4ToI16x8Reg
                | MachineSemanticKind::PackedRoundingShiftRightArithmeticI32x4Reg
                | MachineSemanticKind::PackedWidenLowI16x8ToI32x4Reg
                | MachineSemanticKind::PackedWidenHighI16x8ToI32x4Reg
                | MachineSemanticKind::PackedCmpEqU8x16Reg
                | MachineSemanticKind::PackedCmpGtI8x16Reg
                | MachineSemanticKind::PackedBitAndU8x16Reg
                | MachineSemanticKind::PackedShiftLeftU32x4Reg
                | MachineSemanticKind::PackedShiftRightLogicalU32x4Reg
                | MachineSemanticKind::PackedBitAndU32x4Reg
                | MachineSemanticKind::PackedBitAndNotU32x4Reg
                | MachineSemanticKind::PackedBitXorU32x4Reg
                | MachineSemanticKind::PackedBitOrU32x4Reg
                | MachineSemanticKind::PackedSubU8x16Reg
                | MachineSemanticKind::PackedMinU8x16Reg
                | MachineSemanticKind::PackedMaxU8x16Reg
                | MachineSemanticKind::PackedCmpEqU32x4Reg
                | MachineSemanticKind::PackedCmpGtI32x4Reg
                | MachineSemanticKind::PackedDivF32x4Reg
                | MachineSemanticKind::PackedAddF64x2Reg
                | MachineSemanticKind::PackedSubF64x2Reg
                | MachineSemanticKind::PackedMulF64x2Reg
                | MachineSemanticKind::PackedDivF64x2Reg
                | MachineSemanticKind::PackedMinF32x4Reg
                | MachineSemanticKind::PackedMaxF32x4Reg
                | MachineSemanticKind::PackedMinF64x2Reg
                | MachineSemanticKind::PackedMaxF64x2Reg
                | MachineSemanticKind::PackedNegF32x4Reg
                | MachineSemanticKind::PackedBitSelectF32x4Reg
                | MachineSemanticKind::PackedCmpEqF32x4Reg
                | MachineSemanticKind::PackedCmpLtF32x4Reg
                | MachineSemanticKind::PackedCmpLeF32x4Reg
                | MachineSemanticKind::PackedCmpEqF64x2Reg
                | MachineSemanticKind::PackedCmpLtF64x2Reg
                | MachineSemanticKind::PackedCmpLeF64x2Reg
                | MachineSemanticKind::PackedMulHighI16x8Reg
                | MachineSemanticKind::PackedMulHighRoundScaleI16x8Reg
                | MachineSemanticKind::PackedMulHighRoundScaleI16x8RawReg
                | MachineSemanticKind::PackedAddU64x2Reg
                | MachineSemanticKind::PackedSubU64x2Reg
                | MachineSemanticKind::PackedMaxI16x8Reg
                | MachineSemanticKind::PackedCmpEqI16x8Reg
                | MachineSemanticKind::PackedSaturatingAddU8x16Reg
                | MachineSemanticKind::PackedSaturatingSubU8x16Reg
                | MachineSemanticKind::PackedSaturatingAddI8x16Reg
                | MachineSemanticKind::PackedSaturatingSubI8x16Reg
                | MachineSemanticKind::PackedSaturatingAddI16x8Reg
                | MachineSemanticKind::PackedSaturatingSubI16x8Reg
                | MachineSemanticKind::PackedSaturatingAddU16x8Reg
                | MachineSemanticKind::PackedSaturatingSubU16x8Reg
                | MachineSemanticKind::PackedMinI8x16Reg
                | MachineSemanticKind::PackedMaxI8x16Reg
                | MachineSemanticKind::PackedMinU16x8Reg
                | MachineSemanticKind::PackedMaxU16x8Reg
                | MachineSemanticKind::PackedMinI32x4Reg
                | MachineSemanticKind::PackedMaxI32x4Reg
                | MachineSemanticKind::PackedMinU32x4Reg
                | MachineSemanticKind::PackedMaxU32x4Reg
                | MachineSemanticKind::PackedAvgU8x16Reg
                | MachineSemanticKind::PackedAvgU16x8Reg
                | MachineSemanticKind::PackedMulHighU16x8Reg
                | MachineSemanticKind::PackedMulAddWordsToI32x4Reg
                | MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x8Reg
                | MachineSemanticKind::PackedCmpEqU64x2Reg
                | MachineSemanticKind::PackedCmpGtI64x2Reg
                | MachineSemanticKind::PackedMulAddI32x4Reg
                | MachineSemanticKind::PackedMulSubI32x4Reg
                | MachineSemanticKind::PackedMulAddI16x8Reg
                | MachineSemanticKind::PackedMulSubI16x8Reg
                | MachineSemanticKind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg
                | MachineSemanticKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg
                | MachineSemanticKind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg
                | MachineSemanticKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg
                | MachineSemanticKind::PackedCopy128Reg
                | MachineSemanticKind::VZeroUpper
                | MachineSemanticKind::PackedLoad512
                | MachineSemanticKind::PackedLoad256
                | MachineSemanticKind::PackedStore512
                | MachineSemanticKind::PackedStore256
                | MachineSemanticKind::PackedCopy512Reg
                | MachineSemanticKind::PackedCopy256Reg
                | MachineSemanticKind::PackedMaterializeZero256
                | MachineSemanticKind::PackedMaterializeZero512
                | MachineSemanticKind::PackedBroadcastGpr256
                | MachineSemanticKind::PackedSplatF32x8Reg
                | MachineSemanticKind::PackedAddF32x8Reg
                | MachineSemanticKind::PackedSubF32x8Reg
                | MachineSemanticKind::PackedMulF32x8Reg
                | MachineSemanticKind::PackedFmaF32x8Reg
                | MachineSemanticKind::PackedSdotAddI8x32ToI32x8Reg
                | MachineSemanticKind::PackedUsdotAddU8I8x32ToI32x8Reg
                | MachineSemanticKind::PackedAvxVnniDotAddU8I8x32Reg
                | MachineSemanticKind::PackedConvertF16x8ToF32x8Reg
                | MachineSemanticKind::PackedConvertF32x8ToF16x8Reg
                | MachineSemanticKind::PackedHsumF32x8ToF32Reg
                | MachineSemanticKind::PackedAddI16x16Reg
                | MachineSemanticKind::PackedSubI16x16Reg
                | MachineSemanticKind::PackedMaddI16x16ToI32x8Reg
                | MachineSemanticKind::PackedAddI32x8Reg
                | MachineSemanticKind::PackedSubI32x8Reg
                | MachineSemanticKind::PackedMulI32x8Reg
                | MachineSemanticKind::PackedPackI32x8ToI16x16Reg
                | MachineSemanticKind::PackedNarrowI16x16ToU8x32Reg
                | MachineSemanticKind::PackedSraI16x16Reg
                | MachineSemanticKind::PackedSraI32x8Reg
                | MachineSemanticKind::PackedSllI32x8Reg
                | MachineSemanticKind::PackedMinI32x8Reg
                | MachineSemanticKind::PackedMaxI32x8Reg
                | MachineSemanticKind::PackedSrlI32x8Reg
                | MachineSemanticKind::PackedPermuteVarI32x8Reg
                | MachineSemanticKind::PackedMinI16x16Reg
                | MachineSemanticKind::PackedMaxI16x16Reg
                | MachineSemanticKind::PackedSllI16x16Reg
                | MachineSemanticKind::PackedSrlI16x16Reg
                | MachineSemanticKind::PackedMinF32x8Reg
                | MachineSemanticKind::PackedMaxF32x8Reg
                | MachineSemanticKind::PackedConvertF32x8ToI32x8SaturatingReg
                | MachineSemanticKind::PackedConvertI32x8ToF32x8Reg
                | MachineSemanticKind::PackedCmpGtI16x16Reg
                | MachineSemanticKind::PackedCmpF32x8Reg
                | MachineSemanticKind::PackedAndNotU8x32Reg
                | MachineSemanticKind::PackedAbsDiffI16x16Reg
                | MachineSemanticKind::PackedWidenU8x16ToI16x16Reg
                | MachineSemanticKind::PackedWidenI16x8ToI32x8Reg
                | MachineSemanticKind::PackedAddU8x32Reg
                | MachineSemanticKind::PackedSubU8x32Reg
                | MachineSemanticKind::PackedSaturatingAddU8x32Reg
                | MachineSemanticKind::PackedSaturatingSubU8x32Reg
                | MachineSemanticKind::PackedSaturatingAddI16x16Reg
                | MachineSemanticKind::PackedSaturatingSubI16x16Reg
                | MachineSemanticKind::PackedXorU8x32Reg
                | MachineSemanticKind::PackedAndU8x32Reg
                | MachineSemanticKind::PackedOrU8x32Reg
                | MachineSemanticKind::PackedSaturatingAddI8x32Reg
                | MachineSemanticKind::PackedSaturatingAddU16x16Reg
                | MachineSemanticKind::PackedSaturatingSubU16x16Reg
                | MachineSemanticKind::PackedCmpEqI16x16Reg
                | MachineSemanticKind::PackedAddI64x4Reg
                | MachineSemanticKind::PackedSubI64x4Reg
                | MachineSemanticKind::PackedCmpEqI64x4Reg
                | MachineSemanticKind::PackedCmpGtI64x4Reg
                | MachineSemanticKind::PackedSaturatingSubI8x32Reg
                | MachineSemanticKind::PackedMinI8x32Reg
                | MachineSemanticKind::PackedMaxI8x32Reg
                | MachineSemanticKind::PackedCmpGtI8x32Reg
                | MachineSemanticKind::PackedMinU8x32Reg
                | MachineSemanticKind::PackedShuffleBytesU8x32Reg
                | MachineSemanticKind::PackedMaxU8x32Reg
                | MachineSemanticKind::PackedEqualU8x32Reg
                | MachineSemanticKind::PackedUnpackLowWordsI16x16Reg
                | MachineSemanticKind::PackedUnpackHighWordsI16x16Reg
                | MachineSemanticKind::PackedPackInLanesI32x8ToI16x16Reg
                | MachineSemanticKind::PackedUnpackLowDoublewordsI16x16Reg
                | MachineSemanticKind::PackedUnpackHighDoublewordsI16x16Reg
                | MachineSemanticKind::PackedUnpackLowQuadwordsI16x16Reg
                | MachineSemanticKind::PackedUnpackHighQuadwordsI16x16Reg
                | MachineSemanticKind::PackedNarrowPairInLanesI16x16ToU8x32Reg
                | MachineSemanticKind::PackedBroadcastLoad64To256
                | MachineSemanticKind::PackedBroadcastLoad128To256
                | MachineSemanticKind::PackedExtractLow128Of256Reg
                | MachineSemanticKind::PackedExtractHigh128Of256Reg
                | MachineSemanticKind::PackedBlendHalvesI256Reg
                | MachineSemanticKind::PackedInsertHigh128Of256Reg
                | MachineSemanticKind::PackedWidenLowInLanesU8x32Reg
                | MachineSemanticKind::PackedWidenHighInLanesU8x32Reg
                | MachineSemanticKind::PackedMulI16x16Reg
                | MachineSemanticKind::PackedMulHighI16x16Reg
                | MachineSemanticKind::PackedMulHighRoundScaleI16x16Reg
                | MachineSemanticKind::PackedMulHighRoundScaleI16x16RawReg
                | MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x16Reg
                | MachineSemanticKind::PackedAlignRightBytesU8x32Reg
                | MachineSemanticKind::PackedPermute2x128I16x16Reg
                | MachineSemanticKind::PackedWidenU8x8ToI32x8Reg
                | MachineSemanticKind::PackedUnpackLowBytesU8x32Reg
                | MachineSemanticKind::PackedUnpackHighBytesU8x32Reg
                | MachineSemanticKind::PackedUnpackLowBytesU8x16Reg
                | MachineSemanticKind::PackedUnpackHighBytesU8x16Reg
                | MachineSemanticKind::PackedConcatU8x8Reg
                | MachineSemanticKind::PackedWidenAddU8x8ToI16x8Reg
                | MachineSemanticKind::PackedWidenAddHighU8x16ToI16x8Reg
                | MachineSemanticKind::PackedWidenMulU8x8ToU16x8Reg
                | MachineSemanticKind::PackedWidenMulHighU8x16ToU16x8Reg
                | MachineSemanticKind::PackedWidenMulAddU8x8ToU16x8Reg
                | MachineSemanticKind::PackedWidenMulAddHighU8x16ToU16x8Reg
                | MachineSemanticKind::PackedWidenMulI16x4ToI32x4Reg
                | MachineSemanticKind::PackedWidenMulHighI16x8ToI32x4Reg
                | MachineSemanticKind::PackedWidenMulAddI16x4ToI32x4Reg
                | MachineSemanticKind::PackedWidenMulAddHighI16x8ToI32x4Reg
                | MachineSemanticKind::PackedWidenMulI32x2ToI64x2Reg
                | MachineSemanticKind::PackedWidenMulHighI32x4ToI64x2Reg
                | MachineSemanticKind::PackedWidenMulU32x2ToU64x2Reg
                | MachineSemanticKind::PackedWidenMulHighU32x4ToU64x2Reg
                | MachineSemanticKind::PackedWidenMulAddI32x2ToI64x2Reg
                | MachineSemanticKind::PackedWidenMulAddHighI32x4ToI64x2Reg
                | MachineSemanticKind::PackedWidenMulAddU32x2ToU64x2Reg
                | MachineSemanticKind::PackedWidenMulAddHighU32x4ToU64x2Reg
                | MachineSemanticKind::PackedUdotAddU8x16ToU32x4Reg
                | MachineSemanticKind::PackedSdotAddI8x16ToI32x4Reg
                | MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4Reg
                | MachineSemanticKind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg
                | MachineSemanticKind::PackedCmpGeU16x8Reg
                | MachineSemanticKind::PackedCmpGtU16x8Reg
                | MachineSemanticKind::PackedSubHalvingU16x8Reg
                | MachineSemanticKind::PackedShiftLanesI16x8Reg
                | MachineSemanticKind::PackedShiftLeftUniformI16x8Reg
                | MachineSemanticKind::PackedSseBinary128Reg
                | MachineSemanticKind::PackedSseUnary128Reg
                | MachineSemanticKind::PackedSseMaterializeZero
                | MachineSemanticKind::PackedSadU8x32Reg
                | MachineSemanticKind::PackedAbsI8x32Reg
                | MachineSemanticKind::PackedAbsI16x16Reg
                | MachineSemanticKind::PackedAbsI32x8Reg
                | MachineSemanticKind::PackedMinU16x16Reg
                | MachineSemanticKind::PackedMaxU16x16Reg
                | MachineSemanticKind::PackedMinU32x8Reg
                | MachineSemanticKind::PackedMaxU32x8Reg
                | MachineSemanticKind::PackedShiftLanesU16x8Reg
                | MachineSemanticKind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg
                | MachineSemanticKind::PackedAbsF32x4Reg
                | MachineSemanticKind::PackedAbsF64x2Reg
                | MachineSemanticKind::PackedNegF64x2Reg
                | MachineSemanticKind::PackedReduceIntReg
                | MachineSemanticKind::PackedReduceFloatReg
                | MachineSemanticKind::PackedShuffleGeneralI16x8Reg
                | MachineSemanticKind::PackedDeinterleave3U8x16MemToRegs
                | MachineSemanticKind::PackedInterleave3U8x16RegsToMem
                | MachineSemanticKind::PackedDeinterleave4U8x16MemToRegs
                | MachineSemanticKind::PackedInterleave4U8x16RegsToMem
                | MachineSemanticKind::PackedInterleave4U8x8RegsToMem
                | MachineSemanticKind::CopyBytes
                | MachineSemanticKind::VectorCopyBytes
                | MachineSemanticKind::StreamingCopy
                | MachineSemanticKind::Bmi1AndnI64
                | MachineSemanticKind::Bmi1BlsrI64
                | MachineSemanticKind::Bmi2BzhiU64
                | MachineSemanticKind::BitwiseAndI64
                | MachineSemanticKind::BitwiseXorI64
                | MachineSemanticKind::CallAggregate
                | MachineSemanticKind::ReturnAggregate
                | MachineSemanticKind::HostedExitProcessI32
                | MachineSemanticKind::LoadPacked3
                | MachineSemanticKind::LoadPacked5
                | MachineSemanticKind::LoadPacked6
                | MachineSemanticKind::LoadPacked7
                | MachineSemanticKind::StorePacked
                | MachineSemanticKind::Load8
                | MachineSemanticKind::Load16
                | MachineSemanticKind::Load32
                | MachineSemanticKind::Float32ToBits
                | MachineSemanticKind::Float64ToBits
                | MachineSemanticKind::BitsToFloat32
                | MachineSemanticKind::BitsToFloat64
                | MachineSemanticKind::Load8Indexed
                | MachineSemanticKind::Load16Indexed
                | MachineSemanticKind::Load32Indexed
                | MachineSemanticKind::Load64Indexed
                | MachineSemanticKind::LoadIndexed8
                | MachineSemanticKind::LoadIndexed16
                | MachineSemanticKind::LoadIndexed32
                | MachineSemanticKind::LoadIndexed64
                | MachineSemanticKind::StoreIndexed
                | MachineSemanticKind::CompareMemI64
                | MachineSemanticKind::CompareMemByteImmediate
                | MachineSemanticKind::CompareMemI64Immediate
                | MachineSemanticKind::AddMemI64
                | MachineSemanticKind::CompareI64Zero
                | MachineSemanticKind::MaterializeI64
                | MachineSemanticKind::CopyI64
                | MachineSemanticKind::ExactAddI64
                | MachineSemanticKind::ExactAddI64Immediate
                | MachineSemanticKind::ExactSubtractI64
                | MachineSemanticKind::ExactDivideU64
                | MachineSemanticKind::MultiplyHighU64
                | MachineSemanticKind::MultiplyHighI64
                | MachineSemanticKind::ExactMultiplyI64Immediate
                | MachineSemanticKind::WrappingMultiplyI64Immediate
                | MachineSemanticKind::ExactSubtractI64Immediate
                | MachineSemanticKind::WrappingSubtractI64Immediate
                | MachineSemanticKind::ShiftLeftI64Immediate
                | MachineSemanticKind::ShiftRightU64Immediate
                | MachineSemanticKind::ShiftRightI64Immediate
                | MachineSemanticKind::RotateRightI64Immediate
                | MachineSemanticKind::RotateRightI32Immediate
                | MachineSemanticKind::BitwiseAndI64Mask
                | MachineSemanticKind::ExtractBitsU64
                | MachineSemanticKind::WrappingAddI64Immediate
                | MachineSemanticKind::BitwiseAndI64Immediate
                | MachineSemanticKind::BitwiseOrI64Immediate
                | MachineSemanticKind::BitwiseXorI64Immediate
                | MachineSemanticKind::ConditionalBranchNonZero
                | MachineSemanticKind::ConditionalBranchZero
                | MachineSemanticKind::BranchIfNonZeroI64
                | MachineSemanticKind::BranchIfZeroI64
                | MachineSemanticKind::ReturnScalar
                | MachineSemanticKind::ReturnUnit
                | MachineSemanticKind::CompareI64
                | MachineSemanticKind::CompareShiftedI64
                | MachineSemanticKind::CompareShiftedI32
                | MachineSemanticKind::TestShiftedI64
                | MachineSemanticKind::TestShiftedI32
                | MachineSemanticKind::CompareI64Immediate
                | MachineSemanticKind::ConditionalCompareI64
                | MachineSemanticKind::ConditionalCompareI64Immediate
                | MachineSemanticKind::ConditionalBranchU64LessThan
                | MachineSemanticKind::ConditionalBranchI64LessThan
                | MachineSemanticKind::ConditionalBranchU64GreaterOrEqual
                | MachineSemanticKind::ConditionalBranchI64GreaterOrEqual
                | MachineSemanticKind::ConditionalBranchU64LessOrEqual
                | MachineSemanticKind::ConditionalBranchU64GreaterThan
                | MachineSemanticKind::CallScalar
                | MachineSemanticKind::Jump
                | MachineSemanticKind::ZeroExtendU8
                | MachineSemanticKind::ZeroExtendU32
                | MachineSemanticKind::ZeroExtendU16
                | MachineSemanticKind::ExtendIntegerWord
                | MachineSemanticKind::SignExtendI8
                | MachineSemanticKind::SignExtendI16
                | MachineSemanticKind::SignExtendI32
                | MachineSemanticKind::Load64
                | MachineSemanticKind::Load64Pair
                | MachineSemanticKind::Store64Pair
                | MachineSemanticKind::Store64
                | MachineSemanticKind::Load8Frame
                | MachineSemanticKind::Load16Frame
                | MachineSemanticKind::Load32Frame
                | MachineSemanticKind::Load64Frame
                | MachineSemanticKind::Store8Frame
                | MachineSemanticKind::Store16Frame
                | MachineSemanticKind::Store32Frame
                | MachineSemanticKind::PackedLoad256Frame
                | MachineSemanticKind::PackedLoad512Frame
                | MachineSemanticKind::PackedLoad128Frame
                | MachineSemanticKind::PackedStore256Frame
                | MachineSemanticKind::PackedStore512Frame
                | MachineSemanticKind::PackedStore128Frame
                | MachineSemanticKind::PackedLoad128FramePair
                | MachineSemanticKind::PackedStore128FramePair
                | MachineSemanticKind::LoadFloat64Frame
                | MachineSemanticKind::StoreFloat64Frame
                | MachineSemanticKind::FrameAddress
                | MachineSemanticKind::CallUnit
                | MachineSemanticKind::ByteViewAddress
                | MachineSemanticKind::AddShiftedLeftI64
                | MachineSemanticKind::MultiplyAddI64
                | MachineSemanticKind::ShiftedAluI64
                | MachineSemanticKind::ShiftedAluI32
                | MachineSemanticKind::HostedWriteByteI32
                | MachineSemanticKind::Store
                | MachineSemanticKind::AddressOffset
                | MachineSemanticKind::MaterializeBooleanEqual
                | MachineSemanticKind::MaterializeBooleanNotEqual
                | MachineSemanticKind::MaterializeBooleanU64LessThan
                | MachineSemanticKind::MaterializeBooleanI64LessThan
                | MachineSemanticKind::MaterializeBooleanU64LessOrEqual
                | MachineSemanticKind::MaterializeBooleanI64LessOrEqual
                | MachineSemanticKind::WrappingRemainderI64
                | MachineSemanticKind::WrappingAddI64
                | MachineSemanticKind::SaturatingAdd(_)
                | MachineSemanticKind::SaturatingSubtract(_)
                | MachineSemanticKind::SaturatingDivide(_)
                | MachineSemanticKind::SaturatingRemainder(_)
                | MachineSemanticKind::NormalizedForeignCall
                | MachineSemanticKind::ExactMultiplyI64
                | MachineSemanticKind::ExactRemainderU64
                | MachineSemanticKind::WrappingSubtractI64
                | MachineSemanticKind::WrappingMultiplyI64
                | MachineSemanticKind::WrappingDivideI64
                | MachineSemanticKind::BitwiseOrI64
                | MachineSemanticKind::BitwiseNotI64
                | MachineSemanticKind::LzcntU64
                | MachineSemanticKind::LzcntU32
                | MachineSemanticKind::LeadingZerosNonZeroU64
                | MachineSemanticKind::LeadingZerosNonZeroU32
                | MachineSemanticKind::TrailingZerosNonZeroU64
                | MachineSemanticKind::TrailingZerosNonZeroU32
                | MachineSemanticKind::Bmi1TrailingZerosU64
                | MachineSemanticKind::Bmi1TrailingZerosU32
                | MachineSemanticKind::CountOnesU64
                | MachineSemanticKind::CountOnesU32
                | MachineSemanticKind::Sse42CountOnesU64
                | MachineSemanticKind::Sse42CountOnesU32
                | MachineSemanticKind::TrailingZerosU64
                | MachineSemanticKind::TrailingZerosU32
                | MachineSemanticKind::LeadingZerosU64
                | MachineSemanticKind::LeadingZerosU32
                | MachineSemanticKind::SwapBytesU64
                | MachineSemanticKind::SwapBytesU32
                | MachineSemanticKind::SaveFloatingControl
                | MachineSemanticKind::RestoreFloatingControl
                | MachineSemanticKind::WrappingShiftLeftI64
                | MachineSemanticKind::WrappingShiftRightI64
                | MachineSemanticKind::WrappingShiftRightU64
                | MachineSemanticKind::Bmi2WrappingShiftI64
                | MachineSemanticKind::Bmi2ExactShiftI64
                | MachineSemanticKind::ExactShiftLeftI64
                | MachineSemanticKind::ExactShiftRightI64
                | MachineSemanticKind::ExactShiftRightU64
                | MachineSemanticKind::ExactDivideI64
                | MachineSemanticKind::ExactRemainderI64
                | MachineSemanticKind::SaturatingMultiply(_)
                | MachineSemanticKind::ImageAddress
                | MachineSemanticKind::ScanByteSequence
                | MachineSemanticKind::LoadEncodedScalar
                | MachineSemanticKind::StoreEncodedScalar
                | MachineSemanticKind::CompareByteSequences
                | MachineSemanticKind::ZeroBytes
                | MachineSemanticKind::VectorZeroBytes
                | MachineSemanticKind::PortWrite
                | MachineSemanticKind::SystemRegisterRead
                | MachineSemanticKind::SystemRegisterWrite
                | MachineSemanticKind::PortRegisterRead
                | MachineSemanticKind::PortRegisterWrite
                | MachineSemanticKind::ModelSpecificRead
                | MachineSemanticKind::ModelSpecificWrite
                | MachineSemanticKind::ProcessorHalt
                | MachineSemanticKind::SwapGsBase
                | MachineSemanticKind::CpuFeatureProbe
                | MachineSemanticKind::TimeStampCounterRead
                | MachineSemanticKind::SoftwareInterrupt
                | MachineSemanticKind::InterruptControl
                | MachineSemanticKind::MemoryFence
                | MachineSemanticKind::CpuPause
                | MachineSemanticKind::CpuNop
                | MachineSemanticKind::PrefetchRead
                | MachineSemanticKind::ControlRegisterRead
                | MachineSemanticKind::ControlRegisterWrite
                | MachineSemanticKind::GlobalDescriptorTableLoad
                | MachineSemanticKind::GlobalDescriptorTableStore
                | MachineSemanticKind::FxStateSave
                | MachineSemanticKind::FxStateRestore
                | MachineSemanticKind::AtomicFence
                | MachineSemanticKind::InvokeNoNormal
                | MachineSemanticKind::TailCall
                | MachineSemanticKind::TaskRegisterActivate
                | MachineSemanticKind::TaskRegisterRead
                | MachineSemanticKind::InstalledInterruptCpuCheck
                | MachineSemanticKind::InstalledInterruptTaskCommit
                | MachineSemanticKind::InstalledInterruptTablePublication
                | MachineSemanticKind::CodeSegmentReload
                | MachineSemanticKind::DataSegmentReload
                | MachineSemanticKind::SegmentSelectorRead
                | MachineSemanticKind::TrappingInteger(_)
                | MachineSemanticKind::AtomicAccess(_)
                | MachineSemanticKind::NearestIeeeFloatArithmetic(_)
                | MachineSemanticKind::FloatResultPolicy(_)
                | MachineSemanticKind::AccessorScalarAccess(_) => unreachable!(),
            };
        return if encoded.external_operand_reads == expected_reads
            && encoded.external_operand_writes.is_empty()
            && encoded.implicit_unit_uses == constraint.implicit_uses
            && encoded.implicit_unit_defs == constraint.implicit_defs
            && encoded.implicit_unit_clobbers == constraint.clobbers
            && encoded.memory == expected_memory
            && encoded.stack == MachineEncodedStackEffect::UnchangedV1
            && encoded.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::PrivilegedStopV1
            && applicability == MachineAlternativeApplicability::Always
        {
            Ok(())
        } else {
            Err(())
        };
    }
    if declaration.semantic == MachineSemanticKind::Crash {
        return if constraint.operands.is_empty()
            && !constraint.implicit_uses.is_empty()
            && constraint.implicit_defs == constraint.implicit_uses
            && constraint.clobbers.is_empty()
            && encoded.external_operand_reads.is_empty()
            && encoded.external_operand_writes.is_empty()
            && encoded.implicit_unit_uses == constraint.implicit_uses
            && encoded.implicit_unit_defs == constraint.implicit_defs
            && encoded.implicit_unit_clobbers.is_empty()
            && encoded.memory == MachineEncodedMemoryEffect::NoneV1
            && encoded.stack == MachineEncodedStackEffect::UnchangedV1
            && encoded.trap == MachineEncodedTrapBehavior::ExplicitCrashV1
            && encoded.control == MachineEncodedControlEffect::CrashV1
            && applicability == MachineAlternativeApplicability::Always
        {
            Ok(())
        } else {
            Err(())
        };
    }
    if matches!(
        declaration.semantic,
        MachineSemanticKind::LoadPacked3
            | MachineSemanticKind::LoadPacked5
            | MachineSemanticKind::LoadPacked6
            | MachineSemanticKind::LoadPacked7
            | MachineSemanticKind::StorePacked
    ) {
        let load = declaration.semantic != MachineSemanticKind::StorePacked;
        if constraint.operands.len() != 3
            || constraint
                .operands
                .iter()
                .enumerate()
                .any(|(index, operand)| {
                    let writes = index == 2 || (load && index == 1);
                    operand.operand != index as u16
                        || operand.access
                            != if writes {
                                RegisterOperandAccess::Def
                            } else {
                                RegisterOperandAccess::Use
                            }
                        || operand.early_clobber != writes
                        || operand.tied_to.is_some()
                })
            || encoded.external_operand_reads.as_slice()
                != if load { &[0][..] } else { &[0, 1][..] }
            || encoded.external_operand_writes.as_slice()
                != if load { &[1, 2][..] } else { &[2][..] }
        {
            return Err(());
        }
    }
    let canonical = |values: &[u16]| values.windows(2).all(|pair| pair[0] < pair[1]);
    if !canonical(&encoded.external_operand_reads)
        || !canonical(&encoded.external_operand_writes)
        || encoded
            .implicit_unit_uses
            .windows(2)
            .any(|pair| pair[0] >= pair[1])
        || encoded
            .implicit_unit_defs
            .windows(2)
            .any(|pair| pair[0] >= pair[1])
        || encoded
            .implicit_unit_clobbers
            .windows(2)
            .any(|pair| pair[0] >= pair[1])
    {
        return Err(());
    }
    for operand in &encoded.external_operand_reads {
        let row = constraint.operand(*operand).ok_or(())?;
        if !matches!(
            row.access,
            RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
        ) {
            return Err(());
        }
    }
    for operand in &encoded.external_operand_writes {
        let row = constraint.operand(*operand).ok_or(())?;
        if !matches!(
            row.access,
            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
        ) {
            return Err(());
        }
    }
    if !encoded
        .external_operand_writes
        .iter()
        .copied()
        .eq(constraint.operands.iter().filter_map(|operand| {
            matches!(
                operand.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            )
            .then_some(operand.operand)
        }))
    {
        return Err(());
    }
    let mut contracted_reads = constraint
        .operands
        .iter()
        .filter_map(|operand| {
            matches!(
                operand.access,
                RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
            )
            .then_some(operand.operand)
        })
        .collect::<Vec<u16>>();
    // Subset dispatch over the 600+ variant ISA `MachineSemanticKind` catalog for forms with contracted-read adjustments.
    match declaration.semantic {
        // Returns consume their ABI return registers at the call boundary
        // rather than as explicit instruction operand reads.
        MachineSemanticKind::ReturnScalar
        | MachineSemanticKind::ReturnAggregate
        | MachineSemanticKind::ReturnUnit => contracted_reads.clear(),
        // Subtracting a register from itself (`sub r, r`) zeros it without
        // depending on the incoming register value, so the aliased inputs are
        // omitted from `external_operand_reads`.
        MachineSemanticKind::ExactSubtractI64 | MachineSemanticKind::WrappingSubtractI64 => {
            if let MachineAlternativeApplicability::ResultAliasesOperands { left, right, .. } =
                applicability
            {
                contracted_reads.retain(|operand| *operand != left && *operand != right);
            }
        }
        MachineSemanticKind::Crash
        | MachineSemanticKind::PrivilegedCrash
        | MachineSemanticKind::PackedLoadI16x4ZeroExtend
        | MachineSemanticKind::PackedLoad128
        | MachineSemanticKind::PackedStore128
        | MachineSemanticKind::PackedStore128Streaming
        | MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4
        | MachineSemanticKind::PackedLoad64ZeroExtend
        | MachineSemanticKind::PackedStore64
        | MachineSemanticKind::PackedLoad32ZeroExtend
        | MachineSemanticKind::PackedStore32
        | MachineSemanticKind::PackedLoad32ZeroExtendIndexed
        | MachineSemanticKind::PackedLoad32ScaledIndexed
        | MachineSemanticKind::PackedStore32Indexed
        | MachineSemanticKind::PackedLoad64ZeroExtendIndexed
        | MachineSemanticKind::PackedLoad128Indexed
        | MachineSemanticKind::PackedStore128Indexed
        | MachineSemanticKind::PackedLoad256Indexed
        | MachineSemanticKind::PackedStore256Indexed
        | MachineSemanticKind::PackedStore64Indexed
        | MachineSemanticKind::PackedLoad128Pair
        | MachineSemanticKind::PackedStore128Pair
        | MachineSemanticKind::PackedMaterializeZero
        | MachineSemanticKind::PackedFromGpr64ZeroExtend
        | MachineSemanticKind::PackedBroadcastGpr
        | MachineSemanticKind::PackedToGpr64
        | MachineSemanticKind::PackedHighToGpr64
        | MachineSemanticKind::PackedLaneToGpr
        | MachineSemanticKind::PackedMovemaskU8x16Reg
        | MachineSemanticKind::PackedMovemaskU8x32Reg
        | MachineSemanticKind::PackedMovemaskU32x4Reg
        | MachineSemanticKind::PackedMovemaskU64x2Reg
        | MachineSemanticKind::Float64ToVector128
        | MachineSemanticKind::Vector128ToFloat64
        | MachineSemanticKind::MaterializeScalarFloatImmediate
        | MachineSemanticKind::PackedFromGpr64Pair
        | MachineSemanticKind::PackedAddI16x8Reg
        | MachineSemanticKind::PackedSubI16x8Reg
        | MachineSemanticKind::PackedShiftRightArithmeticI16x8Reg
        | MachineSemanticKind::PackedShuffleI16x8Reg
        | MachineSemanticKind::PackedWidenU8x8ToI16x8Reg
        | MachineSemanticKind::PackedWidenHighU8x16ToI16x8Reg
        | MachineSemanticKind::PackedNarrowI16x8ToU8x8SaturatingReg
        | MachineSemanticKind::PackedAddU8x16Reg
        | MachineSemanticKind::PackedMinI16x8Reg
        | MachineSemanticKind::PackedCmpGtI16x8Reg
        | MachineSemanticKind::PackedBitAndI16x8Reg
        | MachineSemanticKind::PackedBitAndNotI16x8Reg
        | MachineSemanticKind::PackedAbsI16x8Reg
        | MachineSemanticKind::PackedAbsI8x16Reg
        | MachineSemanticKind::PackedAbsI32x4Reg
        | MachineSemanticKind::PackedSqrtF32x4Reg
        | MachineSemanticKind::PackedSqrtF64x2Reg
        | MachineSemanticKind::PackedConvertI32x4ToF32x4Reg
        | MachineSemanticKind::PackedConvertF16x4ToF32x4Reg
        | MachineSemanticKind::PackedConvertF32x4ToF16x4Reg
        | MachineSemanticKind::PackedConvertF32x4ToI32x4SaturatingReg
        | MachineSemanticKind::PackedAlignRightBytesU8x16Reg
        | MachineSemanticKind::PackedShiftLeftI16x8Reg
        | MachineSemanticKind::PackedShiftRightLogicalI16x8Reg
        | MachineSemanticKind::PackedShiftLeftU64x2Reg
        | MachineSemanticKind::PackedShiftRightLogicalU64x2Reg
        | MachineSemanticKind::PackedShiftLeftBytesU8x16Reg
        | MachineSemanticKind::PackedShiftRightBytesU8x16Reg
        | MachineSemanticKind::PackedShuffleU32x4Reg
        | MachineSemanticKind::PackedAesEncryptRound
        | MachineSemanticKind::PackedAesEncryptLastRound
        | MachineSemanticKind::PackedAesDecryptRound
        | MachineSemanticKind::PackedAesDecryptLastRound
        | MachineSemanticKind::PackedSha256Message1
        | MachineSemanticKind::PackedSha256Message2
        | MachineSemanticKind::PackedIntegerBinary512
        | MachineSemanticKind::PackedIntegerUnary512
        | MachineSemanticKind::PackedInsertHigh256Of512Reg
        | MachineSemanticKind::PackedVexShiftLeftUniformI16x8Reg
        | MachineSemanticKind::PackedExtract256Of512Reg
        | MachineSemanticKind::PackedWidenU8x32ToI16x32Reg
        | MachineSemanticKind::PackedBroadcastGpr512
        | MachineSemanticKind::PackedAddF32x16
        | MachineSemanticKind::PackedMulF32x16
        | MachineSemanticKind::PackedUsdotAddU8I8x64ToI32x16
        | MachineSemanticKind::Vpternlogd128
        | MachineSemanticKind::Vpternlogd256
        | MachineSemanticKind::Vpternlogd512
        | MachineSemanticKind::PackedFmaF32x16
        | MachineSemanticKind::PackedSha256Rounds2
        | MachineSemanticKind::PackedDeinterleave3U8x16
        | MachineSemanticKind::PackedInterleave3U8x16
        | MachineSemanticKind::PackedDeinterleave4U8x16
        | MachineSemanticKind::PackedInterleave4U8x16
        | MachineSemanticKind::PackedInterleave4U8x8
        | MachineSemanticKind::PackedCmpEqU8x16
        | MachineSemanticKind::PackedMovemaskU8x16
        | MachineSemanticKind::PackedAddU32x4Reg
        | MachineSemanticKind::PackedUdotU8x16ToU32x4Reg
        | MachineSemanticKind::PackedBitXorU64x2Reg
        | MachineSemanticKind::PackedClmulStepU64x2Reg
        | MachineSemanticKind::PackedClmulProductU64x2Reg
        | MachineSemanticKind::PackedUnaryRoundReg
        | MachineSemanticKind::PackedBinaryRoundReg
        | MachineSemanticKind::PackedTernaryRoundReg
        | MachineSemanticKind::PackedClmulXorU64x2Reg
        | MachineSemanticKind::PackedAddF32x4Reg
        | MachineSemanticKind::ScalarFloatBinaryReg
        | MachineSemanticKind::ScalarFloatUnaryReg
        | MachineSemanticKind::ScalarFloatCompareReg
        | MachineSemanticKind::ScalarFloatCompareFlags
        | MachineSemanticKind::SelectI64
        | MachineSemanticKind::CopyFloat64
        | MachineSemanticKind::PackedSubF32x4Reg
        | MachineSemanticKind::PackedMulF32x4Reg
        | MachineSemanticKind::PackedFmaF32x4Reg
        | MachineSemanticKind::PackedFmaF64x2Reg
        | MachineSemanticKind::PackedTableLookup2U8x16Reg
        | MachineSemanticKind::PackedAbsDiffI16x8Reg
        | MachineSemanticKind::PackedDifferenceReg
        | MachineSemanticKind::PackedBitSelectI16x8Reg
        | MachineSemanticKind::PackedMulI16x8Reg
        | MachineSemanticKind::PackedTblU8x16Reg
        | MachineSemanticKind::PackedSanitizeTblIndicesU8x16Reg
        | MachineSemanticKind::PackedTblU8x16RawReg
        | MachineSemanticKind::PackedBitOrU8x16Reg
        | MachineSemanticKind::PackedMulI32x4Reg
        | MachineSemanticKind::PackedShiftRightArithmeticI32x4Reg
        | MachineSemanticKind::PackedWidenI16x4ToI32x4Reg
        | MachineSemanticKind::PackedNarrowI32x4ToI16x4SaturatingReg
        | MachineSemanticKind::PackedNarrowI32x4ToI16x4WrappingReg
        | MachineSemanticKind::PackedSubI32x4Reg
        | MachineSemanticKind::PackedPackI32x4PairToI16x8SaturatingReg
        | MachineSemanticKind::PackedNarrowPairI16x8ToU8x16SaturatingReg
        | MachineSemanticKind::PackedWidenDupU8x4ToI16x8Reg
        | MachineSemanticKind::PackedRoundingShiftRightArithmeticI32x4Reg
        | MachineSemanticKind::PackedWidenLowI16x8ToI32x4Reg
        | MachineSemanticKind::PackedWidenHighI16x8ToI32x4Reg
        | MachineSemanticKind::PackedCmpEqU8x16Reg
        | MachineSemanticKind::PackedCmpGtI8x16Reg
        | MachineSemanticKind::PackedBitAndU8x16Reg
        | MachineSemanticKind::PackedShiftLeftU32x4Reg
        | MachineSemanticKind::PackedShiftRightLogicalU32x4Reg
        | MachineSemanticKind::PackedBitAndU32x4Reg
        | MachineSemanticKind::PackedBitAndNotU32x4Reg
        | MachineSemanticKind::PackedBitXorU32x4Reg
        | MachineSemanticKind::PackedBitOrU32x4Reg
        | MachineSemanticKind::PackedSubU8x16Reg
        | MachineSemanticKind::PackedMinU8x16Reg
        | MachineSemanticKind::PackedMaxU8x16Reg
        | MachineSemanticKind::PackedCmpEqU32x4Reg
        | MachineSemanticKind::PackedCmpGtI32x4Reg
        | MachineSemanticKind::PackedDivF32x4Reg
        | MachineSemanticKind::PackedAddF64x2Reg
        | MachineSemanticKind::PackedSubF64x2Reg
        | MachineSemanticKind::PackedMulF64x2Reg
        | MachineSemanticKind::PackedDivF64x2Reg
        | MachineSemanticKind::PackedMinF32x4Reg
        | MachineSemanticKind::PackedMaxF32x4Reg
        | MachineSemanticKind::PackedMinF64x2Reg
        | MachineSemanticKind::PackedMaxF64x2Reg
        | MachineSemanticKind::PackedNegF32x4Reg
        | MachineSemanticKind::PackedBitSelectF32x4Reg
        | MachineSemanticKind::PackedCmpEqF32x4Reg
        | MachineSemanticKind::PackedCmpLtF32x4Reg
        | MachineSemanticKind::PackedCmpLeF32x4Reg
        | MachineSemanticKind::PackedCmpEqF64x2Reg
        | MachineSemanticKind::PackedCmpLtF64x2Reg
        | MachineSemanticKind::PackedCmpLeF64x2Reg
        | MachineSemanticKind::PackedMulHighI16x8Reg
        | MachineSemanticKind::PackedMulHighRoundScaleI16x8Reg
        | MachineSemanticKind::PackedMulHighRoundScaleI16x8RawReg
        | MachineSemanticKind::PackedAddU64x2Reg
        | MachineSemanticKind::PackedSubU64x2Reg
        | MachineSemanticKind::PackedMaxI16x8Reg
        | MachineSemanticKind::PackedCmpEqI16x8Reg
        | MachineSemanticKind::PackedSaturatingAddU8x16Reg
        | MachineSemanticKind::PackedSaturatingSubU8x16Reg
        | MachineSemanticKind::PackedSaturatingAddI8x16Reg
        | MachineSemanticKind::PackedSaturatingSubI8x16Reg
        | MachineSemanticKind::PackedSaturatingAddI16x8Reg
        | MachineSemanticKind::PackedSaturatingSubI16x8Reg
        | MachineSemanticKind::PackedSaturatingAddU16x8Reg
        | MachineSemanticKind::PackedSaturatingSubU16x8Reg
        | MachineSemanticKind::PackedMinI8x16Reg
        | MachineSemanticKind::PackedMaxI8x16Reg
        | MachineSemanticKind::PackedMinU16x8Reg
        | MachineSemanticKind::PackedMaxU16x8Reg
        | MachineSemanticKind::PackedMinI32x4Reg
        | MachineSemanticKind::PackedMaxI32x4Reg
        | MachineSemanticKind::PackedMinU32x4Reg
        | MachineSemanticKind::PackedMaxU32x4Reg
        | MachineSemanticKind::PackedAvgU8x16Reg
        | MachineSemanticKind::PackedAvgU16x8Reg
        | MachineSemanticKind::PackedMulHighU16x8Reg
        | MachineSemanticKind::PackedMulAddWordsToI32x4Reg
        | MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x8Reg
        | MachineSemanticKind::PackedCmpEqU64x2Reg
        | MachineSemanticKind::PackedCmpGtI64x2Reg
        | MachineSemanticKind::PackedMulAddI32x4Reg
        | MachineSemanticKind::PackedMulSubI32x4Reg
        | MachineSemanticKind::PackedMulAddI16x8Reg
        | MachineSemanticKind::PackedMulSubI16x8Reg
        | MachineSemanticKind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg
        | MachineSemanticKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg
        | MachineSemanticKind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg
        | MachineSemanticKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg
        | MachineSemanticKind::PackedCopy128Reg
        | MachineSemanticKind::VZeroUpper
        | MachineSemanticKind::PackedLoad512
        | MachineSemanticKind::PackedLoad256
        | MachineSemanticKind::PackedStore512
        | MachineSemanticKind::PackedStore256
        | MachineSemanticKind::PackedCopy512Reg
        | MachineSemanticKind::PackedCopy256Reg
        | MachineSemanticKind::PackedMaterializeZero256
        | MachineSemanticKind::PackedMaterializeZero512
        | MachineSemanticKind::PackedBroadcastGpr256
        | MachineSemanticKind::PackedSplatF32x8Reg
        | MachineSemanticKind::PackedAddF32x8Reg
        | MachineSemanticKind::PackedSubF32x8Reg
        | MachineSemanticKind::PackedMulF32x8Reg
        | MachineSemanticKind::PackedFmaF32x8Reg
        | MachineSemanticKind::PackedSdotAddI8x32ToI32x8Reg
        | MachineSemanticKind::PackedUsdotAddU8I8x32ToI32x8Reg
        | MachineSemanticKind::PackedAvxVnniDotAddU8I8x32Reg
        | MachineSemanticKind::PackedConvertF16x8ToF32x8Reg
        | MachineSemanticKind::PackedConvertF32x8ToF16x8Reg
        | MachineSemanticKind::PackedHsumF32x8ToF32Reg
        | MachineSemanticKind::PackedAddI16x16Reg
        | MachineSemanticKind::PackedSubI16x16Reg
        | MachineSemanticKind::PackedMaddI16x16ToI32x8Reg
        | MachineSemanticKind::PackedAddI32x8Reg
        | MachineSemanticKind::PackedSubI32x8Reg
        | MachineSemanticKind::PackedMulI32x8Reg
        | MachineSemanticKind::PackedPackI32x8ToI16x16Reg
        | MachineSemanticKind::PackedNarrowI16x16ToU8x32Reg
        | MachineSemanticKind::PackedSraI16x16Reg
        | MachineSemanticKind::PackedSraI32x8Reg
        | MachineSemanticKind::PackedSllI32x8Reg
        | MachineSemanticKind::PackedMinI32x8Reg
        | MachineSemanticKind::PackedMaxI32x8Reg
        | MachineSemanticKind::PackedSrlI32x8Reg
        | MachineSemanticKind::PackedPermuteVarI32x8Reg
        | MachineSemanticKind::PackedMinI16x16Reg
        | MachineSemanticKind::PackedMaxI16x16Reg
        | MachineSemanticKind::PackedSllI16x16Reg
        | MachineSemanticKind::PackedSrlI16x16Reg
        | MachineSemanticKind::PackedMinF32x8Reg
        | MachineSemanticKind::PackedMaxF32x8Reg
        | MachineSemanticKind::PackedConvertF32x8ToI32x8SaturatingReg
        | MachineSemanticKind::PackedConvertI32x8ToF32x8Reg
        | MachineSemanticKind::PackedCmpGtI16x16Reg
        | MachineSemanticKind::PackedCmpF32x8Reg
        | MachineSemanticKind::PackedAndNotU8x32Reg
        | MachineSemanticKind::PackedAbsDiffI16x16Reg
        | MachineSemanticKind::PackedWidenU8x16ToI16x16Reg
        | MachineSemanticKind::PackedWidenI16x8ToI32x8Reg
        | MachineSemanticKind::PackedAddU8x32Reg
        | MachineSemanticKind::PackedSubU8x32Reg
        | MachineSemanticKind::PackedSaturatingAddU8x32Reg
        | MachineSemanticKind::PackedSaturatingSubU8x32Reg
        | MachineSemanticKind::PackedSaturatingAddI16x16Reg
        | MachineSemanticKind::PackedSaturatingSubI16x16Reg
        | MachineSemanticKind::PackedXorU8x32Reg
        | MachineSemanticKind::PackedAndU8x32Reg
        | MachineSemanticKind::PackedOrU8x32Reg
        | MachineSemanticKind::PackedSaturatingAddI8x32Reg
        | MachineSemanticKind::PackedSaturatingAddU16x16Reg
        | MachineSemanticKind::PackedSaturatingSubU16x16Reg
        | MachineSemanticKind::PackedCmpEqI16x16Reg
        | MachineSemanticKind::PackedAddI64x4Reg
        | MachineSemanticKind::PackedSubI64x4Reg
        | MachineSemanticKind::PackedCmpEqI64x4Reg
        | MachineSemanticKind::PackedCmpGtI64x4Reg
        | MachineSemanticKind::PackedSaturatingSubI8x32Reg
        | MachineSemanticKind::PackedMinI8x32Reg
        | MachineSemanticKind::PackedMaxI8x32Reg
        | MachineSemanticKind::PackedCmpGtI8x32Reg
        | MachineSemanticKind::PackedMinU8x32Reg
        | MachineSemanticKind::PackedShuffleBytesU8x32Reg
        | MachineSemanticKind::PackedMaxU8x32Reg
        | MachineSemanticKind::PackedEqualU8x32Reg
        | MachineSemanticKind::PackedUnpackLowWordsI16x16Reg
        | MachineSemanticKind::PackedUnpackHighWordsI16x16Reg
        | MachineSemanticKind::PackedPackInLanesI32x8ToI16x16Reg
        | MachineSemanticKind::PackedUnpackLowDoublewordsI16x16Reg
        | MachineSemanticKind::PackedUnpackHighDoublewordsI16x16Reg
        | MachineSemanticKind::PackedUnpackLowQuadwordsI16x16Reg
        | MachineSemanticKind::PackedUnpackHighQuadwordsI16x16Reg
        | MachineSemanticKind::PackedNarrowPairInLanesI16x16ToU8x32Reg
        | MachineSemanticKind::PackedBroadcastLoad64To256
        | MachineSemanticKind::PackedBroadcastLoad128To256
        | MachineSemanticKind::PackedExtractLow128Of256Reg
        | MachineSemanticKind::PackedExtractHigh128Of256Reg
        | MachineSemanticKind::PackedBlendHalvesI256Reg
        | MachineSemanticKind::PackedInsertHigh128Of256Reg
        | MachineSemanticKind::PackedWidenLowInLanesU8x32Reg
        | MachineSemanticKind::PackedWidenHighInLanesU8x32Reg
        | MachineSemanticKind::PackedMulI16x16Reg
        | MachineSemanticKind::PackedMulHighI16x16Reg
        | MachineSemanticKind::PackedMulHighRoundScaleI16x16Reg
        | MachineSemanticKind::PackedMulHighRoundScaleI16x16RawReg
        | MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x16Reg
        | MachineSemanticKind::PackedAlignRightBytesU8x32Reg
        | MachineSemanticKind::PackedPermute2x128I16x16Reg
        | MachineSemanticKind::PackedWidenU8x8ToI32x8Reg
        | MachineSemanticKind::PackedUnpackLowBytesU8x32Reg
        | MachineSemanticKind::PackedUnpackHighBytesU8x32Reg
        | MachineSemanticKind::PackedUnpackLowBytesU8x16Reg
        | MachineSemanticKind::PackedUnpackHighBytesU8x16Reg
        | MachineSemanticKind::PackedConcatU8x8Reg
        | MachineSemanticKind::PackedWidenAddU8x8ToI16x8Reg
        | MachineSemanticKind::PackedWidenAddHighU8x16ToI16x8Reg
        | MachineSemanticKind::PackedWidenMulU8x8ToU16x8Reg
        | MachineSemanticKind::PackedWidenMulHighU8x16ToU16x8Reg
        | MachineSemanticKind::PackedWidenMulAddU8x8ToU16x8Reg
        | MachineSemanticKind::PackedWidenMulAddHighU8x16ToU16x8Reg
        | MachineSemanticKind::PackedWidenMulI16x4ToI32x4Reg
        | MachineSemanticKind::PackedWidenMulHighI16x8ToI32x4Reg
        | MachineSemanticKind::PackedWidenMulAddI16x4ToI32x4Reg
        | MachineSemanticKind::PackedWidenMulAddHighI16x8ToI32x4Reg
        | MachineSemanticKind::PackedWidenMulI32x2ToI64x2Reg
        | MachineSemanticKind::PackedWidenMulHighI32x4ToI64x2Reg
        | MachineSemanticKind::PackedWidenMulU32x2ToU64x2Reg
        | MachineSemanticKind::PackedWidenMulHighU32x4ToU64x2Reg
        | MachineSemanticKind::PackedWidenMulAddI32x2ToI64x2Reg
        | MachineSemanticKind::PackedWidenMulAddHighI32x4ToI64x2Reg
        | MachineSemanticKind::PackedWidenMulAddU32x2ToU64x2Reg
        | MachineSemanticKind::PackedWidenMulAddHighU32x4ToU64x2Reg
        | MachineSemanticKind::PackedUdotAddU8x16ToU32x4Reg
        | MachineSemanticKind::PackedSdotAddI8x16ToI32x4Reg
        | MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4Reg
        | MachineSemanticKind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg
        | MachineSemanticKind::PackedCmpGeU16x8Reg
        | MachineSemanticKind::PackedCmpGtU16x8Reg
        | MachineSemanticKind::PackedSubHalvingU16x8Reg
        | MachineSemanticKind::PackedShiftLanesI16x8Reg
        | MachineSemanticKind::PackedShiftLeftUniformI16x8Reg
        | MachineSemanticKind::PackedSseBinary128Reg
        | MachineSemanticKind::PackedSseUnary128Reg
        | MachineSemanticKind::PackedSseMaterializeZero
        | MachineSemanticKind::PackedSadU8x32Reg
        | MachineSemanticKind::PackedAbsI8x32Reg
        | MachineSemanticKind::PackedAbsI16x16Reg
        | MachineSemanticKind::PackedAbsI32x8Reg
        | MachineSemanticKind::PackedMinU16x16Reg
        | MachineSemanticKind::PackedMaxU16x16Reg
        | MachineSemanticKind::PackedMinU32x8Reg
        | MachineSemanticKind::PackedMaxU32x8Reg
        | MachineSemanticKind::PackedShiftLanesU16x8Reg
        | MachineSemanticKind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg
        | MachineSemanticKind::PackedAbsF32x4Reg
        | MachineSemanticKind::PackedAbsF64x2Reg
        | MachineSemanticKind::PackedNegF64x2Reg
        | MachineSemanticKind::PackedReduceIntReg
        | MachineSemanticKind::PackedReduceFloatReg
        | MachineSemanticKind::PackedShuffleGeneralI16x8Reg
        | MachineSemanticKind::PackedDeinterleave3U8x16MemToRegs
        | MachineSemanticKind::PackedInterleave3U8x16RegsToMem
        | MachineSemanticKind::PackedDeinterleave4U8x16MemToRegs
        | MachineSemanticKind::PackedInterleave4U8x16RegsToMem
        | MachineSemanticKind::PackedInterleave4U8x8RegsToMem
        | MachineSemanticKind::CopyBytes
        | MachineSemanticKind::VectorCopyBytes
        | MachineSemanticKind::StreamingCopy
        | MachineSemanticKind::Bmi1AndnI64
        | MachineSemanticKind::Bmi1BlsrI64
        | MachineSemanticKind::Bmi2BzhiU64
        | MachineSemanticKind::BitwiseAndI64
        | MachineSemanticKind::BitwiseXorI64
        | MachineSemanticKind::CallAggregate
        | MachineSemanticKind::HostedExitProcessI32
        | MachineSemanticKind::LoadPacked3
        | MachineSemanticKind::LoadPacked5
        | MachineSemanticKind::LoadPacked6
        | MachineSemanticKind::LoadPacked7
        | MachineSemanticKind::StorePacked
        | MachineSemanticKind::Load8
        | MachineSemanticKind::Load16
        | MachineSemanticKind::Load32
        | MachineSemanticKind::Float32ToBits
        | MachineSemanticKind::Float64ToBits
        | MachineSemanticKind::BitsToFloat32
        | MachineSemanticKind::BitsToFloat64
        | MachineSemanticKind::Load8Indexed
        | MachineSemanticKind::Load16Indexed
        | MachineSemanticKind::Load32Indexed
        | MachineSemanticKind::Load64Indexed
        | MachineSemanticKind::LoadIndexed8
        | MachineSemanticKind::LoadIndexed16
        | MachineSemanticKind::LoadIndexed32
        | MachineSemanticKind::LoadIndexed64
        | MachineSemanticKind::StoreIndexed
        | MachineSemanticKind::CompareMemI64
        | MachineSemanticKind::CompareMemByteImmediate
        | MachineSemanticKind::CompareMemI64Immediate
        | MachineSemanticKind::AddMemI64
        | MachineSemanticKind::CompareI64Zero
        | MachineSemanticKind::MaterializeI64
        | MachineSemanticKind::CopyI64
        | MachineSemanticKind::ExactAddI64
        | MachineSemanticKind::ExactAddI64Immediate
        | MachineSemanticKind::ExactDivideU64
        | MachineSemanticKind::MultiplyHighU64
        | MachineSemanticKind::MultiplyHighI64
        | MachineSemanticKind::ExactMultiplyI64Immediate
        | MachineSemanticKind::WrappingMultiplyI64Immediate
        | MachineSemanticKind::ExactSubtractI64Immediate
        | MachineSemanticKind::WrappingSubtractI64Immediate
        | MachineSemanticKind::ShiftLeftI64Immediate
        | MachineSemanticKind::ShiftRightU64Immediate
        | MachineSemanticKind::ShiftRightI64Immediate
        | MachineSemanticKind::RotateRightI64Immediate
        | MachineSemanticKind::RotateRightI32Immediate
        | MachineSemanticKind::BitwiseAndI64Mask
        | MachineSemanticKind::ExtractBitsU64
        | MachineSemanticKind::WrappingAddI64Immediate
        | MachineSemanticKind::BitwiseAndI64Immediate
        | MachineSemanticKind::BitwiseOrI64Immediate
        | MachineSemanticKind::BitwiseXorI64Immediate
        | MachineSemanticKind::ConditionalBranchNonZero
        | MachineSemanticKind::ConditionalBranchZero
        | MachineSemanticKind::BranchIfNonZeroI64
        | MachineSemanticKind::BranchIfZeroI64
        | MachineSemanticKind::CompareI64
        | MachineSemanticKind::CompareShiftedI64
        | MachineSemanticKind::CompareShiftedI32
        | MachineSemanticKind::TestShiftedI64
        | MachineSemanticKind::TestShiftedI32
        | MachineSemanticKind::CompareI64Immediate
        | MachineSemanticKind::ConditionalCompareI64
        | MachineSemanticKind::ConditionalCompareI64Immediate
        | MachineSemanticKind::ConditionalBranchU64LessThan
        | MachineSemanticKind::ConditionalBranchI64LessThan
        | MachineSemanticKind::ConditionalBranchU64GreaterOrEqual
        | MachineSemanticKind::ConditionalBranchI64GreaterOrEqual
        | MachineSemanticKind::ConditionalBranchU64LessOrEqual
        | MachineSemanticKind::ConditionalBranchU64GreaterThan
        | MachineSemanticKind::CallScalar
        | MachineSemanticKind::Jump
        | MachineSemanticKind::ZeroExtendU8
        | MachineSemanticKind::ZeroExtendU32
        | MachineSemanticKind::ZeroExtendU16
        | MachineSemanticKind::ExtendIntegerWord
        | MachineSemanticKind::SignExtendI8
        | MachineSemanticKind::SignExtendI16
        | MachineSemanticKind::SignExtendI32
        | MachineSemanticKind::Load64
        | MachineSemanticKind::Load64Pair
        | MachineSemanticKind::Store64Pair
        | MachineSemanticKind::Store64
        | MachineSemanticKind::Load8Frame
        | MachineSemanticKind::Load16Frame
        | MachineSemanticKind::Load32Frame
        | MachineSemanticKind::Load64Frame
        | MachineSemanticKind::Store8Frame
        | MachineSemanticKind::Store16Frame
        | MachineSemanticKind::Store32Frame
        | MachineSemanticKind::PackedLoad256Frame
        | MachineSemanticKind::PackedLoad512Frame
        | MachineSemanticKind::PackedLoad128Frame
        | MachineSemanticKind::PackedStore256Frame
        | MachineSemanticKind::PackedStore512Frame
        | MachineSemanticKind::PackedStore128Frame
        | MachineSemanticKind::PackedLoad128FramePair
        | MachineSemanticKind::PackedStore128FramePair
        | MachineSemanticKind::LoadFloat64Frame
        | MachineSemanticKind::StoreFloat64Frame
        | MachineSemanticKind::FrameAddress
        | MachineSemanticKind::CallUnit
        | MachineSemanticKind::ByteViewAddress
        | MachineSemanticKind::AddShiftedLeftI64
        | MachineSemanticKind::MultiplyAddI64
        | MachineSemanticKind::ShiftedAluI64
        | MachineSemanticKind::ShiftedAluI32
        | MachineSemanticKind::HostedWriteByteI32
        | MachineSemanticKind::Store
        | MachineSemanticKind::AddressOffset
        | MachineSemanticKind::MaterializeBooleanEqual
        | MachineSemanticKind::MaterializeBooleanNotEqual
        | MachineSemanticKind::MaterializeBooleanU64LessThan
        | MachineSemanticKind::MaterializeBooleanI64LessThan
        | MachineSemanticKind::MaterializeBooleanU64LessOrEqual
        | MachineSemanticKind::MaterializeBooleanI64LessOrEqual
        | MachineSemanticKind::WrappingRemainderI64
        | MachineSemanticKind::WrappingAddI64
        | MachineSemanticKind::SaturatingAdd(_)
        | MachineSemanticKind::SaturatingSubtract(_)
        | MachineSemanticKind::SaturatingDivide(_)
        | MachineSemanticKind::SaturatingRemainder(_)
        | MachineSemanticKind::NormalizedForeignCall
        | MachineSemanticKind::ExactMultiplyI64
        | MachineSemanticKind::ExactRemainderU64
        | MachineSemanticKind::WrappingMultiplyI64
        | MachineSemanticKind::WrappingDivideI64
        | MachineSemanticKind::BitwiseOrI64
        | MachineSemanticKind::BitwiseNotI64
        | MachineSemanticKind::LzcntU64
        | MachineSemanticKind::LzcntU32
        | MachineSemanticKind::LeadingZerosNonZeroU64
        | MachineSemanticKind::LeadingZerosNonZeroU32
        | MachineSemanticKind::TrailingZerosNonZeroU64
        | MachineSemanticKind::TrailingZerosNonZeroU32
        | MachineSemanticKind::Bmi1TrailingZerosU64
        | MachineSemanticKind::Bmi1TrailingZerosU32
        | MachineSemanticKind::CountOnesU64
        | MachineSemanticKind::CountOnesU32
        | MachineSemanticKind::Sse42CountOnesU64
        | MachineSemanticKind::Sse42CountOnesU32
        | MachineSemanticKind::TrailingZerosU64
        | MachineSemanticKind::TrailingZerosU32
        | MachineSemanticKind::LeadingZerosU64
        | MachineSemanticKind::LeadingZerosU32
        | MachineSemanticKind::SwapBytesU64
        | MachineSemanticKind::SwapBytesU32
        | MachineSemanticKind::SaveFloatingControl
        | MachineSemanticKind::RestoreFloatingControl
        | MachineSemanticKind::WrappingShiftLeftI64
        | MachineSemanticKind::WrappingShiftRightI64
        | MachineSemanticKind::WrappingShiftRightU64
        | MachineSemanticKind::Bmi2WrappingShiftI64
        | MachineSemanticKind::Bmi2ExactShiftI64
        | MachineSemanticKind::ExactShiftLeftI64
        | MachineSemanticKind::ExactShiftRightI64
        | MachineSemanticKind::ExactShiftRightU64
        | MachineSemanticKind::ExactDivideI64
        | MachineSemanticKind::ExactRemainderI64
        | MachineSemanticKind::SaturatingMultiply(_)
        | MachineSemanticKind::ImageAddress
        | MachineSemanticKind::ScanByteSequence
        | MachineSemanticKind::LoadEncodedScalar
        | MachineSemanticKind::StoreEncodedScalar
        | MachineSemanticKind::CompareByteSequences
        | MachineSemanticKind::ZeroBytes
        | MachineSemanticKind::VectorZeroBytes
        | MachineSemanticKind::PortWrite
        | MachineSemanticKind::SystemRegisterRead
        | MachineSemanticKind::SystemRegisterWrite
        | MachineSemanticKind::PortRegisterRead
        | MachineSemanticKind::PortRegisterWrite
        | MachineSemanticKind::ModelSpecificRead
        | MachineSemanticKind::ModelSpecificWrite
        | MachineSemanticKind::ProcessorHalt
        | MachineSemanticKind::SwapGsBase
        | MachineSemanticKind::CpuFeatureProbe
        | MachineSemanticKind::TimeStampCounterRead
        | MachineSemanticKind::SoftwareInterrupt
        | MachineSemanticKind::InterruptControl
        | MachineSemanticKind::MemoryFence
        | MachineSemanticKind::CpuPause
        | MachineSemanticKind::CpuNop
        | MachineSemanticKind::PrefetchRead
        | MachineSemanticKind::ControlRegisterRead
        | MachineSemanticKind::ControlRegisterWrite
        | MachineSemanticKind::GlobalDescriptorTableLoad
        | MachineSemanticKind::GlobalDescriptorTableStore
        | MachineSemanticKind::FxStateSave
        | MachineSemanticKind::FxStateRestore
        | MachineSemanticKind::PrivilegeInterruptReturn
        | MachineSemanticKind::PrivilegeInterruptReturnFullContext
        | MachineSemanticKind::PrivilegeSystemReturn
        | MachineSemanticKind::PrivilegeSystemReturnFullContext
        | MachineSemanticKind::AtomicFence
        | MachineSemanticKind::InvokeNoNormal
        | MachineSemanticKind::TailCall
        | MachineSemanticKind::TaskRegisterActivate
        | MachineSemanticKind::TaskRegisterRead
        | MachineSemanticKind::InstalledInterruptCpuCheck
        | MachineSemanticKind::InstalledInterruptTaskCommit
        | MachineSemanticKind::InstalledInterruptTablePublication
        | MachineSemanticKind::CodeSegmentReload
        | MachineSemanticKind::DataSegmentReload
        | MachineSemanticKind::SegmentSelectorRead
        | MachineSemanticKind::TrappingInteger(_)
        | MachineSemanticKind::AtomicAccess(_)
        | MachineSemanticKind::NearestIeeeFloatArithmetic(_)
        | MachineSemanticKind::FloatResultPolicy(_)
        | MachineSemanticKind::AccessorScalarAccess(_) => {}
    }
    if encoded.external_operand_reads != contracted_reads {
        return Err(());
    }
    let clobbers_match = match applicability {
        MachineAlternativeApplicability::OptimizationSelected { .. } => constraint
            .clobbers
            .iter()
            .all(|unit| encoded.implicit_unit_clobbers.contains(unit)),
        MachineAlternativeApplicability::Always
        | MachineAlternativeApplicability::ResultAliasesOperand { .. }
        | MachineAlternativeApplicability::ResultAliasesOperandAndDistinctFromOperand { .. }
        | MachineAlternativeApplicability::ResultAliasesOperands { .. }
        | MachineAlternativeApplicability::ResultDistinctFromOperands { .. }
        | MachineAlternativeApplicability::AtLeastOneOperandDoesNotAliasView { .. } => {
            encoded.implicit_unit_clobbers == constraint.clobbers
        }
    };
    if encoded.implicit_unit_defs != constraint.implicit_defs || !clobbers_match {
        return Err(());
    }
    let implicit_uses_match = match encoded.control {
        MachineEncodedControlEffect::ReturnIndirectRegisterV1 { .. } => {
            encoded.implicit_unit_uses == constraint.implicit_uses
                || (!encoded.implicit_unit_uses.is_empty()
                    && encoded
                        .implicit_unit_uses
                        .iter()
                        .all(|unit| constraint.implicit_uses.contains(unit)))
        }
        MachineEncodedControlEffect::CrashV1
        | MachineEncodedControlEffect::FallThroughOrTrapV1
        | MachineEncodedControlEffect::FallThroughOrStopV1
        | MachineEncodedControlEffect::PrivilegedStopV1
        | MachineEncodedControlEffect::HostedExitOrTrapV1
        | MachineEncodedControlEffect::HostedWriteReturnOrTrapV1
        | MachineEncodedControlEffect::AtomicRetryUntilCommitV1
        | MachineEncodedControlEffect::FallThroughV1
        | MachineEncodedControlEffect::DirectRelativeCallV1
        | MachineEncodedControlEffect::DirectRelativeTailCallV1
        | MachineEncodedControlEffect::IndirectTableCallOrTrapV1
        | MachineEncodedControlEffect::IndirectExternalCallV1
        | MachineEncodedControlEffect::SupervisorCallV1
        | MachineEncodedControlEffect::ConditionalRelativeBranchV1
        | MachineEncodedControlEffect::UnconditionalRelativeBranchV1
        | MachineEncodedControlEffect::ReturnFromActivationStackV1 => {
            encoded.implicit_unit_uses == constraint.implicit_uses
        }
    };
    if !implicit_uses_match {
        return Err(());
    }
    // These operations still read and write memory in a single instruction.
    // Their scratch registers are clobbers, never implicit inputs or results.
    if matches!(
        declaration.semantic,
        packed_binary!()
            | MachineSemanticKind::PackedSha256Rounds2
            | packed_unary_16_to_16!()
            | MachineSemanticKind::PackedLoadI16x4ZeroExtend
            | MachineSemanticKind::PackedMovemaskU8x16
    ) {
        let encoded_matches = matches!(
            (declaration.semantic, declaration.memory, encoded.memory),
            (
                packed_binary!(),
                crate::MachineMemoryEffect::PackedBinary16BytesV1,
                MachineEncodedMemoryEffect::PackedBinary16BytesV1 { .. },
            ) | (
                MachineSemanticKind::PackedSha256Rounds2,
                crate::MachineMemoryEffect::PackedTernary16BytesV1,
                MachineEncodedMemoryEffect::PackedTernary16BytesV1 { .. },
            ) | (
                packed_unary_16_to_16!(),
                crate::MachineMemoryEffect::PackedUnary16To16BytesV1,
                MachineEncodedMemoryEffect::PackedUnary16To16BytesV1 { .. },
            ) | (
                MachineSemanticKind::PackedLoadI16x4ZeroExtend,
                crate::MachineMemoryEffect::PackedUnary8To16BytesV1,
                MachineEncodedMemoryEffect::PackedUnary8To16BytesV1 { .. },
            ) | (
                MachineSemanticKind::PackedMovemaskU8x16,
                crate::MachineMemoryEffect::PackedUnary16To4BytesV1,
                MachineEncodedMemoryEffect::PackedUnary16To4BytesV1 { .. },
            )
        );
        if !encoded_matches
            || declaration.call != crate::MachineCallEffect::NoneV1
            || !constraint.implicit_uses.is_empty()
            || !constraint.implicit_defs.is_empty()
            || constraint.clobbers.is_empty()
        {
            return Err(());
        }
    }
    // Subset dispatch over the 600+ variant ISA `MachineSemanticKind` catalog for packed vector load/store forms.
    let expected_vec_mem = match declaration.semantic {
        MachineSemanticKind::PackedLoad512 => Some((
            crate::MachineMemoryEffect::PackedVectorLoadBytesV1,
            true,
            64_u16,
            true,
        )),
        MachineSemanticKind::PackedLoad256
        | MachineSemanticKind::PackedLoad256Indexed
        | MachineSemanticKind::PackedLoad128Pair => Some((
            crate::MachineMemoryEffect::PackedVectorLoadBytesV1,
            true,
            32_u16,
            true,
        )),
        MachineSemanticKind::PackedLoad128
        | MachineSemanticKind::PackedLoad128Indexed
        | MachineSemanticKind::PackedBroadcastLoad128To256 => Some((
            crate::MachineMemoryEffect::PackedVectorLoadBytesV1,
            true,
            16_u16,
            true,
        )),
        MachineSemanticKind::PackedLoad64ZeroExtend
        | MachineSemanticKind::PackedLoad64ZeroExtendIndexed
        | MachineSemanticKind::PackedBroadcastLoad64To256 => Some((
            crate::MachineMemoryEffect::PackedVectorLoadBytesV1,
            true,
            8,
            true,
        )),
        MachineSemanticKind::PackedLoad32ZeroExtend
        | MachineSemanticKind::PackedLoad32ZeroExtendIndexed
        | MachineSemanticKind::PackedLoad32ScaledIndexed => Some((
            crate::MachineMemoryEffect::PackedVectorLoadBytesV1,
            true,
            4,
            true,
        )),
        MachineSemanticKind::PackedStore512 => Some((
            crate::MachineMemoryEffect::PackedVectorStoreBytesV1,
            false,
            64,
            true,
        )),
        MachineSemanticKind::PackedStore256
        | MachineSemanticKind::PackedStore256Indexed
        | MachineSemanticKind::PackedStore128Pair => Some((
            crate::MachineMemoryEffect::PackedVectorStoreBytesV1,
            false,
            32,
            true,
        )),
        MachineSemanticKind::PackedStore128 | MachineSemanticKind::PackedStore128Indexed => Some((
            crate::MachineMemoryEffect::PackedVectorStoreBytesV1,
            false,
            16,
            true,
        )),
        MachineSemanticKind::PackedStore128Streaming => Some((
            crate::MachineMemoryEffect::PackedVectorStoreBytesV1,
            false,
            16,
            false,
        )),
        MachineSemanticKind::PackedStore64 | MachineSemanticKind::PackedStore64Indexed => Some((
            crate::MachineMemoryEffect::PackedVectorStoreBytesV1,
            false,
            8,
            true,
        )),
        MachineSemanticKind::PackedStore32 | MachineSemanticKind::PackedStore32Indexed => Some((
            crate::MachineMemoryEffect::PackedVectorStoreBytesV1,
            false,
            4,
            true,
        )),
        MachineSemanticKind::PackedDeinterleave3U8x16MemToRegs => Some((
            crate::MachineMemoryEffect::PackedVectorLoadBytesV1,
            true,
            48,
            false,
        )),
        MachineSemanticKind::PackedDeinterleave4U8x16MemToRegs => Some((
            crate::MachineMemoryEffect::PackedVectorLoadBytesV1,
            true,
            64,
            false,
        )),
        MachineSemanticKind::PackedInterleave3U8x16RegsToMem => Some((
            crate::MachineMemoryEffect::PackedVectorStoreBytesV1,
            false,
            48,
            false,
        )),
        MachineSemanticKind::PackedInterleave4U8x16RegsToMem => Some((
            crate::MachineMemoryEffect::PackedVectorStoreBytesV1,
            false,
            64,
            false,
        )),
        MachineSemanticKind::PackedInterleave4U8x8RegsToMem => Some((
            crate::MachineMemoryEffect::PackedVectorStoreBytesV1,
            false,
            32,
            false,
        )),
        MachineSemanticKind::Crash
        | MachineSemanticKind::PrivilegedCrash
        | MachineSemanticKind::PackedLoadI16x4ZeroExtend
        | MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4
        | MachineSemanticKind::PackedMaterializeZero
        | MachineSemanticKind::PackedFromGpr64ZeroExtend
        | MachineSemanticKind::PackedBroadcastGpr
        | MachineSemanticKind::PackedToGpr64
        | MachineSemanticKind::PackedHighToGpr64
        | MachineSemanticKind::PackedLaneToGpr
        | MachineSemanticKind::PackedMovemaskU8x16Reg
        | MachineSemanticKind::PackedMovemaskU8x32Reg
        | MachineSemanticKind::PackedMovemaskU32x4Reg
        | MachineSemanticKind::PackedMovemaskU64x2Reg
        | MachineSemanticKind::Float64ToVector128
        | MachineSemanticKind::Vector128ToFloat64
        | MachineSemanticKind::MaterializeScalarFloatImmediate
        | MachineSemanticKind::PackedFromGpr64Pair
        | MachineSemanticKind::PackedAddI16x8Reg
        | MachineSemanticKind::PackedSubI16x8Reg
        | MachineSemanticKind::PackedShiftRightArithmeticI16x8Reg
        | MachineSemanticKind::PackedShuffleI16x8Reg
        | MachineSemanticKind::PackedWidenU8x8ToI16x8Reg
        | MachineSemanticKind::PackedWidenHighU8x16ToI16x8Reg
        | MachineSemanticKind::PackedNarrowI16x8ToU8x8SaturatingReg
        | MachineSemanticKind::PackedAddU8x16Reg
        | MachineSemanticKind::PackedMinI16x8Reg
        | MachineSemanticKind::PackedCmpGtI16x8Reg
        | MachineSemanticKind::PackedBitAndI16x8Reg
        | MachineSemanticKind::PackedBitAndNotI16x8Reg
        | MachineSemanticKind::PackedAbsI16x8Reg
        | MachineSemanticKind::PackedAbsI8x16Reg
        | MachineSemanticKind::PackedAbsI32x4Reg
        | MachineSemanticKind::PackedSqrtF32x4Reg
        | MachineSemanticKind::PackedSqrtF64x2Reg
        | MachineSemanticKind::PackedConvertI32x4ToF32x4Reg
        | MachineSemanticKind::PackedConvertF16x4ToF32x4Reg
        | MachineSemanticKind::PackedConvertF32x4ToF16x4Reg
        | MachineSemanticKind::PackedConvertF32x4ToI32x4SaturatingReg
        | MachineSemanticKind::PackedAlignRightBytesU8x16Reg
        | MachineSemanticKind::PackedShiftLeftI16x8Reg
        | MachineSemanticKind::PackedShiftRightLogicalI16x8Reg
        | MachineSemanticKind::PackedShiftLeftU64x2Reg
        | MachineSemanticKind::PackedShiftRightLogicalU64x2Reg
        | MachineSemanticKind::PackedShiftLeftBytesU8x16Reg
        | MachineSemanticKind::PackedShiftRightBytesU8x16Reg
        | MachineSemanticKind::PackedShuffleU32x4Reg
        | MachineSemanticKind::PackedAesEncryptRound
        | MachineSemanticKind::PackedAesEncryptLastRound
        | MachineSemanticKind::PackedAesDecryptRound
        | MachineSemanticKind::PackedAesDecryptLastRound
        | MachineSemanticKind::PackedSha256Message1
        | MachineSemanticKind::PackedSha256Message2
        | MachineSemanticKind::PackedIntegerBinary512
        | MachineSemanticKind::PackedIntegerUnary512
        | MachineSemanticKind::PackedInsertHigh256Of512Reg
        | MachineSemanticKind::PackedVexShiftLeftUniformI16x8Reg
        | MachineSemanticKind::PackedExtract256Of512Reg
        | MachineSemanticKind::PackedWidenU8x32ToI16x32Reg
        | MachineSemanticKind::PackedBroadcastGpr512
        | MachineSemanticKind::PackedAddF32x16
        | MachineSemanticKind::PackedMulF32x16
        | MachineSemanticKind::PackedUsdotAddU8I8x64ToI32x16
        | MachineSemanticKind::Vpternlogd128
        | MachineSemanticKind::Vpternlogd256
        | MachineSemanticKind::Vpternlogd512
        | MachineSemanticKind::PackedFmaF32x16
        | MachineSemanticKind::PackedSha256Rounds2
        | MachineSemanticKind::PackedDeinterleave3U8x16
        | MachineSemanticKind::PackedInterleave3U8x16
        | MachineSemanticKind::PackedDeinterleave4U8x16
        | MachineSemanticKind::PackedInterleave4U8x16
        | MachineSemanticKind::PackedInterleave4U8x8
        | MachineSemanticKind::PackedCmpEqU8x16
        | MachineSemanticKind::PackedMovemaskU8x16
        | MachineSemanticKind::PackedAddU32x4Reg
        | MachineSemanticKind::PackedUdotU8x16ToU32x4Reg
        | MachineSemanticKind::PackedBitXorU64x2Reg
        | MachineSemanticKind::PackedClmulStepU64x2Reg
        | MachineSemanticKind::PackedClmulProductU64x2Reg
        | MachineSemanticKind::PackedUnaryRoundReg
        | MachineSemanticKind::PackedBinaryRoundReg
        | MachineSemanticKind::PackedTernaryRoundReg
        | MachineSemanticKind::PackedClmulXorU64x2Reg
        | MachineSemanticKind::PackedAddF32x4Reg
        | MachineSemanticKind::ScalarFloatBinaryReg
        | MachineSemanticKind::ScalarFloatUnaryReg
        | MachineSemanticKind::ScalarFloatCompareReg
        | MachineSemanticKind::ScalarFloatCompareFlags
        | MachineSemanticKind::SelectI64
        | MachineSemanticKind::CopyFloat64
        | MachineSemanticKind::PackedSubF32x4Reg
        | MachineSemanticKind::PackedMulF32x4Reg
        | MachineSemanticKind::PackedFmaF32x4Reg
        | MachineSemanticKind::PackedFmaF64x2Reg
        | MachineSemanticKind::PackedTableLookup2U8x16Reg
        | MachineSemanticKind::PackedAbsDiffI16x8Reg
        | MachineSemanticKind::PackedDifferenceReg
        | MachineSemanticKind::PackedBitSelectI16x8Reg
        | MachineSemanticKind::PackedMulI16x8Reg
        | MachineSemanticKind::PackedTblU8x16Reg
        | MachineSemanticKind::PackedSanitizeTblIndicesU8x16Reg
        | MachineSemanticKind::PackedTblU8x16RawReg
        | MachineSemanticKind::PackedBitOrU8x16Reg
        | MachineSemanticKind::PackedMulI32x4Reg
        | MachineSemanticKind::PackedShiftRightArithmeticI32x4Reg
        | MachineSemanticKind::PackedWidenI16x4ToI32x4Reg
        | MachineSemanticKind::PackedNarrowI32x4ToI16x4SaturatingReg
        | MachineSemanticKind::PackedNarrowI32x4ToI16x4WrappingReg
        | MachineSemanticKind::PackedSubI32x4Reg
        | MachineSemanticKind::PackedPackI32x4PairToI16x8SaturatingReg
        | MachineSemanticKind::PackedNarrowPairI16x8ToU8x16SaturatingReg
        | MachineSemanticKind::PackedWidenDupU8x4ToI16x8Reg
        | MachineSemanticKind::PackedRoundingShiftRightArithmeticI32x4Reg
        | MachineSemanticKind::PackedWidenLowI16x8ToI32x4Reg
        | MachineSemanticKind::PackedWidenHighI16x8ToI32x4Reg
        | MachineSemanticKind::PackedCmpEqU8x16Reg
        | MachineSemanticKind::PackedCmpGtI8x16Reg
        | MachineSemanticKind::PackedBitAndU8x16Reg
        | MachineSemanticKind::PackedShiftLeftU32x4Reg
        | MachineSemanticKind::PackedShiftRightLogicalU32x4Reg
        | MachineSemanticKind::PackedBitAndU32x4Reg
        | MachineSemanticKind::PackedBitAndNotU32x4Reg
        | MachineSemanticKind::PackedBitXorU32x4Reg
        | MachineSemanticKind::PackedBitOrU32x4Reg
        | MachineSemanticKind::PackedSubU8x16Reg
        | MachineSemanticKind::PackedMinU8x16Reg
        | MachineSemanticKind::PackedMaxU8x16Reg
        | MachineSemanticKind::PackedCmpEqU32x4Reg
        | MachineSemanticKind::PackedCmpGtI32x4Reg
        | MachineSemanticKind::PackedDivF32x4Reg
        | MachineSemanticKind::PackedAddF64x2Reg
        | MachineSemanticKind::PackedSubF64x2Reg
        | MachineSemanticKind::PackedMulF64x2Reg
        | MachineSemanticKind::PackedDivF64x2Reg
        | MachineSemanticKind::PackedMinF32x4Reg
        | MachineSemanticKind::PackedMaxF32x4Reg
        | MachineSemanticKind::PackedMinF64x2Reg
        | MachineSemanticKind::PackedMaxF64x2Reg
        | MachineSemanticKind::PackedNegF32x4Reg
        | MachineSemanticKind::PackedBitSelectF32x4Reg
        | MachineSemanticKind::PackedCmpEqF32x4Reg
        | MachineSemanticKind::PackedCmpLtF32x4Reg
        | MachineSemanticKind::PackedCmpLeF32x4Reg
        | MachineSemanticKind::PackedCmpEqF64x2Reg
        | MachineSemanticKind::PackedCmpLtF64x2Reg
        | MachineSemanticKind::PackedCmpLeF64x2Reg
        | MachineSemanticKind::PackedMulHighI16x8Reg
        | MachineSemanticKind::PackedMulHighRoundScaleI16x8Reg
        | MachineSemanticKind::PackedMulHighRoundScaleI16x8RawReg
        | MachineSemanticKind::PackedAddU64x2Reg
        | MachineSemanticKind::PackedSubU64x2Reg
        | MachineSemanticKind::PackedMaxI16x8Reg
        | MachineSemanticKind::PackedCmpEqI16x8Reg
        | MachineSemanticKind::PackedSaturatingAddU8x16Reg
        | MachineSemanticKind::PackedSaturatingSubU8x16Reg
        | MachineSemanticKind::PackedSaturatingAddI8x16Reg
        | MachineSemanticKind::PackedSaturatingSubI8x16Reg
        | MachineSemanticKind::PackedSaturatingAddI16x8Reg
        | MachineSemanticKind::PackedSaturatingSubI16x8Reg
        | MachineSemanticKind::PackedSaturatingAddU16x8Reg
        | MachineSemanticKind::PackedSaturatingSubU16x8Reg
        | MachineSemanticKind::PackedMinI8x16Reg
        | MachineSemanticKind::PackedMaxI8x16Reg
        | MachineSemanticKind::PackedMinU16x8Reg
        | MachineSemanticKind::PackedMaxU16x8Reg
        | MachineSemanticKind::PackedMinI32x4Reg
        | MachineSemanticKind::PackedMaxI32x4Reg
        | MachineSemanticKind::PackedMinU32x4Reg
        | MachineSemanticKind::PackedMaxU32x4Reg
        | MachineSemanticKind::PackedAvgU8x16Reg
        | MachineSemanticKind::PackedAvgU16x8Reg
        | MachineSemanticKind::PackedMulHighU16x8Reg
        | MachineSemanticKind::PackedMulAddWordsToI32x4Reg
        | MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x8Reg
        | MachineSemanticKind::PackedCmpEqU64x2Reg
        | MachineSemanticKind::PackedCmpGtI64x2Reg
        | MachineSemanticKind::PackedMulAddI32x4Reg
        | MachineSemanticKind::PackedMulSubI32x4Reg
        | MachineSemanticKind::PackedMulAddI16x8Reg
        | MachineSemanticKind::PackedMulSubI16x8Reg
        | MachineSemanticKind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg
        | MachineSemanticKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg
        | MachineSemanticKind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg
        | MachineSemanticKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg
        | MachineSemanticKind::PackedCopy128Reg
        | MachineSemanticKind::VZeroUpper
        | MachineSemanticKind::PackedCopy512Reg
        | MachineSemanticKind::PackedCopy256Reg
        | MachineSemanticKind::PackedMaterializeZero256
        | MachineSemanticKind::PackedMaterializeZero512
        | MachineSemanticKind::PackedBroadcastGpr256
        | MachineSemanticKind::PackedSplatF32x8Reg
        | MachineSemanticKind::PackedAddF32x8Reg
        | MachineSemanticKind::PackedSubF32x8Reg
        | MachineSemanticKind::PackedMulF32x8Reg
        | MachineSemanticKind::PackedFmaF32x8Reg
        | MachineSemanticKind::PackedSdotAddI8x32ToI32x8Reg
        | MachineSemanticKind::PackedUsdotAddU8I8x32ToI32x8Reg
        | MachineSemanticKind::PackedAvxVnniDotAddU8I8x32Reg
        | MachineSemanticKind::PackedConvertF16x8ToF32x8Reg
        | MachineSemanticKind::PackedConvertF32x8ToF16x8Reg
        | MachineSemanticKind::PackedHsumF32x8ToF32Reg
        | MachineSemanticKind::PackedAddI16x16Reg
        | MachineSemanticKind::PackedSubI16x16Reg
        | MachineSemanticKind::PackedMaddI16x16ToI32x8Reg
        | MachineSemanticKind::PackedAddI32x8Reg
        | MachineSemanticKind::PackedSubI32x8Reg
        | MachineSemanticKind::PackedMulI32x8Reg
        | MachineSemanticKind::PackedPackI32x8ToI16x16Reg
        | MachineSemanticKind::PackedNarrowI16x16ToU8x32Reg
        | MachineSemanticKind::PackedSraI16x16Reg
        | MachineSemanticKind::PackedSraI32x8Reg
        | MachineSemanticKind::PackedSllI32x8Reg
        | MachineSemanticKind::PackedMinI32x8Reg
        | MachineSemanticKind::PackedMaxI32x8Reg
        | MachineSemanticKind::PackedSrlI32x8Reg
        | MachineSemanticKind::PackedPermuteVarI32x8Reg
        | MachineSemanticKind::PackedMinI16x16Reg
        | MachineSemanticKind::PackedMaxI16x16Reg
        | MachineSemanticKind::PackedSllI16x16Reg
        | MachineSemanticKind::PackedSrlI16x16Reg
        | MachineSemanticKind::PackedMinF32x8Reg
        | MachineSemanticKind::PackedMaxF32x8Reg
        | MachineSemanticKind::PackedConvertF32x8ToI32x8SaturatingReg
        | MachineSemanticKind::PackedConvertI32x8ToF32x8Reg
        | MachineSemanticKind::PackedCmpGtI16x16Reg
        | MachineSemanticKind::PackedCmpF32x8Reg
        | MachineSemanticKind::PackedAndNotU8x32Reg
        | MachineSemanticKind::PackedAbsDiffI16x16Reg
        | MachineSemanticKind::PackedWidenU8x16ToI16x16Reg
        | MachineSemanticKind::PackedWidenI16x8ToI32x8Reg
        | MachineSemanticKind::PackedAddU8x32Reg
        | MachineSemanticKind::PackedSubU8x32Reg
        | MachineSemanticKind::PackedSaturatingAddU8x32Reg
        | MachineSemanticKind::PackedSaturatingSubU8x32Reg
        | MachineSemanticKind::PackedSaturatingAddI16x16Reg
        | MachineSemanticKind::PackedSaturatingSubI16x16Reg
        | MachineSemanticKind::PackedXorU8x32Reg
        | MachineSemanticKind::PackedAndU8x32Reg
        | MachineSemanticKind::PackedOrU8x32Reg
        | MachineSemanticKind::PackedSaturatingAddI8x32Reg
        | MachineSemanticKind::PackedSaturatingAddU16x16Reg
        | MachineSemanticKind::PackedSaturatingSubU16x16Reg
        | MachineSemanticKind::PackedCmpEqI16x16Reg
        | MachineSemanticKind::PackedAddI64x4Reg
        | MachineSemanticKind::PackedSubI64x4Reg
        | MachineSemanticKind::PackedCmpEqI64x4Reg
        | MachineSemanticKind::PackedCmpGtI64x4Reg
        | MachineSemanticKind::PackedSaturatingSubI8x32Reg
        | MachineSemanticKind::PackedMinI8x32Reg
        | MachineSemanticKind::PackedMaxI8x32Reg
        | MachineSemanticKind::PackedCmpGtI8x32Reg
        | MachineSemanticKind::PackedMinU8x32Reg
        | MachineSemanticKind::PackedShuffleBytesU8x32Reg
        | MachineSemanticKind::PackedMaxU8x32Reg
        | MachineSemanticKind::PackedEqualU8x32Reg
        | MachineSemanticKind::PackedUnpackLowWordsI16x16Reg
        | MachineSemanticKind::PackedUnpackHighWordsI16x16Reg
        | MachineSemanticKind::PackedPackInLanesI32x8ToI16x16Reg
        | MachineSemanticKind::PackedUnpackLowDoublewordsI16x16Reg
        | MachineSemanticKind::PackedUnpackHighDoublewordsI16x16Reg
        | MachineSemanticKind::PackedUnpackLowQuadwordsI16x16Reg
        | MachineSemanticKind::PackedUnpackHighQuadwordsI16x16Reg
        | MachineSemanticKind::PackedNarrowPairInLanesI16x16ToU8x32Reg
        | MachineSemanticKind::PackedExtractLow128Of256Reg
        | MachineSemanticKind::PackedExtractHigh128Of256Reg
        | MachineSemanticKind::PackedBlendHalvesI256Reg
        | MachineSemanticKind::PackedInsertHigh128Of256Reg
        | MachineSemanticKind::PackedWidenLowInLanesU8x32Reg
        | MachineSemanticKind::PackedWidenHighInLanesU8x32Reg
        | MachineSemanticKind::PackedMulI16x16Reg
        | MachineSemanticKind::PackedMulHighI16x16Reg
        | MachineSemanticKind::PackedMulHighRoundScaleI16x16Reg
        | MachineSemanticKind::PackedMulHighRoundScaleI16x16RawReg
        | MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x16Reg
        | MachineSemanticKind::PackedAlignRightBytesU8x32Reg
        | MachineSemanticKind::PackedPermute2x128I16x16Reg
        | MachineSemanticKind::PackedWidenU8x8ToI32x8Reg
        | MachineSemanticKind::PackedUnpackLowBytesU8x32Reg
        | MachineSemanticKind::PackedUnpackHighBytesU8x32Reg
        | MachineSemanticKind::PackedUnpackLowBytesU8x16Reg
        | MachineSemanticKind::PackedUnpackHighBytesU8x16Reg
        | MachineSemanticKind::PackedConcatU8x8Reg
        | MachineSemanticKind::PackedWidenAddU8x8ToI16x8Reg
        | MachineSemanticKind::PackedWidenAddHighU8x16ToI16x8Reg
        | MachineSemanticKind::PackedWidenMulU8x8ToU16x8Reg
        | MachineSemanticKind::PackedWidenMulHighU8x16ToU16x8Reg
        | MachineSemanticKind::PackedWidenMulAddU8x8ToU16x8Reg
        | MachineSemanticKind::PackedWidenMulAddHighU8x16ToU16x8Reg
        | MachineSemanticKind::PackedWidenMulI16x4ToI32x4Reg
        | MachineSemanticKind::PackedWidenMulHighI16x8ToI32x4Reg
        | MachineSemanticKind::PackedWidenMulAddI16x4ToI32x4Reg
        | MachineSemanticKind::PackedWidenMulAddHighI16x8ToI32x4Reg
        | MachineSemanticKind::PackedWidenMulI32x2ToI64x2Reg
        | MachineSemanticKind::PackedWidenMulHighI32x4ToI64x2Reg
        | MachineSemanticKind::PackedWidenMulU32x2ToU64x2Reg
        | MachineSemanticKind::PackedWidenMulHighU32x4ToU64x2Reg
        | MachineSemanticKind::PackedWidenMulAddI32x2ToI64x2Reg
        | MachineSemanticKind::PackedWidenMulAddHighI32x4ToI64x2Reg
        | MachineSemanticKind::PackedWidenMulAddU32x2ToU64x2Reg
        | MachineSemanticKind::PackedWidenMulAddHighU32x4ToU64x2Reg
        | MachineSemanticKind::PackedUdotAddU8x16ToU32x4Reg
        | MachineSemanticKind::PackedSdotAddI8x16ToI32x4Reg
        | MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4Reg
        | MachineSemanticKind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg
        | MachineSemanticKind::PackedCmpGeU16x8Reg
        | MachineSemanticKind::PackedCmpGtU16x8Reg
        | MachineSemanticKind::PackedSubHalvingU16x8Reg
        | MachineSemanticKind::PackedShiftLanesI16x8Reg
        | MachineSemanticKind::PackedShiftLeftUniformI16x8Reg
        | MachineSemanticKind::PackedSseBinary128Reg
        | MachineSemanticKind::PackedSseUnary128Reg
        | MachineSemanticKind::PackedSseMaterializeZero
        | MachineSemanticKind::PackedSadU8x32Reg
        | MachineSemanticKind::PackedAbsI8x32Reg
        | MachineSemanticKind::PackedAbsI16x16Reg
        | MachineSemanticKind::PackedAbsI32x8Reg
        | MachineSemanticKind::PackedMinU16x16Reg
        | MachineSemanticKind::PackedMaxU16x16Reg
        | MachineSemanticKind::PackedMinU32x8Reg
        | MachineSemanticKind::PackedMaxU32x8Reg
        | MachineSemanticKind::PackedShiftLanesU16x8Reg
        | MachineSemanticKind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg
        | MachineSemanticKind::PackedAbsF32x4Reg
        | MachineSemanticKind::PackedAbsF64x2Reg
        | MachineSemanticKind::PackedNegF64x2Reg
        | MachineSemanticKind::PackedReduceIntReg
        | MachineSemanticKind::PackedReduceFloatReg
        | MachineSemanticKind::PackedShuffleGeneralI16x8Reg
        | MachineSemanticKind::CopyBytes
        | MachineSemanticKind::VectorCopyBytes
        | MachineSemanticKind::StreamingCopy
        | MachineSemanticKind::Bmi1AndnI64
        | MachineSemanticKind::Bmi1BlsrI64
        | MachineSemanticKind::Bmi2BzhiU64
        | MachineSemanticKind::BitwiseAndI64
        | MachineSemanticKind::BitwiseXorI64
        | MachineSemanticKind::CallAggregate
        | MachineSemanticKind::ReturnAggregate
        | MachineSemanticKind::HostedExitProcessI32
        | MachineSemanticKind::LoadPacked3
        | MachineSemanticKind::LoadPacked5
        | MachineSemanticKind::LoadPacked6
        | MachineSemanticKind::LoadPacked7
        | MachineSemanticKind::StorePacked
        | MachineSemanticKind::Load8
        | MachineSemanticKind::Load16
        | MachineSemanticKind::Load32
        | MachineSemanticKind::Float32ToBits
        | MachineSemanticKind::Float64ToBits
        | MachineSemanticKind::BitsToFloat32
        | MachineSemanticKind::BitsToFloat64
        | MachineSemanticKind::Load8Indexed
        | MachineSemanticKind::Load16Indexed
        | MachineSemanticKind::Load32Indexed
        | MachineSemanticKind::Load64Indexed
        | MachineSemanticKind::LoadIndexed8
        | MachineSemanticKind::LoadIndexed16
        | MachineSemanticKind::LoadIndexed32
        | MachineSemanticKind::LoadIndexed64
        | MachineSemanticKind::StoreIndexed
        | MachineSemanticKind::CompareMemI64
        | MachineSemanticKind::CompareMemByteImmediate
        | MachineSemanticKind::CompareMemI64Immediate
        | MachineSemanticKind::AddMemI64
        | MachineSemanticKind::CompareI64Zero
        | MachineSemanticKind::MaterializeI64
        | MachineSemanticKind::CopyI64
        | MachineSemanticKind::ExactAddI64
        | MachineSemanticKind::ExactAddI64Immediate
        | MachineSemanticKind::ExactSubtractI64
        | MachineSemanticKind::ExactDivideU64
        | MachineSemanticKind::MultiplyHighU64
        | MachineSemanticKind::MultiplyHighI64
        | MachineSemanticKind::ExactMultiplyI64Immediate
        | MachineSemanticKind::WrappingMultiplyI64Immediate
        | MachineSemanticKind::ExactSubtractI64Immediate
        | MachineSemanticKind::WrappingSubtractI64Immediate
        | MachineSemanticKind::ShiftLeftI64Immediate
        | MachineSemanticKind::ShiftRightU64Immediate
        | MachineSemanticKind::ShiftRightI64Immediate
        | MachineSemanticKind::RotateRightI64Immediate
        | MachineSemanticKind::RotateRightI32Immediate
        | MachineSemanticKind::BitwiseAndI64Mask
        | MachineSemanticKind::ExtractBitsU64
        | MachineSemanticKind::WrappingAddI64Immediate
        | MachineSemanticKind::BitwiseAndI64Immediate
        | MachineSemanticKind::BitwiseOrI64Immediate
        | MachineSemanticKind::BitwiseXorI64Immediate
        | MachineSemanticKind::ConditionalBranchNonZero
        | MachineSemanticKind::ConditionalBranchZero
        | MachineSemanticKind::BranchIfNonZeroI64
        | MachineSemanticKind::BranchIfZeroI64
        | MachineSemanticKind::ReturnScalar
        | MachineSemanticKind::ReturnUnit
        | MachineSemanticKind::CompareI64
        | MachineSemanticKind::CompareShiftedI64
        | MachineSemanticKind::CompareShiftedI32
        | MachineSemanticKind::TestShiftedI64
        | MachineSemanticKind::TestShiftedI32
        | MachineSemanticKind::CompareI64Immediate
        | MachineSemanticKind::ConditionalCompareI64
        | MachineSemanticKind::ConditionalCompareI64Immediate
        | MachineSemanticKind::ConditionalBranchU64LessThan
        | MachineSemanticKind::ConditionalBranchI64LessThan
        | MachineSemanticKind::ConditionalBranchU64GreaterOrEqual
        | MachineSemanticKind::ConditionalBranchI64GreaterOrEqual
        | MachineSemanticKind::ConditionalBranchU64LessOrEqual
        | MachineSemanticKind::ConditionalBranchU64GreaterThan
        | MachineSemanticKind::CallScalar
        | MachineSemanticKind::Jump
        | MachineSemanticKind::ZeroExtendU8
        | MachineSemanticKind::ZeroExtendU32
        | MachineSemanticKind::ZeroExtendU16
        | MachineSemanticKind::ExtendIntegerWord
        | MachineSemanticKind::SignExtendI8
        | MachineSemanticKind::SignExtendI16
        | MachineSemanticKind::SignExtendI32
        | MachineSemanticKind::Load64
        | MachineSemanticKind::Load64Pair
        | MachineSemanticKind::Store64Pair
        | MachineSemanticKind::Store64
        | MachineSemanticKind::Load8Frame
        | MachineSemanticKind::Load16Frame
        | MachineSemanticKind::Load32Frame
        | MachineSemanticKind::Load64Frame
        | MachineSemanticKind::Store8Frame
        | MachineSemanticKind::Store16Frame
        | MachineSemanticKind::Store32Frame
        | MachineSemanticKind::PackedLoad256Frame
        | MachineSemanticKind::PackedLoad512Frame
        | MachineSemanticKind::PackedLoad128Frame
        | MachineSemanticKind::PackedStore256Frame
        | MachineSemanticKind::PackedStore512Frame
        | MachineSemanticKind::PackedStore128Frame
        | MachineSemanticKind::PackedLoad128FramePair
        | MachineSemanticKind::PackedStore128FramePair
        | MachineSemanticKind::LoadFloat64Frame
        | MachineSemanticKind::StoreFloat64Frame
        | MachineSemanticKind::FrameAddress
        | MachineSemanticKind::CallUnit
        | MachineSemanticKind::ByteViewAddress
        | MachineSemanticKind::AddShiftedLeftI64
        | MachineSemanticKind::MultiplyAddI64
        | MachineSemanticKind::ShiftedAluI64
        | MachineSemanticKind::ShiftedAluI32
        | MachineSemanticKind::HostedWriteByteI32
        | MachineSemanticKind::Store
        | MachineSemanticKind::AddressOffset
        | MachineSemanticKind::MaterializeBooleanEqual
        | MachineSemanticKind::MaterializeBooleanNotEqual
        | MachineSemanticKind::MaterializeBooleanU64LessThan
        | MachineSemanticKind::MaterializeBooleanI64LessThan
        | MachineSemanticKind::MaterializeBooleanU64LessOrEqual
        | MachineSemanticKind::MaterializeBooleanI64LessOrEqual
        | MachineSemanticKind::WrappingRemainderI64
        | MachineSemanticKind::WrappingAddI64
        | MachineSemanticKind::SaturatingAdd(_)
        | MachineSemanticKind::SaturatingSubtract(_)
        | MachineSemanticKind::SaturatingDivide(_)
        | MachineSemanticKind::SaturatingRemainder(_)
        | MachineSemanticKind::NormalizedForeignCall
        | MachineSemanticKind::ExactMultiplyI64
        | MachineSemanticKind::ExactRemainderU64
        | MachineSemanticKind::WrappingSubtractI64
        | MachineSemanticKind::WrappingMultiplyI64
        | MachineSemanticKind::WrappingDivideI64
        | MachineSemanticKind::BitwiseOrI64
        | MachineSemanticKind::BitwiseNotI64
        | MachineSemanticKind::LzcntU64
        | MachineSemanticKind::LzcntU32
        | MachineSemanticKind::LeadingZerosNonZeroU64
        | MachineSemanticKind::LeadingZerosNonZeroU32
        | MachineSemanticKind::TrailingZerosNonZeroU64
        | MachineSemanticKind::TrailingZerosNonZeroU32
        | MachineSemanticKind::Bmi1TrailingZerosU64
        | MachineSemanticKind::Bmi1TrailingZerosU32
        | MachineSemanticKind::CountOnesU64
        | MachineSemanticKind::CountOnesU32
        | MachineSemanticKind::Sse42CountOnesU64
        | MachineSemanticKind::Sse42CountOnesU32
        | MachineSemanticKind::TrailingZerosU64
        | MachineSemanticKind::TrailingZerosU32
        | MachineSemanticKind::LeadingZerosU64
        | MachineSemanticKind::LeadingZerosU32
        | MachineSemanticKind::SwapBytesU64
        | MachineSemanticKind::SwapBytesU32
        | MachineSemanticKind::SaveFloatingControl
        | MachineSemanticKind::RestoreFloatingControl
        | MachineSemanticKind::WrappingShiftLeftI64
        | MachineSemanticKind::WrappingShiftRightI64
        | MachineSemanticKind::WrappingShiftRightU64
        | MachineSemanticKind::Bmi2WrappingShiftI64
        | MachineSemanticKind::Bmi2ExactShiftI64
        | MachineSemanticKind::ExactShiftLeftI64
        | MachineSemanticKind::ExactShiftRightI64
        | MachineSemanticKind::ExactShiftRightU64
        | MachineSemanticKind::ExactDivideI64
        | MachineSemanticKind::ExactRemainderI64
        | MachineSemanticKind::SaturatingMultiply(_)
        | MachineSemanticKind::ImageAddress
        | MachineSemanticKind::ScanByteSequence
        | MachineSemanticKind::LoadEncodedScalar
        | MachineSemanticKind::StoreEncodedScalar
        | MachineSemanticKind::CompareByteSequences
        | MachineSemanticKind::ZeroBytes
        | MachineSemanticKind::VectorZeroBytes
        | MachineSemanticKind::PortWrite
        | MachineSemanticKind::SystemRegisterRead
        | MachineSemanticKind::SystemRegisterWrite
        | MachineSemanticKind::PortRegisterRead
        | MachineSemanticKind::PortRegisterWrite
        | MachineSemanticKind::ModelSpecificRead
        | MachineSemanticKind::ModelSpecificWrite
        | MachineSemanticKind::ProcessorHalt
        | MachineSemanticKind::SwapGsBase
        | MachineSemanticKind::CpuFeatureProbe
        | MachineSemanticKind::TimeStampCounterRead
        | MachineSemanticKind::SoftwareInterrupt
        | MachineSemanticKind::InterruptControl
        | MachineSemanticKind::MemoryFence
        | MachineSemanticKind::CpuPause
        | MachineSemanticKind::CpuNop
        | MachineSemanticKind::PrefetchRead
        | MachineSemanticKind::ControlRegisterRead
        | MachineSemanticKind::ControlRegisterWrite
        | MachineSemanticKind::GlobalDescriptorTableLoad
        | MachineSemanticKind::GlobalDescriptorTableStore
        | MachineSemanticKind::FxStateSave
        | MachineSemanticKind::FxStateRestore
        | MachineSemanticKind::PrivilegeInterruptReturn
        | MachineSemanticKind::PrivilegeInterruptReturnFullContext
        | MachineSemanticKind::PrivilegeSystemReturn
        | MachineSemanticKind::PrivilegeSystemReturnFullContext
        | MachineSemanticKind::AtomicFence
        | MachineSemanticKind::InvokeNoNormal
        | MachineSemanticKind::TailCall
        | MachineSemanticKind::TaskRegisterActivate
        | MachineSemanticKind::TaskRegisterRead
        | MachineSemanticKind::InstalledInterruptCpuCheck
        | MachineSemanticKind::InstalledInterruptTaskCommit
        | MachineSemanticKind::InstalledInterruptTablePublication
        | MachineSemanticKind::CodeSegmentReload
        | MachineSemanticKind::DataSegmentReload
        | MachineSemanticKind::SegmentSelectorRead
        | MachineSemanticKind::TrappingInteger(_)
        | MachineSemanticKind::AtomicAccess(_)
        | MachineSemanticKind::NearestIeeeFloatArithmetic(_)
        | MachineSemanticKind::FloatResultPolicy(_)
        | MachineSemanticKind::AccessorScalarAccess(_) => None,
    };
    if let Some((expected_memory, is_load, expected_bytes, require_empty_clobbers)) =
        expected_vec_mem
    {
        let encoded_matches = if is_load {
            matches!(
                encoded.memory,
                MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 { byte_count, .. }
                    if byte_count == expected_bytes
            )
        } else {
            matches!(
                encoded.memory,
                MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 { byte_count, .. }
                    if byte_count == expected_bytes
            )
        };
        if declaration.memory != expected_memory
            || !encoded_matches
            || declaration.call != crate::MachineCallEffect::NoneV1
            || !constraint.implicit_uses.is_empty()
            || !constraint.implicit_defs.is_empty()
            || (require_empty_clobbers && !constraint.clobbers.is_empty())
        {
            return Err(());
        }
    }
    if matches!(
        declaration.semantic,
        MachineSemanticKind::CopyBytes
            | MachineSemanticKind::VectorCopyBytes
            | MachineSemanticKind::StreamingCopy
    ) && (declaration.memory != crate::MachineMemoryEffect::CopyBytesV1
        || !matches!(
            encoded.memory,
            MachineEncodedMemoryEffect::CopyBytesV1 { .. }
        )
        || declaration.call != crate::MachineCallEffect::NoneV1
        || !constraint.implicit_uses.is_empty()
        || !constraint.implicit_defs.is_empty()
        || constraint.clobbers.is_empty())
    {
        return Err(());
    }
    if matches!(
        declaration.semantic,
        MachineSemanticKind::ZeroBytes | MachineSemanticKind::VectorZeroBytes
    ) && (declaration.memory != crate::MachineMemoryEffect::ZeroBytesV1
        || !matches!(
            encoded.memory,
            MachineEncodedMemoryEffect::ZeroBytesV1 { .. }
        )
        || declaration.call != crate::MachineCallEffect::NoneV1
        || !constraint.implicit_uses.is_empty()
        || !constraint.implicit_defs.is_empty()
        || constraint.clobbers.is_empty())
    {
        return Err(());
    }
    if declaration.semantic == MachineSemanticKind::HostedExitProcessI32
        && (declaration.memory != crate::MachineMemoryEffect::NoneV1
            || declaration.trap != HostedExitReturnedV1
            || encoded.memory != MachineEncodedMemoryEffect::NoneV1
            || encoded.trap != MachineEncodedTrapBehavior::HostedExitReturnedV1
            || encoded.stack != MachineEncodedStackEffect::UnchangedV1
            || encoded.control != MachineEncodedControlEffect::HostedExitOrTrapV1
            || declaration.call != crate::MachineCallEffect::NoneV1)
    {
        return Err(());
    }
    if declaration.semantic == MachineSemanticKind::HostedWriteByteI32
        && (declaration.memory != crate::MachineMemoryEffect::HostedWriteByteV1
            || declaration.trap != crate::MachineTrapBehavior::HostedWriteFailureV1
            || !matches!(
                encoded.memory,
                MachineEncodedMemoryEffect::HostedWriteByteV1 { .. }
            )
            || encoded.trap != MachineEncodedTrapBehavior::HostedWriteFailureV1
            || encoded.stack != MachineEncodedStackEffect::UnchangedV1
            || encoded.control != MachineEncodedControlEffect::HostedWriteReturnOrTrapV1)
    {
        return Err(());
    }
    if declaration.semantic == MachineSemanticKind::TailCall
        && (constraint.operands.iter().any(|operand| {
            operand.access != RegisterOperandAccess::Use || operand.fixed_view.is_none()
        }) || !call_roster_matches(encoded, constraint, &constraint.operands, &[])
            || encoded.memory != MachineEncodedMemoryEffect::NoneV1
            || encoded.stack != MachineEncodedStackEffect::UnchangedV1
            || encoded.trap != MachineEncodedTrapBehavior::MayArchitecturalFaultV1
            || encoded.control != MachineEncodedControlEffect::DirectRelativeTailCallV1)
    {
        return Err(());
    }
    if declaration.semantic == MachineSemanticKind::InvokeNoNormal {
        let input_count = constraint
            .operands
            .iter()
            .take_while(|operand| operand.access == RegisterOperandAccess::Use)
            .count();
        let (arguments, results) = constraint.operands.split_at(input_count);
        if results
            .iter()
            .any(|operand| operand.access != RegisterOperandAccess::Def)
            || constraint
                .operands
                .iter()
                .any(|operand| operand.fixed_view.is_none())
            || !call_roster_matches(encoded, constraint, arguments, results)
            || encoded.trap != MachineEncodedTrapBehavior::MayArchitecturalFaultV1
            || encoded.control != MachineEncodedControlEffect::DirectRelativeCallV1
        {
            return Err(());
        }
    }
    if declaration.semantic == MachineSemanticKind::CallAggregate {
        let arity = constraint
            .operands
            .iter()
            .take_while(|operand| operand.access == RegisterOperandAccess::Use)
            .count();
        let (arguments, results) = constraint.operands.split_at(arity);
        if results.len() > 2
            || (results.is_empty() && arguments.is_empty())
            || results.iter().any(|operand| {
                operand.access != RegisterOperandAccess::Def || operand.fixed_view.is_none()
            })
            || !call_roster_matches(encoded, constraint, arguments, results)
            || encoded.trap != MachineEncodedTrapBehavior::MayArchitecturalFaultV1
            || encoded.control != MachineEncodedControlEffect::DirectRelativeCallV1
        {
            return Err(());
        }
    }
    if declaration.semantic == MachineSemanticKind::CallScalar {
        let (result, arguments) = constraint.operands.split_last().ok_or(())?;
        if result.access != RegisterOperandAccess::Def
            || arguments
                .iter()
                .any(|argument| argument.access != RegisterOperandAccess::Use)
            || !call_roster_matches(encoded, constraint, arguments, std::slice::from_ref(result))
            || encoded.trap != MachineEncodedTrapBehavior::MayArchitecturalFaultV1
            || encoded.control != MachineEncodedControlEffect::DirectRelativeCallV1
        {
            return Err(());
        }
    }
    if declaration.semantic == MachineSemanticKind::CallUnit
        && (constraint
            .operands
            .iter()
            .any(|operand| operand.access != RegisterOperandAccess::Use)
            || !call_roster_matches(encoded, constraint, &constraint.operands, &[])
            || encoded.control != MachineEncodedControlEffect::DirectRelativeCallV1)
    {
        return Err(());
    }
    if declaration.semantic == MachineSemanticKind::NormalizedForeignCall {
        let supervisor =
            constraint.key.family == register_model::RegisterConstraintFamily::SystemCall;
        let control = if supervisor {
            if encoded.memory != MachineEncodedMemoryEffect::NoneV1
                || encoded.stack != MachineEncodedStackEffect::UnchangedV1
            {
                return Err(());
            }
            MachineEncodedControlEffect::SupervisorCallV1
        } else if matches!(
            encoded.memory,
            MachineEncodedMemoryEffect::ReadTableFieldV1 { .. }
        ) {
            MachineEncodedControlEffect::IndirectExternalCallV1
        } else {
            MachineEncodedControlEffect::DirectRelativeCallV1
        };
        let arity = constraint
            .operands
            .iter()
            .take_while(|operand| operand.access == RegisterOperandAccess::Use)
            .count();
        let (arguments, results) = constraint.operands.split_at(arity);
        if constraint
            .operands
            .iter()
            .any(|operand| operand.fixed_view.is_none())
            || results
                .iter()
                .any(|operand| operand.access != RegisterOperandAccess::Def)
            || !call_roster_matches(encoded, constraint, arguments, results)
            || encoded.trap != MachineEncodedTrapBehavior::MayArchitecturalFaultV1
            || encoded.control != control
        {
            return Err(());
        }
    }
    if has_policy_trap(declaration.semantic)
        != (encoded.control == MachineEncodedControlEffect::FallThroughOrTrapV1)
        || (declaration.semantic == MachineSemanticKind::InstalledInterruptTaskCommit)
            != (encoded.control == MachineEncodedControlEffect::FallThroughOrStopV1)
        || has_policy_trap(declaration.semantic)
            != (encoded.trap == MachineEncodedTrapBehavior::TrappingIntegerV1)
    {
        return Err(());
    }
    let expected_barrier = match encoded.control {
        MachineEncodedControlEffect::AtomicRetryUntilCommitV1
            if matches!(declaration.semantic, MachineSemanticKind::AtomicAccess(form)
                    if form.operation.retries_until_commit(architecture)) =>
        {
            MachineBarrier::ExternalEffect
        }
        MachineEncodedControlEffect::AtomicRetryUntilCommitV1 => return Err(()),
        MachineEncodedControlEffect::CrashV1 | MachineEncodedControlEffect::PrivilegedStopV1 => {
            return Err(());
        }
        MachineEncodedControlEffect::FallThroughOrTrapV1
        | MachineEncodedControlEffect::FallThroughOrStopV1 => MachineBarrier::ExternalEffect,
        MachineEncodedControlEffect::HostedExitOrTrapV1
        | MachineEncodedControlEffect::HostedWriteReturnOrTrapV1 => MachineBarrier::ExternalEffect,
        MachineEncodedControlEffect::FallThroughV1
            if touches_external_state(declaration.semantic) =>
        {
            MachineBarrier::ExternalEffect
        }
        MachineEncodedControlEffect::FallThroughV1 => MachineBarrier::None,
        MachineEncodedControlEffect::DirectRelativeCallV1
        | MachineEncodedControlEffect::DirectRelativeTailCallV1
        | MachineEncodedControlEffect::IndirectTableCallOrTrapV1
        | MachineEncodedControlEffect::IndirectExternalCallV1 => MachineBarrier::Call,
        MachineEncodedControlEffect::SupervisorCallV1
            if declaration.semantic == MachineSemanticKind::NormalizedForeignCall
                && declaration.call == SupervisorNormalReturnV1 =>
        {
            MachineBarrier::Call
        }
        MachineEncodedControlEffect::SupervisorCallV1 => return Err(()),
        MachineEncodedControlEffect::ConditionalRelativeBranchV1
        | MachineEncodedControlEffect::UnconditionalRelativeBranchV1
        | MachineEncodedControlEffect::ReturnFromActivationStackV1
        | MachineEncodedControlEffect::ReturnIndirectRegisterV1 { .. } => {
            MachineBarrier::ControlFlow
        }
    };
    if declaration.barrier != expected_barrier {
        return Err(());
    }
    let is_conditional_branch_semantic = matches!(
        declaration.semantic,
        MachineSemanticKind::ConditionalBranchNonZero
            | MachineSemanticKind::ConditionalBranchZero
            | MachineSemanticKind::BranchIfNonZeroI64
            | MachineSemanticKind::BranchIfZeroI64
            | MachineSemanticKind::ConditionalBranchU64LessThan
            | MachineSemanticKind::ConditionalBranchI64LessThan
            | MachineSemanticKind::ConditionalBranchU64GreaterOrEqual
            | MachineSemanticKind::ConditionalBranchI64GreaterOrEqual
            | MachineSemanticKind::ConditionalBranchU64LessOrEqual
            | MachineSemanticKind::ConditionalBranchU64GreaterThan
    );
    let is_return_semantic = matches!(
        declaration.semantic,
        MachineSemanticKind::ReturnScalar
            | MachineSemanticKind::ReturnAggregate
            | MachineSemanticKind::ReturnUnit
    );
    let control_shape_matches = match encoded.control {
        MachineEncodedControlEffect::ConditionalRelativeBranchV1 => is_conditional_branch_semantic,
        MachineEncodedControlEffect::UnconditionalRelativeBranchV1 => {
            declaration.semantic == MachineSemanticKind::Jump
        }
        MachineEncodedControlEffect::ReturnFromActivationStackV1
        | MachineEncodedControlEffect::ReturnIndirectRegisterV1 { .. } => is_return_semantic,
        MachineEncodedControlEffect::CrashV1
        | MachineEncodedControlEffect::FallThroughOrTrapV1
        | MachineEncodedControlEffect::FallThroughOrStopV1
        | MachineEncodedControlEffect::PrivilegedStopV1
        | MachineEncodedControlEffect::HostedExitOrTrapV1
        | MachineEncodedControlEffect::HostedWriteReturnOrTrapV1
        | MachineEncodedControlEffect::AtomicRetryUntilCommitV1
        | MachineEncodedControlEffect::FallThroughV1
        | MachineEncodedControlEffect::DirectRelativeCallV1
        | MachineEncodedControlEffect::DirectRelativeTailCallV1
        | MachineEncodedControlEffect::IndirectTableCallOrTrapV1
        | MachineEncodedControlEffect::IndirectExternalCallV1
        | MachineEncodedControlEffect::SupervisorCallV1 => {
            !is_conditional_branch_semantic
                && declaration.semantic != MachineSemanticKind::Jump
                && !is_return_semantic
        }
    };
    if !control_shape_matches {
        return Err(());
    }
    if matches!(
        declaration.semantic,
        MachineSemanticKind::SaveFloatingControl | MachineSemanticKind::RestoreFloatingControl
    ) && (!constraint.operands.is_empty()
        || !encoded.external_operand_reads.is_empty()
        || !encoded.external_operand_writes.is_empty()
        || !implicit_roster_matches(encoded, constraint)
        || encoded.control != MachineEncodedControlEffect::FallThroughV1)
    {
        return Err(());
    }
    validate_encoded_memory_and_stack(architecture, constraint, declaration, encoded)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::effects::catalog::{
        MachineCallEffect, MachineCleanupEffect, MachineMemoryEffect, MachineTrapBehavior,
    };
    use register_model::{
        RegisterConstraintId, RegisterConstraintKey, RegisterInstructionConstraint,
    };

    #[test]
    fn rejects_non_branch_semantic_with_branch_encoded_control() {
        let key = RegisterConstraintKey::instruction(0);
        let constraint = RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
        };
        let declaration = MachineEffectDeclaration {
            semantic: MachineSemanticKind::WrappingAddI64,
            constraint: key,
            memory: MachineMemoryEffect::NoneV1,
            trap: MachineTrapBehavior::NeverV1,
            barrier: MachineBarrier::ControlFlow,
            call: MachineCallEffect::NoneV1,
            cleanup: MachineCleanupEffect::NoneV1,
            alternatives: std::sync::Arc::from([]),
        };
        let encoded = MachineEncodedEffects {
            external_operand_reads: Vec::new(),
            external_operand_writes: Vec::new(),
            implicit_state: crate::ImplicitMachineState::None,
            implicit_unit_uses: Vec::new(),
            implicit_unit_defs: Vec::new(),
            implicit_unit_clobbers: Vec::new(),
            memory: MachineEncodedMemoryEffect::NoneV1,
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap: MachineEncodedTrapBehavior::NeverV1,
            control: MachineEncodedControlEffect::ConditionalRelativeBranchV1,
        };
        assert!(
            validate_encoded_effects(
                target::Architecture::Aarch64,
                &constraint,
                &declaration,
                MachineAlternativeApplicability::Always,
                &encoded,
            )
            .is_err()
        );
    }
}
