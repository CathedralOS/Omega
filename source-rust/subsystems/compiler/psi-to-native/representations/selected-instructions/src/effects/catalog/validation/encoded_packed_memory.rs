//! Hosted I/O, packed vector, byte-sequence, and encoded-scalar memory/stack/trap validation.

use register_model::{RegisterInstructionConstraint, RegisterOperandAccess};

use super::{
    MachineEffectDeclaration, MachineEncodedControlEffect, MachineEncodedEffects,
    MachineEncodedMemoryEffect, MachineEncodedStackEffect, MachineEncodedTrapBehavior,
    MachineSemanticKind, encoded_scalar_constraint, implicit_roster_matches, positional_roster,
};
use crate::MachineMemoryEffect::CompareByteSequencesV1;
use crate::MachineTrapBehavior::{HostedExitReturnedV1, MayArchitecturalFaultV1};

pub(super) fn matches_hosted_packed_or_byte_memory(
    constraint: &RegisterInstructionConstraint,
    declaration: &MachineEffectDeclaration,
    encoded: &MachineEncodedEffects,
) -> bool {
    match (encoded.memory, encoded.stack, encoded.trap) {
        (
            MachineEncodedMemoryEffect::NoneV1,
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::HostedExitReturnedV1,
        ) if declaration.semantic == MachineSemanticKind::HostedExitProcessI32
            && declaration.memory == crate::MachineMemoryEffect::NoneV1
            && declaration.trap == HostedExitReturnedV1
            && encoded.control == MachineEncodedControlEffect::HostedExitOrTrapV1
            && encoded.external_operand_reads == [0]
            && encoded.external_operand_writes.is_empty()
            && constraint.operands.len() == 1
            && constraint.operands[0].access == RegisterOperandAccess::Use
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::HostedReadByteV1 { .. },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::HostedReadFailureV1,
        ) if declaration.semantic == MachineSemanticKind::HostedReadByte
            && declaration.memory == crate::MachineMemoryEffect::HostedReadByteV1
            && declaration.trap == crate::MachineTrapBehavior::HostedReadFailureV1
            && encoded.control == MachineEncodedControlEffect::HostedReadReturnOrTrapV1
            && encoded.external_operand_reads.is_empty()
            && encoded.external_operand_writes.is_empty()
            && constraint.operands.is_empty()
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::HostedWriteByteV1 { .. },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::HostedWriteFailureV1,
        ) if declaration.semantic == MachineSemanticKind::HostedWriteByteI32
            && declaration.memory == crate::MachineMemoryEffect::HostedWriteByteV1
            && declaration.trap == crate::MachineTrapBehavior::HostedWriteFailureV1
            && encoded.control == MachineEncodedControlEffect::HostedWriteReturnOrTrapV1
            && encoded.external_operand_reads == [0]
            && encoded.external_operand_writes.is_empty()
            && constraint.operands.len() == 1
            && constraint.operands[0].access == RegisterOperandAccess::Use
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::PackedBinary64BytesV1 {
                left_pointer_operand: 0,
                right_pointer_operand: 1,
                destination_pointer_operand: 2,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            declaration.semantic,
            MachineSemanticKind::PackedAddF32x16 | MachineSemanticKind::PackedMulF32x16
        ) && declaration.memory == crate::MachineMemoryEffect::PackedBinary64BytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1, 2]
            && encoded.external_operand_writes.is_empty()
            && positional_roster(constraint, 3, 3)
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::PackedBinary16BytesV1 {
                left_pointer_operand: 0,
                right_pointer_operand: 1,
                destination_pointer_operand: 2,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            declaration.semantic,
            MachineSemanticKind::PackedAddI16x8
                | MachineSemanticKind::PackedSubI16x8
                | MachineSemanticKind::PackedShuffleI16x8
                | MachineSemanticKind::PackedAddU8x16
                | MachineSemanticKind::PackedMinI16x8
                | MachineSemanticKind::PackedCmpGtI16x8
                | MachineSemanticKind::PackedBitAndI16x8
                | MachineSemanticKind::PackedBitAndNotI16x8
                | MachineSemanticKind::PackedAddU32x4
                | MachineSemanticKind::PackedUdotU8x16ToU32x4
                | MachineSemanticKind::PackedBitXorU64x2
                | MachineSemanticKind::PackedClmulStepU64x2
                | MachineSemanticKind::PackedAesEncryptRound
                | MachineSemanticKind::PackedAesEncryptLastRound
                | MachineSemanticKind::PackedAesDecryptRound
                | MachineSemanticKind::PackedAesDecryptLastRound
                | MachineSemanticKind::PackedSha256Message1
                | MachineSemanticKind::PackedSha256Message2
                | MachineSemanticKind::PackedAddF32x4
                | MachineSemanticKind::PackedSubF32x4
                | MachineSemanticKind::PackedMulF32x4
                | MachineSemanticKind::PackedAbsDiffI16x8
                | MachineSemanticKind::PackedMulI16x8
                | MachineSemanticKind::PackedTblU8x16
                | MachineSemanticKind::PackedAlignRightBytesU8x16
                | MachineSemanticKind::PackedBitOrU8x16
                | MachineSemanticKind::PackedCmpEqU8x16
                | MachineSemanticKind::PackedCmpGtI8x16
                | MachineSemanticKind::PackedBitAndU8x16
                | MachineSemanticKind::PackedBitAndU32x4
                | MachineSemanticKind::PackedBitAndNotU32x4
                | MachineSemanticKind::PackedBitXorU32x4
                | MachineSemanticKind::PackedBitOrU32x4
                | MachineSemanticKind::PackedSubU8x16
                | MachineSemanticKind::PackedMinU8x16
                | MachineSemanticKind::PackedMaxU8x16
                | MachineSemanticKind::PackedCmpEqU32x4
                | MachineSemanticKind::PackedCmpGtI32x4
                | MachineSemanticKind::PackedDivF32x4
                | MachineSemanticKind::PackedAddF64x2
                | MachineSemanticKind::PackedSubF64x2
                | MachineSemanticKind::PackedMulF64x2
                | MachineSemanticKind::PackedDivF64x2
                | MachineSemanticKind::PackedMinF32x4
                | MachineSemanticKind::PackedMaxF32x4
                | MachineSemanticKind::PackedMinF64x2
                | MachineSemanticKind::PackedMaxF64x2
                | MachineSemanticKind::PackedCmpEqF32x4
                | MachineSemanticKind::PackedCmpLtF32x4
                | MachineSemanticKind::PackedCmpLeF32x4
                | MachineSemanticKind::PackedCmpEqF64x2
                | MachineSemanticKind::PackedCmpLtF64x2
                | MachineSemanticKind::PackedCmpLeF64x2
                | MachineSemanticKind::PackedMulHighI16x8
                | MachineSemanticKind::PackedMulHighRoundScaleI16x8
                | MachineSemanticKind::PackedAddU64x2
                | MachineSemanticKind::PackedSubU64x2
                | MachineSemanticKind::PackedMaxI16x8
                | MachineSemanticKind::PackedCmpEqI16x8
                | MachineSemanticKind::PackedSaturatingAddU8x16
                | MachineSemanticKind::PackedSaturatingSubU8x16
                | MachineSemanticKind::PackedSaturatingAddI8x16
                | MachineSemanticKind::PackedSaturatingSubI8x16
                | MachineSemanticKind::PackedSaturatingAddI16x8
                | MachineSemanticKind::PackedSaturatingSubI16x8
                | MachineSemanticKind::PackedSaturatingAddU16x8
                | MachineSemanticKind::PackedSaturatingSubU16x8
                | MachineSemanticKind::PackedMinI8x16
                | MachineSemanticKind::PackedMaxI8x16
                | MachineSemanticKind::PackedMinU16x8
                | MachineSemanticKind::PackedMaxU16x8
                | MachineSemanticKind::PackedMinI32x4
                | MachineSemanticKind::PackedMaxI32x4
                | MachineSemanticKind::PackedMinU32x4
                | MachineSemanticKind::PackedMaxU32x4
                | MachineSemanticKind::PackedAvgU8x16
                | MachineSemanticKind::PackedAvgU16x8
                | MachineSemanticKind::PackedMulHighU16x8
                | MachineSemanticKind::PackedMulAddWordsToI32x4
                | MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x8
                | MachineSemanticKind::PackedCmpEqU64x2
                | MachineSemanticKind::PackedCmpGtI64x2
                | MachineSemanticKind::PackedMulI32x4
                | MachineSemanticKind::PackedSubI32x4
                | MachineSemanticKind::PackedPackI32x4PairToI16x8Saturating
                | MachineSemanticKind::PackedConcatU8x8
                | MachineSemanticKind::PackedWidenAddU8x8ToI16x8
                | MachineSemanticKind::PackedWidenAddLowU8x16ToI16x8
                | MachineSemanticKind::PackedWidenAddHighU8x16ToI16x8
                | MachineSemanticKind::PackedNarrowPairI16x8ToU8x16Saturating
        ) && declaration.memory == crate::MachineMemoryEffect::PackedBinary16BytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1, 2]
            && encoded.external_operand_writes.is_empty()
            && positional_roster(constraint, 3, 3)
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::PackedTernary64BytesV1 {
                a_pointer_operand: 0,
                b_pointer_operand: 1,
                c_pointer_operand: 2,
                destination_pointer_operand: 3,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            declaration.semantic,
            MachineSemanticKind::PackedFmaF32x16
                | MachineSemanticKind::PackedUsdotAddU8I8x64ToI32x16
        ) && declaration.memory == crate::MachineMemoryEffect::PackedTernary64BytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1, 2, 3]
            && encoded.external_operand_writes.is_empty()
            && positional_roster(constraint, 4, 4)
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::PackedTernary16BytesV1 {
                a_pointer_operand: 0,
                b_pointer_operand: 1,
                c_pointer_operand: 2,
                destination_pointer_operand: 3,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            declaration.semantic,
            MachineSemanticKind::PackedFmaF32x4
                | MachineSemanticKind::PackedSha256Rounds2
                | MachineSemanticKind::PackedFmaF64x2
                | MachineSemanticKind::PackedBitSelectF32x4
                | MachineSemanticKind::PackedTableLookup2U8x16
                | MachineSemanticKind::PackedUdotAddU8x16ToU32x4
                | MachineSemanticKind::PackedSdotAddI8x16ToI32x4
                | MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4
        ) && declaration.memory == crate::MachineMemoryEffect::PackedTernary16BytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1, 2, 3]
            && encoded.external_operand_writes.is_empty()
            && positional_roster(constraint, 4, 4)
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::PackedBinary16BytesV1 {
                left_pointer_operand: 0,
                right_pointer_operand: 1,
                destination_pointer_operand: 2,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::PackedShuffleGeneralI16x8
            && declaration.memory == crate::MachineMemoryEffect::PackedBinary16BytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1, 2]
            && encoded.external_operand_writes == [3]
            && positional_roster(constraint, 3, 4)
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::PackedUnary16To16BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            declaration.semantic,
            MachineSemanticKind::PackedShiftRightArithmeticI16x8
                | MachineSemanticKind::PackedShiftRightArithmeticI32x4
                | MachineSemanticKind::PackedRoundingShiftRightArithmeticI32x4
                | MachineSemanticKind::PackedShiftLeftU32x4
                | MachineSemanticKind::PackedShiftRightLogicalU32x4
                | MachineSemanticKind::PackedShiftLeftI16x8
                | MachineSemanticKind::PackedShiftRightLogicalI16x8
                | MachineSemanticKind::PackedShiftLeftU64x2
                | MachineSemanticKind::PackedShiftRightLogicalU64x2
                | MachineSemanticKind::PackedShiftLeftBytesU8x16
                | MachineSemanticKind::PackedShiftRightBytesU8x16
                | MachineSemanticKind::PackedShuffleU32x4
                | MachineSemanticKind::PackedAbsI16x8
                | MachineSemanticKind::PackedAbsI8x16
                | MachineSemanticKind::PackedAbsI32x4
                | MachineSemanticKind::PackedSqrtF32x4
                | MachineSemanticKind::PackedNegF32x4
                | MachineSemanticKind::PackedSqrtF64x2
                | MachineSemanticKind::PackedConvertI32x4ToF32x4
                | MachineSemanticKind::PackedConvertF32x4ToI32x4Saturating
                | MachineSemanticKind::PackedDeinterleave3U8x16
                | MachineSemanticKind::PackedInterleave3U8x16
                | MachineSemanticKind::PackedDeinterleave4U8x16
                | MachineSemanticKind::PackedInterleave4U8x16
                | MachineSemanticKind::PackedInterleave4U8x8
                | MachineSemanticKind::PackedWidenLowI16x8ToI32x4
                | MachineSemanticKind::PackedWidenHighI16x8ToI32x4
        ) && declaration.memory == crate::MachineMemoryEffect::PackedUnary16To16BytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1]
            && encoded.external_operand_writes.is_empty()
            && positional_roster(constraint, 2, 2)
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::PackedUnary8To16BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            declaration.semantic,
            MachineSemanticKind::PackedWidenU8x8ToI16x8
                | MachineSemanticKind::PackedLoadI16x4ZeroExtend
                | MachineSemanticKind::PackedWidenI16x4ToI32x4
        ) && declaration.memory == crate::MachineMemoryEffect::PackedUnary8To16BytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1]
            && encoded.external_operand_writes.is_empty()
            && positional_roster(constraint, 2, 2)
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::PackedUnary16To8BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            declaration.semantic,
            MachineSemanticKind::PackedNarrowI16x8ToU8x8Saturating
                | MachineSemanticKind::PackedNarrowI32x4ToI16x4Saturating
        ) && declaration.memory == crate::MachineMemoryEffect::PackedUnary16To8BytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1]
            && encoded.external_operand_writes.is_empty()
            && positional_roster(constraint, 2, 2)
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::PackedUnary4To16BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            declaration.semantic,
            MachineSemanticKind::PackedWidenU8x4ToI16x8
                | MachineSemanticKind::PackedWidenDupU8x4ToI16x8
        ) && declaration.memory == crate::MachineMemoryEffect::PackedUnary4To16BytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1]
            && encoded.external_operand_writes.is_empty()
            && positional_roster(constraint, 2, 2)
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::PackedUnary16To4BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::PackedNarrowI16x8ToU8x4Saturating
            && declaration.memory == crate::MachineMemoryEffect::PackedUnary16To4BytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1]
            && encoded.external_operand_writes.is_empty()
            && positional_roster(constraint, 2, 2)
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::PackedUnary16To4BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            declaration.semantic,
            MachineSemanticKind::PackedMovemaskU8x16
                | MachineSemanticKind::PackedMovemaskU32x4
                | MachineSemanticKind::PackedMovemaskU64x2
        ) && declaration.memory == crate::MachineMemoryEffect::PackedUnary16To4BytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1]
            && encoded.external_operand_writes == [2]
            && positional_roster(constraint, 2, 3)
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            (declaration.semantic, byte_count),
            (MachineSemanticKind::PackedLoad256, 32)
                | (MachineSemanticKind::PackedLoad128, 16)
                | (MachineSemanticKind::PackedBroadcastLoad128To256, 16)
                | (MachineSemanticKind::PackedBroadcastLoad64To256, 8)
                | (MachineSemanticKind::PackedLoad64ZeroExtend, 8)
                | (MachineSemanticKind::PackedLoad32ZeroExtend, 4)
        ) && declaration.memory == crate::MachineMemoryEffect::PackedVectorLoadBytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0]
            && encoded.external_operand_writes == [1]
            && constraint.operands.len() == 2
            && constraint.operands[0].operand == 0
            && constraint.operands[0].access == register_model::RegisterOperandAccess::Use
            && constraint.operands[0].fixed_view.is_none()
            && constraint.operands[0].tied_to.is_none()
            && !constraint.operands[0].early_clobber
            && constraint.operands[1].operand == 1
            && constraint.operands[1].access == register_model::RegisterOperandAccess::Def
            && constraint.operands[1].fixed_view.is_none()
            && constraint.operands[1].tied_to.is_none()
            && !constraint.operands[1].early_clobber
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            (declaration.semantic, byte_count),
            (MachineSemanticKind::PackedLoad32ZeroExtendIndexed, 4)
                | (MachineSemanticKind::PackedLoad128Indexed, 16)
        ) && declaration.memory == crate::MachineMemoryEffect::PackedVectorLoadBytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1]
            && encoded.external_operand_writes == [2]
            && constraint.operands.len() == 3
            && constraint.operands[0].operand == 0
            && constraint.operands[0].access == register_model::RegisterOperandAccess::Use
            && constraint.operands[0].fixed_view.is_none()
            && constraint.operands[0].tied_to.is_none()
            && !constraint.operands[0].early_clobber
            && constraint.operands[1].operand == 1
            && constraint.operands[1].access == register_model::RegisterOperandAccess::Use
            && constraint.operands[1].fixed_view.is_none()
            && constraint.operands[1].tied_to.is_none()
            && !constraint.operands[1].early_clobber
            && constraint.operands[2].operand == 2
            && constraint.operands[2].access == register_model::RegisterOperandAccess::Def
            && constraint.operands[2].fixed_view.is_none()
            && constraint.operands[2].tied_to.is_none()
            && !constraint.operands[2].early_clobber
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 32,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::PackedLoad128Pair
            && declaration.memory == crate::MachineMemoryEffect::PackedVectorLoadBytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0]
            && encoded.external_operand_writes == [1, 2]
            && constraint.operands.len() == 3
            && constraint.operands[0].operand == 0
            && constraint.operands[0].access == register_model::RegisterOperandAccess::Use
            && constraint.operands[0].fixed_view.is_none()
            && constraint.operands[0].tied_to.is_none()
            && !constraint.operands[0].early_clobber
            && constraint.operands[1].operand == 1
            && constraint.operands[1].access == register_model::RegisterOperandAccess::Def
            && constraint.operands[1].fixed_view.is_none()
            && constraint.operands[1].tied_to.is_none()
            && !constraint.operands[1].early_clobber
            && constraint.operands[2].operand == 2
            && constraint.operands[2].access == register_model::RegisterOperandAccess::Def
            && constraint.operands[2].fixed_view.is_none()
            && constraint.operands[2].tied_to.is_none()
            && !constraint.operands[2].early_clobber
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            (declaration.semantic, byte_count),
            (MachineSemanticKind::PackedDeinterleave3U8x16MemToRegs, 48)
                | (MachineSemanticKind::PackedDeinterleave4U8x16MemToRegs, 64)
        ) && declaration.memory == crate::MachineMemoryEffect::PackedVectorLoadBytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0]
            && {
                let outs = match declaration.semantic {
                    MachineSemanticKind::PackedDeinterleave3U8x16MemToRegs => 3usize,
                    _ => 4usize,
                };
                encoded.external_operand_writes.len() == outs
                    && encoded
                        .external_operand_writes
                        .iter()
                        .enumerate()
                        .all(|(i, &op)| op == (i + 1) as u16)
                    && constraint.operands.len() == 1 + outs
                    && constraint.operands[0].operand == 0
                    && constraint.operands[0].access == register_model::RegisterOperandAccess::Use
                    && constraint.operands[0].fixed_view.is_none()
                    && constraint.operands[0].tied_to.is_none()
                    && !constraint.operands[0].early_clobber
                    && constraint.operands[1..].iter().enumerate().all(|(i, op)| {
                        op.operand == (i + 1) as u16
                            && op.access == register_model::RegisterOperandAccess::Def
                            && op.fixed_view.is_none()
                            && op.tied_to.is_none()
                            && op.early_clobber
                    })
                    && implicit_roster_matches(encoded, constraint)
            } =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            (declaration.semantic, byte_count),
            (MachineSemanticKind::PackedStore256, 32)
                | (MachineSemanticKind::PackedStore128, 16)
                | (MachineSemanticKind::PackedStore64, 8)
                | (MachineSemanticKind::PackedStore32, 4)
        ) && declaration.memory == crate::MachineMemoryEffect::PackedVectorStoreBytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1]
            && encoded.external_operand_writes.is_empty()
            && positional_roster(constraint, 2, 2)
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            (declaration.semantic, byte_count),
            (MachineSemanticKind::PackedStore32Indexed, 4)
                | (MachineSemanticKind::PackedStore128Indexed, 16)
                | (MachineSemanticKind::PackedStore128Pair, 32)
        ) && declaration.memory == crate::MachineMemoryEffect::PackedVectorStoreBytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1, 2]
            && encoded.external_operand_writes.is_empty()
            && positional_roster(constraint, 3, 3)
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            (declaration.semantic, byte_count),
            (MachineSemanticKind::PackedInterleave3U8x16RegsToMem, 48)
                | (MachineSemanticKind::PackedInterleave4U8x16RegsToMem, 64)
                | (MachineSemanticKind::PackedInterleave4U8x8RegsToMem, 32)
        ) && declaration.memory == crate::MachineMemoryEffect::PackedVectorStoreBytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && {
                let total = match declaration.semantic {
                    MachineSemanticKind::PackedInterleave3U8x16RegsToMem => 4usize,
                    _ => 5usize,
                };
                encoded.external_operand_reads.len() == total
                    && encoded
                        .external_operand_reads
                        .iter()
                        .enumerate()
                        .all(|(i, &op)| op == i as u16)
                    && encoded.external_operand_writes.is_empty()
                    && positional_roster(constraint, total, total)
                    && implicit_roster_matches(encoded, constraint)
            } =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::CopyBytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
                count_operand: 2,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            declaration.semantic,
            MachineSemanticKind::CopyBytes | MachineSemanticKind::StreamingCopy
        ) && declaration.memory == crate::MachineMemoryEffect::CopyBytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1, 2]
            && encoded.external_operand_writes == [3, 4]
            && positional_roster(constraint, 3, 5)
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::ZeroBytesV1 {
                destination_pointer_operand: 0,
                count_operand: 1,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::ZeroBytes
            && declaration.memory == crate::MachineMemoryEffect::ZeroBytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1]
            && encoded.external_operand_writes == [2]
            && positional_roster(constraint, 2, 3)
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::ReadEncodedScalarV1 {
                pointer_operand: 0,
                codec_operand: 1,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::LoadEncodedScalar
            && declaration.memory == crate::MachineMemoryEffect::ReadEncodedScalarV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1]
            && encoded.external_operand_writes == [2, 3, 4, 5]
            && encoded_scalar_constraint(constraint, 2) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::WriteEncodedScalarV1 {
                pointer_operand: 0,
                codec_operand: 1,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::StoreEncodedScalar
            && declaration.memory == crate::MachineMemoryEffect::WriteEncodedScalarV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1, 2]
            && encoded.external_operand_writes == [3, 4, 5]
            && encoded_scalar_constraint(constraint, 3) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::ScanByteSequenceV1 {
                base_pointer_operand: 0,
                count_operand: 1,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::ScanByteSequence
            && declaration.memory == crate::MachineMemoryEffect::ScanByteSequenceV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1]
            && encoded.external_operand_writes == [2, 3, 4]
            && positional_roster(constraint, 2, 5)
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        (
            MachineEncodedMemoryEffect::CompareByteSequencesV1 {
                left_base_operand: 0,
                left_count_operand: 1,
                right_base_operand: 2,
                right_count_operand: 3,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::CompareByteSequences
            && declaration.memory == CompareByteSequencesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1, 2, 3]
            && encoded.external_operand_writes == [4, 5, 6, 7]
            && positional_roster(constraint, 4, 8)
            && implicit_roster_matches(encoded, constraint) =>
        {
            true
        }
        _ => false,
    }
}
