// Hosted I/O, packed vector, byte-sequence, and encoded-scalar memory/stack/trap validation.

#![deny(clippy::wildcard_enum_match_arm)]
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
            MachineEncodedMemoryEffect::PackedBinary16BytesV1 {
                left_pointer_operand: 0,
                right_pointer_operand: 1,
                destination_pointer_operand: 2,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            declaration.semantic,
            packed_binary_without_register_write!()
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
            packed_ternary_without_dot_product!() | packed_dot_product!()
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
        ) if matches!(declaration.semantic, packed_unary_16_to_16!())
            && declaration.memory == crate::MachineMemoryEffect::PackedUnary16To16BytesV1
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
            (MachineSemanticKind::PackedLoad512, 64)
                | (MachineSemanticKind::PackedLoad256, 32)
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
                | (MachineSemanticKind::PackedLoad32ScaledIndexed, 4)
                | (MachineSemanticKind::PackedLoad64ZeroExtendIndexed, 8)
                | (MachineSemanticKind::PackedLoad128Indexed, 16)
                | (MachineSemanticKind::PackedLoad256Indexed, 32)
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
                let outs = if declaration.semantic
                    == MachineSemanticKind::PackedDeinterleave3U8x16MemToRegs
                {
                    3usize
                } else {
                    4usize
                };
                encoded.external_operand_writes.len() == outs
                    && encoded.external_operand_writes.iter().enumerate().all(
                        |(write_index, &operand_index)| operand_index == (write_index + 1) as u16,
                    )
                    && constraint.operands.len() == 1 + outs
                    && constraint.operands[0].operand == 0
                    && constraint.operands[0].access == register_model::RegisterOperandAccess::Use
                    && constraint.operands[0].fixed_view.is_none()
                    && constraint.operands[0].tied_to.is_none()
                    && !constraint.operands[0].early_clobber
                    && constraint.operands[1..]
                        .iter()
                        .enumerate()
                        .all(|(output_index, operand)| {
                            operand.operand == (output_index + 1) as u16
                                && operand.access == register_model::RegisterOperandAccess::Def
                                && operand.fixed_view.is_none()
                                && operand.tied_to.is_none()
                                && operand.early_clobber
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
            (MachineSemanticKind::PackedStore512, 64)
                | (MachineSemanticKind::PackedStore256, 32)
                | (MachineSemanticKind::PackedStore128, 16)
                | (MachineSemanticKind::PackedStore128Streaming, 16)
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
                | (MachineSemanticKind::PackedStore256Indexed, 32)
                | (MachineSemanticKind::PackedStore64Indexed, 8)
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
                let total = if declaration.semantic
                    == MachineSemanticKind::PackedInterleave3U8x16RegsToMem
                {
                    4usize
                } else {
                    5usize
                };
                encoded.external_operand_reads.len() == total
                    && encoded
                        .external_operand_reads
                        .iter()
                        .enumerate()
                        .all(|(read_index, &operand_index)| operand_index == read_index as u16)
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
            MachineSemanticKind::CopyBytes
                | MachineSemanticKind::VectorCopyBytes
                | MachineSemanticKind::StreamingCopy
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
        ) if matches!(
            declaration.semantic,
            MachineSemanticKind::ZeroBytes | MachineSemanticKind::VectorZeroBytes
        ) && declaration.memory == crate::MachineMemoryEffect::ZeroBytesV1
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
