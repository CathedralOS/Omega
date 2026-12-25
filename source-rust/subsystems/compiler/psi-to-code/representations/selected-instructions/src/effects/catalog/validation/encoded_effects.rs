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
        #[allow(clippy::wildcard_enum_match_arm)]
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
                _ => unreachable!(),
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
    #[allow(clippy::wildcard_enum_match_arm)]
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
        _ => {}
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
    if matches!(
        declaration.semantic,
        MachineSemanticKind::PackedAddI16x8
            | MachineSemanticKind::PackedSubI16x8
            | MachineSemanticKind::PackedShuffleI16x8
            | MachineSemanticKind::PackedShuffleGeneralI16x8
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
    ) && (declaration.memory != crate::MachineMemoryEffect::PackedBinary16BytesV1
        || !matches!(
            encoded.memory,
            MachineEncodedMemoryEffect::PackedBinary16BytesV1 { .. }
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
        MachineSemanticKind::PackedFmaF32x4
            | MachineSemanticKind::PackedSha256Rounds2
            | MachineSemanticKind::PackedFmaF64x2
            | MachineSemanticKind::PackedBitSelectF32x4
            | MachineSemanticKind::PackedTableLookup2U8x16
    ) && (declaration.memory != crate::MachineMemoryEffect::PackedTernary16BytesV1
        || !matches!(
            encoded.memory,
            MachineEncodedMemoryEffect::PackedTernary16BytesV1 { .. }
        )
        || declaration.call != crate::MachineCallEffect::NoneV1
        || !constraint.implicit_uses.is_empty()
        || !constraint.implicit_defs.is_empty()
        || constraint.clobbers.is_empty())
    {
        return Err(());
    }
    // Subset dispatch over the 600+ variant ISA `MachineSemanticKind` catalog for packed unary memory forms.
    #[allow(clippy::wildcard_enum_match_arm)]
    let expected_unary_memory = match declaration.semantic {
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
        | MachineSemanticKind::PackedWidenHighI16x8ToI32x4 => {
            Some(crate::MachineMemoryEffect::PackedUnary16To16BytesV1)
        }
        MachineSemanticKind::PackedWidenU8x8ToI16x8
        | MachineSemanticKind::PackedLoadI16x4ZeroExtend
        | MachineSemanticKind::PackedWidenI16x4ToI32x4 => {
            Some(crate::MachineMemoryEffect::PackedUnary8To16BytesV1)
        }
        MachineSemanticKind::PackedNarrowI16x8ToU8x8Saturating
        | MachineSemanticKind::PackedNarrowI32x4ToI16x4Saturating => {
            Some(crate::MachineMemoryEffect::PackedUnary16To8BytesV1)
        }
        MachineSemanticKind::PackedWidenU8x4ToI16x8
        | MachineSemanticKind::PackedWidenDupU8x4ToI16x8 => {
            Some(crate::MachineMemoryEffect::PackedUnary4To16BytesV1)
        }
        MachineSemanticKind::PackedNarrowI16x8ToU8x4Saturating
        | MachineSemanticKind::PackedMovemaskU8x16
        | MachineSemanticKind::PackedMovemaskU32x4
        | MachineSemanticKind::PackedMovemaskU64x2 => {
            Some(crate::MachineMemoryEffect::PackedUnary16To4BytesV1)
        }
        _ => None,
    };
    if let Some(expected_memory) = expected_unary_memory {
        let encoded_matches = matches!(
            (declaration.semantic, encoded.memory),
            (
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
                    | MachineSemanticKind::PackedWidenHighI16x8ToI32x4,
                MachineEncodedMemoryEffect::PackedUnary16To16BytesV1 { .. },
            ) | (
                MachineSemanticKind::PackedWidenU8x8ToI16x8
                    | MachineSemanticKind::PackedLoadI16x4ZeroExtend
                    | MachineSemanticKind::PackedWidenI16x4ToI32x4,
                MachineEncodedMemoryEffect::PackedUnary8To16BytesV1 { .. },
            ) | (
                MachineSemanticKind::PackedNarrowI16x8ToU8x8Saturating
                    | MachineSemanticKind::PackedNarrowI32x4ToI16x4Saturating,
                MachineEncodedMemoryEffect::PackedUnary16To8BytesV1 { .. },
            ) | (
                MachineSemanticKind::PackedWidenU8x4ToI16x8
                    | MachineSemanticKind::PackedWidenDupU8x4ToI16x8,
                MachineEncodedMemoryEffect::PackedUnary4To16BytesV1 { .. },
            ) | (
                MachineSemanticKind::PackedNarrowI16x8ToU8x4Saturating
                    | MachineSemanticKind::PackedMovemaskU8x16
                    | MachineSemanticKind::PackedMovemaskU32x4
                    | MachineSemanticKind::PackedMovemaskU64x2,
                MachineEncodedMemoryEffect::PackedUnary16To4BytesV1 { .. },
            )
        );
        if declaration.memory != expected_memory
            || !encoded_matches
            || declaration.call != crate::MachineCallEffect::NoneV1
            || !constraint.implicit_uses.is_empty()
            || !constraint.implicit_defs.is_empty()
            || constraint.clobbers.is_empty()
        {
            return Err(());
        }
    }
    // Subset dispatch over the 600+ variant ISA `MachineSemanticKind` catalog for packed vector load/store forms.
    #[allow(clippy::wildcard_enum_match_arm)]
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
        _ => None,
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
