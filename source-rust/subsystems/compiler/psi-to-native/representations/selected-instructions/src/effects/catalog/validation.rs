/*
  Admission validation (`validate_declaration`) for one `MachineEffectCatalog`
  declaration against its target register constraint and ISA encodings.
  `validate_machine_effect_catalog` in `catalog.rs` calls it for every row, and
  `validate_isa_machine_effect_catalog` there admits a separately supplied catalog.
*/

#[cfg(test)]
use register_model::RegisterOperandAccess;
use register_model::{RegisterInstructionConstraint, RegisterOperandConstraint};

#[cfg(test)]
mod atomic_tests;
#[cfg(test)]
mod float_result_policy_tests;
#[cfg(test)]
mod tests;

use super::{
    MachineAlternativeApplicability, MachineBarrier, MachineEffectCatalogValidationError,
    MachineEffectDeclaration, MachineEncodedControlEffect, MachineEncodedEffects,
    MachineEncodedMemoryEffect, MachineEncodedStackEffect, MachineEncodedTrapBehavior,
    MachineSemanticKind, MachineSizeKnowledge,
};

mod applicability;
mod declaration;
mod encoded_effects;
mod encoded_memory;
mod encoded_packed_memory;

use applicability::validate_applicability;
use declaration::{validate_declaration_header, validate_size_knowledge};
use encoded_effects::validate_encoded_effects;

fn has_policy_trap(semantic: MachineSemanticKind) -> bool {
    matches!(semantic, MachineSemanticKind::TrappingInteger(_))
        || matches!(semantic, MachineSemanticKind::FloatResultPolicy(form) if form.can_trap())
        || matches!(
            semantic,
            MachineSemanticKind::NearestIeeeFloatArithmetic(crate::IeeeFloatArithmeticForm {
                operation: crate::IeeeFloatArithmeticOperation::TruncateToInteger {
                    domain: crate::IeeeFloatToIntegerDomain::Trapping,
                    ..
                },
                ..
            })
        )
}

fn touches_external_state(semantic: MachineSemanticKind) -> bool {
    matches!(
        semantic,
        MachineSemanticKind::SaveFloatingControl
            | MachineSemanticKind::RestoreFloatingControl
            | MachineSemanticKind::PortWrite
            | MachineSemanticKind::SystemRegisterRead
            | MachineSemanticKind::SystemRegisterWrite
            | MachineSemanticKind::GlobalDescriptorTableLoad
            | MachineSemanticKind::GlobalDescriptorTableStore
            | MachineSemanticKind::TaskRegisterActivate
            | MachineSemanticKind::InstalledInterruptCpuCheck
            | MachineSemanticKind::InstalledInterruptTaskCommit
            | MachineSemanticKind::InstalledInterruptTablePublication
            | MachineSemanticKind::TaskRegisterRead
            | MachineSemanticKind::CodeSegmentReload
            | MachineSemanticKind::DataSegmentReload
            | MachineSemanticKind::SegmentSelectorRead
            | MachineSemanticKind::ControlRegisterRead
            | MachineSemanticKind::ControlRegisterWrite
            | MachineSemanticKind::PortRegisterRead
            | MachineSemanticKind::PortRegisterWrite
            | MachineSemanticKind::ModelSpecificRead
            | MachineSemanticKind::ModelSpecificWrite
            | MachineSemanticKind::ProcessorHalt
            | MachineSemanticKind::InterruptControl
            | MachineSemanticKind::MemoryFence
            | MachineSemanticKind::AtomicFence
            | MachineSemanticKind::AtomicAccess(_)
            | MachineSemanticKind::AccessorScalarAccess(_)
    )
}

fn positional_roster(
    constraint: &RegisterInstructionConstraint,
    inputs: usize,
    total: usize,
) -> bool {
    constraint.operands.len() == total
        && constraint
            .operands
            .iter()
            .enumerate()
            .all(|(position, operand)| {
                operand.operand as usize == position
                    && operand.access
                        == if position < inputs {
                            register_model::RegisterOperandAccess::Use
                        } else {
                            register_model::RegisterOperandAccess::Def
                        }
                    && operand.early_clobber == (position >= inputs)
                    && operand.fixed_view.is_none()
                    && operand.tied_to.is_none()
            })
}

fn encoded_scalar_constraint(constraint: &RegisterInstructionConstraint, inputs: usize) -> bool {
    constraint.implicit_uses.is_empty()
        && constraint.implicit_defs.is_empty()
        && !constraint.clobbers.is_empty()
        && positional_roster(constraint, inputs, 6)
}

fn implicit_roster_matches(
    encoded: &MachineEncodedEffects,
    constraint: &RegisterInstructionConstraint,
) -> bool {
    encoded.implicit_unit_uses == constraint.implicit_uses
        && encoded.implicit_unit_defs == constraint.implicit_defs
        && encoded.implicit_unit_clobbers == constraint.clobbers
}

fn call_roster_matches(
    encoded: &MachineEncodedEffects,
    constraint: &RegisterInstructionConstraint,
    arguments: &[RegisterOperandConstraint],
    results: &[RegisterOperandConstraint],
) -> bool {
    encoded
        .external_operand_reads
        .iter()
        .copied()
        .eq(arguments.iter().map(|operand| operand.operand))
        && encoded
            .external_operand_writes
            .iter()
            .copied()
            .eq(results.iter().map(|operand| operand.operand))
        && implicit_roster_matches(encoded, constraint)
}

pub(super) fn validate_declaration(
    architecture: target::Architecture,
    constraint: &RegisterInstructionConstraint,
    declaration: &MachineEffectDeclaration,
) -> Result<(), MachineEffectCatalogValidationError> {
    let semantic = declaration.semantic;
    validate_declaration_header(architecture, constraint, declaration)?;
    let expected_barrier = if has_policy_trap(semantic)
        || matches!(
            semantic,
            MachineSemanticKind::HostedReadByte
                | MachineSemanticKind::HostedWriteByteI32
                | MachineSemanticKind::HostedExitProcessI32
        )
        || touches_external_state(semantic)
    {
        MachineBarrier::ExternalEffect
    } else if matches!(
        semantic,
        MachineSemanticKind::Crash
            | MachineSemanticKind::PrivilegedCrash
            | MachineSemanticKind::ConditionalBranchNonZero
            | MachineSemanticKind::Jump
            | MachineSemanticKind::ConditionalBranchU64LessThan
            | MachineSemanticKind::ConditionalBranchI64LessThan
            | MachineSemanticKind::ReturnScalar
            | MachineSemanticKind::ReturnAggregate
            | MachineSemanticKind::ReturnUnit
    ) {
        MachineBarrier::ControlFlow
    } else if matches!(
        semantic,
        MachineSemanticKind::CallScalar
            | MachineSemanticKind::InvokeNoNormal
            | MachineSemanticKind::CallUnit
            | MachineSemanticKind::CallAggregate
            | MachineSemanticKind::NormalizedForeignCall
    ) {
        MachineBarrier::Call
    } else {
        MachineBarrier::None
    };
    if declaration.barrier != expected_barrier {
        return Err(MachineEffectCatalogValidationError::BarrierMismatch(
            semantic,
        ));
    }
    let temporary_stack = architecture == target::Architecture::X86_64
        && (matches!(
            semantic,
            MachineSemanticKind::SystemRegisterRead | MachineSemanticKind::SystemRegisterWrite
        ) || matches!(semantic, MachineSemanticKind::NearestIeeeFloatArithmetic(form) if form.operation.rounding_direction().is_some()));
    if semantic == MachineSemanticKind::PortWrite
        && (architecture != target::Architecture::X86_64
            || !constraint.operands.is_empty()
            || !constraint.implicit_uses.is_empty()
            || !constraint.implicit_defs.is_empty())
    {
        return Err(MachineEffectCatalogValidationError::InvalidEncodedEffects(
            semantic,
        ));
    }
    if semantic == MachineSemanticKind::AtomicFence
        && (!constraint.operands.is_empty()
            || !constraint.implicit_uses.is_empty()
            || !constraint.implicit_defs.is_empty()
            || !constraint.clobbers.is_empty()
            || declaration.alternatives.iter().any(|alternative| {
                alternative.encoded != crate::MachineEncodedEffects::atomic_fence_v1()
            }))
    {
        return Err(MachineEffectCatalogValidationError::BarrierMismatch(
            semantic,
        ));
    }
    if semantic == MachineSemanticKind::MemoryFence
        && (!constraint.operands.is_empty()
            || !constraint.implicit_uses.is_empty()
            || !constraint.implicit_defs.is_empty()
            || !constraint.clobbers.is_empty()
            || declaration.alternatives.iter().any(|alternative| {
                alternative.encoded != crate::MachineEncodedEffects::catalog_fence_v1()
            }))
    {
        return Err(MachineEffectCatalogValidationError::BarrierMismatch(
            semantic,
        ));
    }
    let table_call = semantic == MachineSemanticKind::NormalizedForeignCall
        && !declaration.alternatives.is_empty()
        && declaration.alternatives.iter().all(|alternative| {
            alternative.encoded.control == MachineEncodedControlEffect::IndirectExternalCallV1
                && matches!(
                    alternative.encoded.memory,
                    MachineEncodedMemoryEffect::ReadTableFieldV1 { .. }
                )
        });
    let callback_writes = semantic == MachineSemanticKind::NormalizedForeignCall
        && !declaration.alternatives.is_empty()
        && declaration.alternatives.iter().all(|alternative| {
            alternative.encoded.memory
                == MachineEncodedMemoryEffect::PrivateCallbackMaterializationV1
        });
    let expected_memory = match semantic {
        _ if callback_writes => crate::MachineMemoryEffect::PrivateCallbackMaterializationV1,
        _ if table_call => crate::MachineMemoryEffect::ReadPointerV1,
        _ if temporary_stack => crate::MachineMemoryEffect::TemporaryStackStorageV1,
        MachineSemanticKind::GlobalDescriptorTableLoad => crate::MachineMemoryEffect::ReadPointerV1,
        MachineSemanticKind::GlobalDescriptorTableStore => WritePointerV1,
        MachineSemanticKind::InstalledInterruptCpuCheck => {
            crate::MachineMemoryEffect::InstalledInterruptCpuCheckV1
        }
        MachineSemanticKind::InstalledInterruptTaskCommit => {
            crate::MachineMemoryEffect::InstalledInterruptTaskCommitV1
        }
        MachineSemanticKind::InstalledInterruptTablePublication => {
            crate::MachineMemoryEffect::InstalledInterruptTablePublicationV1
        }
        MachineSemanticKind::TaskRegisterActivate => {
            crate::MachineMemoryEffect::TaskRegisterActivationV1
        }
        MachineSemanticKind::CodeSegmentReload | MachineSemanticKind::DataSegmentReload => {
            crate::MachineMemoryEffect::SegmentDescriptorReloadV1
        }
        MachineSemanticKind::MemoryFence => crate::MachineMemoryEffect::CatalogFenceV1,
        MachineSemanticKind::AtomicFence => crate::MachineMemoryEffect::AtomicFenceV1,
        MachineSemanticKind::AtomicAccess(_) => crate::MachineMemoryEffect::AtomicPointerV1,
        MachineSemanticKind::AccessorScalarAccess(form) => {
            if form.write {
                WritePointerV1
            } else {
                crate::MachineMemoryEffect::ReadPointerV1
            }
        }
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
        | MachineSemanticKind::PackedAbsDiffI16x8
        | MachineSemanticKind::PackedMulI16x8
        | MachineSemanticKind::PackedTblU8x16
        | MachineSemanticKind::PackedBitOrU8x16
        | MachineSemanticKind::PackedMulI32x4
        | MachineSemanticKind::PackedSubI32x4
        | MachineSemanticKind::PackedPackI32x4PairToI16x8Saturating
        | MachineSemanticKind::PackedConcatU8x8
        | MachineSemanticKind::PackedInterleaveRgBToRgba32
        | MachineSemanticKind::PackedNarrowPairI16x8ToU8x16Saturating => {
            crate::MachineMemoryEffect::PackedBinary16BytesV1
        }
        MachineSemanticKind::PackedShiftRightArithmeticI16x8
        | MachineSemanticKind::PackedShiftRightArithmeticI32x4
        | MachineSemanticKind::PackedRoundingShiftRightArithmeticI32x4
        | MachineSemanticKind::PackedAbsI16x8
        | MachineSemanticKind::PackedRgb24ToRgba16
        | MachineSemanticKind::PackedRgbaToRgb24_16
        | MachineSemanticKind::PackedRgb24ToRgba64
        | MachineSemanticKind::PackedRgbaToRgb24_64
        | MachineSemanticKind::PackedWidenLowI16x8ToI32x4
        | MachineSemanticKind::PackedWidenHighI16x8ToI32x4 => {
            crate::MachineMemoryEffect::PackedUnary16To16BytesV1
        }
        MachineSemanticKind::PackedWidenU8x8ToI16x8
        | MachineSemanticKind::PackedLoadI16x4ZeroExtend
        | MachineSemanticKind::PackedWidenI16x4ToI32x4 => {
            crate::MachineMemoryEffect::PackedUnary8To16BytesV1
        }
        MachineSemanticKind::PackedNarrowI16x8ToU8x8Saturating
        | MachineSemanticKind::PackedNarrowI32x4ToI16x4Saturating => {
            crate::MachineMemoryEffect::PackedUnary16To8BytesV1
        }
        MachineSemanticKind::PackedWidenU8x4ToI16x8
        | MachineSemanticKind::PackedWidenDupU8x4ToI16x8 => {
            crate::MachineMemoryEffect::PackedUnary4To16BytesV1
        }
        MachineSemanticKind::PackedNarrowI16x8ToU8x4Saturating => {
            crate::MachineMemoryEffect::PackedUnary16To4BytesV1
        }
        MachineSemanticKind::PackedLoad128
        | MachineSemanticKind::PackedLoad64ZeroExtend
        | MachineSemanticKind::PackedLoad32ZeroExtend => {
            crate::MachineMemoryEffect::PackedVectorLoadBytesV1
        }
        MachineSemanticKind::PackedStore128
        | MachineSemanticKind::PackedStore64
        | MachineSemanticKind::PackedStore32
        | MachineSemanticKind::PackedInterleaveRgBToRgba32Reg => {
            crate::MachineMemoryEffect::PackedVectorStoreBytesV1
        }
        MachineSemanticKind::CopyBytes => crate::MachineMemoryEffect::CopyBytesV1,
        MachineSemanticKind::ZeroBytes => crate::MachineMemoryEffect::ZeroBytesV1,
        MachineSemanticKind::ScanByteSequence => crate::MachineMemoryEffect::ScanByteSequenceV1,
        MachineSemanticKind::LoadEncodedScalar => crate::MachineMemoryEffect::ReadEncodedScalarV1,
        MachineSemanticKind::StoreEncodedScalar => crate::MachineMemoryEffect::WriteEncodedScalarV1,
        MachineSemanticKind::CompareByteSequences => CompareByteSequencesV1,
        MachineSemanticKind::HostedReadByte => crate::MachineMemoryEffect::HostedReadByteV1,
        MachineSemanticKind::HostedWriteByteI32 => crate::MachineMemoryEffect::HostedWriteByteV1,
        MachineSemanticKind::Load8
        | MachineSemanticKind::Load16
        | MachineSemanticKind::Load32
        | MachineSemanticKind::Load64
        | MachineSemanticKind::Load8Indexed
        | MachineSemanticKind::Load16Indexed
        | MachineSemanticKind::Load32Indexed
        | MachineSemanticKind::Load64Indexed
        | MachineSemanticKind::LoadPacked3
        | MachineSemanticKind::LoadPacked5
        | MachineSemanticKind::LoadPacked6
        | MachineSemanticKind::LoadPacked7 => crate::MachineMemoryEffect::ReadPointerV1,
        MachineSemanticKind::Store64 | MachineSemanticKind::SaveFloatingControl => {
            crate::MachineMemoryEffect::WriteFrameStorageV1
        }
        MachineSemanticKind::RestoreFloatingControl => ReadFrameStorageV1,
        MachineSemanticKind::Store | MachineSemanticKind::StorePacked => WritePointerV1,
        _ => crate::MachineMemoryEffect::NoneV1,
    };
    if declaration.memory != expected_memory {
        return Err(MachineEffectCatalogValidationError::InvalidEncodedEffects(
            semantic,
        ));
    }
    let expected_trap = match semantic {
        _ if callback_writes => MayArchitecturalFaultV1,
        _ if table_call => MayArchitecturalFaultV1,
        _ if temporary_stack => MayArchitecturalFaultV1,
        MachineSemanticKind::PortWrite
        | MachineSemanticKind::SystemRegisterRead
        | MachineSemanticKind::SystemRegisterWrite
        | MachineSemanticKind::GlobalDescriptorTableLoad
        | MachineSemanticKind::GlobalDescriptorTableStore
        | MachineSemanticKind::TaskRegisterActivate
        | MachineSemanticKind::InstalledInterruptCpuCheck
        | MachineSemanticKind::InstalledInterruptTaskCommit
        | MachineSemanticKind::InstalledInterruptTablePublication
        | MachineSemanticKind::TaskRegisterRead
        | MachineSemanticKind::CodeSegmentReload
        | MachineSemanticKind::DataSegmentReload
        | MachineSemanticKind::SegmentSelectorRead
        | MachineSemanticKind::ControlRegisterRead
        | MachineSemanticKind::ControlRegisterWrite
        | MachineSemanticKind::PortRegisterRead
        | MachineSemanticKind::PortRegisterWrite
        | MachineSemanticKind::ModelSpecificRead
        | MachineSemanticKind::ModelSpecificWrite
        | MachineSemanticKind::ProcessorHalt
        | MachineSemanticKind::InterruptControl
        | MachineSemanticKind::AtomicAccess(_)
        | MachineSemanticKind::AccessorScalarAccess(_) => MayArchitecturalFaultV1,
        MachineSemanticKind::Crash => crate::MachineTrapBehavior::ExplicitCrashV1,
        MachineSemanticKind::PrivilegedCrash => MayArchitecturalFaultV1,
        semantic if has_policy_trap(semantic) => crate::MachineTrapBehavior::TrappingIntegerV1,
        MachineSemanticKind::HostedExitProcessI32 => HostedExitReturnedV1,
        MachineSemanticKind::HostedReadByte => crate::MachineTrapBehavior::HostedReadFailureV1,
        MachineSemanticKind::HostedWriteByteI32 => crate::MachineTrapBehavior::HostedWriteFailureV1,
        MachineSemanticKind::PackedAddI16x8
        | MachineSemanticKind::PackedSubI16x8
        | MachineSemanticKind::PackedShuffleI16x8
        | MachineSemanticKind::PackedShuffleGeneralI16x8
        | MachineSemanticKind::PackedShiftRightArithmeticI16x8
        | MachineSemanticKind::PackedWidenU8x8ToI16x8
        | MachineSemanticKind::PackedNarrowI16x8ToU8x8Saturating
        | MachineSemanticKind::PackedLoadI16x4ZeroExtend
        | MachineSemanticKind::PackedWidenU8x4ToI16x8
        | MachineSemanticKind::PackedNarrowI16x8ToU8x4Saturating
        | MachineSemanticKind::PackedAddU8x16
        | MachineSemanticKind::PackedMinI16x8
        | MachineSemanticKind::PackedCmpGtI16x8
        | MachineSemanticKind::PackedBitAndI16x8
        | MachineSemanticKind::PackedBitAndNotI16x8
        | MachineSemanticKind::PackedAddU32x4
        | MachineSemanticKind::PackedUdotU8x16ToU32x4
        | MachineSemanticKind::PackedBitXorU64x2
        | MachineSemanticKind::PackedClmulStepU64x2
        | MachineSemanticKind::PackedAbsDiffI16x8
        | MachineSemanticKind::PackedMulI16x8
        | MachineSemanticKind::PackedTblU8x16
        | MachineSemanticKind::PackedBitOrU8x16
        | MachineSemanticKind::PackedMulI32x4
        | MachineSemanticKind::PackedShiftRightArithmeticI32x4
        | MachineSemanticKind::PackedWidenI16x4ToI32x4
        | MachineSemanticKind::PackedNarrowI32x4ToI16x4Saturating
        | MachineSemanticKind::PackedSubI32x4
        | MachineSemanticKind::PackedPackI32x4PairToI16x8Saturating
        | MachineSemanticKind::PackedRgb24ToRgba16
        | MachineSemanticKind::PackedRgbaToRgb24_16
        | MachineSemanticKind::PackedConcatU8x8
        | MachineSemanticKind::PackedInterleaveRgBToRgba32
        | MachineSemanticKind::PackedNarrowPairI16x8ToU8x16Saturating
        | MachineSemanticKind::PackedRgb24ToRgba64
        | MachineSemanticKind::PackedRgbaToRgb24_64
        | MachineSemanticKind::PackedWidenDupU8x4ToI16x8
        | MachineSemanticKind::PackedRoundingShiftRightArithmeticI32x4
        | MachineSemanticKind::PackedWidenLowI16x8ToI32x4
        | MachineSemanticKind::PackedWidenHighI16x8ToI32x4
        | MachineSemanticKind::PackedInterleaveRgBToRgba32Reg
        | MachineSemanticKind::PackedAbsI16x8
        | MachineSemanticKind::PackedLoad128
        | MachineSemanticKind::PackedStore128
        | MachineSemanticKind::PackedLoad64ZeroExtend
        | MachineSemanticKind::PackedStore64
        | MachineSemanticKind::PackedLoad32ZeroExtend
        | MachineSemanticKind::PackedStore32
        | MachineSemanticKind::CopyBytes
        | MachineSemanticKind::ZeroBytes
        | MachineSemanticKind::ScanByteSequence
        | MachineSemanticKind::LoadEncodedScalar
        | MachineSemanticKind::StoreEncodedScalar
        | MachineSemanticKind::CompareByteSequences
        | MachineSemanticKind::Load8
        | MachineSemanticKind::Load16
        | MachineSemanticKind::Load32
        | MachineSemanticKind::Load64
        | MachineSemanticKind::Load8Indexed
        | MachineSemanticKind::Load16Indexed
        | MachineSemanticKind::Load32Indexed
        | MachineSemanticKind::Load64Indexed
        | MachineSemanticKind::LoadPacked3
        | MachineSemanticKind::LoadPacked5
        | MachineSemanticKind::LoadPacked6
        | MachineSemanticKind::LoadPacked7
        | MachineSemanticKind::Store
        | MachineSemanticKind::StorePacked
        | MachineSemanticKind::Store64
        | MachineSemanticKind::SaveFloatingControl
        | MachineSemanticKind::RestoreFloatingControl => MayArchitecturalFaultV1,
        _ => crate::MachineTrapBehavior::NeverV1,
    };
    if declaration.trap != expected_trap {
        return Err(MachineEffectCatalogValidationError::InvalidEncodedEffects(
            semantic,
        ));
    }
    if declaration.cleanup != crate::MachineCleanupEffect::NoneV1 {
        return Err(MachineEffectCatalogValidationError::InvalidEncodedEffects(
            semantic,
        ));
    }
    match (semantic, declaration.call) {
        (
            MachineSemanticKind::InvokeNoNormal,
            crate::MachineCallEffect::InternalNoNormalV1 {
                pre_call_stack_alignment,
            },
        ) if pre_call_stack_alignment.is_power_of_two() && constraint.key.family == Call => {}
        (MachineSemanticKind::InvokeNoNormal, _) => {
            return Err(MachineEffectCatalogValidationError::InvalidEncodedEffects(
                semantic,
            ));
        }
        (
            MachineSemanticKind::CallScalar
            | MachineSemanticKind::CallUnit
            | MachineSemanticKind::CallAggregate,
            crate::MachineCallEffect::InternalNormalReturnV1 {
                pre_call_stack_alignment,
            },
        ) if pre_call_stack_alignment.is_power_of_two() => {}
        (
            MachineSemanticKind::CallScalar
            | MachineSemanticKind::CallUnit
            | MachineSemanticKind::CallAggregate,
            _,
        ) => {
            return Err(MachineEffectCatalogValidationError::InvalidEncodedEffects(
                semantic,
            ));
        }
        (
            MachineSemanticKind::NormalizedForeignCall,
            crate::MachineCallEffect::ExternalNormalReturnV1 {
                pre_call_stack_alignment,
            },
        ) if pre_call_stack_alignment.is_power_of_two() && constraint.key.family == Call => {}
        (MachineSemanticKind::NormalizedForeignCall, SupervisorNormalReturnV1)
            if constraint.key.family == register_model::RegisterConstraintFamily::SystemCall => {}
        (MachineSemanticKind::NormalizedForeignCall, _) => {
            return Err(MachineEffectCatalogValidationError::InvalidEncodedEffects(
                semantic,
            ));
        }
        (_, crate::MachineCallEffect::NoneV1) => {}
        _ => {
            return Err(MachineEffectCatalogValidationError::InvalidEncodedEffects(
                semantic,
            ));
        }
    }
    if declaration.alternatives.is_empty() {
        return Err(MachineEffectCatalogValidationError::EmptyAlternatives(
            semantic,
        ));
    }
    if declaration
        .alternatives
        .windows(2)
        .any(|pair| pair[0].key >= pair[1].key)
    {
        return Err(MachineEffectCatalogValidationError::NonCanonicalAlternatives(semantic));
    }
    let expected_family = semantic.into();
    for alternative in &declaration.alternatives {
        if alternative.key.family != expected_family {
            return Err(MachineEffectCatalogValidationError::AlternativeFamilyMismatch(semantic));
        }
        validate_applicability(constraint, alternative.applicability).map_err(|()| {
            MachineEffectCatalogValidationError::InvalidAlternativeApplicability(semantic)
        })?;
        validate_encoded_effects(
            architecture,
            constraint,
            declaration,
            alternative.applicability,
            &alternative.encoded,
        )
        .map_err(|()| MachineEffectCatalogValidationError::InvalidEncodedEffects(semantic))?;
        validate_size_knowledge(semantic, alternative.size)?;
    }
    Ok(())
}

fn validate_encoded_effects(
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
    match declaration.semantic {
        MachineSemanticKind::ReturnScalar
        | MachineSemanticKind::ReturnAggregate
        | MachineSemanticKind::ReturnUnit => contracted_reads.clear(),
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
        _ => encoded.implicit_unit_clobbers == constraint.clobbers,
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
        _ => encoded.implicit_unit_uses == constraint.implicit_uses,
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
            | MachineSemanticKind::PackedAbsDiffI16x8
            | MachineSemanticKind::PackedMulI16x8
            | MachineSemanticKind::PackedTblU8x16
            | MachineSemanticKind::PackedBitOrU8x16
            | MachineSemanticKind::PackedMulI32x4
            | MachineSemanticKind::PackedSubI32x4
            | MachineSemanticKind::PackedPackI32x4PairToI16x8Saturating
            | MachineSemanticKind::PackedConcatU8x8
            | MachineSemanticKind::PackedInterleaveRgBToRgba32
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
    let expected_unary_memory = match declaration.semantic {
        MachineSemanticKind::PackedShiftRightArithmeticI16x8
        | MachineSemanticKind::PackedShiftRightArithmeticI32x4
        | MachineSemanticKind::PackedAbsI16x8
        | MachineSemanticKind::PackedRgb24ToRgba16
        | MachineSemanticKind::PackedRgbaToRgb24_16 => {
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
        MachineSemanticKind::PackedWidenU8x4ToI16x8 => {
            Some(crate::MachineMemoryEffect::PackedUnary4To16BytesV1)
        }
        MachineSemanticKind::PackedNarrowI16x8ToU8x4Saturating => {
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
                    | MachineSemanticKind::PackedAbsI16x8
                    | MachineSemanticKind::PackedRgb24ToRgba16
                    | MachineSemanticKind::PackedRgbaToRgb24_16,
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
                MachineSemanticKind::PackedWidenU8x4ToI16x8,
                MachineEncodedMemoryEffect::PackedUnary4To16BytesV1 { .. },
            ) | (
                MachineSemanticKind::PackedNarrowI16x8ToU8x4Saturating,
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
    let expected_vec_mem = match declaration.semantic {
        MachineSemanticKind::PackedLoad128 => Some((
            crate::MachineMemoryEffect::PackedVectorLoadBytesV1,
            true,
            16_u16,
        )),
        MachineSemanticKind::PackedLoad64ZeroExtend => {
            Some((crate::MachineMemoryEffect::PackedVectorLoadBytesV1, true, 8))
        }
        MachineSemanticKind::PackedLoad32ZeroExtend => {
            Some((crate::MachineMemoryEffect::PackedVectorLoadBytesV1, true, 4))
        }
        MachineSemanticKind::PackedStore128 => Some((
            crate::MachineMemoryEffect::PackedVectorStoreBytesV1,
            false,
            16,
        )),
        MachineSemanticKind::PackedStore64 => Some((
            crate::MachineMemoryEffect::PackedVectorStoreBytesV1,
            false,
            8,
        )),
        MachineSemanticKind::PackedStore32 => Some((
            crate::MachineMemoryEffect::PackedVectorStoreBytesV1,
            false,
            4,
        )),
        MachineSemanticKind::PackedInterleaveRgBToRgba32Reg => Some((
            crate::MachineMemoryEffect::PackedVectorStoreBytesV1,
            false,
            32,
        )),
        _ => None,
    };
    if let Some((expected_memory, is_load, expected_bytes)) = expected_vec_mem {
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
            || !constraint.clobbers.is_empty()
        {
            return Err(());
        }
    }
    if declaration.semantic == MachineSemanticKind::CopyBytes
        && (declaration.memory != crate::MachineMemoryEffect::CopyBytesV1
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
    if declaration.semantic == MachineSemanticKind::ZeroBytes
        && (declaration.memory != crate::MachineMemoryEffect::ZeroBytesV1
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
    if declaration.semantic == MachineSemanticKind::HostedReadByte
        && (declaration.memory != crate::MachineMemoryEffect::HostedReadByteV1
            || declaration.trap != crate::MachineTrapBehavior::HostedReadFailureV1
            || !matches!(
                encoded.memory,
                MachineEncodedMemoryEffect::HostedReadByteV1 { .. }
            )
            || encoded.trap != MachineEncodedTrapBehavior::HostedReadFailureV1
            || encoded.stack != MachineEncodedStackEffect::UnchangedV1
            || encoded.control != MachineEncodedControlEffect::HostedReadReturnOrTrapV1)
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
        MachineEncodedControlEffect::HostedReadReturnOrTrapV1
        | MachineEncodedControlEffect::HostedExitOrTrapV1
        | MachineEncodedControlEffect::HostedWriteReturnOrTrapV1 => MachineBarrier::ExternalEffect,
        MachineEncodedControlEffect::FallThroughV1
            if touches_external_state(declaration.semantic) =>
        {
            MachineBarrier::ExternalEffect
        }
        MachineEncodedControlEffect::FallThroughV1 => MachineBarrier::None,
        MachineEncodedControlEffect::DirectRelativeCallV1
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
    let control_shape_matches = match declaration.semantic {
        MachineSemanticKind::ConditionalBranchNonZero
        | MachineSemanticKind::ConditionalBranchU64LessThan
        | MachineSemanticKind::ConditionalBranchI64LessThan => {
            encoded.control == MachineEncodedControlEffect::ConditionalRelativeBranchV1
        }
        MachineSemanticKind::Jump => {
            encoded.control == MachineEncodedControlEffect::UnconditionalRelativeBranchV1
        }
        MachineSemanticKind::ReturnScalar
        | MachineSemanticKind::ReturnAggregate
        | MachineSemanticKind::ReturnUnit => matches!(
            encoded.control,
            MachineEncodedControlEffect::ReturnFromActivationStackV1
                | MachineEncodedControlEffect::ReturnIndirectRegisterV1 { .. }
        ),
        _ => true,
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
    match (encoded.memory, encoded.stack, encoded.trap) {
        (
            MachineEncodedMemoryEffect::TemporaryStackStorageV1 {
                stack_pointer: memory_pointer,
                byte_count: 8,
            },
            MachineEncodedStackEffect::TemporaryBytesV1 {
                stack_pointer,
                byte_count: 8,
            },
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if memory_pointer == stack_pointer
            && declaration.memory == crate::MachineMemoryEffect::TemporaryStackStorageV1
            && matches!(
                declaration.semantic,
                MachineSemanticKind::SystemRegisterRead | MachineSemanticKind::SystemRegisterWrite
            ) => {}
        (
            MachineEncodedMemoryEffect::TemporaryStackStorageV1 {
                stack_pointer: memory_pointer,
                byte_count: 16,
            },
            MachineEncodedStackEffect::TemporaryBytesV1 {
                stack_pointer,
                byte_count: 16,
            },
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if memory_pointer == stack_pointer
            && declaration.memory == crate::MachineMemoryEffect::TemporaryStackStorageV1
            && matches!(declaration.semantic, MachineSemanticKind::NearestIeeeFloatArithmetic(form) if form.operation.rounding_direction().is_some()) =>
            {}
        (
            MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                byte_count: 4 | 8, ..
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::SaveFloatingControl
            && declaration.memory == crate::MachineMemoryEffect::WriteFrameStorageV1 => {}
        (
            MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                byte_count: 4 | 8, ..
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::RestoreFloatingControl
            && declaration.memory == ReadFrameStorageV1 => {}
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
            && implicit_roster_matches(encoded, constraint) => {}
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
            && implicit_roster_matches(encoded, constraint) => {}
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
            && implicit_roster_matches(encoded, constraint) => {}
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
                | MachineSemanticKind::PackedAbsDiffI16x8
                | MachineSemanticKind::PackedMulI16x8
                | MachineSemanticKind::PackedTblU8x16
                | MachineSemanticKind::PackedBitOrU8x16
                | MachineSemanticKind::PackedMulI32x4
                | MachineSemanticKind::PackedSubI32x4
                | MachineSemanticKind::PackedPackI32x4PairToI16x8Saturating
                | MachineSemanticKind::PackedConcatU8x8
                | MachineSemanticKind::PackedInterleaveRgBToRgba32
        ) && declaration.memory == crate::MachineMemoryEffect::PackedBinary16BytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1, 2]
            && encoded.external_operand_writes.is_empty()
            && positional_roster(constraint, 3, 3)
            && implicit_roster_matches(encoded, constraint) => {}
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
            && implicit_roster_matches(encoded, constraint) => {}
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
                | MachineSemanticKind::PackedAbsI16x8
                | MachineSemanticKind::PackedRgb24ToRgba16
                | MachineSemanticKind::PackedRgbaToRgb24_16
                | MachineSemanticKind::PackedRgb24ToRgba64
                | MachineSemanticKind::PackedRgbaToRgb24_64
                | MachineSemanticKind::PackedRoundingShiftRightArithmeticI32x4
                | MachineSemanticKind::PackedWidenLowI16x8ToI32x4
                | MachineSemanticKind::PackedWidenHighI16x8ToI32x4
        ) && declaration.memory == crate::MachineMemoryEffect::PackedUnary16To16BytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1]
            && encoded.external_operand_writes.is_empty()
            && positional_roster(constraint, 2, 2)
            && implicit_roster_matches(encoded, constraint) => {}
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
            && implicit_roster_matches(encoded, constraint) => {}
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
            && implicit_roster_matches(encoded, constraint) => {}
        (
            MachineEncodedMemoryEffect::PackedUnary4To16BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::PackedWidenU8x4ToI16x8
            && declaration.memory == crate::MachineMemoryEffect::PackedUnary4To16BytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1]
            && encoded.external_operand_writes.is_empty()
            && positional_roster(constraint, 2, 2)
            && implicit_roster_matches(encoded, constraint) => {}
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
            && implicit_roster_matches(encoded, constraint) => {}
        (
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            (declaration.semantic, byte_count),
            (MachineSemanticKind::PackedLoad128, 16)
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
            && implicit_roster_matches(encoded, constraint) => {}
        (
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            (declaration.semantic, byte_count),
            (MachineSemanticKind::PackedStore128, 16)
                | (MachineSemanticKind::PackedStore64, 8)
                | (MachineSemanticKind::PackedStore32, 4)
        ) && declaration.memory == crate::MachineMemoryEffect::PackedVectorStoreBytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1]
            && encoded.external_operand_writes.is_empty()
            && positional_roster(constraint, 2, 2)
            && implicit_roster_matches(encoded, constraint) => {}
        (
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 32,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::PackedInterleaveRgBToRgba32Reg
            && declaration.memory == crate::MachineMemoryEffect::PackedVectorStoreBytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1, 2]
            && encoded.external_operand_writes.is_empty()
            && positional_roster(constraint, 3, 3)
            && implicit_roster_matches(encoded, constraint) => {}
        (
            MachineEncodedMemoryEffect::CopyBytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
                count_operand: 2,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::CopyBytes
            && declaration.memory == crate::MachineMemoryEffect::CopyBytesV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && encoded.external_operand_reads == [0, 1, 2]
            && encoded.external_operand_writes == [3, 4]
            && positional_roster(constraint, 3, 5)
            && implicit_roster_matches(encoded, constraint) => {}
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
            && implicit_roster_matches(encoded, constraint) => {}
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
            && encoded_scalar_constraint(constraint, 2) => {}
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
            && encoded_scalar_constraint(constraint, 3) => {}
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
            && implicit_roster_matches(encoded, constraint) => {}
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
            && implicit_roster_matches(encoded, constraint) => {}
        (
            MachineEncodedMemoryEffect::PrivateCallbackMaterializationV1,
            stack @ (MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                return_address_byte_count: 8,
                ..
            }
            | MachineEncodedStackEffect::UnchangedV1),
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::NormalizedForeignCall
            && declaration.memory
                == crate::MachineMemoryEffect::PrivateCallbackMaterializationV1
            && declaration.trap == MayArchitecturalFaultV1
            && encoded.control == MachineEncodedControlEffect::DirectRelativeCallV1
            && match architecture {
                target::Architecture::X86_64 => matches!(
                    stack,
                    MachineEncodedStackEffect::CallReturnAddressLifecycleV1 { .. }
                ),
                target::Architecture::Aarch64 => stack == MachineEncodedStackEffect::UnchangedV1,
            } => {}
        (
            MachineEncodedMemoryEffect::ReadTableFieldV1 {
                pointer_operand, ..
            },
            stack @ (MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                return_address_byte_count: 8,
                ..
            }
            | MachineEncodedStackEffect::UnchangedV1),
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::NormalizedForeignCall
            && declaration.memory == crate::MachineMemoryEffect::ReadPointerV1
            && declaration.trap == MayArchitecturalFaultV1
            && match architecture {
                target::Architecture::X86_64 => matches!(
                    stack,
                    MachineEncodedStackEffect::CallReturnAddressLifecycleV1 { .. }
                ),
                target::Architecture::Aarch64 => stack == MachineEncodedStackEffect::UnchangedV1,
            }
            && encoded.control == MachineEncodedControlEffect::IndirectExternalCallV1
            && encoded.external_operand_reads.contains(&pointer_operand) => {}
        (
            MachineEncodedMemoryEffect::ReadScaledIndexV1 {
                pointer_operand: 0,
                index_operand: 1,
                element_bytes,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(element_bytes, 2 | 4 | 8)
            && declaration.semantic.indexed_load_bytes() == Some(element_bytes)
            && declaration.memory == crate::MachineMemoryEffect::ReadPointerV1
            && encoded.external_operand_reads == [0, 1]
            && encoded.external_operand_writes == [2] => {}
        (
            MachineEncodedMemoryEffect::ReadIndexedPointerV1 {
                pointer_operand,
                index_operand,
                byte_count: 1,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::Load8Indexed
            && declaration.memory == crate::MachineMemoryEffect::ReadPointerV1
            && pointer_operand != index_operand
            && encoded.external_operand_reads.contains(&pointer_operand)
            && encoded.external_operand_reads.contains(&index_operand) => {}
        (
            MachineEncodedMemoryEffect::ReadActivationStackV1 {
                stack_pointer: memory_pointer,
                byte_count: memory_bytes,
            },
            MachineEncodedStackEffect::PopBytesV1 {
                stack_pointer,
                byte_count: stack_bytes,
            },
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            declaration.semantic,
            MachineSemanticKind::ReturnScalar
                | MachineSemanticKind::ReturnAggregate
                | MachineSemanticKind::ReturnUnit
        ) && memory_pointer == stack_pointer
            && memory_bytes == stack_bytes
            && memory_bytes != 0 => {}
        (
            MachineEncodedMemoryEffect::WriteReturnAddressBelowStackPointerV1 {
                stack_pointer: memory_pointer,
                byte_count: memory_bytes,
            },
            MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                stack_pointer,
                return_address_byte_count,
            },
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            declaration.semantic,
            MachineSemanticKind::CallScalar
                | MachineSemanticKind::InvokeNoNormal
                | MachineSemanticKind::CallUnit
                | MachineSemanticKind::CallAggregate
                | MachineSemanticKind::NormalizedForeignCall
        ) && memory_pointer == stack_pointer
            && memory_bytes == return_address_byte_count
            && return_address_byte_count != 0 => {}
        (
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count: 10,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::GlobalDescriptorTableLoad
            && declaration.memory == crate::MachineMemoryEffect::ReadPointerV1
            && encoded.external_operand_reads == [0]
            && encoded.external_operand_writes.is_empty()
            && encoded.control == MachineEncodedControlEffect::FallThroughV1 => {}
        (
            MachineEncodedMemoryEffect::SegmentDescriptorReloadV1 {
                table_pointer_operand: 0,
                selector_operand: 1,
                scratch_pointer_operand: 2,
                table_byte_count_operand: 3,
                stack_pointer: memory_stack,
            },
            MachineEncodedStackEffect::TemporaryBytesV1 {
                stack_pointer,
                byte_count,
            },
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            (declaration.semantic, byte_count),
            (MachineSemanticKind::CodeSegmentReload, 16)
                | (MachineSemanticKind::DataSegmentReload, 8)
        ) && declaration.memory == crate::MachineMemoryEffect::SegmentDescriptorReloadV1
            && memory_stack == stack_pointer
            && encoded.external_operand_reads == [0, 1, 2, 3]
            && encoded.external_operand_writes == [4]
            && encoded.control == MachineEncodedControlEffect::FallThroughV1 => {}
        (
            MachineEncodedMemoryEffect::InstalledInterruptCpuCheckV1 {
                table_pointer_operand: 0,
                task_pointer_operand: 1,
                scratch_pointer_operand: 2,
                stack_pointer: memory_stack,
            },
            MachineEncodedStackEffect::TemporaryBytesV1 {
                stack_pointer,
                byte_count: 8,
            },
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::InstalledInterruptCpuCheck
            && declaration.memory == crate::MachineMemoryEffect::InstalledInterruptCpuCheckV1
            && memory_stack == stack_pointer
            && encoded.external_operand_reads == [0, 1, 2]
            && encoded.external_operand_writes == [3]
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && implicit_roster_matches(encoded, constraint) => {}
        (
            MachineEncodedMemoryEffect::InstalledInterruptTaskCommitV1 {
                table_pointer_operand: 0,
                task_pointer_operand: 1,
                scratch_pointer_operand: 2,
                stack_pointer: memory_stack,
            },
            MachineEncodedStackEffect::TemporaryBytesV1 {
                stack_pointer,
                byte_count: 8,
            },
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::InstalledInterruptTaskCommit
            && declaration.memory == crate::MachineMemoryEffect::InstalledInterruptTaskCommitV1
            && memory_stack == stack_pointer
            && encoded.external_operand_reads == [0, 1, 2]
            && encoded.external_operand_writes.is_empty()
            && encoded.control == MachineEncodedControlEffect::FallThroughOrStopV1
            && implicit_roster_matches(encoded, constraint) => {}
        (
            MachineEncodedMemoryEffect::InstalledInterruptTablePublicationV1 {
                table_pointer_operand: 0,
                scratch_pointer_operand: 1,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::InstalledInterruptTablePublication
            && declaration.memory
                == crate::MachineMemoryEffect::InstalledInterruptTablePublicationV1
            && encoded.external_operand_reads == [0, 1]
            && encoded.external_operand_writes.is_empty()
            && encoded.control == MachineEncodedControlEffect::FallThroughV1
            && implicit_roster_matches(encoded, constraint) => {}
        (
            MachineEncodedMemoryEffect::TaskRegisterActivationV1 {
                table_pointer_operand: 0,
                task_pointer_operand: 1,
                selector_operand: 2,
                scratch_pointer_operand: 3,
                table_byte_count_operand: 4,
                stack_pointer: memory_stack,
            },
            MachineEncodedStackEffect::TemporaryBytesV1 {
                stack_pointer,
                byte_count: 8,
            },
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::TaskRegisterActivate
            && declaration.memory == crate::MachineMemoryEffect::TaskRegisterActivationV1
            && memory_stack == stack_pointer
            && encoded.external_operand_reads == [0, 1, 2, 3, 4]
            && encoded.external_operand_writes == [5]
            && encoded.control == MachineEncodedControlEffect::FallThroughV1 => {}
        (
            MachineEncodedMemoryEffect::WriteFixedPointerV1 {
                pointer_operand: 0,
                byte_count: 10,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::GlobalDescriptorTableStore
            && declaration.memory == WritePointerV1
            && encoded.external_operand_reads == [0]
            && encoded.external_operand_writes.is_empty()
            && encoded.control == MachineEncodedControlEffect::FallThroughV1 => {}
        (
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(declaration.semantic, MachineSemanticKind::AccessorScalarAccess(form) if !form.write && form.ordinary_semantic().is_some() && u16::from(form.bytes) == byte_count)
            && declaration.memory == crate::MachineMemoryEffect::ReadPointerV1
            && encoded.external_operand_reads == [0]
            && encoded.external_operand_writes == [1]
            && encoded.control == MachineEncodedControlEffect::FallThroughV1 => {}
        (
            MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(declaration.semantic, MachineSemanticKind::AccessorScalarAccess(form) if form.write && form.ordinary_semantic().is_some())
            && declaration.memory == WritePointerV1
            && encoded.external_operand_reads == [0, 1]
            && encoded.external_operand_writes.is_empty()
            && encoded.control == MachineEncodedControlEffect::FallThroughV1 => {}
        (
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand,
                byte_count,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.memory == crate::MachineMemoryEffect::ReadPointerV1
            && matches!(
                (declaration.semantic, byte_count),
                (MachineSemanticKind::LoadPacked3, 3)
                    | (MachineSemanticKind::LoadPacked5, 5)
                    | (MachineSemanticKind::LoadPacked6, 6)
                    | (MachineSemanticKind::LoadPacked7, 7)
                    | (MachineSemanticKind::Load8, 1)
                    | (MachineSemanticKind::Load16, 2)
                    | (MachineSemanticKind::Load32, 4)
                    | (MachineSemanticKind::Load64, 8)
            )
            && encoded.external_operand_reads.contains(&pointer_operand) => {}
        (
            MachineEncodedMemoryEffect::WriteFrameStorageV1 { byte_count: 8, .. },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::Store64
            && declaration.memory == crate::MachineMemoryEffect::WriteFrameStorageV1 => {}
        (
            MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            declaration.semantic,
            crate::MachineSemanticKind::Store | crate::MachineSemanticKind::StorePacked
        ) && declaration.memory == WritePointerV1
            && encoded.external_operand_reads == [0, 1]
            && (if declaration.semantic == crate::MachineSemanticKind::StorePacked {
                encoded.external_operand_writes == [2]
            } else {
                encoded.external_operand_writes.is_empty()
            }) => {}
        (
            MachineEncodedMemoryEffect::NoneV1,
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::TrappingIntegerV1,
        ) if has_policy_trap(declaration.semantic)
            && declaration.memory == crate::MachineMemoryEffect::NoneV1
            && declaration.trap == crate::MachineTrapBehavior::TrappingIntegerV1
            && encoded.control == MachineEncodedControlEffect::FallThroughOrTrapV1 => {}
        (
            MachineEncodedMemoryEffect::CatalogFenceV1,
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::NeverV1,
        ) if declaration.semantic == MachineSemanticKind::MemoryFence
            && declaration.memory == crate::MachineMemoryEffect::CatalogFenceV1
            && encoded == &crate::MachineEncodedEffects::catalog_fence_v1()
            && constraint.operands.is_empty() => {}
        (
            MachineEncodedMemoryEffect::AtomicFenceV1,
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::NeverV1,
        ) if declaration.semantic == MachineSemanticKind::AtomicFence
            && declaration.memory == crate::MachineMemoryEffect::AtomicFenceV1
            && encoded == &crate::MachineEncodedEffects::atomic_fence_v1()
            && constraint.operands.is_empty() => {}
        (
            MachineEncodedMemoryEffect::AtomicPointerV1 {
                pointer_operand: 0,
                form,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::AtomicAccess(form)
            && declaration.memory == crate::MachineMemoryEffect::AtomicPointerV1
            && encoded.control
                == if form.operation.retries_until_commit(architecture) {
                    MachineEncodedControlEffect::AtomicRetryUntilCommitV1
                } else {
                    MachineEncodedControlEffect::FallThroughV1
                }
            && constraint.operands.len() == usize::from(form.operand_count())
            && encoded
                .external_operand_reads
                .iter()
                .copied()
                .eq(0..form.operation.input_count())
            && encoded
                .external_operand_writes
                .iter()
                .copied()
                .eq(form.output_operands())
            && constraint
                .operands
                .iter()
                .enumerate()
                .all(|(index, operand)| {
                    if usize::from(operand.operand) != index || operand.tied_to.is_some() {
                        return false;
                    }
                    if form.output_operands().contains(&operand.operand) {
                        operand.access == RegisterOperandAccess::Def
                            && (operand.early_clobber
                                || (encoded.control
                                    == MachineEncodedControlEffect::AtomicRetryUntilCommitV1
                                    && operand.fixed_view.is_some()
                                    && constraint.operands
                                        [..usize::from(form.operation.input_count())]
                                        .iter()
                                        .all(|input| {
                                            input.fixed_view.is_some()
                                                && input.fixed_view != operand.fixed_view
                                        })))
                    } else {
                        operand.access == RegisterOperandAccess::Use && !operand.early_clobber
                    }
                }) => {}
        // An alternative may encode a wider trap than its row declares (relative
        // branches may fault on fetch), never a narrower one: installation binding skips the
        // installed fault check for alternatives encoded as never trapping.
        (
            MachineEncodedMemoryEffect::NoneV1,
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::NeverV1
            | MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.memory == crate::MachineMemoryEffect::NoneV1
            && (encoded.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                || declaration.trap == crate::MachineTrapBehavior::NeverV1) => {}
        _ => return Err(()),
    }
    Ok(())
}

fn validate_applicability(
    constraint: &RegisterInstructionConstraint,
    applicability: MachineAlternativeApplicability,
) -> Result<(), ()> {
    let operand = |number| constraint.operand(number);
    let reads = |access| {
        matches!(
            access,
            RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
        )
    };
    let writes = |access| {
        matches!(
            access,
            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
        )
    };
    match applicability {
        MachineAlternativeApplicability::Always => Ok(()),
        MachineAlternativeApplicability::ResultAliasesOperand {
            result,
            operand: input,
        } => {
            let (Some(result), Some(input)) = (operand(result), operand(input)) else {
                return Err(());
            };
            (result.operand != input.operand
                && writes(result.access)
                && reads(input.access)
                && result.class == input.class)
                .then_some(())
                .ok_or(())
        }
        MachineAlternativeApplicability::ResultAliasesOperandAndDistinctFromOperand {
            result,
            aliased_operand,
            distinct_operand,
        } => {
            let (Some(result), Some(aliased), Some(distinct)) = (
                operand(result),
                operand(aliased_operand),
                operand(distinct_operand),
            ) else {
                return Err(());
            };
            (result.operand != aliased.operand
                && result.operand != distinct.operand
                && aliased.operand != distinct.operand
                && writes(result.access)
                && reads(aliased.access)
                && reads(distinct.access)
                && result.class == aliased.class
                && result.class == distinct.class)
                .then_some(())
                .ok_or(())
        }
        MachineAlternativeApplicability::ResultAliasesOperands {
            result,
            left,
            right,
        } => {
            let (Some(result), Some(left), Some(right)) =
                (operand(result), operand(left), operand(right))
            else {
                return Err(());
            };
            (result.operand != left.operand
                && result.operand != right.operand
                && left.operand != right.operand
                && writes(result.access)
                && reads(left.access)
                && reads(right.access)
                && result.class == left.class
                && result.class == right.class)
                .then_some(())
                .ok_or(())
        }
        MachineAlternativeApplicability::ResultDistinctFromOperands {
            result,
            left,
            right,
        } => {
            let (Some(result), Some(left), Some(right)) =
                (operand(result), operand(left), operand(right))
            else {
                return Err(());
            };
            (result.operand != left.operand
                && result.operand != right.operand
                && left.operand != right.operand
                && writes(result.access)
                && reads(left.access)
                && reads(right.access)
                && result.class == left.class
                && result.class == right.class)
                .then_some(())
                .ok_or(())
        }
        MachineAlternativeApplicability::AtLeastOneOperandDoesNotAliasView {
            left, right, ..
        } => {
            let (Some(left), Some(right)) = (operand(left), operand(right)) else {
                return Err(());
            };
            (left.operand != right.operand
                && reads(left.access)
                && reads(right.access)
                && left.class == right.class)
                .then_some(())
                .ok_or(())
        }
        MachineAlternativeApplicability::OptimizationSelected { optimization } => (optimization
            .execution_phase()
            == optimization_core::OptimizationExecutionPhase::PostAllocationMachine)
            .then_some(())
            .ok_or(()),
    }
}
