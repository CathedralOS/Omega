// Declaration-level barrier, memory, trap, call, and encoded-size checks for catalog entries.

use register_model::RegisterConstraintFamily::Call;
use register_model::RegisterInstructionConstraint;

use super::{
    MachineBarrier, MachineEffectCatalogValidationError, MachineEffectDeclaration,
    MachineEncodedControlEffect, MachineEncodedMemoryEffect, MachineSemanticKind,
    MachineSizeKnowledge, has_policy_trap, touches_external_state,
};
use crate::MachineCallEffect::SupervisorNormalReturnV1;
use crate::MachineMemoryEffect::{CompareByteSequencesV1, ReadFrameStorageV1, WritePointerV1};
use crate::MachineTrapBehavior::{HostedExitReturnedV1, MayArchitecturalFaultV1};

pub(super) fn validate_declaration_header(
    architecture: target::Architecture,
    constraint: &RegisterInstructionConstraint,
    declaration: &MachineEffectDeclaration,
) -> Result<(), MachineEffectCatalogValidationError> {
    let semantic = declaration.semantic;
    let expected_barrier = if has_policy_trap(semantic)
        || matches!(
            semantic,
            MachineSemanticKind::HostedWriteByteI32 | MachineSemanticKind::HostedExitProcessI32
        )
        || touches_external_state(semantic)
    {
        MachineBarrier::ExternalEffect
    } else if matches!(
        semantic,
        MachineSemanticKind::Crash
            | MachineSemanticKind::PrivilegedCrash
            | MachineSemanticKind::ConditionalBranchNonZero
            | MachineSemanticKind::ConditionalBranchZero
            | MachineSemanticKind::BranchIfNonZeroI64
            | MachineSemanticKind::BranchIfZeroI64
            | MachineSemanticKind::Jump
            | MachineSemanticKind::ConditionalBranchU64LessThan
            | MachineSemanticKind::ConditionalBranchI64LessThan
            | MachineSemanticKind::ConditionalBranchU64GreaterOrEqual
            | MachineSemanticKind::ConditionalBranchI64GreaterOrEqual
            | MachineSemanticKind::ConditionalBranchU64LessOrEqual
            | MachineSemanticKind::ConditionalBranchU64GreaterThan
            | MachineSemanticKind::ReturnScalar
            | MachineSemanticKind::ReturnAggregate
            | MachineSemanticKind::ReturnUnit
    ) {
        MachineBarrier::ControlFlow
    } else if matches!(
        semantic,
        MachineSemanticKind::CallScalar
            | MachineSemanticKind::InvokeNoNormal
            | MachineSemanticKind::TailCall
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
    // These sequences spill/save state onto temporary stack slots during
    // emission (e.g. MXCSR save/restore for x86_64 directed rounding, AArch64
    // sysctl probe buffer) and therefore must declare `TemporaryStackStorageV1`.
    let temporary_stack = (architecture == target::Architecture::Aarch64
        && semantic == MachineSemanticKind::CpuFeatureProbe)
        || architecture == target::Architecture::X86_64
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
    // Subset dispatch over the 600+ variant ISA `MachineSemanticKind` catalog; pure register forms default to `NoneV1`.
    #[allow(clippy::wildcard_enum_match_arm)]
    let expected_memory = match semantic {
        _ if callback_writes => crate::MachineMemoryEffect::PrivateCallbackMaterializationV1,
        _ if table_call => crate::MachineMemoryEffect::ReadPointerV1,
        _ if temporary_stack => crate::MachineMemoryEffect::TemporaryStackStorageV1,
        MachineSemanticKind::GlobalDescriptorTableLoad
        | MachineSemanticKind::FxStateRestore
        | MachineSemanticKind::PrivilegeInterruptReturnFullContext
        | MachineSemanticKind::PrivilegeSystemReturnFullContext => {
            crate::MachineMemoryEffect::ReadPointerV1
        }
        MachineSemanticKind::GlobalDescriptorTableStore | MachineSemanticKind::FxStateSave => {
            WritePointerV1
        }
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
        | MachineSemanticKind::PackedNarrowPairI16x8ToU8x16Saturating => {
            crate::MachineMemoryEffect::PackedBinary16BytesV1
        }
        MachineSemanticKind::PackedFmaF32x4
        | MachineSemanticKind::PackedSha256Rounds2
        | MachineSemanticKind::PackedFmaF64x2
        | MachineSemanticKind::PackedBitSelectF32x4
        | MachineSemanticKind::PackedTableLookup2U8x16
        | MachineSemanticKind::PackedUdotAddU8x16ToU32x4
        | MachineSemanticKind::PackedSdotAddI8x16ToI32x4
        | MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4 => {
            crate::MachineMemoryEffect::PackedTernary16BytesV1
        }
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
        MachineSemanticKind::PackedNarrowI16x8ToU8x4Saturating
        | MachineSemanticKind::PackedMovemaskU8x16
        | MachineSemanticKind::PackedMovemaskU32x4
        | MachineSemanticKind::PackedMovemaskU64x2 => {
            crate::MachineMemoryEffect::PackedUnary16To4BytesV1
        }
        MachineSemanticKind::PackedLoad128
        | MachineSemanticKind::PackedLoad512
        | MachineSemanticKind::PackedLoad256
        | MachineSemanticKind::PackedBroadcastLoad64To256
        | MachineSemanticKind::PackedBroadcastLoad128To256
        | MachineSemanticKind::PackedLoad64ZeroExtend
        | MachineSemanticKind::PackedLoad32ZeroExtend
        | MachineSemanticKind::PackedLoad32ZeroExtendIndexed
        | MachineSemanticKind::PackedLoad32ScaledIndexed
        | MachineSemanticKind::PackedLoad64ZeroExtendIndexed
        | MachineSemanticKind::PackedLoad128Indexed
        | MachineSemanticKind::PackedLoad256Indexed
        | MachineSemanticKind::PackedLoad128Pair
        | MachineSemanticKind::PackedDeinterleave3U8x16MemToRegs
        | MachineSemanticKind::PackedDeinterleave4U8x16MemToRegs => {
            crate::MachineMemoryEffect::PackedVectorLoadBytesV1
        }
        MachineSemanticKind::PackedStore128
        | MachineSemanticKind::PackedStore128Streaming
        | MachineSemanticKind::PackedStore512
        | MachineSemanticKind::PackedStore256
        | MachineSemanticKind::PackedStore64
        | MachineSemanticKind::PackedStore32
        | MachineSemanticKind::PackedStore32Indexed
        | MachineSemanticKind::PackedStore128Indexed
        | MachineSemanticKind::PackedStore256Indexed
        | MachineSemanticKind::PackedStore64Indexed
        | MachineSemanticKind::PackedStore128Pair
        | MachineSemanticKind::PackedInterleave3U8x16RegsToMem
        | MachineSemanticKind::PackedInterleave4U8x16RegsToMem
        | MachineSemanticKind::PackedInterleave4U8x8RegsToMem => {
            crate::MachineMemoryEffect::PackedVectorStoreBytesV1
        }
        MachineSemanticKind::CopyBytes
        | MachineSemanticKind::VectorCopyBytes
        | MachineSemanticKind::StreamingCopy => crate::MachineMemoryEffect::CopyBytesV1,
        MachineSemanticKind::ZeroBytes | MachineSemanticKind::VectorZeroBytes => {
            crate::MachineMemoryEffect::ZeroBytesV1
        }
        MachineSemanticKind::ScanByteSequence => crate::MachineMemoryEffect::ScanByteSequenceV1,
        MachineSemanticKind::LoadEncodedScalar => crate::MachineMemoryEffect::ReadEncodedScalarV1,
        MachineSemanticKind::StoreEncodedScalar => crate::MachineMemoryEffect::WriteEncodedScalarV1,
        MachineSemanticKind::CompareByteSequences => CompareByteSequencesV1,
        MachineSemanticKind::HostedWriteByteI32 => crate::MachineMemoryEffect::HostedWriteByteV1,
        MachineSemanticKind::Load8
        | MachineSemanticKind::Load16
        | MachineSemanticKind::Load32
        | MachineSemanticKind::Load64
        | MachineSemanticKind::Load64Pair
        | MachineSemanticKind::Load8Indexed
        | MachineSemanticKind::Load16Indexed
        | MachineSemanticKind::Load32Indexed
        | MachineSemanticKind::Load64Indexed
        | MachineSemanticKind::LoadIndexed8
        | MachineSemanticKind::LoadIndexed16
        | MachineSemanticKind::LoadIndexed32
        | MachineSemanticKind::LoadIndexed64
        | MachineSemanticKind::CompareMemI64
        | MachineSemanticKind::CompareMemByteImmediate
        | MachineSemanticKind::CompareMemI64Immediate
        | MachineSemanticKind::AddMemI64
        | MachineSemanticKind::LoadPacked3
        | MachineSemanticKind::LoadPacked5
        | MachineSemanticKind::LoadPacked6
        | MachineSemanticKind::LoadPacked7 => crate::MachineMemoryEffect::ReadPointerV1,
        MachineSemanticKind::Store64
        | MachineSemanticKind::Store8Frame
        | MachineSemanticKind::Store16Frame
        | MachineSemanticKind::Store32Frame
        | MachineSemanticKind::PackedStore256Frame
        | MachineSemanticKind::PackedStore512Frame
        | MachineSemanticKind::PackedStore128Frame
        | MachineSemanticKind::PackedStore128FramePair
        | MachineSemanticKind::StoreFloat64Frame
        | MachineSemanticKind::SaveFloatingControl => {
            crate::MachineMemoryEffect::WriteFrameStorageV1
        }
        MachineSemanticKind::Load8Frame
        | MachineSemanticKind::Load16Frame
        | MachineSemanticKind::Load32Frame
        | MachineSemanticKind::Load64Frame
        | MachineSemanticKind::PackedLoad256Frame
        | MachineSemanticKind::PackedLoad512Frame
        | MachineSemanticKind::PackedLoad128Frame
        | MachineSemanticKind::PackedLoad128FramePair
        | MachineSemanticKind::LoadFloat64Frame
        | MachineSemanticKind::RestoreFloatingControl => ReadFrameStorageV1,
        MachineSemanticKind::Store
        | MachineSemanticKind::Store64Pair
        | MachineSemanticKind::StoreIndexed
        | MachineSemanticKind::StorePacked => WritePointerV1,
        _ => crate::MachineMemoryEffect::NoneV1,
    };
    if declaration.memory != expected_memory {
        return Err(MachineEffectCatalogValidationError::InvalidEncodedEffects(
            semantic,
        ));
    }
    // Subset dispatch over the 600+ variant ISA `MachineSemanticKind` catalog; non-faulting forms default to `NeverV1`.
    #[allow(clippy::wildcard_enum_match_arm)]
    let expected_trap = match semantic {
        _ if callback_writes => MayArchitecturalFaultV1,
        _ if table_call => MayArchitecturalFaultV1,
        _ if temporary_stack => MayArchitecturalFaultV1,
        MachineSemanticKind::PortWrite
        | MachineSemanticKind::SystemRegisterRead
        | MachineSemanticKind::SystemRegisterWrite
        | MachineSemanticKind::GlobalDescriptorTableLoad
        | MachineSemanticKind::GlobalDescriptorTableStore
        | MachineSemanticKind::FxStateSave
        | MachineSemanticKind::FxStateRestore
        | MachineSemanticKind::PrivilegeInterruptReturn
        | MachineSemanticKind::PrivilegeInterruptReturnFullContext
        | MachineSemanticKind::PrivilegeSystemReturn
        | MachineSemanticKind::PrivilegeSystemReturnFullContext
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
        | MachineSemanticKind::SwapGsBase
        | MachineSemanticKind::CpuFeatureProbe
        | MachineSemanticKind::TimeStampCounterRead
        | MachineSemanticKind::SoftwareInterrupt
        | MachineSemanticKind::InterruptControl
        | MachineSemanticKind::AtomicAccess(_)
        | MachineSemanticKind::AccessorScalarAccess(_) => MayArchitecturalFaultV1,
        MachineSemanticKind::Crash => crate::MachineTrapBehavior::ExplicitCrashV1,
        MachineSemanticKind::PrivilegedCrash => MayArchitecturalFaultV1,
        semantic if has_policy_trap(semantic) => crate::MachineTrapBehavior::TrappingIntegerV1,
        MachineSemanticKind::HostedExitProcessI32 => HostedExitReturnedV1,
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
        | MachineSemanticKind::PackedMovemaskU8x16
        | MachineSemanticKind::PackedMovemaskU32x4
        | MachineSemanticKind::PackedMovemaskU64x2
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
        | MachineSemanticKind::PackedFmaF32x4
        | MachineSemanticKind::PackedSha256Rounds2
        | MachineSemanticKind::PackedFmaF64x2
        | MachineSemanticKind::PackedBitSelectF32x4
        | MachineSemanticKind::PackedTableLookup2U8x16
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
        | MachineSemanticKind::PackedShiftRightArithmeticI32x4
        | MachineSemanticKind::PackedShiftLeftU32x4
        | MachineSemanticKind::PackedShiftRightLogicalU32x4
        | MachineSemanticKind::PackedShiftLeftI16x8
        | MachineSemanticKind::PackedShiftRightLogicalI16x8
        | MachineSemanticKind::PackedShiftLeftU64x2
        | MachineSemanticKind::PackedShiftRightLogicalU64x2
        | MachineSemanticKind::PackedShiftLeftBytesU8x16
        | MachineSemanticKind::PackedShiftRightBytesU8x16
        | MachineSemanticKind::PackedShuffleU32x4
        | MachineSemanticKind::PackedWidenI16x4ToI32x4
        | MachineSemanticKind::PackedNarrowI32x4ToI16x4Saturating
        | MachineSemanticKind::PackedSubI32x4
        | MachineSemanticKind::PackedPackI32x4PairToI16x8Saturating
        | MachineSemanticKind::PackedDeinterleave3U8x16
        | MachineSemanticKind::PackedInterleave3U8x16
        | MachineSemanticKind::PackedDeinterleave4U8x16
        | MachineSemanticKind::PackedInterleave4U8x16
        | MachineSemanticKind::PackedInterleave4U8x8
        | MachineSemanticKind::PackedConcatU8x8
        | MachineSemanticKind::PackedWidenAddU8x8ToI16x8
        | MachineSemanticKind::PackedWidenAddLowU8x16ToI16x8
        | MachineSemanticKind::PackedWidenAddHighU8x16ToI16x8
        | MachineSemanticKind::PackedNarrowPairI16x8ToU8x16Saturating
        | MachineSemanticKind::PackedWidenDupU8x4ToI16x8
        | MachineSemanticKind::PackedRoundingShiftRightArithmeticI32x4
        | MachineSemanticKind::PackedWidenLowI16x8ToI32x4
        | MachineSemanticKind::PackedWidenHighI16x8ToI32x4
        | MachineSemanticKind::PackedAbsI16x8
        | MachineSemanticKind::PackedAbsI8x16
        | MachineSemanticKind::PackedAbsI32x4
        | MachineSemanticKind::PackedSqrtF32x4
        | MachineSemanticKind::PackedNegF32x4
        | MachineSemanticKind::PackedSqrtF64x2
        | MachineSemanticKind::PackedConvertI32x4ToF32x4
        | MachineSemanticKind::PackedConvertF32x4ToI32x4Saturating
        | MachineSemanticKind::PackedLoad128
        | MachineSemanticKind::PackedStore128
        | MachineSemanticKind::PackedUdotAddU8x16ToU32x4
        | MachineSemanticKind::PackedSdotAddI8x16ToI32x4
        | MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4
        | MachineSemanticKind::PackedLoad512
        | MachineSemanticKind::PackedLoad256
        | MachineSemanticKind::PackedStore512
        | MachineSemanticKind::PackedStore256
        | MachineSemanticKind::PackedBroadcastLoad64To256
        | MachineSemanticKind::PackedBroadcastLoad128To256
        | MachineSemanticKind::PackedLoad64ZeroExtend
        | MachineSemanticKind::PackedStore64
        | MachineSemanticKind::PackedLoad32ZeroExtend
        | MachineSemanticKind::PackedStore32
        | MachineSemanticKind::PackedLoad32ZeroExtendIndexed
        | MachineSemanticKind::PackedLoad32ScaledIndexed
        | MachineSemanticKind::PackedLoad64ZeroExtendIndexed
        | MachineSemanticKind::PackedLoad128Indexed
        | MachineSemanticKind::PackedLoad256Indexed
        | MachineSemanticKind::PackedLoad128Pair
        | MachineSemanticKind::PackedStore32Indexed
        | MachineSemanticKind::PackedStore128Indexed
        | MachineSemanticKind::PackedStore256Indexed
        | MachineSemanticKind::PackedStore64Indexed
        | MachineSemanticKind::PackedStore128Pair
        | MachineSemanticKind::PackedStore128Streaming
        | MachineSemanticKind::PackedDeinterleave3U8x16MemToRegs
        | MachineSemanticKind::PackedInterleave3U8x16RegsToMem
        | MachineSemanticKind::PackedDeinterleave4U8x16MemToRegs
        | MachineSemanticKind::PackedInterleave4U8x16RegsToMem
        | MachineSemanticKind::PackedInterleave4U8x8RegsToMem
        | MachineSemanticKind::CopyBytes
        | MachineSemanticKind::VectorCopyBytes
        | MachineSemanticKind::StreamingCopy
        | MachineSemanticKind::ZeroBytes
        | MachineSemanticKind::VectorZeroBytes
        | MachineSemanticKind::ScanByteSequence
        | MachineSemanticKind::LoadEncodedScalar
        | MachineSemanticKind::StoreEncodedScalar
        | MachineSemanticKind::CompareByteSequences
        | MachineSemanticKind::Load8
        | MachineSemanticKind::Load16
        | MachineSemanticKind::Load32
        | MachineSemanticKind::Load64
        | MachineSemanticKind::Load64Pair
        | MachineSemanticKind::Load8Indexed
        | MachineSemanticKind::Load16Indexed
        | MachineSemanticKind::Load32Indexed
        | MachineSemanticKind::Load64Indexed
        | MachineSemanticKind::LoadIndexed8
        | MachineSemanticKind::LoadIndexed16
        | MachineSemanticKind::LoadIndexed32
        | MachineSemanticKind::LoadIndexed64
        | MachineSemanticKind::CompareMemI64
        | MachineSemanticKind::CompareMemByteImmediate
        | MachineSemanticKind::CompareMemI64Immediate
        | MachineSemanticKind::AddMemI64
        | MachineSemanticKind::LoadPacked3
        | MachineSemanticKind::LoadPacked5
        | MachineSemanticKind::LoadPacked6
        | MachineSemanticKind::LoadPacked7
        | MachineSemanticKind::Store
        | MachineSemanticKind::Store64Pair
        | MachineSemanticKind::StoreIndexed
        | MachineSemanticKind::StorePacked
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
            MachineSemanticKind::InvokeNoNormal | MachineSemanticKind::TailCall,
            crate::MachineCallEffect::InternalNoNormalV1 {
                pre_call_stack_alignment,
            },
        ) if pre_call_stack_alignment.is_power_of_two() && constraint.key.family == Call => {}
        (MachineSemanticKind::InvokeNoNormal | MachineSemanticKind::TailCall, _) => {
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
    Ok(())
}

pub(super) fn validate_size_knowledge(
    semantic: MachineSemanticKind,
    size: MachineSizeKnowledge,
) -> Result<(), MachineEffectCatalogValidationError> {
    match size {
        // Only a register copy may encode to nothing: when allocation
        // gives its source and destination the same register, the value
        // is already in place. Low XMM and YMM views are such copies.
        // The 512-bit extraction family also includes high and permuted
        // halves, whose concrete encodings still require instructions.
        MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 0,
            maximum_bytes: Some(_),
        } if matches!(
            semantic,
            MachineSemanticKind::CopyI64
                | MachineSemanticKind::CopyFloat64
                | MachineSemanticKind::PackedCopy128Reg
                | MachineSemanticKind::PackedCopy512Reg
                | MachineSemanticKind::PackedCopy256Reg
                | MachineSemanticKind::PackedExtractLow128Of256Reg
                | MachineSemanticKind::PackedExtract256Of512Reg
                | MachineSemanticKind::Float64ToVector128
                | MachineSemanticKind::Vector128ToFloat64
        ) => {}
        MachineSizeKnowledge::ExactBytes(0)
        | MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 0, ..
        } => {
            return Err(MachineEffectCatalogValidationError::InvalidSizeKnowledge(
                semantic,
            ));
        }
        MachineSizeKnowledge::EncoderResolved {
            minimum_bytes,
            maximum_bytes: Some(maximum),
        } if maximum < minimum_bytes => {
            return Err(MachineEffectCatalogValidationError::InvalidSizeKnowledge(
                semantic,
            ));
        }
        MachineSizeKnowledge::ExactBytes(_) | MachineSizeKnowledge::EncoderResolved { .. } => {}
    }
    Ok(())
}
