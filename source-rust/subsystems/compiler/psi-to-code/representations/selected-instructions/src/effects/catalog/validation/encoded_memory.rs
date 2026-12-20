// Memory, stack, and trap consistency validation for encoded machine-effect alternatives.

use register_model::{RegisterInstructionConstraint, RegisterOperandAccess};

use super::encoded_packed_memory::matches_hosted_packed_or_byte_memory;
use super::{
    MachineEffectDeclaration, MachineEncodedControlEffect, MachineEncodedEffects,
    MachineEncodedMemoryEffect, MachineEncodedStackEffect, MachineEncodedTrapBehavior,
    MachineSemanticKind, has_policy_trap, implicit_roster_matches,
};
use crate::MachineMemoryEffect::{ReadFrameStorageV1, WritePointerV1};
use crate::MachineTrapBehavior::MayArchitecturalFaultV1;

pub(super) fn validate_encoded_memory_and_stack(
    architecture: target::Architecture,
    constraint: &RegisterInstructionConstraint,
    declaration: &MachineEffectDeclaration,
    encoded: &MachineEncodedEffects,
) -> Result<(), ()> {
    if matches_hosted_packed_or_byte_memory(constraint, declaration, encoded) {
        return Ok(());
    }
    match (encoded.memory, encoded.stack, encoded.trap) {
        (
            MachineEncodedMemoryEffect::TemporaryStackStorageV1 {
                stack_pointer: memory_pointer,
                byte_count: MachineEncodedStackEffect::AARCH64_CPU_PROBE_BYTES,
            },
            MachineEncodedStackEffect::TemporaryBytesV1 {
                stack_pointer,
                byte_count: MachineEncodedStackEffect::AARCH64_CPU_PROBE_BYTES,
            },
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if architecture == target::Architecture::Aarch64
            && memory_pointer == stack_pointer
            && declaration.memory == crate::MachineMemoryEffect::TemporaryStackStorageV1
            && declaration.semantic == MachineSemanticKind::CpuFeatureProbe => {}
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
                target::Architecture::Riscv64
                | target::Architecture::Alpha
                | target::Architecture::Wasm32
                | target::Architecture::Wasm64 => false,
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
                target::Architecture::Riscv64
                | target::Architecture::Alpha
                | target::Architecture::Wasm32
                | target::Architecture::Wasm64 => false,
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
                byte_count,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if (declaration.semantic == MachineSemanticKind::Load8Indexed && byte_count == 1
            || matches!(
                (declaration.semantic, byte_count),
                (MachineSemanticKind::LoadIndexed8, 1)
                    | (MachineSemanticKind::LoadIndexed16, 2)
                    | (MachineSemanticKind::LoadIndexed32, 4)
                    | (MachineSemanticKind::LoadIndexed64, 8)
            ))
            && declaration.memory == crate::MachineMemoryEffect::ReadPointerV1
            && pointer_operand != index_operand
            && encoded.external_operand_reads.contains(&pointer_operand)
            && encoded.external_operand_reads.contains(&index_operand) => {}
        (
            MachineEncodedMemoryEffect::WriteIndexedPointerV1 {
                pointer_operand: 0,
                index_operand: 1,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::StoreIndexed
            && declaration.memory == WritePointerV1
            && encoded.external_operand_reads == [0, 1, 2]
            && encoded.external_operand_writes.is_empty() => {}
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
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count: 512,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::FxStateRestore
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
            MachineEncodedMemoryEffect::WriteFixedPointerV1 {
                pointer_operand: 0,
                byte_count: 512,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == MachineSemanticKind::FxStateSave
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
                    | (MachineSemanticKind::Load64Pair, 16)
                    | (MachineSemanticKind::CompareMemI64, 8)
                    | (MachineSemanticKind::CompareMemByteImmediate, 1)
                    | (MachineSemanticKind::CompareMemI64Immediate, 8)
                    | (MachineSemanticKind::AddMemI64, 8)
            )
            && encoded.external_operand_reads.contains(&pointer_operand) => {}
        (
            MachineEncodedMemoryEffect::WriteFrameStorageV1 { byte_count, .. },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            (declaration.semantic, byte_count),
            (MachineSemanticKind::Store8Frame, 1)
                | (MachineSemanticKind::Store16Frame, 2)
                | (MachineSemanticKind::Store32Frame, 4)
                | (MachineSemanticKind::Store64, 8)
                | (MachineSemanticKind::StoreFloat64Frame, 8)
                | (MachineSemanticKind::PackedStore256Frame, 32)
                | (MachineSemanticKind::PackedStore512Frame, 64)
                | (MachineSemanticKind::PackedStore128Frame, 16)
                | (MachineSemanticKind::PackedStore128FramePair, 32)
        ) && declaration.memory == crate::MachineMemoryEffect::WriteFrameStorageV1 => {}
        (
            MachineEncodedMemoryEffect::ReadFrameStorageV1 { byte_count, .. },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if matches!(
            (declaration.semantic, byte_count),
            (MachineSemanticKind::Load8Frame, 1)
                | (MachineSemanticKind::Load16Frame, 2)
                | (MachineSemanticKind::Load32Frame, 4)
                | (MachineSemanticKind::Load64Frame, 8)
                | (MachineSemanticKind::LoadFloat64Frame, 8)
                | (MachineSemanticKind::PackedLoad256Frame, 32)
                | (MachineSemanticKind::PackedLoad512Frame, 64)
                | (MachineSemanticKind::PackedLoad128Frame, 16)
                | (MachineSemanticKind::PackedLoad128FramePair, 32)
        ) && declaration.memory == ReadFrameStorageV1 => {}
        (
            MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ) if declaration.semantic == crate::MachineSemanticKind::Store64Pair
            && declaration.memory == WritePointerV1
            && encoded.external_operand_reads == [0, 1, 2]
            && encoded.external_operand_writes.is_empty() => {}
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
                .eq(0..form.input_count())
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
                                    && constraint.operands[..usize::from(form.input_count())]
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
