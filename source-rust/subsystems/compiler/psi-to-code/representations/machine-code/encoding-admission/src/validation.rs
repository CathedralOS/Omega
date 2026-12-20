// Support module independently replaying and validating `SelectedFormEncoding` rows, decoded ISA footprints, call templates, and aggregate row counts.

use isa_aarch64::{
    Aarch64CallbackAddressMaterialization, Aarch64CallbackMaterializationDestination,
    Aarch64NormalizedForeignCallFixup, Aarch64NormalizedForeignCallFixupKind,
    Aarch64NormalizedForeignCallFixupState, Aarch64ScalarCallFixup, Aarch64ScalarCallFixupKind,
    Aarch64ScalarCallFixupState, validate_aarch64_selected_form_encoding,
    validate_aarch64_selected_normalized_foreign_call_template,
    validate_aarch64_selected_scalar_call_template,
};
use isa_x86_64::{
    X86_64CallbackAddressMaterialization, X86_64CallbackMaterializationDestination,
    X86_64NormalizedForeignCallFixup, X86_64NormalizedForeignCallFixupKind,
    X86_64NormalizedForeignCallFixupState, X86_64ScalarCallFixup, X86_64ScalarCallFixupKind,
    X86_64ScalarCallFixupState, validate_x86_64_selected_form_encoding,
    validate_x86_64_selected_normalized_foreign_call_template,
    validate_x86_64_selected_scalar_call_template,
};
use machine_code::{
    DeferredControlEncodingReason, ImageAddressFields, SelectedFormDecodedFootprint,
    SelectedFormEncodedRowStore, SelectedFormEncoding, SelectedFormEncodingRow,
    SelectedFormEncodingState, SelectedFormInternalMachineFixupKind,
    SelectedFormInternalMachineFixupState, SelectedFormMachineDisposition,
    SelectedFormNormalizedForeignCallFixupKind, SelectedFormNormalizedForeignCallFixupState,
    TargetFrameLayoutPlan,
};
use post_allocation_machine::{
    PostAllocationMachineInstruction, PostAllocationMachinePlan, PostAllocationMachineProgram,
};
use register_model::{RegisterOperandAccess, RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineEncodedEffects, MachineSizeKnowledge, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind,
};
use target::{Architecture, NativeTarget};

use crate::OptimizedSelectedFormEncodingError as Error;
use crate::normalized_foreign_call_record;
use crate::{counts_of, for_each_row, frame_address};

macro_rules! admit_decoded_row {
    ($decoded:expr, $map:expr, $instruction:expr, $machine:expr, $bytes_len:expr, $retained:expr) => {{
        let decoded = $decoded.map_err($map)?;
        let fp = decoded.footprint();
        admit_decoded_parts(
            $instruction,
            $machine,
            $bytes_len,
            $retained,
            &fp.register_reads,
            &fp.register_writes,
            &fp.encoded,
        )
    }};
}

pub(super) fn validate(
    selected: &PostAllocationMachineProgram,
    frame: Option<&TargetFrameLayoutPlan>,
    artifact: &SelectedFormEncoding,
) -> Result<(), Error> {
    let machine = &selected.machine;
    let physical = selected.physical();
    frame_address::validate_frame_root(machine, frame)?;
    if artifact.frame.as_deref() != frame {
        return Err(Error::ArtifactMismatch);
    }
    if machine.physical_register_model != physical.identity() {
        return Err(Error::PhysicalModelMismatch);
    }
    if !artifact.machine.names(machine) {
        return Err(Error::ArtifactMismatch);
    }

    validate_ordinary(
        selected,
        machine,
        physical,
        frame,
        artifact.rows(),
        artifact.encoded(),
    )?;
    validate_aggregate(artifact)
}

fn validate_ordinary(
    selected: &PostAllocationMachineProgram,
    machine: &PostAllocationMachinePlan,
    physical: &ValidatedPhysicalRegisterModel,
    frame: Option<&TargetFrameLayoutPlan>,
    rows: &[SelectedFormEncodingRow],
    encoded: &SelectedFormEncodedRowStore,
) -> Result<(), Error> {
    let target = selected.target;
    let mut candidate_rows = rows.iter();
    for_each_row(
        selected,
        machine,
        |function_index,
         selected_function,
         selected_instruction,
         machine_function,
         machine_instruction| {
            let candidate = candidate_rows
                .next()
                .ok_or(Error::InstructionRosterMismatch)?;
            frame_address::validate_address_with_geometry(
                machine_function,
                frame.and_then(|plan| plan.functions.get(function_index)),
                machine_instruction,
                candidate.address(),
            )?;
            validate_row(
                target,
                selected_function,
                selected_instruction,
                machine_instruction,
                physical,
                candidate,
                encoded,
            )
        },
    )?;
    if candidate_rows.next().is_some() {
        return Err(Error::InstructionRosterMismatch);
    }
    Ok(())
}

fn validate_aggregate(artifact: &SelectedFormEncoding) -> Result<(), Error> {
    if artifact.counts != counts_of(artifact.rows())? {
        return Err(Error::ArtifactMismatch);
    }
    Ok(())
}

pub fn validate_row(
    target: NativeTarget,
    selected_function: &SelectedFunction,
    selected: &SelectedInstruction,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    row: &SelectedFormEncodingRow,
    encoded: &SelectedFormEncodedRowStore,
) -> Result<(), Error> {
    let architecture = target.architecture;
    if row.instruction != selected.id
        || row.alternative != machine.alternative.key
        || row.machine_disposition != SelectedFormMachineDisposition::RetainedV1
    {
        return Err(Error::ArtifactMismatch);
    }
    #[allow(clippy::wildcard_enum_match_arm)]
    // Subset dispatch over 595+ variant SelectedInstructionKind catalog.
    match selected.kind {
        kind @ (SelectedInstructionKind::AccessorScalarAccess { .. }
        | SelectedInstructionKind::Store { .. }
        | SelectedInstructionKind::AddressOffset { .. }
        | SelectedInstructionKind::Load64 { .. }
        | SelectedInstructionKind::LoadPacked { .. }
        | SelectedInstructionKind::StorePacked { .. }
        | selected_instructions::load_width_triple_pattern!(..)
        | SelectedInstructionKind::HostedWriteByteI32 { .. }
        | SelectedInstructionKind::Load8Indexed
        | SelectedInstructionKind::Load16Indexed
        | SelectedInstructionKind::Load32Indexed
        | SelectedInstructionKind::Load64Indexed
        | SelectedInstructionKind::LoadIndexed { .. }
        | SelectedInstructionKind::StoreIndexed { .. }
        | SelectedInstructionKind::CompareMemI64 { .. }
        | SelectedInstructionKind::CompareMemI64Immediate { .. }
        | SelectedInstructionKind::AddMemI64 { .. }
        | SelectedInstructionKind::SaveFloatingControl { .. }
        | SelectedInstructionKind::RestoreFloatingControl { .. }
        | SelectedInstructionKind::Store64 { .. }
        | SelectedInstructionKind::Load8Frame { .. }
        | SelectedInstructionKind::Load16Frame { .. }
        | SelectedInstructionKind::Load32Frame { .. }
        | SelectedInstructionKind::Load64Frame { .. }
        | SelectedInstructionKind::Store8Frame { .. }
        | SelectedInstructionKind::Store16Frame { .. }
        | SelectedInstructionKind::Store32Frame { .. }
        | SelectedInstructionKind::PackedLoad256Frame { .. }
        | SelectedInstructionKind::PackedLoad512Frame { .. }
        | SelectedInstructionKind::PackedLoad128Frame { .. }
        | SelectedInstructionKind::PackedStore256Frame { .. }
        | SelectedInstructionKind::PackedStore512Frame { .. }
        | SelectedInstructionKind::PackedStore128Frame { .. }
        | SelectedInstructionKind::PackedLoad128FramePair { .. }
        | SelectedInstructionKind::PackedStore128FramePair { .. }
        | SelectedInstructionKind::LoadFloat64Frame { .. }
        | SelectedInstructionKind::StoreFloat64Frame { .. }
        | SelectedInstructionKind::FrameAddress { .. }) => {
            let address = row.address().ok_or(Error::ArtifactMismatch)?;
            if !admits_address_operation(kind, address.symbolic) {
                return Err(Error::ArtifactMismatch);
            }
            let (bytes, footprint) = encoded_row(row, encoded)?;
            let views = operand_views(machine);
            let views = views.as_slice();
            match architecture {
                Architecture::Aarch64 => {
                    let encoded =
                        if matches!(kind, SelectedInstructionKind::HostedWriteByteI32 { .. }) {
                            isa_aarch64::validate_aarch64_selected_hosted_write_byte_form(
                                target,
                                physical,
                                kind,
                                machine.alternative.key,
                                views,
                                address.displacement,
                                bytes,
                            )
                        } else if matches!(
                            kind,
                            SelectedInstructionKind::FrameAddress { .. }
                                | SelectedInstructionKind::Store64 { .. }
                                | SelectedInstructionKind::Load8Frame { .. }
                                | SelectedInstructionKind::Load16Frame { .. }
                                | SelectedInstructionKind::Load32Frame { .. }
                                | SelectedInstructionKind::Load64Frame { .. }
                                | SelectedInstructionKind::Store8Frame { .. }
                                | SelectedInstructionKind::Store16Frame { .. }
                                | SelectedInstructionKind::Store32Frame { .. }
                                | SelectedInstructionKind::PackedLoad128Frame { .. }
                                | SelectedInstructionKind::PackedStore128Frame { .. }
                                | SelectedInstructionKind::PackedLoad128FramePair { .. }
                                | SelectedInstructionKind::PackedStore128FramePair { .. }
                                | SelectedInstructionKind::LoadFloat64Frame { .. }
                                | SelectedInstructionKind::StoreFloat64Frame { .. }
                        ) {
                            isa_aarch64::validate_aarch64_selected_frame_form(
                                physical,
                                kind,
                                machine.alternative.key,
                                views,
                                u32::try_from(address.displacement)
                                    .map_err(|_| Error::ArtifactMismatch)?,
                                address.frame_alignment_bytes,
                                bytes,
                            )
                        } else {
                            isa_aarch64::validate_aarch64_selected_memory_form(
                                physical,
                                kind,
                                machine.alternative.key,
                                views,
                                address.displacement,
                                bytes,
                            )
                        };
                    admit_decoded_row!(
                        encoded,
                        Error::Aarch64,
                        selected.id,
                        machine,
                        bytes.len(),
                        footprint
                    )
                }
                Architecture::X86_64 => {
                    let encoded =
                        if matches!(kind, SelectedInstructionKind::HostedWriteByteI32 { .. }) {
                            isa_x86_64::validate_x86_64_selected_hosted_write_byte_form(
                                target,
                                physical,
                                kind,
                                machine.alternative.key,
                                views,
                                address.displacement,
                                bytes,
                            )
                        } else if matches!(
                            kind,
                            SelectedInstructionKind::FrameAddress { .. }
                                | SelectedInstructionKind::Store64 { .. }
                                | SelectedInstructionKind::Load8Frame { .. }
                                | SelectedInstructionKind::Load16Frame { .. }
                                | SelectedInstructionKind::Load32Frame { .. }
                                | SelectedInstructionKind::Load64Frame { .. }
                                | SelectedInstructionKind::Store8Frame { .. }
                                | SelectedInstructionKind::Store16Frame { .. }
                                | SelectedInstructionKind::Store32Frame { .. }
                                | SelectedInstructionKind::PackedLoad256Frame { .. }
                                | SelectedInstructionKind::PackedLoad512Frame { .. }
                                | SelectedInstructionKind::PackedLoad128Frame { .. }
                                | SelectedInstructionKind::PackedStore256Frame { .. }
                                | SelectedInstructionKind::PackedStore512Frame { .. }
                                | SelectedInstructionKind::PackedStore128Frame { .. }
                                | SelectedInstructionKind::LoadFloat64Frame { .. }
                                | SelectedInstructionKind::StoreFloat64Frame { .. }
                        ) {
                            isa_x86_64::validate_x86_64_selected_frame_form(
                                physical,
                                kind,
                                machine.alternative.key,
                                views,
                                address.displacement,
                                address.frame_alignment_bytes,
                                bytes,
                            )
                        } else {
                            isa_x86_64::validate_x86_64_selected_memory_form(
                                physical,
                                kind,
                                machine.alternative.key,
                                views,
                                address.displacement,
                                bytes,
                            )
                        };
                    admit_decoded_row!(
                        encoded,
                        Error::X86_64,
                        selected.id,
                        machine,
                        bytes.len(),
                        footprint
                    )
                }
                Architecture::Riscv64
                | Architecture::Alpha
                | Architecture::Wasm32
                | Architecture::Wasm64 => Err(Error::ArtifactMismatch),
            }
        }
        kind @ (selected_instructions::selected_call_pattern!(..)) => {
            if row.address.is_some() {
                return Err(Error::ArtifactMismatch);
            }
            validate_scalar_call(
                target,
                selected.constraint,
                selected.id,
                kind,
                machine,
                physical,
                row,
                encoded,
            )
        }
        kind @ SelectedInstructionKind::NormalizedForeignCall { .. } => {
            if row.address.is_some() {
                return Err(Error::ArtifactMismatch);
            }
            validate_normalized_foreign_call(
                target,
                selected_function,
                selected.id,
                kind,
                machine,
                physical,
                row,
                encoded,
            )
        }
        SelectedInstructionKind::ConditionalBranchNonZero
        | SelectedInstructionKind::ConditionalBranchZero
        | SelectedInstructionKind::BranchIfNonZeroI64
        | SelectedInstructionKind::BranchIfZeroI64
        | SelectedInstructionKind::ConditionalBranchU64LessThan
        | SelectedInstructionKind::ConditionalBranchI64LessThan
        | SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual
        | SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual
        | SelectedInstructionKind::ConditionalBranchU64LessOrEqual
        | SelectedInstructionKind::ConditionalBranchU64GreaterThan
        | SelectedInstructionKind::Jump => {
            let SelectedFormEncodingState::DeferredControl {
                reason: DeferredControlEncodingReason::RequiresResolvedBranchLayout,
                alternatives,
            } = &row.state
            else {
                return Err(Error::ArtifactMismatch);
            };
            if row.address.is_some() {
                return Err(Error::ArtifactMismatch);
            }
            crate::control_encoding::validate(
                target,
                selected.kind,
                machine,
                physical,
                alternatives,
            )
        }

        kind @ SelectedInstructionKind::ImageAddress { reference } => {
            let fields = match architecture {
                Architecture::X86_64 => ImageAddressFields::X86_64Relative32 {
                    patch_offset: u64::from(isa_x86_64::X86_64_BYTE_LITERAL_ADDRESS_FIELD_OFFSET),
                },
                Architecture::Aarch64 => ImageAddressFields::Aarch64PageAddress {
                    page_patch_offset: u64::from(
                        isa_aarch64::AARCH64_BYTE_LITERAL_ADDRESS_PAGE_FIELD_OFFSET,
                    ),
                    page_offset_patch_offset: u64::from(
                        isa_aarch64::AARCH64_BYTE_LITERAL_ADDRESS_PAGE_OFFSET_FIELD_OFFSET,
                    ),
                },
                Architecture::Riscv64
                | Architecture::Alpha
                | Architecture::Wasm32
                | Architecture::Wasm64 => {
                    return Err(Error::ArtifactMismatch);
                }
            };
            let matched = matches!(&row.state,
                SelectedFormEncodingState::UnresolvedImageAddress { fixup }
                    if fixup.reference == reference && fixup.fields == fields);
            if !matched {
                return Err(Error::ArtifactMismatch);
            }
            let Some((bytes, footprint)) = encoded.encoded(row) else {
                return Err(Error::ArtifactMismatch);
            };
            validate_baseline_encoded(
                target,
                selected.id,
                kind,
                machine,
                physical,
                row.address.is_some(),
                bytes,
                footprint,
            )
        }
        kind => validate_baseline(target, selected.id, kind, machine, physical, row, encoded),
    }
}

/// Whether `operation` is the address form `kind` requires, with matching
/// operand positions and offsets. The encoder applies this on every build.
pub fn admits_address_operation(
    kind: SelectedInstructionKind,
    operation: post_allocation_machine::PhysicalAddressOperation,
) -> bool {
    use SelectedInstructionKind as Kind;
    use post_allocation_machine::PhysicalAddressOperation as Operation;
    #[allow(clippy::wildcard_enum_match_arm)]
    // Subset dispatch over 595+ variant SelectedInstructionKind catalog.
    let expected = match kind {
        Kind::AccessorScalarAccess {
            form,
            contract,
            byte_offset,
        } if form.ordinary_semantic().is_some() => Operation::AccessorScalarAccess {
            base_operand: 0,
            byte_offset,
            form,
            contract,
        },
        Kind::Store {
            byte_offset,
            byte_size,
        } => Operation::Store {
            base_operand: 0,
            byte_offset,
            byte_size,
        },
        Kind::AddressOffset { byte_offset } => Operation::AddressOffset {
            base_operand: 0,
            byte_offset,
        },
        Kind::Load64 { byte_offset } => Operation::Load64 {
            base_operand: 0,
            byte_offset,
        },
        Kind::LoadPacked { byte_offset, width } => Operation::LoadPacked {
            base_operand: 0,
            byte_offset,
            width,
        },
        Kind::StorePacked { byte_offset, width } => Operation::StorePacked {
            base_operand: 0,
            byte_offset,
            width,
        },
        Kind::Load8 { byte_offset } => Operation::Load8 {
            base_operand: 0,
            byte_offset,
        },
        Kind::Load16 { byte_offset } => Operation::Load16 {
            base_operand: 0,
            byte_offset,
        },
        Kind::Load32 { byte_offset } => Operation::Load32 {
            base_operand: 0,
            byte_offset,
        },
        Kind::Load8Indexed => Operation::Load8Indexed {
            base_operand: 0,
            index_operand: 1,
        },
        Kind::Load16Indexed => Operation::LoadScaledIndex {
            base_operand: 0,
            index_operand: 1,
            element_bytes: 2,
        },
        Kind::Load32Indexed => Operation::LoadScaledIndex {
            base_operand: 0,
            index_operand: 1,
            element_bytes: 4,
        },
        Kind::Load64Indexed => Operation::LoadScaledIndex {
            base_operand: 0,
            index_operand: 1,
            element_bytes: 8,
        },
        Kind::LoadIndexed {
            byte_offset,
            byte_size,
            scale,
            ..
        } => Operation::LoadIndexed {
            base_operand: 0,
            index_operand: 1,
            byte_offset,
            byte_size,
            scale,
        },
        Kind::StoreIndexed {
            byte_offset,
            byte_size,
            scale,
        } => Operation::StoreIndexed {
            base_operand: 0,
            index_operand: 1,
            byte_offset,
            byte_size,
            scale,
        },
        Kind::CompareMemI64 {
            byte_offset,
            mem_on_left,
        } => Operation::CompareMemI64 {
            base_operand: 1,
            byte_offset,
            mem_on_left,
        },
        Kind::CompareMemI64Immediate {
            byte_offset,
            byte_size,
            ..
        } => Operation::CompareMemI64Immediate {
            base_operand: 0,
            byte_offset,
            byte_size,
        },
        Kind::AddMemI64 { byte_offset } => Operation::AddMemI64 {
            base_operand: 1,
            byte_offset,
        },
        Kind::HostedWriteByteI32 { slot } => Operation::HostedWriteByteI32 { slot },
        Kind::SaveFloatingControl { slot } => Operation::SaveFloatingControl { slot },
        Kind::RestoreFloatingControl { slot } => Operation::RestoreFloatingControl { slot },
        Kind::Store64 { slot, byte_offset } => Operation::Store64 { slot, byte_offset },
        Kind::Load8Frame { slot, byte_offset } => Operation::LoadFrame {
            slot,
            byte_offset,
            byte_size: 1,
        },
        Kind::Load16Frame { slot, byte_offset } => Operation::LoadFrame {
            slot,
            byte_offset,
            byte_size: 2,
        },
        Kind::Load32Frame { slot, byte_offset } => Operation::LoadFrame {
            slot,
            byte_offset,
            byte_size: 4,
        },
        Kind::Load64Frame { slot, byte_offset } | Kind::LoadFloat64Frame { slot, byte_offset } => {
            Operation::LoadFrame {
                slot,
                byte_offset,
                byte_size: 8,
            }
        }
        Kind::PackedLoad256Frame { slot, byte_offset } => Operation::LoadFrame {
            slot,
            byte_offset,
            byte_size: 32,
        },
        Kind::PackedLoad512Frame { slot, byte_offset } => Operation::LoadFrame {
            slot,
            byte_offset,
            byte_size: 64,
        },
        Kind::PackedLoad128Frame { slot, byte_offset } => Operation::LoadFrame {
            slot,
            byte_offset,
            byte_size: 16,
        },
        Kind::PackedLoad128FramePair { slot, byte_offset } => Operation::LoadFrame {
            slot,
            byte_offset,
            byte_size: 32,
        },
        Kind::Store8Frame { slot, byte_offset } => Operation::StoreFrame {
            slot,
            byte_offset,
            byte_size: 1,
        },
        Kind::Store16Frame { slot, byte_offset } => Operation::StoreFrame {
            slot,
            byte_offset,
            byte_size: 2,
        },
        Kind::Store32Frame { slot, byte_offset } => Operation::StoreFrame {
            slot,
            byte_offset,
            byte_size: 4,
        },
        Kind::StoreFloat64Frame { slot, byte_offset } => Operation::StoreFrame {
            slot,
            byte_offset,
            byte_size: 8,
        },
        Kind::PackedStore256Frame { slot, byte_offset } => Operation::StoreFrame {
            slot,
            byte_offset,
            byte_size: 32,
        },
        Kind::PackedStore512Frame { slot, byte_offset } => Operation::StoreFrame {
            slot,
            byte_offset,
            byte_size: 64,
        },
        Kind::PackedStore128Frame { slot, byte_offset } => Operation::StoreFrame {
            slot,
            byte_offset,
            byte_size: 16,
        },
        Kind::PackedStore128FramePair { slot, byte_offset } => Operation::StoreFrame {
            slot,
            byte_offset,
            byte_size: 32,
        },
        Kind::FrameAddress { slot, byte_offset } => Operation::FrameAddress { slot, byte_offset },
        _ => return false,
    };
    operation == expected
}

fn validate_baseline(
    target: NativeTarget,
    instruction: SelectedInstructionId,
    kind: SelectedInstructionKind,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    row: &SelectedFormEncodingRow,
    encoded: &SelectedFormEncodedRowStore,
) -> Result<(), Error> {
    if row.address.is_some() {
        return Err(Error::ArtifactMismatch);
    }
    let (bytes, footprint) = encoded_row(row, encoded)?;
    validate_baseline_encoded(
        target,
        instruction,
        kind,
        machine,
        physical,
        false,
        bytes,
        footprint,
    )
}

fn validate_baseline_encoded(
    target: NativeTarget,
    instruction: SelectedInstructionId,
    kind: SelectedInstructionKind,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    has_address: bool,
    bytes: &[u8],
    footprint: &SelectedFormDecodedFootprint,
) -> Result<(), Error> {
    if has_address {
        return Err(Error::ArtifactMismatch);
    }
    let views = operand_views(machine);
    let views = views.as_slice();
    match target.architecture {
        Architecture::X86_64 => {
            let decoded = if kind == SelectedInstructionKind::HostedExitProcessI32 {
                isa_x86_64::validate_x86_64_selected_hosted_exit_process_form(
                    target,
                    physical,
                    kind,
                    machine.alternative.key,
                    views,
                    bytes,
                )
            } else {
                validate_x86_64_selected_form_encoding(
                    physical,
                    kind,
                    machine.alternative.key,
                    views,
                    bytes,
                )
            };
            admit_decoded_row!(
                decoded,
                |_| Error::ArtifactMismatch,
                instruction,
                machine,
                bytes.len(),
                footprint
            )
        }
        Architecture::Aarch64 => {
            let decoded = if kind == SelectedInstructionKind::HostedExitProcessI32 {
                isa_aarch64::validate_aarch64_selected_hosted_exit_process_form(
                    target,
                    physical,
                    kind,
                    machine.alternative.key,
                    views,
                    bytes,
                )
            } else if matches!(
                kind,
                SelectedInstructionKind::RegisterAccess {
                    operation: selected_instructions::RegisterOperation::CpuFeatureProbe(_)
                }
            ) {
                isa_aarch64::encode_cpu_probe(
                    target,
                    physical,
                    kind,
                    machine.alternative.key,
                    views,
                )
                .and_then(|expected| {
                    if expected.bytes() == bytes {
                        Ok(expected)
                    } else {
                        Err(isa_aarch64::Aarch64SelectedFormEncodingError::EncodedFormMismatch)
                    }
                })
            } else {
                validate_aarch64_selected_form_encoding(
                    physical,
                    kind,
                    machine.alternative.key,
                    views,
                    bytes,
                )
            };
            admit_decoded_row!(
                decoded,
                |_| Error::ArtifactMismatch,
                instruction,
                machine,
                bytes.len(),
                footprint
            )
        }
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => Err(Error::ArtifactMismatch),
    }
}

fn encoded_row<'a>(
    row: &SelectedFormEncodingRow,
    encoded: &'a SelectedFormEncodedRowStore,
) -> Result<(&'a [u8], &'a SelectedFormDecodedFootprint), Error> {
    if !matches!(row.state, SelectedFormEncodingState::Encoded) {
        return Err(Error::ArtifactMismatch);
    }
    encoded.encoded(row).ok_or(Error::ArtifactMismatch)
}

fn external_operands_match(
    machine: &PostAllocationMachineInstruction,
    operands: &[u16],
    actual: &[RegisterViewId],
) -> bool {
    operands.len() == actual.len()
        && operands.iter().zip(actual).all(|(&operand, &view)| {
            machine
                .operand_footprint(operand)
                .is_some_and(|row| row.view == view)
        })
}

fn all_external_operands_resolve(
    machine: &PostAllocationMachineInstruction,
    effects: &MachineEncodedEffects,
) -> Result<(), Error> {
    let ok = effects
        .external_operand_reads
        .iter()
        .chain(&effects.external_operand_writes)
        .all(|&operand| machine.operand_footprint(operand).is_some());
    if !ok {
        return Err(Error::OperandFootprintMismatch(machine.instruction));
    }
    Ok(())
}

fn retained_matches_parts(
    retained: &SelectedFormDecodedFootprint,
    register_reads: &[RegisterViewId],
    register_writes: &[RegisterViewId],
    effects: &MachineEncodedEffects,
) -> bool {
    retained.register_reads == register_reads
        && retained.register_writes == register_writes
        && retained.implicit_defs == effects.implicit_unit_defs
        && retained.implicit_clobbers == effects.implicit_unit_clobbers
        && &retained.encoded == effects
}

fn retained_matches_effects(
    machine: &PostAllocationMachineInstruction,
    retained: &SelectedFormDecodedFootprint,
    effects: &MachineEncodedEffects,
) -> bool {
    external_operands_match(
        machine,
        &effects.external_operand_reads,
        &retained.register_reads,
    ) && external_operands_match(
        machine,
        &effects.external_operand_writes,
        &retained.register_writes,
    ) && retained.implicit_defs == effects.implicit_unit_defs
        && retained.implicit_clobbers == effects.implicit_unit_clobbers
        && &retained.encoded == effects
}

fn admit_decoded_parts(
    instruction: SelectedInstructionId,
    machine: &PostAllocationMachineInstruction,
    bytes: usize,
    retained: &SelectedFormDecodedFootprint,
    register_reads: &[RegisterViewId],
    register_writes: &[RegisterViewId],
    effects: &MachineEncodedEffects,
) -> Result<(), Error> {
    if !external_operands_match(machine, &effects.external_operand_reads, register_reads)
        || !external_operands_match(machine, &effects.external_operand_writes, register_writes)
    {
        return Err(Error::OperandFootprintMismatch(instruction));
    }
    if effects != &machine.alternative.encoded {
        return Err(Error::ImplicitFootprintMismatch(instruction));
    }
    validate_size(instruction, machine.alternative.size, bytes)?;
    if !retained_matches_parts(retained, register_reads, register_writes, effects) {
        return Err(Error::ArtifactMismatch);
    }
    Ok(())
}

fn admit_decoded_effects(
    instruction: SelectedInstructionId,
    machine: &PostAllocationMachineInstruction,
    bytes: usize,
    retained: &SelectedFormDecodedFootprint,
    effects: &MachineEncodedEffects,
) -> Result<(), Error> {
    all_external_operands_resolve(machine, effects)?;
    if effects != &machine.alternative.encoded {
        return Err(Error::ImplicitFootprintMismatch(instruction));
    }
    validate_size(instruction, machine.alternative.size, bytes)?;
    if !retained_matches_effects(machine, retained, effects) {
        return Err(Error::ArtifactMismatch);
    }
    Ok(())
}

pub fn validate_size(
    instruction: SelectedInstructionId,
    knowledge: MachineSizeKnowledge,
    actual: usize,
) -> Result<(), Error> {
    let actual = u16::try_from(actual).map_err(|_| Error::SizeDeclarationMismatch(instruction))?;
    let matches = match knowledge {
        MachineSizeKnowledge::ExactBytes(expected) => actual == expected,
        MachineSizeKnowledge::EncoderResolved {
            minimum_bytes,
            maximum_bytes,
        } => actual >= minimum_bytes && maximum_bytes.is_none_or(|maximum| actual <= maximum),
    };
    if !matches {
        return Err(Error::SizeDeclarationMismatch(instruction));
    }
    Ok(())
}

// Keeps operand view/access lists on the stack for instructions with <= 8 operands (the vast
// majority), spilling to the heap only for wider call or vector forms.
enum InlineSlice<T: Copy> {
    Empty,
    Stack { buf: [T; 8], len: usize },
    Heap(Vec<T>),
}

impl<T: Copy> InlineSlice<T> {
    fn from_iter<I: ExactSizeIterator<Item = T>>(mut iter: I) -> Self {
        let len = iter.len();
        if len == 0 {
            return Self::Empty;
        }
        if len <= 8 {
            let first = iter.next().expect("non-empty ExactSizeIterator");
            let mut buf = [first; 8];
            for slot in &mut buf[1..len] {
                if let Some(value) = iter.next() {
                    *slot = value;
                }
            }
            Self::Stack { buf, len }
        } else {
            Self::Heap(iter.collect())
        }
    }

    fn as_slice(&self) -> &[T] {
        match self {
            Self::Empty => &[],
            Self::Stack { buf, len } => &buf[..*len],
            Self::Heap(vec) => vec.as_slice(),
        }
    }
}

impl<T: Copy> std::ops::Deref for InlineSlice<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

fn operand_views(machine: &PostAllocationMachineInstruction) -> InlineSlice<RegisterViewId> {
    InlineSlice::from_iter(machine.operands.iter().map(|operand| operand.view))
}

fn operand_accesses(
    machine: &PostAllocationMachineInstruction,
) -> InlineSlice<RegisterOperandAccess> {
    InlineSlice::from_iter(machine.operands.iter().map(|operand| operand.access))
}

fn validate_scalar_call(
    target: NativeTarget,
    constraint: register_model::RegisterConstraintKey,
    instruction: SelectedInstructionId,
    kind: SelectedInstructionKind,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    row: &SelectedFormEncodingRow,
    encoded: &SelectedFormEncodedRowStore,
) -> Result<(), Error> {
    if kind
        .call_target()
        .is_some_and(|target| target.indirect_code_offset().is_some())
    {
        let (bytes, footprint) = encoded_row(row, encoded)?;
        let views = operand_views(machine);
        let (expected_bytes, effects) = match target.architecture {
            Architecture::Aarch64 => isa_aarch64::encode_aarch64_selected_dynamic_call_template(
                target,
                physical,
                kind,
                machine.alternative.key,
                &views,
                &machine.alternative.encoded,
            )
            .map_err(Error::Aarch64ScalarCall)?,
            Architecture::X86_64 => isa_x86_64::encode_x86_64_selected_dynamic_call_template(
                target,
                physical,
                kind,
                machine.alternative.key,
                &views,
                &machine.alternative.encoded,
            )
            .map_err(Error::X86_64ScalarCall)?,
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => {
                return Err(Error::ArtifactMismatch);
            }
        };
        all_external_operands_resolve(machine, &effects)?;
        if bytes != expected_bytes || !retained_matches_effects(machine, footprint, &effects) {
            return Err(Error::ArtifactMismatch);
        }
        if effects != machine.alternative.encoded {
            return Err(Error::ImplicitFootprintMismatch(instruction));
        }
        validate_size(instruction, machine.alternative.size, bytes.len())?;
        return Ok(());
    }
    let SelectedFormEncodingState::UnresolvedInternalMachineCall { fixup } = &row.state else {
        return Err(Error::ArtifactMismatch);
    };
    let Some((bytes, footprint)) = encoded.encoded(row) else {
        return Err(Error::ArtifactMismatch);
    };
    if fixup.state != SelectedFormInternalMachineFixupState::UnresolvedZeroFieldV1
        || fixup.addend != 0
    {
        return Err(Error::ArtifactMismatch);
    }
    let views = operand_views(machine);
    match target.architecture {
        Architecture::X86_64 => {
            let target_kind = match fixup.kind {
                SelectedFormInternalMachineFixupKind::X86Relative32FromNextInstructionToInternalMachineV1 => {
                    X86_64ScalarCallFixupKind::Relative32FromNextInstructionToInternalMachineV1
                }
                SelectedFormInternalMachineFixupKind::X86JumpRelative32FromNextInstructionToInternalMachineV1 => {
                    X86_64ScalarCallFixupKind::JumpRelative32FromNextInstructionToInternalMachineV1
                }
                SelectedFormInternalMachineFixupKind::Aarch64BranchLinkImmediate26FromInstructionToInternalMachineV1 | SelectedFormInternalMachineFixupKind::Aarch64BranchImmediate26FromInstructionToInternalMachineV1 => return Err(Error::ArtifactMismatch),
            };
            let validated = validate_x86_64_selected_scalar_call_template(
                target,
                constraint,
                physical,
                kind,
                machine.alternative.key,
                &views,
                &machine.alternative.encoded,
                bytes,
                X86_64ScalarCallFixup {
                    kind: target_kind,
                    state: X86_64ScalarCallFixupState::UnresolvedZeroFieldV1,
                    callee: fixup.callee,
                    opcode_byte_offset: fixup.opcode_row_offset,
                    patch_byte_offset: fixup.patch_row_offset,
                    reference_byte_offset: fixup.reference_row_offset,
                    patch_byte_width: fixup.patch_byte_width,
                },
            )
            .map_err(|_| Error::ArtifactMismatch)?;
            admit_decoded_effects(
                instruction,
                machine,
                bytes.len(),
                footprint,
                validated.effects(),
            )
        }
        Architecture::Aarch64 => {
            let target_kind = match fixup.kind {
                SelectedFormInternalMachineFixupKind::Aarch64BranchLinkImmediate26FromInstructionToInternalMachineV1 => {
                    Aarch64ScalarCallFixupKind::SignedImmediate26WordsFromInstructionToInternalMachineV1
                }
                SelectedFormInternalMachineFixupKind::Aarch64BranchImmediate26FromInstructionToInternalMachineV1 => {
                    Aarch64ScalarCallFixupKind::BranchImmediate26WordsFromInstructionToInternalMachineV1
                }
                SelectedFormInternalMachineFixupKind::X86Relative32FromNextInstructionToInternalMachineV1 | SelectedFormInternalMachineFixupKind::X86JumpRelative32FromNextInstructionToInternalMachineV1 => return Err(Error::ArtifactMismatch),
            };
            let validated = validate_aarch64_selected_scalar_call_template(
                target,
                physical,
                kind,
                machine.alternative.key,
                &views,
                &machine.alternative.encoded,
                bytes,
                Aarch64ScalarCallFixup {
                    kind: target_kind,
                    state: Aarch64ScalarCallFixupState::UnresolvedZeroImmediateV1,
                    callee: fixup.callee,
                    opcode_byte_offset: fixup.opcode_row_offset,
                    patch_byte_offset: fixup.patch_row_offset,
                    reference_byte_offset: fixup.reference_row_offset,
                    patch_byte_width: fixup.patch_byte_width,
                },
            )
            .map_err(|_| Error::ArtifactMismatch)?;
            admit_decoded_effects(
                instruction,
                machine,
                bytes.len(),
                footprint,
                validated.effects(),
            )
        }
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => Err(Error::ArtifactMismatch),
    }
}

fn validate_normalized_foreign_call(
    target: NativeTarget,
    selected_function: &SelectedFunction,
    instruction: SelectedInstructionId,
    kind: SelectedInstructionKind,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    row: &SelectedFormEncodingRow,
    encoded: &SelectedFormEncodedRowStore,
) -> Result<(), Error> {
    let record = normalized_foreign_call_record(
        target,
        instruction,
        kind,
        &selected_function.normalized_foreign_calls,
    )?;
    if record.call.binding.table_dispatch().is_some() {
        if !matches!(row.state, SelectedFormEncodingState::Encoded) {
            return Err(Error::ArtifactMismatch);
        }
        let (bytes, retained) = encoded.encoded(row).ok_or(Error::ArtifactMismatch)?;
        let accesses = operand_accesses(machine);
        return match target.architecture {
            Architecture::X86_64 => admit_decoded_row!(
                isa_x86_64::validate_x86_64_selected_table_call_form(
                    record,
                    machine.alternative.key,
                    &operand_views(machine),
                    &accesses,
                    bytes,
                ),
                Error::X86_64,
                instruction,
                machine,
                bytes.len(),
                retained
            ),
            Architecture::Aarch64 => admit_decoded_row!(
                isa_aarch64::validate_aarch64_selected_table_call_form(
                    record,
                    machine.alternative.key,
                    &operand_views(machine),
                    &accesses,
                    bytes,
                ),
                Error::Aarch64,
                instruction,
                machine,
                bytes.len(),
                retained
            ),
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => Err(Error::ArtifactMismatch),
        };
    }
    if let Some(binding) = record.call.binding.system_call() {
        let (bytes, footprint) = encoded_row(row, encoded)?;
        if !record.call.callbacks.is_empty() {
            return Err(Error::ArtifactMismatch);
        }
        let views = operand_views(machine);
        let accesses = operand_accesses(machine);
        return match target.architecture {
            Architecture::X86_64 => admit_decoded_row!(
                isa_x86_64::validate_x86_64_selected_system_call_form(
                    target,
                    physical,
                    kind,
                    machine.alternative.key,
                    &views,
                    &accesses,
                    binding.number,
                    bytes,
                ),
                |_| Error::ArtifactMismatch,
                instruction,
                machine,
                bytes.len(),
                footprint
            ),
            Architecture::Aarch64 => admit_decoded_row!(
                isa_aarch64::validate_aarch64_selected_system_call_form(
                    target,
                    physical,
                    kind,
                    machine.alternative.key,
                    &views,
                    &accesses,
                    binding.number,
                    bytes,
                ),
                |_| Error::ArtifactMismatch,
                instruction,
                machine,
                bytes.len(),
                footprint
            ),
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => Err(Error::ArtifactMismatch),
        };
    }
    let SelectedFormEncodingState::UnresolvedNormalizedForeignCall { fixup } = &row.state else {
        return Err(Error::ArtifactMismatch);
    };
    let Some((bytes, footprint)) = encoded.encoded(row) else {
        return Err(Error::ArtifactMismatch);
    };
    let fixed = record.call.binding.fixed_activation().is_some();
    let expected = if fixed {
        SelectedFormNormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1
    } else {
        SelectedFormNormalizedForeignCallFixupState::UnresolvedImportFieldV1
    };
    if fixup.state != expected || fixup.addend != 0 {
        return Err(Error::ArtifactMismatch);
    }
    #[allow(clippy::wildcard_enum_match_arm)]
    // Subset dispatch over 595+ variant SelectedInstructionKind catalog.
    let (boundary, ordinal) = match kind {
        SelectedInstructionKind::NormalizedForeignCall { boundary, ordinal } => (boundary, ordinal),
        _ => return Err(Error::ArtifactMismatch),
    };
    if fixup.boundary != boundary || fixup.ordinal != ordinal {
        return Err(Error::ArtifactMismatch);
    }
    let views = operand_views(machine);
    let accesses = operand_accesses(machine);
    match target.architecture {
        Architecture::X86_64 => {
            let target_kind = match fixup.kind {
                SelectedFormNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1 => {
                    X86_64NormalizedForeignCallFixupKind::Relative32FromNextInstructionToNormalizedForeignImportV1
                }
                _ => return Err(Error::ArtifactMismatch),
            };
            let (destinations, callbacks) = x86_64_callback_replay(fixup)?;
            let validated = validate_x86_64_selected_normalized_foreign_call_template(
                target,
                physical,
                kind,
                machine.alternative.key,
                &views,
                &accesses,
                &machine.alternative.encoded,
                bytes,
                X86_64NormalizedForeignCallFixup {
                    kind: target_kind,
                    state: if fixed {
                        X86_64NormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1
                    } else {
                        X86_64NormalizedForeignCallFixupState::UnresolvedImportFieldV1
                    },
                    boundary: fixup.boundary,
                    ordinal: fixup.ordinal,
                    opcode_byte_offset: fixup.opcode_row_offset,
                    patch_byte_offset: fixup.patch_row_offset,
                    reference_byte_offset: fixup.reference_row_offset,
                    patch_byte_width: fixup.patch_byte_width,
                    callbacks,
                },
                &destinations,
                record,
            )
            .map_err(|_| Error::ArtifactMismatch)?;
            admit_decoded_effects(
                instruction,
                machine,
                bytes.len(),
                footprint,
                validated.effects(),
            )
        }
        Architecture::Aarch64 => {
            let target_kind = match fixup.kind {
                SelectedFormNormalizedForeignCallFixupKind::Aarch64BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1 => {
                    Aarch64NormalizedForeignCallFixupKind::BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1
                }
                _ => return Err(Error::ArtifactMismatch),
            };
            let (destinations, callbacks) = aarch64_callback_replay(fixup)?;
            let validated = validate_aarch64_selected_normalized_foreign_call_template(
                target,
                physical,
                kind,
                machine.alternative.key,
                &views,
                &accesses,
                &machine.alternative.encoded,
                bytes,
                Aarch64NormalizedForeignCallFixup {
                    kind: target_kind,
                    state: if fixed {
                        Aarch64NormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1
                    } else {
                        Aarch64NormalizedForeignCallFixupState::UnresolvedImportFieldV1
                    },
                    boundary: fixup.boundary,
                    ordinal: fixup.ordinal,
                    opcode_byte_offset: fixup.opcode_row_offset,
                    patch_byte_offset: fixup.patch_row_offset,
                    reference_byte_offset: fixup.reference_row_offset,
                    patch_byte_width: fixup.patch_byte_width,
                    callbacks,
                },
                &destinations,
                record,
            )
            .map_err(|_| Error::ArtifactMismatch)?;
            admit_decoded_effects(
                instruction,
                machine,
                bytes.len(),
                footprint,
                validated.effects(),
            )
        }
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => Err(Error::ArtifactMismatch),
    }
}

fn x86_64_callback_replay(
    fixup: &machine_code::SelectedFormNormalizedForeignCallFixup,
) -> Result<
    (
        Vec<X86_64CallbackMaterializationDestination>,
        Vec<X86_64CallbackAddressMaterialization>,
    ),
    Error,
> {
    let mut destinations = Vec::with_capacity(fixup.callbacks.len());
    let mut callbacks = Vec::with_capacity(fixup.callbacks.len());
    for callback in &fixup.callbacks {
        let machine_code::SelectedFormCallbackMaterializationEncoding::X86_64Relative32 {
            patch_row_offset,
        } = callback.encoding
        else {
            return Err(Error::ArtifactMismatch);
        };
        let destination = match callback.destination.clone() {
            machine_code::CallbackAddressDestination::Register(register) => {
                X86_64CallbackMaterializationDestination::Register(register)
            }
            machine_code::CallbackAddressDestination::RecordField {
                root_register,
                placements,
            } => X86_64CallbackMaterializationDestination::RecordField {
                root_register,
                placements,
            },
            machine_code::CallbackAddressDestination::OutgoingStack { byte_offset } => {
                X86_64CallbackMaterializationDestination::OutgoingStack { byte_offset }
            }
        };
        destinations.push(destination.clone());
        callbacks.push(X86_64CallbackAddressMaterialization {
            destination,
            materialization_byte_offset: callback.code_row_offset,
            materialization_byte_count: callback.code_byte_count,
            relocation_byte_offset: patch_row_offset,
        });
    }
    Ok((destinations, callbacks))
}

fn aarch64_callback_replay(
    fixup: &machine_code::SelectedFormNormalizedForeignCallFixup,
) -> Result<
    (
        Vec<Aarch64CallbackMaterializationDestination>,
        Vec<Aarch64CallbackAddressMaterialization>,
    ),
    Error,
> {
    let mut destinations = Vec::with_capacity(fixup.callbacks.len());
    let mut callbacks = Vec::with_capacity(fixup.callbacks.len());
    for callback in &fixup.callbacks {
        let machine_code::SelectedFormCallbackMaterializationEncoding::Aarch64PageAddress {
            page_patch_row_offset,
            page_offset_patch_row_offset,
        } = callback.encoding
        else {
            return Err(Error::ArtifactMismatch);
        };
        let destination = match callback.destination.clone() {
            machine_code::CallbackAddressDestination::Register(register) => {
                Aarch64CallbackMaterializationDestination::Register(register)
            }
            machine_code::CallbackAddressDestination::RecordField {
                root_register,
                placements,
            } => Aarch64CallbackMaterializationDestination::RecordField {
                root_register,
                placements,
            },
            machine_code::CallbackAddressDestination::OutgoingStack { .. } => {
                return Err(Error::ArtifactMismatch);
            }
        };
        destinations.push(destination.clone());
        callbacks.push(Aarch64CallbackAddressMaterialization {
            destination,
            materialization_byte_offset: callback.code_row_offset,
            materialization_byte_count: callback.code_byte_count,
            page_relocation_byte_offset: page_patch_row_offset,
            page_offset_relocation_byte_offset: page_offset_patch_row_offset,
        });
    }
    Ok((destinations, callbacks))
}

#[cfg(test)]
mod tests {
    use machine_code::{
        SelectedFormDecodedFootprint, SelectedFormEncoding, SelectedFormEncodingCounts,
    };
    use post_allocation_machine::{
        PhysicalAddressOperation as Operation, PhysicalOperandFootprint,
        PostAllocationMachineInstruction,
    };
    use register_model::{
        RegisterClassId, RegisterOperandAccess, RegisterUnitList, RegisterWriteSemantics,
    };
    use selected_instructions::{
        FrameStorageSlotId, LocalStorageSlotId, MachineAlternative,
        MachineAlternativeApplicability, MachineAlternativeFamily, MachineAlternativeKey,
        MachineLatencyKnowledge, MachineSizeKnowledge, PackedByteWidth, RegisterOperation,
        SelectedInstructionId, SelectedInstructionKind as Kind, VirtualRegisterId,
    };
    use semantic_vocabulary::OperationId;
    use target::{Aarch64TargetFeature, CpuFeature, NativeTarget};

    use super::{Error, admits_address_operation, validate_aggregate, validate_baseline_encoded};

    #[test]
    fn raw_encoding_rejects_counts_that_differ_from_its_rows() {
        let mut program = SelectedFormEncoding {
            machine: post_allocation_machine::PostAllocationMachinePlanHandle::of(
                machine_code::test_support::placeholder_machine(),
            ),
            rows: vec![],
            encoded: Default::default(),
            frame: None,
            counts: SelectedFormEncodingCounts::default(),
        };
        validate_aggregate(&program).unwrap();
        program.counts.ordinary_encoded = 1;
        assert!(matches!(
            validate_aggregate(&program),
            Err(Error::ArtifactMismatch)
        ));
    }

    #[test]
    fn admits_address_operation_binds_exact_slots_offsets_widths_and_operands() {
        let slot_a = FrameStorageSlotId::Local(LocalStorageSlotId::Spill {
            register: VirtualRegisterId(1),
        });
        let slot_b = FrameStorageSlotId::Local(LocalStorageSlotId::Spill {
            register: VirtualRegisterId(2),
        });
        let boundary_a = LocalStorageSlotId::Boundary {
            operation: OperationId::new(1).unwrap(),
        };
        let boundary_b = LocalStorageSlotId::Boundary {
            operation: OperationId::new(2).unwrap(),
        };

        assert!(admits_address_operation(
            Kind::Load64Frame {
                slot: slot_a,
                byte_offset: 8,
            },
            Operation::LoadFrame {
                slot: slot_a,
                byte_offset: 8,
                byte_size: 8,
            }
        ));
        assert!(!admits_address_operation(
            Kind::Load64Frame {
                slot: slot_a,
                byte_offset: 8,
            },
            Operation::LoadFrame {
                slot: slot_b,
                byte_offset: 8,
                byte_size: 8,
            }
        ));
        assert!(!admits_address_operation(
            Kind::Load64Frame {
                slot: slot_a,
                byte_offset: 8,
            },
            Operation::LoadFrame {
                slot: slot_a,
                byte_offset: 16,
                byte_size: 8,
            }
        ));
        assert!(admits_address_operation(
            Kind::FrameAddress {
                slot: slot_a,
                byte_offset: 4,
            },
            Operation::FrameAddress {
                slot: slot_a,
                byte_offset: 4,
            }
        ));
        assert!(!admits_address_operation(
            Kind::FrameAddress {
                slot: slot_a,
                byte_offset: 4,
            },
            Operation::FrameAddress {
                slot: slot_b,
                byte_offset: 4,
            }
        ));
        assert!(!admits_address_operation(
            Kind::Store64 {
                slot: slot_a,
                byte_offset: 0,
            },
            Operation::Store64 {
                slot: slot_a,
                byte_offset: 8,
            }
        ));
        assert!(admits_address_operation(
            Kind::Load64 { byte_offset: 16 },
            Operation::Load64 {
                base_operand: 0,
                byte_offset: 16,
            }
        ));
        assert!(!admits_address_operation(
            Kind::Load64 { byte_offset: 16 },
            Operation::Load64 {
                base_operand: 1,
                byte_offset: 16,
            }
        ));
        assert!(!admits_address_operation(
            Kind::Load64 { byte_offset: 16 },
            Operation::Load64 {
                base_operand: 0,
                byte_offset: 24,
            }
        ));
        assert!(!admits_address_operation(
            Kind::Store {
                byte_offset: 4,
                byte_size: 4,
            },
            Operation::Store {
                base_operand: 0,
                byte_offset: 4,
                byte_size: 8,
            }
        ));
        assert!(!admits_address_operation(
            Kind::LoadPacked {
                byte_offset: 0,
                width: PackedByteWidth::Three,
            },
            Operation::LoadPacked {
                base_operand: 0,
                byte_offset: 0,
                width: PackedByteWidth::Five,
            }
        ));
        assert!(!admits_address_operation(
            Kind::Load8Indexed,
            Operation::Load8Indexed {
                base_operand: 1,
                index_operand: 0,
            }
        ));
        assert!(admits_address_operation(
            Kind::SaveFloatingControl { slot: boundary_a },
            Operation::SaveFloatingControl { slot: boundary_a }
        ));
        assert!(!admits_address_operation(
            Kind::SaveFloatingControl { slot: boundary_a },
            Operation::SaveFloatingControl { slot: boundary_b }
        ));
    }

    #[test]
    fn baseline_validator_accepts_aarch64_cpu_feature_probe_and_rejects_tampering() {
        let target = NativeTarget::linux_arm64();
        let physical = isa_aarch64::validated_aarch64_physical_register_model();
        let destination = physical.model().view_named("x12").unwrap();
        let kind = Kind::RegisterAccess {
            operation: RegisterOperation::CpuFeatureProbe(CpuFeature::Aarch64(
                Aarch64TargetFeature::DotProd,
            )),
        };
        let key = MachineAlternativeKey {
            family: MachineAlternativeFamily::CpuFeatureProbe,
            variant: 0,
        };
        let encoded =
            isa_aarch64::encode_cpu_probe(target, physical, kind, key, &[destination.id]).unwrap();
        let effects = encoded.footprint().encoded.clone();
        let machine = PostAllocationMachineInstruction {
            instruction: SelectedInstructionId(3),
            alternative: std::sync::Arc::new(MachineAlternative {
                key,
                applicability: MachineAlternativeApplicability::Always,
                size: MachineSizeKnowledge::ExactBytes(encoded.bytes().len() as u16),
                latency: MachineLatencyKnowledge::StableBaselineUnavailable,
                encoded: effects.clone(),
            }),
            address: None,
            operands: Box::new([PhysicalOperandFootprint {
                operand: 0,
                virtual_register: VirtualRegisterId(0),
                class: RegisterClassId(0),
                view: destination.id,
                access: RegisterOperandAccess::Def,
                storage_units: RegisterUnitList::from_slice(&destination.units),
                read_units: RegisterUnitList::default(),
                write_units: RegisterUnitList::from_slice(&destination.units),
                write_semantics: Some(RegisterWriteSemantics::ExactView),
            }]),
            implicit_unit_uses: RegisterUnitList::from_slice(&effects.implicit_unit_uses),
            implicit_unit_defs: RegisterUnitList::from_slice(&effects.implicit_unit_defs),
            implicit_unit_clobbers: RegisterUnitList::from_slice(&effects.implicit_unit_clobbers),
            unit_uses: RegisterUnitList::from_slice(&effects.implicit_unit_uses),
            unit_defs: RegisterUnitList::from_slice(&destination.units),
            unit_clobbers: RegisterUnitList::from_slice(&effects.implicit_unit_clobbers),
        };
        let footprint = SelectedFormDecodedFootprint {
            register_reads: encoded.footprint().register_reads.clone(),
            register_writes: encoded.footprint().register_writes.clone(),
            implicit_defs: effects.implicit_unit_defs.clone(),
            implicit_clobbers: effects.implicit_unit_clobbers.clone(),
            encoded: effects,
        };
        validate_baseline_encoded(
            target,
            SelectedInstructionId(3),
            kind,
            &machine,
            physical,
            false,
            encoded.bytes(),
            &footprint,
        )
        .unwrap();

        let mut tampered = encoded.bytes().to_vec();
        tampered[0] ^= 0xff;
        assert!(matches!(
            validate_baseline_encoded(
                target,
                SelectedInstructionId(3),
                kind,
                &machine,
                physical,
                false,
                &tampered,
                &footprint,
            ),
            Err(Error::ArtifactMismatch)
        ));
        assert!(matches!(
            validate_baseline_encoded(
                NativeTarget::macos_arm64(),
                SelectedInstructionId(3),
                kind,
                &machine,
                physical,
                false,
                encoded.bytes(),
                &footprint,
            ),
            Err(Error::ArtifactMismatch)
        ));
    }
}
