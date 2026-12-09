/*
We encode one selected instruction and its paired post-allocation physical
machine instruction into a `SelectedFormEncodingRow` and intern its bytes and
decoded footprint into the shared `SelectedFormEncodedRowStore`
(`:RouteDrivenEncoding`).

Each `SelectedInstructionKind` declares its encoding route (`route_of`):
- `RowRoute::ResolvedAddress` requires a resolved physical address whose
  operation encoding admission accepts for the kind
  (`admits_address_operation`) and encodes the frame, memory, or hosted
  byte-channel instruction form.
- `RowRoute::InternalCallTemplate` encodes a dynamic call or a direct internal
  scalar call template carrying an `UnresolvedInternalMachineCall` fixup.
- `RowRoute::NormalizedForeignCallTemplate` resolves the function's
  `SelectedNormalizedForeignCall` record (`normalized_foreign_call_record`) and
  encodes a table-dispatched call, direct system call, or foreign import call
  template with callback materializations.
- `RowRoute::ByteLiteralAddress` encodes a PC-relative byte-literal address
  (`lea [rip + disp32]` on x86-64, `adrp` + `add` on AArch64) with an
  `UnresolvedImageAddress` fixup.
- `RowRoute::DeferredControlFlow` records `DeferredControl` without bytes so
  stage 12 layout can encode the branch once block offsets are resolved.
- `RowRoute::Ordinary` encodes a self-contained scalar or hosted process-exit
  instruction.

Every non-address route rejects a present `ResolvedPhysicalAddress`, and every
encoded draft verifies that the ISA encoder's register reads, register writes,
implicit unit effects, and byte length match the machine alternative's
declarations before interning. These are the encoding contracts every build
enforces; encoding admission's byte replay runs only for an audited body.
*/

use calling_conventions::{NativePlace, ValueLocation};
use isa_aarch64::{
    AARCH64_BYTE_LITERAL_ADDRESS_PAGE_FIELD_OFFSET,
    AARCH64_BYTE_LITERAL_ADDRESS_PAGE_OFFSET_FIELD_OFFSET,
    Aarch64CallbackMaterializationDestination, Aarch64NormalizedForeignCallFixupKind,
    Aarch64NormalizedForeignCallFixupState, Aarch64ScalarCallFixupKind,
    Aarch64ScalarCallFixupState, encode_aarch64_selected_form, encode_aarch64_selected_frame_form,
    encode_aarch64_selected_hosted_exit_process_form,
    encode_aarch64_selected_hosted_read_byte_form, encode_aarch64_selected_hosted_write_byte_form,
    encode_aarch64_selected_memory_form, encode_aarch64_selected_normalized_foreign_call_template,
    encode_aarch64_selected_scalar_call_template,
};
use isa_x86_64::{
    X86_64_BYTE_LITERAL_ADDRESS_FIELD_OFFSET, X86_64CallbackMaterializationDestination,
    X86_64NormalizedForeignCallFixupKind, X86_64NormalizedForeignCallFixupState,
    X86_64ScalarCallFixupKind, X86_64ScalarCallFixupState, encode_x86_64_selected_form,
    encode_x86_64_selected_frame_form, encode_x86_64_selected_hosted_exit_process_form,
    encode_x86_64_selected_hosted_read_byte_form, encode_x86_64_selected_hosted_write_byte_form,
    encode_x86_64_selected_memory_form, encode_x86_64_selected_normalized_foreign_call_template,
    encode_x86_64_selected_scalar_call_template,
};
use machine_code::{
    CallbackAddressDestination, DeferredControlEncodingReason, ImageAddressFields,
    ResolvedPhysicalAddress, SelectedFormCallbackMaterialization,
    SelectedFormCallbackMaterializationEncoding, SelectedFormDecodedFootprint,
    SelectedFormEncodedRowStore, SelectedFormEncodingRow, SelectedFormEncodingState,
    SelectedFormImageAddressFixup, SelectedFormInternalMachineFixup,
    SelectedFormInternalMachineFixupKind, SelectedFormInternalMachineFixupState,
    SelectedFormMachineDisposition, SelectedFormNormalizedForeignCallFixup,
    SelectedFormNormalizedForeignCallFixupKind, SelectedFormNormalizedForeignCallFixupState,
};
use post_allocation_machine::PostAllocationMachineInstruction;
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineAlternativeKey, MachineEncodedEffects, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedNormalizedForeignCall,
};
use target::{Architecture, NativeTarget};

use encoding_admission::OptimizedSelectedFormEncodingError as Error;
use encoding_admission::{admits_address_operation, normalized_foreign_call_record, validate_size};

macro_rules! selected_encoded_parts {
    ($encoded:expr) => {{
        let footprint = $encoded.footprint();
        (
            $encoded.bytes().to_vec(),
            footprint.register_reads.clone(),
            footprint.register_writes.clone(),
            footprint.encoded.clone(),
        )
    }};
}

mod calls;
mod instructions;

use calls::{encode_normalized_foreign_call, encode_scalar_call};
use instructions::{
    encode_address_routed, encode_scalar, validate_operand_footprint, validated_encoded_draft,
};

struct SelectedFormEncodedRowDraft {
    state: SelectedFormEncodingState,
    bytes: Vec<u8>,
    footprint: Option<SelectedFormDecodedFootprint>,
}

impl SelectedFormEncodedRowDraft {
    const fn encoded(
        state: SelectedFormEncodingState,
        bytes: Vec<u8>,
        footprint: SelectedFormDecodedFootprint,
    ) -> Self {
        Self {
            state,
            bytes,
            footprint: Some(footprint),
        }
    }

    const fn deferred(
        reason: DeferredControlEncodingReason,
        alternatives: std::sync::Arc<machine_code::EncodedControlAlternatives>,
    ) -> Self {
        Self {
            state: SelectedFormEncodingState::DeferredControl {
                reason,
                alternatives,
            },
            bytes: Vec::new(),
            footprint: None,
        }
    }

    fn retagged(self, state: SelectedFormEncodingState) -> Result<Self, Error> {
        if !matches!(self.state, SelectedFormEncodingState::Encoded) {
            return Err(Error::ArtifactMismatch);
        }
        Ok(Self { state, ..self })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HostedChannel {
    None,
    WriteByteI32,
    ReadByte,
    ExitProcessI32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RowRoute {
    ResolvedAddress { channel: HostedChannel },
    InternalCallTemplate,
    NormalizedForeignCallTemplate,
    ByteLiteralAddress,
    DeferredControlFlow,
    Ordinary { channel: HostedChannel },
}

fn route_of(kind: SelectedInstructionKind) -> RowRoute {
    use SelectedInstructionKind as Kind;
    match kind {
        Kind::AccessorScalarAccess { .. }
        | Kind::Store { .. }
        | Kind::AddressOffset { .. }
        | Kind::Load64 { .. }
        | Kind::LoadPacked { .. }
        | Kind::StorePacked { .. }
        | Kind::Load8 { .. }
        | Kind::Load16 { .. }
        | Kind::Load32 { .. }
        | Kind::Load8Indexed
        | Kind::Load16Indexed
        | Kind::Load32Indexed
        | Kind::Load64Indexed
        | Kind::LoadIndexed { .. }
        | Kind::StoreIndexed { .. }
        | Kind::CompareMemI64 { .. }
        | Kind::CompareMemI64Immediate { .. }
        | Kind::AddMemI64 { .. }
        | Kind::SaveFloatingControl { .. }
        | Kind::RestoreFloatingControl { .. }
        | Kind::Store64 { .. }
        | Kind::Load8Frame { .. }
        | Kind::Load16Frame { .. }
        | Kind::Load32Frame { .. }
        | Kind::Load64Frame { .. }
        | Kind::Store8Frame { .. }
        | Kind::Store16Frame { .. }
        | Kind::Store32Frame { .. }
        | Kind::PackedLoad128Frame { .. }
        | Kind::PackedStore128Frame { .. }
        | Kind::PackedLoad128FramePair { .. }
        | Kind::PackedStore128FramePair { .. }
        | Kind::LoadFloat64Frame { .. }
        | Kind::StoreFloat64Frame { .. }
        | Kind::FrameAddress { .. } => RowRoute::ResolvedAddress {
            channel: HostedChannel::None,
        },
        Kind::HostedReadByte { .. } => RowRoute::ResolvedAddress {
            channel: HostedChannel::ReadByte,
        },
        Kind::HostedWriteByteI32 { .. } => RowRoute::ResolvedAddress {
            channel: HostedChannel::WriteByteI32,
        },
        selected_instructions::selected_call_pattern!(..) => RowRoute::InternalCallTemplate,
        Kind::NormalizedForeignCall { .. } => RowRoute::NormalizedForeignCallTemplate,
        Kind::ImageAddress { .. } => RowRoute::ByteLiteralAddress,
        Kind::ConditionalBranchNonZero
        | Kind::ConditionalBranchZero
        | Kind::BranchIfNonZeroI64
        | Kind::BranchIfZeroI64
        | Kind::ConditionalBranchU64LessThan
        | Kind::ConditionalBranchI64LessThan
        | Kind::ConditionalBranchU64GreaterOrEqual
        | Kind::ConditionalBranchI64GreaterOrEqual
        | Kind::ConditionalBranchU64LessOrEqual
        | Kind::ConditionalBranchU64GreaterThan
        | Kind::Jump => RowRoute::DeferredControlFlow,
        Kind::HostedExitProcessI32 => RowRoute::Ordinary {
            channel: HostedChannel::ExitProcessI32,
        },
        _ => RowRoute::Ordinary {
            channel: HostedChannel::None,
        },
    }
}

pub(super) fn encode_row(
    target: NativeTarget,
    selected: &SelectedInstruction,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    foreign_calls: &[SelectedNormalizedForeignCall],
    address: Option<ResolvedPhysicalAddress>,
    encoded: &mut SelectedFormEncodedRowStore,
) -> Result<SelectedFormEncodingRow, Error> {
    let alternative = machine.alternative.key;
    let route = route_of(selected.kind);
    let draft = match route {
        RowRoute::ResolvedAddress { channel } => {
            let address = address.ok_or(Error::ArtifactMismatch)?;
            if !admits_address_operation(selected.kind, address.symbolic) {
                return Err(Error::ArtifactMismatch);
            }
            encode_address_routed(
                target,
                selected.id,
                selected.kind,
                channel,
                alternative,
                machine,
                physical,
                address,
            )?
        }
        RowRoute::InternalCallTemplate => {
            reject_unrouted_address(address)?;
            encode_scalar_call(target, selected.id, selected.kind, machine, physical)?
        }
        RowRoute::NormalizedForeignCallTemplate => {
            reject_unrouted_address(address)?;
            encode_normalized_foreign_call(
                target,
                selected.id,
                selected.kind,
                machine,
                physical,
                foreign_calls,
            )?
        }
        RowRoute::ByteLiteralAddress => {
            reject_unrouted_address(address)?;
            image_address(target, selected.id, selected.kind, machine, physical)?
        }
        RowRoute::DeferredControlFlow => {
            reject_unrouted_address(address)?;
            SelectedFormEncodedRowDraft::deferred(
                DeferredControlEncodingReason::RequiresResolvedBranchLayout,
                std::sync::Arc::new(super::control_encoding::encode(
                    target,
                    selected.kind,
                    machine,
                    physical,
                )?),
            )
        }
        RowRoute::Ordinary { channel } => {
            reject_unrouted_address(address)?;
            encode_scalar(
                target,
                selected.id,
                selected.kind,
                channel,
                alternative,
                machine,
                physical,
            )?
        }
    };
    let (code, footprint) = match draft.footprint {
        Some(footprint) => encoded.intern(&draft.bytes, footprint),
        None => Default::default(),
    };
    Ok(SelectedFormEncodingRow {
        instruction: selected.id,
        alternative,
        machine_disposition: SelectedFormMachineDisposition::RetainedV1,
        state: draft.state,
        address: address.map(Box::new),
        code,
        footprint,
    })
}

fn image_address(
    target: NativeTarget,
    instruction: SelectedInstructionId,
    kind: SelectedInstructionKind,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<SelectedFormEncodedRowDraft, Error> {
    let SelectedInstructionKind::ImageAddress { reference } = kind else {
        return Err(Error::ArtifactMismatch);
    };
    encode_scalar(
        target,
        instruction,
        kind,
        HostedChannel::None,
        machine.alternative.key,
        machine,
        physical,
    )?
    .retagged(SelectedFormEncodingState::UnresolvedImageAddress {
        fixup: Box::new(SelectedFormImageAddressFixup {
            reference,
            fields: image_address_fields(target.architecture)?,
        }),
    })
}

fn image_address_fields(architecture: Architecture) -> Result<ImageAddressFields, Error> {
    match architecture {
        Architecture::X86_64 => Ok(ImageAddressFields::X86_64Relative32 {
            patch_offset: u64::from(X86_64_BYTE_LITERAL_ADDRESS_FIELD_OFFSET),
        }),
        Architecture::Aarch64 => Ok(ImageAddressFields::Aarch64PageAddress {
            page_patch_offset: u64::from(AARCH64_BYTE_LITERAL_ADDRESS_PAGE_FIELD_OFFSET),
            page_offset_patch_offset: u64::from(
                AARCH64_BYTE_LITERAL_ADDRESS_PAGE_OFFSET_FIELD_OFFSET,
            ),
        }),
        Architecture::Wasm32 | Architecture::Wasm64 => Err(Error::ArtifactMismatch),
    }
}

fn reject_unrouted_address(address: Option<ResolvedPhysicalAddress>) -> Result<(), Error> {
    if address.is_some() {
        return Err(Error::ArtifactMismatch);
    }
    Ok(())
}

fn operand_views(machine: &PostAllocationMachineInstruction) -> Vec<RegisterViewId> {
    machine
        .operands
        .iter()
        .map(|operand| operand.view)
        .collect()
}

#[allow(clippy::too_many_arguments)]
#[cfg(test)]
mod tests;
