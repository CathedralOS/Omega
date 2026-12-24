// We encode one selected instruction and its paired post-allocation physical
// machine instruction into a `SelectedFormEncodingRow` and intern its bytes and
// decoded footprint into the shared `SelectedFormEncodedRowStore`
// (`:RouteDrivenEncoding`).
//
// Each `SelectedInstructionKind` declares its encoding route (`route_of`):
// - `RowRoute::ResolvedAddress` requires a resolved physical address whose
//   operation encoding admission accepts for the kind
//   (`admit_address`) and encodes the frame, memory, or hosted
//   byte-channel instruction form.
// - `RowRoute::InternalCallTemplate` encodes a dynamic call or a direct internal
//   scalar call template carrying an `UnresolvedInternalMachineCall` fixup.
// - `RowRoute::NormalizedForeignCallTemplate` resolves the function's
//   `SelectedNormalizedForeignCall` record (`normalized_foreign_call_record`) and
//   encodes a table-dispatched call, direct system call, or foreign import call
//   template with callback materializations.
// - `RowRoute::ByteLiteralAddress` encodes a PC-relative byte-literal address
//   (`lea [rip + disp32]` on x86-64, `adrp` + `add` on AArch64) with an
//   `UnresolvedImageAddress` fixup.
// - `RowRoute::DeferredControlFlow` records `DeferredControl` without bytes so
//   stage 12 layout can encode the branch once block offsets are resolved.
// - `RowRoute::Ordinary` encodes a self-contained scalar or hosted process-exit
//   instruction.
//
// Every non-address route rejects a present `ResolvedPhysicalAddress`, and every
// encoded draft verifies that the ISA encoder's register reads, register writes,
// implicit unit effects, and byte length match the machine alternative's
// declarations before interning. These are the encoding contracts every build
// enforces; encoding admission's byte replay runs only for an audited body.
//
// Unit tests for row routing, narrow loads, indirect calls, and replay tamper
// rejection live in `tests.rs`; independent row replay lives in
// `encoding_admission::validate_row`.

use calling_conventions::{NativePlace, ValueLocation};
use isa_aarch64::{
    AARCH64_BYTE_LITERAL_ADDRESS_PAGE_FIELD_OFFSET,
    AARCH64_BYTE_LITERAL_ADDRESS_PAGE_OFFSET_FIELD_OFFSET,
    Aarch64CallbackMaterializationDestination, Aarch64NormalizedForeignCallFixupKind,
    Aarch64NormalizedForeignCallFixupState, Aarch64ScalarCallFixupKind,
    Aarch64ScalarCallFixupState, encode_aarch64_selected_form, encode_aarch64_selected_frame_form,
    encode_aarch64_selected_hosted_exit_process_form,
    encode_aarch64_selected_hosted_write_byte_form, encode_aarch64_selected_memory_form,
    encode_aarch64_selected_normalized_foreign_call_template,
    encode_aarch64_selected_scalar_call_template,
};
use isa_x86_64::{
    X86_64_BYTE_LITERAL_ADDRESS_FIELD_OFFSET, X86_64CallbackMaterializationDestination,
    X86_64NormalizedForeignCallFixupKind, X86_64NormalizedForeignCallFixupState,
    X86_64ScalarCallFixupKind, X86_64ScalarCallFixupState,
    encode_x86_64_selected_hosted_exit_process_form, encode_x86_64_selected_hosted_write_byte_form,
    encode_x86_64_selected_normalized_foreign_call_template,
    encode_x86_64_selected_scalar_call_template,
};
use machine_code::{
    CallbackAddressDestination, DeferredControlEncodingReason, ImageAddressFields,
    ResolvedPhysicalAddress, SelectedFormCallbackMaterialization,
    SelectedFormCallbackMaterializationEncoding, SelectedFormDecodedFootprintHandle,
    SelectedFormEncodedByteSpan, SelectedFormEncodedRowStore, SelectedFormEncodingRow,
    SelectedFormEncodingState, SelectedFormImageAddressFixup, SelectedFormInternalMachineFixup,
    SelectedFormInternalMachineFixupKind, SelectedFormInternalMachineFixupState,
    SelectedFormMachineDisposition, SelectedFormNormalizedForeignCallFixup,
    SelectedFormNormalizedForeignCallFixupKind, SelectedFormNormalizedForeignCallFixupState,
};
use post_allocation_machine::PostAllocationMachineInstruction;
use register_model::{RegisterOperandAccess, RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineAlternativeKey, MachineEncodedEffects, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedNormalizedForeignCall,
};
use target::{Architecture, NativeTarget};

use encoding_admission::OptimizedSelectedFormEncodingError as Error;
use encoding_admission::{admit_address, normalized_foreign_call_record, validate_size};

macro_rules! intern_encoded_form {
    ($store:expr, $instruction:expr, $machine:expr, $encoded:expr, $mismatch_err:expr) => {{
        let encoded = $encoded;
        let footprint = encoded.footprint();
        intern_validated_form(
            $store,
            $instruction,
            $machine,
            encoded.bytes(),
            &footprint.register_reads,
            &footprint.register_writes,
            &footprint.encoded,
            $mismatch_err,
        )
    }};
}

mod calls;
mod instructions;

use calls::{encode_normalized_foreign_call, encode_scalar_call};
use instructions::{
    encode_address_routed, encode_scalar, intern_validated_call_row, intern_validated_form,
};

pub(super) struct EncodedRowOutcome {
    state: SelectedFormEncodingState,
    code: SelectedFormEncodedByteSpan,
    footprint: SelectedFormDecodedFootprintHandle,
}

impl EncodedRowOutcome {
    const fn encoded(
        state: SelectedFormEncodingState,
        code: SelectedFormEncodedByteSpan,
        footprint: SelectedFormDecodedFootprintHandle,
    ) -> Self {
        Self {
            state,
            code,
            footprint,
        }
    }

    fn deferred(
        reason: DeferredControlEncodingReason,
        alternatives: std::sync::Arc<machine_code::EncodedControlAlternatives>,
    ) -> Self {
        Self {
            state: SelectedFormEncodingState::DeferredControl {
                reason,
                alternatives,
            },
            code: SelectedFormEncodedByteSpan::default(),
            footprint: SelectedFormDecodedFootprintHandle::default(),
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
    ExitProcessI32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RowRoute {
    ResolvedAddress(ResolvedPhysicalAddress),
    InternalCallTemplate,
    NormalizedForeignCallTemplate,
    ByteLiteralAddress,
    DeferredControlFlow,
    Ordinary { channel: HostedChannel },
}

fn route_of(
    kind: SelectedInstructionKind,
    address: Option<ResolvedPhysicalAddress>,
) -> Result<RowRoute, Error> {
    admit_address(kind, address.map(|address| address.symbolic))?;
    if let Some(address) = address {
        return Ok(RowRoute::ResolvedAddress(address));
    }
    use SelectedInstructionKind as Kind;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    Ok(match kind {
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
    })
}

/// Worker-batch-local table reusing immutable `EncodedControlAlternatives`
/// values across repeated branch forms with matching `(kind, alternative.key)`
/// and exact `MachineEncodedEffects` equality (zero cross-thread sharing).
#[derive(Default)]
pub(super) struct ControlFormTable {
    entries: Vec<(
        SelectedInstructionKind,
        selected_instructions::MachineAlternativeKey,
        Option<register_model::RegisterViewId>,
        std::sync::Arc<machine_code::EncodedControlAlternatives>,
    )>,
}

impl ControlFormTable {
    pub(super) fn new() -> Self {
        Self::default()
    }

    fn get_or_encode(
        &mut self,
        target: NativeTarget,
        kind: SelectedInstructionKind,
        machine: &PostAllocationMachineInstruction,
        physical: &ValidatedPhysicalRegisterModel,
    ) -> Result<std::sync::Arc<machine_code::EncodedControlAlternatives>, Error> {
        let key = machine.alternative.key;
        let expected = &machine.alternative.encoded;
        let source_view = if target.architecture == target::Architecture::Aarch64
            && matches!(
                kind,
                SelectedInstructionKind::BranchIfNonZeroI64
                    | SelectedInstructionKind::BranchIfZeroI64
            ) {
            let [source] = &*machine.operands else {
                return Err(Error::ArtifactMismatch);
            };
            Some(source.view)
        } else {
            None
        };
        for (entry_kind, entry_key, entry_view, alternatives) in &self.entries {
            if *entry_kind == kind
                && *entry_key == key
                && *entry_view == source_view
                && alternatives.baseline.footprint.encoded == *expected
            {
                return Ok(std::sync::Arc::clone(alternatives));
            }
        }
        let encoded = std::sync::Arc::new(super::control_encoding::encode(
            target, kind, machine, physical,
        )?);
        if self.entries.len() < 1024 {
            self.entries
                .push((kind, key, source_view, std::sync::Arc::clone(&encoded)));
        }
        Ok(encoded)
    }
}

#[cfg(test)]
pub(super) fn encode_row(
    target: NativeTarget,
    selected: &SelectedInstruction,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    foreign_calls: &[SelectedNormalizedForeignCall],
    address: Option<ResolvedPhysicalAddress>,
    encoded: &mut SelectedFormEncodedRowStore,
) -> Result<SelectedFormEncodingRow, Error> {
    let mut control_forms = ControlFormTable::new();
    let mut x86_64_scratch = isa_x86_64::X86_64SelectedFormScratch::new();
    encode_row_with_control_forms(
        target,
        selected,
        machine,
        physical,
        foreign_calls,
        address,
        encoded,
        &mut control_forms,
        &mut x86_64_scratch,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn encode_row_with_control_forms(
    target: NativeTarget,
    selected: &SelectedInstruction,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    foreign_calls: &[SelectedNormalizedForeignCall],
    address: Option<ResolvedPhysicalAddress>,
    encoded: &mut SelectedFormEncodedRowStore,
    control_forms: &mut ControlFormTable,
    x86_64_scratch: &mut isa_x86_64::X86_64SelectedFormScratch,
) -> Result<SelectedFormEncodingRow, Error> {
    let alternative = machine.alternative.key;
    let outcome = match route_of(selected.kind, address)? {
        RowRoute::ResolvedAddress(address) => encode_address_routed(
            target,
            selected.id,
            selected.kind,
            alternative,
            machine,
            physical,
            address,
            encoded,
            x86_64_scratch,
        )?,
        RowRoute::InternalCallTemplate => encode_scalar_call(
            target,
            selected.constraint,
            selected.id,
            selected.kind,
            machine,
            physical,
            encoded,
        )?,
        RowRoute::NormalizedForeignCallTemplate => encode_normalized_foreign_call(
            target,
            selected.id,
            selected.kind,
            machine,
            physical,
            foreign_calls,
            encoded,
        )?,
        RowRoute::ByteLiteralAddress => image_address(
            target,
            selected.id,
            selected.kind,
            machine,
            physical,
            encoded,
            x86_64_scratch,
        )?,
        RowRoute::DeferredControlFlow => EncodedRowOutcome::deferred(
            DeferredControlEncodingReason::RequiresResolvedBranchLayout,
            control_forms.get_or_encode(target, selected.kind, machine, physical)?,
        ),
        RowRoute::Ordinary { channel } => encode_scalar(
            target,
            selected.id,
            selected.kind,
            channel,
            alternative,
            machine,
            physical,
            encoded,
            x86_64_scratch,
        )?,
    };
    Ok(SelectedFormEncodingRow {
        instruction: selected.id,
        alternative,
        machine_disposition: SelectedFormMachineDisposition::RetainedV1,
        state: outcome.state,
        address: address
            .map(|value| encoded.push_address(value))
            .unwrap_or_default(),
        code: outcome.code,
        footprint: outcome.footprint,
    })
}

fn image_address(
    target: NativeTarget,
    instruction: SelectedInstructionId,
    kind: SelectedInstructionKind,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    encoded: &mut SelectedFormEncodedRowStore,
    x86_64_scratch: &mut isa_x86_64::X86_64SelectedFormScratch,
) -> Result<EncodedRowOutcome, Error> {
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
        encoded,
        x86_64_scratch,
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
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => Err(Error::ArtifactMismatch),
    }
}

// Almost all instructions have at most 8 operands; storing up to 8 views inline
// avoids a per-row heap allocation on the hot encoding loop, spilling to
// `overflow` only for wide call rows.
pub(super) struct InlineViews {
    inline: [RegisterViewId; 8],
    len: usize, // Active prefix of `inline`; 0 when `overflow` is non-empty.
    overflow: Vec<RegisterViewId>,
}

impl InlineViews {
    pub(super) fn from_machine(machine: &PostAllocationMachineInstruction) -> Self {
        let len = machine.operands.len();
        if len <= 8 {
            let mut inline = [RegisterViewId(0); 8];
            for (slot, operand) in inline.iter_mut().zip(&machine.operands) {
                *slot = operand.view;
            }
            Self {
                inline,
                len,
                overflow: Vec::new(),
            }
        } else {
            Self {
                inline: [RegisterViewId(0); 8],
                len: 0,
                overflow: machine
                    .operands
                    .iter()
                    .map(|operand| operand.view)
                    .collect(),
            }
        }
    }

    pub(super) fn resolve_operands(
        machine: &PostAllocationMachineInstruction,
        operands: &[u16],
    ) -> Option<Self> {
        let len = operands.len();
        if len <= 8 {
            let mut inline = [RegisterViewId(0); 8];
            for (slot, &operand) in inline.iter_mut().zip(operands) {
                *slot = machine.operand_footprint(operand)?.view;
            }
            Some(Self {
                inline,
                len,
                overflow: Vec::new(),
            })
        } else {
            let overflow = operands
                .iter()
                .map(|&operand| machine.operand_footprint(operand).map(|row| row.view))
                .collect::<Option<Vec<_>>>()?;
            Some(Self {
                inline: [RegisterViewId(0); 8],
                len: 0,
                overflow,
            })
        }
    }

    pub(super) fn as_slice(&self) -> &[RegisterViewId] {
        if !self.overflow.is_empty() {
            &self.overflow
        } else {
            &self.inline[..self.len]
        }
    }
}

// Mirrors `InlineViews` so operand access lists avoid per-row heap allocation
// for instructions with at most 8 operands.
pub(super) struct InlineAccesses {
    inline: [RegisterOperandAccess; 8],
    len: usize, // Active prefix of `inline`; 0 when `overflow` is non-empty.
    overflow: Vec<RegisterOperandAccess>,
}

impl InlineAccesses {
    pub(super) fn from_machine(machine: &PostAllocationMachineInstruction) -> Self {
        let len = machine.operands.len();
        if len <= 8 {
            let mut inline = [RegisterOperandAccess::Use; 8];
            for (slot, operand) in inline.iter_mut().zip(&machine.operands) {
                *slot = operand.access;
            }
            Self {
                inline,
                len,
                overflow: Vec::new(),
            }
        } else {
            Self {
                inline: [RegisterOperandAccess::Use; 8],
                len: 0,
                overflow: machine
                    .operands
                    .iter()
                    .map(|operand| operand.access)
                    .collect(),
            }
        }
    }

    pub(super) fn as_slice(&self) -> &[RegisterOperandAccess] {
        if !self.overflow.is_empty() {
            &self.overflow
        } else {
            &self.inline[..self.len]
        }
    }
}

fn operand_views(machine: &PostAllocationMachineInstruction) -> InlineViews {
    InlineViews::from_machine(machine)
}

#[cfg(test)]
mod tests;
