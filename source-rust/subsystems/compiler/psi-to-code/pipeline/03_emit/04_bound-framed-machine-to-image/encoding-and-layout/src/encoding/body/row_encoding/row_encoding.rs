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
    MachineEncodedEffects, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedNormalizedForeignCall,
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
pub(super) use calls::x86_call_state;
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

/// Worker-batch-local O(1) direct-indexed table reusing immutable
/// `EncodedControlAlternatives` across repeated branch forms with matching
/// `(kind, alternative.key, source_view)` and exact `MachineEncodedEffects`
/// equality (zero cross-thread sharing).
pub(super) struct ControlFormTable {
    direct: [Option<(
        selected_instructions::MachineAlternativeKey,
        Option<register_model::RegisterViewId>,
        std::sync::Arc<machine_code::EncodedControlAlternatives>,
    )>; 11],
    overflow: Vec<(
        SelectedInstructionKind,
        selected_instructions::MachineAlternativeKey,
        Option<register_model::RegisterViewId>,
        std::sync::Arc<machine_code::EncodedControlAlternatives>,
    )>,
}

impl Default for ControlFormTable {
    fn default() -> Self {
        Self::new()
    }
}

impl ControlFormTable {
    pub(super) fn new() -> Self {
        Self {
            direct: std::array::from_fn(|_| None),
            overflow: Vec::new(),
        }
    }

    #[inline(always)]
    fn direct_slot(kind: SelectedInstructionKind) -> Option<usize> {
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over deferred control-flow variants"
        )]
        match kind {
            SelectedInstructionKind::Jump => Some(0),
            SelectedInstructionKind::ConditionalBranchNonZero => Some(1),
            SelectedInstructionKind::ConditionalBranchZero => Some(2),
            SelectedInstructionKind::BranchIfNonZeroI64 => Some(3),
            SelectedInstructionKind::BranchIfZeroI64 => Some(4),
            SelectedInstructionKind::ConditionalBranchU64LessThan => Some(5),
            SelectedInstructionKind::ConditionalBranchI64LessThan => Some(6),
            SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual => Some(7),
            SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual => Some(8),
            SelectedInstructionKind::ConditionalBranchU64LessOrEqual => Some(9),
            SelectedInstructionKind::ConditionalBranchU64GreaterThan => Some(10),
            _ => None,
        }
    }

    pub(in super::super) fn get_or_encode(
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
            let [source] = machine.operands else {
                return Err(Error::ArtifactMismatch);
            };
            Some(source.view)
        } else {
            None
        };
        if let Some(slot_index) = Self::direct_slot(kind)
            && let Some((entry_key, entry_view, alternatives)) = &self.direct[slot_index]
            && *entry_key == key
            && *entry_view == source_view
            && alternatives.baseline.footprint.encoded == *expected
        {
            return Ok(std::sync::Arc::clone(alternatives));
        }
        for (entry_kind, entry_key, entry_view, alternatives) in &self.overflow {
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
        if let Some(slot_index) = Self::direct_slot(kind)
            && self.direct[slot_index].is_none()
        {
            self.direct[slot_index] = Some((key, source_view, std::sync::Arc::clone(&encoded)));
        } else if self.overflow.len() < 1024 {
            self.overflow
                .push((kind, key, source_view, std::sync::Arc::clone(&encoded)));
        }
        Ok(encoded)
    }
}

pub(super) struct RowEncodingInputs<'a, 'm> {
    pub(super) payloads: &'a selected_instructions::SelectedPayloads,
    pub(super) target: NativeTarget,
    pub(super) selected: &'a SelectedInstruction,
    pub(super) machine: &'a PostAllocationMachineInstruction<'m>,
    pub(super) physical: &'a ValidatedPhysicalRegisterModel,
    pub(super) foreign_calls: &'a [SelectedNormalizedForeignCall],
    pub(super) address: Option<ResolvedPhysicalAddress>,
}

pub(super) struct RowEncodingScratch<'a> {
    pub(super) encoded: &'a mut SelectedFormEncodedRowStore,
    pub(super) control_forms: &'a mut ControlFormTable,
    pub(super) x86_64_scratch: &'a mut isa_x86_64::X86_64SelectedFormScratch,
}

pub(super) fn encode_row(
    inputs: &RowEncodingInputs<'_, '_>,
    scratch: &mut RowEncodingScratch<'_>,
) -> Result<SelectedFormEncodingRow, Error> {
    let RowEncodingInputs {
        payloads: _,
        target,
        selected,
        machine,
        physical,
        foreign_calls,
        address,
    } = *inputs;
    let alternative = machine.alternative.key;
    let outcome = match route_of(selected.kind, address)? {
        RowRoute::ResolvedAddress(address) => encode_address_routed(inputs, address, scratch)?,
        RowRoute::InternalCallTemplate => encode_scalar_call(
            target,
            selected.constraint,
            selected.id,
            selected.kind,
            machine,
            physical,
            scratch.encoded,
        )?,
        RowRoute::NormalizedForeignCallTemplate => encode_normalized_foreign_call(
            target,
            selected.id,
            selected.kind,
            machine,
            physical,
            foreign_calls,
            scratch.encoded,
        )?,
        RowRoute::ByteLiteralAddress => image_address(inputs, scratch)?,
        RowRoute::DeferredControlFlow => EncodedRowOutcome::deferred(
            DeferredControlEncodingReason::RequiresResolvedBranchLayout,
            scratch
                .control_forms
                .get_or_encode(target, selected.kind, machine, physical)?,
        ),
        RowRoute::Ordinary { channel } => encode_scalar(inputs, channel, scratch)?,
    };
    Ok(SelectedFormEncodingRow {
        instruction: selected.id,
        alternative,
        machine_disposition: SelectedFormMachineDisposition::RetainedV1,
        state: outcome.state,
        address: address
            .map(|value| scratch.encoded.push_address(value))
            .unwrap_or_default(),
        code: outcome.code,
        footprint: outcome.footprint,
    })
}

fn image_address(
    inputs: &RowEncodingInputs<'_, '_>,
    scratch: &mut RowEncodingScratch<'_>,
) -> Result<EncodedRowOutcome, Error> {
    let SelectedInstructionKind::ImageAddress { reference } = inputs.selected.kind else {
        return Err(Error::ArtifactMismatch);
    };
    encode_scalar(inputs, HostedChannel::None, scratch)?.retagged(
        SelectedFormEncodingState::UnresolvedImageAddress {
            fixup: std::sync::Arc::new(SelectedFormImageAddressFixup {
                reference: inputs
                    .payloads
                    .image(reference)
                    .ok_or(Error::ArtifactMismatch)?,
                fields: image_address_fields(inputs.target.architecture)?,
            }),
        },
    )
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

// Almost all instructions have at most 8 operands; storing up to `N` entries
// inline avoids a per-row heap allocation on the hot encoding loop, spilling
// to `overflow` only for wide call rows.
struct InlineOperands<T: Copy, const N: usize> {
    inline: [T; N],
    len: usize, // Active prefix of `inline`; 0 when `overflow` is non-empty.
    overflow: Vec<T>,
}

impl<T: Copy, const N: usize> InlineOperands<T, N> {
    fn from_slice_mapped<S>(items: &[S], default_fill: T, mut map: impl FnMut(&S) -> T) -> Self {
        let len = items.len();
        if len <= N {
            let mut inline = [default_fill; N];
            for (slot, item) in inline.iter_mut().zip(items) {
                *slot = map(item);
            }
            Self {
                inline,
                len,
                overflow: Vec::new(),
            }
        } else {
            Self {
                inline: [default_fill; N],
                len: 0,
                overflow: items.iter().map(map).collect(),
            }
        }
    }

    fn try_from_slice_mapped<S>(
        items: &[S],
        default_fill: T,
        mut map: impl FnMut(&S) -> Option<T>,
    ) -> Option<Self> {
        let len = items.len();
        if len <= N {
            let mut inline = [default_fill; N];
            for (slot, item) in inline.iter_mut().zip(items) {
                *slot = map(item)?;
            }
            Some(Self {
                inline,
                len,
                overflow: Vec::new(),
            })
        } else {
            let overflow = items.iter().map(map).collect::<Option<Vec<_>>>()?;
            Some(Self {
                inline: [default_fill; N],
                len: 0,
                overflow,
            })
        }
    }

    fn as_slice(&self) -> &[T] {
        if !self.overflow.is_empty() {
            &self.overflow
        } else {
            &self.inline[..self.len]
        }
    }
}

pub(super) struct InlineViews(InlineOperands<RegisterViewId, 8>);

impl InlineViews {
    pub(super) fn from_machine(machine: &PostAllocationMachineInstruction) -> Self {
        Self(InlineOperands::from_slice_mapped(
            machine.operands,
            RegisterViewId(0),
            |operand| operand.view,
        ))
    }

    pub(super) fn resolve_operands(
        machine: &PostAllocationMachineInstruction,
        operands: &[u16],
    ) -> Option<Self> {
        InlineOperands::try_from_slice_mapped(operands, RegisterViewId(0), |&operand| {
            machine.operand_footprint(operand).map(|row| row.view)
        })
        .map(Self)
    }

    pub(super) fn as_slice(&self) -> &[RegisterViewId] {
        self.0.as_slice()
    }
}

pub(super) struct InlineAccesses(InlineOperands<RegisterOperandAccess, 8>);

impl InlineAccesses {
    pub(super) fn from_machine(machine: &PostAllocationMachineInstruction) -> Self {
        Self(InlineOperands::from_slice_mapped(
            machine.operands,
            RegisterOperandAccess::Use,
            |operand| operand.access,
        ))
    }

    pub(super) fn as_slice(&self) -> &[RegisterOperandAccess] {
        self.0.as_slice()
    }
}

fn operand_views(machine: &PostAllocationMachineInstruction) -> InlineViews {
    InlineViews::from_machine(machine)
}

#[cfg(test)]
mod tests;
