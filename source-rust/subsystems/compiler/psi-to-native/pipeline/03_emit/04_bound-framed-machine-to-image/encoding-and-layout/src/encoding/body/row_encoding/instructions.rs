//! Address-routed, ordinary scalar, and hosted-byte instruction encoding and footprint checks.

use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn encode_address_routed(
    target: NativeTarget,
    instruction: SelectedInstructionId,
    kind: SelectedInstructionKind,
    channel: HostedChannel,
    alternative: MachineAlternativeKey,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    address: ResolvedPhysicalAddress,
    store: &mut SelectedFormEncodedRowStore,
) -> Result<EncodedRowOutcome, Error> {
    let views = operand_views(machine);
    let views = views.as_slice();
    let displacement = address.displacement;
    match target.architecture {
        Architecture::X86_64 => {
            let encoded = match channel {
                HostedChannel::None
                    if matches!(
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
                            | SelectedInstructionKind::LoadFloat64Frame { .. }
                            | SelectedInstructionKind::StoreFloat64Frame { .. }
                    ) =>
                {
                    encode_x86_64_selected_frame_form(
                        physical,
                        kind,
                        alternative,
                        views,
                        displacement,
                        address.frame_alignment_bytes,
                    )
                }
                HostedChannel::None => encode_x86_64_selected_memory_form(
                    physical,
                    kind,
                    alternative,
                    views,
                    displacement,
                ),
                HostedChannel::WriteByteI32 => encode_x86_64_selected_hosted_write_byte_form(
                    target,
                    physical,
                    kind,
                    alternative,
                    views,
                    displacement,
                ),
                HostedChannel::ReadByte => encode_x86_64_selected_hosted_read_byte_form(
                    target,
                    physical,
                    kind,
                    alternative,
                    views,
                    displacement,
                ),
                HostedChannel::ExitProcessI32 => {
                    return Err(Error::ArtifactMismatch);
                }
            }
            .map_err(Error::X86_64)?;
            intern_encoded_form!(
                store,
                instruction,
                machine,
                encoded,
                Error::ArtifactMismatch
            )
        }
        Architecture::Aarch64 => {
            let encoded = match channel {
                HostedChannel::None
                    if matches!(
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
                    ) =>
                {
                    encode_aarch64_selected_frame_form(
                        physical,
                        kind,
                        alternative,
                        views,
                        u32::try_from(displacement).map_err(|_| Error::ArtifactMismatch)?,
                        address.frame_alignment_bytes,
                    )
                }
                HostedChannel::None => encode_aarch64_selected_memory_form(
                    physical,
                    kind,
                    alternative,
                    views,
                    displacement,
                ),
                HostedChannel::WriteByteI32 => encode_aarch64_selected_hosted_write_byte_form(
                    target,
                    physical,
                    kind,
                    alternative,
                    views,
                    displacement,
                ),
                HostedChannel::ReadByte => encode_aarch64_selected_hosted_read_byte_form(
                    target,
                    physical,
                    kind,
                    alternative,
                    views,
                    displacement,
                ),
                HostedChannel::ExitProcessI32 => {
                    return Err(Error::ArtifactMismatch);
                }
            }
            .map_err(Error::Aarch64)?;
            intern_encoded_form!(
                store,
                instruction,
                machine,
                encoded,
                Error::ArtifactMismatch
            )
        }
        Architecture::Wasm32 | Architecture::Wasm64 => Err(Error::ArtifactMismatch),
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn encode_scalar(
    target: NativeTarget,
    instruction: SelectedInstructionId,
    kind: SelectedInstructionKind,
    channel: HostedChannel,
    alternative: MachineAlternativeKey,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    store: &mut SelectedFormEncodedRowStore,
) -> Result<EncodedRowOutcome, Error> {
    let views = operand_views(machine);
    let views = views.as_slice();
    let mismatch_err = Error::ImplicitFootprintMismatch(instruction);
    match target.architecture {
        Architecture::X86_64 => {
            let encoded = match channel {
                HostedChannel::ExitProcessI32 => encode_x86_64_selected_hosted_exit_process_form(
                    target,
                    physical,
                    kind,
                    alternative,
                    views,
                ),
                HostedChannel::None => {
                    encode_x86_64_selected_form(physical, kind, alternative, views)
                }
                HostedChannel::WriteByteI32 | HostedChannel::ReadByte => {
                    return Err(Error::ArtifactMismatch);
                }
            }
            .map_err(Error::X86_64)?;
            intern_encoded_form!(store, instruction, machine, encoded, mismatch_err)
        }
        Architecture::Aarch64 => {
            let encoded = match channel {
                HostedChannel::ExitProcessI32 => encode_aarch64_selected_hosted_exit_process_form(
                    target,
                    physical,
                    kind,
                    alternative,
                    views,
                ),
                HostedChannel::None
                    if matches!(
                        kind,
                        SelectedInstructionKind::RegisterAccess {
                            operation: selected_instructions::RegisterOperation::CpuFeatureProbe(_)
                        }
                    ) =>
                {
                    isa_aarch64::encode_cpu_probe(target, physical, kind, alternative, views)
                }
                HostedChannel::None => {
                    encode_aarch64_selected_form(physical, kind, alternative, views)
                }
                HostedChannel::WriteByteI32 | HostedChannel::ReadByte => {
                    return Err(Error::ArtifactMismatch);
                }
            }
            .map_err(Error::Aarch64)?;
            intern_encoded_form!(store, instruction, machine, encoded, mismatch_err)
        }
        Architecture::Wasm32 | Architecture::Wasm64 => Err(Error::ArtifactMismatch),
    }
}

fn validate_operand_slices(
    instruction: SelectedInstructionId,
    machine: &PostAllocationMachineInstruction,
    effects: &MachineEncodedEffects,
    reads: &[RegisterViewId],
    writes: &[RegisterViewId],
) -> Result<(), Error> {
    if effects.external_operand_reads.len() != reads.len()
        || effects.external_operand_writes.len() != writes.len()
    {
        return Err(Error::OperandFootprintMismatch(instruction));
    }
    for (&operand, &expected) in effects.external_operand_reads.iter().zip(reads) {
        if machine.operand_footprint(operand).map(|row| row.view) != Some(expected) {
            return Err(Error::OperandFootprintMismatch(instruction));
        }
    }
    for (&operand, &expected) in effects.external_operand_writes.iter().zip(writes) {
        if machine.operand_footprint(operand).map(|row| row.view) != Some(expected) {
            return Err(Error::OperandFootprintMismatch(instruction));
        }
    }
    Ok(())
}

/// Validate an encoded form's operand views, implicit effects, and declared byte
/// length directly against borrowed slices and intern into `store` with zero
/// temporary allocations on footprint cache hits.
#[allow(clippy::too_many_arguments)]
pub(super) fn intern_validated_form(
    store: &mut SelectedFormEncodedRowStore,
    instruction: SelectedInstructionId,
    machine: &PostAllocationMachineInstruction,
    bytes: &[u8],
    reads: &[RegisterViewId],
    writes: &[RegisterViewId],
    effects: &MachineEncodedEffects,
    mismatch_err: Error,
) -> Result<EncodedRowOutcome, Error> {
    validate_operand_slices(instruction, machine, effects, reads, writes)?;
    if *effects != machine.alternative.encoded {
        return Err(mismatch_err);
    }
    validate_size(instruction, machine.alternative.size, bytes.len())?;
    let (code, footprint) = store.intern_parts(bytes, reads, writes, effects);
    Ok(EncodedRowOutcome::encoded(
        SelectedFormEncodingState::Encoded,
        code,
        footprint,
    ))
}

/// Admit an encoded call row: every external operand resolves, the encoder's
/// effects equal the ones the allocator assumed, and the bytes fit the size the
/// allocator declared. These checks run on every build; the audit replay in
/// encoding admission repeats them on independently decoded bytes.
pub(super) fn intern_validated_call_row(
    store: &mut SelectedFormEncodedRowStore,
    instruction: SelectedInstructionId,
    machine: &PostAllocationMachineInstruction,
    effects: &MachineEncodedEffects,
    bytes: &[u8],
    state: SelectedFormEncodingState,
) -> Result<EncodedRowOutcome, Error> {
    let reads = InlineViews::resolve_operands(machine, &effects.external_operand_reads)
        .ok_or(Error::OperandFootprintMismatch(machine.instruction))?;
    let writes = InlineViews::resolve_operands(machine, &effects.external_operand_writes)
        .ok_or(Error::OperandFootprintMismatch(machine.instruction))?;
    if *effects != machine.alternative.encoded {
        return Err(Error::ImplicitFootprintMismatch(instruction));
    }
    validate_size(instruction, machine.alternative.size, bytes.len())?;
    let (code, footprint) = store.intern_parts(bytes, reads.as_slice(), writes.as_slice(), effects);
    Ok(EncodedRowOutcome::encoded(state, code, footprint))
}
