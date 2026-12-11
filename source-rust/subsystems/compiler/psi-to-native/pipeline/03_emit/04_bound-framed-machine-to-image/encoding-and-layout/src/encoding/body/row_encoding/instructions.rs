//! Address-routed, ordinary scalar, and hosted-byte instruction encoding and footprint checks.

use super::*;

pub(super) fn encode_address_routed(
    target: NativeTarget,
    instruction: SelectedInstructionId,
    kind: SelectedInstructionKind,
    channel: HostedChannel,
    alternative: MachineAlternativeKey,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    address: ResolvedPhysicalAddress,
) -> Result<SelectedFormEncodedRowDraft, Error> {
    let views = operand_views(machine);
    let displacement = address.displacement;
    let (bytes, reads, writes, encoded_effects) = match target.architecture {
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
                        &views,
                        displacement,
                        address.frame_alignment_bytes,
                    )
                }
                HostedChannel::None => encode_x86_64_selected_memory_form(
                    physical,
                    kind,
                    alternative,
                    &views,
                    displacement,
                ),
                HostedChannel::WriteByteI32 => encode_x86_64_selected_hosted_write_byte_form(
                    target,
                    physical,
                    kind,
                    alternative,
                    &views,
                    displacement,
                ),
                HostedChannel::ReadByte => encode_x86_64_selected_hosted_read_byte_form(
                    target,
                    physical,
                    kind,
                    alternative,
                    &views,
                    displacement,
                ),
                HostedChannel::ExitProcessI32 => {
                    return Err(Error::ArtifactMismatch);
                }
            }
            .map_err(Error::X86_64)?;
            selected_encoded_parts!(encoded)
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
                        &views,
                        u32::try_from(displacement).map_err(|_| Error::ArtifactMismatch)?,
                        address.frame_alignment_bytes,
                    )
                }
                HostedChannel::None => encode_aarch64_selected_memory_form(
                    physical,
                    kind,
                    alternative,
                    &views,
                    displacement,
                ),
                HostedChannel::WriteByteI32 => encode_aarch64_selected_hosted_write_byte_form(
                    target,
                    physical,
                    kind,
                    alternative,
                    &views,
                    displacement,
                ),
                HostedChannel::ReadByte => encode_aarch64_selected_hosted_read_byte_form(
                    target,
                    physical,
                    kind,
                    alternative,
                    &views,
                    displacement,
                ),
                HostedChannel::ExitProcessI32 => {
                    return Err(Error::ArtifactMismatch);
                }
            }
            .map_err(Error::Aarch64)?;
            selected_encoded_parts!(encoded)
        }
        Architecture::Wasm32 | Architecture::Wasm64 => return Err(Error::ArtifactMismatch),
    };
    let footprint =
        validate_operand_footprint(instruction, machine, &encoded_effects, &reads, &writes)?;
    if encoded_effects != machine.alternative.encoded {
        return Err(Error::ArtifactMismatch);
    }
    validate_size(instruction, machine.alternative.size, bytes.len())?;
    Ok(SelectedFormEncodedRowDraft::encoded(
        SelectedFormEncodingState::Encoded,
        bytes,
        footprint,
    ))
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
) -> Result<SelectedFormEncodedRowDraft, Error> {
    let views = operand_views(machine);
    let (bytes, reads, writes, encoded_effects) = match target.architecture {
        Architecture::X86_64 => {
            let encoded = match channel {
                HostedChannel::ExitProcessI32 => encode_x86_64_selected_hosted_exit_process_form(
                    target,
                    physical,
                    kind,
                    alternative,
                    &views,
                ),
                HostedChannel::None => {
                    encode_x86_64_selected_form(physical, kind, alternative, &views)
                }
                HostedChannel::WriteByteI32 | HostedChannel::ReadByte => {
                    return Err(Error::ArtifactMismatch);
                }
            }
            .map_err(Error::X86_64)?;
            selected_encoded_parts!(encoded)
        }
        Architecture::Aarch64 => {
            let encoded = match channel {
                HostedChannel::ExitProcessI32 => encode_aarch64_selected_hosted_exit_process_form(
                    target,
                    physical,
                    kind,
                    alternative,
                    &views,
                ),
                HostedChannel::None
                    if matches!(
                        kind,
                        SelectedInstructionKind::RegisterAccess {
                            operation: selected_instructions::RegisterOperation::CpuFeatureProbe(_)
                        }
                    ) =>
                {
                    isa_aarch64::encode_cpu_probe(target, physical, kind, alternative, &views)
                }
                HostedChannel::None => {
                    encode_aarch64_selected_form(physical, kind, alternative, &views)
                }
                HostedChannel::WriteByteI32 | HostedChannel::ReadByte => {
                    return Err(Error::ArtifactMismatch);
                }
            }
            .map_err(Error::Aarch64)?;
            selected_encoded_parts!(encoded)
        }
        Architecture::Wasm32 | Architecture::Wasm64 => return Err(Error::ArtifactMismatch),
    };
    let footprint =
        validate_operand_footprint(instruction, machine, &encoded_effects, &reads, &writes)?;
    if encoded_effects != machine.alternative.encoded {
        return Err(Error::ImplicitFootprintMismatch(instruction));
    }
    validate_size(instruction, machine.alternative.size, bytes.len())?;
    Ok(SelectedFormEncodedRowDraft::encoded(
        SelectedFormEncodingState::Encoded,
        bytes,
        footprint,
    ))
}

fn decoded_footprint(
    machine: &PostAllocationMachineInstruction,
    effects: &MachineEncodedEffects,
) -> Result<SelectedFormDecodedFootprint, Error> {
    let resolve = |operand: u16| machine.operand_footprint(operand).map(|row| row.view);
    let register_reads = effects
        .external_operand_reads
        .iter()
        .map(|operand| resolve(*operand))
        .collect::<Option<Vec<_>>>()
        .ok_or(Error::OperandFootprintMismatch(machine.instruction))?;
    let register_writes = effects
        .external_operand_writes
        .iter()
        .map(|operand| resolve(*operand))
        .collect::<Option<Vec<_>>>()
        .ok_or(Error::OperandFootprintMismatch(machine.instruction))?;
    Ok(SelectedFormDecodedFootprint {
        register_reads,
        register_writes,
        implicit_defs: effects.implicit_unit_defs.clone(),
        implicit_clobbers: effects.implicit_unit_clobbers.clone(),
        encoded: effects.clone(),
    })
}

/// Admit an encoded call row: every external operand resolves, the encoder's
/// effects equal the ones the allocator assumed, and the bytes fit the size the
/// allocator declared. These checks run on every build; the audit replay in
/// encoding admission repeats them on independently decoded bytes.
pub(super) fn validated_encoded_draft(
    instruction: SelectedInstructionId,
    machine: &PostAllocationMachineInstruction,
    effects: &MachineEncodedEffects,
    bytes: Vec<u8>,
    state: SelectedFormEncodingState,
) -> Result<SelectedFormEncodedRowDraft, Error> {
    let footprint = decoded_footprint(machine, effects)?;
    if *effects != machine.alternative.encoded {
        return Err(Error::ImplicitFootprintMismatch(instruction));
    }
    validate_size(instruction, machine.alternative.size, bytes.len())?;
    Ok(SelectedFormEncodedRowDraft::encoded(
        state, bytes, footprint,
    ))
}

pub(super) fn validate_operand_footprint(
    instruction: SelectedInstructionId,
    machine: &PostAllocationMachineInstruction,
    encoded: &MachineEncodedEffects,
    reads: &[RegisterViewId],
    writes: &[RegisterViewId],
) -> Result<SelectedFormDecodedFootprint, Error> {
    let expected = decoded_footprint(machine, encoded)?;
    if expected.register_reads != reads || expected.register_writes != writes {
        return Err(Error::OperandFootprintMismatch(instruction));
    }
    Ok(expected)
}
