// We encode address-routed memory/frame instructions and ordinary scalar/hosted
// instructions, validating operand views, implicit effects, and declared byte
// widths before interning into the row store.

use super::*;

pub(super) fn encode_address_routed(
    inputs: &RowEncodingInputs<'_, '_>,
    address: ResolvedPhysicalAddress,
    scratch: &mut RowEncodingScratch<'_>,
) -> Result<EncodedRowOutcome, Error> {
    let RowEncodingInputs {
        target,
        selected,
        machine,
        physical,
        ..
    } = *inputs;
    let instruction = selected.id;
    let kind = selected.kind;
    let alternative = machine.alternative.key;
    let store = &mut *scratch.encoded;
    let x86_64_scratch = &mut *scratch.x86_64_scratch;
    let views = operand_views(machine);
    let views = views.as_slice();
    use post_allocation_machine::instructions::AddressForm;
    let displacement = address.displacement;
    match target.architecture {
        Architecture::X86_64 => match address.symbolic.form() {
            AddressForm::Frame => {
                isa_x86_64::encode_x86_64_selected_frame_form_into(
                    physical,
                    kind,
                    alternative,
                    views,
                    displacement,
                    address.frame_alignment_bytes,
                    x86_64_scratch,
                )
                .map_err(Error::X86_64)?;
                intern_validated_form(
                    store,
                    instruction,
                    machine,
                    x86_64_scratch.bytes(),
                    x86_64_scratch.register_reads(),
                    x86_64_scratch.register_writes(),
                    x86_64_scratch.encoded(),
                    Error::ArtifactMismatch,
                )
            }
            AddressForm::Memory => {
                isa_x86_64::encode_x86_64_selected_memory_form_into(
                    physical,
                    kind,
                    alternative,
                    views,
                    displacement,
                    x86_64_scratch,
                )
                .map_err(Error::X86_64)?;
                intern_validated_form(
                    store,
                    instruction,
                    machine,
                    x86_64_scratch.bytes(),
                    x86_64_scratch.register_reads(),
                    x86_64_scratch.register_writes(),
                    x86_64_scratch.encoded(),
                    Error::ArtifactMismatch,
                )
            }
            AddressForm::HostedWrite => {
                let encoded = encode_x86_64_selected_hosted_write_byte_form(
                    target,
                    physical,
                    kind,
                    alternative,
                    views,
                    displacement,
                )
                .map_err(Error::X86_64)?;
                intern_encoded_form!(
                    store,
                    instruction,
                    machine,
                    encoded,
                    Error::ArtifactMismatch
                )
            }
        },
        Architecture::Aarch64 => {
            let encoded = match address.symbolic.form() {
                AddressForm::Frame => encode_aarch64_selected_frame_form(
                    physical,
                    kind,
                    alternative,
                    views,
                    u32::try_from(displacement).map_err(|_| Error::ArtifactMismatch)?,
                    address.frame_alignment_bytes,
                ),
                AddressForm::Memory => encode_aarch64_selected_memory_form(
                    physical,
                    kind,
                    alternative,
                    views,
                    displacement,
                ),
                AddressForm::HostedWrite => encode_aarch64_selected_hosted_write_byte_form(
                    target,
                    physical,
                    kind,
                    alternative,
                    views,
                    displacement,
                ),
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
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => Err(Error::ArtifactMismatch),
    }
}

pub(super) fn encode_scalar(
    inputs: &RowEncodingInputs<'_, '_>,
    channel: HostedChannel,
    scratch: &mut RowEncodingScratch<'_>,
) -> Result<EncodedRowOutcome, Error> {
    let RowEncodingInputs {
        target,
        selected,
        machine,
        physical,
        ..
    } = *inputs;
    let instruction = selected.id;
    let kind = selected.kind;
    let alternative = machine.alternative.key;
    let store = &mut *scratch.encoded;
    let x86_64_scratch = &mut *scratch.x86_64_scratch;
    let views = operand_views(machine);
    let views = views.as_slice();
    let mismatch_err = Error::ImplicitFootprintMismatch(instruction);
    match target.architecture {
        Architecture::X86_64 => match channel {
            HostedChannel::ExitProcessI32 => {
                let encoded = encode_x86_64_selected_hosted_exit_process_form(
                    target,
                    physical,
                    kind,
                    alternative,
                    views,
                )
                .map_err(Error::X86_64)?;
                intern_encoded_form!(store, instruction, machine, encoded, mismatch_err)
            }
            HostedChannel::None => {
                isa_x86_64::encode_x86_64_selected_form_into(
                    physical,
                    kind,
                    alternative,
                    views,
                    x86_64_scratch,
                )
                .map_err(Error::X86_64)?;
                intern_validated_form(
                    store,
                    instruction,
                    machine,
                    x86_64_scratch.bytes(),
                    x86_64_scratch.register_reads(),
                    x86_64_scratch.register_writes(),
                    x86_64_scratch.encoded(),
                    mismatch_err,
                )
            }
        },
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
            }
            .map_err(Error::Aarch64)?;
            intern_encoded_form!(store, instruction, machine, encoded, mismatch_err)
        }
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => Err(Error::ArtifactMismatch),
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
