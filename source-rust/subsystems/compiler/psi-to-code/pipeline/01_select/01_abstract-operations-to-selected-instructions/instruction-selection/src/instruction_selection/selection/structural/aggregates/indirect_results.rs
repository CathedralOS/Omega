// Lowers indirect (sret/x8) aggregate and wide-scalar return pointers at function entry, call sites, and function returns.

use super::super::{
    Builder, PlaceId, SelectedInstructionKind, SelectedInstructionProvenance, VirtualRegisterId,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::aggregate_result_input::{
    call_completion, indirect_result,
};
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::local_storage;
use crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use selected_instructions::{LocalStorageSlotId, SelectedLocalStorageSlot};

pub(crate) fn entry(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let Some(placement) = source.call_plan.result.as_ref() else {
        return Ok(());
    };
    let Some(register) = indirect_result(placement) else {
        return Ok(());
    };
    if environment
        .call_keys(source.call_plan.policy, true)
        .is_none()
    {
        return Err(invalid());
    }
    let Some(result) = source
        .structural
        .as_ref()
        .and_then(|signature| signature.result.as_ref())
    else {
        if placement.shape.byte_size > 8
            && placement.shape.byte_size.is_multiple_of(8)
            && placement.shape.alignment == 8
        {
            let fixed = environment
                .fixed_register_view(register)
                .ok_or_else(|| invalid())?;
            let input = crate::instruction_selection::selection::construction::scalar_graph::wide_integer::scratch_u64_reg(builder, 0)?;
            builder.registers[input.0 as usize].entry_fixed_view = Some(fixed);
            let retained = crate::instruction_selection::selection::construction::scalar_graph::wide_integer::scratch_u64_reg(builder, 1)?;
            builder.emit_copy_i64(input, retained, Default::default())?;
            builder.transport.result_pointer = Some(retained);
            return Ok(());
        }
        return Err(invalid());
    };
    if crate::instruction_selection::structural_inputs::shape(
        result.structural_type,
        source.geometry(),
    ) != Some(placement.shape)
    {
        return Err(invalid());
    }
    let fixed = environment
        .fixed_register_view(register)
        .ok_or_else(|| invalid())?;
    let input = transport_register(builder, result.place, 0)?;
    builder.registers[input.0 as usize].entry_fixed_view = Some(fixed);
    let retained = transport_register(builder, result.place, 0)?;
    builder.emit_copy_i64(input, retained, Default::default())?;
    builder.transport.result_pointer = Some(retained);
    Ok(())
}

pub(crate) fn prepare_call(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<Option<VirtualRegisterId>, SelectedInstructionError> {
    let Some((result, placement)) = call_completion(source, row) else {
        return Ok(None);
    };
    if indirect_result(placement).is_none() {
        return Ok(None);
    }
    let slot = LocalStorageSlotId::Structural {
        operation: row.operation,
        place: result.place,
    };
    if builder
        .transport
        .local_slots
        .iter()
        .any(|existing| existing.id == slot)
    {
        return Err(invalid());
    }
    builder
        .transport
        .local_slots
        .push(SelectedLocalStorageSlot {
            id: slot,
            byte_size: placement.shape.byte_size,
            alignment: placement.shape.alignment,
            reason: selected_instructions::StackSlotReason::NonInlinedAbiCall(row.operation),
        });
    let pointer = local_storage::address(builder, row, slot, 0, placement.shape.byte_size, false)?;
    Ok(Some(pointer))
}

pub(crate) fn finish_call(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (result, placement) = call_completion(source, row).ok_or_else(|| invalid())?;
    let slot = LocalStorageSlotId::Structural {
        operation: row.operation,
        place: result.place,
    };
    let pointer = local_storage::address(builder, row, slot, 0, placement.shape.byte_size, false)?;
    builder.transport.pointers.push((result.place, pointer));
    Ok(())
}

pub(crate) fn returned(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    block: &legalized_operations::LegalizedScalarBlock,
    returned: &legalized_operations::LegalizedScalarReturn,
    place: PlaceId,
    input: Option<VirtualRegisterId>,
    placement: &calling_conventions::ValuePlacement,
    builder: &mut Builder<'_>,
    cleanup_calls: &[(
        target_vocabulary::CallSiteOwner,
        legalized_operations::LegalizedScalarCall,
    )],
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> Result<(), SelectedInstructionError> {
    let destination = source
        .structural
        .as_ref()
        .and_then(|signature| signature.result.as_ref())
        .ok_or_else(|| invalid())?
        .place;
    let pointer = builder.transport.result_pointer.ok_or_else(|| invalid())?;
    // Skip the copy when the returned value was already constructed in place
    // inside the caller's indirect result buffer.
    if let Some(input) = input {
        if input != pointer {
            super::super::byte_copy::copy(
                builder,
                selected_instructions::SelectedMemoryAccessOrigin::Block(block.id),
                Default::default(),
                super::super::byte_copy::CopyEnd {
                    place,
                    pointer: input,
                    byte_offset: 0,
                    elements: &[],
                },
                super::super::byte_copy::CopyEnd {
                    place: destination,
                    pointer,
                    byte_offset: 0,
                    elements: &[],
                },
                placement.shape.byte_size,
            )?;
        }
    } else if !super::super::vector_ssa::emit_store_from_packed_vectors(
        builder,
        selected_instructions::SelectedMemoryAccessOrigin::Block(block.id),
        Default::default(),
        place,
        &super::super::byte_copy::CopyEnd {
            place: destination,
            pointer,
            byte_offset: 0,
            elements: &[],
        },
        placement.shape.byte_size,
    )? {
        return Err(SelectedInstructionError::custody());
    }
    for (owner, call) in cleanup_calls {
        crate::instruction_selection::selection::construction::scalar_graph::cleanup_call::emit(
            function,
            source,
            *owner,
            call,
            returned.effect,
            builder,
            environment,
        )?;
    }
    // Both x86-64 ABIs (System V and Microsoft x64) require the callee to
    // return the hidden sret pointer in RAX; AArch64 leaves X8 caller-known
    // and finishes with `ReturnUnit`.
    let returned_pointer = matches!(
        source.call_plan.policy,
        calling_conventions::CallingPolicy::MicrosoftX64
            | calling_conventions::CallingPolicy::SystemVAMD64
    );
    let pointer = if returned_pointer {
        let output = transport_register(builder, destination, 0)?;
        builder.emit_copy_i64(pointer, output, Default::default())?;
        output
    } else {
        pointer
    };
    builder.emit(
        if returned_pointer {
            SelectedInstructionKind::ReturnScalar
        } else {
            SelectedInstructionKind::ReturnUnit
        },
        if returned_pointer {
            builder.constraints.return_i64
        } else {
            builder.constraints.return_unit
        },
        if returned_pointer {
            std::slice::from_ref(&pointer)
        } else {
            &[]
        },
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                edges: vec![returned.edge],
                work: returned.work.to_vec(),
                ..Default::default()
            },
        ),
    )?;
    Ok(())
}
