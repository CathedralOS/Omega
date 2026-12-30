// Lowers `AccessorScalarAccess` operations for both stable structural swaps/moves and 1/2/4/8-byte scalar reads, writes, and swaps.

use super::super::{Builder, SelectedInstructionKind, SelectedInstructionProvenance};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use crate::instruction_selection::structural_inputs::structural_reference_input::reference_source_geometry;
use legalized_operations::LegalizedScalarInstructionKind;
use selected_instructions::{
    AccessorScalarForm, MachineSemanticKind, SelectedMemoryAccessOrigin, SelectedMemoryAccessRole,
};

pub(crate) fn emit(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<bool, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::AccessorScalarAccess {
        realization,
        location,
        indices,
        transfer,
        ..
    } = row.payload()
    else {
        return Ok(false);
    };
    let invalid = || SelectedInstructionError::custody();
    let demand = realization.demand;
    source.structural.as_ref().ok_or_else(invalid)?;
    let root =
        crate::instruction_selection::selection::reference_input::root_type(source, location.place)
            .ok_or_else(invalid)?;
    let geometry =
        reference_source_geometry(root, &location.path, source.geometry()).ok_or_else(invalid)?;
    if geometry.selected != demand.accessor
        || !geometry.readable
        || !crate::instruction_selection::structural_inputs::runtime_indices_match(
            indices,
            &geometry.elements,
        )
    {
        return Err(invalid());
    }
    let returns_old = demand.operation != terminal_psi::TerminalAccessorKind::Write;
    let writes = matches!(
        demand.operation,
        terminal_psi::TerminalAccessorKind::Write | terminal_psi::TerminalAccessorKind::Swap
    );
    let base = super::super::structural::place_pointer(builder, row, location.place, 0)?;
    let (referent, consumed) = super::super::structural::runtime_address::cross_references(
        builder,
        row,
        location.place,
        base,
        indices,
        &geometry.pointer_slots,
    )?;
    let pointer = super::super::structural::runtime_address::scale(
        builder,
        row,
        location.place,
        geometry.byte_offset,
        referent,
        &indices[consumed..],
    )?;
    let parent = super::super::structural::transport_register(
        builder,
        location.place,
        geometry.byte_offset,
    )?;
    let pointer = super::super::structural::transport_at_byte_offset(
        builder,
        pointer,
        parent,
        geometry.byte_offset,
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![row.operation],
                ..Default::default()
            },
        ),
    )?;
    use super::super::structural::{byte_copy, leaf_copy, local_storage};
    use target_vocabulary::storage::AccessorTransfer;
    if let AccessorTransfer::Structural {
        replacement,
        displaced,
        shape,
    } = transfer
    {
        let terminal_psi::AccessorValue::Structural(ty) = demand.value else {
            return Err(invalid());
        };
        if !demand.uses_stable_observation()
            || source.geometry().shape(ty).ok() != Some(*shape)
            || row.result.is_some()
            || replacement.is_some() != writes
            || displaced.is_some() != returns_old
            || displaced
                .as_ref()
                .is_some_and(|result| result.structural_type != ty)
        {
            return Err(invalid());
        }
        // The active exclusive view already owns this exact region. Stage 06
        // tracks vacancy and custody; native code moves the complete extent.
        let field = || byte_copy::CopyEnd {
            place: location.place,
            pointer,
            byte_offset: 0,
            elements: &[],
        };
        if let Some(result) = displaced {
            let slot = builder.transport.push_structural_local_slot(
                row.operation,
                result.place,
                shape.byte_size.max(1),
                shape.alignment,
            );
            let owned =
                local_storage::address(builder, row, slot, 0, shape.byte_size.max(1), true)?;
            byte_copy::copy(
                builder,
                SelectedMemoryAccessOrigin::Operation(row.operation),
                operation_provenance(row, []),
                field(),
                byte_copy::CopyEnd {
                    place: result.place,
                    pointer: owned,
                    byte_offset: 0,
                    elements: &[],
                },
                shape.byte_size,
            )?;
            builder.transport.pointers.push((result.place, owned));
        }
        if let Some((argument, selectors)) = replacement {
            leaf_copy::copy_operand(source, row, builder, argument, selectors, field(), *shape)?;
        }
        return Ok(true);
    }
    let (
        terminal_psi::AccessorValue::Scalar(scalar),
        AccessorTransfer::Scalar {
            replacement: operand,
        },
    ) = (demand.value, transfer)
    else {
        return Err(invalid());
    };
    let bytes = u8::try_from(demand.transfer_width_bits / 8).map_err(|_| invalid())?;
    if !matches!(bytes, 1 | 2 | 4 | 8)
        || demand.transfer_width_bits != u16::from(bytes) * 8
        || operand.is_some() != writes
        || row.result.is_some() != returns_old
    {
        return Err(invalid());
    }
    let replacement = operand
        .map(|value| {
            let (_, register, _, carrier) = builder.resolve(value).ok_or_else(invalid)?;
            if carrier.as_checking() != scalar {
                return Err(invalid());
            }
            Ok(register)
        })
        .transpose()?;
    if row
        .result
        .is_some_and(|result| result.scalar_type.as_checking() != scalar)
    {
        return Err(invalid());
    }
    let output = row
        .result
        .map(|result| builder.register(result.value, result.definition_site, result.scalar_type))
        .transpose()?;
    // Stable swap reads the displaced value before installing the replacement.
    // Both instructions retain the single swap contract and resolved address.
    let mut source_values =
        Vec::with_capacity(usize::from(operand.is_some()) + usize::from(row.result.is_some()));
    if let Some(value) = operand {
        source_values.push(*value);
    }
    if let Some(result) = row.result {
        source_values.push(result.value);
    }
    let mut provenance = operation_provenance(row, source_values);
    for (write, register) in [(false, output), (true, replacement)] {
        let Some(register) = register else {
            continue;
        };
        let form = AccessorScalarForm { write, bytes };
        let constraint = builder
            .constraints
            .for_semantic(MachineSemanticKind::AccessorScalarAccess(form))
            .ok_or_else(invalid)?;
        super::super::structural::memory_at_origin(
            builder,
            SelectedMemoryAccessOrigin::Operation(row.operation),
            location.place,
            0,
            u32::from(bytes),
            if write {
                SelectedMemoryAccessRole::WritePlace
            } else {
                SelectedMemoryAccessRole::ReadPlace
            },
        )?;
        let contract = builder
            .payloads
            .accessor_contracts
            .push(realization.contract);
        builder.emit(
            SelectedInstructionKind::AccessorScalarAccess {
                form,
                contract,
                byte_offset: 0,
            },
            constraint,
            &[pointer, register],
            provenance.clone(),
        )?;
        // Clear work settlements after the first instruction so a swap
        // (read + write) does not double-charge work units.
        provenance.clear_work();
    }
    // Narrow/signed scalar reads arrive in raw low bits; normalize them to the
    // canonical 64-bit carrier expected by downstream scalar operations.
    if let (Some(raw), Some(result)) = (output, row.result) {
        let normalization =
            crate::instruction_selection::selection::scalar_call_abi::integer_carrier_normalization(
                result.scalar_type,
            );
        let output = if normalization == SelectedInstructionKind::CopyI64 {
            raw
        } else {
            let output =
                builder.register(result.value, result.definition_site, result.scalar_type)?;
            builder.emit(
                normalization,
                crate::instruction_selection::selection::scalar_call_abi::normalization_constraint(
                    normalization,
                    builder.constraints,
                ),
                &[raw, output],
                super::super::value_provenance(result.value),
            )?;
            output
        };
        builder.definitions.push((
            result.value,
            output,
            result.definition_site,
            result.scalar_type,
        ));
    }
    Ok(true)
}
