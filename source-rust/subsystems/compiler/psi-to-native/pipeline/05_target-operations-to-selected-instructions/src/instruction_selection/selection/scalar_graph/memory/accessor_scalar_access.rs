use super::super::{Builder, SelectedInstructionKind, SelectedInstructionProvenance};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::structural_inputs::structural_reference_input::reference_source_geometry;
use legalized_operations::{LegalizedScalarInstruction, LegalizedScalarInstructionKind};
use selected_instructions::{
    AccessorScalarForm, MachineSemanticKind, SelectedMemoryAccessOrigin, SelectedMemoryAccessRole,
};

pub(crate) fn emit(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<bool, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::AccessorScalarAccess {
        realization,
        location,
        indices,
        operand,
        ..
    } = &row.kind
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
    let form = AccessorScalarForm {
        write: demand.operation == terminal_psi::TerminalAccessorKind::Write,
        bytes: u8::try_from(demand.transfer_width_bits / 8).map_err(|_| invalid())?,
    };
    if form.ordinary_semantic().is_none()
        || demand.transfer_width_bits != u16::from(form.bytes) * 8
        || operand.is_some() != form.write
        || row.result.is_some() == form.write
    {
        return Err(invalid());
    }
    let constraint = builder
        .constraints
        .keys
        .for_semantic(MachineSemanticKind::AccessorScalarAccess(form))
        .ok_or_else(invalid)?;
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
        SelectedInstructionProvenance {
            operations: vec![row.operation],
            ..Default::default()
        },
    )?;
    let offset = 0;
    let mut registers = vec![pointer];
    if let Some(value) = operand {
        let (_, register, _, scalar) = builder.resolve(*value).ok_or_else(invalid)?;
        if scalar.as_checking() != demand.scalar {
            return Err(invalid());
        }
        registers.push(register);
    }
    // Preparation closed the result's type; it must be the accessor's declared scalar.
    if row
        .result
        .is_some_and(|result| result.scalar_type.as_checking() != demand.scalar)
    {
        return Err(invalid());
    }
    let output = row
        .result
        .map(|result| builder.register(result.value, result.definition_site, result.scalar_type))
        .transpose()?;
    if let Some(output) = output {
        registers.push(output);
    }
    super::super::structural::memory_at_origin(
        builder,
        SelectedMemoryAccessOrigin::Operation(row.operation),
        location.place,
        offset,
        u32::from(form.bytes),
        if form.write {
            SelectedMemoryAccessRole::WritePlace
        } else {
            SelectedMemoryAccessRole::ReadPlace
        },
    )?;
    builder.emit(
        SelectedInstructionKind::AccessorScalarAccess {
            form,
            contract: realization.contract,
            byte_offset: offset,
        },
        constraint,
        &registers,
        operation_provenance(
            row,
            operand
                .iter()
                .copied()
                .chain(row.result.map(|result| result.value))
                .collect(),
        ),
    )?;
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
                    &builder.constraints.keys,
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
