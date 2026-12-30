// Lowers `AtomicAccess` operations into target-constrained atomic instructions, including 128-bit compare-exchange via paired 64-bit limbs and single-attempt outcome establishment.

use super::super::structural::runtime_address::{
    Written, cross_references, footprint_at_origin, scale,
};
use super::super::structural::{
    establish_atomic_outcome, place_pointer, transport_at_byte_offset, transport_register,
};
use super::super::{Builder, SelectedInstructionKind, SelectedInstructionProvenance};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use legalized_operations::LegalizedScalarInstructionKind;
use selected_instructions::{MachineSemanticKind, SelectedMemoryAccessOrigin};

pub(crate) fn emit(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<bool, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::AtomicAccess {
        location,
        indices,
        field_byte_offset,
        event,
        outcome,
        ..
    } = row.payload()
    else {
        return Ok(false);
    };
    let (form, geometry, scalar_type) =
        super::atomic_form::form(source, row).ok_or(SelectedInstructionError::custody())?;
    // On x86-64, 128-bit CAS requires `cmpxchg16b` (`x86_wide_compare_exchange`),
    // which is gated by the deployment feature set rather than baseline x86-64.
    if form.width == selected_instructions::AtomicWidth::Bits128
        && builder.environment.target().architecture == target::Architecture::X86_64
        && !builder.x86_wide_compare_exchange
    {
        return Err(SelectedInstructionError::AtomicFormUnavailable {
            target: builder.environment.target(),
            form,
            function,
            machine: source.machine,
            operation: row.operation,
        });
    }
    let constraint = builder
        .constraints
        .for_semantic(MachineSemanticKind::AtomicAccess(form))
        .ok_or(SelectedInstructionError::AtomicFormUnavailable {
            target: builder.environment.target(),
            form,
            function,
            machine: source.machine,
            operation: row.operation,
        })?;
    let base = place_pointer(builder, row, location.place, 0)?;
    let (referent, leaf_index) = cross_references(
        builder,
        row,
        location.place,
        base,
        indices,
        &geometry.pointer_slots,
    )?;
    let leaf_indices = &indices[leaf_index..];
    let scaled = scale(
        builder,
        row,
        location.place,
        geometry.byte_offset,
        referent,
        leaf_indices,
    )?;
    let address = transport_register(builder, location.place, geometry.byte_offset)?;
    let address = transport_at_byte_offset(
        builder,
        scaled,
        address,
        geometry.byte_offset,
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![row.operation],
                ..Default::default()
            },
        ),
    )?;
    // 128-bit wide integers live in stack slots rather than single GPRs, so we
    // unpack expected/replacement into low/high 64-bit halves and spill the
    // observed pair back to the result's wide slot.
    if form.width == selected_instructions::AtomicWidth::Bits128 {
        let result = row.result.ok_or(SelectedInstructionError::custody())?;
        let semantic_vocabulary::ClosedScalarType::Integer(integer) = scalar_type else {
            return Err(SelectedInstructionError::custody());
        };
        let terminal_psi::AtomicAccessEvent::CompareExchange {
            expected,
            replacement,
            ..
        } = *event
        else {
            return Err(SelectedInstructionError::custody());
        };
        let wide_operand = |value| {
            builder
                .resolve_wide(value)
                .filter(|(_, operand_type)| *operand_type == integer)
                .map(|(slot, _)| slot)
                .ok_or_else(|| {
                    SelectedInstructionError::custody_because(
                        "wide compare-exchange operand has no matching stack value",
                    )
                })
        };
        let expected_slot = wide_operand(expected)?;
        let replacement_slot = wide_operand(replacement)?;
        let mut emitter = super::super::wide_integer::WideEmitter::new(builder, row, Vec::new());
        let expected_address = emitter.slot_addr(expected_slot)?;
        let replacement_address = emitter.slot_addr(replacement_slot)?;
        let expected_low = emitter.load_u64(expected_address, 0)?;
        let expected_high = emitter.load_u64(expected_address, 8)?;
        let replacement_low = emitter.load_u64(replacement_address, 0)?;
        let replacement_high = emitter.load_u64(replacement_address, 8)?;
        let observed_low = emitter.reg()?;
        let observed_high = emitter.reg()?;
        for written in [Written::None, Written::Structural] {
            footprint_at_origin(
                emitter.builder,
                SelectedMemoryAccessOrigin::Operation(row.operation),
                location.place,
                *field_byte_offset,
                u32::from(form.width.bytes()),
                leaf_indices,
                written,
            )?;
        }
        let mut provenance_values: Vec<_> =
            indices.iter().map(|index| index.operand.value).collect();
        provenance_values.extend([expected, replacement, result.value]);
        emitter.builder.emit(
            SelectedInstructionKind::AtomicAccess { form },
            constraint,
            &[
                address,
                expected_low,
                expected_high,
                replacement_low,
                replacement_high,
                observed_low,
                observed_high,
            ],
            operation_provenance(row, provenance_values),
        )?;
        let result_slot =
            super::super::wide_integer::ensure_wide_slot(emitter.builder, result.value, integer);
        let result_address = emitter.slot_addr(result_slot)?;
        emitter.store_u64(result_address, 0, observed_low)?;
        emitter.store_u64(result_address, 8, observed_high)?;
        emitter.builder.wide_definitions.push((
            result.value,
            result_slot,
            result.definition_site,
            integer,
        ));
        return Ok(true);
    }
    let mut values = event.operands();
    let mut registers = Vec::with_capacity(
        1 + values.len()
            + usize::from(row.result.is_some() || outcome.is_some())
            + usize::from(outcome.is_some()),
    );
    registers.push(address);
    for value in &values {
        let (_, register, site, actual_type) = builder
            .resolve(*value)
            .ok_or(SelectedInstructionError::custody())?;
        if actual_type != scalar_type {
            return Err(SelectedInstructionError::custody());
        }
        // Common subexpression elimination may give the expected and
        // replacement operands one value. Their fixed input views can differ.
        let input = if registers.contains(&register) {
            builder.copy(register, *value, site, actual_type)?
        } else {
            register
        };
        registers.push(input);
    }
    let closed_type = scalar_type;
    let raw = if let Some(result) = row.result {
        let register = builder.register(result.value, result.definition_site, closed_type)?;
        registers.push(register);
        Some(register)
    } else if let Some((result, layout)) = outcome {
        let register =
            transport_register(builder, result.place, layout.cases[0].fields[0].byte_offset)?;
        registers.push(register);
        Some(register)
    } else {
        None
    };
    let outcome_tag = if let Some((result, layout)) = outcome {
        if form.outcome_operand().is_none() {
            return Err(SelectedInstructionError::custody());
        }
        let tag = transport_register(builder, result.place, layout.tag_byte_offset)?;
        registers.push(tag);
        Some(tag)
    } else {
        None
    };
    for (needed, written) in [
        (event.observes_resident(), Written::None),
        (event.modifies_resident(), Written::Structural),
    ] {
        if needed {
            footprint_at_origin(
                builder,
                SelectedMemoryAccessOrigin::Operation(row.operation),
                location.place,
                *field_byte_offset,
                u32::from(form.width.bytes()),
                leaf_indices,
                written,
            )?;
        }
    }
    values.extend(indices.iter().map(|index| index.operand.value));
    if let Some(result) = row.result {
        values.push(result.value);
    }
    builder.emit(
        SelectedInstructionKind::AtomicAccess { form },
        constraint,
        &registers,
        operation_provenance(row, values),
    )?;
    if let (Some(raw), Some(result)) = (raw, row.result) {
        let normalization =
            crate::instruction_selection::selection::scalar_call_abi::integer_carrier_normalization(
                closed_type,
            );
        let output = if normalization == SelectedInstructionKind::CopyI64 {
            raw
        } else {
            let output = builder.register(result.value, result.definition_site, closed_type)?;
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
        builder
            .definitions
            .push((result.value, output, result.definition_site, closed_type));
    }
    if outcome.is_some() {
        let raw = raw.ok_or(SelectedInstructionError::custody())?;
        let tag = outcome_tag.ok_or(SelectedInstructionError::custody())?;
        establish_atomic_outcome(source, row, builder, raw, tag, scalar_type)?;
    }
    Ok(true)
}
