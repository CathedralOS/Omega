// Lowers byte-sequence writes, indexed 1/4/8-byte reads, length queries, byte-predicate scans, and equality comparisons.

use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::selection::construction::scalar_graph::structural::provenance;
use crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register;
use crate::instruction_selection::selection::construction::scalar_graph::structural::{
    Builder, IntegerSign, IntegerType, LegalizedScalarInstructionKind, PlaceId, ScalarType,
    SelectedInstructionKind, SelectedMemoryAccessRole, ValueId, VirtualRegisterId, memory,
    obligation_provenance,
};
use crate::instruction_selection::selection::construction::scalar_graph::structural::{
    byte_concatenation, byte_field_store,
};
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use terminal_psi::control_flow::ByteSequenceOperand;

pub(crate) fn write(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    immediate_constants: &crate::instruction_selection::selection::construction::scalar_graph::arithmetic::integer_arithmetic::ImmediateConstants<'_>,
) -> Result<(), SelectedInstructionError> {
    let LegalizedScalarInstructionKind::ByteSequenceWrite {
        ref destination,
        ref indices,
        index,
        value,
        length,
        obligation,
        accepted_fact,
    } = *row.payload()
    else {
        return Err(invalid());
    };
    let active_view = destination
        .path
        .is_empty()
        .then(|| builder.transport.view(destination.place).copied())
        .flatten();
    let folded_index = if active_view.is_some() {
        immediate_constants.byte_subslice_index(row)
    } else {
        None
    };
    let (index_register, index_type) = if let Some(folded) = &folded_index {
        (None, folded.scalar_type)
    } else {
        let (_, register, _, scalar_type) = builder.resolve(index).ok_or_else(|| invalid())?;
        (Some(register), scalar_type)
    };
    let (_, value_register, _, value_type) = builder.resolve(value).ok_or_else(|| invalid())?;
    let Some((geometry, terminal_psi::StructuralTypeShape::ByteSequence(_))) =
        crate::instruction_selection::selection::construction::scalar_graph::structural::descriptor_operands::source_geometry(function, destination)
    else {
        return Err(invalid());
    };
    let byte_width: u8 = match value_type {
        semantic_vocabulary::ClosedScalarType::Integer(integer)
            if integer.sign() == IntegerSign::Unsigned =>
        {
            match integer.bits() {
                8 => 1,
                32 => 4,
                64 => 8,
                _ => return Err(invalid()),
            }
        }
        semantic_vocabulary::ClosedScalarType::UnsizedBoolean
        | semantic_vocabulary::ClosedScalarType::BooleanBits(_)
        | semantic_vocabulary::ClosedScalarType::Integer(_)
        | semantic_vocabulary::ClosedScalarType::IeeeFloat(_)
        | semantic_vocabulary::ClosedScalarType::Callable(_) => return Err(invalid()),
    };
    if !crate::instruction_selection::structural_inputs::runtime_indices_match(
        indices,
        &geometry.elements,
    ) || row.result.is_some()
        || index_type
            != semantic_vocabulary::ClosedScalarType::Integer(
                semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 64)
                    .map_err(|_| invalid())?,
            )
    {
        return Err(invalid());
    }
    let pointer = if let Some(view) = active_view {
        view.backing_pointer
    } else if destination.path.is_empty() {
        backing_pointer_without_active_view(function, builder, row, destination.place)?
    } else {
        crate::instruction_selection::selection::construction::scalar_graph::structural::descriptor_operands::backing(
            function,
            builder,
            row,
            destination,
            indices,
        )?
    };
    let (physical_index, zero_offset_folded) = if let Some(view) = active_view {
        backing_index_for_view(
            builder,
            row,
            destination.place,
            view,
            index_register,
            folded_index.as_ref(),
        )?
    } else {
        (index_register.ok_or_else(|| invalid())?, None)
    };
    let address = transport_register(builder, destination.place, 0)?;
    let address_provenance = if let Some((folded_constant, root_length)) = zero_offset_folded {
        crate::instruction_selection::selection::construction::scalar_graph::arithmetic::integer_arithmetic::merged_operation_provenance(
            folded_constant,
            row,
            vec![index, length, root_length],
            vec![obligation],
        )
    } else {
        obligation_provenance(row, &[index, length], &[obligation])
    };
    builder.emit_byte_view_address(pointer, physical_index, address, address_provenance)?;
    let write_role = SelectedMemoryAccessRole::WriteByteSequence {
        index,
        value,
        length,
        obligation,
        accepted_fact,
    };
    if destination.path.is_empty() {
        charge_backing_roots(
            function,
            builder,
            row,
            destination.place,
            length,
            |extent| SelectedMemoryAccessRole::WriteByteSpan {
                length: extent,
                obligation,
                accepted_fact,
            },
            0,
            u32::from(byte_width),
            write_role,
        )?;
    } else {
        memory(
            builder,
            row,
            destination.place,
            0,
            u32::from(byte_width),
            write_role,
        )?;
    }
    builder.emit_store(
        0,
        byte_width,
        address,
        value_register,
        operation_provenance(row, [index, value, length]),
    )
}

pub(crate) fn byte_observation(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    immediate_constants: &crate::instruction_selection::selection::construction::scalar_graph::arithmetic::integer_arithmetic::ImmediateConstants<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match row.payload() {
        LegalizedScalarInstructionKind::ByteSequenceRead { .. } => {
            byte_sequence_read(function, builder, row, immediate_constants)
        }
        LegalizedScalarInstructionKind::ByteSequenceLength {
            source,
            length_byte_offset,
            ..
        } => {
            let (_, terminal_psi::StructuralTypeShape::ByteSequence(carrier)) =
                crate::instruction_selection::selection::construction::scalar_graph::structural::descriptor_operands::source_geometry(function, source).ok_or(invalid())?
            else {
                return Err(invalid());
            };
            if let terminal_psi::ByteSequenceCarrier::BoundedView { capacity, .. } = carrier {
                let result = row.result.ok_or(invalid())?;
                let output =
                    builder.register(result.value, result.definition_site, result.scalar_type)?;
                builder.emit_materialize_i64(
                    semantic_vocabulary::IntegerValue::Unsigned(u128::from(capacity)),
                    output,
                    provenance(row),
                )?;
                return Ok(output);
            }
            // BoundedOwned stores length at offset 0 (`[len][bytes]`), while borrowed
            // descriptors store length at offset 8 (`[ptr][len]`).
            let expected = if matches!(
                carrier,
                terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
            ) {
                0
            } else {
                8
            };
            if *length_byte_offset != expected {
                return Err(invalid());
            }
            if source.path.is_empty()
                && expected == 8
                && let Some(const_len) = builder.transport.vector_ssa.view_length(source.place)
            {
                let result = row.result.ok_or(invalid())?;
                let output =
                    builder.register(result.value, result.definition_site, result.scalar_type)?;
                builder.emit_materialize_i64(
                    semantic_vocabulary::IntegerValue::Unsigned(u128::from(const_len)),
                    output,
                    provenance(row),
                )?;
                return Ok(output);
            }
            if source.path.is_empty()
                && let Some(view) = builder.transport.view(source.place).copied()
            {
                byte_sequence_length_from_view(builder, row, view, *length_byte_offset)
            } else {
                crate::instruction_selection::selection::construction::scalar_graph::structural::primitive_locals::read(
                    function, builder, row,
                )
            }
        }
        _ => Err(invalid()),
    }
}

fn byte_sequence_read(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    immediate_constants: &crate::instruction_selection::selection::construction::scalar_graph::arithmetic::integer_arithmetic::ImmediateConstants<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::ByteSequenceRead {
        ref source,
        ref indices,
        index,
        length,
        obligation,
        accepted_fact,
    } = *row.payload()
    else {
        return Err(invalid());
    };
    let definition = row.result.ok_or_else(|| invalid())?;
    let active_view = source
        .path
        .is_empty()
        .then(|| builder.transport.view(source.place).copied())
        .flatten();
    let folded_index = if active_view.is_some() {
        immediate_constants.byte_subslice_index(row)
    } else {
        None
    };
    let (index_register, index_type) = if let Some(folded) = &folded_index {
        (None, folded.scalar_type)
    } else {
        let (_, register, _, scalar_type) = builder.resolve(index).ok_or_else(|| invalid())?;
        (Some(register), scalar_type)
    };
    let Some((geometry, terminal_psi::StructuralTypeShape::ByteSequence(_))) =
        crate::instruction_selection::selection::construction::scalar_graph::structural::descriptor_operands::source_geometry(function, source)
    else {
        return Err(invalid());
    };
    let byte_width: u8 = match definition.scalar_type {
        semantic_vocabulary::ClosedScalarType::Integer(integer)
            if integer.sign() == IntegerSign::Unsigned =>
        {
            match integer.bits() {
                8 => 1,
                32 => 4,
                64 => 8,
                _ => return Err(invalid()),
            }
        }
        semantic_vocabulary::ClosedScalarType::UnsizedBoolean
        | semantic_vocabulary::ClosedScalarType::BooleanBits(_)
        | semantic_vocabulary::ClosedScalarType::Integer(_)
        | semantic_vocabulary::ClosedScalarType::IeeeFloat(_)
        | semantic_vocabulary::ClosedScalarType::Callable(_) => return Err(invalid()),
    };
    if !crate::instruction_selection::structural_inputs::runtime_indices_match(
        indices,
        &geometry.elements,
    ) || index_type
        != semantic_vocabulary::ClosedScalarType::Integer(
            semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 64)
                .map_err(|_| invalid())?,
        )
    {
        return Err(invalid());
    }
    let pointer = if let Some(view) = active_view {
        view.backing_pointer
    } else if source.path.is_empty() {
        backing_pointer_without_active_view(function, builder, row, source.place)?
    } else {
        crate::instruction_selection::selection::construction::scalar_graph::structural::descriptor_operands::backing(
            function,
            builder,
            row,
            source,
            indices,
        )?
    };
    let (physical_index, zero_offset_folded) = if let Some(view) = active_view {
        backing_index_for_view(
            builder,
            row,
            source.place,
            view,
            index_register,
            folded_index.as_ref(),
        )?
    } else {
        (index_register.ok_or_else(|| invalid())?, None)
    };
    let output = builder.register(
        definition.value,
        definition.definition_site,
        definition.scalar_type,
    )?;
    let read_role = SelectedMemoryAccessRole::ReadByteSequence {
        index,
        length,
        obligation,
        accepted_fact,
    };
    let record_read_memory = |builder: &mut Builder<'_>| -> Result<(), SelectedInstructionError> {
        if source.path.is_empty() {
            charge_backing_roots(
                function,
                builder,
                row,
                source.place,
                length,
                |extent| SelectedMemoryAccessRole::ReadByteSpan {
                    length: extent,
                    obligation,
                    accepted_fact,
                },
                unsliced_payload_offset(function, source.place),
                u32::from(byte_width),
                read_role,
            )
        } else {
            memory(
                builder,
                row,
                source.place,
                0,
                u32::from(byte_width),
                read_role,
            )
        }
    };
    let read_provenance = if let Some((folded_constant, root_length)) = zero_offset_folded {
        crate::instruction_selection::selection::construction::scalar_graph::arithmetic::integer_arithmetic::merged_operation_provenance(
            folded_constant,
            row,
            vec![index, length, root_length, definition.value],
            vec![obligation],
        )
    } else {
        operation_provenance(row, [index, length, definition.value])
    };
    match byte_width {
        1 => {
            record_read_memory(builder)?;
            builder.emit(
                SelectedInstructionKind::Load8Indexed,
                builder.constraints.load8_indexed.ok_or_else(|| invalid())?,
                &[pointer, physical_index, output],
                read_provenance,
            )?;
        }
        4 => {
            let address = transport_register(builder, source.place, 0)?;
            builder.emit_byte_view_address(
                pointer,
                physical_index,
                address,
                obligation_provenance(row, &[index, length], &[obligation]),
            )?;
            record_read_memory(builder)?;
            builder.emit(
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                builder.constraints.load32.ok_or_else(|| invalid())?,
                &[address, output],
                read_provenance,
            )?;
        }
        8 => {
            let address = transport_register(builder, source.place, 0)?;
            builder.emit_byte_view_address(
                pointer,
                physical_index,
                address,
                obligation_provenance(row, &[index, length], &[obligation]),
            )?;
            record_read_memory(builder)?;
            builder.emit(
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                builder.constraints.load64.ok_or_else(|| invalid())?,
                &[address, output],
                read_provenance,
            )?;
        }
        _ => return Err(invalid()),
    }
    Ok(output)
}

pub(crate) fn charge_backing_roots(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    place: PlaceId,
    length: ValueId,
    span: impl Fn(ValueId) -> SelectedMemoryAccessRole,
    sequence_offset: u32,
    sequence_count: u32,
    sequence: SelectedMemoryAccessRole,
) -> Result<(), SelectedInstructionError> {
    match crate::instruction_selection::selection::byte_view_homes::view_backing_roots(
        function,
        &builder.transport.views,
        place,
        length,
    )? {
        Some(roots) => {
            for (root, extent) in roots {
                memory(builder, row, root, 0, 0, span(extent))?;
            }
        }
        None => memory(
            builder,
            row,
            place,
            sequence_offset,
            sequence_count,
            sequence,
        )?,
    }
    Ok(())
}

// Owned bounded byte sequences begin with an 8-byte length header, whereas
// borrowed byte views point directly at byte 0 of their payload.
pub(crate) fn unsliced_payload_offset(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
) -> u32 {
    if crate::instruction_selection::selection::byte_concatenation_input::owner_layout_type(
        function, place,
    )
    .is_some()
    {
        8
    } else {
        0
    }
}

fn backing_index_for_view<'a>(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    place: PlaceId,
    view: crate::instruction_selection::selection::byte_view_homes::ByteViewHomes,
    index_register: Option<VirtualRegisterId>,
    folded_index: Option<
        &crate::instruction_selection::selection::construction::scalar_graph::arithmetic::integer_arithmetic::FoldedByteSubsliceIndex<'a>,
    >,
) -> Result<
    (
        VirtualRegisterId,
        Option<(
            Option<legalized_operations::native_geometry::NativeRow<'a>>,
            ValueId,
        )>,
    ),
    SelectedInstructionError,
> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let (index, length, obligation, accepted_fact) = match *row.payload() {
        LegalizedScalarInstructionKind::ByteSequenceRead {
            index,
            length,
            obligation,
            accepted_fact,
            ..
        }
        | LegalizedScalarInstructionKind::ByteSequenceWrite {
            index,
            length,
            obligation,
            accepted_fact,
            ..
        } => (index, length, obligation, accepted_fact),
        _ => return Err(invalid()),
    };
    if let Some(folded) = folded_index {
        if folded.immediate == 0 {
            return Ok((
                view.byte_offset,
                Some((folded.folded_constant, view.root_length)),
            ));
        }
        let offset = transport_register(builder, place, 0)?;
        let handle = builder.payloads.exact_facts.push(accepted_fact);
        builder.emit(
            SelectedInstructionKind::ExactAddI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::from_integer_value(semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                    folded.immediate,
                ))).expect("selected immediate fits 64 bits"),
                obligation,
accepted_fact: handle,
            },
            builder.constraints.add_i64_immediate,
            &[view.byte_offset, offset],
            crate::instruction_selection::selection::construction::scalar_graph::arithmetic::integer_arithmetic::merged_operation_provenance(
                folded.folded_constant,
                row,
                vec![index, length, view.root_length],
                vec![obligation],
            ),
        )?;
        return Ok((offset, None));
    }
    let index_register = index_register.ok_or_else(|| invalid())?;
    let offset = transport_register(builder, place, 0)?;
    let handle = builder.payloads.exact_facts.push(accepted_fact);
    builder.emit(
        SelectedInstructionKind::ExactAddI64 {
            obligation,
            accepted_fact: handle,
        },
        builder.constraints.add_i64,
        &[view.byte_offset, index_register, offset],
        obligation_provenance(row, &[index, length, view.root_length], &[obligation]),
    )?;
    Ok((offset, None))
}

fn backing_pointer_without_active_view(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    source: PlaceId,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    crate::instruction_selection::selection::construction::scalar_graph::structural::descriptor_operands::backing(
        function,
        builder,
        row,
        &terminal_psi::StructuralArgument {
            place: source,
            path: terminal_psi::ThinList::new(),
            access: terminal_psi::StructuralAccess::SharedBorrow,
        },
        &[],
    )
}

/// Return the first byte of the view. Indexed accesses use the backing
/// pointer separately because their physical index already includes the offset.
pub(crate) fn start_pointer(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    source: PlaceId,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let Some(view) = builder.transport.view(source).copied() else {
        return backing_pointer_without_active_view(function, builder, row, source);
    };
    let address = transport_register(builder, source, 0)?;
    builder.emit_byte_view_address(
        view.backing_pointer,
        view.byte_offset,
        address,
        provenance(row),
    )?;
    Ok(address)
}

pub(crate) fn backing_pointer(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    source: PlaceId,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if let Some(view) = builder.transport.view(source) {
        return Ok(view.backing_pointer);
    }
    backing_pointer_without_active_view(function, builder, row, source)
}

fn byte_sequence_length_from_view(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    view: crate::instruction_selection::selection::byte_view_homes::ByteViewHomes,
    length_byte_offset: u32,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let result = row.result.ok_or_else(|| invalid())?;
    if !matches!(length_byte_offset, 0 | 8)
        || result.scalar_type
            != semantic_vocabulary::ClosedScalarType::Integer(
                semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 64)
                    .map_err(|_| invalid())?,
            )
    {
        return Err(invalid());
    }
    let can_reuse = builder.conversion_alias_plan.can_alias(result.value)
        || (row.ownership.is_empty()
            && builder
                .registers
                .get(view.byte_length.0 as usize)
                .is_some_and(|reg| {
                    reg.class == builder.class
                        && reg.entry_fixed_view.is_none()
                        && reg.scalar_type == result.scalar_type.as_checking()
                })
            && builder
                .conversion_alias_plan
                .can_alias_same_type(result.value));
    if can_reuse {
        builder
            .pending_provenance
            .extend_operations([row.operation]);
        builder.pending_provenance.extend_values([result.value]);
        builder
            .pending_provenance
            .extend_work(row.work.iter().copied());
        return Ok(view.byte_length);
    }
    let output = builder.register(result.value, result.definition_site, result.scalar_type)?;
    builder.emit_copy_i64(
        view.byte_length,
        output,
        operation_provenance(row, [result.value]),
    )?;
    Ok(output)
}

pub(crate) fn byte_predicate(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::ByteSequencePredicate { operand, predicate } =
        row.payload()
    else {
        return Err(invalid());
    };
    let result = row.result.ok_or_else(|| invalid())?;
    let integer =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| invalid())?);
    let (_, count, _, count_type) = builder.resolve(operand.length()).ok_or_else(|| invalid())?;
    if result.scalar_type
        != semantic_vocabulary::ClosedScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )
        || count_type.as_checking() != integer
    {
        return Err(invalid());
    }
    let base = byte_concatenation::operand_pointer(function, builder, row, operand)?;
    measured_span_reads(function, builder, row, operand)?;
    let cursor = byte_field_store::scratch(builder, 2)?;
    let byte = byte_field_store::scratch(builder, 3)?;
    let output = builder.register(result.value, result.definition_site, result.scalar_type)?;
    builder.emit(
        SelectedInstructionKind::ScanByteSequence {
            predicate: *predicate,
        },
        builder
            .constraints
            .scan_byte_sequence
            .ok_or_else(|| invalid())?,
        &[base, count, cursor, byte, output],
        operation_provenance(row, [operand.length(), result.value]),
    )?;
    Ok(output)
}

pub(crate) fn byte_equal(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::ByteSequenceEqual { left, right } = row.payload() else {
        return Err(invalid());
    };
    let result = row.result.ok_or_else(|| invalid())?;
    let integer =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| invalid())?);
    let (_, left_count, _, left_count_type) =
        builder.resolve(left.length()).ok_or_else(|| invalid())?;
    let (_, right_count, _, right_count_type) =
        builder.resolve(right.length()).ok_or_else(|| invalid())?;
    if result.scalar_type
        != semantic_vocabulary::ClosedScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )
        || left_count_type.as_checking() != integer
        || right_count_type.as_checking() != integer
    {
        return Err(invalid());
    }
    let left_base = byte_concatenation::operand_pointer(function, builder, row, left)?;
    let right_base = byte_concatenation::operand_pointer(function, builder, row, right)?;
    measured_span_reads(function, builder, row, left)?;
    measured_span_reads(function, builder, row, right)?;
    let cursor = byte_field_store::scratch(builder, 4)?;
    let left_byte = byte_field_store::scratch(builder, 5)?;
    let right_byte = byte_field_store::scratch(builder, 6)?;
    let output = builder.register(result.value, result.definition_site, result.scalar_type)?;
    builder.emit(
        SelectedInstructionKind::CompareByteSequences,
        builder
            .constraints
            .compare_byte_sequences
            .ok_or_else(|| invalid())?,
        &[
            left_base,
            left_count,
            right_base,
            right_count,
            cursor,
            left_byte,
            right_byte,
            output,
        ],
        operation_provenance(row, [left.length(), right.length(), result.value]),
    )?;
    Ok(output)
}

fn measured_span_reads(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    operand: &ByteSequenceOperand,
) -> Result<(), SelectedInstructionError> {
    let (offset, roots) = crate::instruction_selection::selection::construction::scalar_graph::structural::byte_concatenation::operand_span(function, builder, operand)?;
    for (root, length) in roots {
        memory(
            builder,
            row,
            root,
            offset,
            0,
            SelectedMemoryAccessRole::ReadMeasuredSpan { length },
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometry};
    use crate::instruction_selection::selection::construction::scalar_graph::arithmetic::integer_arithmetic::{
        ImmediateCapabilities, ImmediateConstants,
    };
    use crate::instruction_selection::selection::structural::access_lifecycles::tests::with_builder;
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
    use legalized_operations::{
        LegalizedCallUnitParameter, LegalizedStructuralContract,
        LegalizedValueDefinition,
    };
    use operation_evidence::provenance::ValueDefinitionSite;
    use optimization_unit::{AcceptedObligationFact, EffectLink};
    use semantic_vocabulary::{
        BlockId, ClosedIntegerType, ClosedScalarType, IntegerSign, MachineId, ObligationId,
        OperationId, PlaceId, StructuralTypeId, ValueId,
    };
    use target::NativeTarget;
    use terminal_psi::{
        ByteSequenceCarrier, StructuralAccess, StructuralArgument, StructuralMultiplicity,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityTableBuilder,
        SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker,
    };

    #[test]
    fn wide_byte_sequence_read_attaches_memory_access_to_load_not_address() {
        let place = PlaceId::new(1).unwrap();
        let structural_type = StructuralTypeId::new(1).unwrap();
        let index_val = ValueId::new(1).unwrap();
        let length_val = ValueId::new(2).unwrap();
        let result_val = ValueId::new(3).unwrap();
        let obligation = ObligationId::new(1).unwrap();
        let operation = OperationId::new(1).unwrap();
        let machine = MachineId::new(1).unwrap();
        let u64_ty =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let mut names = TerminalIdentityTableBuilder::default();
        let bytes_name = names.intern("Bytes");
        let bytes_declaration = StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: structural_type,
            identity: bytes_name,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::SharedBorrow),
            }),
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let accepted_fact = AcceptedObligationFact::new(
            TerminalPsiIdentity {
                vocabulary_marker: VocabularyMarker::CURRENT,
                program_fingerprint: SemanticFingerprint::from_bytes([0; 32]),
            },
            [0; 32],
            machine,
            operation,
            obligation,
            Vec::new(),
        );

        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            let geometry =
                NativeGeometry::new(std::slice::from_ref(&bytes_declaration), target).unwrap();
            let ptr_shape = ValueShape::integer(8, 8);
            let call_plan = evaluate_call_plan(
                CallingPolicy::native_for_target(target),
                &CallSignature {
                    parameters: vec![ptr_shape],
                    result: None,
                },
            )
            .unwrap();
            let function = crate::test_support::fixtures::FunctionFixture {
                machine,
                attachment: None,
                provenance: Default::default(),
                call_plan: call_plan.clone(),
                parameters: Vec::new(),
                structural: Some(LegalizedStructuralContract {
                    result: None,
                    structural_types: vec![bytes_declaration.clone()].into(),
                    parameters: std::sync::Arc::from([LegalizedCallUnitParameter {
                        semantic: terminal_psi::StructuralParameterDeclaration {
                            place,
                            position: 0,
                            structural_type,
                            multiplicity: StructuralMultiplicity::Unrestricted,
                            access: StructuralAccess::SharedBorrow,
                            qualifications: Vec::new().into(),
                            projected_qualifications: Vec::new().into(),
                            additional_input_qualifications: Vec::new().into(),
                        },
                        target: target_vocabulary::TargetStructuralParameter {
                            place,
                            structural_type,
                            multiplicity: StructuralMultiplicity::Unrestricted,
                            access: StructuralAccess::SharedBorrow,
                            projected_qualifications: Vec::new().into(),
                            shape: ptr_shape,
                            placement: call_plan.parameters[0].clone(),
                        },
                    }]),
                    structural_places: std::sync::Arc::from([]),
                    entry_claims: std::sync::Arc::from([]),
                    block_entry_claims: std::sync::Arc::from([]),
                    published_service_ceiling: std::sync::Arc::from([]),
                }),
                entry_block: BlockId::new(1).unwrap(),
                blocks: Vec::new(),
            };
            let fixture = crate::test_support::fixture_slab(function.clone());
            let source = NativeFunction::new(&fixture, &geometry);
            let caps = ImmediateCapabilities {
                architecture: target.architecture,
                add_i64_immediate: true,
                subtract_i64_immediate: true,
                compare_i64_immediate: true,
            };
            let empty_required =
                crate::instruction_selection::selection::value_transport::RequiredValues::default();
            let immediate_constants =
                ImmediateConstants::analyze(&source, caps, &[], &[], &empty_required, None);

            for (bits, expected_load) in [
                (8u16, SelectedInstructionKind::Load8Indexed),
                (32u16, SelectedInstructionKind::Load32 { byte_offset: 0 }),
                (64u16, SelectedInstructionKind::Load64 { byte_offset: 0 }),
            ] {
                let out_type = ClosedScalarType::Integer(
                    ClosedIntegerType::new(IntegerSign::Unsigned, bits).unwrap(),
                );
                let row = legalized_operations::LegalizedScalarInstruction {
                    operation,
                    result: Some(LegalizedValueDefinition {
                        value: result_val,
                        definition_site: ValueDefinitionSite::Node {
                            block: BlockId::new(1).unwrap(),
                            node: 0,
                        },
                        scalar_type: out_type,
                    }),
                    kind: LegalizedScalarInstructionKind::ByteSequenceRead {
                        source: StructuralArgument {
                            place,
                            access: StructuralAccess::SharedBorrow,
                            path: Vec::new().into(),
                        },
                        indices: Vec::new().into(),
                        index: index_val,
                        length: length_val,
                        obligation,
                        accepted_fact: accepted_fact.identity,
                    },
                    work: Vec::new().into(),
                    effect: EffectLink {
                        input: 0,
                        output: 1,
                    },
                    ownership: Vec::new().into(),
                };

                with_builder(target, |builder, _| {
                    let pointer_register = builder
                        .register(
                            ValueId::new(10).unwrap(),
                            ValueDefinitionSite::FunctionParameter(0),
                            u64_ty,
                        )
                        .unwrap();
                    let index_register = builder
                        .register(index_val, ValueDefinitionSite::FunctionParameter(1), u64_ty)
                        .unwrap();
                    builder.definitions.push((
                        index_val,
                        index_register,
                        ValueDefinitionSite::FunctionParameter(1),
                        u64_ty,
                    ));
                    builder.transport.pointers.push((place, pointer_register));

                    byte_observation(
                        &source,
                        builder,
                        &EmissionRow::fixture(&row),
                        &immediate_constants,
                    )
                    .unwrap();

                    let read_accesses: Vec<_> = builder
                        .transport
                        .memory
                        .iter()
                        .filter(|access| {
                            matches!(
                                access.role,
                                SelectedMemoryAccessRole::ReadByteSequence { .. }
                                    | SelectedMemoryAccessRole::ReadByteSpan { .. }
                            )
                        })
                        .collect();
                    assert!(
                        !read_accesses.is_empty(),
                        "{target:?} u{bits}: expected ReadByteSequence memory access"
                    );
                    for access in &read_accesses {
                        let inst = &builder.instructions[access.instruction.0 as usize];
                        assert_eq!(
                            inst.kind, expected_load,
                            "{target:?} u{bits}: ReadByteSequence must attach to {expected_load:?}, got {:?}",
                            inst.kind
                        );
                    }
                    for access in &builder.transport.memory {
                        let inst = &builder.instructions[access.instruction.0 as usize];
                        assert_ne!(
                            inst.kind,
                            SelectedInstructionKind::ByteViewAddress,
                            "{target:?} u{bits}: ByteViewAddress must never own a memory access record"
                        );
                    }
                });
            }
        }
    }
}
