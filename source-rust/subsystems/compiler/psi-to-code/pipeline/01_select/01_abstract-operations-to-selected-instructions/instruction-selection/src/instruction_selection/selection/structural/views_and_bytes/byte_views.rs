// Lowers byte-sequence writes, indexed 1/4/8-byte reads, length queries, byte-predicate scans, and equality comparisons.

use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::selection::construction::scalar_graph::structural::provenance;
use crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register;
use crate::instruction_selection::selection::construction::scalar_graph::structural::{
    Builder, IntegerSign, IntegerType, LegalizedScalarInstruction, LegalizedScalarInstructionKind,
    PlaceId, ScalarType, SelectedInstructionKind, SelectedMemoryAccessRole, ValueId,
    VirtualRegisterId, memory, obligation_provenance,
};
use crate::instruction_selection::selection::construction::scalar_graph::structural::{
    byte_concatenation, byte_field_store,
};
use terminal_psi::control_flow::ByteSequenceOperand;

pub(crate) fn write(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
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
    } = row.kind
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
        semantic_vocabulary::ClosedScalarType::BooleanBits(_)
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
        operation_provenance(row, vec![index, value, length]),
    )
}

pub(crate) fn byte_observation(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    immediate_constants: &crate::instruction_selection::selection::construction::scalar_graph::arithmetic::integer_arithmetic::ImmediateConstants<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match &row.kind {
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
    row: &LegalizedScalarInstruction,
    immediate_constants: &crate::instruction_selection::selection::construction::scalar_graph::arithmetic::integer_arithmetic::ImmediateConstants<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::ByteSequenceRead {
        ref source,
        ref indices,
        index,
        length,
        obligation,
        accepted_fact,
    } = row.kind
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
        semantic_vocabulary::ClosedScalarType::BooleanBits(_)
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
        )?;
    } else {
        memory(
            builder,
            row,
            source.place,
            0,
            u32::from(byte_width),
            read_role,
        )?;
    }
    let read_provenance = if let Some((folded_constant, root_length)) = zero_offset_folded {
        crate::instruction_selection::selection::construction::scalar_graph::arithmetic::integer_arithmetic::merged_operation_provenance(
            folded_constant,
            row,
            vec![index, length, root_length, definition.value],
            vec![obligation],
        )
    } else {
        operation_provenance(row, vec![index, length, definition.value])
    };
    match byte_width {
        1 => {
            builder.emit(
                SelectedInstructionKind::Load8Indexed,
                builder
                    .constraints
                    .keys
                    .load8_indexed
                    .ok_or_else(|| invalid())?,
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
            builder.emit(
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                builder.constraints.keys.load32.ok_or_else(|| invalid())?,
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
            builder.emit(
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                builder.constraints.keys.load64.ok_or_else(|| invalid())?,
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
    row: &LegalizedScalarInstruction,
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
    row: &LegalizedScalarInstruction,
    place: PlaceId,
    view: crate::instruction_selection::selection::byte_view_homes::ByteViewHomes,
    index_register: Option<VirtualRegisterId>,
    folded_index: Option<
        &crate::instruction_selection::selection::construction::scalar_graph::arithmetic::integer_arithmetic::FoldedByteSubsliceIndex<'a>,
    >,
) -> Result<
    (
        VirtualRegisterId,
        Option<(Option<&'a LegalizedScalarInstruction>, ValueId)>,
    ),
    SelectedInstructionError,
> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let (index, length, obligation, accepted_fact) = match row.kind {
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
        builder.emit(
            SelectedInstructionKind::ExactAddI64Immediate {
                immediate: semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                    folded.immediate,
                )),
                obligation,
                accepted_fact,
            },
            builder.constraints.keys.add_i64_immediate,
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
    builder.emit(
        SelectedInstructionKind::ExactAddI64 {
            obligation,
            accepted_fact,
        },
        builder.constraints.keys.add_i64,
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
            path: Vec::new(),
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
    row: &LegalizedScalarInstruction,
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
    row: &LegalizedScalarInstruction,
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
        builder.pending_provenance.operations.push(row.operation);
        builder.pending_provenance.values.push(result.value);
        builder
            .pending_provenance
            .work
            .extend(row.work.iter().copied());
        return Ok(view.byte_length);
    }
    let output = builder.register(result.value, result.definition_site, result.scalar_type)?;
    builder.emit_copy_i64(
        view.byte_length,
        output,
        operation_provenance(row, vec![result.value]),
    )?;
    Ok(output)
}

pub(crate) fn byte_predicate(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::ByteSequencePredicate { operand, predicate } = &row.kind
    else {
        return Err(invalid());
    };
    let result = row.result.ok_or_else(|| invalid())?;
    let integer =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| invalid())?);
    let (_, count, _, count_type) = builder.resolve(operand.length()).ok_or_else(|| invalid())?;
    if result.scalar_type != semantic_vocabulary::ClosedScalarType::Boolean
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
            .keys
            .scan_byte_sequence
            .ok_or_else(|| invalid())?,
        &[base, count, cursor, byte, output],
        operation_provenance(row, vec![operand.length(), result.value]),
    )?;
    Ok(output)
}

pub(crate) fn byte_equal(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::ByteSequenceEqual { left, right } = &row.kind else {
        return Err(invalid());
    };
    let result = row.result.ok_or_else(|| invalid())?;
    let integer =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| invalid())?);
    let (_, left_count, _, left_count_type) =
        builder.resolve(left.length()).ok_or_else(|| invalid())?;
    let (_, right_count, _, right_count_type) =
        builder.resolve(right.length()).ok_or_else(|| invalid())?;
    if result.scalar_type != semantic_vocabulary::ClosedScalarType::Boolean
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
            .keys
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
        operation_provenance(row, vec![left.length(), right.length(), result.value]),
    )?;
    Ok(output)
}

fn measured_span_reads(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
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
