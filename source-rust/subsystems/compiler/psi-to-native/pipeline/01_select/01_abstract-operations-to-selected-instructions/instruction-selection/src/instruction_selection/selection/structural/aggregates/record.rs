use super::super::encoded_scalar::{backing_address, constant_codec};
use super::super::{
    Builder, LegalizedScalarInstruction, LegalizedScalarInstructionKind, PlaceId,
    SelectedInstructionProvenance, SelectedMemoryAccessRole, VirtualRegisterId, memory,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::local_storage;
use crate::instruction_selection::selection::construction::scalar_graph::structural::provenance;
use crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register;
use crate::instruction_selection::selection::construction::scalar_graph::{IntegerValue, ValueId};
use crate::instruction_selection::structural_inputs::structural_reference_input::{
    scalar_field_codec, scalar_field_fragments,
};
pub(crate) fn establish(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let fields = crate::instruction_selection::selection::record_input::fields(source, row)
        .ok_or_else(|| invalid())?;
    let LegalizedScalarInstructionKind::EstablishRecord {
        result,
        fields: initializers,
        shape,
        ..
    } = &row.kind
    else {
        return Err(invalid());
    };
    // A single-field zero-offset wrapper record whose field covers the entire
    // record with compatible alignment reuses its immutable source pointer
    // directly instead of allocating a new stack slot and copying the bytes.
    if shape.byte_size > 0
        && result.claims.is_empty()
        && result.qualification_establishments.is_empty()
        && matches!(
            result.multiplicity,
            terminal_psi::StructuralMultiplicity::Unrestricted
                | terminal_psi::StructuralMultiplicity::Affine
        )
        && !super::place_aliasing::is_view_descriptor(source, result.structural_type)
        && builder
            .transport
            .place_aliasing
            .is_immutable_result(result.place)
        && let [(offset, field_shape, _)] = fields.as_slice()
        && *offset == 0
        && field_shape.byte_size == shape.byte_size
        && field_shape.alignment >= shape.alignment
        && let [initializer] = initializers.as_slice()
        && let terminal_psi::RecordFieldValue::Structural(arg) = &initializer.value
        && arg.access == terminal_psi::StructuralAccess::Owned
        && arg.path.is_empty()
        && source.structural.is_some()
        && builder
            .transport
            .place_aliasing
            .is_immutable_source(arg.place)
        && crate::instruction_selection::selection::reference_input::root_type(source, arg.place)
            .is_some_and(|root| {
                !super::place_aliasing::is_view_descriptor(source, root)
                    && source.geometry().shape(root).ok().is_some_and(|src_shape| {
                        src_shape.byte_size >= shape.byte_size
                            && src_shape.alignment >= shape.alignment
                    })
                    && crate::instruction_selection::structural_inputs::structural_reference_input::reference_formation_geometry_at(
                        root,
                        crate::instruction_selection::selection::arrival_parameter_input::parameter(
                            source, arg.place,
                        ),
                        &arg.path,
                        source.geometry(),
                    )
                    .is_some_and(|geometry| {
                        geometry.readable
                            && geometry.byte_offset == 0
                            && geometry.pointer_slots.is_empty()
                            && geometry.elements.is_empty()
                    })
            })
    {
        let mut pointers = builder
            .transport
            .pointers
            .iter()
            .filter(|(place, _)| *place == arg.place);
        if let Some((_, pointer)) = pointers.next()
            && pointers.next().is_none()
        {
            let pointer = *pointer;
            builder.pending_provenance.operations.push(row.operation);
            builder
                .pending_provenance
                .work
                .extend(row.work.iter().cloned());
            builder.transport.pointers.push((result.place, pointer));
            return Ok(());
        }
    }
    let covered = covered_field_ranges(
        source,
        builder,
        result.structural_type,
        initializers,
        &fields,
        shape.byte_size,
    );
    let pointer = initialize_storage_with_covered(row, builder, result.place, *shape, &covered)?;
    if shape.byte_size == 0 {
        builder.transport.pointers.push((result.place, pointer));
        return Ok(());
    }
    write_fields(
        source,
        row,
        builder,
        result.place,
        result.structural_type,
        pointer,
        initializers,
        &fields,
    )?;
    builder.transport.pointers.push((result.place, pointer));
    Ok(())
}
pub(crate) fn initialize_storage(
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
    destination: PlaceId,
    shape: calling_conventions::ValueShape,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    initialize_storage_with_covered(row, builder, destination, shape, &[])
}

/// Allocate a structural local home and zero-initialize every naturally-aligned
/// chunk that is not fully overwritten by the caller's immediately following
/// field/element stores. Covered intervals are half-open `[start, end)` byte
/// ranges within `[0, shape.byte_size)`.
pub(crate) fn initialize_storage_with_covered(
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
    destination: PlaceId,
    shape: calling_conventions::ValueShape,
    covered_ranges: &[(u32, u32)],
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let slot = builder.transport.push_structural_local_slot(
        row.operation,
        destination,
        shape.byte_size.max(1),
        shape.alignment,
    );
    let pointer = local_storage::address(builder, row, slot, 0, shape.byte_size.max(1), true)?;
    if shape.byte_size == 0 {
        return Ok(pointer);
    }
    let merged = merge_covered_ranges(covered_ranges, shape.byte_size);
    if is_fully_covered(&merged, 0, shape.byte_size) {
        return Ok(pointer);
    }
    let chunks = uncovered_zero_chunks(shape.byte_size, &merged);
    if chunks.is_empty() {
        return Ok(pointer);
    }
    let inline_store_budget = (super::super::zero_fill::INLINE_HOME_MAX_BYTES / 8) as usize;
    if shape.byte_size > super::super::zero_fill::INLINE_HOME_MAX_BYTES
        && chunks.len() > inline_store_budget
    {
        super::super::zero_fill::whole_home(
            builder,
            row,
            destination,
            pointer,
            shape.byte_size,
            SelectedMemoryAccessRole::WritePlace,
        )?;
        return Ok(pointer);
    }
    let zero = transport_register(builder, destination, 0)?;
    builder.emit_materialize_i64(IntegerValue::Unsigned(0), zero, provenance(row))?;
    for (offset, width) in chunks {
        store(
            builder,
            row,
            destination,
            pointer,
            offset,
            width,
            zero,
            Vec::new(),
            Vec::new(),
        )?;
    }
    Ok(pointer)
}

pub(crate) fn structural_operand_writes_whole_shape(
    builder: &Builder<'_>,
    argument: &terminal_psi::StructuralArgument,
    field_shape: calling_conventions::ValueShape,
) -> bool {
    field_shape.byte_size > 0
        && builder
            .transport
            .pointers
            .iter()
            .any(|(place, _)| *place == argument.place)
}

pub(crate) fn covered_field_ranges(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &Builder<'_>,
    parent: semantic_vocabulary::StructuralTypeId,
    initializers: &[terminal_psi::RecordFieldInitializer],
    fields: &[(
        u32,
        calling_conventions::ValueShape,
        Option<semantic_vocabulary::ScalarType>,
    )],
    total_bytes: u32,
) -> Vec<(u32, u32)> {
    if initializers.len() != fields.len() || total_bytes == 0 {
        return Vec::new();
    }
    let declarations = source.structural.as_ref().map(|_| source.geometry());
    let mut covered = Vec::with_capacity(initializers.len());
    for (initializer, &(offset, field_shape, _)) in initializers.iter().zip(fields.iter()) {
        if field_shape.byte_size == 0 {
            continue;
        }
        let Some(end) = offset.checked_add(field_shape.byte_size) else {
            continue;
        };
        if end > total_bytes {
            continue;
        }
        match &initializer.value {
            terminal_psi::RecordFieldValue::Uninitialized => {}
            terminal_psi::RecordFieldValue::Scalar { .. }
            | terminal_psi::RecordFieldValue::PendingScalar { .. } => {
                // Only mark whole-field coverage when the scalar field is not
                // split into disjoint sub-fragments.
                let fragmented = declarations.is_none_or(|declarations| {
                    scalar_field_fragments(parent, &[], initializer.field, declarations).is_some()
                });
                if !fragmented {
                    covered.push((offset, end));
                }
            }
            terminal_psi::RecordFieldValue::Structural(argument) => {
                if structural_operand_writes_whole_shape(builder, argument, field_shape) {
                    covered.push((offset, end));
                }
            }
        }
    }
    covered
}

fn merge_covered_ranges(ranges: &[(u32, u32)], byte_size: u32) -> Vec<(u32, u32)> {
    let mut filtered: Vec<(u32, u32)> = ranges
        .iter()
        .copied()
        .filter_map(|(start, end)| {
            let clamped_end = end.min(byte_size);
            (start < clamped_end).then_some((start, clamped_end))
        })
        .collect();
    if filtered.is_empty() {
        return filtered;
    }
    filtered.sort_unstable();
    let mut merged: Vec<(u32, u32)> = Vec::with_capacity(filtered.len());
    for (start, end) in filtered {
        if let Some(last) = merged.last_mut()
            && start <= last.1
        {
            last.1 = last.1.max(end);
        } else {
            merged.push((start, end));
        }
    }
    merged
}

fn is_fully_covered(merged: &[(u32, u32)], start: u32, end: u32) -> bool {
    merged.iter().any(|&(s, e)| s <= start && end <= e)
}

fn uncovered_zero_chunks(byte_size: u32, merged: &[(u32, u32)]) -> Vec<(u32, u8)> {
    let mut chunks = Vec::new();
    let mut offset = 0u32;
    while offset < byte_size {
        let width = chunk(byte_size - offset, offset, offset);
        let end = offset + u32::from(width);
        if !is_fully_covered(merged, offset, end) {
            chunks.push((offset, width));
        }
        offset = end;
    }
    chunks
}
#[allow(clippy::too_many_arguments)]
pub(crate) fn write_fields(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
    destination: PlaceId,
    parent: semantic_vocabulary::StructuralTypeId,
    pointer: VirtualRegisterId,
    initializers: &[terminal_psi::RecordFieldInitializer],
    fields: &[(
        u32,
        calling_conventions::ValueShape,
        Option<semantic_vocabulary::ScalarType>,
    )],
) -> Result<(), SelectedInstructionError> {
    if initializers.len() != fields.len() {
        return Err(invalid());
    }
    for (initializer, (offset, field_shape, expected_scalar)) in
        initializers.iter().zip(fields.iter().copied())
    {
        match &initializer.value {
            terminal_psi::RecordFieldValue::Uninitialized => continue,
            terminal_psi::RecordFieldValue::Scalar { value, .. }
            | terminal_psi::RecordFieldValue::PendingScalar { value } => {
                let range_obligation = initializer.value.range_obligation();
                if let Some((src_slot, integer)) = builder.resolve_wide(*value) {
                    if Some(semantic_vocabulary::ClosedScalarType::Integer(integer).as_checking())
                        != expected_scalar
                    {
                        return Err(invalid());
                    }
                    crate::instruction_selection::selection::construction::scalar_graph::wide_integer::storage::store_wide_to_memory(
                        builder, row, src_slot, integer, pointer, offset,
                    )?;
                    continue;
                }
                let (_, register, _, scalar) = builder.resolve(*value).ok_or_else(|| invalid())?;
                let matches_expected = Some(scalar.as_checking()) == expected_scalar
                    || matches!(
                        (scalar.as_checking(), expected_scalar),
                        (
                            semantic_vocabulary::ScalarType::Callable(_),
                            Some(semantic_vocabulary::ScalarType::Callable(_))
                        )
                    );
                if !matches_expected {
                    return Err(invalid());
                }
                source.structural.as_ref().ok_or_else(invalid)?;
                let declarations = source.geometry();
                if let Some(fragments) =
                    scalar_field_fragments(parent, &[], initializer.field, declarations)
                {
                    super::super::fragmented_scalar::write(
                        builder,
                        row,
                        destination,
                        pointer,
                        offset,
                        fragments,
                        &[],
                        *value,
                    )?;
                    continue;
                }
                let codec = scalar_field_codec(parent, &[], initializer.field, declarations);
                if let Some(codec) = codec {
                    let canonical =
                        runtime_abi::ScalarStorageCodec::from_scalar(scalar.as_checking())
                            .ok_or_else(invalid)?;
                    if u32::from(codec.byte_size()) != field_shape.byte_size {
                        return Err(invalid());
                    }
                    if codec != canonical || matches!(codec.byte_size(), 3 | 5 | 6 | 7) {
                        let address = backing_address(builder, row, destination, pointer, offset)?;
                        let codec = constant_codec(builder, row, destination, codec)?;
                        super::super::encoded_scalar::write(
                            builder,
                            row,
                            destination,
                            address,
                            codec,
                            operation_operands::values::AbstractResult {
                                value: *value,
                                scalar_type: scalar.as_checking(),
                            },
                        )?;
                        continue;
                    }
                }
                if codec.is_none()
                    && calling_conventions::terminal_layout::register_storage_shape(scalar)
                        != Some(field_shape)
                {
                    return Err(invalid());
                }
                let width = u8::try_from(field_shape.byte_size).map_err(|_| invalid())?;
                store(
                    builder,
                    row,
                    destination,
                    pointer,
                    offset,
                    width,
                    register,
                    vec![*value],
                    range_obligation.iter().copied().collect(),
                )?;
            }
            terminal_psi::RecordFieldValue::Structural(argument) => {
                write_structural_operand(
                    source,
                    row,
                    builder,
                    destination,
                    pointer,
                    argument,
                    offset,
                    field_shape,
                )?;
            }
        }
    }
    Ok(())
}

pub(crate) fn chunk(remaining: u32, source_offset: u32, destination_offset: u32) -> u8 {
    [8u8, 4, 2, 1]
        .into_iter()
        .find(|width| {
            let width = u32::from(*width);
            width <= remaining
                && source_offset.is_multiple_of(width)
                && destination_offset.is_multiple_of(width)
        })
        .unwrap_or(1)
}
#[allow(clippy::too_many_arguments)]
pub(crate) fn store(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    place: PlaceId,
    pointer: VirtualRegisterId,
    offset: u32,
    width: u8,
    value: VirtualRegisterId,
    values: Vec<ValueId>,
    obligations: Vec<semantic_vocabulary::ObligationId>,
) -> Result<(), SelectedInstructionError> {
    let (pointer, displacement) =
        super::super::memory_pointer(builder, row, place, pointer, offset, u32::from(width))?;
    memory(
        builder,
        row,
        place,
        offset,
        u32::from(width),
        SelectedMemoryAccessRole::WritePlace,
    )?;
    builder.emit_store(
        displacement,
        width,
        pointer,
        value,
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                values,
                obligations,
                ..provenance(row).into_data()
            },
        ),
    )?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn write_structural_operand(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
    destination: PlaceId,
    pointer: VirtualRegisterId,
    argument: &terminal_psi::StructuralArgument,
    offset: u32,
    field_shape: calling_conventions::ValueShape,
) -> Result<(), SelectedInstructionError> {
    super::super::leaf_copy::copy_operand(
        source,
        row,
        builder,
        argument,
        &[],
        super::super::leaf_copy::CopyEnd {
            place: destination,
            pointer,
            byte_offset: offset,
            elements: &[],
        },
        field_shape,
    )
}

#[cfg(test)]
mod zero_init_tests {
    use super::{is_fully_covered, merge_covered_ranges, uncovered_zero_chunks};

    #[test]
    fn dense_record_emits_no_zero_chunks() {
        let merged = merge_covered_ranges(&[(0, 8), (8, 16), (16, 24), (24, 32), (32, 40)], 40);
        assert!(is_fully_covered(&merged, 0, 40));
        assert!(uncovered_zero_chunks(40, &merged).is_empty());
    }

    #[test]
    fn padded_record_zeroes_only_chunks_containing_padding() {
        // u32 at 0..4, 4 bytes padding at 4..8, u64 at 8..16, u64 at 16..24.
        let merged = merge_covered_ranges(&[(0, 4), (8, 16), (16, 24)], 24);
        assert!(!is_fully_covered(&merged, 0, 24));
        // Only the 0..8 word has padding; 8..16 and 16..24 are skipped.
        assert_eq!(uncovered_zero_chunks(24, &merged), vec![(0, 8)]);
    }

    #[test]
    fn sum_with_one_byte_tag_and_payload_skips_covered_payload_words() {
        // 1-byte tag at 0..1, padding 1..8, 16-byte payload at 8..24.
        let merged = merge_covered_ranges(&[(0, 1), (8, 16), (16, 24)], 24);
        assert_eq!(uncovered_zero_chunks(24, &merged), vec![(0, 8)]);
    }

    #[test]
    fn uninitialized_tail_preserves_zero_stores() {
        // 8-byte first field covered, second 8-byte field uninitialized, plus 4-byte tail.
        let merged = merge_covered_ranges(&[(0, 8)], 20);
        assert_eq!(uncovered_zero_chunks(20, &merged), vec![(8, 8), (16, 4)]);
    }
}
