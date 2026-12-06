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
    let pointer = initialize_storage(row, builder, result.place, *shape)?;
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
    if shape.byte_size > super::super::zero_fill::INLINE_HOME_MAX_BYTES {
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
    let mut offset = 0u32;
    while offset < shape.byte_size {
        let width = chunk(shape.byte_size - offset, offset, offset);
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
        offset += u32::from(width);
    }
    Ok(pointer)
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
