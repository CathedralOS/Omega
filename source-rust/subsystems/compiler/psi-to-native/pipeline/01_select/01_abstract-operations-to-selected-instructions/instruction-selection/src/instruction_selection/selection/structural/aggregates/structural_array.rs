use super::super::Builder;
use super::super::record;
use super::super::{LegalizedScalarInstruction, LegalizedScalarInstructionKind};
use crate::instruction_selection::SelectedInstructionError;

pub(crate) fn establish(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let input =
        crate::instruction_selection::selection::structural_array_input::elements(source, row)
            .ok_or_else(super::super::invalid)?;
    let LegalizedScalarInstructionKind::EstablishStructuralArray {
        result,
        elements,
        shape,
    } = &row.kind
    else {
        return Err(super::super::invalid());
    };
    if let Some(literal) = builder
        .publication
        .and_then(|publication| publication.byte_literal(row.operation))
    {
        let byte_size =
            usize::try_from(shape.byte_size).map_err(|_| SelectedInstructionError::custody())?;
        if literal.place != result.place
            || literal.bytes.len() != byte_size
            || usize::from(literal.alignment) < usize::from(shape.alignment)
        {
            return Err(SelectedInstructionError::custody());
        }
        let pointer = super::super::transport_register(builder, result.place, 0)?;
        let key = builder
            .constraints
            .keys
            .byte_literal_image_address
            .ok_or_else(SelectedInstructionError::custody)?;
        builder.emit(
            selected_instructions::SelectedInstructionKind::ImageAddress {
                reference: selected_instructions::SelectedImageAddressReference::ByteLiteral {
                    operation: row.operation,
                    place: result.place,
                },
            },
            key,
            &[pointer],
            super::super::provenance(row),
        )?;
        builder.transport.pointers.push((result.place, pointer));
        return Ok(());
    }
    let mut covered = Vec::with_capacity(elements.len() + usize::from(input.live_length.is_some()));
    if input.live_length.is_some() && shape.byte_size >= 8 {
        covered.push((0, 8));
    }
    for (argument, &offset) in elements.iter().zip(input.offsets.iter()) {
        if record::structural_operand_writes_whole_shape(builder, argument, input.element_shape)
            && let Some(end) = offset.checked_add(input.element_shape.byte_size)
            && end <= shape.byte_size
        {
            covered.push((offset, end));
        }
    }
    let pointer =
        record::initialize_storage_with_covered(row, builder, result.place, *shape, &covered)?;
    if let Some(length) = input.live_length {
        let value = super::super::transport_register(builder, result.place, 0)?;
        builder.emit_materialize_i64(
            semantic_vocabulary::IntegerValue::Unsigned(u128::from(length)),
            value,
            super::super::provenance(row),
        )?;
        record::store(
            builder,
            row,
            result.place,
            pointer,
            0,
            8,
            value,
            Vec::new(),
            Vec::new(),
        )?;
    }
    for (argument, offset) in elements.iter().zip(input.offsets) {
        record::write_structural_operand(
            source,
            row,
            builder,
            result.place,
            pointer,
            argument,
            offset,
            input.element_shape,
        )?;
    }
    builder.transport.pointers.push((result.place, pointer));
    Ok(())
}
