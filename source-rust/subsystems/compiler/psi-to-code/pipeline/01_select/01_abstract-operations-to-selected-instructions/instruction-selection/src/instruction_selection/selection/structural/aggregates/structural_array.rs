// Structural array (`EstablishStructuralArray`) lowering: resolves pooled byte literals or
// allocates local storage, skips zero-fill on fully covered elements, writes any live-length header, and copies elements.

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
            .byte_literal_image_address
            .ok_or_else(SelectedInstructionError::custody)?;
        let address_prov = super::super::provenance_for(builder, row);
        builder.emit(
            selected_instructions::SelectedInstructionKind::ImageAddress {
                reference: selected_instructions::SelectedImageAddressReference::ByteLiteral {
                    operation: row.operation,
                    place: result.place,
                },
            },
            key,
            &[pointer],
            address_prov,
        )?;
        builder.transport.pointers.push((result.place, pointer));
        return Ok(());
    }
    // Coalesce adjacent covered element ranges in a small stack buffer first so typical
    // fixed-size arrays avoid a heap allocation for the coverage list.
    let mut inline_covered = [(0u32, 0u32); 8];
    let mut inline_len = 0usize;
    let mut overflow_covered: Vec<(u32, u32)> = Vec::new();
    let mut push_covered = |start: u32, end: u32| {
        if overflow_covered.is_empty() {
            if inline_len > 0 && inline_covered[inline_len - 1].1 == start {
                inline_covered[inline_len - 1].1 = end;
            } else if inline_len < inline_covered.len() {
                inline_covered[inline_len] = (start, end);
                inline_len += 1;
            } else {
                overflow_covered.reserve(elements.len() + 1);
                overflow_covered.extend_from_slice(&inline_covered);
                overflow_covered.push((start, end));
            }
        } else if let Some(last) = overflow_covered.last_mut()
            && last.1 == start
        {
            last.1 = end;
        } else {
            overflow_covered.push((start, end));
        }
    };
    if input.live_length.is_some() && shape.byte_size >= 8 {
        push_covered(0, 8);
    }
    for (argument, &offset) in elements.iter().zip(input.offsets.iter()) {
        if record::structural_operand_writes_whole_shape(builder, argument, input.element_shape)
            && let Some(end) = offset.checked_add(input.element_shape.byte_size)
            && end <= shape.byte_size
        {
            push_covered(offset, end);
        }
    }
    drop(push_covered);
    let covered: &[(u32, u32)] = if overflow_covered.is_empty() {
        &inline_covered[..inline_len]
    } else {
        &overflow_covered
    };
    let pointer =
        record::initialize_storage_with_covered(row, builder, result.place, *shape, covered)?;
    if let Some(length) = input.live_length {
        let value = super::super::transport_register(builder, result.place, 0)?;
        let len_prov = super::super::provenance_for(builder, row);
        builder.emit_materialize_i64(
            semantic_vocabulary::IntegerValue::Unsigned(u128::from(length)),
            value,
            len_prov,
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
