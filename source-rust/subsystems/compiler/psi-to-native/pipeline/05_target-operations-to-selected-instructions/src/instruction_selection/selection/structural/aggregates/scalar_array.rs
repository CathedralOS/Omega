use super::super::{Builder, LegalizedScalarInstruction, local_storage};
use crate::instruction_selection::SelectedInstructionError;

pub(crate) fn establish(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (established, storage, elements) =
        crate::instruction_selection::selection::scalar_array_input::storage(source, row)
            .ok_or_else(|| SelectedInstructionError::custody())?;
    let shape = storage.shape();
    let slot = builder.transport.push_structural_local_slot(
        row.operation,
        established.place,
        shape.byte_size.max(1),
        shape.alignment,
    );
    let pointer = local_storage::address(builder, row, slot, 0, shape.byte_size.max(1), true)?;
    for (ordinal, &element) in elements.iter().enumerate() {
        if let Some((src_slot, integer)) = builder.resolve_wide(element) {
            if semantic_vocabulary::ClosedScalarType::Integer(integer) != storage.element() {
                return Err(SelectedInstructionError::custody());
            }
            let offset = storage
                .element_byte_offset(ordinal)
                .ok_or_else(SelectedInstructionError::custody)?;
            crate::instruction_selection::selection::construction::scalar_graph::wide_integer::storage::store_wide_to_memory(
                builder, row, src_slot, integer, pointer, offset,
            )?;
            continue;
        }
        let (offset, width) = storage
            .element_offset(ordinal)
            .ok_or_else(SelectedInstructionError::custody)?;
        let (_, value, _, actual) = builder
            .resolve(element)
            .ok_or_else(|| SelectedInstructionError::custody())?;
        if actual != storage.element() {
            return Err(SelectedInstructionError::custody());
        }
        super::super::store_scalar_to_place(
            builder,
            row,
            established.place,
            pointer,
            offset,
            width,
            element,
            value,
        )?;
    }
    builder
        .transport
        .pointers
        .push((established.place, pointer));
    Ok(())
}
