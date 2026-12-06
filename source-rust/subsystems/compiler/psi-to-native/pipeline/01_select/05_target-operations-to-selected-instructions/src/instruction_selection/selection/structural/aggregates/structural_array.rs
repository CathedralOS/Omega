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
    let pointer = record::initialize_storage(row, builder, result.place, *shape)?;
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
