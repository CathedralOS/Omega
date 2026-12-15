use super::super::{Builder, LegalizedScalarInstruction};
use crate::instruction_selection::SelectedInstructionError;

pub(crate) fn establish(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (established, shape) =
        crate::instruction_selection::selection::structural_local_input::storage(source, row)
            .map_err(SelectedInstructionError::custody_because)?;
    if builder
        .transport
        .place_aliasing
        .is_deferred_establish(row.operation, established.place)
    {
        builder.pending_provenance.operations.push(row.operation);
        builder
            .pending_provenance
            .work
            .extend(row.work.iter().cloned());
        return Ok(());
    }
    let pointer = if builder
        .transport
        .place_aliasing
        .is_overwritten_before_read(row.operation, established.place)
    {
        super::super::record::initialize_storage_with_covered(
            row,
            builder,
            established.place,
            shape,
            &[(0, shape.byte_size)],
        )?
    } else {
        super::super::record::initialize_storage(row, builder, established.place, shape)?
    };
    builder
        .transport
        .pointers
        .push((established.place, pointer));
    Ok(())
}
