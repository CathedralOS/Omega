// Establishes aggregate local storage slots, honoring deferred allocation and skipping zero-fill when overwritten before read.

use super::super::Builder;
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;

pub(crate) fn establish(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (established, shape) =
        crate::instruction_selection::selection::structural_local_input::storage(source, row)
            .map_err(SelectedInstructionError::custody_because)?;
    // Deferred establishes are folded into a later initializing store; carry their
    // provenance and work forward so nothing is dropped.
    if builder
        .transport
        .place_aliasing
        .is_deferred_establish(row.operation, established.place)
    {
        builder
            .pending_provenance
            .extend_operations([row.operation]);
        builder
            .pending_provenance
            .extend_work(row.work.iter().cloned());
        return Ok(());
    }
    // Marking the full byte range as already covered skips zero-initialization when
    // place_aliasing proves every byte is overwritten before any read.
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
