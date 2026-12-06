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
    let pointer = super::super::record::initialize_storage(row, builder, established.place, shape)?;
    builder
        .transport
        .pointers
        .push((established.place, pointer));
    Ok(())
}
