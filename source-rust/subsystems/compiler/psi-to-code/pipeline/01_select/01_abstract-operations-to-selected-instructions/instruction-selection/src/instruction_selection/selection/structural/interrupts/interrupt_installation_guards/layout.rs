// Derives `InstalledInterruptOperandLayout` (table/GDT sizes, stack/arrival strides, and frame tags)
// from the six structural operand types of `InstallStaticInterrupt`.

use super::*;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::StructuralTypeShape;
pub(crate) type Layout =
    legalized_operations::installed_interrupt_geometry::InstalledInterruptOperandLayout;
fn argument_type(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    argument: &terminal_psi::StructuralArgument,
) -> Result<StructuralTypeId, SelectedInstructionError> {
    source
        .structural
        .as_ref()
        .ok_or_else(|| failure("installation has no structural declarations"))?;
    let declarations = source.geometry();
    let root =
        crate::instruction_selection::selection::reference_input::root_type(source, argument.place)
            .ok_or_else(|| failure("installation argument has no root type"))?;
    let selected = geometry::reference_formation_geometry(root, &argument.path, declarations)
        .and_then(|shape| shape.selected.as_structural())
        .ok_or_else(|| failure("installation argument lost its referent type"))?;
    Ok(
        match declarations
            .declaration(selected)
            .ok()
            .map(|row| &row.shape)
        {
            Some(StructuralTypeShape::Reference { referent, .. }) => *referent,
            _ => selected,
        },
    )
}

pub(crate) fn prepare(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    arguments: &[terminal_psi::StructuralArgument],
) -> Result<Layout, SelectedInstructionError> {
    if !matches!(arguments.len(), 6 | 7) {
        return Err(failure("installation argument roster changed"));
    }
    source
        .structural
        .as_ref()
        .ok_or_else(|| failure("installation has no structural declarations"))?;
    let declarations = source.geometry();
    let types = [
        argument_type(source, &arguments[0])?,
        argument_type(source, &arguments[1])?,
        argument_type(source, &arguments[2])?,
        argument_type(source, &arguments[3])?,
        argument_type(source, &arguments[4])?,
        argument_type(source, &arguments[5])?,
    ];
    Layout::derive(declarations, types).map_err(failure)
}
