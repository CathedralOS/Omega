// Validates an `AtomicAccess` row's custody, logical scalar type, and natural-alignment geometry, returning its `AtomicForm`, cell geometry, and closed logical type.

use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use crate::instruction_selection::structural_inputs::structural_reference_input::{
    PrimitiveAccessGeometry, atomic_cell_geometry, runtime_indices_match,
};
use legalized_operations::LegalizedScalarInstructionKind;
use selected_instructions::AtomicForm;
use semantic_vocabulary::{ClosedScalarType, ScalarType};
use terminal_psi::StructuralAccess;

/// The access form, the cell's geometry and its closed logical type.
pub(crate) fn form(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
) -> Option<(AtomicForm, PrimitiveAccessGeometry, ClosedScalarType)> {
    let LegalizedScalarInstructionKind::AtomicAccess {
        location,
        indices,
        scalar_type,
        field_byte_offset,
        event,
        outcome,
    } = row.payload()
    else {
        return None;
    };
    let form = AtomicForm::from_access(scalar_type.as_checking(), *event)?;
    let signature = source.structural.as_ref()?;
    let root = crate::instruction_selection::selection::reference_input::root_type(
        source,
        location.place,
    )?;
    let root_access = if let Some(parameter) =
        crate::instruction_selection::selection::arrival_parameter_input::parameter(
            source,
            location.place,
        ) {
        parameter.access
    } else {
        crate::instruction_selection::selection::aggregate_result_input::home(
            source,
            location.place,
        )?;
        StructuralAccess::Owned
    };
    if root_access != location.access
        || event.observes_resident() && root_access == StructuralAccess::WriteOnlyBorrow
        || row.result.is_some()
            != (event.observes_resident() && event.single_attempt_custody().is_none())
    {
        return None;
    }
    match (event.single_attempt_custody(), outcome) {
        (None, None) => {}
        (Some(custody), Some((result, layout)))
            if terminal_psi::types::atomic_once_result_is_plain(result, custody)
                && signature
                    .structural_type(result.structural_type)
                    .and_then(|row| {
                        target_vocabulary::conventional_atomic_once_layout_closed(
                            row,
                            *scalar_type,
                            custody,
                        )
                    })
                    .as_ref()
                    == Some(layout) => {}
        _ => return None,
    }
    let cell = terminal_semantics::atomic_cell_type(source.declarations(), root, &location.path)?;
    let logical_type = cell.scalar_type();
    // Preparation closed the cell's storage integer. A Boolean cell keeps
    // its own type; every other atomic cell's logical type is that same
    // integer, so the declaration must name it.
    let closed_logical =
        if logical_type == ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE) {
            ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
        } else {
            ClosedScalarType::Integer(*scalar_type)
        };
    if closed_logical.as_checking() != logical_type
        || target_vocabulary::atomic_storage_integer_type_closed(*event, closed_logical)?
            != *scalar_type
        || row
            .result
            .is_some_and(|result| result.scalar_type != closed_logical)
    {
        return None;
    }
    // Both the static base offset and every runtime array stride must be
    // multiples of the atomic width so indexed cells stay naturally aligned.
    let geometry = atomic_cell_geometry(root, &location.path, logical_type, source.geometry())?;
    (geometry.byte_offset == *field_byte_offset
        && geometry.byte_size == u32::from(form.width.bytes())
        && geometry.byte_offset % geometry.byte_size == 0
        && runtime_indices_match(indices, &geometry.elements)
        && geometry
            .elements
            .iter()
            .all(|element| element.stride % geometry.byte_size == 0))
    .then_some((form, geometry, closed_logical))
}
