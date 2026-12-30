// Validates `EstablishStructuralLocal` rows as vacant structural locals whose
// declared shape matches `NativeGeometry`.

use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use calling_conventions::ValueShape;
use legalized_operations::LegalizedScalarInstructionKind;

pub(crate) fn storage<'a>(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &'a EmissionRow<'a>,
) -> Result<(&'a terminal_psi::StructuralOperationResult, ValueShape), &'static str> {
    let LegalizedScalarInstructionKind::EstablishStructuralLocal { result, shape } = row.payload()
    else {
        return Err("structural local input has another operation kind");
    };
    source
        .structural
        .as_ref()
        .ok_or("structural local has no structural catalog")?;
    let declarations = source.geometry();
    let declaration = declarations
        .declaration(result.structural_type)
        .map_err(|_| "structural local has no declared storage type")?;
    terminal_semantics::validate_vacant_structural_local_declaration(declaration, result)?;
    if row.result.is_some() {
        return Err("structural local unexpectedly publishes a scalar result");
    }
    let declared_shape = crate::instruction_selection::structural_inputs::shape(
        result.structural_type,
        declarations,
    )
    .ok_or("structural local has no closed storage shape")?;
    if declared_shape != *shape {
        return Err("structural local differs from its declared storage shape");
    }
    Ok((result, *shape))
}
