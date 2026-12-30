// Validates `EstablishScalarArray` rows against `NativeGeometry` and extracts
// their result place, storage layout, and element operands.

use calling_conventions::terminal_layout::ScalarArrayStorage;
use legalized_operations::LegalizedScalarInstructionKind;

pub(crate) fn storage<'a>(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: impl Into<legalized_operations::native_geometry::NativeRow<'a>>,
) -> Option<(
    &'a terminal_psi::StructuralOperationResult,
    ScalarArrayStorage,
    &'a [semantic_vocabulary::ValueId],
)> {
    let row = row.into();
    let LegalizedScalarInstructionKind::EstablishScalarArray {
        result,
        elements,
        storage,
    } = row.structural()?
    else {
        return None;
    };
    if row.result.is_some()
        || result.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
        || !result.claims.is_empty()
        || !storage.matches(
            result.structural_type,
            source.geometry().shape(result.structural_type).ok()?,
            elements.len(),
        )
    {
        return None;
    }
    Some((result, *storage, elements))
}
