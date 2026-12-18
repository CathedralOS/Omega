// Validates `EstablishScalarArray` rows against `NativeGeometry` and extracts
// their result place, storage layout, and element operands.

use calling_conventions::terminal_layout::ScalarArrayStorage;
use legalized_operations::{LegalizedScalarInstruction, LegalizedScalarInstructionKind};

pub(crate) fn storage<'a>(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &'a LegalizedScalarInstruction,
) -> Option<(
    &'a terminal_psi::StructuralOperationResult,
    ScalarArrayStorage,
    &'a [semantic_vocabulary::ValueId],
)> {
    let LegalizedScalarInstructionKind::EstablishScalarArray {
        result,
        elements,
        storage,
    } = &row.kind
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
