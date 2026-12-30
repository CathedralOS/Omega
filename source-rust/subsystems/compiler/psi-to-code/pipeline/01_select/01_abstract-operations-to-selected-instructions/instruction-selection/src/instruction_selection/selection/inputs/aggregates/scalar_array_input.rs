// Validates `EstablishScalarArray` rows against `NativeGeometry` and extracts
// their result place, storage layout, and element operands.

use calling_conventions::terminal_layout::ScalarArrayStorage;
use legalized_operations::LegalizedScalarInstructionKind;

pub(crate) fn storage<'a>(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    kind: Option<&'a legalized_operations::LegalizedScalarInstructionKind>,
    scalar_result: Option<legalized_operations::LegalizedValueDefinition>,
) -> Option<(
    &'a terminal_psi::StructuralOperationResult,
    ScalarArrayStorage,
    &'a [semantic_vocabulary::ValueId],
)> {
    let LegalizedScalarInstructionKind::EstablishScalarArray {
        result,
        elements,
        storage,
    } = kind?
    else {
        return None;
    };
    if scalar_result.is_some()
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
