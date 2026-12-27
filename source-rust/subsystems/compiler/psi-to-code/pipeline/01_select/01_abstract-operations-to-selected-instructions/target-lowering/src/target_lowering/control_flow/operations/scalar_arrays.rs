// Lowers `EstablishScalarArray` after verifying that the declared storage
// layout and every element's scalar type match `LiveDefinitions<'_>`.

use super::RowSite;
use super::aggregate_results::established_home;
use crate::target_lowering::LoweringError;
use abstract_operations::AbstractOperation;
use target_operations::TargetUnitOperation;

pub(crate) fn establish<'a>(
    operation: &'a AbstractOperation,
    site: &mut RowSite<'_, 'a>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let AbstractOperation::EstablishScalarArray {
        psi_operation,
        result,
        elements,
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let storage = types.scalar_array_storage(result.structural_type).ok_or(
        LoweringError::UnsupportedStructuralArray(result.structural_type),
    )?;
    let result_home = established_home(live, *psi_operation, result, types, function.machine)?;
    if !storage.matches(
        result.structural_type,
        result_home.layout.shape(),
        elements.len(),
    ) || elements.iter().any(|value| {
        !super::scalar_sources::source(*value, function, live)
            .is_ok_and(|source| source.scalar_type() == storage.element().as_checking())
    }) {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    operations.push(TargetUnitOperation::EstablishScalarArray {
        psi_operation: *psi_operation,
        result_home,
        elements: std::sync::Arc::from(elements.as_slice()),
        storage,
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}
