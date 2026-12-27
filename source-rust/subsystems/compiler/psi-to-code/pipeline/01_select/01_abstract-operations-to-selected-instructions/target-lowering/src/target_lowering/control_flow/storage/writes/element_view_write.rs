// Lowers indexed scalar writes into element views after checking observed
// length provenance, u64 indexing, and leaf scalar type agreement.

use super::{RowSite, observations};
use crate::target_lowering::LoweringError;
use crate::target_lowering::scalar::descriptor_operands::observes_count;
use abstract_operations::AbstractOperation;
use semantic_vocabulary::IntegerSign;
use target_operations::TargetUnitOperation;
use terminal_psi::StructuralTypeShape;
use terminal_semantics::element_view_leaf_scalar;

pub(crate) fn lower(
    operation: &AbstractOperation,
    site: &mut RowSite<'_, '_>,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
) -> Result<(), LoweringError> {
    let (function, structural_types, live, operations, provenance) = site.view();
    let AbstractOperation::ElementViewWrite {
        path,
        psi_operation,
        destination,
        index,
        value,
        length,
        obligation,
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let values = observations::scalar_values(live, &prepared.scalar_parameters, structural_types)?;
    if !observes_count(function, &values, *length, destination, false) {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let (view_structural_type, indices) =
        crate::target_lowering::scalar::descriptor_operands::descriptor_projection(
            function,
            structural_types,
            live.element_view_backings(),
            destination,
        )?;
    let StructuralTypeShape::ElementView { element, .. } = &structural_types
        .get(view_structural_type)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?
        .shape
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let Some(element_scalar) =
        element_view_leaf_scalar(structural_types.catalog().as_slice(), *element, path)
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let index_value = *live
        .integers
        .get(index)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    let element_value = super::scalar_sources::source(*value, function, live)?;
    if index_value.scalar_type().sign() != IntegerSign::Unsigned
        || index_value.scalar_type().bits() != Some(64)
        || index_value.scalar_type().is_address()
        || element_scalar != element_value.scalar_type()
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    operations.push(TargetUnitOperation::ElementViewWrite {
        path: std::sync::Arc::from(path.as_slice()),
        psi_operation: *psi_operation,
        destination: destination.clone(),
        indices: indices.into(),
        index: index_value.into_target_source(*index),
        value: element_value,
        length: *length,
        obligation: *obligation,
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}
