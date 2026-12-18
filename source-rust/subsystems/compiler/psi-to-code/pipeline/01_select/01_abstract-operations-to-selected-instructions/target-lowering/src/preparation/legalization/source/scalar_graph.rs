// Projects function-level scalar ABI parameters and owns instruction-level
// projection (`instruction`) for source legalization.
//
// `parameters` walks `target.graph.scalar_parameters` in ABI order, closing each
// scalar type against `ModuleTypes` and assigning `FunctionParameter(position)`
// directly from the ABI ordinal rather than inferring positions from the body.

use crate::preparation::{LegalizationError, LegalizationError as Error};
use legalized_operations::LegalizedScalarParameter;
use target_operations::TargetOperationPlan;

pub(crate) mod instruction;

/// Parameter sites are ordinal in the retained function ABI, not body-derived.
pub(crate) fn parameters(
    target: &target_operations::TargetFunction,
    types: &crate::preparation::native_geometry::ModuleTypes,
) -> Result<Vec<LegalizedScalarParameter>, LegalizationError> {
    target
        .graph
        .scalar_parameters
        .iter()
        .enumerate()
        .map(|(position, parameter)| {
            Ok(LegalizedScalarParameter {
                value: parameter.value,
                scalar_type: types
                    .scalar(parameter.scalar_type)
                    .ok_or_else(Error::custody)?,
                definition_site: optimization_unit::ValueDefinitionSite::FunctionParameter(
                    u32::try_from(position).map_err(|cause| Error::custody_with_cause(cause))?,
                ),
                placement: parameter.placement.clone(),
            })
        })
        .collect()
}
