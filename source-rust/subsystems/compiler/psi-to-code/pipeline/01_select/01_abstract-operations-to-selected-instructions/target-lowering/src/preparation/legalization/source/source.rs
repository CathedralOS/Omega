/*
We project lowered target functions and their instruction/terminator graphs
into canonical `LegalizedScalarFunction` rosters (`derive_target_function_rosters`)
for consumption by instruction selection.
*/

use crate::preparation::LegalizationError;
use legalized_operations::{InvariantScalarParameter, LegalizedScalarFunction};
use target_operations::TargetOperationPlan;

pub(crate) mod custody;
mod invariant_block_parameters;

pub(crate) mod scalar_graph;

type ProjectedFunctionWithScalarSubstitutions =
    (LegalizedScalarFunction, Vec<InvariantScalarParameter>);

pub(crate) struct SourceFunctionRosters {
    pub scalar_functions: Vec<LegalizedScalarFunction>,
    pub invariant_scalar_parameters: Vec<InvariantScalarParameter>,
}

pub(crate) use custody::validate_source_custody;

/// Ordinary legalization consumes only target execution and immutable judgments.
pub(crate) fn derive_target_function_rosters(
    target: &TargetOperationPlan,
    evidence: crate::preparation::PreparationEvidence<'_>,
    types: &crate::preparation::native_geometry::ModuleTypes,
    eliminate_invariant_block_parameters: bool,
) -> Result<SourceFunctionRosters, LegalizationError> {
    let build_geometries = || {
        crate::preparation::native_geometry::NativeGeometries::new(
            target.functions.iter().map(|function| {
                (
                    function.graph.structural_types.as_ref(),
                    function.graph.structural_types.storage_inputs(),
                )
            }),
            target.target,
        )
        .map_err(|cause| LegalizationError::custody_with_cause(cause))
    };
    let project_function =
        |geometries: &crate::preparation::native_geometry::NativeGeometries<'_>,
         function: &target_operations::TargetFunction|
         -> Result<ProjectedFunctionWithScalarSubstitutions, LegalizationError> {
            let geometry = geometries
                .get(
                    &function.graph.structural_types,
                    function.graph.structural_types.storage_inputs(),
                )
                .ok_or_else(LegalizationError::custody)?;
            let mut blocks = Vec::with_capacity(function.graph.blocks.len());
            for block in &function.graph.blocks {
                let mut instructions = Vec::with_capacity(block.operations.len());
                for row in &block.operations {
                    if matches!(
                        row.kind,
                        target_operations::TargetUnitOperation::CleanupCall { .. }
                    ) {
                        continue;
                    }
                    instructions.push(
                        scalar_graph::instruction::project(
                            function.machine,
                            evidence.accepted_obligation_facts,
                            types,
                            target,
                            geometry,
                            row,
                        )
                        .map_err(|error| {
                            error.attributed(
                                function.machine,
                                row.source.as_ref().map(|source| source.operation),
                            )
                        })?,
                    );
                }
                let parameters = block
                    .parameters
                    .iter()
                    .enumerate()
                    .map(|(position, parameter)| {
                        Ok(legalized_operations::LegalizedValueDefinition {
                            value: parameter.value,
                            scalar_type: types
                                .scalar(parameter.scalar_type)
                                .ok_or_else(LegalizationError::custody)?,
                            definition_site:
                                optimization_unit::ValueDefinitionSite::BlockParameter {
                                    block: block.block,
                                    position: u32::try_from(position).map_err(|cause| {
                                        LegalizationError::custody_with_cause(cause)
                                    })?,
                                },
                        })
                    })
                    .collect::<Result<_, LegalizationError>>()?;
                blocks.push(legalized_operations::LegalizedScalarBlock {
                    id: block.block,
                    parameters,
                    structural_parameters: block.structural_parameters.clone().into(),
                    instructions,
                    terminator: crate::preparation::legalization::control::project(
                        function.machine,
                        block,
                        function
                            .structural_contract
                            .as_ref()
                            .map(|contract| contract.parameters.as_slice())
                            .unwrap_or(&[]),
                        evidence.accepted_obligation_facts,
                        types,
                    )?,
                });
            }
            let mut legalized = legalized_operations::LegalizedScalarFunction {
                machine: function.machine,
                attachment: function.attachment,
                provenance: function.provenance.clone(),
                call_plan: function.graph.call_plan.clone(),
                parameters: scalar_graph::parameters(function, types)?,
                structural: crate::preparation::legalization::scalar_graph::structural_contract(
                    function,
                )?,
                entry_block: function.graph.entry,
                blocks,
            };
            let eliminated = if eliminate_invariant_block_parameters {
                invariant_block_parameters::eliminate(&mut legalized)
            } else {
                Vec::new()
            };
            Ok((legalized, eliminated))
        };
    let projected = if worker_budget::current_workers() > 1 && target.functions.len() >= 2 {
        // Validate once up front so any custody error surfaces deterministically.
        let _ = build_geometries()?;
        use worker_budget::prelude::*;
        target
            .functions
            .par_iter()
            .map_init(
                || build_geometries().expect("native geometries already validated"),
                |geometries, function| project_function(geometries, function),
            )
            .collect::<Result<Vec<_>, LegalizationError>>()?
    } else {
        let geometries = build_geometries()?;
        target
            .functions
            .iter()
            .map(|function| project_function(&geometries, function))
            .collect::<Result<Vec<_>, LegalizationError>>()?
    };
    let mut invariant_scalar_parameters = Vec::new();
    let scalar_functions = projected
        .into_iter()
        .map(|(function, eliminated)| {
            invariant_scalar_parameters.extend(eliminated);
            function
        })
        .collect();
    invariant_scalar_parameters.sort_unstable_by_key(|row| (row.machine, row.parameter));
    Ok(SourceFunctionRosters {
        scalar_functions,
        invariant_scalar_parameters,
    })
}
