// Drives source legalization from lowered `TargetOperationPlan` functions into
// canonical `LegalizedScalarFunction` rosters for instruction selection.
//
// `derive_target_function_rosters` builds `NativeGeometries` for every function's
// structural type catalog, then projects each block's instructions (skipping
// `CleanupCall` rows, which are materialized on terminator edges rather than block
// bodies), scalar block parameters, and terminators. When enabled, it runs
// `invariant_block_parameters::eliminate` on each projected function and collects
// the resulting scalar substitutions.
//
// When `worker_budget::current_workers() > 1` and the plan has at least two
// functions, we validate `build_geometries()` once on the calling thread before
// fanning out with `par_iter().map_init(...)` so any custody error surfaces
// deterministically rather than racing across worker threads. We then sort
// `invariant_scalar_parameters` by `(machine, parameter)` to keep the roster
// order independent of parallel completion order.
//
// Scope boundary: custody validation across plans lives in `custody`, invariant
// block-parameter canonicalization lives in `invariant_block_parameters`, and
// per-instruction projection lives in `scalar_graph`.

use crate::preparation::LegalizationError;
use legalized_operations::{InvariantScalarParameter, LegalizedScalarFunction};
use target_operations::TargetOperationPlan;

pub(crate) mod custody;
mod invariant_block_parameters;

pub(crate) mod scalar_graph;

type ProjectedFunctionWithScalarSubstitutions =
    (LegalizedScalarFunction, Vec<InvariantScalarParameter>);

pub(crate) struct SourceFunctionRosters {
    pub scalar_functions: Vec<LegalizedScalarFunction>, // One per `TargetFunction`, in the same order as `target.functions`.
    pub invariant_scalar_parameters: Vec<InvariantScalarParameter>, // Sorted by `(machine, parameter)` for deterministic output across parallel runs.
}

pub(crate) use custody::validate_source_custody;

/// Ordinary legalization consumes only target execution and immutable judgments.
pub(crate) fn derive_target_function_rosters(
    target: &TargetOperationPlan,
    evidence: crate::preparation::PreparationEvidence<'_>,
    types: &crate::preparation::native_geometry::ModuleTypes,
    eliminate_invariant_block_parameters: bool,
) -> Result<SourceFunctionRosters, LegalizationError> {
    // Deduplicate borrowed catalog slice descriptors once on the calling thread
    // so worker `map_init` builds per-thread `NativeGeometries` from the unique
    // catalog set instead of rescanning every function on every thread.
    let mut unique_catalogs = Vec::new();
    for function in &target.functions {
        let entry = (
            function.graph.structural_types.as_ref(),
            function.graph.structural_types.storage_inputs(),
        );
        let key = (
            entry.0.as_ptr() as usize,
            entry.0.len(),
            entry.1.owned_sequences.as_ptr() as usize,
            entry.1.owned_sequences.len(),
            entry.1.package_witnesses.as_ptr() as usize,
            entry.1.package_witnesses.len(),
            entry.1.execution_owners.as_ptr() as usize,
            entry.1.execution_owners.len(),
            entry.1.disable_x86_64_internal_vector128,
        );
        if unique_catalogs
            .last()
            .is_some_and(|&(prev_key, _)| prev_key == key)
        {
            continue;
        }
        unique_catalogs.push((key, entry));
    }
    if unique_catalogs.len() > 1 {
        unique_catalogs.sort_unstable_by_key(|&(key, _)| key);
        unique_catalogs.dedup_by_key(|(key, _)| *key);
    }
    let build_geometries = || {
        crate::preparation::native_geometry::NativeGeometries::new(
            unique_catalogs.iter().map(|&(_, entry)| entry),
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
            let obligation_facts =
                crate::preparation::legalization::obligations::ObligationFacts::new(
                    evidence.accepted_obligation_facts,
                    target.inlined_origins_for(function.machine),
                );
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
                            obligation_facts,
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
                        obligation_facts,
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
