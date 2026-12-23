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
mod result_transfer;

pub(crate) mod scalar_graph;

#[derive(Clone, Copy)]
pub(crate) struct RosterValidation<'a> {
    pub interrupts: &'a crate::preparation::installed_interrupts::TargetInterruptAuthorization<'a>,
    pub boundary_origins:
        &'a crate::preparation::legalization::scalar_graph::call_origin::BoundaryOriginValidation,
}

type ProjectedFunctionWithScalarSubstitutions = (
    LegalizedScalarFunction,
    Vec<InvariantScalarParameter>,
    Vec<crate::preparation::legalization::scalar_graph::call_origin::NumericExecutionRow>,
);

pub(crate) struct SourceFunctionRosters {
    pub scalar_functions: Vec<LegalizedScalarFunction>, // One per `TargetFunction`, in the same order as `target.functions`.
    pub invariant_scalar_parameters: Vec<InvariantScalarParameter>, // Sorted by `(machine, parameter)` for deterministic output across parallel runs.
}

pub(crate) use custody::validate_source_custody;

fn collect_unique_catalogs(
    functions: &[target_operations::TargetFunction],
) -> Vec<structural_storage::structural_type_catalog::StructuralTypeCatalog> {
    let mut unique_catalogs = Vec::new();
    for function in functions {
        let catalog = &function.graph.structural_types;
        let types = catalog.as_ref();
        let inputs = catalog.storage_inputs();
        let key = (
            types.as_ptr() as usize,
            types.len(),
            inputs.owned_sequences.as_ptr() as usize,
            inputs.owned_sequences.len(),
            inputs.package_witnesses.as_ptr() as usize,
            inputs.package_witnesses.len(),
            inputs.execution_owners.as_ptr() as usize,
            inputs.execution_owners.len(),
            inputs.disable_x86_64_internal_vector128,
        );
        if unique_catalogs
            .last()
            .is_some_and(|&(prev_key, _)| prev_key == key)
        {
            continue;
        }
        unique_catalogs.push((key, catalog.clone()));
    }
    if unique_catalogs.len() > 1 {
        unique_catalogs.sort_unstable_by_key(|&(key, _)| key);
        unique_catalogs.dedup_by_key(|(key, _)| *key);
    }
    unique_catalogs
        .into_iter()
        .map(|(_, catalog)| catalog)
        .collect()
}

fn build_geometries_from<'a>(
    catalogs: &'a [structural_storage::structural_type_catalog::StructuralTypeCatalog],
    target: target::NativeTarget,
) -> Result<crate::preparation::native_geometry::NativeGeometries<'a>, LegalizationError> {
    crate::preparation::native_geometry::NativeGeometries::new(
        catalogs
            .iter()
            .map(|catalog| (catalog.as_ref(), catalog.storage_inputs())),
        target,
    )
    .map_err(LegalizationError::custody_with_cause)
}

fn function_work_weight(function: &target_operations::TargetFunction) -> usize {
    let ops: usize = function
        .graph
        .blocks
        .iter()
        .map(|block| block.operations.len())
        .sum();
    function
        .graph
        .blocks
        .len()
        .saturating_mul(16)
        .saturating_add(ops)
}

fn project_function_borrowed(
    target: &TargetOperationPlan,
    evidence: crate::preparation::PreparationEvidence<'_>,
    types: &crate::preparation::native_geometry::ModuleTypes,
    geometries: &crate::preparation::native_geometry::NativeGeometries<'_>,
    function: &target_operations::TargetFunction,
    eliminate_invariant_block_parameters: bool,
    validation: Option<RosterValidation<'_>>,
) -> Result<ProjectedFunctionWithScalarSubstitutions, LegalizationError> {
    let geometry = geometries
        .get(
            &function.graph.structural_types,
            function.graph.structural_types.storage_inputs(),
        )
        .ok_or_else(LegalizationError::custody)?;
    let obligation_facts = crate::preparation::legalization::obligations::ObligationFacts::new(
        evidence.accepted_obligation_facts,
        target.inlined_origins_for(function.machine),
    );
    let mut numeric_rows = Vec::new();
    let mut blocks = Vec::with_capacity(function.graph.blocks.len());
    for block in &function.graph.blocks {
        if let Some(checks) = validation {
            checks
                .boundary_origins
                .check_block_terminator(function.machine, block)?;
        }
        let mut instructions = Vec::with_capacity(block.operations.len());
        for row in &block.operations {
            if let Some(checks) = validation {
                checks
                    .interrupts
                    .check_operation(function.machine, &row.kind)?;
                if let Some(numeric) = checks
                    .boundary_origins
                    .check_operation(function.machine, &row.kind)?
                {
                    numeric_rows.push(numeric);
                }
            }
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
                    definition_site: optimization_unit::ValueDefinitionSite::BlockParameter {
                        block: block.block,
                        position: u32::try_from(position)
                            .map_err(LegalizationError::custody_with_cause)?,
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
        structural: crate::preparation::legalization::scalar_graph::structural_contract(function)?,
        entry_block: function.graph.entry,
        blocks,
    };
    let eliminated = if eliminate_invariant_block_parameters {
        invariant_block_parameters::eliminate(&mut legalized)
    } else {
        Vec::new()
    };
    Ok((legalized, eliminated, numeric_rows))
}

fn project_function_taking(
    target_meta: &TargetOperationPlan,
    evidence: crate::preparation::PreparationEvidence<'_>,
    types: &crate::preparation::native_geometry::ModuleTypes,
    geometries: &crate::preparation::native_geometry::NativeGeometries<'_>,
    function: &mut target_operations::TargetFunction,
    eliminate_invariant_block_parameters: bool,
    validation: Option<RosterValidation<'_>>,
) -> Result<ProjectedFunctionWithScalarSubstitutions, LegalizationError> {
    let geometry = geometries
        .get(
            &function.graph.structural_types,
            function.graph.structural_types.storage_inputs(),
        )
        .ok_or_else(LegalizationError::custody)?;
    let obligation_facts = crate::preparation::legalization::obligations::ObligationFacts::new(
        evidence.accepted_obligation_facts,
        target_meta.inlined_origins_for(function.machine),
    );
    let mut numeric_rows = Vec::new();
    let mut blocks = Vec::with_capacity(function.graph.blocks.len());
    for block in &mut function.graph.blocks {
        if let Some(checks) = validation {
            checks
                .boundary_origins
                .check_block_terminator(function.machine, block)?;
        }
        let mut instructions = Vec::with_capacity(block.operations.len());
        for row in &mut block.operations {
            if let Some(checks) = validation {
                checks
                    .interrupts
                    .check_operation(function.machine, &row.kind)?;
                if let Some(numeric) = checks
                    .boundary_origins
                    .check_operation(function.machine, &row.kind)?
                {
                    numeric_rows.push(numeric);
                }
            }
            if matches!(
                row.kind,
                target_operations::TargetUnitOperation::CleanupCall { .. }
            ) {
                continue;
            }
            let stolen_result = result_transfer::steal_result_vectors(&mut row.kind);
            let stolen_metadata = row.source.as_mut().map(|source| {
                (
                    std::mem::take(&mut source.metadata.work),
                    std::mem::take(&mut source.metadata.ownership),
                )
            });
            let mut projected = scalar_graph::instruction::project(
                function.machine,
                obligation_facts,
                types,
                target_meta,
                geometry,
                row,
            )
            .map_err(|error| {
                error.attributed(
                    function.machine,
                    row.source.as_ref().map(|source| source.operation),
                )
            })?;
            if let Some((work, ownership)) = stolen_metadata {
                projected.work = work;
                projected.ownership = ownership;
            }
            if let Some(stolen) = stolen_result {
                result_transfer::restore_result_vectors(&mut projected.kind, stolen);
            }
            instructions.push(projected);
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
                    definition_site: optimization_unit::ValueDefinitionSite::BlockParameter {
                        block: block.block,
                        position: u32::try_from(position)
                            .map_err(LegalizationError::custody_with_cause)?,
                    },
                })
            })
            .collect::<Result<_, LegalizationError>>()?;
        let stolen_terminator = result_transfer::steal_terminator_vectors(&mut block.terminator);
        let stolen_work = std::mem::take(&mut block.terminator_metadata.work);
        let stolen_ownership = if matches!(
            block.terminator,
            target_operations::TargetControlTerminator::InvokeNoNormal { .. }
        ) {
            None
        } else {
            Some(std::mem::take(&mut block.terminator_metadata.ownership))
        };
        let stolen_case_work = match &mut block.terminator {
            target_operations::TargetControlTerminator::StructuralCase { cases, .. } => Some(
                cases
                    .iter_mut()
                    .map(|case| std::mem::take(&mut case.work))
                    .collect::<Vec<_>>(),
            ),
            target_operations::TargetControlTerminator::Return { .. }
            | target_operations::TargetControlTerminator::ReturnScalar { .. }
            | target_operations::TargetControlTerminator::ReturnStructural { .. }
            | target_operations::TargetControlTerminator::Jump { .. }
            | target_operations::TargetControlTerminator::Conditional { .. }
            | target_operations::TargetControlTerminator::EliminateEmpty { .. }
            | target_operations::TargetControlTerminator::Crash { .. }
            | target_operations::TargetControlTerminator::PrivilegeExit { .. }
            | target_operations::TargetControlTerminator::ExternalCompletion { .. }
            | target_operations::TargetControlTerminator::InvokeNoNormal { .. } => None,
        };
        let mut terminator = crate::preparation::legalization::control::project(
            function.machine,
            block,
            function
                .structural_contract
                .as_ref()
                .map(|contract| contract.parameters.as_slice())
                .unwrap_or(&[]),
            obligation_facts,
            types,
        )?;
        match &mut terminator {
            legalized_operations::LegalizedScalarTerminator::Return(returned)
            | legalized_operations::LegalizedScalarTerminator::ReturnCleanup { returned, .. } => {
                returned.work = stolen_work;
                if let Some(ownership) = stolen_ownership {
                    returned.ownership = ownership;
                }
            }
            legalized_operations::LegalizedScalarTerminator::Jump { ownership, .. }
            | legalized_operations::LegalizedScalarTerminator::Conditional { ownership, .. } => {
                if let Some(taken) = stolen_ownership {
                    *ownership = taken;
                }
            }
            legalized_operations::LegalizedScalarTerminator::EliminateEmpty {
                work,
                ownership,
                ..
            }
            | legalized_operations::LegalizedScalarTerminator::Crash {
                work, ownership, ..
            }
            | legalized_operations::LegalizedScalarTerminator::PrivilegeExit {
                work,
                ownership,
                ..
            }
            | legalized_operations::LegalizedScalarTerminator::ExternalCompletion {
                work,
                ownership,
                ..
            }
            | legalized_operations::LegalizedScalarTerminator::InvokeNoNormal {
                work,
                ownership,
                ..
            } => {
                *work = stolen_work;
                if let Some(taken) = stolen_ownership {
                    *ownership = taken;
                }
            }
            legalized_operations::LegalizedScalarTerminator::StructuralCase {
                cases,
                ownership,
                ..
            } => {
                if let Some(taken) = stolen_ownership {
                    *ownership = taken;
                }
                if let Some(case_works) = stolen_case_work {
                    for (case, work) in cases.iter_mut().zip(case_works) {
                        case.work = work;
                    }
                }
            }
        }
        if let Some(stolen) = stolen_terminator {
            result_transfer::restore_terminator_vectors(&mut terminator, stolen);
        }
        let structural_parameters = std::mem::take(&mut block.structural_parameters).into();
        blocks.push(legalized_operations::LegalizedScalarBlock {
            id: block.block,
            parameters,
            structural_parameters,
            instructions,
            terminator,
        });
    }
    let mut legalized = legalized_operations::LegalizedScalarFunction {
        machine: function.machine,
        attachment: function.attachment,
        provenance: std::mem::take(&mut function.provenance),
        call_plan: function.graph.call_plan.clone(),
        parameters: scalar_graph::parameters(function, types)?,
        structural: crate::preparation::legalization::scalar_graph::structural_contract(function)?,
        entry_block: function.graph.entry,
        blocks,
    };
    let eliminated = if eliminate_invariant_block_parameters {
        invariant_block_parameters::eliminate(&mut legalized)
    } else {
        Vec::new()
    };
    Ok((legalized, eliminated, numeric_rows))
}

/// Ordinary legalization consumes only target execution and immutable judgments.
pub(crate) fn derive_target_function_rosters(
    target: &TargetOperationPlan,
    evidence: crate::preparation::PreparationEvidence<'_>,
    types: &crate::preparation::native_geometry::ModuleTypes,
    eliminate_invariant_block_parameters: bool,
) -> Result<SourceFunctionRosters, LegalizationError> {
    derive_target_function_rosters_validated(
        target,
        evidence,
        types,
        eliminate_invariant_block_parameters,
        None,
    )
    .map(|(rosters, _)| rosters)
}

pub(crate) fn derive_target_function_rosters_validated(
    target: &TargetOperationPlan,
    evidence: crate::preparation::PreparationEvidence<'_>,
    types: &crate::preparation::native_geometry::ModuleTypes,
    eliminate_invariant_block_parameters: bool,
    validation: Option<RosterValidation<'_>>,
) -> Result<
    (
        SourceFunctionRosters,
        Vec<crate::preparation::legalization::scalar_graph::call_origin::NumericExecutionRow>,
    ),
    LegalizationError,
> {
    let catalogs = collect_unique_catalogs(&target.functions);
    let _ = build_geometries_from(&catalogs, target.target)?;
    let projected = if worker_budget::current_workers() > 1 && target.functions.len() >= 2 {
        use worker_budget::prelude::*;
        let mut order: Vec<(usize, usize)> = target
            .functions
            .iter()
            .enumerate()
            .map(|(index, function)| (function_work_weight(function), index))
            .collect();
        order.sort_unstable_by(|left, right| {
            right.0.cmp(&left.0).then_with(|| left.1.cmp(&right.1))
        });
        let results = order
            .par_iter()
            .map_init(
                || {
                    build_geometries_from(&catalogs, target.target)
                        .expect("native geometries already validated")
                },
                |geometries, &(_, index)| {
                    let row = project_function_borrowed(
                        target,
                        evidence,
                        types,
                        geometries,
                        &target.functions[index],
                        eliminate_invariant_block_parameters,
                        validation,
                    )?;
                    Ok::<_, LegalizationError>((index, row))
                },
            )
            .collect::<Result<Vec<_>, LegalizationError>>()?;
        let mut ordered: Vec<Option<ProjectedFunctionWithScalarSubstitutions>> =
            (0..target.functions.len()).map(|_| None).collect();
        for (index, row) in results {
            ordered[index] = Some(row);
        }
        ordered
            .into_iter()
            .map(|row| row.expect("every function projected exactly once"))
            .collect::<Vec<_>>()
    } else {
        let geometries = build_geometries_from(&catalogs, target.target)?;
        target
            .functions
            .iter()
            .map(|function| {
                project_function_borrowed(
                    target,
                    evidence,
                    types,
                    &geometries,
                    function,
                    eliminate_invariant_block_parameters,
                    validation,
                )
            })
            .collect::<Result<Vec<_>, LegalizationError>>()?
    };
    finalize_rosters(projected)
}

/// Same projection as [`derive_target_function_rosters_validated`], but moves large
/// `StructuralOperationResult` metadata vectors and block structural parameter
/// lists out of `target.functions` when the caller will drop `target` without
/// retaining an audit archive.
pub(crate) fn derive_target_function_rosters_taking_validated(
    target: &mut TargetOperationPlan,
    evidence: crate::preparation::PreparationEvidence<'_>,
    types: &crate::preparation::native_geometry::ModuleTypes,
    eliminate_invariant_block_parameters: bool,
    validation: Option<RosterValidation<'_>>,
) -> Result<
    (
        SourceFunctionRosters,
        Vec<crate::preparation::legalization::scalar_graph::call_origin::NumericExecutionRow>,
    ),
    LegalizationError,
> {
    let function_count = target.functions.len();
    let mut owned_functions = std::mem::take(&mut target.functions);
    let result = {
        let catalogs = collect_unique_catalogs(&owned_functions);
        let _ = build_geometries_from(&catalogs, target.target)?;
        if worker_budget::current_workers() > 1 && function_count >= 2 {
            let mut order: Vec<(usize, usize)> = owned_functions
                .iter()
                .enumerate()
                .map(|(index, function)| (function_work_weight(function), index))
                .collect();
            order.sort_unstable_by(|left, right| {
                right.0.cmp(&left.0).then_with(|| left.1.cmp(&right.1))
            });
            let mut slots: Vec<Option<target_operations::TargetFunction>> =
                owned_functions.into_iter().map(Some).collect();
            let mut work_pairs: Vec<(usize, target_operations::TargetFunction)> =
                Vec::with_capacity(function_count);
            for &(_, index) in &order {
                work_pairs.push((index, slots[index].take().expect("unique index")));
            }
            use worker_budget::prelude::*;
            let projected_pairs = work_pairs
                .into_par_iter()
                .map_init(
                    || {
                        build_geometries_from(&catalogs, target.target)
                            .expect("native geometries already validated")
                    },
                    |geometries, (index, mut function)| {
                        let projected = project_function_taking(
                            target,
                            evidence,
                            types,
                            geometries,
                            &mut function,
                            eliminate_invariant_block_parameters,
                            validation,
                        )?;
                        Ok::<_, LegalizationError>((index, function, projected))
                    },
                )
                .collect::<Result<Vec<_>, LegalizationError>>()?;
            let mut ordered: Vec<Option<ProjectedFunctionWithScalarSubstitutions>> =
                (0..function_count).map(|_| None).collect();
            for (index, function, projected) in projected_pairs {
                slots[index] = Some(function);
                ordered[index] = Some(projected);
            }
            owned_functions = slots
                .into_iter()
                .map(|row| row.expect("every target function restored"))
                .collect();
            let projected = ordered
                .into_iter()
                .map(|row| row.expect("every function projected"))
                .collect();
            finalize_rosters(projected)
        } else {
            let geometries = build_geometries_from(&catalogs, target.target)?;
            let mut projected = Vec::with_capacity(function_count);
            for function in &mut owned_functions {
                projected.push(project_function_taking(
                    target,
                    evidence,
                    types,
                    &geometries,
                    function,
                    eliminate_invariant_block_parameters,
                    validation,
                )?);
            }
            finalize_rosters(projected)
        }
    };
    target.functions = owned_functions;
    result
}

fn finalize_rosters(
    projected: Vec<ProjectedFunctionWithScalarSubstitutions>,
) -> Result<
    (
        SourceFunctionRosters,
        Vec<crate::preparation::legalization::scalar_graph::call_origin::NumericExecutionRow>,
    ),
    LegalizationError,
> {
    let mut invariant_scalar_parameters = Vec::new();
    let mut numeric_rows = Vec::new();
    let scalar_functions = projected
        .into_iter()
        .map(|(function, eliminated, numeric)| {
            invariant_scalar_parameters.extend(eliminated);
            numeric_rows.extend(numeric);
            function
        })
        .collect();
    invariant_scalar_parameters.sort_unstable_by_key(|row| (row.machine, row.parameter));
    Ok((
        SourceFunctionRosters {
            scalar_functions,
            invariant_scalar_parameters,
        },
        numeric_rows,
    ))
}
