// Drives source legalization from lowered `TargetOperationPlan` functions into
// canonical `LegalizedScalarFunction` rosters for instruction selection.
//
// `derive_target_function_rosters` builds `NativeGeometries` for every function's
// structural type catalog, then projects each block's instructions (skipping
// `CleanupCall` rows, which are materialized on terminator edges rather than block
// bodies), scalar block parameters, and terminators. When enabled, it runs
// `invariant_block_parameters::CfgDominance::eliminate_on_slab` on each projected function and collects
// the resulting scalar substitutions.
//
// Ranges own independent layout caches. Joining them in input order keeps
// both the projected roster and the first failing machine deterministic.
//
// Scope boundary: custody validation across plans lives in `custody`, invariant
// block-parameter canonicalization lives in `invariant_block_parameters`, and
// per-instruction projection lives in `scalar_graph`.

use crate::preparation::LegalizationError;
use legalized_operations::{InvariantScalarParameter, LegalizedSlab};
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
    LegalizedSlab,
    Vec<InvariantScalarParameter>,
    Vec<crate::preparation::legalization::scalar_graph::call_origin::NumericExecutionRow>,
);

pub(crate) struct SourceFunctionRosters {
    pub(super) uses: super::OperationUses,
    pub scalar_slabs: Vec<legalized_operations::LegalizedSlab>,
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

fn project_function_borrowed(
    target: &TargetOperationPlan,
    evidence: crate::preparation::PreparationEvidence<'_>,
    types: &crate::preparation::native_geometry::ModuleTypes,
    geometry: &crate::preparation::native_geometry::NativeGeometry<'_>,
    function: &target_operations::TargetFunction,
    eliminate_invariant_block_parameters: bool,
    validation: Option<RosterValidation<'_>>,
    dominance: &mut invariant_block_parameters::CfgDominance,
) -> Result<ProjectedFunctionWithScalarSubstitutions, LegalizationError> {
    let obligation_facts = crate::preparation::legalization::obligations::ObligationFacts::new(
        evidence.accepted_obligation_facts,
        target.inlined_origins_for(function.machine),
    );
    let mut numeric_rows = Vec::new();
    let mut blocks = Vec::with_capacity(function.graph.blocks.len());
    let mut columns = legalized_operations::LegalizedSlab::default();
    columns.secret_values = function.secret_values.clone();
    for block in function.graph.blocks.iter() {
        if let Some(checks) = validation {
            checks
                .boundary_origins
                .check_block_terminator(function.machine, block)?;
        }

        for row in block.operations.iter() {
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
            columns.push_owned(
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
        columns.finish_block();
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
            structural_parameters: std::sync::Arc::clone(&block.structural_parameters),
            terminator: crate::preparation::legalization::control::project(
                function.machine,
                block,
                function
                    .structural_contract
                    .as_ref()
                    .map(|contract| contract.parameters.as_ref())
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
        dominance.eliminate_on_slab(&mut columns, &mut legalized, Some(geometry.indexed()))
    } else {
        Vec::new()
    };
    Ok((columns.finish(legalized), eliminated, numeric_rows))
}

fn project_pending_function(
    target_meta: &TargetOperationPlan,
    evidence: crate::preparation::PreparationEvidence<'_>,
    types: &crate::preparation::native_geometry::ModuleTypes,
    geometry: &crate::preparation::native_geometry::NativeGeometry<'_>,
    function: &mut crate::target_lowering::control_flow::LoweredPendingFunction,
    optimized: &optimization_unit::PsiOptimizationFunction,
    eliminate_invariant_block_parameters: bool,
    validation: Option<RosterValidation<'_>>,
    uses: &mut super::OperationUseSummary,
    dominance: &mut invariant_block_parameters::CfgDominance,
) -> Result<ProjectedFunctionWithScalarSubstitutions, LegalizationError> {
    let obligation_facts = crate::preparation::legalization::obligations::ObligationFacts::new(
        evidence.accepted_obligation_facts,
        target_meta.inlined_origins_for(function.machine),
    );
    let rewrite_parameters = eliminate_invariant_block_parameters
        && function.blocks.len() > 1
        && function.blocks.iter().any(|block| {
            let source_block = &optimized.blocks[block.source_block_index];
            block.block != function.entry
                && (!source_block.parameters.is_empty()
                    || !source_block.structural_parameters.is_empty())
        });
    let total_ordinary: usize = function
        .blocks
        .iter()
        .map(|block| block.ordinary_count)
        .sum();
    let mut columns =
        legalized_operations::LegalizedSlab::with_capacity(function.blocks.len(), total_ordinary);
    columns.secret_values = function.secret_values.clone();
    let mut numeric_rows = Vec::new();
    let mut blocks = Vec::with_capacity(function.blocks.len());
    thread_local! {
        static EMPTY_WORK: std::sync::Arc<[optimization_unit::WorkSettlement]> =
            std::sync::Arc::from([]);
        static EMPTY_OWNERSHIP: std::sync::Arc<[optimization_unit::OwnershipEvent]> =
            std::sync::Arc::from([]);
        static EMPTY_STRUCTURAL_PARAMS: std::sync::Arc<
            [terminal_psi::StructuralParameterDeclaration],
        > = std::sync::Arc::from([]);
    }
    let empty_work = EMPTY_WORK.with(std::sync::Arc::clone);
    let empty_ownership = EMPTY_OWNERSHIP.with(std::sync::Arc::clone);
    let empty_structural_params = EMPTY_STRUCTURAL_PARAMS.with(std::sync::Arc::clone);
    let structural_parameters = function
        .structural_contract
        .as_ref()
        .map(|contract| contract.parameters.as_ref())
        .unwrap_or(&[]);
    for block in &mut function.blocks {
        if let Some(checks) = validation
            && matches!(
                block.terminator,
                target_operations::TargetControlTerminator::ExternalCompletion {
                    binding: target_operations::ExternalCompletionBinding::Checked { .. },
                    ..
                }
            )
        {
            // Temporarily move the ExternalCompletion terminator into a zero-alloc
            // wrapper block for exact `check_block_terminator` validation, then swap back.
            let dummy = target_operations::TargetControlTerminator::Return {
                psi_edge: semantic_vocabulary::EdgeId::new(1).expect("non-zero dummy edge"),
                cleanup_actions: std::sync::Arc::from([]),
            };
            let checked_block = target_operations::TargetControlBlock {
                block: block.block,
                parameters: std::sync::Arc::from([]),
                structural_parameters: std::sync::Arc::from([]),
                operations: Box::new([]),
                terminator: std::mem::replace(&mut block.terminator, dummy),
                terminator_metadata: target_operations::TargetOperationMetadata {
                    work: std::sync::Arc::clone(&empty_work),
                    effect: optimization_unit::EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: std::sync::Arc::clone(&empty_ownership),
                },
            };
            let check_result = checks
                .boundary_origins
                .check_block_terminator(function.machine, &checked_block);
            block.terminator = checked_block.terminator;
            check_result?;
        }
        let source_block = &optimized.blocks[block.source_block_index];
        let mut source_nodes = source_block.nodes();
        let source_terminal = source_block
            .metadata
            .last()
            .ok_or_else(LegalizationError::custody)?;
        let _ = source_nodes
            .next_back()
            .ok_or_else(LegalizationError::custody)?;
        let ordinary_count = block.ordinary_count;
        for row in &mut block.operations.rows[..ordinary_count] {
            uses.record_operation(function.machine, &row.kind);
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
            let node = source_nodes.next().ok_or_else(LegalizationError::custody)?;
            let operation = node
                .operation
                .psi_operation()
                .ok_or_else(LegalizationError::custody)?;
            let declared_result = match node.definitions.as_slice() {
                [] => None,
                [result] => Some(*result),
                _ => return Err(LegalizationError::custody()),
            };
            let stolen_result = result_transfer::steal_result_vectors(&mut row.kind);
            let mut kind = crate::preparation::legalization::instruction::project_kind(
                function.machine,
                obligation_facts,
                types,
                target_meta,
                geometry,
                operation,
                declared_result.as_ref(),
                &row.kind,
            )
            .map_err(|error| error.attributed(function.machine, Some(operation)))?;
            if let Some(stolen) = stolen_result {
                result_transfer::restore_result_vectors(&mut kind, stolen);
            }
            let result = declared_result
                .map(|result| {
                    Ok::<_, LegalizationError>(legalized_operations::LegalizedValueDefinition {
                        value: result.value,
                        scalar_type: types
                            .scalar(result.scalar_type)
                            .ok_or_else(LegalizationError::custody)?,
                        definition_site: result.site,
                    })
                })
                .transpose()
                .map_err(|error| error.attributed(function.machine, Some(operation)))?;
            let work = if node.metadata.work.is_empty() {
                std::sync::Arc::clone(&empty_work)
            } else {
                std::sync::Arc::from(node.metadata.work.as_slice())
            };
            let ownership = if node.metadata.ownership.is_empty() {
                std::sync::Arc::clone(&empty_ownership)
            } else {
                std::sync::Arc::from(node.metadata.ownership.as_slice())
            };
            columns.push_owned(legalized_operations::LegalizedScalarInstruction {
                operation,
                result,
                kind,
                work,
                effect: node.metadata.effect,
                ownership,
            });
        }
        for row in &block.operations.rows[ordinary_count..] {
            uses.record_operation(function.machine, &row.kind);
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
        }
        columns.finish_block();
        let parameters = if source_block.parameters.is_empty() {
            Vec::new()
        } else {
            source_block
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
                .collect::<Result<_, LegalizationError>>()?
        };
        let terminator_metadata = target_operations::TargetOperationMetadata {
            work: if source_terminal.work.is_empty() {
                std::sync::Arc::clone(&empty_work)
            } else {
                std::sync::Arc::from(source_terminal.work.as_slice())
            },
            effect: source_terminal.effect,
            ownership: if source_terminal.ownership.is_empty() {
                std::sync::Arc::clone(&empty_ownership)
            } else {
                std::sync::Arc::from(source_terminal.ownership.as_slice())
            },
        };
        let stolen_terminator = result_transfer::steal_terminator_vectors(&mut block.terminator);
        let mut terminator = crate::preparation::legalization::control::project_parts(
            function.machine,
            block.block,
            &block.terminator,
            &terminator_metadata,
            &block.operations.rows[ordinary_count..],
            structural_parameters,
            obligation_facts,
            types,
        )?;
        if let Some(stolen) = stolen_terminator {
            result_transfer::restore_terminator_vectors(&mut terminator, stolen);
        }
        blocks.push(legalized_operations::LegalizedScalarBlock {
            id: block.block,
            parameters,
            structural_parameters: if source_block.structural_parameters.is_empty() {
                std::sync::Arc::clone(&empty_structural_params)
            } else {
                std::sync::Arc::from(source_block.structural_parameters.as_slice())
            },
            terminator,
        });
    }
    let scalar_params = function
        .scalar_parameters
        .iter()
        .enumerate()
        .map(|(position, parameter)| {
            Ok(legalized_operations::LegalizedScalarParameter {
                value: parameter.value,
                scalar_type: types
                    .scalar(parameter.scalar_type)
                    .ok_or_else(LegalizationError::custody)?,
                definition_site: optimization_unit::ValueDefinitionSite::FunctionParameter(
                    u32::try_from(position).map_err(LegalizationError::custody_with_cause)?,
                ),
                placement: parameter.placement.clone(),
            })
        })
        .collect::<Result<Vec<_>, LegalizationError>>()?;
    let structural = match function.structural_contract.take() {
        None => None,
        Some(contract) => {
            let params: &[target_operations::TargetStructuralParameter] =
                if let Some(abi) = &function.mixed_structural_scalar_abi {
                    &abi.structural_parameters
                } else {
                    &function.parameters
                };
            if params.len() != contract.parameters.len() {
                return Err(LegalizationError::custody());
            }
            Some(legalized_operations::LegalizedStructuralContract {
                structural_types: function.structural_types.clone(),
                parameters: contract
                    .parameters
                    .iter()
                    .zip(params)
                    .map(
                        |(semantic, target)| legalized_operations::LegalizedCallUnitParameter {
                            semantic: semantic.clone(),
                            target: target.clone(),
                        },
                    )
                    .collect(),
                structural_places: contract.places,
                entry_claims: contract.entry_claims,
                block_entry_claims: contract.block_entry_claims,
                published_service_ceiling: contract.published_service_ceiling,
                result: contract.result,
            })
        }
    };
    let mut legalized = legalized_operations::LegalizedScalarFunction {
        machine: function.machine,
        attachment: function.attachment,
        provenance: std::mem::take(&mut function.provenance),
        call_plan: function.call_plan.clone(),
        parameters: scalar_params,
        structural,
        entry_block: function.entry,
        blocks,
    };
    let eliminated = if rewrite_parameters {
        dominance.eliminate_on_slab(&mut columns, &mut legalized, Some(geometry.indexed()))
    } else {
        Vec::new()
    };
    Ok((columns.finish(legalized), eliminated, numeric_rows))
}

#[cfg(test)]
#[allow(dead_code)]
fn project_function_taking(
    target_meta: &TargetOperationPlan,
    evidence: crate::preparation::PreparationEvidence<'_>,
    types: &crate::preparation::native_geometry::ModuleTypes,
    geometry: &crate::preparation::native_geometry::NativeGeometry<'_>,
    function: &mut target_operations::TargetFunction,
    eliminate_invariant_block_parameters: bool,
    validation: Option<RosterValidation<'_>>,
    dominance: &mut invariant_block_parameters::CfgDominance,
) -> Result<ProjectedFunctionWithScalarSubstitutions, LegalizationError> {
    let blocks_mut = &mut function.graph.blocks;
    let obligation_facts = crate::preparation::legalization::obligations::ObligationFacts::new(
        evidence.accepted_obligation_facts,
        target_meta.inlined_origins_for(function.machine),
    );
    let rewrite_parameters = eliminate_invariant_block_parameters
        && blocks_mut.len() > 1
        && blocks_mut.iter().any(|block| {
            block.block != function.graph.entry
                && (!block.parameters.is_empty() || !block.structural_parameters.is_empty())
        });
    // Always stream instructions directly into `LegalizedSlab` so multi-block
    // functions never allocate intermediate AoS instruction vectors.
    let mut columns = legalized_operations::LegalizedSlab::with_capacity(
        blocks_mut.len(),
        blocks_mut.iter().map(|block| block.operations.len()).sum(),
    );
    columns.secret_values = function.secret_values.clone();
    let mut numeric_rows = Vec::new();
    let mut blocks = Vec::with_capacity(blocks_mut.len());
    for block in blocks_mut {
        if let Some(checks) = validation {
            checks
                .boundary_origins
                .check_block_terminator(function.machine, block)?;
        }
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
            if let Some(stolen) = stolen_result {
                result_transfer::restore_result_vectors(&mut projected.kind, stolen);
            }
            columns.push_owned(projected);
        }
        columns.finish_block();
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
        let mut terminator = crate::preparation::legalization::control::project(
            function.machine,
            block,
            function
                .structural_contract
                .as_ref()
                .map(|contract| contract.parameters.as_ref())
                .unwrap_or(&[]),
            obligation_facts,
            types,
        )?;
        if let Some(stolen) = stolen_terminator {
            result_transfer::restore_terminator_vectors(&mut terminator, stolen);
        }
        blocks.push(legalized_operations::LegalizedScalarBlock {
            id: block.block,
            parameters,
            structural_parameters: std::sync::Arc::clone(&block.structural_parameters),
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
    let eliminated = if rewrite_parameters {
        dominance.eliminate_on_slab(&mut columns, &mut legalized, Some(geometry.indexed()))
    } else {
        Vec::new()
    };
    Ok((columns.finish(legalized), eliminated, numeric_rows))
}

/// Ordinary legalization consumes only target execution and immutable judgments.
pub(crate) fn derive_target_function_rosters(
    target: &TargetOperationPlan,
    evidence: crate::preparation::PreparationEvidence<'_>,
    types: &crate::preparation::native_geometry::ModuleTypes,
    eliminate_invariant_block_parameters: bool,
) -> Result<SourceFunctionRosters, LegalizationError> {
    derive_target_function_rosters_validated::<legalized_operations::function_ranges::SingleRange>(
        target,
        evidence,
        types,
        eliminate_invariant_block_parameters,
        None,
    )
    .map(|(rosters, _)| rosters)
}

pub(crate) fn derive_target_function_rosters_validated<
    Workers: legalized_operations::function_ranges::FunctionRanges,
>(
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
    let parts = legalized_operations::function_ranges::map_ranges::<Workers, _>(
        target.functions.len(),
        |range| {
            let geometries = build_geometries_from(&catalogs, target.target)?;
            let mut dominance = invariant_block_parameters::CfgDominance::default();
            target.functions[range]
                .iter()
                .map(|function| {
                    let geometry = geometries
                        .get(
                            &function.graph.structural_types,
                            function.graph.structural_types.storage_inputs(),
                        )
                        .ok_or_else(LegalizationError::custody)?;
                    project_function_borrowed(
                        target,
                        evidence,
                        types,
                        geometry,
                        function,
                        eliminate_invariant_block_parameters,
                        validation,
                        &mut dominance,
                    )
                })
                .collect::<Result<Vec<_>, LegalizationError>>()
        },
    );
    let mut projected = Vec::with_capacity(target.functions.len());
    for part in parts {
        projected.extend(part?);
    }
    finalize_rosters(super::OperationUses::collect(target), projected)
}

/// The shared checks read only program metadata. Each worker supplies the
/// next target graph directly and owns its layout and dominance scratch.
pub(crate) struct ProjectionInputs<'a> {
    pub origins: crate::preparation::BoundaryOriginFacts<'a>,
    pub installed_interrupts: &'a provider_admission::AdmittedInstalledInterruptCohort,
    pub helpers:
        &'a provider_admission::installed_interrupt_helpers::PreparedInstalledInterruptHelpers,
    pub types: &'a crate::preparation::native_geometry::ModuleTypes,
    pub eliminate_invariants: bool,
}

pub(crate) struct Projection<'a> {
    target: &'a TargetOperationPlan,
    evidence: crate::preparation::PreparationEvidence<'a>,
    inputs: ProjectionInputs<'a>,
    interrupts: crate::preparation::installed_interrupts::TargetInterruptAuthorization<'a>,
    boundary_origins: super::scalar_graph::call_origin::BoundaryOriginValidation,
}

#[derive(Default)]
pub(crate) struct ProjectedRange {
    // Keep compact bodies until workers join. Dominance must finish
    // rewriting parameters before we freeze each instruction stream.
    functions: Vec<ProjectedFunctionWithScalarSubstitutions>,
    uses: super::OperationUseSummary,
    abis: Vec<legalized_operations::LegalizedFunctionAbi>,
}

pub(crate) struct RangeProjector<'a> {
    projection: &'a Projection<'a>,
    dominance: invariant_block_parameters::CfgDominance,
    pub output: ProjectedRange,
}

impl<'a> Projection<'a> {
    pub(crate) fn new(
        target: &'a TargetOperationPlan,
        evidence: crate::preparation::PreparationEvidence<'a>,
        inputs: ProjectionInputs<'a>,
    ) -> Result<Self, LegalizationError> {
        let interrupts =
            crate::preparation::installed_interrupts::TargetInterruptAuthorization::prepare(
                target,
                inputs.helpers,
                inputs.installed_interrupts,
            )?;
        let boundary_origins = super::scalar_graph::call_origin::BoundaryOriginValidation::prepare(
            target,
            inputs.origins,
        )?;
        Ok(Self {
            target,
            evidence,
            inputs,
            interrupts,
            boundary_origins,
        })
    }

    pub(crate) fn range(&self) -> RangeProjector<'_> {
        RangeProjector {
            projection: self,
            dominance: Default::default(),
            output: ProjectedRange::default(),
        }
    }

    pub(crate) fn finish(
        &self,
        ranges: Vec<ProjectedRange>,
    ) -> Result<(SourceFunctionRosters, super::FunctionAbis), LegalizationError> {
        let mut uses = super::OperationUseSummary::default();
        let mut projected = Vec::with_capacity(self.target.publication.functions().len());
        let mut abis = Vec::with_capacity(self.target.publication.functions().len());
        for range in ranges {
            abis.extend(range.abis);
            uses.installations.extend(range.uses.installations);
            uses.workers.extend(range.uses.workers);
            projected.extend(range.functions);
        }
        let (scalar_slabs, invariant_scalar_parameters, numeric_rows) = split_roster(projected);
        let rosters = SourceFunctionRosters {
            uses: uses.finish(),
            scalar_slabs,
            invariant_scalar_parameters,
        };
        let module = self.inputs.origins.module;
        super::scalar_graph::call_origin::validate_qualified_numeric_executions_with_rows(
            &module.interfaces.boundary_machines,
            Some(module),
            &numeric_rows,
        )?;
        let published = self.target.publication.functions();
        if published.len() != rosters.scalar_slabs.len()
            || published
                .iter()
                .zip(&rosters.scalar_slabs)
                .any(|(publication, function)| publication.machine != function.header().machine)
        {
            return Err(LegalizationError::InstructionMetadata {
                machine: None,
                operation: None,
                reason: "publication function roster differs from the target functions",
            });
        }
        let abis = super::finish_function_abis(&rosters.uses.workers, self.target, abis)?;
        Ok((rosters, abis))
    }
}

impl RangeProjector<'_> {
    /// Stream a freshly lowered pending function directly into `LegalizedSlab`
    /// and its closed `LegalizedFunctionAbi` without materializing an
    /// intermediate `TargetFunction` / `TargetControlBlock` graph.
    pub(crate) fn push_pending(
        &mut self,
        geometry: &crate::preparation::native_geometry::NativeGeometry<'_>,
        function: &mut crate::target_lowering::control_flow::LoweredPendingFunction,
        optimized: &optimization_unit::PsiOptimizationFunction,
        verified_input: Option<&verified_optimization_input::AdmittedLoweringFacts>,
    ) -> Result<(), LegalizationError> {
        let shared = self.projection;
        let checks = Some(RosterValidation {
            interrupts: &shared.interrupts,
            boundary_origins: &shared.boundary_origins,
        });
        let projected = project_pending_function(
            shared.target,
            shared.evidence,
            shared.inputs.types,
            geometry,
            function,
            optimized,
            shared.inputs.eliminate_invariants,
            checks,
            &mut self.output.uses,
            &mut self.dominance,
        )?;
        self.output.abis.push(super::close_pending_function_abi(
            function,
            verified_input,
            shared.inputs.types,
        )?);
        self.output.functions.push(projected);
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn push(
        &mut self,
        geometry: &crate::preparation::native_geometry::NativeGeometry<'_>,
        function: &mut target_operations::TargetFunction,
        retain_original: bool,
    ) -> Result<(), LegalizationError> {
        if retain_original {
            return self.push_retained(geometry, function);
        }
        self.output.uses.record(function);
        let shared = self.projection;
        let checks = Some(RosterValidation {
            interrupts: &shared.interrupts,
            boundary_origins: &shared.boundary_origins,
        });
        let projected = project_function_taking(
            shared.target,
            shared.evidence,
            shared.inputs.types,
            geometry,
            function,
            shared.inputs.eliminate_invariants,
            checks,
            &mut self.dominance,
        )?;
        self.output
            .abis
            .push(super::close_function_abi(function, shared.inputs.types)?);
        self.output.functions.push(projected);
        Ok(())
    }

    /// Archive the retained target function for independent correspondence validation.
    pub(crate) fn push_retained(
        &mut self,
        geometry: &crate::preparation::native_geometry::NativeGeometry<'_>,
        function: &target_operations::TargetFunction,
    ) -> Result<(), LegalizationError> {
        self.output.uses.record(function);
        let shared = self.projection;
        let checks = Some(RosterValidation {
            interrupts: &shared.interrupts,
            boundary_origins: &shared.boundary_origins,
        });
        let projected = project_function_borrowed(
            shared.target,
            shared.evidence,
            shared.inputs.types,
            geometry,
            function,
            shared.inputs.eliminate_invariants,
            checks,
            &mut self.dominance,
        )?;
        self.output
            .abis
            .push(super::close_function_abi(function, shared.inputs.types)?);
        self.output.functions.push(projected);
        Ok(())
    }
}

fn finalize_rosters(
    uses: super::OperationUses,
    projected: Vec<ProjectedFunctionWithScalarSubstitutions>,
) -> Result<
    (
        SourceFunctionRosters,
        Vec<crate::preparation::legalization::scalar_graph::call_origin::NumericExecutionRow>,
    ),
    LegalizationError,
> {
    let (scalar_slabs, invariant_scalar_parameters, numeric_rows) = split_roster(projected);
    Ok((
        SourceFunctionRosters {
            uses,
            scalar_slabs,
            invariant_scalar_parameters,
        },
        numeric_rows,
    ))
}

fn split_roster(
    projected: Vec<ProjectedFunctionWithScalarSubstitutions>,
) -> (
    Vec<LegalizedSlab>,
    Vec<InvariantScalarParameter>,
    Vec<crate::preparation::legalization::scalar_graph::call_origin::NumericExecutionRow>,
) {
    let mut invariant_scalar_parameters = Vec::new();
    let mut numeric_rows = Vec::new();
    let scalar_slabs = projected
        .into_iter()
        .map(|(function, eliminated, numeric)| {
            invariant_scalar_parameters.extend(eliminated);
            numeric_rows.extend(numeric);
            function
        })
        .collect();
    invariant_scalar_parameters.sort_unstable_by_key(|row| (row.machine, row.parameter));
    (scalar_slabs, invariant_scalar_parameters, numeric_rows)
}
