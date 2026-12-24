// Deterministically projects an `AbstractOperationPlan` into a bare `PsiOptimizationUnit` seed and its per-function `PsiOptimizationFunction` graphs without attaching admission authority.

use super::{
    AbstractFunction, AbstractOperation, AbstractOperationPlan, Arc, BlockId, EffectLink,
    InlineList, MachineId, ObligationId, OperationId, OptimizationBlock, OptimizationEdge,
    OptimizationFact, OptimizationNode, OptimizationUnitIdentity, OwnershipEvent, PlaceId,
    PsiOptimizationFunction, PsiOptimizationUnit, PsiProvenance, ScalarType,
    StructuralPlaceDeclaration, StructuralPlaceKind, TerminalRootServiceReach, ValueDefinition,
    ValueDefinitionSite, ValueId, ValueUse, WorkScheduleIdentity, WorkSettlement,
    recompute_psi_optimization_unit_identity,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizationUnitBuildError {
    MissingBlocks(MachineId),
    UnorderedBlock(MachineId, BlockId),
    UnorderedMachine(MachineId),
    NodeIndexOverflow(MachineId),
    ParameterIndexOverflow(MachineId),
}

impl std::fmt::Display for OptimizationUnitBuildError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "cannot construct canonical Psi optimization unit: {self:?}"
        )
    }
}

impl std::error::Error for OptimizationUnitBuildError {}

pub fn reconstruct_psi_optimization_unit_seed(
    plan: &AbstractOperationPlan,
    work_schedule: WorkScheduleIdentity,
) -> Result<PsiOptimizationUnit, OptimizationUnitBuildError> {
    reconstruct_psi_optimization_unit_with_inputs(plan, work_schedule, None, None, None)
}

pub fn reconstruct_psi_optimization_unit_with_inputs(
    plan: &AbstractOperationPlan,
    work_schedule: WorkScheduleIdentity,
    lowering_target: Option<&str>,
    scalar_values: Option<&[u8]>,
    scope_provider_closure: Option<[u8; 32]>,
) -> Result<PsiOptimizationUnit, OptimizationUnitBuildError> {
    let mut unit = build_psi_optimization_unit_unhashed(
        plan,
        work_schedule,
        lowering_target,
        scalar_values,
        scope_provider_closure,
        true,
    )?;
    unit.identity = recompute_psi_optimization_unit_identity(&unit);
    Ok(unit)
}

/// Reconstruct a `PsiOptimizationUnit` and immediately attach verified module
/// context, computing the canonical unit identity once instead of twice.
pub fn reconstruct_psi_optimization_unit_with_inputs_and_context(
    plan: &AbstractOperationPlan,
    work_schedule: WorkScheduleIdentity,
    lowering_target: Option<&str>,
    scalar_values: Option<&[u8]>,
    scope_provider_closure: Option<[u8; 32]>,
    module: &terminal_psi::TerminalModule,
) -> Result<PsiOptimizationUnit, Result<OptimizationUnitBuildError, MachineId>> {
    let mut unit = build_psi_optimization_unit_unhashed(
        plan,
        work_schedule,
        lowering_target,
        scalar_values,
        scope_provider_closure,
        false,
    )
    .map_err(Ok)?;
    super::attach_verified_module_context(&mut unit, module).map_err(Err)?;
    Ok(unit)
}

/// Like `reconstruct_psi_optimization_unit_with_inputs_and_context`, but hashes
/// each `AbstractFunction` first and then moves `function.blocks` (all
/// `AbstractOperation`s and block structural parameter declarations) directly
/// into the `PsiOptimizationUnit` with zero deep clones. Leaves `plan`
/// headers intact and `function.blocks` empty.
pub fn reconstruct_psi_optimization_unit_with_inputs_and_context_taking(
    plan: &mut AbstractOperationPlan,
    work_schedule: WorkScheduleIdentity,
    lowering_target: Option<&str>,
    scalar_values: Option<&[u8]>,
    scope_provider_closure: Option<[u8; 32]>,
    module: &terminal_psi::TerminalModule,
) -> Result<PsiOptimizationUnit, Result<OptimizationUnitBuildError, MachineId>> {
    let mut unit = build_psi_optimization_unit_unhashed_taking(
        plan,
        work_schedule,
        lowering_target,
        scalar_values,
        scope_provider_closure,
        false,
    )
    .map_err(Ok)?;
    super::attach_verified_module_context(&mut unit, module).map_err(Err)?;
    Ok(unit)
}

/// Rebuilds `plan.functions[i].blocks` from `unit.functions[i].blocks` for
/// functions whose blocks were moved into the unit. Only needed when an
/// optional consumer (such as acyclic inlining or audit retention) requires
/// populated `AbstractBlock` sequences on `plan`.
#[inline]
fn placeholder_operation() -> AbstractOperation {
    AbstractOperation::BooleanConstant {
        psi_operation: OperationId::new(1).expect("nonzero sentinel OperationId"),
        result: ValueId::new(1).expect("nonzero sentinel ValueId"),
        result_type: semantic_vocabulary::ScalarType::Boolean,
        value: false,
    }
}

/// Moves every `OptimizationNode::operation` out of `unit` into `plan` so
/// target-neutral abstract inlining mutates operations without cloning the
/// whole program. The caller MUST pair this with
/// [`refresh_functions_after_abstract_inlining_taking`] to restore unmodified
/// operations and move modified functions back into `unit`.
pub fn take_plan_blocks_for_inlining(
    plan: &mut AbstractOperationPlan,
    unit: &mut PsiOptimizationUnit,
) {
    assert_eq!(
        plan.functions.len(),
        unit.functions.rows.len(),
        "plan and unit function rosters must match when taking blocks for inlining"
    );
    for (target, source) in plan
        .functions
        .iter_mut()
        .zip(unit.functions.rows.iter_mut())
    {
        assert_eq!(
            target.machine, source.machine,
            "plan and unit machine order must match when taking blocks for inlining"
        );
        if !target.blocks.is_empty() || source.blocks.is_empty() {
            continue;
        }
        target.blocks = source
            .blocks
            .iter_mut()
            .map(|block| abstract_operations::AbstractBlock {
                block: block.id,
                structural_parameters: block.structural_parameters.clone(),
                parameters: block
                    .parameters
                    .iter()
                    .map(|parameter| abstract_operations::AbstractParameter {
                        value: parameter.value,
                        scalar_type: parameter.scalar_type,
                    })
                    .collect(),
                operations: block
                    .nodes
                    .iter_mut()
                    .map(|node| std::mem::replace(&mut node.operation, placeholder_operation()))
                    .collect(),
            })
            .collect();
    }
}

pub fn restore_plan_blocks(plan: &mut AbstractOperationPlan, unit: &PsiOptimizationUnit) {
    let restore = |(target, source): (&mut AbstractFunction, &PsiOptimizationFunction)| {
        if !target.blocks.is_empty() || source.blocks.is_empty() {
            return;
        }
        target.blocks = source
            .blocks
            .iter()
            .map(|block| abstract_operations::AbstractBlock {
                block: block.id,
                structural_parameters: block.structural_parameters.clone(),
                parameters: block
                    .parameters
                    .iter()
                    .map(|parameter| abstract_operations::AbstractParameter {
                        value: parameter.value,
                        scalar_type: parameter.scalar_type,
                    })
                    .collect(),
                operations: block
                    .nodes
                    .iter()
                    .map(|node| node.operation.clone())
                    .collect(),
            })
            .collect();
    };
    plan.functions
        .iter_mut()
        .zip(unit.functions.iter())
        .for_each(restore);
}

fn build_psi_optimization_unit_unhashed_taking(
    plan: &mut AbstractOperationPlan,
    work_schedule: WorkScheduleIdentity,
    lowering_target: Option<&str>,
    scalar_values: Option<&[u8]>,
    scope_provider_closure: Option<[u8; 32]>,
    include_structural_places: bool,
) -> Result<PsiOptimizationUnit, OptimizationUnitBuildError> {
    if let Some(pair) = plan
        .functions
        .windows(2)
        .find(|pair| pair[0].machine >= pair[1].machine)
    {
        return Err(OptimizationUnitBuildError::UnorderedMachine(
            pair[1].machine,
        ));
    }
    let pairs: Vec<(PsiOptimizationFunction, [u8; 32])> = plan
        .functions
        .iter_mut()
        .map(|function| {
            let digest = super::identity::unit_encoding::function_row_digest(function);
            let row = reconstruct_psi_optimization_function_seed_taking_inner(
                function,
                include_structural_places,
            )?;
            Ok((row, digest))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut functions = Vec::with_capacity(pairs.len());
    let mut row_digests = Vec::with_capacity(pairs.len());
    for (row, digest) in pairs {
        functions.push(row);
        row_digests.push(digest);
    }
    let row_digests = row_digests.into_boxed_slice();
    let digest = super::identity::unit_encoding::combine_function_digests(&row_digests);
    Ok(PsiOptimizationUnit {
        identity: OptimizationUnitIdentity::from_canonical_bytes(b"pending canonical content"),
        psi: plan.psi,
        work_schedule,
        scope_provider_closure,
        lowering_target: lowering_target.map(str::to_owned),
        scalar_values_digest: scalar_values.map(|bytes| {
            wire::digest_encoder::DomainDigestEncoder::content(
                b"omega.native-scalar-application-values.v1\0",
                bytes,
            )
        }),
        entry: plan.entry,
        structural_types: plan.structural_types.clone(),
        structural_domains: Arc::new([]),
        services: Arc::new([]),
        root_service_reach: TerminalRootServiceReach::default(),
        boundary_machines: plan.boundary_machines.clone(),
        provider_candidates: plan.provider_candidates.clone(),
        callables: plan.callables.clone(),
        accepted_obligation_facts: Vec::new(),
        identities: plan.identities.clone(),
        runtime_evidence: None,
        functions: super::OptimizationFunctions {
            rows: functions,
            row_digests,
            digest,
        },
    })
}

fn build_psi_optimization_unit_unhashed(
    plan: &AbstractOperationPlan,
    work_schedule: WorkScheduleIdentity,
    lowering_target: Option<&str>,
    scalar_values: Option<&[u8]>,
    scope_provider_closure: Option<[u8; 32]>,
    include_structural_places: bool,
) -> Result<PsiOptimizationUnit, OptimizationUnitBuildError> {
    if let Some(pair) = plan
        .functions
        .windows(2)
        .find(|pair| pair[0].machine >= pair[1].machine)
    {
        return Err(OptimizationUnitBuildError::UnorderedMachine(
            pair[1].machine,
        ));
    }
    let pairs: Vec<(PsiOptimizationFunction, [u8; 32])> = plan
        .functions
        .iter()
        .map(|function| {
            let row = reconstruct_psi_optimization_function_seed_inner(
                function,
                include_structural_places,
            )?;
            let digest = super::identity::unit_encoding::function_row_digest(function);
            Ok((row, digest))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut functions = Vec::with_capacity(pairs.len());
    let mut row_digests = Vec::with_capacity(pairs.len());
    for (row, digest) in pairs {
        functions.push(row);
        row_digests.push(digest);
    }
    let row_digests = row_digests.into_boxed_slice();
    let digest = super::identity::unit_encoding::combine_function_digests(&row_digests);
    // Placeholder identity replaced by caller or `attach_verified_module_context`.
    Ok(PsiOptimizationUnit {
        identity: OptimizationUnitIdentity::from_canonical_bytes(b"pending canonical content"),
        psi: plan.psi,
        work_schedule,
        scope_provider_closure,
        lowering_target: lowering_target.map(str::to_owned),
        scalar_values_digest: scalar_values.map(|bytes| {
            wire::digest_encoder::DomainDigestEncoder::content(
                b"omega.native-scalar-application-values.v1\0",
                bytes,
            )
        }),
        entry: plan.entry,
        structural_types: plan.structural_types.clone(),
        structural_domains: Arc::new([]),
        services: Arc::new([]),
        root_service_reach: TerminalRootServiceReach::default(),
        boundary_machines: plan.boundary_machines.clone(),
        provider_candidates: plan.provider_candidates.clone(),
        callables: plan.callables.clone(),
        accepted_obligation_facts: Vec::new(),
        identities: plan.identities.clone(),
        runtime_evidence: None,
        functions: super::OptimizationFunctions {
            rows: functions,
            row_digests,
            digest,
        },
    })
}

pub fn reconstruct_psi_optimization_function_seed(
    function: &AbstractFunction,
) -> Result<PsiOptimizationFunction, OptimizationUnitBuildError> {
    reconstruct_psi_optimization_function_seed_inner(function, true)
}

fn reconstruct_psi_optimization_function_seed_inner(
    function: &AbstractFunction,
    include_structural_places: bool,
) -> Result<PsiOptimizationFunction, OptimizationUnitBuildError> {
    if function.blocks.is_empty() {
        return Err(OptimizationUnitBuildError::MissingBlocks(function.machine));
    }
    let mut previous_block = None;
    let mut block_structural_param_count = 0usize;
    let mut operation_count = 0usize;
    for entry in &function.blocks {
        if previous_block.is_some_and(|previous| previous >= entry.block) {
            return Err(OptimizationUnitBuildError::UnorderedBlock(
                function.machine,
                entry.block,
            ));
        }
        previous_block = Some(entry.block);
        block_structural_param_count += entry.structural_parameters.len();
        operation_count += entry.operations.len();
    }

    let parameters = function
        .parameters
        .iter()
        .enumerate()
        .map(|(position, parameter)| {
            Ok(ValueDefinition {
                value: parameter.value,
                scalar_type: parameter.scalar_type,
                site: ValueDefinitionSite::FunctionParameter(u32::try_from(position).map_err(
                    |_| OptimizationUnitBuildError::ParameterIndexOverflow(function.machine),
                )?),
            })
        })
        .collect::<Result<Vec<_>, _>>()?;

    let mut facts = Vec::new();
    let result_count = usize::from(function.result.structural().is_some());
    let mut structural_places = if include_structural_places {
        let mut places = Vec::with_capacity(
            function.structural_parameters.len() + result_count + block_structural_param_count,
        );
        places.extend(function.structural_parameters.iter().map(|parameter| {
            StructuralPlaceDeclaration {
                id: parameter.place,
                kind: StructuralPlaceKind::Parameter {
                    position: parameter.position,
                },
            }
        }));
        if let Some(result) = function.result.structural() {
            places.push(StructuralPlaceDeclaration {
                id: result.place,
                kind: StructuralPlaceKind::Result,
            });
        }
        places
    } else {
        Vec::new()
    };
    let mut declared_places = Vec::with_capacity(
        function.structural_parameters.len()
            + function.entry_claims.len()
            + result_count
            + block_structural_param_count
            + operation_count,
    );
    declared_places.extend(
        function
            .structural_parameters
            .iter()
            .map(|parameter| parameter.place),
    );
    declared_places.extend(function.entry_claims.iter().map(|claim| claim.input));
    if let Some(result) = function.result.structural() {
        declared_places.push(result.place);
    }
    // Assign strictly sequential effect tokens across blocks and nodes in
    // linear order so each node's output token feeds the next node's input.
    let mut effect_token = 0u64;
    for entry in &function.blocks {
        for parameter in &entry.structural_parameters {
            if include_structural_places {
                structural_places.push(StructuralPlaceDeclaration {
                    id: parameter.place,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: entry.block,
                        position: parameter.position,
                    },
                });
            }
            declared_places.push(parameter.place);
        }
    }
    let mut scratch_uses = Vec::new();
    let mut blocks = Vec::with_capacity(function.blocks.len());
    for entry in &function.blocks {
        let block_parameter_rows = entry
            .parameters
            .iter()
            .enumerate()
            .map(|(position, parameter)| {
                Ok(ValueDefinition {
                    value: parameter.value,
                    scalar_type: parameter.scalar_type,
                    site: ValueDefinitionSite::BlockParameter {
                        block: entry.block,
                        position: u32::try_from(position).map_err(|_| {
                            OptimizationUnitBuildError::ParameterIndexOverflow(function.machine)
                        })?,
                    },
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut nodes = Vec::with_capacity(entry.operations.len());
        for (local_index, operation) in entry.operations.iter().enumerate() {
            let node = u32::try_from(local_index)
                .map_err(|_| OptimizationUnitBuildError::NodeIndexOverflow(function.machine))?;
            let provenance = operation_node_provenance(operation);
            let work = provenance.map_ref(|&site| WorkSettlement { site, units: 1 });
            let definitions = InlineList::from_option(operation_definition(operation).map(
                |(value, scalar_type)| ValueDefinition {
                    value,
                    scalar_type,
                    site: ValueDefinitionSite::Node {
                        block: entry.block,
                        node,
                    },
                },
            ));
            scratch_uses.clear();
            for_each_operation_use(operation, |value| {
                scratch_uses.push(ValueUse {
                    value,
                    block: entry.block,
                    node,
                });
            });
            let uses = InlineList::from_slice_cloned(&scratch_uses);
            collect_places(operation, &mut declared_places);
            if include_structural_places {
                collect_operation_structural_places(operation, &mut structural_places);
            }
            collect_fact(operation, &mut facts);
            let ownership = operation_ownership(operation);
            let successors = operation_edges(operation);
            nodes.push(OptimizationNode {
                operation: operation.clone(),
                provenance,
                work,
                effect: EffectLink {
                    input: effect_token,
                    output: effect_token + 1,
                },
                definitions,
                uses,
                successors,
                ownership,
            });
            effect_token += 1;
        }
        blocks.push(OptimizationBlock {
            structural_parameters: entry.structural_parameters.clone(),
            id: entry.block,
            parameters: block_parameter_rows,
            nodes,
        });
    }

    super::structural_places::sort_and_dedup_strict(&mut declared_places);
    let mut entry_claims = function
        .entry_claims
        .iter()
        .map(|claim| claim.claim)
        .collect::<Vec<_>>();
    super::structural_places::sort_and_dedup_strict(&mut entry_claims);

    Ok(PsiOptimizationFunction {
        machine: function.machine,
        attachment: function.attachment,
        entry: function.entry,
        parameters,
        structural_parameters: function.structural_parameters.clone(),
        structural_places,
        result: function.result.clone(),
        declared_places,
        entry_claim_declarations: function.entry_claims.clone(),
        block_entry_claims: function.block_entry_claims.clone(),
        content_entry_claims: Vec::new(),
        verified_contract: None,
        evidence_contract_lanes: Vec::new(),
        entry_claims,
        published_service_ceiling: function.published_service_ceiling.clone(),
        declared_service_reach: Vec::new(),
        facts,
        blocks,
    })
}

pub fn reconstruct_psi_optimization_function_seed_taking(
    function: &mut AbstractFunction,
) -> Result<PsiOptimizationFunction, OptimizationUnitBuildError> {
    reconstruct_psi_optimization_function_seed_taking_inner(function, true)
}

fn reconstruct_psi_optimization_function_seed_taking_inner(
    function: &mut AbstractFunction,
    include_structural_places: bool,
) -> Result<PsiOptimizationFunction, OptimizationUnitBuildError> {
    if function.blocks.is_empty() {
        return Err(OptimizationUnitBuildError::MissingBlocks(function.machine));
    }
    let mut previous_block = None;
    let mut block_structural_param_count = 0usize;
    let mut operation_count = 0usize;
    for entry in &function.blocks {
        if let Some(previous) = previous_block
            && entry.block <= previous
        {
            return Err(OptimizationUnitBuildError::UnorderedBlock(
                function.machine,
                entry.block,
            ));
        }
        previous_block = Some(entry.block);
        block_structural_param_count += entry.structural_parameters.len();
        operation_count += entry.operations.len();
    }

    let parameters = function
        .parameters
        .iter()
        .enumerate()
        .map(|(position, parameter)| {
            Ok(ValueDefinition {
                value: parameter.value,
                scalar_type: parameter.scalar_type,
                site: ValueDefinitionSite::FunctionParameter(u32::try_from(position).map_err(
                    |_| OptimizationUnitBuildError::ParameterIndexOverflow(function.machine),
                )?),
            })
        })
        .collect::<Result<Vec<_>, _>>()?;

    let mut facts = Vec::new();
    let result_count = usize::from(function.result.structural().is_some());
    let mut structural_places = if include_structural_places {
        let mut places = Vec::with_capacity(
            function.structural_parameters.len() + result_count + block_structural_param_count,
        );
        places.extend(function.structural_parameters.iter().map(|parameter| {
            StructuralPlaceDeclaration {
                id: parameter.place,
                kind: StructuralPlaceKind::Parameter {
                    position: parameter.position,
                },
            }
        }));
        if let Some(result) = function.result.structural() {
            places.push(StructuralPlaceDeclaration {
                id: result.place,
                kind: StructuralPlaceKind::Result,
            });
        }
        places
    } else {
        Vec::new()
    };
    let mut declared_places = Vec::with_capacity(
        function.structural_parameters.len()
            + function.entry_claims.len()
            + result_count
            + block_structural_param_count
            + operation_count,
    );
    declared_places.extend(
        function
            .structural_parameters
            .iter()
            .map(|parameter| parameter.place),
    );
    declared_places.extend(function.entry_claims.iter().map(|claim| claim.input));
    if let Some(result) = function.result.structural() {
        declared_places.push(result.place);
    }
    let mut effect_token = 0u64;
    let source_blocks = std::mem::take(&mut function.blocks);
    for entry in &source_blocks {
        for parameter in &entry.structural_parameters {
            if include_structural_places {
                structural_places.push(StructuralPlaceDeclaration {
                    id: parameter.place,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: entry.block,
                        position: parameter.position,
                    },
                });
            }
            declared_places.push(parameter.place);
        }
    }
    let mut scratch_uses = Vec::new();
    let mut blocks = Vec::with_capacity(source_blocks.len());
    for entry in source_blocks {
        let block_id = entry.block;
        let block_parameter_rows = entry
            .parameters
            .iter()
            .enumerate()
            .map(|(position, parameter)| {
                Ok(ValueDefinition {
                    value: parameter.value,
                    scalar_type: parameter.scalar_type,
                    site: ValueDefinitionSite::BlockParameter {
                        block: block_id,
                        position: u32::try_from(position).map_err(|_| {
                            OptimizationUnitBuildError::ParameterIndexOverflow(function.machine)
                        })?,
                    },
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut nodes = Vec::with_capacity(entry.operations.len());
        for (local_index, operation) in entry.operations.into_iter().enumerate() {
            let node = u32::try_from(local_index)
                .map_err(|_| OptimizationUnitBuildError::NodeIndexOverflow(function.machine))?;
            let provenance = operation_node_provenance(&operation);
            let work = provenance.map_ref(|&site| WorkSettlement { site, units: 1 });
            let definitions = InlineList::from_option(operation_definition(&operation).map(
                |(value, scalar_type)| ValueDefinition {
                    value,
                    scalar_type,
                    site: ValueDefinitionSite::Node {
                        block: block_id,
                        node,
                    },
                },
            ));
            scratch_uses.clear();
            for_each_operation_use(&operation, |value| {
                scratch_uses.push(ValueUse {
                    value,
                    block: block_id,
                    node,
                });
            });
            let uses = InlineList::from_slice_cloned(&scratch_uses);
            collect_places(&operation, &mut declared_places);
            if include_structural_places {
                collect_operation_structural_places(&operation, &mut structural_places);
            }
            collect_fact(&operation, &mut facts);
            let ownership = operation_ownership(&operation);
            let successors = operation_edges(&operation);
            nodes.push(OptimizationNode {
                operation,
                provenance,
                work,
                effect: EffectLink {
                    input: effect_token,
                    output: effect_token + 1,
                },
                definitions,
                uses,
                successors,
                ownership,
            });
            effect_token += 1;
        }
        blocks.push(OptimizationBlock {
            structural_parameters: entry.structural_parameters,
            id: block_id,
            parameters: block_parameter_rows,
            nodes,
        });
    }

    super::structural_places::sort_and_dedup_strict(&mut declared_places);
    let mut entry_claims = function
        .entry_claims
        .iter()
        .map(|claim| claim.claim)
        .collect::<Vec<_>>();
    super::structural_places::sort_and_dedup_strict(&mut entry_claims);

    Ok(PsiOptimizationFunction {
        machine: function.machine,
        attachment: function.attachment,
        entry: function.entry,
        parameters,
        structural_parameters: function.structural_parameters.clone(),
        structural_places,
        result: function.result.clone(),
        declared_places,
        entry_claim_declarations: function.entry_claims.clone(),
        block_entry_claims: function.block_entry_claims.clone(),
        content_entry_claims: Vec::new(),
        verified_contract: None,
        evidence_contract_lanes: Vec::new(),
        entry_claims,
        published_service_ceiling: function.published_service_ceiling.clone(),
        declared_service_reach: Vec::new(),
        facts,
        blocks,
    })
}

pub(super) fn operation_edges(operation: &AbstractOperation) -> Box<[OptimizationEdge]> {
    use AbstractOperation as O;
    match operation {
        O::Jump {
            psi_edge,
            target,
            bindings,
            structural_bindings,
            cleanup_actions,
        } => Box::new([edge(
            *psi_edge,
            *target,
            bindings,
            structural_bindings,
            cleanup_actions,
        )]),
        O::Conditional {
            when_true,
            when_false,
            ..
        } => Box::new([
            edge(
                when_true.psi_edge,
                when_true.target,
                &when_true.bindings,
                &when_true.structural_bindings,
                &when_true.cleanup_actions,
            ),
            edge(
                when_false.psi_edge,
                when_false.target,
                &when_false.bindings,
                &when_false.structural_bindings,
                &when_false.cleanup_actions,
            ),
        ]),
        O::StructuralCase { cases, .. } => cases
            .iter()
            .map(|case| {
                edge(
                    case.psi_edge,
                    case.target,
                    &[],
                    &case.structural_bindings,
                    &case.cleanup_actions,
                )
            })
            .collect(),
        O::EstablishActivationClaim { .. }
        | O::ReleaseActivationClaim { .. }
        | O::SplitActivationClaim { .. }
        | O::MergeActivationClaim { .. }
        | O::EstablishNativeCodeLayout { .. }
        | O::MachineAddress { .. }
        | O::ActivateTaskRegister { .. }
        | O::ReloadSegmentDescriptors { .. }
        | O::ReadSegmentSelector { .. }
        | O::ReadTaskRegister { .. }
        | O::GlobalDescriptorTable { .. }
        | O::FxState { .. }
        | O::ObserveStorageLocation { .. }
        | O::EstablishScalarArray { .. }
        | O::EstablishStructuralArray { .. }
        | O::EstablishPrimitiveLocal { .. }
        | O::PrimitiveLocalStore { .. }
        | O::PrimitiveScalarRead { .. }
        | O::StructuralCaseMembership { .. }
        | O::ByteSequenceSubslice { .. }
        | O::ByteSequenceRead { .. }
        | O::ByteSequencePredicate { .. }
        | O::ByteSequenceEqual { .. }
        | O::ByteSequenceWrite { .. }
        | O::StructuralByteSequenceFieldByteStore { .. }
        | O::ByteSequenceStore { .. }
        | O::StructuralByteSequenceFieldStore { .. }
        | O::StructuralByteViewFieldStore { .. }
        | O::StructuralByteSequenceFieldRead { .. }
        | O::StructuralByteSequenceFieldLength { .. }
        | O::ByteSequenceLength { .. }
        | O::EstablishElementView { .. }
        | O::ElementViewLength { .. }
        | O::ElementViewRead { .. }
        | O::ElementViewWrite { .. }
        | O::ElementViewSubslice { .. }
        | O::ElementViewFixedArray { .. }
        | O::WriteOnlyPrimitiveStore { .. }
        | O::StructuralScalarFieldStore { .. }
        | O::MoveStructuralField { .. }
        | O::MoveStructuralValue { .. }
        | O::DecomposeStructuralValue { .. }
        | O::TransformContent { .. }
        | O::PackedIntegerUnary { .. }
        | O::PackedIntegerBinary { .. }
        | O::PackedFloatUnary { .. }
        | O::PackedFloatBinary { .. }
        | O::PackedIntegerTernary { .. }
        | O::PackedFloatTernary { .. }
        | O::StructuralLeafCopy { .. }
        | O::StoreStructuralField { .. }
        | O::AtomicEvent { .. }
        | O::EstablishCase { .. }
        | O::EstablishByteSequenceConcatenation { .. }
        | O::EstablishByteSequenceLiteral { .. }
        | O::EstablishTrivialAffineLocal { .. }
        | O::EstablishZeroedStructural { .. }
        | O::EstablishStructuralLocal { .. }
        | O::EstablishRecord { .. }
        | O::CallStructural { .. }
        | O::SelectMachine { .. }
        | O::BoundaryCall { .. }
        | O::PortWrite { .. }
        | O::RegisterAccess { .. }
        | O::Call { .. }
        | O::IntegerConstant { .. }
        | O::IeeeFloatConstant { .. }
        | O::FloatResultPolicy { .. }
        | O::NearestIeeeFloatFusedMultiplyAdd { .. }
        | O::IeeeFloatCompare { .. }
        | O::BooleanConstant { .. }
        | O::StructuralScalarFieldRead { .. }
        | O::BooleanNot { .. }
        | O::BooleanEqual { .. }
        | O::IntegerEqual { .. }
        | O::IntegerLessThan { .. }
        | O::IntegerLessOrEqual { .. }
        | O::IntegerBitwiseNot { .. }
        | O::IntegerBitOp { .. }
        | O::IntegerWiden { .. }
        | O::IntegerExactCast { .. }
        | O::ScalarRepresentationView { .. }
        | O::IntegerBitwiseAnd { .. }
        | O::IntegerBitwiseOr { .. }
        | O::IntegerBitwiseXor { .. }
        | O::IntegerShift { .. }
        | O::IntegerArithmetic { .. }
        | O::TrappingInteger { .. }
        | O::Return { .. }
        | O::ReturnUnit { .. }
        | O::ReturnStructural { .. }
        | O::EstablishAccessReference { .. }
        | O::BorrowAt { .. }
        | O::UpgradeMutability { .. }
        | O::EstablishReference { .. }
        | O::ReleaseReference { .. }
        | O::EliminateEmpty { .. }
        | O::InvokeNoNormal { .. }
        | O::ExternalCompletion { .. }
        | O::Crash { .. }
        | O::PrivilegeExit { .. } => Box::new([]),
    }
}

/// Every edge settles one unit of work at its own Psi edge.
fn edge(
    psi_edge: semantic_vocabulary::EdgeId,
    target: BlockId,
    bindings: &[abstract_operations::ValueBinding],
    structural_bindings: &[abstract_operations::AbstractStructuralBinding],
    cleanup_actions: &[terminal_psi::TerminalAffineCleanupAction],
) -> OptimizationEdge {
    OptimizationEdge {
        structural_bindings: structural_bindings.to_vec(),
        psi_edge,
        target,
        bindings: bindings.to_vec(),
        cleanup_actions: cleanup_actions.to_vec(),
        provenance: InlineList::One(PsiProvenance::Edge(psi_edge)),
        work: InlineList::One(WorkSettlement {
            site: PsiProvenance::Edge(psi_edge),
            units: 1,
        }),
    }
}

use abstract_operations::element_view_read_write_pair_pattern;

/// Appends the facts one operation contributes to its function's fact index.
/// Construction and the unit validator both build the index with this, so the
/// validator cannot accept or refuse a different set of obligations.
pub fn collect_fact(operation: &AbstractOperation, facts: &mut Vec<OptimizationFact>) {
    if let Some((obligation, support)) = operation_obligation(operation) {
        facts.push(OptimizationFact::OperationObligationReference {
            obligation,
            support,
        });
    }
    if let Some(support) = operation.psi_operation() {
        operation.for_each_runtime_index(|_, obligation| {
            facts.push(OptimizationFact::OperationObligationReference {
                obligation,
                support,
            });
        });
    }
    match operation {
        abstract_operations::establish_record_or_case_pattern!(psi_operation, fields, ..) => {
            facts.extend(fields.iter().filter_map(|initializer| {
                let terminal_psi::RecordFieldValue::Scalar {
                    range_obligation, ..
                } = &initializer.value
                else {
                    return None;
                };
                range_obligation.map(
                    |obligation| OptimizationFact::OperationObligationReference {
                        obligation,
                        support: *psi_operation,
                    },
                )
            }));
        }

        AbstractOperation::BooleanConstant {
            psi_operation,
            result,
            value,
            ..
        } => facts.push(OptimizationFact::BooleanConstant {
            value: *result,
            constant: *value,
            support: *psi_operation,
        }),
        AbstractOperation::IntegerConstant {
            psi_operation,
            result,
            value,
            ..
        } => facts.push(OptimizationFact::IntegerConstant {
            value: *result,
            constant: *value,
            support: *psi_operation,
        }),
        abstract_operations::AbstractOperation::EstablishActivationClaim { .. }
        | abstract_operations::AbstractOperation::ReleaseActivationClaim { .. }
        | abstract_operations::AbstractOperation::SplitActivationClaim { .. }
        | abstract_operations::AbstractOperation::MergeActivationClaim { .. }
        | abstract_operations::AbstractOperation::EstablishNativeCodeLayout { .. }
        | abstract_operations::AbstractOperation::MachineAddress { .. }
        | abstract_operations::AbstractOperation::ActivateTaskRegister { .. }
        | abstract_operations::AbstractOperation::ReloadSegmentDescriptors { .. }
        | abstract_operations::AbstractOperation::ReadSegmentSelector { .. }
        | abstract_operations::AbstractOperation::ReadTaskRegister { .. }
        | abstract_operations::AbstractOperation::GlobalDescriptorTable { .. }
        | abstract_operations::AbstractOperation::FxState { .. }
        | abstract_operations::AbstractOperation::ObserveStorageLocation { .. }
        | abstract_operations::AbstractOperation::EstablishScalarArray { .. }
        | abstract_operations::AbstractOperation::EstablishStructuralArray { .. }
        | abstract_operations::AbstractOperation::EstablishPrimitiveLocal { .. }
        | abstract_operations::AbstractOperation::PrimitiveLocalStore { .. }
        | abstract_operations::AbstractOperation::PrimitiveScalarRead { .. }
        | abstract_operations::AbstractOperation::StructuralCaseMembership { .. }
        | abstract_operations::AbstractOperation::ByteSequenceSubslice { .. }
        | abstract_operations::AbstractOperation::ByteSequenceRead { .. }
        | abstract_operations::AbstractOperation::ByteSequencePredicate { .. }
        | abstract_operations::AbstractOperation::ByteSequenceEqual { .. }
        | abstract_operations::AbstractOperation::ByteSequenceWrite { .. }
        | abstract_operations::AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
        | abstract_operations::AbstractOperation::ByteSequenceStore { .. }
        | abstract_operations::AbstractOperation::StructuralByteSequenceFieldStore { .. }
        | abstract_operations::AbstractOperation::StructuralByteViewFieldStore { .. }
        | abstract_operations::AbstractOperation::StructuralByteSequenceFieldRead { .. }
        | abstract_operations::AbstractOperation::StructuralByteSequenceFieldLength { .. }
        | abstract_operations::AbstractOperation::ByteSequenceLength { .. }
        | abstract_operations::AbstractOperation::EstablishElementView { .. }
        | abstract_operations::AbstractOperation::ElementViewLength { .. }
        | abstract_operations::AbstractOperation::ElementViewRead { .. }
        | abstract_operations::AbstractOperation::ElementViewWrite { .. }
        | abstract_operations::AbstractOperation::ElementViewSubslice { .. }
        | abstract_operations::AbstractOperation::ElementViewFixedArray { .. }
        | abstract_operations::AbstractOperation::WriteOnlyPrimitiveStore { .. }
        | abstract_operations::AbstractOperation::StructuralScalarFieldStore { .. }
        | abstract_operations::AbstractOperation::MoveStructuralField { .. }
        | abstract_operations::AbstractOperation::MoveStructuralValue { .. }
        | abstract_operations::AbstractOperation::DecomposeStructuralValue { .. }
        | abstract_operations::AbstractOperation::TransformContent { .. }
        | abstract_operations::AbstractOperation::PackedIntegerUnary { .. }
        | abstract_operations::AbstractOperation::PackedIntegerBinary { .. }
        | abstract_operations::AbstractOperation::PackedFloatUnary { .. }
        | abstract_operations::AbstractOperation::PackedFloatBinary { .. }
        | abstract_operations::AbstractOperation::PackedIntegerTernary { .. }
        | abstract_operations::AbstractOperation::PackedFloatTernary { .. }
        | abstract_operations::AbstractOperation::StructuralLeafCopy { .. }
        | abstract_operations::AbstractOperation::StoreStructuralField { .. }
        | abstract_operations::AbstractOperation::AtomicEvent { .. }
        | abstract_operations::AbstractOperation::EstablishByteSequenceConcatenation { .. }
        | abstract_operations::AbstractOperation::EstablishByteSequenceLiteral { .. }
        | abstract_operations::AbstractOperation::EstablishTrivialAffineLocal { .. }
        | abstract_operations::AbstractOperation::EstablishZeroedStructural { .. }
        | abstract_operations::AbstractOperation::EstablishStructuralLocal { .. }
        | abstract_operations::AbstractOperation::CallStructural { .. }
        | abstract_operations::AbstractOperation::SelectMachine { .. }
        | abstract_operations::AbstractOperation::BoundaryCall { .. }
        | abstract_operations::AbstractOperation::PortWrite { .. }
        | abstract_operations::AbstractOperation::RegisterAccess { .. }
        | abstract_operations::AbstractOperation::Call { .. }
        | abstract_operations::AbstractOperation::IeeeFloatConstant { .. }
        | abstract_operations::AbstractOperation::FloatResultPolicy { .. }
        | abstract_operations::AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
        | abstract_operations::AbstractOperation::IeeeFloatCompare { .. }
        | abstract_operations::AbstractOperation::StructuralScalarFieldRead { .. }
        | abstract_operations::AbstractOperation::BooleanNot { .. }
        | abstract_operations::AbstractOperation::BooleanEqual { .. }
        | abstract_operations::AbstractOperation::IntegerEqual { .. }
        | abstract_operations::AbstractOperation::IntegerLessThan { .. }
        | abstract_operations::AbstractOperation::IntegerLessOrEqual { .. }
        | abstract_operations::AbstractOperation::IntegerBitwiseNot { .. }
        | abstract_operations::AbstractOperation::IntegerBitOp { .. }
        | abstract_operations::AbstractOperation::IntegerWiden { .. }
        | abstract_operations::AbstractOperation::IntegerExactCast { .. }
        | abstract_operations::AbstractOperation::ScalarRepresentationView { .. }
        | abstract_operations::AbstractOperation::IntegerBitwiseAnd { .. }
        | abstract_operations::AbstractOperation::IntegerBitwiseOr { .. }
        | abstract_operations::AbstractOperation::IntegerBitwiseXor { .. }
        | abstract_operations::AbstractOperation::IntegerShift { .. }
        | abstract_operations::AbstractOperation::IntegerArithmetic { .. }
        | abstract_operations::AbstractOperation::TrappingInteger { .. }
        | abstract_operations::AbstractOperation::Jump { .. }
        | abstract_operations::AbstractOperation::Conditional { .. }
        | abstract_operations::AbstractOperation::StructuralCase { .. }
        | abstract_operations::AbstractOperation::Return { .. }
        | abstract_operations::AbstractOperation::ReturnUnit { .. }
        | abstract_operations::AbstractOperation::ReturnStructural { .. }
        | abstract_operations::AbstractOperation::EstablishAccessReference { .. }
        | abstract_operations::AbstractOperation::BorrowAt { .. }
        | abstract_operations::AbstractOperation::UpgradeMutability { .. }
        | abstract_operations::AbstractOperation::EstablishReference { .. }
        | abstract_operations::AbstractOperation::ReleaseReference { .. }
        | abstract_operations::AbstractOperation::EliminateEmpty { .. }
        | abstract_operations::AbstractOperation::InvokeNoNormal { .. }
        | abstract_operations::AbstractOperation::ExternalCompletion { .. }
        | abstract_operations::AbstractOperation::Crash { .. }
        | abstract_operations::AbstractOperation::PrivilegeExit { .. } => {}
    }
}

fn operation_obligation(operation: &AbstractOperation) -> Option<(ObligationId, OperationId)> {
    use AbstractOperation as O;
    match operation {
        O::EstablishPrimitiveLocal {
            psi_operation,
            range_obligation: Some(obligation),
            ..
        }
        | O::WriteOnlyPrimitiveStore {
            psi_operation,
            range_obligation: Some(obligation),
            ..
        }
        | O::StructuralScalarFieldStore {
            psi_operation,
            range_obligation: Some(obligation),
            ..
        }
        | O::AtomicEvent {
            psi_operation,
            resident_obligation: Some(obligation),
            ..
        }
        | O::StructuralByteViewFieldStore {
            psi_operation,
            predicate_obligation: Some(obligation),
            ..
        }
        | O::EstablishByteSequenceConcatenation {
            psi_operation,
            capacity_obligation: obligation,
            ..
        }
        | O::ByteSequenceSubslice {
            psi_operation,
            obligation,
            ..
        }
        | O::ByteSequenceWrite {
            psi_operation,
            obligation,
            ..
        }
        | abstract_operations::byte_sequence_store_pair_pattern!(psi_operation, obligation, ..)
        | O::StructuralByteSequenceFieldByteStore {
            psi_operation,
            obligation,
            ..
        }
        | abstract_operations::byte_read_or_field_read_pattern!(psi_operation, obligation, ..)
        | O::ElementViewSubslice {
            psi_operation,
            obligation,
            ..
        }
        | O::EstablishReference {
            psi_operation,
            storage:
                Some(terminal_psi::ReferenceStorageView {
                    window_end: Some((_, obligation)),
                    ..
                }),
            ..
        }
        | O::ElementViewFixedArray {
            psi_operation,
            obligation,
            ..
        }
        | O::EstablishElementView {
            psi_operation,
            region:
                terminal_psi::ElementViewRegion::RepresentationBytes { obligation, .. }
                | terminal_psi::ElementViewRegion::WholeRepresentation { obligation, .. },
            ..
        }
        | element_view_read_write_pair_pattern!(psi_operation, obligation, ..)
        | O::IntegerExactCast {
            psi_operation,
            obligation,
            ..
        } => Some((*obligation, *psi_operation)),
        O::IntegerShift {
            psi_operation,
            policy,
            ..
        } => policy
            .obligation()
            .map(|obligation| (obligation, *psi_operation)),
        O::IntegerArithmetic {
            psi_operation,
            arithmetic,
            ..
        } => arithmetic
            .obligation()
            .map(|obligation| (obligation, *psi_operation)),
        O::EstablishActivationClaim { .. }
        | O::ReleaseActivationClaim { .. }
        | O::SplitActivationClaim { .. }
        | O::MergeActivationClaim { .. }
        | O::EstablishNativeCodeLayout { .. }
        | O::MachineAddress { .. }
        | O::ActivateTaskRegister { .. }
        | O::ReloadSegmentDescriptors { .. }
        | O::ReadSegmentSelector { .. }
        | O::ReadTaskRegister { .. }
        | O::GlobalDescriptorTable { .. }
        | O::FxState { .. }
        | O::ObserveStorageLocation { .. }
        | O::EstablishScalarArray { .. }
        | O::EstablishStructuralArray { .. }
        | O::EstablishPrimitiveLocal { .. }
        | O::PrimitiveLocalStore { .. }
        | O::PrimitiveScalarRead { .. }
        | O::StructuralCaseMembership { .. }
        | O::ByteSequencePredicate { .. }
        | O::ByteSequenceEqual { .. }
        | O::StructuralByteViewFieldStore { .. }
        | O::StructuralByteSequenceFieldLength { .. }
        | O::ByteSequenceLength { .. }
        | O::EstablishElementView { .. }
        | O::ElementViewLength { .. }
        | O::WriteOnlyPrimitiveStore { .. }
        | O::StructuralScalarFieldStore { .. }
        | O::MoveStructuralField { .. }
        | O::MoveStructuralValue { .. }
        | O::DecomposeStructuralValue { .. }
        | O::TransformContent { .. }
        | O::PackedIntegerUnary { .. }
        | O::PackedIntegerBinary { .. }
        | O::PackedFloatUnary { .. }
        | O::PackedFloatBinary { .. }
        | O::PackedIntegerTernary { .. }
        | O::PackedFloatTernary { .. }
        | O::StructuralLeafCopy { .. }
        | O::StoreStructuralField { .. }
        | O::AtomicEvent { .. }
        | O::EstablishCase { .. }
        | O::EstablishByteSequenceLiteral { .. }
        | O::EstablishTrivialAffineLocal { .. }
        | O::EstablishZeroedStructural { .. }
        | O::EstablishStructuralLocal { .. }
        | O::EstablishRecord { .. }
        | O::CallStructural { .. }
        | O::SelectMachine { .. }
        | O::BoundaryCall { .. }
        | O::PortWrite { .. }
        | O::RegisterAccess { .. }
        | O::Call { .. }
        | O::IntegerConstant { .. }
        | O::IeeeFloatConstant { .. }
        | O::FloatResultPolicy { .. }
        | O::NearestIeeeFloatFusedMultiplyAdd { .. }
        | O::IeeeFloatCompare { .. }
        | O::BooleanConstant { .. }
        | O::StructuralScalarFieldRead { .. }
        | O::BooleanNot { .. }
        | O::BooleanEqual { .. }
        | O::IntegerEqual { .. }
        | O::IntegerLessThan { .. }
        | O::IntegerLessOrEqual { .. }
        | O::IntegerBitwiseNot { .. }
        | O::IntegerBitOp { .. }
        | O::IntegerWiden { .. }
        | O::ScalarRepresentationView { .. }
        | O::IntegerBitwiseAnd { .. }
        | O::IntegerBitwiseOr { .. }
        | O::IntegerBitwiseXor { .. }
        | O::TrappingInteger { .. }
        | O::Jump { .. }
        | O::Conditional { .. }
        | O::StructuralCase { .. }
        | O::Return { .. }
        | O::ReturnUnit { .. }
        | O::ReturnStructural { .. }
        | O::EstablishAccessReference { .. }
        | O::BorrowAt { .. }
        | O::UpgradeMutability { .. }
        | O::EstablishReference { .. }
        | O::ReleaseReference { .. }
        | O::EliminateEmpty { .. }
        | O::InvokeNoNormal { .. }
        | O::ExternalCompletion { .. }
        | O::Crash { .. }
        | O::PrivilegeExit { .. } => None,
    }
}

pub(super) fn operation_node_provenance(
    operation: &AbstractOperation,
) -> InlineList<PsiProvenance> {
    use AbstractOperation as O;
    let site = match operation {
        abstract_operations::jump_or_conditional_pattern!() | O::StructuralCase { .. } => {
            return InlineList::Empty;
        }
        abstract_operations::return_or_return_unit_pattern!(psi_edge, ..)
        | O::InvokeNoNormal { psi_edge, .. }
        | O::ExternalCompletion { psi_edge, .. }
        | O::EliminateEmpty { psi_edge, .. }
        | O::Crash { psi_edge, .. }
        | O::PrivilegeExit { psi_edge, .. } => PsiProvenance::Edge(*psi_edge),
        O::ReturnStructural {
            psi_edge,
            trivial_affine_locals,
            ..
        } => {
            return std::iter::once(PsiProvenance::Edge(*psi_edge))
                .chain(
                    trivial_affine_locals
                        .iter()
                        .map(|(operation, _, _)| PsiProvenance::Operation(*operation)),
                )
                .collect();
        }
        O::EstablishActivationClaim { .. }
        | O::ReleaseActivationClaim { .. }
        | O::SplitActivationClaim { .. }
        | O::MergeActivationClaim { .. }
        | O::EstablishNativeCodeLayout { .. }
        | O::MachineAddress { .. }
        | O::ActivateTaskRegister { .. }
        | O::ReloadSegmentDescriptors { .. }
        | O::ReadSegmentSelector { .. }
        | O::ReadTaskRegister { .. }
        | O::GlobalDescriptorTable { .. }
        | O::FxState { .. }
        | O::ObserveStorageLocation { .. }
        | O::EstablishScalarArray { .. }
        | O::EstablishStructuralArray { .. }
        | O::EstablishPrimitiveLocal { .. }
        | O::PrimitiveLocalStore { .. }
        | O::PrimitiveScalarRead { .. }
        | O::StructuralCaseMembership { .. }
        | O::ByteSequenceSubslice { .. }
        | O::ByteSequenceRead { .. }
        | O::ByteSequencePredicate { .. }
        | O::ByteSequenceEqual { .. }
        | O::ByteSequenceWrite { .. }
        | O::StructuralByteSequenceFieldByteStore { .. }
        | O::ByteSequenceStore { .. }
        | O::StructuralByteSequenceFieldStore { .. }
        | O::StructuralByteViewFieldStore { .. }
        | O::StructuralByteSequenceFieldRead { .. }
        | O::StructuralByteSequenceFieldLength { .. }
        | O::ByteSequenceLength { .. }
        | O::EstablishElementView { .. }
        | O::ElementViewLength { .. }
        | O::ElementViewRead { .. }
        | O::ElementViewWrite { .. }
        | O::ElementViewSubslice { .. }
        | O::ElementViewFixedArray { .. }
        | O::WriteOnlyPrimitiveStore { .. }
        | O::StructuralScalarFieldStore { .. }
        | O::MoveStructuralField { .. }
        | O::MoveStructuralValue { .. }
        | O::DecomposeStructuralValue { .. }
        | O::TransformContent { .. }
        | O::PackedIntegerUnary { .. }
        | O::PackedIntegerBinary { .. }
        | O::PackedFloatUnary { .. }
        | O::PackedFloatBinary { .. }
        | O::PackedIntegerTernary { .. }
        | O::PackedFloatTernary { .. }
        | O::StructuralLeafCopy { .. }
        | O::StoreStructuralField { .. }
        | O::AtomicEvent { .. }
        | O::EstablishCase { .. }
        | O::EstablishByteSequenceConcatenation { .. }
        | O::EstablishByteSequenceLiteral { .. }
        | O::EstablishTrivialAffineLocal { .. }
        | O::EstablishZeroedStructural { .. }
        | O::EstablishStructuralLocal { .. }
        | O::EstablishRecord { .. }
        | O::CallStructural { .. }
        | O::SelectMachine { .. }
        | O::BoundaryCall { .. }
        | O::PortWrite { .. }
        | O::RegisterAccess { .. }
        | O::Call { .. }
        | O::IntegerConstant { .. }
        | O::IeeeFloatConstant { .. }
        | O::FloatResultPolicy { .. }
        | O::NearestIeeeFloatFusedMultiplyAdd { .. }
        | O::IeeeFloatCompare { .. }
        | O::BooleanConstant { .. }
        | O::StructuralScalarFieldRead { .. }
        | O::BooleanNot { .. }
        | O::BooleanEqual { .. }
        | O::IntegerEqual { .. }
        | O::IntegerLessThan { .. }
        | O::IntegerLessOrEqual { .. }
        | O::IntegerBitwiseNot { .. }
        | O::IntegerBitOp { .. }
        | O::IntegerWiden { .. }
        | O::IntegerExactCast { .. }
        | O::ScalarRepresentationView { .. }
        | O::IntegerBitwiseAnd { .. }
        | O::IntegerBitwiseOr { .. }
        | O::IntegerBitwiseXor { .. }
        | O::IntegerShift { .. }
        | O::IntegerArithmetic { .. }
        | O::TrappingInteger { .. }
        | O::EstablishAccessReference { .. }
        | O::BorrowAt { .. }
        | O::UpgradeMutability { .. }
        | O::EstablishReference { .. }
        | O::ReleaseReference { .. } => PsiProvenance::Operation(
            operation
                .psi_operation()
                .expect("non-control operation names its authored psi operation"),
        ),
    };
    InlineList::One(site)
}

use abstract_operations::AbstractStructuralCallResult;
use abstract_operations::binding_arguments;

pub fn operation_definition(operation: &AbstractOperation) -> Option<(ValueId, ScalarType)> {
    use AbstractOperation as O;
    match operation {
        O::RegisterAccess { result, .. } => result.map(|result| (result.value, result.scalar_type)),
        O::ActivateTaskRegister { result, .. }
        | O::ReadTaskRegister { result, .. }
        | O::ReloadSegmentDescriptors { result, .. }
        | O::ReadSegmentSelector { result, .. } => Some((result.value, result.scalar_type)),
        O::Call {
            result,
            scalar_type,
            ..
        }
        | O::IntegerConstant {
            result,
            scalar_type,
            ..
        } => Some((*result, *scalar_type)),
        O::IeeeFloatConstant { result, value, .. } => {
            Some((*result, ScalarType::IeeeFloat(value.format())))
        }
        O::NearestIeeeFloatFusedMultiplyAdd { result, format, .. }
        | O::FloatResultPolicy { result, format, .. } => {
            Some((*result, ScalarType::IeeeFloat(*format)))
        }
        O::CallStructural {
            result: AbstractStructuralCallResult::Scalar(result),
            ..
        }
        | O::SelectMachine { result, .. }
        | O::MachineAddress { result, .. }
        | abstract_operations::primitive_storage_observation_pattern!(result, ..)
        | abstract_operations::byte_read_predicate_equal_pattern!(result, ..)
        | O::ByteSequenceLength { result, .. }
        | O::ElementViewLength { result, .. }
        | O::ElementViewRead { result, .. }
        | abstract_operations::byte_len_or_field_read_pattern!(result, ..)
        | O::StructuralScalarFieldRead { result, .. } => Some((result.value, result.scalar_type)),
        O::BoundaryCall {
            result: abstract_operations::AbstractBoundaryResult::Scalar(result),
            ..
        } => Some((result.value, result.scalar_type)),
        O::BooleanConstant {
            result,
            result_type,
            ..
        }
        | abstract_operations::boolean_not_or_equal_pair_pattern!(result, result_type, ..)
        | O::IeeeFloatCompare {
            result,
            result_type,
            ..
        }
        | abstract_operations::integer_equal_less_pair_pattern!(result, result_type, ..)
        | O::IntegerLessOrEqual {
            result,
            result_type,
            ..
        } => Some((*result, *result_type)),
        abstract_operations::bitwise_not_and_pair_pattern!(result, scalar_type, ..)
        | O::IntegerBitOp {
            result,
            scalar_type,
            ..
        }
        | abstract_operations::bitwise_or_xor_pair_pattern!(result, scalar_type, ..)
        | O::IntegerArithmetic {
            result,
            scalar_type,
            ..
        }
        | O::TrappingInteger {
            result,
            scalar_type,
            ..
        } => Some((*result, ScalarType::Integer(*scalar_type))),
        abstract_operations::integer_widen_or_exact_cast_pattern!(result, target_type, ..) => {
            Some((*result, ScalarType::Integer(*target_type)))
        }
        O::IntegerShift {
            result, value_type, ..
        } => Some((*result, ScalarType::Integer(*value_type))),
        O::ScalarRepresentationView {
            result,
            target_type,
            ..
        } => Some((*result, *target_type)),
        O::AtomicEvent { event, .. } => {
            use abstract_operations::AbstractAtomicEvent as E;
            match event {
                E::Load { result, .. } => Some((result.value, result.scalar_type)),
                E::ReadModifyWrite { prior, .. }
                | E::Swap { prior, .. }
                | E::CompareExchange {
                    observed: prior, ..
                } => Some((prior.value, prior.scalar_type)),
                E::Store { .. } | E::CompareExchangeOnce { .. } | E::Fence { .. } => None,
            }
        }
        O::EstablishActivationClaim { .. }
        | O::ReleaseActivationClaim { .. }
        | O::SplitActivationClaim { .. }
        | O::MergeActivationClaim { .. }
        | O::EstablishNativeCodeLayout { .. }
        | O::GlobalDescriptorTable { .. }
        | O::FxState { .. }
        | O::EstablishScalarArray { .. }
        | O::EstablishStructuralArray { .. }
        | O::EstablishPrimitiveLocal { .. }
        | O::PrimitiveLocalStore { .. }
        | O::ByteSequenceSubslice { .. }
        | O::ByteSequenceWrite { .. }
        | O::StructuralByteSequenceFieldByteStore { .. }
        | O::ByteSequenceStore { .. }
        | O::StructuralByteSequenceFieldStore { .. }
        | O::StructuralByteViewFieldStore { .. }
        | O::EstablishElementView { .. }
        | O::ElementViewWrite { .. }
        | O::ElementViewSubslice { .. }
        | O::ElementViewFixedArray { .. }
        | O::WriteOnlyPrimitiveStore { .. }
        | O::StructuralScalarFieldStore { .. }
        | O::MoveStructuralField { .. }
        | O::MoveStructuralValue { .. }
        | O::DecomposeStructuralValue { .. }
        | O::TransformContent { .. }
        | O::PackedIntegerUnary { .. }
        | O::PackedIntegerBinary { .. }
        | O::PackedIntegerTernary { .. }
        | O::PackedFloatUnary { .. }
        | O::PackedFloatBinary { .. }
        | O::PackedFloatTernary { .. }
        | O::StructuralLeafCopy { .. }
        | O::StoreStructuralField { .. }
        | O::EstablishCase { .. }
        | O::EstablishByteSequenceConcatenation { .. }
        | O::EstablishByteSequenceLiteral { .. }
        | O::EstablishTrivialAffineLocal { .. }
        | O::EstablishZeroedStructural { .. }
        | O::EstablishStructuralLocal { .. }
        | O::EstablishRecord { .. }
        | O::PortWrite { .. }
        | O::Jump { .. }
        | O::Conditional { .. }
        | O::StructuralCase { .. }
        | O::Return { .. }
        | O::ReturnUnit { .. }
        | O::ReturnStructural { .. }
        | O::EstablishAccessReference { .. }
        | O::BorrowAt { .. }
        | O::UpgradeMutability { .. }
        | O::EstablishReference { .. }
        | O::ReleaseReference { .. }
        | O::InvokeNoNormal { .. }
        | O::ExternalCompletion { .. }
        | O::EliminateEmpty { .. }
        | O::Crash { .. }
        | O::PrivilegeExit { .. }
        | O::CallStructural {
            result:
                AbstractStructuralCallResult::Unit | AbstractStructuralCallResult::Structural { .. },
            ..
        }
        | O::BoundaryCall {
            result:
                abstract_operations::AbstractBoundaryResult::Unit
                | abstract_operations::AbstractBoundaryResult::Structural(_),
            ..
        } => None,
    }
}

pub fn operation_uses(operation: &AbstractOperation) -> Vec<ValueId> {
    let mut uses = Vec::new();
    for_each_operation_use(operation, |value| uses.push(value));
    uses
}

fn for_each_operation_use(operation: &AbstractOperation, mut visit: impl FnMut(ValueId)) {
    for_each_direct_use(operation, &mut visit);
    operation.for_each_runtime_index(|index, _| visit(index));
}

fn for_each_direct_use(operation: &AbstractOperation, visit: &mut impl FnMut(ValueId)) {
    use AbstractOperation as O;
    match operation {
        O::EstablishActivationClaim { committed, .. }
        | O::SplitActivationClaim {
            committed_at: committed,
            ..
        } => visit(*committed),
        O::ReleaseActivationClaim { .. } | O::MergeActivationClaim { .. } => {}
        O::RegisterAccess { event, .. } => {
            for &value in event.inputs() {
                visit(value);
            }
        }
        O::ActivateTaskRegister { selector, .. } | O::ReloadSegmentDescriptors { selector, .. } => {
            visit(*selector);
        }
        O::ReadTaskRegister { .. } | O::ReadSegmentSelector { .. } => {}
        abstract_operations::establish_case_or_record_fields_pattern!(fields) => {
            for initializer in fields {
                match &initializer.value {
                    terminal_psi::RecordFieldValue::Scalar { value, .. }
                    | terminal_psi::RecordFieldValue::PendingScalar { value } => visit(*value),
                    terminal_psi::RecordFieldValue::Uninitialized
                    | terminal_psi::RecordFieldValue::Structural(_) => {}
                }
            }
        }
        O::EstablishStructuralArray { .. } => {}
        O::EstablishScalarArray { elements, .. } => {
            for &value in elements {
                visit(value);
            }
        }
        O::BorrowAt {
            address,
            element_count,
            ..
        } => {
            visit(*address);
            if let Some(count) = element_count {
                visit(*count);
            }
        }
        O::UpgradeMutability { .. } => {}
        O::EstablishReference { storage, .. } => {
            if let Some(view) = storage {
                visit(view.byte_offset);
            }
        }
        abstract_operations::byte_read_or_field_read_pattern!(index, length, ..) => {
            visit(*index);
            visit(*length);
        }
        O::ElementViewRead { index, length, .. } => {
            visit(*index);
            visit(*length);
        }
        O::EstablishByteSequenceConcatenation { left, right, .. } => {
            visit(left.length());
            visit(right.length());
        }
        O::ByteSequencePredicate { operand, .. } => visit(operand.length()),
        O::ByteSequenceEqual { left, right, .. } => {
            visit(left.length());
            visit(right.length());
        }
        abstract_operations::byte_sequence_store_pair_pattern!(length, ..) => visit(*length),
        abstract_operations::byte_sequence_write_pair_pattern!(index, value, length, ..)
        | O::ElementViewWrite {
            index,
            value,
            length,
            ..
        } => {
            visit(*index);
            visit(*value);
            visit(*length);
        }
        O::ByteSequenceSubslice {
            start, end, length, ..
        } => {
            visit(*start);
            visit(*end);
            visit(*length);
        }
        O::ElementViewSubslice {
            start, end, length, ..
        } => {
            visit(*start);
            visit(*end);
            visit(*length);
        }
        O::ElementViewFixedArray { length, .. } => visit(*length),
        O::EstablishElementView {
            region: terminal_psi::ElementViewRegion::WholeRepresentation { source_length, .. },
            ..
        } => visit(*source_length),
        O::EstablishElementView {
            region: terminal_psi::ElementViewRegion::RepresentationBytes { start, end, .. },
            ..
        } => {
            visit(*start);
            visit(*end);
        }
        O::CallStructural {
            callee, arguments, ..
        } => {
            if let Some(selector) = callee.selector() {
                visit(selector);
            }
            for &value in arguments {
                visit(value);
            }
        }
        O::Call { arguments, .. }
        | O::BoundaryCall { arguments, .. }
        | O::InvokeNoNormal { arguments, .. }
        | O::ExternalCompletion { arguments, .. } => {
            for &value in arguments {
                visit(value);
            }
        }
        O::PrivilegeExit { operands, .. } => {
            for &value in operands {
                visit(value);
            }
        }
        abstract_operations::primitive_local_triple_pattern!(value, ..)
        | O::StructuralScalarFieldStore { value, .. } => visit(value.value),
        O::BooleanNot { operand, .. }
        | O::IntegerBitwiseNot { operand, .. }
        | O::IntegerBitOp { operand, .. }
        | abstract_operations::integer_widen_or_exact_cast_pattern!(operand, ..)
        | O::ScalarRepresentationView { operand, .. } => visit(*operand),
        O::BooleanEqual { left, right, .. }
        | abstract_operations::integer_equal_less_pair_pattern!(left, right, ..)
        | O::IntegerLessOrEqual { left, right, .. }
        | O::IntegerBitwiseAnd { left, right, .. }
        | abstract_operations::bitwise_or_xor_pair_pattern!(left, right, ..)
        | O::IntegerArithmetic { left, right, .. } => {
            visit(*left);
            visit(*right);
        }
        O::TrappingInteger { operation, .. } => {
            for value in operation.operands() {
                visit(value);
            }
        }
        O::FloatResultPolicy { policy, .. } => {
            for value in policy.operands() {
                visit(value);
            }
        }
        O::IeeeFloatCompare { left, right, .. } => {
            visit(*left);
            visit(*right);
        }
        O::NearestIeeeFloatFusedMultiplyAdd {
            left,
            right,
            addend,
            ..
        } => {
            visit(*left);
            visit(*right);
            visit(*addend);
        }
        O::IntegerShift { value, count, .. } => {
            visit(*value);
            visit(*count);
        }
        O::Jump { bindings, .. } => {
            for value in binding_arguments(bindings) {
                visit(value);
            }
        }
        O::Conditional {
            condition,
            when_true,
            when_false,
        } => {
            visit(*condition);
            for value in binding_arguments(&when_true.bindings) {
                visit(value);
            }
            for value in binding_arguments(&when_false.bindings) {
                visit(value);
            }
        }
        O::Return { value, .. } => visit(*value),
        O::AtomicEvent { event, .. } => {
            use abstract_operations::AbstractAtomicEvent as E;
            match event {
                E::Store { value, .. } | E::Swap { value, .. } => visit(*value),
                E::ReadModifyWrite { operand, .. } => visit(*operand),
                E::CompareExchange {
                    expected,
                    replacement,
                    ..
                }
                | E::CompareExchangeOnce {
                    expected,
                    replacement,
                    ..
                } => {
                    visit(*expected);
                    visit(*replacement);
                }
                E::Load { .. } | E::Fence { .. } => {}
            }
        }
        O::EstablishNativeCodeLayout { .. }
        | O::GlobalDescriptorTable { .. }
        | O::FxState { .. }
        | O::ObserveStorageLocation { .. }
        | O::PrimitiveScalarRead { .. }
        | O::StructuralCaseMembership { .. }
        | O::StructuralByteViewFieldStore { .. }
        | O::StructuralByteSequenceFieldLength { .. }
        | O::ByteSequenceLength { .. }
        | O::ElementViewLength { .. }
        | O::MoveStructuralField { .. }
        | O::MoveStructuralValue { .. }
        | O::DecomposeStructuralValue { .. }
        | O::TransformContent { .. }
        | O::PackedIntegerUnary { .. }
        | O::PackedIntegerBinary { .. }
        | O::PackedIntegerTernary { .. }
        | O::PackedFloatUnary { .. }
        | O::PackedFloatBinary { .. }
        | O::PackedFloatTernary { .. }
        | O::StructuralLeafCopy { .. }
        | O::StoreStructuralField { .. }
        | O::EstablishByteSequenceLiteral { .. }
        | O::EstablishTrivialAffineLocal { .. }
        | O::EstablishZeroedStructural { .. }
        | O::EstablishStructuralLocal { .. }
        | O::SelectMachine { .. }
        | O::MachineAddress { .. }
        | O::PortWrite { .. }
        | O::IntegerConstant { .. }
        | O::IeeeFloatConstant { .. }
        | O::BooleanConstant { .. }
        | O::StructuralScalarFieldRead { .. }
        | O::StructuralCase { .. }
        | O::ReturnUnit { .. }
        | O::ReturnStructural { .. }
        | O::EstablishAccessReference { .. }
        | O::ReleaseReference { .. }
        | O::EliminateEmpty { .. }
        | O::Crash { .. }
        | O::EstablishElementView {
            region: terminal_psi::ElementViewRegion::WholeCollection,
            ..
        } => {}
    }
}

pub(super) fn collect_places(operation: &AbstractOperation, places: &mut Vec<PlaceId>) {
    use AbstractOperation as O;
    match operation {
        O::EliminateEmpty { source, .. } => {
            places.push(*source);
        }
        O::EstablishByteSequenceConcatenation {
            result,
            left,
            right,
            ..
        } => {
            places.extend([result.place, left.source(), right.source()]);
        }
        O::EstablishStructuralArray {
            result, elements, ..
        } => {
            places.push(result.place);
            places.extend(elements.iter().map(|argument| argument.place));
        }
        abstract_operations::establish_record_or_case_pattern!(result, fields, ..) => {
            places.push(result.place);
            places.extend(
                fields
                    .iter()
                    .filter_map(|initializer| match &initializer.value {
                        terminal_psi::RecordFieldValue::Structural(argument) => {
                            Some(argument.place)
                        }
                        terminal_psi::RecordFieldValue::Uninitialized
                        | terminal_psi::RecordFieldValue::Scalar { .. }
                        | terminal_psi::RecordFieldValue::PendingScalar { .. } => None,
                    }),
            );
        }
        O::Jump {
            structural_bindings,
            ..
        } => {
            places.extend(
                structural_bindings
                    .iter()
                    .flat_map(|binding| [binding.parameter, binding.argument.place]),
            );
        }
        O::Conditional {
            when_true,
            when_false,
            ..
        } => {
            places.extend(
                when_true
                    .structural_bindings
                    .iter()
                    .chain(&when_false.structural_bindings)
                    .flat_map(|binding| [binding.parameter, binding.argument.place]),
            );
        }
        O::ByteSequenceSubslice { source, result, .. } => {
            places.push(source.place);
            places.push(result.place);
        }
        O::ElementViewSubslice { source, result, .. }
        | O::ElementViewFixedArray { source, result, .. } => {
            places.push(source.place);
            places.push(result.place);
        }
        O::EstablishElementView { result, source, .. } => {
            places.push(result.place);
            places.push(source.place);
        }
        O::PrimitiveLocalStore { destination, .. } => {
            places.push(*destination);
        }
        O::WriteOnlyPrimitiveStore { destination, .. } => {
            places.push(destination.place());
        }
        O::StructuralScalarFieldStore { destination, .. } => {
            places.push(destination.place());
        }
        abstract_operations::byte_literal_establish_pair_pattern!(place, ..) => {
            places.push(place.id);
        }
        O::EstablishActivationClaim { result, .. }
        | O::EstablishNativeCodeLayout { result, .. }
        | O::EstablishPrimitiveLocal { result, .. }
        | O::EstablishZeroedStructural { result, .. }
        | O::EstablishStructuralLocal { result, .. }
        | O::EstablishScalarArray { result, .. }
        | O::CallStructural {
            result: AbstractStructuralCallResult::Structural { result, .. },
            ..
        }
        | O::BoundaryCall {
            result: abstract_operations::AbstractBoundaryResult::Structural(result),
            ..
        } => {
            places.push(result.place);
        }
        O::TransformContent {
            source,
            parents,
            result,
            ..
        } => {
            places.push(result.place);
            places.push(source.place);
            places.extend(parents.iter().map(|parent| parent.place));
        }
        O::PackedIntegerUnary { source, result, .. }
        | O::PackedFloatUnary { source, result, .. } => {
            places.extend([result.place, source.place]);
        }
        O::PackedIntegerBinary {
            left,
            right,
            result,
            ..
        }
        | O::PackedFloatBinary {
            left,
            right,
            result,
            ..
        } => {
            places.extend([result.place, left.place, right.place]);
        }
        O::PackedIntegerTernary {
            a, b, c, result, ..
        }
        | O::PackedFloatTernary {
            a, b, c, result, ..
        } => {
            places.extend([result.place, a.place, b.place, c.place]);
        }
        O::StructuralLeafCopy { source, result, .. } => {
            places.push(*source);
            places.push(result.place);
        }
        O::BorrowAt { result, .. } => {
            places.push(result.place);
        }
        O::UpgradeMutability { result, source, .. }
        | O::EstablishReference { result, source, .. }
        | O::MoveStructuralValue { result, source, .. }
        | O::EstablishAccessReference { result, source, .. } => {
            places.push(result.place);
            places.push(source.place);
        }
        O::ElementViewLength { source, .. }
        | O::ByteSequenceLength { source, .. }
        | O::ByteSequenceRead { source, .. } => {
            places.push(source.place);
        }
        O::RegisterAccess {
            event: terminal_psi::RegisterAccessEvent::PrefetchRead { source, .. },
            ..
        } => places.push(*source),
        O::ByteSequenceWrite { destination, .. } => {
            places.push(destination.place);
        }
        O::DecomposeStructuralValue {
            subject: source, ..
        }
        | O::ReleaseActivationClaim { source, .. }
        | O::ElementViewRead { source, .. } => {
            places.push(source.place);
        }
        O::ReleaseReference { source, .. } => {
            places.push(*source);
        }
        O::MoveStructuralField { source, result, .. } => {
            places.push(source.place());
            places.push(result.place);
        }
        O::StoreStructuralField {
            destination, value, ..
        } => {
            places.push(destination.place());
            places.push(value.place);
        }
        abstract_operations::byte_sequence_store_pair_pattern!(destination, source, ..) => {
            places.push(*destination);
            places.push(*source);
        }
        abstract_operations::primitive_storage_observation_pattern!(source, ..)
        | O::StructuralByteSequenceFieldByteStore {
            destination: source,
            ..
        }
        | abstract_operations::byte_len_or_field_read_pattern!(source, ..)
        | O::StructuralScalarFieldRead { source, .. }
        | O::ReturnStructural { source, .. } => {
            places.push(*source);
        }
        O::StructuralCase { source, cases, .. } => {
            places.push(*source);
            places.extend(
                cases
                    .iter()
                    .flat_map(|case| &case.structural_bindings)
                    .flat_map(|binding| [binding.parameter, binding.argument.place]),
            );
        }
        O::AtomicEvent { event, .. } => {
            if let Some(place) = event.place() {
                places.push(place);
            }
            if let abstract_operations::AbstractAtomicEvent::CompareExchangeOnce {
                outcome, ..
            } = event
            {
                places.push(outcome.place);
            }
        }
        abstract_operations::AbstractOperation::SplitActivationClaim { .. }
        | abstract_operations::AbstractOperation::MergeActivationClaim { .. }
        | abstract_operations::AbstractOperation::MachineAddress { .. }
        | abstract_operations::AbstractOperation::ActivateTaskRegister { .. }
        | abstract_operations::AbstractOperation::ReloadSegmentDescriptors { .. }
        | abstract_operations::AbstractOperation::ReadSegmentSelector { .. }
        | abstract_operations::AbstractOperation::ReadTaskRegister { .. }
        | abstract_operations::AbstractOperation::GlobalDescriptorTable { .. }
        | abstract_operations::AbstractOperation::FxState { .. }
        | abstract_operations::AbstractOperation::ByteSequencePredicate { .. }
        | abstract_operations::AbstractOperation::ByteSequenceEqual { .. }
        | abstract_operations::AbstractOperation::StructuralByteViewFieldStore { .. }
        | abstract_operations::AbstractOperation::ElementViewWrite { .. }
        | abstract_operations::AbstractOperation::CallStructural { .. }
        | abstract_operations::AbstractOperation::SelectMachine { .. }
        | abstract_operations::AbstractOperation::BoundaryCall { .. }
        | abstract_operations::AbstractOperation::PortWrite { .. }
        | abstract_operations::AbstractOperation::RegisterAccess { .. }
        | abstract_operations::AbstractOperation::Call { .. }
        | abstract_operations::AbstractOperation::IntegerConstant { .. }
        | abstract_operations::AbstractOperation::IeeeFloatConstant { .. }
        | abstract_operations::AbstractOperation::FloatResultPolicy { .. }
        | abstract_operations::AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
        | abstract_operations::AbstractOperation::IeeeFloatCompare { .. }
        | abstract_operations::AbstractOperation::BooleanConstant { .. }
        | abstract_operations::AbstractOperation::BooleanNot { .. }
        | abstract_operations::AbstractOperation::BooleanEqual { .. }
        | abstract_operations::AbstractOperation::IntegerEqual { .. }
        | abstract_operations::AbstractOperation::IntegerLessThan { .. }
        | abstract_operations::AbstractOperation::IntegerLessOrEqual { .. }
        | abstract_operations::AbstractOperation::IntegerBitwiseNot { .. }
        | abstract_operations::AbstractOperation::IntegerBitOp { .. }
        | abstract_operations::AbstractOperation::IntegerWiden { .. }
        | abstract_operations::AbstractOperation::IntegerExactCast { .. }
        | abstract_operations::AbstractOperation::ScalarRepresentationView { .. }
        | abstract_operations::AbstractOperation::IntegerBitwiseAnd { .. }
        | abstract_operations::AbstractOperation::IntegerBitwiseOr { .. }
        | abstract_operations::AbstractOperation::IntegerBitwiseXor { .. }
        | abstract_operations::AbstractOperation::IntegerShift { .. }
        | abstract_operations::AbstractOperation::IntegerArithmetic { .. }
        | abstract_operations::AbstractOperation::TrappingInteger { .. }
        | abstract_operations::AbstractOperation::Return { .. }
        | abstract_operations::AbstractOperation::ReturnUnit { .. }
        | abstract_operations::AbstractOperation::InvokeNoNormal { .. }
        | abstract_operations::AbstractOperation::ExternalCompletion { .. }
        | abstract_operations::AbstractOperation::Crash { .. }
        | abstract_operations::AbstractOperation::PrivilegeExit { .. } => {}
    }
}

pub(super) fn collect_operation_structural_places(
    operation: &AbstractOperation,
    structural_places: &mut Vec<StructuralPlaceDeclaration>,
) {
    // The operation owns its result roster. A second list here omitted claim
    // results and left later storage-flow reconstruction without their places.
    if let Some((producer, result)) = operation.structural_result() {
        structural_places.push(StructuralPlaceDeclaration {
            id: result.place,
            kind: StructuralPlaceKind::OperationResult {
                producer,
                structural_type: result.structural_type,
            },
        });
    } else if let abstract_operations::byte_literal_establish_pair_pattern!(place, ..) = operation {
        structural_places.push(*place);
    }
}

pub fn operation_ownership(operation: &AbstractOperation) -> InlineList<OwnershipEvent> {
    use AbstractOperation as O;
    match operation {
        O::CallStructural {
            claim_transfers, ..
        }
        | O::InvokeNoNormal {
            claim_transfers, ..
        } => InlineList::One(OwnershipEvent::ClaimTransfer(
            claim_transfers
                .iter()
                .map(|transfer| transfer.claim)
                .collect(),
        )),
        O::BoundaryCall {
            completion_receipts,
            ..
        } => InlineList::One(OwnershipEvent::ClaimCompletion(completion_receipts.clone())),
        abstract_operations::return_or_return_unit_pattern!(cleanup_actions, ..) => {
            InlineList::One(OwnershipEvent::Cleanup(cleanup_actions.clone()))
        }
        O::ReturnStructural {
            returned_claims,
            cleanup_actions,
            ..
        } => InlineList::Many(Box::new([
            OwnershipEvent::StructuralReturn(
                returned_claims
                    .iter()
                    .map(|binding| binding.claim)
                    .collect(),
            ),
            OwnershipEvent::Cleanup(cleanup_actions.clone()),
        ])),
        O::ExternalCompletion {
            frontier_lower_bound,
            ..
        } => InlineList::One(OwnershipEvent::ExternalCompletionFrontier(
            frontier_lower_bound.clone(),
        )),
        O::Crash {
            frontier_lower_bound,
            ..
        } => InlineList::One(OwnershipEvent::CrashFrontier(frontier_lower_bound.clone())),
        O::PrivilegeExit { .. } => InlineList::Empty,
        O::EstablishActivationClaim { .. }
        | O::ReleaseActivationClaim { .. }
        | O::SplitActivationClaim { .. }
        | O::MergeActivationClaim { .. }
        | O::EstablishNativeCodeLayout { .. }
        | O::ActivateTaskRegister { .. }
        | O::ReloadSegmentDescriptors { .. }
        | O::ReadSegmentSelector { .. }
        | O::ReadTaskRegister { .. }
        | O::GlobalDescriptorTable { .. }
        | O::FxState { .. }
        | O::ObserveStorageLocation { .. }
        | O::EstablishScalarArray { .. }
        | O::EstablishStructuralArray { .. }
        | O::EstablishPrimitiveLocal { .. }
        | O::PrimitiveLocalStore { .. }
        | O::PrimitiveScalarRead { .. }
        | O::StructuralCaseMembership { .. }
        | O::ByteSequenceSubslice { .. }
        | O::ByteSequenceRead { .. }
        | O::ByteSequencePredicate { .. }
        | O::ByteSequenceEqual { .. }
        | O::ByteSequenceWrite { .. }
        | O::StructuralByteSequenceFieldByteStore { .. }
        | O::ByteSequenceStore { .. }
        | O::StructuralByteSequenceFieldStore { .. }
        | O::StructuralByteViewFieldStore { .. }
        | O::StructuralByteSequenceFieldRead { .. }
        | O::StructuralByteSequenceFieldLength { .. }
        | O::ByteSequenceLength { .. }
        | O::EstablishElementView { .. }
        | O::ElementViewLength { .. }
        | O::ElementViewRead { .. }
        | O::ElementViewWrite { .. }
        | O::ElementViewSubslice { .. }
        | O::ElementViewFixedArray { .. }
        | O::WriteOnlyPrimitiveStore { .. }
        | O::StructuralScalarFieldStore { .. }
        | O::MoveStructuralField { .. }
        | O::MoveStructuralValue { .. }
        | O::DecomposeStructuralValue { .. }
        | O::TransformContent { .. }
        | O::PackedIntegerUnary { .. }
        | O::PackedIntegerBinary { .. }
        | O::PackedIntegerTernary { .. }
        | O::PackedFloatUnary { .. }
        | O::PackedFloatBinary { .. }
        | O::PackedFloatTernary { .. }
        | O::StructuralLeafCopy { .. }
        | O::StoreStructuralField { .. }
        | O::AtomicEvent { .. }
        | O::EstablishCase { .. }
        | O::EstablishByteSequenceConcatenation { .. }
        | O::EstablishByteSequenceLiteral { .. }
        | O::EstablishTrivialAffineLocal { .. }
        | O::EstablishZeroedStructural { .. }
        | O::EstablishStructuralLocal { .. }
        | O::EstablishRecord { .. }
        | O::SelectMachine { .. }
        | O::MachineAddress { .. }
        | O::PortWrite { .. }
        | O::RegisterAccess { .. }
        | O::Call { .. }
        | O::IntegerConstant { .. }
        | O::IeeeFloatConstant { .. }
        | O::FloatResultPolicy { .. }
        | O::NearestIeeeFloatFusedMultiplyAdd { .. }
        | O::IeeeFloatCompare { .. }
        | O::BooleanConstant { .. }
        | O::StructuralScalarFieldRead { .. }
        | O::BooleanNot { .. }
        | O::BooleanEqual { .. }
        | O::IntegerEqual { .. }
        | O::IntegerLessThan { .. }
        | O::IntegerLessOrEqual { .. }
        | O::IntegerBitwiseNot { .. }
        | O::IntegerBitOp { .. }
        | O::IntegerWiden { .. }
        | O::IntegerExactCast { .. }
        | O::ScalarRepresentationView { .. }
        | O::IntegerBitwiseAnd { .. }
        | O::IntegerBitwiseOr { .. }
        | O::IntegerBitwiseXor { .. }
        | O::IntegerShift { .. }
        | O::IntegerArithmetic { .. }
        | O::TrappingInteger { .. }
        | O::Jump { .. }
        | O::Conditional { .. }
        | O::StructuralCase { .. }
        | O::EstablishAccessReference { .. }
        | O::BorrowAt { .. }
        | O::UpgradeMutability { .. }
        | O::EstablishReference { .. }
        | O::ReleaseReference { .. }
        | O::EliminateEmpty { .. } => InlineList::Empty,
    }
}

/// Rebuilds the `PsiOptimizationFunction` rows for the specified modified
/// machines after target-neutral abstract-operation inlining, preserving all
/// verified module custody metadata and recomputing the canonical unit digest
/// and identity.
/// Zero-clone counterpart to [`refresh_functions_after_abstract_inlining`]:
/// pairs with [`take_plan_blocks_for_inlining`] by moving unmodified
/// operations straight back into `unit` and moving modified functions' blocks
/// into freshly rebuilt `PsiOptimizationFunction` rows.
pub fn refresh_functions_after_abstract_inlining_taking(
    unit: &mut PsiOptimizationUnit,
    plan: &mut AbstractOperationPlan,
    modified_machines: &[MachineId],
) -> Result<(), OptimizationUnitBuildError> {
    assert_eq!(
        plan.functions.len(),
        unit.functions.rows.len(),
        "plan and unit function rosters must match when restoring blocks after inlining"
    );
    let mut is_modified = vec![false; unit.functions.rows.len()];
    let mut modified_indices = Vec::with_capacity(modified_machines.len());
    for &machine in modified_machines {
        if let Some(unit_index) = unit.function_index(machine)
            && !is_modified[unit_index]
        {
            is_modified[unit_index] = true;
            modified_indices.push(unit_index);
        }
    }
    for (unit_index, (abstract_function, unit_function)) in plan
        .functions
        .iter_mut()
        .zip(unit.functions.rows.iter_mut())
        .enumerate()
    {
        if is_modified[unit_index] {
            continue;
        }
        assert_eq!(
            abstract_function.machine, unit_function.machine,
            "plan and unit machine order must match when restoring unmodified blocks"
        );
        let taken_blocks = std::mem::take(&mut abstract_function.blocks);
        for (source_block, dest_block) in taken_blocks
            .into_iter()
            .zip(unit_function.blocks.iter_mut())
        {
            for (operation, node) in source_block
                .operations
                .into_iter()
                .zip(dest_block.nodes.iter_mut())
            {
                node.operation = operation;
            }
        }
    }
    if modified_indices.is_empty() {
        return Ok(());
    }
    let mut built = Vec::with_capacity(modified_indices.len());
    for unit_index in modified_indices {
        let abstract_function = &mut plan.functions[unit_index];
        let digest = super::identity::unit_encoding::function_row_digest(abstract_function);
        let rebuilt =
            reconstruct_psi_optimization_function_seed_taking_inner(abstract_function, true)?;
        built.push((unit_index, rebuilt, digest));
    }
    merge_refreshed_functions(unit, built);
    Ok(())
}

fn merge_refreshed_functions(
    unit: &mut PsiOptimizationUnit,
    built: Vec<(usize, PsiOptimizationFunction, [u8; 32])>,
) {
    for (unit_index, mut rebuilt, digest) in built {
        let previous = &mut unit.functions.rows[unit_index];
        if !previous.structural_places.is_empty() {
            if rebuilt.structural_places.len() > 16 {
                let mut existing_ids: Vec<semantic_vocabulary::PlaceId> = rebuilt
                    .structural_places
                    .iter()
                    .map(|entry| entry.id)
                    .collect();
                if !existing_ids.is_sorted() {
                    existing_ids.sort_unstable();
                }
                for prior_place in &previous.structural_places {
                    if existing_ids.binary_search(&prior_place.id).is_err() {
                        rebuilt.structural_places.push(*prior_place);
                    }
                }
            } else {
                for prior_place in &previous.structural_places {
                    if !rebuilt
                        .structural_places
                        .iter()
                        .any(|entry| entry.id == prior_place.id)
                    {
                        rebuilt.structural_places.push(*prior_place);
                    }
                }
            }
        }
        rebuilt.content_entry_claims = std::mem::take(&mut previous.content_entry_claims);
        rebuilt.verified_contract = previous.verified_contract.take();
        rebuilt.evidence_contract_lanes = std::mem::take(&mut previous.evidence_contract_lanes);
        rebuilt.declared_service_reach = std::mem::take(&mut previous.declared_service_reach);
        *previous = rebuilt;
        if let Some(slot) = unit.functions.row_digests.get_mut(unit_index) {
            *slot = digest;
        }
    }
    unit.functions.digest =
        super::identity::unit_encoding::combine_function_digests(&unit.functions.row_digests);
    unit.identity = recompute_psi_optimization_unit_identity(unit);
}

pub fn refresh_functions_after_abstract_inlining(
    unit: &mut PsiOptimizationUnit,
    plan: &AbstractOperationPlan,
    modified_machines: &[MachineId],
) -> Result<(), OptimizationUnitBuildError> {
    if modified_machines.is_empty() {
        return Ok(());
    }
    let mut work: Vec<(usize, usize, &AbstractFunction)> =
        Vec::with_capacity(modified_machines.len());
    for &machine in modified_machines {
        let Some(abstract_function) = plan.function(machine) else {
            continue;
        };
        let Some(unit_index) = unit.function_index(machine) else {
            continue;
        };
        let ops: usize = abstract_function
            .blocks
            .iter()
            .map(|block| block.operations.len())
            .sum();
        let weight = abstract_function
            .blocks
            .len()
            .saturating_mul(16)
            .saturating_add(ops);
        work.push((weight, unit_index, abstract_function));
    }
    let build_one = |(unit_index, abstract_function): (usize, &AbstractFunction)| -> Result<
        (usize, PsiOptimizationFunction, [u8; 32]),
        OptimizationUnitBuildError,
    > {
        let rebuilt = reconstruct_psi_optimization_function_seed(abstract_function)?;
        let digest = super::identity::unit_encoding::function_row_digest(abstract_function);
        Ok((unit_index, rebuilt, digest))
    };
    let built: Vec<(usize, PsiOptimizationFunction, [u8; 32])> = work
        .into_iter()
        .map(|(_, unit_index, abstract_function)| build_one((unit_index, abstract_function)))
        .collect::<Result<Vec<_>, _>>()?;
    merge_refreshed_functions(unit, built);
    Ok(())
}
