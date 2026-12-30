// Deterministically projects an `AbstractOperationPlan` into a bare `PsiOptimizationUnit` seed and its per-function `PsiOptimizationFunction` graphs without attaching admission authority.

use super::{
    AbstractFunction, AbstractOperation, AbstractOperationPlan, Arc, BlockId, EffectLink,
    InlineList, MachineId, ObligationId, OperationId, OptimizationBlock, OptimizationEdge,
    OptimizationFact, OptimizationNodeMetadata, OptimizationUnitIdentity, OwnershipEvent, PlaceId,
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
    MissingCatalogMachine(MachineId),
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

/// How `reconstruct_psi_optimization_unit` obtains function blocks from an
/// `AbstractOperationPlan`.
pub enum OptimizationPlanSource<'a> {
    /// Clones function blocks from `plan`, leaving `plan` untouched.
    Borrowed(&'a AbstractOperationPlan),
    /// Hashes each function and moves its blocks directly into the unit with
    /// zero deep clones, leaving `plan` headers intact and `function.blocks` empty.
    Taking(&'a mut AbstractOperationPlan),
}

/// Inputs and optional verified module context for constructing a
/// `PsiOptimizationUnit`.
pub struct OptimizationUnitRequest<'a> {
    pub work_schedule: WorkScheduleIdentity,
    pub lowering_target: Option<&'a str>,
    pub scalar_values: Option<&'a [u8]>,
    pub scope_provider_closure: Option<[u8; 32]>,
    /// When `Some(module)`, attaches verified module context immediately and
    /// computes the canonical unit identity once instead of twice.
    pub module_context: Option<&'a terminal_psi::TerminalModule>,
}

impl<'a> OptimizationUnitRequest<'a> {
    pub fn seed(work_schedule: WorkScheduleIdentity) -> Self {
        Self {
            work_schedule,
            lowering_target: None,
            scalar_values: None,
            scope_provider_closure: None,
            module_context: None,
        }
    }
}

pub fn reconstruct_psi_optimization_unit_seed(
    plan: &AbstractOperationPlan,
    work_schedule: WorkScheduleIdentity,
) -> Result<PsiOptimizationUnit, OptimizationUnitBuildError> {
    reconstruct_psi_optimization_unit(
        OptimizationPlanSource::Borrowed(plan),
        OptimizationUnitRequest::seed(work_schedule),
    )
}

/// Reconstructs a `PsiOptimizationUnit` from `source`, optionally attaching
/// verified module context in one pass so canonical unit identity is computed once.
pub fn reconstruct_psi_optimization_unit(
    source: OptimizationPlanSource<'_>,
    request: OptimizationUnitRequest<'_>,
) -> Result<PsiOptimizationUnit, OptimizationUnitBuildError> {
    reconstruct_psi_optimization_unit_in::<crate::function_ranges::SingleRange>(source, request)
}

pub fn reconstruct_psi_optimization_unit_in<Workers: crate::function_ranges::FunctionRanges>(
    source: OptimizationPlanSource<'_>,
    request: OptimizationUnitRequest<'_>,
) -> Result<PsiOptimizationUnit, OptimizationUnitBuildError> {
    let include_structural_places = request.module_context.is_none();
    let mut unit = build_psi_optimization_unit_unhashed::<Workers>(
        source,
        request.work_schedule,
        request.lowering_target,
        request.scalar_values,
        request.scope_provider_closure,
        include_structural_places,
    )?;
    if let Some(module) = request.module_context {
        super::proof::attach_verified_module_context_in::<Workers>(&mut unit, module)
            .map_err(OptimizationUnitBuildError::MissingCatalogMachine)?;
    } else {
        unit.identity = recompute_psi_optimization_unit_identity(&unit);
    }
    Ok(unit)
}

// The plan and the optimization unit attach different sites to block parameters.
fn map_block_parameters(
    parameters: &[ValueDefinition],
) -> Vec<abstract_operations::AbstractParameter> {
    parameters
        .iter()
        .map(|parameter| abstract_operations::AbstractParameter {
            value: parameter.value,
            scalar_type: parameter.scalar_type,
        })
        .collect()
}

// The plan, unit and row digests stay aligned. Assign matching, disjoint
// ranges by the operation count of the graph that currently owns the blocks.
fn map_inlining_ranges<Workers: crate::function_ranges::FunctionRanges, Output: Send>(
    plan: &mut AbstractOperationPlan,
    unit: &mut PsiOptimizationUnit,
    visit: impl Fn(
        usize,
        &mut [AbstractFunction],
        &mut [PsiOptimizationFunction],
        &mut [[u8; 32]],
    ) -> Output
    + Send
    + Sync,
) -> Vec<Output> {
    assert_eq!(
        plan.functions.len(),
        unit.functions.len(),
        "inlining requires matching function rosters"
    );
    assert_eq!(
        unit.functions.len(),
        unit.functions.row_digests.len(),
        "inlining requires one digest per function"
    );
    let ranges = crate::function_ranges::instruction_ranges(
        plan.functions
            .iter()
            .zip(&unit.functions)
            .map(|(function, row)| {
                if function.blocks.is_empty() {
                    row.operation_count().max(1)
                } else {
                    function
                        .blocks
                        .iter()
                        .map(|block| block.operations.len())
                        .sum::<usize>()
                        .max(1)
                }
            }),
        Workers::workers(),
    );
    let mut functions = plan.functions.as_mut_slice();
    let mut rows = unit.functions.rows.as_mut_slice();
    let mut digests = unit.functions.row_digests.as_mut();
    let mut jobs = Vec::with_capacity(ranges.len());
    for (range, _) in ranges {
        let (batch, remaining_functions) = functions.split_at_mut(range.len());
        let (matching, remaining_rows) = rows.split_at_mut(range.len());
        let (slots, remaining_digests) = digests.split_at_mut(range.len());
        jobs.push((range.start, batch, matching, slots));
        digests = remaining_digests;
        functions = remaining_functions;
        rows = remaining_rows;
    }
    Workers::map(jobs, |(start, functions, rows, digests)| {
        visit(start, functions, rows, digests)
    })
}

/// Transfer operation buffers to the inliner while retaining the metadata of
/// unchanged functions. The unit is unreadable until the matching refresh.
pub fn take_plan_blocks_for_inlining<Workers: crate::function_ranges::FunctionRanges>(
    plan: &mut AbstractOperationPlan,
    unit: &mut PsiOptimizationUnit,
) {
    map_inlining_ranges::<Workers, _>(plan, unit, |_, functions, rows, _| {
        for (target, source) in functions.iter_mut().zip(rows) {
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
                    structural_parameters: std::mem::take(&mut block.structural_parameters),
                    parameters: map_block_parameters(&block.parameters),
                    operations: std::mem::take(&mut block.operations),
                })
                .collect();
        }
    });
}

pub fn restore_plan_blocks(plan: &mut AbstractOperationPlan, unit: &PsiOptimizationUnit) {
    for (target, source) in plan.functions.iter_mut().zip(unit.functions.iter()) {
        if !target.blocks.is_empty() || source.blocks.is_empty() {
            continue;
        }
        target.blocks = source
            .blocks
            .iter()
            .map(|block| abstract_operations::AbstractBlock {
                block: block.id,
                structural_parameters: block.structural_parameters.clone(),
                parameters: map_block_parameters(&block.parameters),
                operations: block.operations.clone(),
            })
            .collect();
    }
}

fn check_machine_order(functions: &[AbstractFunction]) -> Result<(), OptimizationUnitBuildError> {
    if let Some(pair) = functions
        .windows(2)
        .find(|pair| pair[0].machine >= pair[1].machine)
    {
        return Err(OptimizationUnitBuildError::UnorderedMachine(
            pair[1].machine,
        ));
    }
    Ok(())
}

fn assemble_psi_optimization_unit(
    plan: &AbstractOperationPlan,
    work_schedule: WorkScheduleIdentity,
    lowering_target: Option<&str>,
    scalar_values: Option<&[u8]>,
    scope_provider_closure: Option<[u8; 32]>,
    functions: Vec<PsiOptimizationFunction>,
    row_digests: Vec<[u8; 32]>,
) -> PsiOptimizationUnit {
    let row_digests = row_digests.into_boxed_slice();
    let digest = super::identity::unit_encoding::combine_function_digests(&row_digests);
    // Placeholder identity replaced by caller or `attach_verified_module_context`.
    PsiOptimizationUnit {
        identity: OptimizationUnitIdentity::from_canonical_bytes(b"pending canonical content"),
        psi: plan.psi,
        work_schedule,
        scope_provider_closure,
        lowering_target: lowering_target.map(Arc::from),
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
    }
}

fn build_psi_optimization_unit_unhashed<Workers: crate::function_ranges::FunctionRanges>(
    source: OptimizationPlanSource<'_>,
    work_schedule: WorkScheduleIdentity,
    lowering_target: Option<&str>,
    scalar_values: Option<&[u8]>,
    scope_provider_closure: Option<[u8; 32]>,
    include_structural_places: bool,
) -> Result<PsiOptimizationUnit, OptimizationUnitBuildError> {
    let (plan, functions, row_digests) = match source {
        OptimizationPlanSource::Borrowed(plan) => {
            check_machine_order(&plan.functions)?;
            let mut functions = Vec::with_capacity(plan.functions.len());
            let mut row_digests = Vec::with_capacity(plan.functions.len());
            for function in &plan.functions {
                let row = reconstruct_psi_optimization_function_seed_inner(
                    function,
                    include_structural_places,
                )?;
                let digest = super::identity::unit_encoding::function_row_digest(function);
                functions.push(row);
                row_digests.push(digest);
            }
            (plan, functions, row_digests)
        }
        OptimizationPlanSource::Taking(plan) => {
            check_machine_order(&plan.functions)?;
            let mut functions = Vec::with_capacity(plan.functions.len());
            let mut row_digests = Vec::with_capacity(plan.functions.len());
            let worker_count = Workers::workers();
            let chunks: Vec<&mut [AbstractFunction]> =
                if worker_count <= 1 || plan.functions.len() <= 1 {
                    if plan.functions.is_empty() {
                        Vec::new()
                    } else {
                        vec![plan.functions.as_mut_slice()]
                    }
                } else {
                    let ranges = crate::function_ranges::instruction_ranges(
                        plan.functions.iter().map(|function| {
                            function
                                .blocks
                                .iter()
                                .map(|block| block.operations.len())
                                .sum::<usize>()
                                .max(1)
                        }),
                        worker_count,
                    );
                    let mut remaining = plan.functions.as_mut_slice();
                    let mut split_chunks = Vec::with_capacity(ranges.len());
                    for (range, _) in ranges {
                        let (head, tail) = remaining.split_at_mut(range.len());
                        split_chunks.push(head);
                        remaining = tail;
                    }
                    split_chunks
                };
            let parts = Workers::map(chunks, |chunk| {
                let mut rows = Vec::with_capacity(chunk.len());
                let mut digests = Vec::with_capacity(chunk.len());
                let mut scratch_uses = Vec::new();
                for function in chunk {
                    // Hash the intact body before moving its blocks. Keep
                    // the digest and its row in the same ordered range.
                    digests.push(super::identity::unit_encoding::function_row_digest(
                        function,
                    ));
                    rows.push(
                        reconstruct_psi_optimization_function_seed_taking_with_scratch(
                            function,
                            include_structural_places,
                            &mut scratch_uses,
                        )?,
                    );
                }
                Ok::<_, OptimizationUnitBuildError>((rows, digests))
            });
            for part in parts {
                let (rows, digests) = part?;
                functions.extend(rows);
                row_digests.extend(digests);
            }
            (&*plan, functions, row_digests)
        }
    };
    Ok(assemble_psi_optimization_unit(
        plan,
        work_schedule,
        lowering_target,
        scalar_values,
        scope_provider_closure,
        functions,
        row_digests,
    ))
}

pub fn reconstruct_psi_optimization_function_seed(
    function: &AbstractFunction,
) -> Result<PsiOptimizationFunction, OptimizationUnitBuildError> {
    reconstruct_psi_optimization_function_seed_inner(function, true)
}

pub fn reconstruct_psi_optimization_function_seed_taking(
    function: &mut AbstractFunction,
) -> Result<PsiOptimizationFunction, OptimizationUnitBuildError> {
    reconstruct_psi_optimization_function_seed_taking_inner(function, true)
}

trait AbstractBlockSource {
    type ParametersRef: AsRef<[abstract_operations::AbstractParameter]>;

    fn as_slice(&self) -> &[abstract_operations::AbstractBlock];

    fn into_block_parts(
        self,
    ) -> impl ExactSizeIterator<
        Item = (
            BlockId,
            Self::ParametersRef,
            Vec<terminal_psi::StructuralParameterDeclaration>,
            Vec<AbstractOperation>,
        ),
    >;
}

impl<'blocks> AbstractBlockSource for &'blocks [abstract_operations::AbstractBlock] {
    type ParametersRef = &'blocks [abstract_operations::AbstractParameter];

    fn as_slice(&self) -> &[abstract_operations::AbstractBlock] {
        self
    }

    fn into_block_parts(
        self,
    ) -> impl ExactSizeIterator<
        Item = (
            BlockId,
            Self::ParametersRef,
            Vec<terminal_psi::StructuralParameterDeclaration>,
            Vec<AbstractOperation>,
        ),
    > {
        self.iter().map(|entry| {
            (
                entry.block,
                entry.parameters.as_slice(),
                entry.structural_parameters.clone(),
                entry.operations.clone(),
            )
        })
    }
}

impl AbstractBlockSource for Vec<abstract_operations::AbstractBlock> {
    type ParametersRef = Vec<abstract_operations::AbstractParameter>;

    fn as_slice(&self) -> &[abstract_operations::AbstractBlock] {
        self.as_slice()
    }

    fn into_block_parts(
        self,
    ) -> impl ExactSizeIterator<
        Item = (
            BlockId,
            Self::ParametersRef,
            Vec<terminal_psi::StructuralParameterDeclaration>,
            Vec<AbstractOperation>,
        ),
    > {
        self.into_iter().map(|entry| {
            (
                entry.block,
                entry.parameters,
                entry.structural_parameters,
                entry.operations,
            )
        })
    }
}

fn reconstruct_psi_optimization_function_seed_inner(
    function: &AbstractFunction,
    include_structural_places: bool,
) -> Result<PsiOptimizationFunction, OptimizationUnitBuildError> {
    let mut scratch_uses = Vec::new();
    reconstruct_psi_optimization_function_seed_with(
        function,
        function.blocks.as_slice(),
        include_structural_places,
        &mut scratch_uses,
    )
}

fn reconstruct_psi_optimization_function_seed_taking_inner(
    function: &mut AbstractFunction,
    include_structural_places: bool,
) -> Result<PsiOptimizationFunction, OptimizationUnitBuildError> {
    let mut scratch_uses = Vec::new();
    reconstruct_psi_optimization_function_seed_taking_with_scratch(
        function,
        include_structural_places,
        &mut scratch_uses,
    )
}

fn reconstruct_psi_optimization_function_seed_taking_with_scratch(
    function: &mut AbstractFunction,
    include_structural_places: bool,
    scratch_uses: &mut Vec<ValueUse>,
) -> Result<PsiOptimizationFunction, OptimizationUnitBuildError> {
    let source_blocks = std::mem::take(&mut function.blocks);
    reconstruct_psi_optimization_function_seed_with(
        function,
        source_blocks,
        include_structural_places,
        scratch_uses,
    )
}

fn reconstruct_psi_optimization_function_seed_with<S: AbstractBlockSource>(
    function: &AbstractFunction,
    source_blocks: S,
    include_structural_places: bool,
    scratch_uses: &mut Vec<ValueUse>,
) -> Result<PsiOptimizationFunction, OptimizationUnitBuildError> {
    let block_slice = source_blocks.as_slice();
    if block_slice.is_empty() {
        return Err(OptimizationUnitBuildError::MissingBlocks(function.machine));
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
        let mut places = Vec::with_capacity(function.structural_parameters.len() + result_count);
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
            + block_slice.len().saturating_mul(2),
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
    let mut previous_block = None;
    for entry in block_slice {
        if previous_block.is_some_and(|previous| previous >= entry.block) {
            return Err(OptimizationUnitBuildError::UnorderedBlock(
                function.machine,
                entry.block,
            ));
        }
        previous_block = Some(entry.block);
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
    // Assign strictly sequential effect tokens across blocks and nodes in
    // linear order so each node's output token feeds the next node's input.
    let mut effect_token = 0u64;
    let mut blocks = Vec::with_capacity(block_slice.len());
    for (block_id, block_parameters, structural_parameters, operations) in
        source_blocks.into_block_parts()
    {
        let block_parameter_rows = block_parameters
            .as_ref()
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
        let mut metadata = Vec::with_capacity(operations.len());
        for (local_index, operation) in operations.iter().enumerate() {
            let node = u32::try_from(local_index)
                .map_err(|_| OptimizationUnitBuildError::NodeIndexOverflow(function.machine))?;
            let provenance = operation_node_provenance(operation);
            let work = provenance.map_ref(|&site| WorkSettlement { site, units: 1 });
            let definitions = InlineList::from_option(operation_definition(operation).map(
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
            for_each_operation_use(operation, |value| {
                scratch_uses.push(ValueUse {
                    value,
                    block: block_id,
                    node,
                });
            });
            let uses = InlineList::from_slice_cloned(scratch_uses);
            collect_places(operation, &mut declared_places);
            if include_structural_places {
                collect_operation_structural_places(operation, &mut structural_places);
            }
            collect_fact(operation, &mut facts);
            let ownership = operation_ownership(operation);
            let successors = operation_edges(operation);
            metadata.push(OptimizationNodeMetadata {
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
        blocks.push(OptimizationBlock::new(
            block_id,
            structural_parameters,
            block_parameter_rows,
            operations,
            metadata.into_boxed_slice(),
        ));
    }

    super::structural_places::sort_and_dedup_strict(&mut declared_places);
    if structural_places.len() > 1 && !structural_places.is_sorted_by_key(|row| row.id) {
        structural_places.sort_unstable_by_key(|row| row.id);
    }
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
        structural_parameters: std::sync::Arc::clone(&function.structural_parameters),
        structural_places: structural_places.into(),
        result: function.result.clone(),
        declared_places,
        entry_claim_declarations: std::sync::Arc::clone(&function.entry_claims),
        block_entry_claims: std::sync::Arc::clone(&function.block_entry_claims),
        contract_custody_digest: None,
        entry_claims,
        published_service_ceiling: std::sync::Arc::clone(&function.published_service_ceiling),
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
    if let abstract_operations::establish_record_or_case_pattern!(psi_operation, fields, ..) =
        operation
    {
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
    } else if let AbstractOperation::BooleanConstant {
        psi_operation,
        result,
        value,
        ..
    } = operation
    {
        facts.push(OptimizationFact::BooleanConstant {
            value: *result,
            constant: *value,
            support: *psi_operation,
        });
    } else if let AbstractOperation::IntegerConstant {
        psi_operation,
        result,
        value,
        ..
    } = operation
    {
        facts.push(OptimizationFact::IntegerConstant {
            value: *result,
            constant: *value,
            support: *psi_operation,
        });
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
        O::IntegerConstant {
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
        O::BoundaryCall { arguments, .. }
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
            a: first_operand,
            b: second_operand,
            c: third_operand,
            result,
            ..
        }
        | O::PackedFloatTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            result,
            ..
        } => {
            places.extend([
                result.place,
                first_operand.place,
                second_operand.place,
                third_operand.place,
            ]);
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
        } if claim_transfers.is_empty() => InlineList::Empty,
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
pub fn refresh_functions_after_abstract_inlining_taking<
    Workers: crate::function_ranges::FunctionRanges,
>(
    unit: &mut PsiOptimizationUnit,
    plan: &mut AbstractOperationPlan,
    modified_machines: &[MachineId],
) -> Result<(), OptimizationUnitBuildError> {
    if rebuild_rows_taking::<Workers>(unit, plan, modified_machines)? {
        refresh_inlined_identity(unit);
    }
    Ok(())
}

fn rebuild_rows_taking<Workers: crate::function_ranges::FunctionRanges>(
    unit: &mut PsiOptimizationUnit,
    plan: &mut AbstractOperationPlan,
    modified_machines: &[MachineId],
) -> Result<bool, OptimizationUnitBuildError> {
    let mut modified = vec![false; unit.functions.len()];
    for &machine in modified_machines {
        if let Some(index) = unit.function_index(machine) {
            modified[index] = true;
        }
    }
    let parts = map_inlining_ranges::<Workers, _>(plan, unit, |start, functions, rows, digests| {
        let mut scratch_uses = Vec::new();
        let mut existing_ids = Vec::new();
        let mut merged = Vec::new();
        for (offset, (function, row)) in functions.iter_mut().zip(rows).enumerate() {
            assert_eq!(
                function.machine, row.machine,
                "inlining must preserve machine order"
            );
            let index = start + offset;
            if modified[index] {
                // Release the stale metadata before deriving it for this graph.
                row.blocks = Vec::new();
                row.facts = Vec::new();
                // Digest the intact, rewritten graph before moving its operations.
                let digest = super::identity::unit_encoding::function_row_digest(function);
                let replacement = reconstruct_psi_optimization_function_seed_taking_with_scratch(
                    function,
                    true,
                    &mut scratch_uses,
                )?;
                install_inlined_function(row, replacement, &mut existing_ids, &mut merged);
                digests[offset] = digest;
            } else {
                let blocks = std::mem::take(&mut function.blocks);
                assert_eq!(blocks.len(), row.blocks.len(), "unmodified block roster");
                for (block, original) in blocks.into_iter().zip(&mut row.blocks) {
                    assert_eq!(
                        block.operations.len(),
                        original.metadata.len(),
                        "unmodified operation roster"
                    );
                    original.structural_parameters = block.structural_parameters;
                    original.operations = block.operations;
                }
            }
        }
        Ok::<_, OptimizationUnitBuildError>(())
    });
    // Ranges and their first failures are in machine order. Publish the
    // combined identity only once all ranges have succeeded.
    for part in parts {
        part?;
    }
    Ok(modified.contains(&true))
}

fn install_inlined_function(
    previous: &mut PsiOptimizationFunction,
    mut rebuilt: PsiOptimizationFunction,
    existing_ids: &mut Vec<PlaceId>,
    merged: &mut Vec<StructuralPlaceDeclaration>,
) {
    if !previous.structural_places.is_empty() {
        merged.clear();
        let indexed = rebuilt.structural_places.len() > 16;
        if indexed {
            existing_ids.clear();
            existing_ids.extend(rebuilt.structural_places.iter().map(|entry| entry.id));
            if !existing_ids.is_sorted() {
                existing_ids.sort_unstable();
            }
        }
        for prior_place in previous.structural_places.iter() {
            let exists = if indexed {
                existing_ids.binary_search(&prior_place.id).is_ok()
            } else {
                let current = if merged.is_empty() {
                    rebuilt.structural_places.as_ref()
                } else {
                    merged.as_slice()
                };
                current.iter().any(|entry| entry.id == prior_place.id)
            };
            if !exists {
                if merged.is_empty() {
                    merged.extend_from_slice(&rebuilt.structural_places);
                }
                merged.push(*prior_place);
            }
        }
        if !merged.is_empty() {
            if merged.len() > 1 && !merged.is_sorted_by_key(|row| row.id) {
                merged.sort_unstable_by_key(|row| row.id);
            }
            rebuilt.structural_places = Arc::from(merged.as_slice());
        }
    }
    rebuilt.contract_custody_digest = previous.contract_custody_digest.take();
    *previous = rebuilt;
}

pub fn refresh_inlined_identity(unit: &mut PsiOptimizationUnit) {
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
    rebuild_rows(unit, plan, modified_machines)?;
    refresh_inlined_identity(unit);
    Ok(())
}

impl PsiOptimizationUnit {
    /// Finish a pending obligation attachment even if inlining changed no
    /// bodies or pruning removed every changed machine.
    pub fn finish_abstract_inlining<Workers: crate::function_ranges::FunctionRanges>(
        &mut self,
        source: OptimizationPlanSource<'_>,
        modified_machines: &[MachineId],
    ) -> Result<(), OptimizationUnitBuildError> {
        match source {
            OptimizationPlanSource::Taking(plan) => {
                rebuild_rows_taking::<Workers>(self, plan, modified_machines)?;
            }
            OptimizationPlanSource::Borrowed(plan) => rebuild_rows(self, plan, modified_machines)?,
        }
        refresh_inlined_identity(self);
        Ok(())
    }
}

fn rebuild_rows(
    unit: &mut PsiOptimizationUnit,
    plan: &AbstractOperationPlan,
    modified_machines: &[MachineId],
) -> Result<(), OptimizationUnitBuildError> {
    let mut built = Vec::with_capacity(modified_machines.len());
    for &machine in modified_machines {
        let Some(abstract_function) = plan.function(machine) else {
            continue;
        };
        let Some(unit_index) = unit.function_index(machine) else {
            continue;
        };
        let rebuilt = reconstruct_psi_optimization_function_seed(abstract_function)?;
        let digest = super::identity::unit_encoding::function_row_digest(abstract_function);
        built.push((unit_index, rebuilt, digest));
    }
    let mut existing_ids = Vec::new();
    let mut merged = Vec::new();
    for (index, rebuilt, digest) in built {
        install_inlined_function(
            &mut unit.functions.rows[index],
            rebuilt,
            &mut existing_ids,
            &mut merged,
        );
        unit.functions.row_digests[index] = digest;
    }
    Ok(())
}

/// Drop unreachable functions from `plan` and `unit` in lockstep after abstract
/// inlining and cross-ISA probe folding, keeping surviving row digests aligned
/// and recomputing the canonical unit digest and identity.
pub fn prune_unreachable_functions_after_abstract_inlining(
    unit: &mut PsiOptimizationUnit,
    plan: &mut AbstractOperationPlan,
    keep: &[bool],
) {
    prune_unreachable_functions_after_abstract_inlining_inner(unit, plan, keep, true);
}

/// Prunes unreachable functions without recomputing `unit.identity` when the
/// caller will immediately run `refresh_functions_after_abstract_inlining_taking`,
/// avoiding rebuilding and hashing dead functions and computing the unit digest twice.
pub fn prune_unreachable_functions_before_refresh(
    unit: &mut PsiOptimizationUnit,
    plan: &mut AbstractOperationPlan,
    keep: &[bool],
) -> bool {
    prune_unreachable_functions_after_abstract_inlining_inner(unit, plan, keep, false)
}

fn prune_unreachable_functions_after_abstract_inlining_inner(
    unit: &mut PsiOptimizationUnit,
    plan: &mut AbstractOperationPlan,
    keep: &[bool],
    recompute_identity: bool,
) -> bool {
    assert_eq!(
        plan.functions.len(),
        unit.functions.rows.len(),
        "plan and unit function rosters must match when pruning unreachable functions"
    );
    assert_eq!(
        keep.len(),
        plan.functions.len(),
        "reachability mask length must match function count when pruning unreachable functions"
    );
    if keep.iter().all(|&flag| flag) {
        return false;
    }
    let mut plan_cursor = 0usize;
    plan.functions.retain(|_| {
        let retain = keep[plan_cursor];
        plan_cursor += 1;
        retain
    });
    let mut row_cursor = 0usize;
    unit.functions.rows.retain(|_| {
        let retain = keep[row_cursor];
        row_cursor += 1;
        retain
    });
    let mut surviving_digests = Vec::with_capacity(unit.functions.rows.len());
    for (index, digest) in unit.functions.row_digests.iter().enumerate() {
        if keep[index] {
            surviving_digests.push(*digest);
        }
    }
    unit.functions.row_digests = surviving_digests.into_boxed_slice();
    if recompute_identity {
        unit.functions.digest =
            super::identity::unit_encoding::combine_function_digests(&unit.functions.row_digests);
    }
    if !unit.accepted_obligation_facts.is_empty() {
        let mut surviving_machines: Vec<MachineId> = plan
            .functions
            .iter()
            .map(|function| function.machine)
            .collect();
        if surviving_machines.len() > 1 && !surviving_machines.is_sorted() {
            surviving_machines.sort_unstable();
        }
        let mut inlined_operations: Vec<(MachineId, OperationId)> = Vec::new();
        let mut inlined_edges: Vec<(MachineId, semantic_vocabulary::EdgeId)> = Vec::new();
        let mut inlined_blocks: Vec<(MachineId, BlockId)> = Vec::new();
        let mut inlined_obligations: Vec<(MachineId, ObligationId)> = Vec::new();
        for function in &plan.functions {
            let origins = &function.inlined_origins;
            for row in origins.operations() {
                if surviving_machines
                    .binary_search(&row.origin_machine)
                    .is_err()
                {
                    inlined_operations.push((row.origin_machine, row.origin_operation));
                }
            }
            for row in origins.edges() {
                if surviving_machines
                    .binary_search(&row.origin_machine)
                    .is_err()
                {
                    inlined_edges.push((row.origin_machine, row.origin_edge));
                }
            }
            for row in origins.blocks() {
                if surviving_machines
                    .binary_search(&row.origin_machine)
                    .is_err()
                {
                    inlined_blocks.push((row.origin_machine, row.origin_block));
                }
            }
            for row in origins.obligations() {
                if surviving_machines
                    .binary_search(&row.origin_machine)
                    .is_err()
                {
                    inlined_obligations.push((row.origin_machine, row.origin_obligation));
                }
            }
        }
        inlined_operations.sort_unstable();
        inlined_operations.dedup();
        inlined_edges.sort_unstable();
        inlined_edges.dedup();
        inlined_blocks.sort_unstable();
        inlined_blocks.dedup();
        inlined_obligations.sort_unstable();
        inlined_obligations.dedup();
        unit.accepted_obligation_facts.retain(|fact| {
            if surviving_machines.binary_search(&fact.machine).is_ok()
                || inlined_obligations
                    .binary_search(&(fact.machine, fact.obligation))
                    .is_ok()
            {
                return true;
            }
            match fact.owner.sealed_site_owner() {
                operation_evidence::fact_transport::SealedSiteOwner::Operation(operation) => {
                    inlined_operations
                        .binary_search(&(fact.machine, operation))
                        .is_ok()
                }
                operation_evidence::fact_transport::SealedSiteOwner::Edge(edge) => {
                    inlined_edges.binary_search(&(fact.machine, edge)).is_ok()
                }
                operation_evidence::fact_transport::SealedSiteOwner::Terminator(block) => {
                    inlined_blocks.binary_search(&(fact.machine, block)).is_ok()
                }
            }
        });
    }
    if recompute_identity {
        unit.identity = recompute_psi_optimization_unit_identity(unit);
    }
    true
}
