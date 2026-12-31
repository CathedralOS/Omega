// We drive mandatory target-operation legalization
// and the standalone plan validators (`verify_execution_plan` and
// `verify_target_operation_plan_with_closed_module`). Each target row already
// carries the identity and obligations of the operation it came from, so
// `prepare_function_rosters` authorizes installed interrupts and boundary
// origins, derives legalized function rosters and closes every scalar type
// against the accepted module's `ModuleTypes`. `seal_execution_plan` builds machine-ordered function
// ABIs with entry scalar codecs, attaches sealed callable-invocation facts,
// and seals the resulting `LegalizedOperationPlan` with our validator identity
// so downstream instruction selection reads closed types and never consults
// earlier executable bodies.
//
// Ordinary compilation trusts predecessor
// stage contracts; full row-for-row target-to-source correspondence replay
// (`verify_execution_plan` and `verify_target_source_correspondence`) runs
// only on explicit validator requests and in tests.

pub(in crate::preparation) mod control;
pub(in crate::preparation) mod instruction;
pub(crate) mod model;
pub(crate) mod obligations;
pub(crate) mod runtime_indices;
pub(in crate::preparation) mod scalar_graph;
#[path = "source/source.rs"]
pub(in crate::preparation) mod source;

pub use model::LegalizationError;
pub(crate) use model::legalization_validator_identity;

use abstract_operations::AbstractOperationPlan;
use legalized_operations::LegalizedOperationPlan;
use scalar_graph::call_origin::validate_boundary_origins;
use target_operations::TargetOperationPlan;

/// The facts of the optimized program that preparation joins to target rows.
#[derive(Debug, Clone, Copy)]
pub struct PreparationEvidence<'input> {
    pub optimization_unit: optimization_core::OptimizationUnitIdentity,
    pub work_schedule: semantic_vocabulary::WorkScheduleIdentity,
    pub accepted_obligation_facts: &'input [optimization_unit::AcceptedObligationFact],
}

/// These are the only facts from instruction rows that plan sealing needs.
/// Collect them before projection consumes each function's control graph.
struct OperationUses {
    installations: arena::NormalizedIdentitySet<(
        semantic_vocabulary::MachineId,
        semantic_vocabulary::OperationId,
    )>,
    workers: arena::IdSet<semantic_vocabulary::MachineId>,
}

impl OperationUses {
    fn collect(target: &TargetOperationPlan) -> Self {
        let mut summary = OperationUseSummary::default();
        for function in &target.functions {
            summary.record(function);
        }
        summary.finish()
    }
}

#[derive(Default)]
struct OperationUseSummary {
    installations: Vec<(
        semantic_vocabulary::MachineId,
        semantic_vocabulary::OperationId,
    )>,
    workers: Vec<semantic_vocabulary::MachineId>,
}

impl OperationUseSummary {
    #[inline]
    fn record_operation(
        &mut self,
        machine: semantic_vocabulary::MachineId,
        operation: &target_operations::TargetUnitOperation,
    ) {
        use target_vocabulary::FixedActivationAction as Action;
        if let Some(id) = operation.installation_operation() {
            self.installations.push((machine, id));
        }
        if let target_operations::TargetUnitOperation::NormalizedForeignCall { binding, .. } =
            operation
            && let Some(fixed) = binding.fixed_activation()
            && let Action::Prepare { worker, .. }
            | Action::Step { worker, .. }
            | Action::StepSplit { worker, .. } = fixed.action
        {
            self.workers.push(worker);
        }
    }

    fn record(&mut self, function: &target_operations::TargetFunction) {
        for operation in function.graph.operations() {
            self.record_operation(function.machine, operation);
        }
    }

    fn finish(self) -> OperationUses {
        let mut workers = arena::IdSet::default();
        for worker in self.workers {
            workers.insert(worker);
        }
        OperationUses {
            installations: arena::NormalizedIdentitySet::from_normalized_identities(
                self.installations,
            ),
            workers,
        }
    }
}

/// Prepare external entry conversions while the accepted referent types are
/// available. Unsupported conversions stay explicit for internal-only calls.
fn entry_scalar_codecs_parts(
    machine: semantic_vocabulary::MachineId,
    call_plan: &calling_conventions::CallPlan,
    scalar_parameter_count: usize,
    structural_parameters: &[target_operations::TargetStructuralParameter],
    structural_types: &structural_storage::structural_type_catalog::StructuralTypeCatalog,
    types: &crate::preparation::native_geometry::ModuleTypes,
) -> Result<Vec<Option<u64>>, LegalizationError> {
    let fail = |reason| LegalizationError::InstructionMetadata {
        machine: Some(machine),
        operation: None,
        reason,
    };
    call_plan
        .parameters
        .iter()
        .enumerate()
        .map(|(ordinal, placement)| {
            if placement.shape.class != calling_conventions::ValueClass::BorrowedScalarReference {
                return Ok(Some(0));
            }
            let structural = ordinal
                .checked_sub(scalar_parameter_count)
                .and_then(|index| structural_parameters.get(index))
                .ok_or_else(|| fail("scalar entry conversion has no structural parameter"))?;
            let declaration = structural_storage::structural_type_catalog::unique_structural_type(
                structural_types.iter(),
                structural.structural_type,
            )
            .ok_or_else(|| fail("scalar entry conversion has no unique referent declaration"))?;
            let terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar) = declaration.shape
            else {
                return Err(fail("scalar entry conversion referent is not primitive"));
            };
            let scalar = types.scalar(scalar).ok_or_else(|| {
                fail("scalar entry conversion referent is not an accepted closed type")
            })?;
            Ok(runtime_abi::ScalarStorageCodec::from_closed_scalar(scalar)
                .and_then(runtime_abi::ScalarStorageCodec::encode))
        })
        .collect()
}

fn entry_scalar_codecs(
    function: &target_operations::TargetFunction,
    types: &crate::preparation::native_geometry::ModuleTypes,
) -> Result<Vec<Option<u64>>, LegalizationError> {
    entry_scalar_codecs_parts(
        function.machine,
        &function.graph.call_plan,
        function.graph.scalar_parameters.len(),
        &function.graph.parameters,
        &function.graph.structural_types,
        types,
    )
}

type FunctionAbis = std::sync::Arc<[legalized_operations::LegalizedFunctionAbi]>;

fn close_pending_function_abi(
    function: &mut crate::target_lowering::control_flow::LoweredPendingFunction,
    verified_input: Option<&verified_optimization_input::AdmittedLoweringFacts>,
    types: &crate::preparation::native_geometry::ModuleTypes,
) -> Result<legalized_operations::LegalizedFunctionAbi, LegalizationError> {
    let normalize_scalar = |scalar_type: semantic_vocabulary::ScalarType| {
        types
            .scalar(scalar_type)
            .ok_or(LegalizationError::InstructionMetadata {
                machine: Some(function.machine),
                operation: None,
                reason: "function ABI scalar is absent from the accepted closed types",
            })
            .map(|closed| closed.as_checking())
    };
    let mut scalar_parameters = std::mem::take(&mut function.scalar_parameters);
    for value in &mut scalar_parameters {
        value.scalar_type = normalize_scalar(value.scalar_type)?;
    }
    let mut scalar = function.scalar_abi.take();
    if let Some(abi) = &mut scalar {
        for value in abi.parameters.iter_mut().chain(abi.result.iter_mut()) {
            value.scalar_type = normalize_scalar(value.scalar_type)?;
        }
    }
    let mut mixed_structural_scalar = function.mixed_structural_scalar_abi.take();
    if let Some(abi) = &mut mixed_structural_scalar {
        for value in abi
            .scalar_parameters
            .iter_mut()
            .chain(std::iter::once(&mut abi.result))
        {
            value.scalar_type = normalize_scalar(value.scalar_type)?;
        }
    }
    let entry_scalar_codecs = entry_scalar_codecs_parts(
        function.machine,
        &function.call_plan,
        scalar_parameters.len(),
        &function.parameters,
        &function.structural_types,
        types,
    )?
    .into();
    let structural_parameters = std::mem::take(&mut function.parameters).into();
    Ok(legalized_operations::LegalizedFunctionAbi {
        ordinary_entry: None,
        assembly_return: function.assembly_return,
        assembly_register_versions: verified_input
            .and_then(|facts| facts.assembly_call_plan(function.machine))
            .map_or_else(
                || std::sync::Arc::from([]),
                |plan| std::sync::Arc::from(plan.assembly_register_versions.as_slice()),
            ),
        assembly_hardware_entry: function.assembly_hardware_entry,
        assembly_verbatim: function.assembly_verbatim,
        machine: function.machine,
        call_plan: function.call_plan.clone(),
        entry_scalar_codecs,
        scalar_parameters: scalar_parameters.into(),
        structural_parameters,
        scalar,
        mixed_structural_scalar,
    })
}

fn close_function_abi(
    function: &target_operations::TargetFunction,
    types: &crate::preparation::native_geometry::ModuleTypes,
) -> Result<legalized_operations::LegalizedFunctionAbi, LegalizationError> {
    let normalize_scalar = |scalar_type: semantic_vocabulary::ScalarType| {
        types
            .scalar(scalar_type)
            .ok_or(LegalizationError::InstructionMetadata {
                machine: Some(function.machine),
                operation: None,
                reason: "function ABI scalar is absent from the accepted closed types",
            })
            .map(|closed| closed.as_checking())
    };
    let mut scalar_parameters_changed = false;
    for value in function.graph.scalar_parameters.iter() {
        if normalize_scalar(value.scalar_type)? != value.scalar_type {
            scalar_parameters_changed = true;
        }
    }
    let scalar_parameters = if scalar_parameters_changed {
        function
            .graph
            .scalar_parameters
            .iter()
            .map(|value| {
                let mut normalized = value.clone();
                normalized.scalar_type = normalize_scalar(value.scalar_type)?;
                Ok(normalized)
            })
            .collect::<Result<Vec<_>, LegalizationError>>()?
            .into()
    } else {
        std::sync::Arc::clone(&function.graph.scalar_parameters)
    };
    let mut scalar = function.scalar_abi.clone();
    if let Some(abi) = &mut scalar {
        for value in abi.parameters.iter_mut().chain(abi.result.iter_mut()) {
            value.scalar_type = normalize_scalar(value.scalar_type)?;
        }
    }
    let mut mixed_structural_scalar = function.mixed_structural_scalar_abi.clone();
    if let Some(abi) = &mut mixed_structural_scalar {
        for value in abi
            .scalar_parameters
            .iter_mut()
            .chain(std::iter::once(&mut abi.result))
        {
            value.scalar_type = normalize_scalar(value.scalar_type)?;
        }
    }
    let abi = legalized_operations::LegalizedFunctionAbi {
        ordinary_entry: None,
        assembly_return: function.assembly_return,
        assembly_register_versions: std::sync::Arc::clone(&function.assembly_register_versions),
        assembly_hardware_entry: function.assembly_hardware_entry,
        assembly_verbatim: function.assembly_verbatim,
        machine: function.machine,
        call_plan: function.graph.call_plan.clone(),
        entry_scalar_codecs: entry_scalar_codecs(function, types)?.into(),
        scalar_parameters,
        structural_parameters: std::sync::Arc::clone(&function.graph.parameters),
        scalar,
        mixed_structural_scalar,
    };
    Ok(abi)
}

fn function_abis(
    workers: &arena::IdSet<semantic_vocabulary::MachineId>,
    target: &TargetOperationPlan,
    types: &crate::preparation::native_geometry::ModuleTypes,
) -> Result<FunctionAbis, LegalizationError> {
    let abis = target
        .functions
        .iter()
        .map(|function| close_function_abi(function, types))
        .collect::<Result<_, _>>()?;
    finish_function_abis(workers, target, abis)
}

/// Any caller can activate a fixed worker, including a later function.
/// Resolve ordinary entries after the ordered join, using only closed calls.
fn finish_function_abis(
    workers: &arena::IdSet<semantic_vocabulary::MachineId>,
    target: &TargetOperationPlan,
    mut abis: Vec<legalized_operations::LegalizedFunctionAbi>,
) -> Result<FunctionAbis, LegalizationError> {
    for abi in &mut abis {
        let worker = workers.contains(abi.machine);
        abi.ordinary_entry = if worker || abi.machine == target.entry {
            let call = &abi.call_plan;
            let signature = calling_conventions::CallSignature {
                parameters: call
                    .parameters
                    .iter()
                    .map(|parameter| parameter.shape)
                    .collect(),
                result: call.result.as_ref().map(|result| result.shape),
            };
            let entry = calling_conventions::evaluate_ordinary_boundary_entry_plan(
                calling_conventions::CallingPolicy::native_for_target(target.target),
                &signature,
            );
            match entry {
                Ok(plan) => Some(std::sync::Arc::new(plan)),
                Err(_) if !worker => None,
                Err(_) => {
                    return Err(LegalizationError::InstructionMetadata {
                        machine: Some(abi.machine),
                        operation: None,
                        reason: "fixed worker has no ordinary entry ABI",
                    });
                }
            }
        } else {
            None
        };
    }
    if !abis.is_sorted_by_key(|row| row.machine) {
        abis.sort_unstable_by_key(|row| row.machine);
    }
    if abis
        .windows(2)
        .any(|pair| pair[0].machine == pair[1].machine)
    {
        return Err(LegalizationError::custody());
    }
    Ok(abis.into())
}

/// Build the execution plan from the target operations stage 04 lowered.
///
/// Every target row keeps the identity and obligations of the operation it
/// came from, so this reads the target program and the optimized program's
/// facts; it never reads an earlier executable body. A fact or type the plan
/// needs and cannot find refuses the program here, before selection starts.
/// Every scalar type the plan states is closed here against the accepted
/// module's types, so selection reads closed types and asks no module.
#[cfg(any(test, feature = "test-support"))]
pub fn prepare_execution_plan(
    target: &TargetOperationPlan,
    evidence: PreparationEvidence<'_>,
    origins: crate::preparation::BoundaryOriginFacts<'_>,
    callable_invocations: &crate::preparation::PreparedCallableInvocations,
    installed_interrupts: &provider_admission::AdmittedInstalledInterruptCohort,
    types: &crate::preparation::native_geometry::ModuleTypes,
    selection: optimization_core::OptimizationSelectionIdentity,
    budget_per_pass: optimization_core::OptimizationWorkBudget,
    eliminate_invariant_block_parameters: bool,
) -> Result<legalized_operations::PreparedExecutionPlan, LegalizationError> {
    let helpers =
        provider_admission::installed_interrupt_helpers::PreparedInstalledInterruptHelpers::new(
            target.psi,
            origins.module,
            installed_interrupts,
        );
    let rosters = prepare_function_rosters::<legalized_operations::function_ranges::SingleRange>(
        target,
        evidence,
        origins,
        installed_interrupts,
        &helpers,
        types,
        eliminate_invariant_block_parameters,
    )?;
    let abis = function_abis(&rosters.uses.workers, target, types)?;
    seal_execution_plan(
        target,
        target.proved_value_ranges.clone(),
        evidence,
        rosters,
        callable_invocations,
        abis,
        selection,
        budget_per_pass,
    )
}

/// Row projection needs closed types and admitted origins. It fuses interrupt,
/// boundary-origin, and numeric-builtin validation into the single projection
/// sweep so `target.functions` is scanned once instead of three times.
#[cfg(any(test, feature = "test-support"))]
fn prepare_function_rosters<Workers: legalized_operations::function_ranges::FunctionRanges>(
    target: &TargetOperationPlan,
    evidence: PreparationEvidence<'_>,
    origins: crate::preparation::BoundaryOriginFacts<'_>,
    installed_interrupts: &provider_admission::AdmittedInstalledInterruptCohort,
    helpers: &provider_admission::installed_interrupt_helpers::PreparedInstalledInterruptHelpers,
    types: &crate::preparation::native_geometry::ModuleTypes,
    eliminate_invariant_block_parameters: bool,
) -> Result<source::SourceFunctionRosters, LegalizationError> {
    let interrupts =
        crate::preparation::installed_interrupts::TargetInterruptAuthorization::prepare(
            target,
            helpers,
            installed_interrupts,
        )?;
    let boundary_origins =
        crate::preparation::legalization::scalar_graph::call_origin::BoundaryOriginValidation::prepare(
            target,
            origins,
        )?;
    let (rosters, numeric_rows) = source::derive_target_function_rosters_validated::<Workers>(
        target,
        evidence,
        types,
        eliminate_invariant_block_parameters,
        Some(source::RosterValidation {
            interrupts: &interrupts,
            boundary_origins: &boundary_origins,
        }),
    )?;
    crate::preparation::legalization::scalar_graph::call_origin::validate_qualified_numeric_executions_with_rows(
        &origins.module.interfaces.boundary_machines,
        Some(origins.module),
        &numeric_rows,
    )?;
    if target.publication.functions().len() != target.functions.len()
        || target
            .publication
            .functions()
            .iter()
            .zip(&target.functions)
            .any(|(publication, function)| publication.machine != function.machine)
    {
        return Err(LegalizationError::InstructionMetadata {
            machine: None,
            operation: None,
            reason: "publication function roster differs from the target functions",
        });
    }
    Ok(rosters)
}

pub(crate) fn seal_execution_plan(
    target: &TargetOperationPlan,
    proved_value_ranges: operation_evidence::value_ranges::ProvedValueRanges,
    evidence: PreparationEvidence<'_>,
    rosters: source::SourceFunctionRosters,
    callable_invocations: &crate::preparation::PreparedCallableInvocations,
    function_abis: FunctionAbis,
    selection: optimization_core::OptimizationSelectionIdentity,
    budget_per_pass: optimization_core::OptimizationWorkBudget,
) -> Result<legalized_operations::PreparedExecutionPlan, LegalizationError> {
    let execution = callable_invocations
        .for_target(target, evidence, selection, budget_per_pass)
        .map_err(|cause| LegalizationError::CallablePublication { cause })?;
    let plan = LegalizedOperationPlan {
        execution: Some(execution),
        psi: target.psi,
        optimization_unit: evidence.optimization_unit,
        work_schedule: evidence.work_schedule,
        target: target.target,
        profile: target.profile,
        entry: target.entry,
        scalar_slabs: rosters.scalar_slabs,
        invariant_scalar_parameters: rosters.invariant_scalar_parameters.into(),
        installation_operations: rosters.uses.installations.as_slice().to_vec(),
        function_abis,
        borrowed_storage_layouts: target.borrowed_storage_layouts.clone(),
        publication: target.publication.clone(),
        proved_value_ranges,
        place_facts: std::sync::Arc::clone(&target.place_facts),
        inlined_origins: std::sync::Arc::clone(&target.inlined_origins),
    };
    legalized_operations::PreparedExecutionPlan::seal_with_slabs(
        plan,
        legalization_validator_identity(),
    )
    .map_err(|reason| LegalizationError::CallableValueProvenance { reason })
}

#[cfg(any(test, feature = "test-support"))]
pub fn verify_target_operation_plan_with_closed_module(
    target: &TargetOperationPlan,
    abstract_plan: &AbstractOperationPlan,
    unit: &optimization_unit::PsiOptimizationUnit,
    origins: crate::preparation::BoundaryOriginFacts<'_>,
    lowering: &verified_optimization_input::AdmittedLoweringFacts,
) -> Result<(), LegalizationError> {
    let closed_types = crate::preparation::native_geometry::accepted_types(
        lowering.closed_module(),
        target.psi,
        origins.module,
    )
    .ok_or_else(LegalizationError::custody)?;
    let helpers = lowering.interrupt_helpers();
    let installed_interrupts = lowering.installed_interrupts();
    crate::preparation::installed_interrupts::validate_target(
        target,
        helpers,
        installed_interrupts,
        unit,
    )?;
    validate_boundary_origins(target, origins)?;
    audit_target_operation_plan_with_module(
        target,
        abstract_plan,
        unit,
        &closed_types,
        Some(origins.module),
    )
}

/// Compare the target operations with their source rosters, obligations, and
/// closed scalar types when no sealed execution plan exists.
#[cfg(test)]
pub(crate) fn audit_target_operation_plan(
    target: &TargetOperationPlan,
    abstract_plan: &AbstractOperationPlan,
    unit: &optimization_unit::PsiOptimizationUnit,
    closed_types: &crate::preparation::native_geometry::ModuleTypes,
) -> Result<(), LegalizationError> {
    audit_target_operation_plan_with_module(target, abstract_plan, unit, closed_types, None)
}

#[cfg(any(test, feature = "test-support"))]
fn audit_target_operation_plan_with_module(
    target: &TargetOperationPlan,
    abstract_plan: &AbstractOperationPlan,
    unit: &optimization_unit::PsiOptimizationUnit,
    closed_types: &crate::preparation::native_geometry::ModuleTypes,
    module: Option<&terminal_psi::TerminalModule>,
) -> Result<(), LegalizationError> {
    crate::preparation::publication::verify_source_publication_from_unit(
        abstract_plan,
        unit,
        &target.publication,
    )
    .map_err(|reason| LegalizationError::PublishedPlanMismatch {
        machine: None,
        part: reason,
    })?;
    verify_target_source_correspondence(target, abstract_plan, unit, module)?;
    let _ = source::derive_target_function_rosters(
        target,
        PreparationEvidence {
            optimization_unit: unit.identity,
            work_schedule: unit.work_schedule,
            accepted_obligation_facts: &unit.accepted_obligation_facts,
        },
        closed_types,
        false,
    )?;
    Ok(())
}

/// Validate the execution plan stage 04 actually published.
///
/// The validator checks the plan's seal, header, callable facts, source
/// publication, closed types, ABIs, surviving installations, boundary origins,
/// and target-to-source operation correspondence, then re-derives every
/// legalized function from the target operations and requires the published
/// plan to equal that derivation row for row. Ordinary compilation never calls
/// this; it runs on an explicit validator request and in tests.
pub fn verify_execution_plan(
    prepared: &legalized_operations::PreparedExecutionPlan,
    target: &TargetOperationPlan,
    optimized: &optimization_unit::OptimizedAbstractProgram,
    lowering: &verified_optimization_input::AdmittedLoweringFacts,
    installation: Option<&provider_admission::AdmittedProviderInstallation>,
) -> Result<(), LegalizationError> {
    let abstract_plan = optimized.plan();
    let unit = optimized.unit();
    let origins = crate::preparation::BoundaryOriginFacts::from_lowering(lowering, installation);
    let installed_interrupts = lowering.installed_interrupts();
    let helpers = lowering.interrupt_helpers();
    let closed_module = lowering.closed_module();
    let callable_bindings = super::NativeCallableBindings::from_target_plan(lowering, target)
        .map_err(|reason| LegalizationError::CallableBindings {
            reason: reason.into(),
        })?;
    let mismatch = |machine, part| LegalizationError::PublishedPlanMismatch { machine, part };
    let closed_types = crate::preparation::native_geometry::accepted_types(
        closed_module,
        target.psi,
        origins.module,
    )
    .ok_or_else(LegalizationError::custody)?;
    let plan = prepared.plan();
    let callable_program =
        super::callable_invocations::callable_program_with_providers(unit, &callable_bindings)
            .map_err(|reason| LegalizationError::CallableValueProvenance { reason })?;
    let main = terminal_semantics::callable_values::reachable_callable_invocations_with_roots(
        &callable_program,
        callable_bindings.roots(unit.entry),
        callable_bindings.private_entries(),
    )
    .map_err(|reason| LegalizationError::CallableValueProvenance { reason })?;
    let mut entries = Vec::new();
    for &entry in &main.roots {
        if entry == unit.entry {
            continue;
        }
        let summary =
            terminal_semantics::callable_values::reachable_callable_invocations_with_roots(
                &callable_program,
                [entry],
                callable_bindings.private_entries(),
            )
            .map_err(|reason| LegalizationError::CallableValueProvenance { reason })?;
        entries.push((entry, std::sync::Arc::new(summary)));
    }
    let expected_execution = target_vocabulary::NativeExecutionFacts::seal(
        target_vocabulary::NativeExecutionRoots {
            psi: unit.psi,
            optimization_unit: unit.identity,
            work_schedule: unit.work_schedule,
            selection: optimized.selections().identity(),
            budget_per_pass: optimized.budget_per_pass(),
            entry: unit.entry,
        },
        std::sync::Arc::new(main),
        entries,
    )
    .map_err(|cause| LegalizationError::CallablePublication { cause })?;
    if plan.execution.as_ref() != Some(&expected_execution) {
        return Err(mismatch(
            None,
            "prepared callable invocation facts differ from their source",
        ));
    }
    crate::preparation::publication::verify_source_publication_from_unit(
        abstract_plan,
        unit,
        &plan.publication,
    )
    .map_err(|part| mismatch(None, part))?;
    if plan.publication != target.publication {
        return Err(mismatch(None, "publication facts differ from the target's"));
    }
    if prepared.receipt().validator() != legalization_validator_identity() {
        return Err(mismatch(None, "the plan was sealed by another preparation"));
    }
    if plan.psi != target.psi
        || plan.target != target.target
        || plan.profile != target.profile
        || plan.entry != target.entry
        || plan.optimization_unit != unit.identity
        || plan.work_schedule != unit.work_schedule
    {
        return Err(mismatch(None, "the plan header differs from its sources"));
    }
    let uses = OperationUses::collect(target);
    if plan.installation_operations.as_slice() != uses.installations.as_slice() {
        return Err(mismatch(
            None,
            "the surviving installations differ from the target's",
        ));
    }
    for function in &plan.scalar_slabs {
        let header = function
            .checked_header()
            .ok_or_else(|| mismatch(None, "invalid legalized function rows"))?;
        let mut foreign = false;
        function.visit_closed_types(|scalar| foreign |= !closed_types.retains(scalar));
        if foreign {
            return Err(mismatch(
                Some(header.machine),
                "a closed type the module does not retain",
            ));
        }
    }
    if plan.borrowed_storage_layouts != target.borrowed_storage_layouts {
        return Err(mismatch(
            None,
            "borrowed storage geometry differs from the target's",
        ));
    }
    if plan.proved_value_ranges != target.proved_value_ranges {
        return Err(mismatch(
            None,
            "proved value ranges differ from the target's",
        ));
    }
    if plan.function_abis != function_abis(&uses.workers, target, &closed_types)? {
        return Err(mismatch(None, "function ABI rows differ from the target's"));
    }
    crate::preparation::installed_interrupts::validate_target(
        target,
        helpers,
        installed_interrupts,
        unit,
    )?;
    validate_boundary_origins(target, origins)?;
    verify_target_source_correspondence(target, abstract_plan, unit, Some(origins.module))?;
    let expected = source::derive_target_function_rosters(
        target,
        PreparationEvidence {
            optimization_unit: unit.identity,
            work_schedule: unit.work_schedule,
            accepted_obligation_facts: &unit.accepted_obligation_facts,
        },
        &closed_types,
        optimized
            .selections()
            .contains(optimization_core::Optimization::InvariantBlockParameterElimination),
    )?;
    if expected.invariant_scalar_parameters.as_slice() != plan.invariant_scalar_parameters.as_ref()
    {
        return Err(mismatch(
            None,
            "the invariant scalar parameter substitutions",
        ));
    }
    if expected.scalar_slabs.len() != plan.scalar_slabs.len() {
        return Err(mismatch(None, "the plan has a different set of functions"));
    }
    for (expected, published) in expected.scalar_slabs.iter().zip(&plan.scalar_slabs) {
        if expected != published {
            let (expected, published) = (expected.header(), published.header());
            let part = if expected.machine != published.machine {
                "the plan orders its functions differently"
            } else if expected.parameters != published.parameters
                || expected.call_plan != published.call_plan
                || expected.structural != published.structural
            {
                "the function contract"
            } else {
                "a block, instruction or terminator"
            };
            return Err(mismatch(Some(published.machine), part));
        }
    }
    Ok(())
}

/// Verify target-to-source roster, metadata, terminator, and constant
/// correspondence without re-auditing `PsiOptimizationUnit` input custody.
fn verify_target_source_correspondence(
    target: &TargetOperationPlan,
    abstract_plan: &AbstractOperationPlan,
    unit: &optimization_unit::PsiOptimizationUnit,
    module: Option<&terminal_psi::TerminalModule>,
) -> Result<(), LegalizationError> {
    use abstract_operations::AbstractOperation;
    use semantic_vocabulary::ScalarType;
    use target_operations::{TargetControlTerminator, TargetUnitOperation};

    scalar_graph::call_origin::validate_qualified_numeric_executions(
        target,
        &unit.boundary_machines,
        module,
    )?;
    source::validate_source_custody(target, abstract_plan, unit)?;
    scalar_graph::normalized_foreign::validate_native_callback_roster(target)?;

    for ((target_fn, abstract_fn), unit_fn) in target
        .functions
        .iter()
        .zip(&abstract_plan.functions)
        .zip(&unit.functions)
    {
        let machine = target_fn.machine;
        if machine != abstract_fn.machine
            || machine != unit_fn.machine
            || target_fn.graph.entry != abstract_fn.entry
            || target_fn.graph.entry != unit_fn.entry
            || target_fn.graph.blocks.len() != unit_fn.blocks.len()
        {
            return Err(LegalizationError::custody().attributed(machine, None));
        }
        let has_storage = target_fn.mixed_structural_scalar_abi.is_some()
            || !target_fn.graph.parameters.is_empty()
            || !unit_fn.declared_places.is_empty();
        match &target_fn.structural_contract {
            Some(contract) => {
                fn same_arc_slice<T: PartialEq>(
                    left: &std::sync::Arc<[T]>,
                    right: &std::sync::Arc<[T]>,
                ) -> bool {
                    std::sync::Arc::ptr_eq(left, right) || left == right
                }
                if !has_storage
                    || !same_arc_slice(&contract.parameters, &abstract_fn.structural_parameters)
                    || !same_arc_slice(&contract.places, &unit_fn.structural_places)
                    || !same_arc_slice(&contract.entry_claims, &abstract_fn.entry_claims)
                    || !same_arc_slice(
                        &contract.published_service_ceiling,
                        &abstract_fn.published_service_ceiling,
                    )
                    || contract.result.as_ref() != abstract_fn.result.structural()
                {
                    return Err(LegalizationError::custody().attributed(machine, None));
                }
            }
            None if has_storage => {
                return Err(LegalizationError::custody().attributed(machine, None));
            }
            None => {}
        }
        for (target_block, unit_block) in target_fn.graph.blocks.iter().zip(&unit_fn.blocks) {
            if target_block.block != unit_block.id {
                return Err(LegalizationError::custody().attributed(machine, None));
            }
            let mut body = unit_block.nodes();
            let Some(source_terminal) = body.next_back() else {
                return Err(LegalizationError::custody().attributed(machine, None));
            };
            if target_block.terminator_metadata.work.as_ref() != source_terminal.work.as_slice()
                || target_block.terminator_metadata.effect != source_terminal.effect
                || target_block.terminator_metadata.ownership.as_ref()
                    != source_terminal.ownership.as_slice()
            {
                return Err(LegalizationError::custody().attributed(machine, None));
            }
            let edge_matches =
                |edge,
                 destination,
                 work: &[optimization_unit::WorkSettlement],
                 source: &optimization_unit::OptimizationEdge| {
                    edge == source.psi_edge
                        && destination == source.target
                        && work == source.work.as_slice()
                };
            let terminator_ok = match &target_block.terminator {
                TargetControlTerminator::Jump { successor } => matches!(
                    (
                        source_terminal.operation,
                        source_terminal.successors.as_ref(),
                    ),
                    (
                        AbstractOperation::Jump {
                            psi_edge,
                            target: dest,
                            ..
                        },
                        [source_edge],
                    ) if *psi_edge == successor.psi_edge
                        && *dest == successor.target
                        && edge_matches(
                            successor.psi_edge,
                            successor.target,
                            &successor.work,
                            source_edge,
                        )
                ),
                TargetControlTerminator::Conditional {
                    condition_source,
                    when_true,
                    when_false,
                    ..
                } => matches!(
                    (
                        source_terminal.operation,
                        source_terminal.successors.as_ref(),
                    ),
                    (
                        AbstractOperation::Conditional {
                            condition: source_condition,
                            ..
                        },
                        [source_true, source_false],
                    ) if source_condition == condition_source
                        && edge_matches(
                            when_true.psi_edge,
                            when_true.target,
                            &when_true.work,
                            source_true,
                        )
                        && edge_matches(
                            when_false.psi_edge,
                            when_false.target,
                            &when_false.work,
                            source_false,
                        )
                ),
                TargetControlTerminator::StructuralCase {
                    psi_block, cases, ..
                } => {
                    matches!(
                        source_terminal.operation,
                        AbstractOperation::StructuralCase { psi_block: source_block, .. }
                            if source_block == psi_block
                    ) && cases.len() == source_terminal.successors.len()
                        && cases.iter().zip(&source_terminal.successors).all(
                            |(case, source_edge)| {
                                edge_matches(case.psi_edge, case.target, &case.work, source_edge)
                            },
                        )
                }
                TargetControlTerminator::Return { psi_edge, .. } => matches!(
                    source_terminal.operation,
                    AbstractOperation::ReturnUnit { psi_edge: source_edge, .. }
                        if source_edge == psi_edge
                ),
                TargetControlTerminator::ReturnScalar {
                    psi_edge,
                    source_value,
                    ..
                } => matches!(
                    source_terminal.operation,
                    AbstractOperation::Return {
                        psi_edge: source_edge,
                        value: abstract_value,
                        ..
                    } if source_edge == psi_edge && abstract_value == source_value
                ),
                TargetControlTerminator::ReturnStructural { psi_edge, .. } => matches!(
                    source_terminal.operation,
                    AbstractOperation::ReturnStructural { psi_edge: source_edge, .. }
                        if source_edge == psi_edge
                ),
                TargetControlTerminator::Crash {
                    psi_edge,
                    cause,
                    site_guard,
                    frontier_lower_bound,
                } => matches!(
                    source_terminal.operation,
                    AbstractOperation::Crash {
                        psi_edge: source_edge,
                        cause: source_cause,
                        site_guard: source_guard,
                        frontier_lower_bound: source_frontier,
                    } if source_edge == psi_edge
                        && source_cause == cause
                        && source_guard.as_slice() == site_guard.as_ref()
                        && source_frontier.as_slice() == frontier_lower_bound.as_ref()
                ),
                TargetControlTerminator::PrivilegeExit {
                    psi_edge,
                    machine_control,
                    interrupt_control,
                    kind,
                    ..
                } => matches!(
                    source_terminal.operation,
                    AbstractOperation::PrivilegeExit {
                        psi_edge: source_edge,
                        machine_control: source_machine_control,
                        interrupt_control: source_interrupt_control,
                        kind: source_kind,
                        ..
                    } if source_edge == psi_edge
                        && source_machine_control == machine_control
                        && source_interrupt_control == interrupt_control
                        && source_kind == kind
                ),
                TargetControlTerminator::EliminateEmpty {
                    psi_edge,
                    source,
                    path,
                } => matches!(
                    source_terminal.operation,
                    AbstractOperation::EliminateEmpty {
                        psi_edge: source_edge,
                        source: source_place,
                        path: source_path,
                    } if source_edge == psi_edge
                        && source_place == source
                        && source_path.as_slice() == path.as_ref()
                ),
                TargetControlTerminator::InvokeNoNormal {
                    psi_edge, callee, ..
                } => matches!(
                    source_terminal.operation,
                    AbstractOperation::InvokeNoNormal {
                        psi_edge: source_edge,
                        callee: source_callee,
                        ..
                    } if source_edge == psi_edge && source_callee == callee
                ),
                TargetControlTerminator::ExternalCompletion {
                    psi_edge,
                    boundary,
                    kind,
                    ..
                } => matches!(
                    source_terminal.operation,
                    AbstractOperation::ExternalCompletion {
                        psi_edge: source_edge,
                        boundary: source_boundary,
                        kind: source_kind,
                        ..
                    } if source_edge == psi_edge
                        && source_boundary == boundary
                        && source_kind == kind
                ),
            };
            if !terminator_ok {
                return Err(LegalizationError::custody().attributed(machine, None));
            }
            let ordinary_count = target_block
                .operations
                .iter()
                .position(|row| matches!(row.kind, TargetUnitOperation::CleanupCall { .. }))
                .unwrap_or(target_block.operations.len());
            if ordinary_count != body.len() {
                return Err(LegalizationError::custody().attributed(machine, None));
            }
            if target_block.operations[ordinary_count..].iter().any(|row| {
                row.source.is_some() || !matches!(row.kind, TargetUnitOperation::CleanupCall { .. })
            }) {
                return Err(LegalizationError::custody().attributed(machine, None));
            }
            for (row, node) in target_block.operations[..ordinary_count].iter().zip(body) {
                let Some(source) = &row.source else {
                    return Err(LegalizationError::custody().attributed(machine, None));
                };
                let Some(expected_op) = node.operation.psi_operation() else {
                    return Err(LegalizationError::custody().attributed(machine, None));
                };
                let expected_result = match node.definitions.as_slice() {
                    [] => None,
                    [definition] => Some(*definition),
                    _ => {
                        return Err(
                            LegalizationError::custody().attributed(machine, Some(expected_op))
                        );
                    }
                };
                if source.operation != expected_op
                    || source.result != expected_result
                    || source.metadata.work.as_ref() != node.work.as_slice()
                    || source.metadata.effect != node.effect
                    || source.metadata.ownership.as_ref() != node.ownership.as_slice()
                {
                    return Err(LegalizationError::custody().attributed(machine, Some(expected_op)));
                }
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 85+ variant TargetUnitOperation catalog"
                )]
                let literal_mismatch = match &row.kind {
                    TargetUnitOperation::IntegerConstant {
                        psi_operation,
                        result,
                        scalar_type,
                        value,
                    } => !matches!(
                        node.operation,
                        AbstractOperation::IntegerConstant {
                            psi_operation: source_op,
                            result: source_result,
                            scalar_type: source_type,
                            value: source_value,
                            ..
                        } if source_op == psi_operation
                            && source_result == result
                            && *source_type == ScalarType::Integer(*scalar_type)
                            && source_value == value
                    ),
                    TargetUnitOperation::WideIntegerConstant {
                        psi_operation,
                        result,
                        scalar_type,
                        limbs,
                    } => !matches!(
                        node.operation,
                        AbstractOperation::WideIntegerConstant {
                            psi_operation: source_op,
                            result: source_result,
                            scalar_type: source_type,
                            limbs: source_limbs,
                        } if source_op == psi_operation
                            && source_result == result
                            && *source_type == ScalarType::Integer(*scalar_type)
                            && source_limbs == limbs
                    ),
                    TargetUnitOperation::BooleanConstant {
                        result_type,
                        psi_operation,
                        result,
                        value,
                    } => !matches!(
                        node.operation,
                        AbstractOperation::BooleanConstant {
                            result_type: source_type,
                            psi_operation: source_op,
                            result: source_result,
                            value: source_value,
                        } if source_type == result_type && source_op == psi_operation
                            && source_result == result
                            && source_value == value
                    ),
                    TargetUnitOperation::IeeeFloatConstant {
                        psi_operation,
                        result,
                        value,
                    } => !matches!(
                        node.operation,
                        AbstractOperation::IeeeFloatConstant {
                            psi_operation: source_op,
                            result: source_result,
                            value: source_value,
                        } if source_op == psi_operation
                            && source_result == result
                            && source_value == value
                    ),
                    _ => false,
                };
                if literal_mismatch {
                    return Err(LegalizationError::custody().attributed(machine, Some(expected_op)));
                }
            }
        }
    }
    Ok(())
}
