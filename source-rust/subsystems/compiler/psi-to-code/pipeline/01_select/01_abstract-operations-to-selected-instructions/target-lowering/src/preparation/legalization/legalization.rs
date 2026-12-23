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

/// The interrupt installations still present after lowering, in the order
/// the plan records them.
fn surviving_installations(
    target: &TargetOperationPlan,
) -> Vec<(
    semantic_vocabulary::MachineId,
    semantic_vocabulary::OperationId,
)> {
    let scan_function = |function: &target_operations::TargetFunction| -> Vec<_> {
        function
            .graph
            .operations()
            .filter_map(|operation| {
                operation
                    .installation_operation()
                    .map(|operation| (function.machine, operation))
            })
            .collect()
    };
    let mut operations: Vec<_> =
        if worker_budget::current_workers() > 1 && target.functions.len() >= 2 {
            use worker_budget::prelude::*;
            target
                .functions
                .par_iter()
                .map(scan_function)
                .collect::<Vec<_>>()
                .into_iter()
                .flatten()
                .collect()
        } else {
            target.functions.iter().flat_map(scan_function).collect()
        };
    if operations.len() > 1 {
        if !operations.is_sorted() {
            operations.sort_unstable();
        }
        operations.dedup();
    }
    operations
}

/// Prepare external entry conversions while the accepted referent types are
/// available. Unsupported conversions stay explicit for internal-only calls.
fn entry_scalar_codecs(
    function: &target_operations::TargetFunction,
    types: &crate::preparation::native_geometry::ModuleTypes,
) -> Result<Vec<Option<u64>>, LegalizationError> {
    let fail = |reason| LegalizationError::InstructionMetadata {
        machine: Some(function.machine),
        operation: None,
        reason,
    };
    function
        .graph
        .call_plan
        .parameters
        .iter()
        .enumerate()
        .map(|(ordinal, placement)| {
            if placement.shape.class != calling_conventions::ValueClass::BorrowedScalarReference {
                return Ok(Some(0));
            }
            let structural = ordinal
                .checked_sub(function.graph.scalar_parameters.len())
                .and_then(|index| function.graph.parameters.get(index))
                .ok_or_else(|| fail("scalar entry conversion has no structural parameter"))?;
            let declaration = structural_storage::structural_type_catalog::unique_structural_type(
                function.graph.structural_types.iter(),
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

/// Adopt each function's closed target calling contract in machine order.
/// Two functions with one machine refuse the program.
fn function_abis(
    target: &TargetOperationPlan,
    types: &crate::preparation::native_geometry::ModuleTypes,
) -> Result<std::sync::Arc<[legalized_operations::LegalizedFunctionAbi]>, LegalizationError> {
    use target_vocabulary::FixedActivationAction as Action;
    let mut workers = arena::IdSet::default();
    let collect_workers = |function: &target_operations::TargetFunction| {
        let mut local = Vec::new();
        for operation in function.graph.operations() {
            if let target_operations::TargetUnitOperation::NormalizedForeignCall { binding, .. } =
                operation
                && let Some(fixed) = binding.fixed_activation()
                && let Action::Prepare { worker, .. }
                | Action::Step { worker, .. }
                | Action::StepSplit { worker, .. } = fixed.action
            {
                local.push(worker);
            }
        }
        local
    };
    if worker_budget::current_workers() > 1 && target.functions.len() >= 256 {
        use worker_budget::prelude::*;
        let found: Vec<Vec<_>> = target.functions.par_iter().map(collect_workers).collect();
        for chunk in found {
            for worker in chunk {
                workers.insert(worker);
            }
        }
    } else {
        for function in &target.functions {
            for worker in collect_workers(function) {
                workers.insert(worker);
            }
        }
    }
    let build_abi = |function: &target_operations::TargetFunction| -> Result<
        legalized_operations::LegalizedFunctionAbi,
        LegalizationError,
    > {
        let worker = workers.contains(function.machine);
        let ordinary_entry = if worker || function.machine == target.entry {
            let call = &function.graph.call_plan;
            let signature = calling_conventions::CallSignature {
                parameters: call.parameters.iter().map(|parameter| parameter.shape).collect(),
                result: call.result.as_ref().map(|result| result.shape),
            };
            let entry = calling_conventions::evaluate_ordinary_boundary_entry_plan(
                calling_conventions::CallingPolicy::native_for_target(target.target), &signature);
            match entry {
                Ok(plan) => Some(std::sync::Arc::new(plan)),
                Err(_) if !worker => None,
                Err(_) => return Err(LegalizationError::InstructionMetadata {
                    machine: Some(function.machine), operation: None,
                    reason: "fixed worker has no ordinary entry ABI",
                }),
            }
        } else { None };
        let mut abi = legalized_operations::LegalizedFunctionAbi {
            ordinary_entry,
            assembly_return: function.assembly_return,
            assembly_register_versions: function.assembly_register_versions.clone(),
            assembly_hardware_entry: function.assembly_hardware_entry,
            machine: function.machine,
            call_plan: function.graph.call_plan.clone(),
            entry_scalar_codecs: entry_scalar_codecs(function, types)?,
            scalar_parameters: function.graph.scalar_parameters.clone(),
            structural_parameters: function.graph.parameters.clone(),
            scalar: function.scalar_abi.clone(),
            mixed_structural_scalar: function.mixed_structural_scalar_abi.clone(),
        };
        for value in abi.scalar_values_mut() {
            value.scalar_type = types
                .scalar(value.scalar_type)
                .ok_or(LegalizationError::InstructionMetadata {
                    machine: Some(function.machine),
                    operation: None,
                    reason: "function ABI scalar is absent from the accepted closed types",
                })?
                .as_checking();
        }
        Ok(abi)
    };
    let mut abis: Vec<_> = if worker_budget::current_workers() > 1 && target.functions.len() >= 2 {
        use worker_budget::prelude::*;
        target
            .functions
            .par_iter()
            .map(build_abi)
            .collect::<Result<Vec<_>, LegalizationError>>()?
    } else {
        target
            .functions
            .iter()
            .map(build_abi)
            .collect::<Result<Vec<_>, LegalizationError>>()?
    };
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
    let rosters = prepare_function_rosters(
        target,
        evidence,
        origins,
        installed_interrupts,
        &helpers,
        types,
        eliminate_invariant_block_parameters,
    )?;
    seal_execution_plan(
        target,
        evidence,
        rosters,
        callable_invocations,
        types,
        selection,
        budget_per_pass,
    )
}

/// Row projection needs closed types and admitted origins. It can finish
/// before the callable solver publishes the program's execution roots.
fn validate_target_for_rosters(
    target: &TargetOperationPlan,
    origins: crate::preparation::BoundaryOriginFacts<'_>,
    installed_interrupts: &provider_admission::AdmittedInstalledInterruptCohort,
    helpers: &provider_admission::installed_interrupt_helpers::PreparedInstalledInterruptHelpers,
) -> Result<(), LegalizationError> {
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
    let check_function = |function: &target_operations::TargetFunction| -> Result<
        Vec<semantic_vocabulary::BoundaryMachineId>,
        LegalizationError,
    > {
        let mut consumed = Vec::new();
        let machine = function.machine;
        for row in function.graph.operations() {
            interrupts.check_operation(machine, row)?;
            if let Some(boundary) = boundary_origins.check_operation(machine, row)? {
                consumed.push(boundary);
            }
        }
        boundary_origins.check_terminators(function)?;
        Ok(consumed)
    };
    let consumed: Vec<semantic_vocabulary::BoundaryMachineId> =
        if worker_budget::current_workers() > 1 && target.functions.len() >= 2 {
            use worker_budget::prelude::*;
            target
                .functions
                .par_iter()
                .map(check_function)
                .collect::<Result<Vec<_>, LegalizationError>>()?
                .into_iter()
                .flatten()
                .collect()
        } else {
            let mut consumed = Vec::new();
            for function in &target.functions {
                consumed.extend(check_function(function)?);
            }
            consumed
        };
    crate::preparation::legalization::scalar_graph::call_origin::validate_qualified_numeric_executions_for(
        target,
        &origins.module.interfaces.boundary_machines,
        Some(origins.module),
        consumed,
    )
}

pub(crate) fn prepare_function_rosters(
    target: &TargetOperationPlan,
    evidence: PreparationEvidence<'_>,
    origins: crate::preparation::BoundaryOriginFacts<'_>,
    installed_interrupts: &provider_admission::AdmittedInstalledInterruptCohort,
    helpers: &provider_admission::installed_interrupt_helpers::PreparedInstalledInterruptHelpers,
    types: &crate::preparation::native_geometry::ModuleTypes,
    eliminate_invariant_block_parameters: bool,
) -> Result<source::SourceFunctionRosters, LegalizationError> {
    validate_target_for_rosters(target, origins, installed_interrupts, helpers)?;
    let rosters = source::derive_target_function_rosters(
        target,
        evidence,
        types,
        eliminate_invariant_block_parameters,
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

pub(crate) fn prepare_function_rosters_taking(
    target: &mut TargetOperationPlan,
    evidence: PreparationEvidence<'_>,
    origins: crate::preparation::BoundaryOriginFacts<'_>,
    installed_interrupts: &provider_admission::AdmittedInstalledInterruptCohort,
    helpers: &provider_admission::installed_interrupt_helpers::PreparedInstalledInterruptHelpers,
    types: &crate::preparation::native_geometry::ModuleTypes,
    eliminate_invariant_block_parameters: bool,
) -> Result<source::SourceFunctionRosters, LegalizationError> {
    validate_target_for_rosters(target, origins, installed_interrupts, helpers)?;
    let rosters = source::derive_target_function_rosters_taking(
        target,
        evidence,
        types,
        eliminate_invariant_block_parameters,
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

pub(crate) fn seal_execution_plan_taking(
    target: &mut TargetOperationPlan,
    evidence: PreparationEvidence<'_>,
    rosters: source::SourceFunctionRosters,
    callable_invocations: &crate::preparation::PreparedCallableInvocations,
    types: &crate::preparation::native_geometry::ModuleTypes,
    selection: optimization_core::OptimizationSelectionIdentity,
    budget_per_pass: optimization_core::OptimizationWorkBudget,
) -> Result<legalized_operations::PreparedExecutionPlan, LegalizationError> {
    let execution = Some(
        callable_invocations
            .for_target(target, evidence, selection, budget_per_pass)
            .map_err(|cause| LegalizationError::CallablePublication { cause })?,
    );
    let installation_operations = surviving_installations(target);
    let function_abis = function_abis(target, types)?;
    let plan = LegalizedOperationPlan {
        execution,
        psi: target.psi,
        optimization_unit: evidence.optimization_unit,
        work_schedule: evidence.work_schedule,
        target: target.target,
        profile: target.profile,
        entry: target.entry,
        scalar_functions: rosters.scalar_functions,
        invariant_scalar_parameters: rosters.invariant_scalar_parameters.into(),
        installation_operations,
        function_abis,
        borrowed_storage_layouts: target.borrowed_storage_layouts.clone(),
        publication: target.publication.clone(),
        proved_value_ranges: std::mem::take(&mut target.proved_value_ranges),
        place_facts: std::mem::take(&mut target.place_facts),
        inlined_origins: std::mem::take(&mut target.inlined_origins),
    };
    legalized_operations::PreparedExecutionPlan::seal(plan, legalization_validator_identity())
        .map_err(|reason| LegalizationError::CallableValueProvenance { reason })
}

pub(crate) fn seal_execution_plan(
    target: &TargetOperationPlan,
    evidence: PreparationEvidence<'_>,
    rosters: source::SourceFunctionRosters,
    callable_invocations: &crate::preparation::PreparedCallableInvocations,
    types: &crate::preparation::native_geometry::ModuleTypes,
    selection: optimization_core::OptimizationSelectionIdentity,
    budget_per_pass: optimization_core::OptimizationWorkBudget,
) -> Result<legalized_operations::PreparedExecutionPlan, LegalizationError> {
    let plan = LegalizedOperationPlan {
        execution: Some(
            callable_invocations
                .for_target(target, evidence, selection, budget_per_pass)
                .map_err(|cause| LegalizationError::CallablePublication { cause })?,
        ),
        psi: target.psi,
        optimization_unit: evidence.optimization_unit,
        work_schedule: evidence.work_schedule,
        target: target.target,
        profile: target.profile,
        entry: target.entry,
        scalar_functions: rosters.scalar_functions,
        invariant_scalar_parameters: rosters.invariant_scalar_parameters.into(),
        installation_operations: surviving_installations(target),
        function_abis: function_abis(target, types)?,
        borrowed_storage_layouts: target.borrowed_storage_layouts.clone(),
        publication: target.publication.clone(),
        proved_value_ranges: target.proved_value_ranges.clone(),
        place_facts: target.place_facts.clone(),
        inlined_origins: target.inlined_origins.clone(),
    };
    legalized_operations::PreparedExecutionPlan::seal(plan, legalization_validator_identity())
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
        .map_err(|reason| LegalizationError::CallableBindings { reason })?;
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
    if plan.installation_operations != surviving_installations(target) {
        return Err(mismatch(
            None,
            "the surviving installations differ from the target's",
        ));
    }
    for function in &plan.scalar_functions {
        let mut foreign = false;
        function.visit_closed_types(|scalar| foreign |= !closed_types.retains(scalar));
        if foreign {
            return Err(mismatch(
                Some(function.machine),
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
    if plan.function_abis != function_abis(target, &closed_types)? {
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
    if expected.scalar_functions.len() != plan.scalar_functions.len() {
        return Err(mismatch(None, "the plan has a different set of functions"));
    }
    for (expected, published) in expected.scalar_functions.iter().zip(&plan.scalar_functions) {
        if expected != published {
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
                if !has_storage
                    || contract.parameters != abstract_fn.structural_parameters
                    || contract.places != unit_fn.structural_places
                    || contract.entry_claims != abstract_fn.entry_claims
                    || contract.published_service_ceiling != abstract_fn.published_service_ceiling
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
            let Some((source_terminal, body)) = unit_block.nodes.split_last() else {
                return Err(LegalizationError::custody().attributed(machine, None));
            };
            if target_block.terminator_metadata.work != source_terminal.work
                || target_block.terminator_metadata.effect != source_terminal.effect
                || target_block.terminator_metadata.ownership != source_terminal.ownership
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
                        &source_terminal.operation,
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
                        &source_terminal.operation,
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
                        &source_terminal.operation,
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
                    &source_terminal.operation,
                    AbstractOperation::ReturnUnit { psi_edge: source_edge, .. }
                        if source_edge == psi_edge
                ),
                TargetControlTerminator::ReturnScalar {
                    psi_edge,
                    source_value,
                    ..
                } => matches!(
                    &source_terminal.operation,
                    AbstractOperation::Return {
                        psi_edge: source_edge,
                        value: abstract_value,
                        ..
                    } if source_edge == psi_edge && abstract_value == source_value
                ),
                TargetControlTerminator::ReturnStructural { psi_edge, .. } => matches!(
                    &source_terminal.operation,
                    AbstractOperation::ReturnStructural { psi_edge: source_edge, .. }
                        if source_edge == psi_edge
                ),
                TargetControlTerminator::Crash {
                    psi_edge,
                    cause,
                    site_guard,
                    frontier_lower_bound,
                } => matches!(
                    &source_terminal.operation,
                    AbstractOperation::Crash {
                        psi_edge: source_edge,
                        cause: source_cause,
                        site_guard: source_guard,
                        frontier_lower_bound: source_frontier,
                    } if source_edge == psi_edge
                        && source_cause == cause
                        && source_guard == site_guard
                        && source_frontier == frontier_lower_bound
                ),
                TargetControlTerminator::PrivilegeExit {
                    psi_edge,
                    machine_control,
                    interrupt_control,
                    kind,
                    ..
                } => matches!(
                    &source_terminal.operation,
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
                    &source_terminal.operation,
                    AbstractOperation::EliminateEmpty {
                        psi_edge: source_edge,
                        source: source_place,
                        path: source_path,
                    } if source_edge == psi_edge && source_place == source && source_path == path
                ),
                TargetControlTerminator::InvokeNoNormal {
                    psi_edge, callee, ..
                } => matches!(
                    &source_terminal.operation,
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
                    &source_terminal.operation,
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
                    || source.metadata.work != node.work
                    || source.metadata.effect != node.effect
                    || source.metadata.ownership != node.ownership
                {
                    return Err(LegalizationError::custody().attributed(machine, Some(expected_op)));
                }
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 85+ variant TargetUnitOperation catalog"
                )]
                let literal_ok = match &row.kind {
                    TargetUnitOperation::IntegerConstant {
                        psi_operation,
                        result,
                        scalar_type,
                        value,
                    } => matches!(
                        &node.operation,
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
                    TargetUnitOperation::BooleanConstant {
                        result_type,
                        psi_operation,
                        result,
                        value,
                    } => matches!(
                        &node.operation,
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
                    } => matches!(
                        &node.operation,
                        AbstractOperation::IeeeFloatConstant {
                            psi_operation: source_op,
                            result: source_result,
                            value: source_value,
                        } if source_op == psi_operation
                            && source_result == result
                            && source_value == value
                    ),
                    _ => true,
                };
                if !literal_ok {
                    return Err(LegalizationError::custody().attributed(machine, Some(expected_op)));
                }
            }
        }
    }
    Ok(())
}
