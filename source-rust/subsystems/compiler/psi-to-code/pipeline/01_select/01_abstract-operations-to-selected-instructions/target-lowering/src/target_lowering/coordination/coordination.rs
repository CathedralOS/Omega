// Whole-plan target lowering starts here in
// `lower_to_target_operations_with_settlements_and_installation`. We verify
// deployment profile geometry, derive fixed scalar and mixed structural-scalar
// ABIs for every function, index and validate boundary settlements, installed
// provider calls, and native callback arguments, and build the plan-wide
// borrowed-source and stored-effect reference catalogs before lowering each
// function into a `TargetFunction`. When multiple worker threads are available
// and the plan has at least two functions, we fan out per-function lowering
// with per-thread `StructuralTypeLookup` instances, then attach retained
// function contracts and call-result origins to the resulting
// `TargetOperationPlan`.

// This module coordinates plan-wide admission and fan-out, and stops at the
// boundary of individual function lowering (`super::function::lower_function`).
// It does not interpret control-flow blocks, lay out stack frames, or emit
// machine code.

use super::function::lower_function;
use super::scalar_abi::{
    derive_fixed_scalar_function_abi, derive_mixed_structural_scalar_function_abi,
};
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::AbstractOperationPlan;
use installed_provider_calls::validate_installed_provider_calls;
use provider_admission::AdmittedProviderInstallation;
use settlement_roster::validate_settlement_roster;
use target::NativeTarget;
use target_operations::{BoundarySettlementBinding, TargetFunction, TargetOperationPlan};

mod installed_provider_calls;
pub(crate) mod native_callbacks;
mod settlement_roster;

pub(crate) fn lower_to_target_operations_with_settlements_and_installation(
    plan: &AbstractOperationPlan,
    unit: &optimization_unit::PsiOptimizationUnit,
    target: NativeTarget,
    settlement_bindings: &[BoundarySettlementBinding],
    installation: Option<&AdmittedProviderInstallation>,
    native_callbacks: &[crate::target_lowering::AdmittedNativeCallbackArgument],
    verified_input: Option<&verified_optimization_input::AdmittedLoweringFacts>,
    allow_scalar_cleanup: bool,
) -> Result<TargetOperationPlan, LoweringError> {
    let profile = verified_input
        .and_then(|input| input.target_context())
        .map(|selections| target::TargetProfile::from_canonical_target_name(selections.target()))
        .transpose()
        .map_err(|_| LoweringError::ForeignLoweringFacts("unknown selected deployment profile"))?;
    if profile.is_some_and(|profile| profile.native_realization() != Some(target)) {
        return Err(LoweringError::ForeignLoweringFacts(
            "selected deployment profile has different native geometry",
        ));
    }
    if !plan
        .functions
        .iter()
        .any(|function| function.machine == plan.entry)
    {
        return Err(LoweringError::EntryFunctionMissing(plan.entry));
    }
    let functions_by_machine = plan
        .functions
        .iter()
        .map(|function| (function.machine, function))
        .collect::<DenseIdMap<_, _>>();
    let use_parallel = worker_budget::current_workers() > 1 && plan.functions.len() >= 2;
    let scalar_abis = if use_parallel {
        use worker_budget::prelude::*;
        let rows = plan
            .functions
            .par_iter()
            .map(|function| {
                let selected = verified_input
                    .and_then(|facts| facts.assembly_call_plan(function.machine))
                    .map(|checked| &checked.call);
                derive_fixed_scalar_function_abi(
                    function,
                    target,
                    selected,
                    verified_input
                        .is_some_and(|facts| facts.permits_extended_arguments(function.machine)),
                )
                .map(|abi| abi.map(|abi| (function.machine, abi)))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut map = DenseIdMap::new();
        for row in rows.into_iter().flatten() {
            map.insert(row.0, row.1);
        }
        map
    } else {
        let mut map = DenseIdMap::new();
        for function in &plan.functions {
            let selected = verified_input
                .and_then(|facts| facts.assembly_call_plan(function.machine))
                .map(|checked| &checked.call);
            if let Some(abi) = derive_fixed_scalar_function_abi(
                function,
                target,
                selected,
                verified_input
                    .is_some_and(|facts| facts.permits_extended_arguments(function.machine)),
            )? {
                map.insert(function.machine, abi);
            }
        }
        map
    };
    let borrowed_layouts = match verified_input {
        Some(facts) => facts.borrowed_storage_layouts(target),
        None => {
            verified_optimization_input::borrowed_storage::AdmittedBorrowedStorage::from_plan(plan)
                .map(|storage| storage.layouts().clone())
        }
    }
    .map_err(|reason| LoweringError::FunctionContract {
        machine: plan.entry,
        reason,
    })?;
    let structural_types = StructuralTypeLookup::new(
        &plan.structural_types,
        target,
        verified_input,
        borrowed_layouts.layouts(),
    )
    .map_err(LoweringError::NonDenseStructuralTypes)?;
    let shared_type_facts = structural_types.shared_facts();
    let mixed_structural_scalar_abis = if use_parallel {
        use worker_budget::prelude::*;
        let rows = plan
            .functions
            .par_iter()
            .map_init(
                || {
                    StructuralTypeLookup::with_shared_facts(
                        &plan.structural_types,
                        target,
                        verified_input,
                        borrowed_layouts.layouts(),
                        &shared_type_facts,
                    )
                    .expect("structural types already validated")
                },
                |types, function| {
                    derive_mixed_structural_scalar_function_abi(function, target, types)
                        .map(|abi| abi.map(|abi| (function.machine, abi)))
                },
            )
            .collect::<Result<Vec<_>, _>>()?;
        let mut map = DenseIdMap::new();
        for row in rows.into_iter().flatten() {
            map.insert(row.0, row.1);
        }
        map
    } else {
        let mut map = DenseIdMap::new();
        for function in &plan.functions {
            if let Some(abi) =
                derive_mixed_structural_scalar_function_abi(function, target, &structural_types)?
            {
                map.insert(function.machine, abi);
            }
        }
        map
    };
    let boundary_machines = plan
        .boundary_machines
        .iter()
        .map(|boundary| (boundary.id, boundary))
        .collect::<DenseIdMap<_, _>>();
    let settlements_by_boundary =
        settlement_roster::index_settlement_bindings(&boundary_machines, settlement_bindings)?;
    let installed_by_call =
        installed_provider_calls::index_installed_provider_calls(plan, installation)?;
    let (earliest_fma, boundary_calls) =
        installed_provider_calls::scan_fma_and_boundary_calls(unit);
    if let Some(operation) = earliest_fma {
        return Err(LoweringError::UnsupportedIeeeFloatFmaRealization(operation));
    }
    let unit_functions_by_machine = unit
        .functions
        .iter()
        .map(|function| (function.machine, function))
        .collect::<DenseIdMap<_, _>>();
    let native_callbacks_by_operation = native_callbacks::bind_native_callback_arguments(
        &unit_functions_by_machine,
        target,
        native_callbacks,
    )?;
    validate_installed_provider_calls(plan, &installed_by_call, &boundary_calls)?;
    let installed_by_call =
        super::selected_boundary_calls::index(unit, installed_by_call, verified_input)?;
    validate_settlement_roster(
        &settlements_by_boundary,
        &installed_by_call,
        &boundary_calls,
    )
    .inspect_err(|error| {
        if std::env::var_os("OMEGA_TRACE_NATIVE_BOUNDARY").is_some()
            && let LoweringError::MissingBoundarySettlement(boundary) = error
            && let Some(declaration) = boundary_machines.get(boundary)
        {
            let installations = verified_input.map(|input| input.module().interfaces.installed_interrupt_registrations.iter()
                .filter(|registration| registration.installer == *boundary)
                .map(|registration| (registration.machine, registration.operation, registration.registrar_application.as_str(), registration.callbacks.len()))
                .collect::<Vec<_>>());
            eprintln!("checked interrupt installation records: {installations:?}");
            if let Some(input) = verified_input {
                let module = input.module();
                for registration in module.interfaces.installed_interrupt_registrations.iter().filter(|registration| registration.installer == *boundary) {
                    let helpers = module.interfaces.callback_applications.iter().filter(|application| application.registrar_machine == registration.machine && application.registrar == registration.operation)
                        .map(|application| (application.static_machine_ordinal, application.entry_admitted, application.requirement.as_str(), &application.body)).collect::<Vec<_>>();
                    eprintln!("installed operation helper selections: {helpers:?}");
                    eprintln!("installed registrar ABI: {:?}", module.calling_abi_identity(registration.registrar_boundary));
                }
            }

            eprintln!(
                "unsettled native boundary: id={boundary:?} identity={:?} execution={:?} calls={:?}",
                plan.identities.text(declaration.identity),
                declaration.declaration.as_ref().map(|callable| &callable.execution),
                boundary_calls.keys().filter(|key| key.2 == *boundary).collect::<Vec<_>>(),
            );
        }
    })?;
    if plan.functions.len() != unit.functions.len() {
        return Err(LoweringError::FunctionContract {
            machine: plan.entry,
            reason: "function metadata roster differs",
        });
    }
    let borrowed_reference_sources = super::control_flow::references::borrowed_source_catalog(
        &unit_functions_by_machine,
        &structural_types,
    );
    let stored_reference_effects = verified_input
        .map(|facts| facts.reference_slots().clone())
        .unwrap_or_default();
    let lower_one = |types: &StructuralTypeLookup<'_>,
                     (function, optimized): (
        &abstract_operations::AbstractFunction,
        &optimization_unit::PsiOptimizationFunction,
    )| {
        if function.machine != optimized.machine {
            return Err(LoweringError::FunctionContract {
                machine: function.machine,
                reason: "function metadata identity differs",
            });
        }
        let mut lowered = lower_function(
            function,
            optimized,
            target,
            profile,
            &functions_by_machine,
            &plan.callables,
            borrowed_reference_sources
                .get(&function.machine)
                .cloned()
                .unwrap_or_default(),
            &stored_reference_effects,
            &scalar_abis,
            types,
            &boundary_machines,
            &settlements_by_boundary,
            &installed_by_call,
            &native_callbacks_by_operation,
            verified_input.map(|input| input.installed_interrupts()),
            allow_scalar_cleanup,
        )
        .inspect_err(|error| {
            if std::env::var_os("OMEGA_COMPILER_CHECK_SITES").is_some()
                && matches!(error, LoweringError::InvalidStructuralValueInput { reason, .. }
                    if *reason == "view discard has no affine descriptor carrier")
            {
                let declaration = verified_input.and_then(|input| {
                    let module = input.module();
                    let declaration = module.machine(function.machine)?.declaration.as_ref()?;
                    Some((
                        module.identities.text(declaration.machine.identity()),
                        module.identities.text(declaration.state.identity()),
                        module.identities.text(declaration.callable),
                    ))
                });
                eprintln!(
                    "descriptor-discard catalog machine={:?} entry={:?} declaration={declaration:?} result={:?}",
                    function.machine, function.entry, function.result,
                );
            }
        })?;
        if let Some(plan) =
            verified_input.and_then(|facts| facts.assembly_call_plan(function.machine))
        {
            lowered.assembly_return = Some(plan.result);
            lowered
                .assembly_register_versions
                .clone_from(&plan.assembly_register_versions);
        }
        lowered.assembly_hardware_entry =
            verified_input.and_then(|facts| facts.assembly_hardware_entry(function.machine));
        Ok::<TargetFunction, LoweringError>(lowered)
    };
    // Publication reads only the admitted plan. Report its errors after
    // lowering, regardless of which task finishes first.
    let publish = || crate::preparation::capture_source_publication_from_unit(plan, unit);
    let (functions, publication) = if use_parallel {
        use worker_budget::prelude::*;
        let lower = || {
            let mut order: Vec<(usize, usize)> = unit
                .functions
                .iter()
                .enumerate()
                .map(|(index, function)| {
                    let ops: usize = function.blocks.iter().map(|block| block.nodes.len()).sum();
                    let weight = function.blocks.len().saturating_mul(16).saturating_add(ops);
                    (weight, index)
                })
                .collect();
            order.sort_unstable_by(|left, right| {
                right.0.cmp(&left.0).then_with(|| left.1.cmp(&right.1))
            });
            let results = order
                .par_iter()
                .map_init(
                    || {
                        StructuralTypeLookup::with_shared_facts(
                            &plan.structural_types,
                            target,
                            verified_input,
                            borrowed_layouts.layouts(),
                            &shared_type_facts,
                        )
                        .expect("structural types already validated")
                    },
                    |types, &(_, index)| {
                        let lowered =
                            lower_one(types, (&plan.functions[index], &unit.functions[index]))?;
                        Ok::<_, LoweringError>((index, lowered))
                    },
                )
                .collect::<Result<Vec<_>, _>>()?;
            let mut ordered: Vec<Option<TargetFunction>> =
                (0..plan.functions.len()).map(|_| None).collect();
            for (index, lowered) in results {
                ordered[index] = Some(lowered);
            }
            Ok::<Vec<TargetFunction>, LoweringError>(
                ordered
                    .into_iter()
                    .map(|row| row.expect("every function lowered exactly once"))
                    .collect(),
            )
        };
        let (functions, publication) = worker_budget::join(lower, publish);
        (functions?, publication)
    } else {
        let functions = plan
            .functions
            .iter()
            .zip(&unit.functions)
            .map(|pair| lower_one(&structural_types, pair))
            .collect::<Result<Vec<_>, _>>()?;
        (functions, publish())
    };
    let mut target_plan = TargetOperationPlan {
        publication: publication.map_err(|reason| LoweringError::Publication {
            machine: plan.entry,
            reason,
        })?,
        borrowed_storage_layouts: borrowed_layouts.clone(),
        psi: plan.psi,
        target,
        entry: plan.entry,
        profile,
        native_callback_arguments: native_callbacks_by_operation
            .values()
            .flat_map(|callbacks| callbacks.iter().cloned())
            .collect(),
        functions,
        proved_value_ranges: plan.proved_value_ranges.clone(),
        place_facts: plan
            .functions
            .iter()
            .filter(|function| !function.place_facts.is_empty())
            .map(|function| (function.machine, function.place_facts.clone()))
            .collect(),
        inlined_origins: plan
            .functions
            .iter()
            .filter(|function| !function.inlined_origins.is_empty())
            .map(|function| (function.machine, function.inlined_origins.clone()))
            .collect(),
    };
    super::function_contract::retain(
        plan,
        unit,
        &mut target_plan,
        scalar_abis,
        mixed_structural_scalar_abis,
    )?;
    Ok(target_plan)
}

#[test]
fn parallel_lowering_retains_each_machines_calling_contract() {
    use crate::test_support::*;
    use abstract_operations::{AbstractFunctionResult, AbstractOperation, AbstractResult};
    use semantic_vocabulary::{IntegerValue, MachineId, ScalarType, WorkScheduleIdentity};

    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let choice = sum_type(1, names.intern("Choice"), &mut names, &[]);
    let scalar_type = ScalarType::Integer(u64_type());
    let mut function = function_with_body(
        Vec::new(),
        vec![entry(
            1,
            vec![
                AbstractOperation::IntegerConstant {
                    observed: None,
                    psi_operation: op(1),
                    result: val(1),
                    scalar_type,
                    value: IntegerValue::Unsigned(7),
                },
                AbstractOperation::Return {
                    psi_edge: edge(1),
                    result: val(2),
                    value: val(1),
                    scalar_type,
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    function.result = AbstractFunctionResult::Scalar(AbstractResult {
        value: val(2),
        scalar_type,
    });
    let mut plan = plan(names, vec![choice], function.clone());
    function.machine = MachineId::new(2).unwrap();
    function.structural_parameters.push(parameter(ty(1)));
    plan.functions.push(function);
    let unit = optimization_unit::reconstruct_psi_optimization_unit_seed(
        &plan,
        WorkScheduleIdentity::new(1).unwrap(),
    )
    .unwrap();
    let lower = |workers| {
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                lower_to_target_operations_with_settlements_and_installation(
                    &plan,
                    &unit,
                    HOST(),
                    &[],
                    None,
                    &[],
                    None,
                    false,
                )
                .unwrap()
            })
    };
    let serial = lower(1);
    assert!(serial.functions[0].scalar_abi.is_some());
    assert!(serial.functions[0].mixed_structural_scalar_abi.is_none());
    assert!(serial.functions[1].scalar_abi.is_none());
    assert!(serial.functions[1].mixed_structural_scalar_abi.is_some());
    assert_eq!(serial, lower(2));
}
