// Whole-plan target lowering starts here in `lower_to_target_operations`. We
// verify deployment profile geometry, derive fixed scalar and mixed
// structural-scalar ABIs for every function, index and validate boundary
// settlements, installed provider calls, and native callback arguments, and
// build the plan-wide borrowed-source and stored-effect reference catalogs
// before lowering each function into a `TargetFunction`. When multiple worker
// threads are available and the plan has at least two functions, we fan out
// per-function lowering with per-thread `StructuralTypeLookup` instances, then
// attach retained function contracts and call-result origins to the resulting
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

#[derive(Default)]
pub(crate) struct TargetLoweringOptions<'a> {
    pub(crate) settlement_bindings: &'a [BoundarySettlementBinding],
    pub(crate) installation: Option<&'a AdmittedProviderInstallation>,
    pub(crate) native_callbacks: &'a [crate::target_lowering::AdmittedNativeCallbackArgument],
    pub(crate) verified_input: Option<&'a verified_optimization_input::AdmittedLoweringFacts>,
    pub(crate) allow_scalar_cleanup: bool,
}

pub(crate) fn lower_to_target_operations<
    Workers: legalized_operations::function_ranges::FunctionRanges,
>(
    plan: &AbstractOperationPlan,
    unit: &optimization_unit::PsiOptimizationUnit,
    target: NativeTarget,
    options: TargetLoweringOptions<'_>,
) -> Result<TargetOperationPlan, LoweringError> {
    let TargetLoweringOptions {
        settlement_bindings,
        installation,
        native_callbacks,
        verified_input,
        allow_scalar_cleanup,
    } = options;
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
    let scalar_abis = {
        let parts = legalized_operations::function_ranges::map_ranges::<Workers, _>(
            plan.functions.len(),
            |range| {
                let mut entries = Vec::with_capacity(range.len());
                for function in &plan.functions[range] {
                    let selected = verified_input
                        .and_then(|facts| facts.assembly_call_plan(function.machine))
                        .map(|checked| &checked.call);
                    if let Some(abi) = derive_fixed_scalar_function_abi(
                        function,
                        target,
                        selected,
                        verified_input.is_some_and(|facts| {
                            facts.permits_extended_arguments(function.machine)
                        }),
                    )? {
                        entries.push((function.machine, abi));
                    }
                }
                Ok::<_, LoweringError>(entries)
            },
        );
        let mut map = DenseIdMap::new();
        for part in parts {
            for (machine, abi) in part? {
                map.insert(machine, abi);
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
    let mixed_structural_scalar_abis = {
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
        installed_provider_calls::scan_fma_and_boundary_calls(unit, verified_input);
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
                .map(|registration| (registration.machine, registration.operation, registration.registrar_application.as_ref(), registration.callbacks.len()))
                .collect::<Vec<_>>());
            eprintln!("checked interrupt installation records: {installations:?}");
            if let Some(input) = verified_input {
                let module = input.module();
                for registration in module.interfaces.installed_interrupt_registrations.iter().filter(|registration| registration.installer == *boundary) {
                    let helpers = module.interfaces.callback_applications.iter().filter(|application| application.registrar_machine == registration.machine && application.registrar == registration.operation)
                        .map(|application| (application.static_machine_ordinal, application.entry_admitted, application.requirement.as_ref(), &application.body)).collect::<Vec<_>>();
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
    let installed_by_call =
        super::selected_boundary_calls::index(unit, installed_by_call, verified_input)?;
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
    let empty_borrowed_sources: super::control_flow::references::BorrowedSources =
        std::sync::Arc::new(DenseIdMap::new());
    let lower_one = |types: &StructuralTypeLookup<'_>,
                     scratch: &mut super::control_flow::GraphScratch,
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
            scratch,
            target,
            profile,
            &functions_by_machine,
            &plan.callables,
            borrowed_reference_sources
                .get(&function.machine)
                .map_or_else(|| std::sync::Arc::clone(&empty_borrowed_sources), std::sync::Arc::clone),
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
            lowered.assembly_register_versions =
                std::sync::Arc::from(plan.assembly_register_versions.as_slice());
        }
        lowered.assembly_hardware_entry =
            verified_input.and_then(|facts| facts.assembly_hardware_entry(function.machine));
        super::function_contract::retain_storage(
            function,
            optimized,
            &mut lowered,
            mixed_structural_scalar_abis.contains_key(&function.machine),
        );
        Ok::<TargetFunction, LoweringError>(lowered)
    };
    // Publication reads only the admitted plan. Report its errors after
    // lowering, regardless of which task finishes first.
    let publish = || crate::preparation::capture_source_publication_from_unit(plan, unit);
    let resolver = structural_types.worker_factory(target);
    drop(structural_types);
    let parts = legalized_operations::function_ranges::map_ranges::<Workers, _>(
        plan.functions.len(),
        |range| {
            let types = resolver().map_err(LoweringError::NonDenseStructuralTypes)?;
            let mut scratch = super::control_flow::GraphScratch::default();
            range
                .map(|index| {
                    let result = lower_one(
                        &types,
                        &mut scratch,
                        (&plan.functions[index], &unit.functions[index]),
                    );
                    scratch.reset();
                    result
                })
                .collect::<Result<Vec<_>, _>>()
        },
    );
    let mut functions = Vec::with_capacity(plan.functions.len());
    for part in parts {
        functions.extend(part?);
    }
    let publication = publish();
    let mut target_plan = TargetOperationPlan {
        publication: publication.map_err(|reason| LoweringError::Publication {
            machine: plan.entry,
            reason: reason.into(),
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
        place_facts: std::sync::Arc::from(
            plan.functions
                .iter()
                .filter(|function| !function.place_facts.is_empty())
                .map(|function| {
                    (
                        function.machine,
                        std::sync::Arc::clone(&function.place_facts),
                    )
                })
                .collect::<Vec<_>>(),
        ),
        inlined_origins: std::sync::Arc::from(
            plan.functions
                .iter()
                .filter(|function| !function.inlined_origins.is_empty())
                .map(|function| (function.machine, function.inlined_origins.clone()))
                .collect::<Vec<_>>(),
        ),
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
    let mut params = function.structural_parameters.to_vec();
    params.push(parameter(ty(1)));
    function.structural_parameters = params.into();
    plan.functions.push(function);
    let unit = optimization_unit::reconstruct_psi_optimization_unit_seed(
        &plan,
        WorkScheduleIdentity::new(1).unwrap(),
    )
    .unwrap();
    struct TwoRanges;
    impl legalized_operations::function_ranges::FunctionRanges for TwoRanges {
        fn workers() -> usize {
            2
        }
        fn map<T: Send, R: Send>(jobs: Vec<T>, run: impl Fn(T) -> R + Sync + Send) -> Vec<R> {
            assert_eq!(jobs.len(), 2);
            std::thread::scope(|scope| {
                let run = &run;
                let handles: Vec<_> = jobs
                    .into_iter()
                    .map(|job| scope.spawn(move || run(job)))
                    .collect();
                handles
                    .into_iter()
                    .map(|handle| handle.join().unwrap())
                    .collect()
            })
        }
    }
    let serial = lower_to_target_operations::<legalized_operations::function_ranges::SingleRange>(
        &plan,
        &unit,
        HOST(),
        TargetLoweringOptions::default(),
    )
    .unwrap();
    assert!(serial.functions[0].scalar_abi.is_some());
    assert!(serial.functions[0].mixed_structural_scalar_abi.is_none());
    assert!(serial.functions[1].scalar_abi.is_none());
    assert!(serial.functions[1].mixed_structural_scalar_abi.is_some());
    assert_eq!(
        serial,
        lower_to_target_operations::<TwoRanges>(
            &plan,
            &unit,
            HOST(),
            TargetLoweringOptions::default()
        )
        .unwrap()
    );
}

#[test]
fn case_payload_release_requires_a_live_reference_on_its_edge() {
    use crate::test_support::*;
    use abstract_operations::{AbstractOperation, AbstractStructuralCaseSuccessor};
    use semantic_vocabulary::{StructuralFieldId, WorkScheduleIdentity};
    use terminal_psi::{
        BindingRelevance, StructuralAccess, StructuralFieldDeclaration, StructuralFieldType,
        StructuralPathSegment, TerminalAffineCleanupAction,
    };

    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let storage = sum_type(1, names.intern("Storage"), &mut names, &[]);
    let reference = reference_type(2, names.intern("Reference"), storage.id);
    let payload = StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: StructuralFieldId::new(1).unwrap(),
        identity: names.intern("inputs"),
        relevance: BindingRelevance::Relevant,
        field_type: StructuralFieldType::Structural(reference.id),
        storage: None,
    };
    let path = vec![
        StructuralPathSegment::Case(case_id(1)),
        StructuralPathSegment::Field(payload.identity),
    ];
    let origin = sum_type(3, names.intern("Origin"), &mut names, &[payload]);
    let mut parameter = parameter(origin.id);
    parameter.access = StructuralAccess::Owned;
    let source = parameter.place;
    let successor = |case, target| AbstractStructuralCaseSuccessor {
        psi_edge: edge(case),
        target: block_id(target),
        case: case_id(case),
        payloads: Vec::new(),
        structural_bindings: Vec::new(),
        cleanup_actions: Vec::new(),
    };
    let finish = |exit| AbstractOperation::ReturnUnit {
        psi_edge: edge(exit),
        cleanup_actions: vec![TerminalAffineCleanupAction::RetireHome(source)],
    };
    let release = |operation| AbstractOperation::ReleaseReference {
        psi_operation: op(operation),
        source,
        path: path.clone(),
    };
    let function = function_with_body(
        vec![parameter],
        vec![
            entry(
                1,
                vec![AbstractOperation::StructuralCase {
                    psi_block: block_id(1),
                    source,
                    path: Vec::new(),
                    cases: vec![successor(1, 2), successor(2, 3)],
                }],
            ),
            entry(2, vec![release(1), finish(3)]),
            entry(3, vec![finish(4)]),
        ],
    );
    let mut program = plan(names, vec![storage, reference, origin], function);
    let lower = |program: &AbstractOperationPlan| {
        let unit = optimization_unit::reconstruct_psi_optimization_unit_seed(
            program,
            WorkScheduleIdentity::new(1).unwrap(),
        )
        .unwrap();
        lower_to_target_operations::<legalized_operations::function_ranges::SingleRange>(
            program,
            &unit,
            target::NativeTarget::macos_arm64(),
            TargetLoweringOptions::default(),
        )
    };
    lower(&program).unwrap();
    program.functions[0].blocks[1].operations = vec![release(1), release(2), finish(3)];
    assert!(matches!(
        lower(&program),
        Err(LoweringError::UnsupportedControlFlow { machine: owner, .. }) if owner == machine()
    ));
}
