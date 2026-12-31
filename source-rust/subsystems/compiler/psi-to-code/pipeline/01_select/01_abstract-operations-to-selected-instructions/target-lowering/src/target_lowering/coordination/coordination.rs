//! Bind the common call and storage contracts before distributing functions.
//! Each worker lowers and legalizes one graph at a time. The ordered join
//! combines signatures, installation uses and the closed selection inputs.

use super::function::lower_function;
use super::scalar_abi::{
    derive_fixed_scalar_function_abi, derive_mixed_structural_scalar_function_abi,
};
use crate::preparation::{CallableProjection, PreparationEvidence, Projection, ProjectionInputs};
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::AbstractOperationPlan;
use installed_provider_calls::validate_installed_provider_calls;
use provider_admission::AdmittedProviderInstallation;
use settlement_roster::validate_settlement_roster;
use std::borrow::Cow;
use target::NativeTarget;
use target_operations::{BoundarySettlementBinding, TargetOperationPlan};
use verified_optimization_input::publication::EmissionProgramFacts;

mod installed_provider_calls;
pub(crate) mod native_callbacks;
mod settlement_roster;

#[derive(Default)]
pub(crate) struct TargetLoweringOptions<'a> {
    pub(crate) layouts:
        Option<std::sync::Arc<calling_conventions::terminal_layout::StructuralLayouts<'a>>>,
    pub(crate) settlement_bindings: &'a [BoundarySettlementBinding],
    pub(crate) installation: Option<&'a AdmittedProviderInstallation>,
    pub(crate) native_callbacks: &'a [crate::target_lowering::AdmittedNativeCallbackArgument],
    pub(crate) verified_input: Option<&'a verified_optimization_input::AdmittedLoweringFacts>,
    pub(crate) allow_scalar_cleanup: bool,
}

enum FunctionInput<'a> {
    Owned(&'a mut optimization_unit::PsiOptimizationFunction),
    Retained(&'a optimization_unit::PsiOptimizationFunction),
}

pub(crate) fn lower_and_prepare<Workers: legalized_operations::function_ranges::FunctionRanges>(
    plan: &AbstractOperationPlan,
    input: Cow<'_, optimization_unit::PsiOptimizationUnit>,
    target: NativeTarget,
    options: TargetLoweringOptions<'_>,
    preparation: ProjectionInputs<'_>,
    callable_projection: CallableProjection<'_>,
    selection: optimization_core::OptimizationSelectionIdentity,
    budget: optimization_core::OptimizationWorkBudget,
) -> Result<
    (
        TargetOperationPlan,
        legalized_operations::PreparedExecutionPlan,
        EmissionProgramFacts,
    ),
    LoweringError,
> {
    let unit = input.as_ref();
    let ranges = crate::operation_ranges::<Workers>(unit);
    let TargetLoweringOptions {
        layouts,
        settlement_bindings,
        installation,
        native_callbacks,
        verified_input,
        allow_scalar_cleanup,
    } = options;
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
    // Each phase dispatches across the same worker pool. Finish one before
    // starting the next so no branch waits on another branch's mailboxes.
    let invocations = callable_projection.solve::<Workers>(&unit.callables);
    let invocations = invocations.map_err(|reason| {
        super::optimized::preparation_error(
            crate::preparation::TargetOperationAuditError::CallableValueProvenance { reason },
        )
    })?;
    let publication =
        crate::preparation::capture_source_publication_from_unit::<Workers>(plan, unit, &ranges);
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
    let structural_types = StructuralTypeLookup::build(
        &plan.structural_types,
        target,
        verified_input,
        borrowed_layouts.layouts(),
        layouts,
    )
    .map_err(LoweringError::NonDenseStructuralTypes)?;
    let resolver = structural_types.signature_worker_factory();

    let mixed_by_function = {
        let parts = legalized_operations::function_ranges::map_ranges::<Workers, _>(
            plan.functions.len(),
            |range| {
                let worker_structural = resolver();
                let mut entries = Vec::with_capacity(range.len());
                for function in &plan.functions[range] {
                    entries.push(derive_mixed_structural_scalar_function_abi(
                        function,
                        target,
                        &worker_structural,
                    )?);
                }
                Ok::<_, LoweringError>(entries)
            },
        );
        let mut all = Vec::with_capacity(plan.functions.len());
        for part in parts {
            all.extend(part?);
        }
        all
    };
    let borrowed_reference_sources = super::control_flow::references::borrowed_source_catalog::<
        Workers,
    >(&unit.functions, structural_types.layouts());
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
        installed_provider_calls::scan_fma_and_boundary_calls::<Workers>(unit, verified_input);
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
    let stored_reference_effects = verified_input
        .map(|facts| facts.reference_slots().clone())
        .unwrap_or_default();
    let empty_borrowed_sources: super::control_flow::references::BorrowedSources =
        std::sync::Arc::new(DenseIdMap::new());
    let lower_one = |types: &StructuralTypeLookup<'_>,
                     scratch: &mut super::control_flow::GraphScratch,
                     mixed_abi: Option<target_operations::MixedStructuralScalarFunctionAbi>,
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
        }
        lowered.assembly_hardware_entry =
            verified_input.and_then(|facts| facts.assembly_hardware_entry(function.machine));
        lowered.assembly_verbatim =
            verified_input.is_some_and(|facts| facts.is_assembly_verbatim(function.machine));
        lowered.structural_contract = super::function_contract::build_structural_contract(
            function,
            optimized,
            !lowered.parameters.is_empty(),
            mixed_abi.is_some(),
        );
        if lowered.machine != function.machine {
            return Err(LoweringError::FunctionContract {
                machine: function.machine,
                reason: "function contract identity differs",
            });
        }
        lowered.scalar_abi = scalar_abis.get(&function.machine).cloned();
        lowered.mixed_structural_scalar_abi = mixed_abi;
        Ok::<super::control_flow::LoweredPendingFunction, LoweringError>(lowered)
    };
    drop(unit_functions_by_machine);
    drop(boundary_calls);
    let (publication, emission) = publication.map_err(|reason| LoweringError::Publication {
        machine: plan.entry,
        reason: reason.into(),
    })?;
    let mut target_plan = TargetOperationPlan {
        publication,
        borrowed_storage_layouts: borrowed_layouts.clone(),
        psi: plan.psi,
        target,
        entry: plan.entry,
        profile,
        native_callback_arguments: native_callbacks_by_operation
            .values()
            .flat_map(|callbacks| callbacks.iter().cloned())
            .collect(),
        functions: Vec::new(),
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
    let optimization_unit = unit.identity;
    let work_schedule = unit.work_schedule;
    let retain_original = matches!(input, Cow::Borrowed(_));
    // No cross-function read of optimization nodes remains. Keep shared
    // obligations and immutable signatures outside the disjoint work rows.
    let mut owned;
    let obligations;
    let (sources, accepted_obligation_facts): (Vec<_>, &[_]) = match input {
        Cow::Borrowed(original) => (
            original
                .functions
                .iter()
                .map(FunctionInput::Retained)
                .enumerate()
                .collect(),
            &original.accepted_obligation_facts,
        ),
        Cow::Owned(unit) => {
            owned = unit.functions.into_rows();
            obligations = unit.accepted_obligation_facts;
            (
                owned
                    .iter_mut()
                    .map(FunctionInput::Owned)
                    .enumerate()
                    .collect(),
                &obligations,
            )
        }
    };
    let mut jobs = sources
        .into_iter()
        .zip(mixed_by_function)
        .collect::<Vec<_>>();
    let evidence = PreparationEvidence {
        optimization_unit,
        work_schedule,
        accepted_obligation_facts,
    };
    let projection = Projection::new(&target_plan, evidence, preparation)
        .map_err(super::optimized::preparation_error)?;
    let mut remaining = jobs.as_mut_slice();
    let chunks = ranges.into_iter().map(|range| {
        let (chunk, tail) = std::mem::take(&mut remaining).split_at_mut(range.len());
        remaining = tail;
        chunk
    });
    let parts = optimization_core::function_ranges::ordered::<Workers, _, _>(chunks, |chunk| {
        let types = resolver()
            .with_geometry(target)
            .map_err(LoweringError::NonDenseStructuralTypes)?;
        let mut scratch = super::control_flow::GraphScratch::default();
        let mut projector = Ok(projection.range());
        let mut originals = Vec::new();
        for ((index, source), mixed) in chunk {
            let optimized = match source {
                FunctionInput::Retained(row) => *row,
                FunctionInput::Owned(row) => &**row,
            };
            let mut pending = lower_one(
                &types,
                &mut scratch,
                mixed.take(),
                (&plan.functions[*index], optimized),
            )?;
            scratch.reset();
            if retain_original {
                let function =
                    pending.into_target_function(optimized, verified_input, &mut scratch)?;
                // Lowering errors take precedence over projection errors, even
                // when the earlier projection failed in a different range.
                if let Ok(range) = &mut projector {
                    match range.push_retained(types.projections(), &function) {
                        Ok(()) => originals.push(function),
                        Err(error) => projector = Err(error),
                    }
                }
            } else {
                // Stream directly from the lowered pending blocks into
                // LegalizedSlab while `optimized` metadata is still live, then
                // drop the owned optimization bodies and recycle instruction buffers.
                if let Ok(range) = &mut projector
                    && let Err(error) = range.push_pending(
                        types.projections(),
                        &mut pending,
                        optimized,
                        verified_input,
                    )
                {
                    projector = Err(error);
                }
                scratch.reclaim_pending(pending.blocks);
                if let FunctionInput::Owned(row) = source {
                    row.blocks = Vec::new();
                    row.facts = Vec::new();
                }
            }
        }
        Ok::<_, LoweringError>((originals, projector.map(|range| range.output)))
    });
    assert!(remaining.is_empty(), "lowering omitted functions");
    drop(jobs);
    let mut originals = Vec::new();
    let mut ranges = Vec::with_capacity(parts.len());
    for part in parts {
        let (retained, range) = part?;
        originals.extend(retained);
        ranges.push(range);
    }
    let ranges = ranges
        .into_iter()
        .collect::<Result<Vec<_>, _>>()
        .map_err(super::optimized::preparation_error)?;
    let (rosters, abis) = projection
        .finish(ranges)
        .map_err(super::optimized::preparation_error)?;
    target_plan.functions = originals;
    let proved = if retain_original {
        target_plan.proved_value_ranges.clone()
    } else {
        std::mem::take(&mut target_plan.proved_value_ranges)
    };
    let prepared = crate::preparation::seal_execution_plan(
        &target_plan,
        proved,
        evidence,
        rosters,
        &invocations,
        abis,
        selection,
        budget,
    )
    .map_err(super::optimized::preparation_error)?;
    Ok((target_plan, prepared, emission))
}

#[cfg(test)]
fn lower_fixture<Workers: legalized_operations::function_ranges::FunctionRanges>(
    plan: &AbstractOperationPlan,
    input: Cow<'_, optimization_unit::PsiOptimizationUnit>,
    target: NativeTarget,
) -> Result<
    (
        TargetOperationPlan,
        legalized_operations::PreparedExecutionPlan,
    ),
    LoweringError,
> {
    let module = terminal_psi::TerminalModule::for_entry(plan.entry);
    let interrupts = provider_admission::AdmittedInstalledInterruptCohort::empty(plan.psi);
    let helpers =
        provider_admission::installed_interrupt_helpers::PreparedInstalledInterruptHelpers::new(
            plan.psi,
            &module,
            &interrupts,
        );
    let roots = crate::preparation::NativeCallableBindings::default();
    let callable_projection = CallableProjection::new::<
        legalized_operations::function_ranges::SingleRange,
    >(&input, &roots, None, &[])
    .unwrap();
    lower_and_prepare::<Workers>(
        plan,
        input,
        target,
        TargetLoweringOptions::default(),
        ProjectionInputs {
            origins: crate::preparation::BoundaryOriginFacts {
                installation: None,
                target_context: None,
                module: &module,
            },
            installed_interrupts: &interrupts,
            helpers: &helpers,
            types: crate::test_support::fixture_types(),
            eliminate_invariants: false,
        },
        callable_projection,
        optimization_core::OptimizationSelections::default().identity(),
        crate::test_support::standalone_budget(),
    )
    .map(|(target, prepared, _)| (target, prepared))
}

#[cfg(test)]
struct Parallel<const COUNT: usize>;

#[cfg(test)]
impl<const COUNT: usize> legalized_operations::function_ranges::FunctionRanges for Parallel<COUNT> {
    fn workers() -> usize {
        COUNT
    }

    fn join<Left: Send, Right: Send>(
        left: impl FnOnce() -> Left + Send,
        right: impl FnOnce() -> Right + Send,
    ) -> (Left, Right) {
        std::thread::scope(|scope| {
            let left = scope.spawn(left);
            let right = right();
            (left.join().unwrap(), right)
        })
    }

    fn map<T: Send, R: Send>(jobs: Vec<T>, run: impl Fn(T) -> R + Sync + Send) -> Vec<R> {
        std::thread::scope(|scope| {
            let run = &run;
            let mut jobs = jobs.into_iter();
            let width = jobs.len().div_ceil(COUNT).max(1);
            let mut handles = Vec::new();
            while jobs.len() != 0 {
                let chunk = jobs.by_ref().take(width).collect::<Vec<_>>();
                handles.push(scope.spawn(move || chunk.into_iter().map(run).collect::<Vec<_>>()));
            }
            handles
                .into_iter()
                .flat_map(|handle| handle.join().unwrap())
                .collect()
        })
    }
}

#[test]
fn one_final_identity_matches_seed_attachment_and_inlining_hashes() {
    use crate::test_support::*;
    use optimization_core::function_ranges::SingleRange;
    use optimization_unit::{AcceptedObligationFact, OptimizationPlanSource};
    use semantic_vocabulary::{BooleanWidth, ObligationId, ScalarType, WorkScheduleIdentity};
    let function = function_with_body(
        Vec::new(),
        vec![entry(
            1,
            vec![
                abstract_operations::AbstractOperation::BooleanConstant {
                    psi_operation: op(1),
                    result: val(1),
                    result_type: ScalarType::BooleanBits(BooleanWidth::BYTE),
                    value: false,
                },
                abstract_operations::AbstractOperation::ReturnUnit {
                    psi_edge: edge(1),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    let mut plan = plan(Default::default(), Vec::new(), function);
    let seed = optimization_unit::reconstruct_psi_optimization_unit_seed(
        &plan,
        WorkScheduleIdentity::new(1).unwrap(),
    )
    .unwrap();
    let facts = vec![AcceptedObligationFact::new(
        plan.psi,
        [1; 32],
        plan.entry,
        op(1),
        ObligationId::new(1).unwrap(),
        vec![1],
    )];
    let mut eager =
        optimization_unit::attach_accepted_obligation_facts(seed.clone(), facts.clone()).unwrap();
    let mut pending = seed.attach_obligations_before_refresh(facts).unwrap();
    assert_ne!(pending.identity, eager.identity);
    let attached = eager.identity;
    let changed = [plan.entry];
    let abstract_operations::AbstractOperation::BooleanConstant { value, .. } =
        &mut plan.functions[0].blocks[0].operations[0]
    else {
        panic!("expected constant")
    };
    *value = true;
    optimization_unit::refresh_functions_after_abstract_inlining(&mut eager, &plan, &changed)
        .unwrap();
    assert_ne!(attached, eager.identity);
    pending
        .finish_abstract_inlining::<SingleRange>(
            OptimizationPlanSource::Taking(&mut plan),
            &changed,
        )
        .unwrap();
    assert_eq!(pending.identity, eager.identity);
}

#[test]
fn parallel_frozen_geometry_matches_lazy_layouts() {
    use crate::test_support::*;
    use legalized_operations::native_geometry::{FrozenNativeGeometries, NativeGeometry};
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let field = scalar_field(1, names.intern("value"), u64_type());
    let mut element = reference_type(3, names.intern("Element"), ty(1));
    element.shape = terminal_psi::StructuralTypeShape::PrimitiveScalar(
        semantic_vocabulary::ScalarType::Integer(u32_type()),
    );
    let mut sequence = reference_type(4, names.intern("Sequence"), ty(1));
    sequence.shape = terminal_psi::StructuralTypeShape::ElementView {
        element: ty(3),
        access: None,
    };
    let mut placed = reference_type(5, names.intern("Placed"), ty(1));
    let mut member = scalar_field(1, names.intern("member"), u32_type());
    member.storage = Some(semantic_vocabulary::AuthoredFieldStorage::Direct { byte_offset: 4 });
    placed.shape = terminal_psi::StructuralTypeShape::Record {
        fields: vec![member],
        storage: terminal_psi::StructuralRecordStorage::AccessView(
            semantic_vocabulary::AuthoredRecordStorage {
                byte_size: 8,
                byte_alignment: 4,
            },
        ),
    };
    let declarations = [
        sum_type(1, names.intern("Choice"), &mut names, &[field]),
        reference_type(2, names.intern("Reference"), ty(1)),
        element,
        sequence,
        placed,
    ];
    let inputs = calling_conventions::terminal_layout::StorageLayoutInputs {
        owned_sequences: &[(ty(4), 3)],
        ..Default::default()
    };
    let lazy = NativeGeometry::with_storage_inputs(&declarations, inputs, HOST()).unwrap();
    let layouts = calling_conventions::terminal_layout::StructuralLayouts::with_storage_inputs(
        &declarations,
        inputs,
    )
    .unwrap();
    let catalog = FrozenNativeGeometries::from_layouts::<Parallel<4>>(
        &declarations,
        inputs,
        HOST(),
        &layouts,
    )
    .unwrap();
    let frozen = catalog.get(&declarations, inputs).unwrap();
    assert_eq!(frozen.owned_sequence(ty(4)).unwrap().capacity, 3);
    let member = declarations[4].shape.fields().next().unwrap();
    assert_eq!(
        frozen
            .field_placement(member, ty(5), 0)
            .unwrap()
            .byte_offset,
        4
    );
    for row in &declarations {
        let id = row.id;
        assert_eq!(lazy.shape(id), frozen.shape(id));
        assert_eq!(lazy.sum_layout(id), frozen.sum_layout(id));
        assert_eq!(lazy.owned_sequence(id), frozen.owned_sequence(id));
        assert_eq!(
            lazy.internal_borrow_shape(id),
            frozen.internal_borrow_shape(id)
        );
        assert_eq!(lazy.scalar_storage_type(id), frozen.scalar_storage_type(id));
        assert_eq!(
            lazy.is_internal_vector128_type(id),
            frozen.is_internal_vector128_type(id)
        );
        for access in [
            terminal_psi::StructuralAccess::Owned,
            terminal_psi::StructuralAccess::SharedBorrow,
            terminal_psi::StructuralAccess::MutableBorrow,
        ] {
            assert_eq!(
                lazy.formal_storage_shape(id, access),
                frozen.formal_storage_shape(id, access)
            );
        }
        for field in row.shape.fields() {
            assert_eq!(
                lazy.field_storage_shape(field, id),
                frozen.field_storage_shape(field, id)
            );
            let placement = |geometry: &NativeGeometry<'_>| {
                geometry
                    .field_placement(field, id, 0)
                    .map(|value| (value.shape, value.byte_offset, value.element_stride))
            };
            assert_eq!(placement(&lazy), placement(&frozen));
        }
    }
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
    let mut second_machine_parameters = function.structural_parameters.to_vec();
    second_machine_parameters.push(parameter(ty(1)));
    function.structural_parameters = second_machine_parameters.into();
    plan.functions.push(function);
    for machine in 3..=81 {
        let mut next = plan.functions[0].clone();
        next.machine = MachineId::new(machine).unwrap();
        plan.functions.push(next);
    }
    let unit = optimization_unit::reconstruct_psi_optimization_unit_seed(
        &plan,
        WorkScheduleIdentity::new(1).unwrap(),
    )
    .unwrap();
    assert_eq!(crate::operation_ranges::<Parallel<4>>(&unit).len(), 4);
    assert_eq!(crate::operation_ranges::<Parallel<16>>(&unit).len(), 16);
    let serial = lower_fixture::<legalized_operations::function_ranges::SingleRange>(
        &plan,
        Cow::Borrowed(&unit),
        HOST(),
    )
    .unwrap();
    assert_eq!(serial.1.plan().optimization_unit, unit.identity);
    assert!(serial.0.functions[0].scalar_abi.is_some());
    assert!(serial.0.functions[0].mixed_structural_scalar_abi.is_none());
    assert!(serial.0.functions[1].scalar_abi.is_none());
    assert!(serial.0.functions[1].mixed_structural_scalar_abi.is_some());
    assert_eq!(
        serial,
        lower_fixture::<Parallel<4>>(&plan, Cow::Borrowed(&unit), HOST()).unwrap()
    );
    assert_eq!(
        serial,
        lower_fixture::<Parallel<16>>(&plan, Cow::Borrowed(&unit), HOST()).unwrap()
    );
    let (_, streamed_four) =
        lower_fixture::<Parallel<4>>(&plan, Cow::Owned(unit.clone()), HOST()).unwrap();
    assert_eq!(streamed_four.scalar_slabs(), serial.1.scalar_slabs());
    assert_eq!(streamed_four, serial.1);
    let (consumed, streamed) =
        lower_fixture::<Parallel<16>>(&plan, Cow::Owned(unit), HOST()).unwrap();
    assert_eq!(streamed.scalar_slabs(), serial.1.scalar_slabs());
    assert_eq!(streamed, serial.1);
    assert!(consumed.functions.is_empty());
    assert!(
        serial
            .0
            .functions
            .iter()
            .all(|function| !function.graph.blocks.is_empty())
    );
}

#[test]
fn direct_slab_invariant_elimination_matches_borrowed_and_seals_deterministic_receipt() {
    use crate::test_support::*;
    use abstract_operations::{
        AbstractFunctionResult, AbstractOperation, AbstractResult, AbstractSuccessor, ValueBinding,
    };
    use semantic_vocabulary::{IntegerValue, MachineId, ScalarType, WorkScheduleIdentity};

    let names = terminal_psi::TerminalIdentityTableBuilder::default();
    let scalar_type = ScalarType::Integer(u64_type());
    let bool_type = ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
    // Entry block jumps into a two-block loop carrying an invariant scalar
    // parameter (`val(2)` always bound to entry parameter `val(1)`) and a
    // varying induction parameter (`val(3)`).
    let loop_function = |machine_id: u64| {
        let mut func = function_with_body(
            Vec::new(),
            vec![
                abstract_operations::AbstractBlock {
                    block: block_id(1),
                    parameters: Vec::new(),
                    structural_parameters: Vec::new(),
                    operations: vec![
                        AbstractOperation::IntegerConstant {
                            observed: None,
                            psi_operation: op(1),
                            result: val(4),
                            scalar_type,
                            value: IntegerValue::Unsigned(0),
                        },
                        AbstractOperation::Jump {
                            psi_edge: edge(1),
                            target: block_id(2),
                            bindings: vec![
                                ValueBinding {
                                    parameter: val(2),
                                    argument: val(1),
                                    scalar_type,
                                },
                                ValueBinding {
                                    parameter: val(3),
                                    argument: val(4),
                                    scalar_type,
                                },
                            ],
                            structural_bindings: Vec::new(),
                            cleanup_actions: Vec::new(),
                        },
                    ],
                },
                abstract_operations::AbstractBlock {
                    block: block_id(2),
                    parameters: vec![
                        abstract_operations::AbstractParameter {
                            value: val(2),
                            scalar_type,
                        },
                        abstract_operations::AbstractParameter {
                            value: val(3),
                            scalar_type,
                        },
                    ],
                    structural_parameters: Vec::new(),
                    operations: vec![
                        AbstractOperation::IntegerLessThan {
                            psi_operation: op(2),
                            result: val(5),
                            result_type: bool_type,
                            left: val(3),
                            right: val(2),
                        },
                        AbstractOperation::Conditional {
                            condition: val(5),
                            when_true: AbstractSuccessor {
                                psi_edge: edge(2),
                                target: block_id(3),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                cleanup_actions: Vec::new(),
                            },
                            when_false: AbstractSuccessor {
                                psi_edge: edge(3),
                                target: block_id(4),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                cleanup_actions: Vec::new(),
                            },
                        },
                    ],
                },
                abstract_operations::AbstractBlock {
                    block: block_id(3),
                    parameters: Vec::new(),
                    structural_parameters: Vec::new(),
                    operations: vec![
                        AbstractOperation::IntegerConstant {
                            observed: None,
                            psi_operation: op(3),
                            result: val(6),
                            scalar_type,
                            value: IntegerValue::Unsigned(1),
                        },
                        AbstractOperation::IntegerArithmetic {
                            psi_operation: op(4),
                            result: val(7),
                            scalar_type: u64_type(),
                            arithmetic: abstract_operations::IntegerArithmetic::new(
                                abstract_operations::IntegerOverflowPolicy::Wrapping,
                                abstract_operations::IntegerArithmeticOperator::Add,
                                None,
                            )
                            .unwrap(),
                            left: val(3),
                            right: val(6),
                        },
                        AbstractOperation::Jump {
                            psi_edge: edge(4),
                            target: block_id(2),
                            bindings: vec![
                                ValueBinding {
                                    parameter: val(2),
                                    argument: val(2),
                                    scalar_type,
                                },
                                ValueBinding {
                                    parameter: val(3),
                                    argument: val(7),
                                    scalar_type,
                                },
                            ],
                            structural_bindings: Vec::new(),
                            cleanup_actions: Vec::new(),
                        },
                    ],
                },
                abstract_operations::AbstractBlock {
                    block: block_id(4),
                    parameters: Vec::new(),
                    structural_parameters: Vec::new(),
                    operations: vec![AbstractOperation::Return {
                        psi_edge: edge(5),
                        result: val(8),
                        value: val(2),
                        scalar_type,
                        cleanup_actions: Vec::new(),
                    }],
                },
            ],
        );
        func.machine = MachineId::new(machine_id).unwrap();
        func.parameters = vec![abstract_operations::AbstractParameter {
            value: val(1),
            scalar_type,
        }]
        .into();
        func.result = AbstractFunctionResult::Scalar(AbstractResult {
            value: val(8),
            scalar_type,
        });
        func
    };
    let mut plan = plan(names, Vec::new(), loop_function(1));
    plan.functions.push(loop_function(2));
    let unit = optimization_unit::reconstruct_psi_optimization_unit_seed(
        &plan,
        WorkScheduleIdentity::new(1).unwrap(),
    )
    .unwrap();
    let module = terminal_psi::TerminalModule::for_entry(plan.entry);
    let interrupts = provider_admission::AdmittedInstalledInterruptCohort::empty(plan.psi);
    let helpers =
        provider_admission::installed_interrupt_helpers::PreparedInstalledInterruptHelpers::new(
            plan.psi,
            &module,
            &interrupts,
        );
    let roots = crate::preparation::NativeCallableBindings::default();
    let run = |borrowed: bool| {
        let input = if borrowed {
            Cow::Borrowed(&unit)
        } else {
            Cow::Owned(unit.clone())
        };
        let callable_projection = CallableProjection::new::<
            legalized_operations::function_ranges::SingleRange,
        >(&input, &roots, None, &[])
        .unwrap();
        lower_and_prepare::<legalized_operations::function_ranges::SingleRange>(
            &plan,
            input,
            HOST(),
            TargetLoweringOptions::default(),
            ProjectionInputs {
                origins: crate::preparation::BoundaryOriginFacts {
                    installation: None,
                    target_context: None,
                    module: &module,
                },
                installed_interrupts: &interrupts,
                helpers: &helpers,
                types: crate::test_support::fixture_types(),
                eliminate_invariants: true,
            },
            callable_projection,
            optimization_core::OptimizationSelections::default().identity(),
            crate::test_support::standalone_budget(),
        )
        .unwrap()
        .1
    };
    let borrowed_aos = run(true);
    let direct_slab = run(false);
    // Both paths must eliminate the invariant loop scalar parameter and produce
    // bit-identical legalized slabs and sealed execution plans.
    assert_eq!(borrowed_aos.plan().invariant_scalar_parameters.len(), 2);
    assert_eq!(direct_slab, borrowed_aos);
    assert_eq!(
        direct_slab
            .plan()
            .execution
            .as_ref()
            .map(|facts| facts.identity_bytes()),
        borrowed_aos
            .plan()
            .execution
            .as_ref()
            .map(|facts| facts.identity_bytes()),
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
        lower_fixture::<legalized_operations::function_ranges::SingleRange>(
            program,
            Cow::Owned(unit),
            target::NativeTarget::macos_arm64(),
        )
    };
    lower(&program).unwrap();
    program.functions[0].blocks[1].operations = vec![release(1), release(2), finish(3)];
    assert!(matches!(
        lower(&program),
        Err(LoweringError::UnsupportedControlFlow { machine: owner, .. }) if owner == machine()
    ));
}

#[test]
fn direct_pending_slab_matches_retained_across_structural_and_varying_block_counts() {
    use crate::test_support::*;
    use abstract_operations::{AbstractOperation, AbstractStructuralCaseSuccessor};
    use semantic_vocabulary::{MachineId, StructuralFieldId, WorkScheduleIdentity};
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
    let mut structural_fn = function_with_body(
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
    structural_fn.machine = MachineId::new(1).unwrap();

    // Second function has a different block count (1 block vs 3 blocks) so
    // `GraphScratch::reclaim_pending` exercises cross-function row-buffer reuse
    // without matching block lengths.
    let mut single_block_fn = function_with_body(
        Vec::new(),
        vec![entry(
            1,
            vec![AbstractOperation::ReturnUnit {
                psi_edge: edge(10),
                cleanup_actions: Vec::new(),
            }],
        )],
    );
    single_block_fn.machine = MachineId::new(2).unwrap();

    let mut program = plan(names, vec![storage, reference, origin], structural_fn);
    program.functions.push(single_block_fn);
    let unit = optimization_unit::reconstruct_psi_optimization_unit_seed(
        &program,
        WorkScheduleIdentity::new(1).unwrap(),
    )
    .unwrap();
    let (retained_target, retained_prepared) = lower_fixture::<
        legalized_operations::function_ranges::SingleRange,
    >(&program, Cow::Borrowed(&unit), HOST())
    .unwrap();
    let (direct_target, direct_prepared) = lower_fixture::<
        legalized_operations::function_ranges::SingleRange,
    >(&program, Cow::Owned(unit), HOST())
    .unwrap();
    assert_eq!(retained_target.functions.len(), 2);
    assert!(direct_target.functions.is_empty());
    assert_eq!(direct_prepared, retained_prepared);
    assert_eq!(
        direct_prepared
            .plan()
            .execution
            .as_ref()
            .map(|facts| facts.identity_bytes()),
        retained_prepared
            .plan()
            .execution
            .as_ref()
            .map(|facts| facts.identity_bytes()),
    );
}

#[test]
fn direct_pending_path_preserves_lowering_error_precedence_identically_to_retained() {
    use crate::test_support::*;
    use abstract_operations::{AbstractOperation, AbstractStructuralCaseSuccessor};
    use semantic_vocabulary::{MachineId, StructuralFieldId, WorkScheduleIdentity};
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
    let mut owned_param = parameter(origin.id);
    owned_param.access = StructuralAccess::Owned;
    let source = owned_param.place;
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
    // Function 1 lowers cleanly; function 2 double-releases the same reference,
    // failing in control_flow::lower_pending. Both retained and direct pending
    // paths must reject with the exact same `LoweringError::UnsupportedControlFlow`.
    let mut valid_fn = function_with_body(
        Vec::new(),
        vec![entry(
            1,
            vec![AbstractOperation::ReturnUnit {
                psi_edge: edge(10),
                cleanup_actions: Vec::new(),
            }],
        )],
    );
    valid_fn.machine = MachineId::new(1).unwrap();
    let mut invalid_fn = function_with_body(
        vec![owned_param],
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
            entry(2, vec![release(1), release(2), finish(3)]),
            entry(3, vec![finish(4)]),
        ],
    );
    invalid_fn.machine = MachineId::new(2).unwrap();
    let mut program = plan(names, vec![storage, reference, origin], valid_fn);
    program.functions.push(invalid_fn);
    let unit = optimization_unit::reconstruct_psi_optimization_unit_seed(
        &program,
        WorkScheduleIdentity::new(1).unwrap(),
    )
    .unwrap();

    let retained_err = lower_fixture::<legalized_operations::function_ranges::SingleRange>(
        &program,
        Cow::Borrowed(&unit),
        HOST(),
    )
    .unwrap_err();
    let direct_err = lower_fixture::<legalized_operations::function_ranges::SingleRange>(
        &program,
        Cow::Owned(unit),
        HOST(),
    )
    .unwrap_err();
    assert!(matches!(
        retained_err,
        LoweringError::UnsupportedControlFlow { machine: owner, .. }
            if owner == MachineId::new(2).unwrap()
    ));
    assert_eq!(format!("{direct_err:?}"), format!("{retained_err:?}"));
}
