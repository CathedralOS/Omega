//! Compile a retained Terminal Psi program to a native image, a test cohort, or
//! Psi interpreter runtime provisions.

// Mechanism (Notes Last Updated: 2026-12-18)
//
// All three entry points (`compile`, `compile_cohort`, `admit_runtime`) feed a
// retained `RetainedTerminalArtifact` + `NativeCompileRequest` into the same
// linear front stages inside `produce_inner`:
//   1. `inputs::prepare` (Native 01): validate entry settlement, private entry RAM,
//      installation assumptions, and completed scalar applications against the bound program.
//   2. `synchronization::admit` screens every body, including contained programs.
//      `image::components::{bind, emit}` binds and compiles independent component
//      suppliers (refused if the artifact is admitted only for contained execution).
//   3. `provider_realization::abstract_lowering::lower` + `admit_realization`
//      (Native 02): lower bound Psi to abstract operations and run provider/authority
//      admission for the selected `ExecutionEngine` (`Psi` or `Native`).
//
// From there the two engines diverge:
//   - `admit_runtime` (`ExecutionEngine::Psi`): stops immediately after admission,
//     compiles foreign adapters (or refuses them when contained), and returns
//     `AdmittedRuntimeProgram` without invoking native codegen.
//   - `compile` / `compile_cohort` (`ExecutionEngine::Native`): verifies host
//     producer authorization, then dispatches on the target operand model.
//     Stack machines structure control flow and place operands on the stack.
//     Register machines select instructions, allocate registers, and emit images.

// Scope Boundary
//
// We own target-side realization from an already-published Psi artifact to
// executable images or runtime provisions. We never parse source text or
// re-check source proof obligations — every obligation in the artifact was
// discharged by `source-to-psi` stage 06 before publication.

// Why producer authorization is checked after `ExecutionEngine::Psi` returns:
//
// Contained artifacts may execute on the reference Psi interpreter (without
// components or native foreign adapters) using only structural validation. Past
// runtime admission, every native stage trusts the artifact's carried proof
// judgments to omit runtime checks and emit machine code, so `produce_inner`
// requires `retained.authorization().authorized()` before entering Wasm or native
// emission.

#[cfg(feature = "graph-probes")]
mod frontier;
#[path = "image/image.rs"]
pub(crate) mod image;
#[path = "inputs/inputs.rs"]
pub(crate) mod inputs;
pub(crate) mod observations;
pub(crate) mod register;
pub(crate) mod request;
#[path = "runtime/runtime.rs"]
pub(crate) mod runtime;
mod stack;
mod synchronization;

use self::inputs::PreparedNativeCompilation;
use self::observations::{NativePipelineObservation, NativePipelineStage, NativePipelineUnit};
use self::request::NativeCompileRequest;
use artifacts::compile_timings::{BoundaryCounts, StageMeta};
use diagnostics::Diagnostic;
use native_artifact::FinishedNativeImage;
use provider_admission::ExecutionEngine;
use provider_realization::abstract_lowering::{
    AdmittedNativeRealization, RetainedNativeProviderInputs,
};
use published_object_verification::RetainedStageInputs;
use target_bound_program::PreparedNativeExecution;
use target_bound_proposal::{
    RetainedTerminalArtifact, TerminalNativeRealizationProposal,
    ValidatedNativeProgramEntrySettlement,
};

pub(crate) fn compile_cohort(
    retained: RetainedTerminalArtifact,
    request: NativeCompileRequest<'_>,
    cohort_entries: &[semantic_vocabulary::MachineId],
    clock: &observations::NativeTimings,
) -> Result<FinishedNativeImage, Vec<Diagnostic>> {
    let (authorization, proposal, shared_analyses) = retained.into_parts();
    let psi_ops = clock.is_enabled().then(|| {
        authorization
            .shared_artifact()
            .semantic_module()
            .operation_count()
    });
    let prepared = clock.measure_counted(
        StageMeta::new("Native 01 execution", "BoundProgram", "PreparedExecution"),
        || inputs::prepare(authorization, &proposal, request),
        |result| {
            let input = psi_ops.unwrap_or(0);
            match result {
                Ok(_) => BoundaryCounts::new(input, "psi_ops", input, "psi_ops"),
                Err(_) => BoundaryCounts::input(input, "psi_ops"),
            }
        },
    )?;
    match produce_inner(
        prepared,
        shared_analyses,
        None,
        ExecutionEngine::Native,
        Some(cohort_entries),
        clock,
    )? {
        Produced::Cohort(image) => Ok(image),
        Produced::Image(..) | Produced::Runtime(..) => Err(vec![Diagnostic::error(
            "cohort compilation returned single image or runtime",
        )]),
    }
}

pub(crate) fn compile(
    retained: RetainedTerminalArtifact,
    request: NativeCompileRequest<'_>,
    clock: &observations::NativeTimings,
) -> Result<(FinishedNativeImage, RetainedStageInputs), Vec<Diagnostic>> {
    use optimization_core::Optimization;
    let enabled = {
        let proposal = retained.native_realization_proposal();
        let selected = proposal.post_terminal_optimizations().selections();
        proposal.native_target().architecture == target::Architecture::X86_64
            && selected.as_slice().iter().any(|optimization| {
                matches!(
                    optimization,
                    Optimization::AdvancedSpillRecovery
                        | Optimization::RematerializationAlternatives
                        | Optimization::SimultaneousObstructionCoverage
                )
            })
    };
    let probe = |timings: &observations::NativeTimings| {
        let mut receipts = Vec::new();
        let trial = NativeCompileRequest {
            policy_source: request.policy_source,
            suppliers: request.suppliers,
            private_entry_ram: request.private_entry_ram,
            installation_assumptions: request.installation_assumptions,
            isolated_execution_grant: request.isolated_execution_grant,
            terminal_authority_policy: request.terminal_authority_policy.clone(),
            accepted_package_terminal_authority_permission_policy: request
                .accepted_package_terminal_authority_permission_policy
                .clone(),
            terminal_authority_permission_policy: request
                .terminal_authority_permission_policy
                .clone(),
            image_request: request.image_request.clone(),
            retain_native_stage_inputs: false,
            scalar_receipts: &mut receipts,
        };
        let image = compile_once(
            retained.authorization().clone(),
            retained.native_realization_proposal(),
            retained.take_shared_analyses(),
            Some(&retained),
            trial,
            timings,
        );
        (image, receipts)
    };
    #[cfg(feature = "graph-probes")]
    if let Some(keys) = std::env::var_os("OMEGA_GRAPH_FRONTIER") {
        if enabled
            || std::env::var_os("OMEGA_GRAPH_PROBES").is_some()
            || std::env::var_os("OMEGA_DAG_TRIAL").is_some()
        {
            return Err(vec![Diagnostic::error(
                "graph frontier requires an isolated comparison",
            )]);
        }
        let (scope, winner) = frontier::compare(&keys.to_string_lossy(), || {
            frontier::measured(&Default::default(), |trial| probe(trial).0)
        })?;
        if let Some(scope) = &scope {
            scope.publish();
        }
        let (result, occupied) = frontier::measured(clock, |trial| {
            compile_once(
                retained.authorization().clone(),
                retained.native_realization_proposal(),
                retained.take_shared_analyses(),
                Some(&retained),
                request,
                trial,
            )
        })?;
        winner.verify(scope.as_ref(), &result.0, occupied)?;
        return Ok(result);
    }
    #[cfg(feature = "graph-probes")]
    if let Some(modes) = std::env::var_os("OMEGA_GRAPH_PROBES") {
        use native_artifact::RequestedNativeArtifact;
        if enabled {
            return Err(vec![Diagnostic::error(
                "graph probes cannot share the spill comparison",
            )]);
        }
        for mode in modes.to_string_lossy().split_whitespace() {
            let _scope = selected_rewrites::begin_graph_trial(mode).ok_or_else(|| {
                vec![Diagnostic::error(
                    "invalid graph trial or unavailable worker pool",
                )]
            })?;
            eprintln!("probe begin {mode}");
            let (image, _) = probe(&Default::default()).0?;
            let bytes = match image.parts().0 {
                RequestedNativeArtifact::Direct(artifact) => &artifact.image().output().bytes[..],
                RequestedNativeArtifact::DynamicElf(artifact) => {
                    &artifact.image().output().bytes[..]
                }
                RequestedNativeArtifact::Wasm(artifact) => artifact.wasm_bytes(),
                RequestedNativeArtifact::Alpha(artifact) => artifact.bytes(),
                RequestedNativeArtifact::Riscv64(artifact) => artifact.bytes(),
            };
            eprintln!(
                "probe end {mode} {} {}",
                bytes.len(),
                wire::crypto::blake3::hash(bytes)
            );
        }
    }
    if enabled {
        let state = std::sync::Arc::new(optimization_core::emission::Comparison::default());
        if let Some(guard) = worker_budget::begin_experiment(state.clone()) {
            // A trial omits audit inputs and starts with private receipts. Only
            // an equivalent request may publish the completed image directly.
            let reusable = !request.retain_native_stage_inputs
                && request.scalar_receipts.is_empty()
                && !allocation::requires_publication_capture();
            let stages = if reusable {
                clock.child()
            } else {
                Default::default()
            };
            let candidate_time = clock.child();
            let ((candidate, receipts), events) = candidate_time.measure_counted(
                StageMeta::new("Native spill candidate", "BoundProgram", "TrialImage"),
                || {
                    if reusable {
                        guard.capture_events(|| probe(&stages))
                    } else {
                        (probe(&stages), Default::default())
                    }
                },
                |((image, _), _)| {
                    BoundaryCounts::new(1, "attempts", u64::from(image.is_ok()), "images")
                },
            );
            let mut compared = false;
            if let Ok(image) = candidate {
                let mut unchanged = true;
                if state.baseline() {
                    let ordinary = clock.measure_counted(
                        StageMeta::new("Native spill ordinary", "BoundProgram", "TrialImage"),
                        || probe(&Default::default()).0.is_ok(),
                        |success| BoundaryCounts::new(1, "attempts", u64::from(*success), "images"),
                    );
                    if ordinary {
                        let results = state.finish();
                        compared = true;
                        guard.publish();
                        for (id, candidate_cost, ordinary_cost) in results {
                            let prefer_ordinary = ordinary_cost.score() <= candidate_cost.score();
                            unchanged &= !prefer_ordinary;
                            worker_budget::record_event(
                                id,
                                format_args!(
                                    "emitted candidate=instructions:{},loads:{},stores:{},critical:{} ordinary=instructions:{},loads:{},stores:{},critical:{} prefer_ordinary={prefer_ordinary}",
                                    candidate_cost.instructions,
                                    candidate_cost.loads,
                                    candidate_cost.stores,
                                    candidate_cost.critical,
                                    ordinary_cost.instructions,
                                    ordinary_cost.loads,
                                    ordinary_cost.stores,
                                    ordinary_cost.critical,
                                ),
                            );
                        }
                    } else {
                        // A failed trial cannot authorize a recovery override.
                        unchanged = false;
                    }
                }
                if reusable && unchanged {
                    guard.publish_events(events);
                    request.scalar_receipts.extend(receipts);
                    clock.include(stages);
                    return Ok(image);
                }
                drop(image);
            }
            clock.include(candidate_time);
            // Only a completed comparison can guide a fresh publication.
            if compared {
                let (authorization, proposal, shared_analyses) = retained.into_parts();
                return compile_once(
                    authorization,
                    &proposal,
                    shared_analyses,
                    None,
                    request,
                    clock,
                );
            }
        }
    }
    let (authorization, proposal, shared_analyses) = retained.into_parts();
    compile_once(
        authorization,
        &proposal,
        shared_analyses,
        None,
        request,
        clock,
    )
}

fn compile_once(
    authorization: psi_authorization::AdmittedTerminalArtifact,
    proposal: &TerminalNativeRealizationProposal,
    shared_analyses: Option<terminal_semantics::module_analyses::ReusableModuleAnalyses>,
    return_shared_to: Option<&RetainedTerminalArtifact>,
    request: NativeCompileRequest<'_>,
    clock: &observations::NativeTimings,
) -> Result<(FinishedNativeImage, RetainedStageInputs), Vec<Diagnostic>> {
    let psi_ops = clock.is_enabled().then(|| {
        authorization
            .shared_artifact()
            .semantic_module()
            .operation_count()
    });
    let prepared = clock.measure_counted(
        StageMeta::new("Native 01 execution", "BoundProgram", "PreparedExecution"),
        || inputs::prepare(authorization, proposal, request),
        |result| {
            let input = psi_ops.unwrap_or(0);
            match result {
                Ok(_) => BoundaryCounts::new(input, "psi_ops", input, "psi_ops"),
                Err(_) => BoundaryCounts::input(input, "psi_ops"),
            }
        },
    )?;
    match produce_inner(
        prepared,
        shared_analyses,
        return_shared_to,
        ExecutionEngine::Native,
        None,
        clock,
    )? {
        Produced::Image(image, retained_inputs) => Ok((image, retained_inputs)),
        Produced::Runtime(..) | Produced::Cohort(..) => {
            unreachable!("image production returned runtime or cohort")
        }
    }
}

pub(crate) fn admit_runtime(
    retained: RetainedTerminalArtifact,
    request: NativeCompileRequest<'_>,
) -> Result<native_artifact::AdmittedRuntimeProgram, Vec<Diagnostic>> {
    let prepared = inputs::prepare(
        retained.authorization().clone(),
        retained.native_realization_proposal(),
        request,
    )?;
    let shared_analyses = retained.take_shared_analyses();
    match produce_inner(
        prepared,
        shared_analyses,
        Some(&retained),
        ExecutionEngine::Psi,
        None,
        &Default::default(),
    )? {
        Produced::Runtime(plan, components) => native_artifact::AdmittedRuntimeProgram::finish(
            retained, plan, components,
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::RuntimeProvisionFailed),
            ]
        }),
        Produced::Image(..) | Produced::Cohort(..) => {
            unreachable!("runtime admission emitted an image")
        }
    }
}

enum Produced {
    Image(FinishedNativeImage, RetainedStageInputs),
    Cohort(FinishedNativeImage),
    Runtime(
        runtime::NativeRuntimePlan<published_object::ForeignAdapterObject>,
        Vec<std::sync::Arc<native_artifact::NativeComponentProduct>>,
    ),
}

type Cohort<'a> = &'a [semantic_vocabulary::MachineId];

fn produce_inner(
    prepared: PreparedNativeCompilation<'_>,
    shared_analyses: Option<terminal_semantics::module_analyses::ReusableModuleAnalyses>,
    return_shared_to: Option<&RetainedTerminalArtifact>,
    engine: ExecutionEngine,
    cohort: Option<Cohort<'_>>,
    clock: &observations::NativeTimings,
) -> Result<Produced, Vec<Diagnostic>> {
    let PreparedNativeCompilation {
        authorization,
        proposal,
        request,
        execution,
        private_entry_ram,
        scalars,
    } = prepared;
    let artifact = authorization.shared_artifact();
    let optimizations = proposal.post_terminal_optimizations().selections();
    // Screen the same retained input for images, cohorts and Psi runtime
    // provisions. Do this before binding or emitting any supplier.
    synchronization::admit_artifact(artifact, execution.scope().reach().machines(), engine)?;
    let exports = image::components::bind(
        proposal,
        artifact.semantic_module(),
        &execution,
        request.suppliers,
    )?;
    // A contained program runs only on the interpreter, which takes no
    // components, and component emission compiles native code.
    let contained = authorization.is_contained();
    if engine == ExecutionEngine::Native && !contained {
        request
            .policy_source
            .admit_native_emission(artifact, execution.scope().reach().machines())?;
    }
    if contained_forbids_components(contained, exports.len(), request.suppliers.len()) {
        return Err(vec![
            Diagnostic::error(
                "a program admitted for contained interpretation cannot call components",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ContainedEmissionForbidden),
        ]);
    }
    let mut components = image::components::Emission {
        clock,
        suppliers: request.suppliers,
        authority: &request.terminal_authority_policy,
        isolated_execution_grant: request.isolated_execution_grant,
        permissions: &request.terminal_authority_permission_policy,
        scalar_receipts: request.scalar_receipts,
        retain_stage_inputs: request.retain_native_stage_inputs,
        products: Vec::new(),
        exclusion_receipts: Vec::new(),
        originals: Vec::new(),
        slot_index: Vec::new(),
    };
    let calls = image::components::emit(&mut components, proposal, &exports)?;
    let mut observation =
        NativePipelineObservation::new(proposal.target_profile(), NativePipelineUnit::Application);
    observation.timings = clock.clone();
    observation.enter(NativePipelineStage::TargetBoundProgramToAbstract);
    let psi_ops = clock
        .is_enabled()
        .then(|| artifact.semantic_module().operation_count());
    let (input, prepared) = clock.measure_counted(
        StageMeta::new("Native 02 lowering", "BoundProgram", "AbstractOperations"),
        || {
            provider_realization::abstract_lowering::lower(
                provider_realization::abstract_lowering::NativeRootLowering {
                    workers: crate::driver::register::RegisterWorkers,
                    proposal,
                    inputs: RetainedNativeProviderInputs {
                        execution: &execution,
                        optimization_selections: optimizations,
                        accepted_package_permissions: &request
                            .accepted_package_terminal_authority_permission_policy,
                    },
                    private_entry_ram: &private_entry_ram,
                    scalars: scalars.as_ref().map(|completed| {
                        provider_realization::abstract_lowering::NativeScalarApplications {
                            completed,
                        }
                    }),
                },
            )
        },
        |result| {
            let input = psi_ops.unwrap_or(0);
            match result {
                Ok((verified, _)) => BoundaryCounts::new(
                    input,
                    "psi_ops",
                    verified.optimization_input().plan().operation_count(),
                    "abstract_ops",
                ),
                Err(_) => BoundaryCounts::input(input, "psi_ops"),
            }
        },
    )?;
    let mut native_settlements = prepared.program_settlements();
    let verified_component_exclusions: Vec<_> = if calls.is_empty() {
        Vec::new()
    } else {
        native_settlements.reserve(calls.len());
        native_settlements.extend(
            calls
                .iter()
                .map(image::components::ComponentCall::settlement),
        );
        calls
            .iter()
            .map(image::components::ComponentCall::verified_exclusion)
            .collect()
    };
    let mut admission = prepared.admission_request(
        &native_settlements,
        &request.terminal_authority_policy,
        &request.terminal_authority_permission_policy,
        request.isolated_execution_grant,
        request.installation_assumptions,
    );
    admission.verified_component_exclusions = &verified_component_exclusions;
    admission.providers.engine = engine;
    let abstract_ops = clock
        .is_enabled()
        .then(|| input.optimization_input().abstract_operation_count());
    let realization = clock.measure_counted(
        StageMeta::new(
            "Native 02 admission",
            "AbstractOperations",
            "AdmittedRealization",
        ),
        || {
            admit_realization(
                shared_analyses,
                return_shared_to,
                artifact,
                input,
                proposal,
                &execution,
                &admission,
            )
        },
        |result| {
            let input = abstract_ops.unwrap_or(0);
            match result {
                Ok(realization) => BoundaryCounts::new(
                    input,
                    "abstract_ops",
                    realization
                        .admitted
                        .input
                        .optimization_input()
                        .abstract_operation_count(),
                    "abstract_ops",
                ),
                Err(_) => BoundaryCounts::input(input, "abstract_ops"),
            }
        },
    )?;
    if engine == ExecutionEngine::Psi {
        let provisions = realization.runtime_provisions.ok_or_else(|| {
            vec![
                Diagnostic::error("runtime admission requires a checked program entry")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::EntryRootMissing),
            ]
        })?;
        // Foreign adapters are native code; a contained program gets none.
        let provisions = if contained {
            provisions.map_adapters(|_| {
                Err("a program admitted for contained interpretation gets no native foreign adapter"
                    .to_owned())
            })
        } else {
            provisions.map_adapters(runtime::foreign_adapters::compile)
        };
        observation.complete();
        return Ok(Produced::Runtime(provisions, components.products));
    }
    // Past runtime admission every stage reuses the artifact's checked
    // judgments to optimize and emit native code, so it needs producer trust.
    authorization.authorized().map_err(|reason| {
        vec![
            Diagnostic::error(reason.to_string())
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProducerAuthorizationRequired),
        ]
    })?;
    let target = admission.providers.target();
    match target.machine_model() {
        target::MachineModel::Stack => {
            if cohort.is_some() {
                return Err(vec![Diagnostic::error(
                    "native cohort compilation does not support Wasm targets",
                )]);
            }
            let product = stack::produce(
                artifact,
                proposal,
                target,
                realization,
                admission.providers.selected_provider_plans,
                &request.image_request,
            )?;
            observation.complete();
            Ok(product)
        }
        target::MachineModel::Register => {
            let planned = {
                let planning = image::plan_callables::NativeProgramPlanningRequest {
                    clock,
                    proposal,
                    execution: &execution,
                    scalar_applications: scalars.as_ref(),
                    admission: &admission,
                    optimization_selections: optimizations,
                    budget: request::native_optimization_budget(),
                    retain_native_stage_inputs: request.retain_native_stage_inputs,
                };
                register::plan(
                    artifact,
                    realization,
                    &planning,
                    request.image_request,
                    components,
                    observation,
                    cohort,
                )?
            };
            match planned {
                register::PlannedRegisterProduction::Complete(result) => Ok(result),
                register::PlannedRegisterProduction::EmitHosted {
                    planned,
                    mut archive,
                    elf_interpreter,
                    object_count,
                    component_originals,
                    observation,
                } => {
                    // Release every holder of the unpacked `TerminalModule` before
                    // compacting `archive` to Format 330 wire so Native 04..09 never
                    // coexist with the ~437 MiB unpacked Psi module in RAM.
                    let _ = admission;
                    drop(verified_component_exclusions);
                    drop(native_settlements);
                    drop(prepared);
                    drop(scalars);
                    drop(execution);
                    drop(calls);
                    drop(exports);
                    drop(authorization);
                    archive.compact_psi_artifact()?;
                    register::finish_hosted(
                        planned,
                        archive,
                        elf_interpreter,
                        object_count,
                        component_originals,
                        observation,
                        cohort,
                        clock,
                    )
                }
            }
        }
    }
}

pub(crate) struct AdmittedRealization<'request> {
    pub(crate) admitted: AdmittedNativeRealization<'request>,
    pub(crate) entry_settlement: Option<ValidatedNativeProgramEntrySettlement>, // `None` for shared libraries.
    pub(crate) runtime_provisions:
        Option<runtime::NativeRuntimePlan<runtime::NativeForeignAdapterRequest>>, // Present only for checked program entries.
}

fn admit_realization<'execution>(
    shared_analyses: Option<terminal_semantics::module_analyses::ReusableModuleAnalyses>,
    return_shared_to: Option<&RetainedTerminalArtifact>,
    artifact: &std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    input: provider_realization::abstract_lowering::VerifiedNativeArtifactInput,
    proposal: &TerminalNativeRealizationProposal,
    execution: &PreparedNativeExecution,
    admission: &provider_realization::abstract_lowering::NativeAdmissionRequest<'_, 'execution>,
) -> Result<AdmittedRealization<'execution>, Vec<Diagnostic>> {
    let rebound_analyses = shared_analyses.and_then(|carried| {
        terminal_semantics::ModuleAnalyses::from_reusable(artifact.semantic_module(), carried, &[])
            .ok()
    });
    let admitted = provider_realization::abstract_lowering::lower(
        provider_realization::abstract_lowering::NativeRealizationAdmissionWithAnalyses {
            workers: register::RegisterWorkers,
            input,
            artifact,
            request: admission,
            shared_analyses: rebound_analyses.as_ref(),
        },
    )?;
    if let Some(analyses) = rebound_analyses
        && let Some(owner) = return_shared_to
    {
        owner.store_shared_analyses(analyses.into_reusable());
    }
    let AdmittedNativeRealization {
        input, providers, ..
    } = &admitted;
    if matches!(
        proposal.scope_source().root(),
        target_bound_program::NativeRoot::SharedLibrary { .. }
    ) {
        return Ok(AdmittedRealization {
            admitted,
            entry_settlement: None,
            runtime_provisions: None,
        });
    }
    let entry = proposal
        .program_entry()
        .ok_or_else(|| {
            vec![
                Diagnostic::error("executable admission requires a ProgramEntry root")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::EntryRootMissing),
            ]
        })?
        .as_settlement();
    let entry_settlement = provider_realization::abstract_lowering::lower(
        provider_realization::abstract_lowering::ExecutableEntryAdmission {
            input,
            artifact,
            program_entry: entry,
            native_target: admission.providers.target(),
        },
    )?;
    let runtime_provisions = entry
        .checked_entry
        .map(|_| {
            runtime::plan_root_provisions(
                entry,
                input.optimization_input().runtime_input(),
                providers
                    .installation
                    .as_ref()
                    .map(|installation| installation.terminal_selection()),
                providers
                    .settlements
                    .iter()
                    .filter_map(runtime::TerminalRuntimeHostProvision::from_settlement)
                    .collect(),
                execution,
                runtime::NativeBindingRuntimeInputs {
                    bindings: admission.providers.native_bindings,
                    calling: admission.providers.installed_calling,
                },
            )
        })
        .transpose()
        .map_err(|message| {
            vec![
                Diagnostic::error(message)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::RuntimeProvisionFailed),
            ]
        })?
        .map(|plan| {
            plan.with_private_entry_ram(input.private_entry_ram().to_vec())
                .with_target_provider_proposals(proposal.target_provider_proposals().to_vec())
        });
    Ok(AdmittedRealization {
        admitted,
        entry_settlement,
        runtime_provisions,
    })
}

fn contained_forbids_components(
    is_contained: bool,
    export_count: usize,
    supplier_count: usize,
) -> bool {
    is_contained && (export_count > 0 || supplier_count > 0)
}

#[cfg(test)]
mod tests {
    use super::contained_forbids_components;

    #[test]
    fn contained_mode_forbids_any_component_export_or_supplier() {
        assert!(!contained_forbids_components(false, 2, 3));
        assert!(!contained_forbids_components(true, 0, 0));
        assert!(contained_forbids_components(true, 1, 0));
        assert!(contained_forbids_components(true, 0, 1));
    }
}
