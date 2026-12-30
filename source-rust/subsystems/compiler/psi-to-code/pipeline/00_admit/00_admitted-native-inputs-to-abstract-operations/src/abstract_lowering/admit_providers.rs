// Support module in `abstract_lowering` that prepares retained provider bindings and admits native providers, behavior exclusions, and interrupt/callback custody against the authorized Terminal artifact.

//! Check provider admission against the selected abstract program and its authorized Psi.
use crate::abstract_lowering::{ArtifactLoweringError, VerifiedNativeArtifactInput};
use boundary_applications::TerminalBoundaryApplicationCoverage;
use diagnostics::Diagnostic;
use provider_admission::{
    AdmittedNativeProviders, NativeProviderSettlement, PreparedSourceEvaluatedBindings,
    ProviderAdmissionRequest, TerminalAuthorityPermissionPolicy, TerminalAuthorityPolicy,
    admit_native_providers_with_workers, prepare_source_evaluated_bindings, realization_error,
};
use semantic_vocabulary::BoundaryMachineId;
use target_bound_program::PreparedNativeExecution;
use target_bound_proposal::TerminalNativeRealizationProposal;
use terminal_codec::CanonicalTerminalArtifact;

struct AdmissionSchedule<Workers>(std::marker::PhantomData<Workers>);
impl<Workers: optimization_core::function_ranges::FunctionRanges>
    provider_admission::AdmissionWorkers for AdmissionSchedule<Workers>
{
    fn map_ranges<ResultRow: Send>(
        count: usize,
        run: impl Fn(std::ops::Range<usize>) -> ResultRow + Sync + Send,
    ) -> Vec<ResultRow> {
        optimization_core::function_ranges::map_ranges::<Workers, _>(count, run)
    }
}

pub struct RetainedNativeProviderInputs<'input> {
    pub execution: &'input PreparedNativeExecution, // Selected execution scope whose demands and provider plans we bind.
    pub optimization_selections:
        &'input optimization_selections::PostTerminalOptimizationSelections, // Must match the proposal's exact post-Terminal selections.
    pub accepted_package_permissions: &'input TerminalAuthorityPermissionPolicy, // Caller-accepted package authority policy checked against the proposal.
}

pub struct PreparedRetainedNativeProviders<'input> {
    execution: &'input PreparedNativeExecution, // Selected execution retained to supply demands and provider selections.
    proposal: &'input TerminalNativeRealizationProposal, // Validated native proposal owning target profile, exclusions, and occurrences.
    bindings: PreparedSourceEvaluatedBindings<'input>, // Source-evaluated provider settlements prepared for `execution`'s demands.
    callbacks: &'input [crate::abstract_lowering::NativeCallbackArgumentProposal], // Private registrar materializations required for callback placement.
}

impl PreparedRetainedNativeProviders<'_> {
    pub fn program_settlements(&self) -> Vec<NativeProviderSettlement<'_>> {
        self.bindings.settlements()
    }

    pub fn admission_request<'request>(
        &'request self,
        settlements: &'request [NativeProviderSettlement<'request>],
        terminal_authority_policy: &'request TerminalAuthorityPolicy,
        receiving_permissions: &'request Option<TerminalAuthorityPermissionPolicy>,
        isolated_execution_grant: Option<&'request provider_admission::IsolatedExecutionGrant>,
        installation_assumptions: &'request [installation_conditions::InstallationEnvironmentAssumption],
    ) -> crate::abstract_lowering::NativeAdmissionRequest<'request, 'request> {
        let proposal = self.proposal;
        crate::abstract_lowering::NativeAdmissionRequest {
            private_entry_ram: &[],
            entry: terminal_psi::TargetMachineCallable::Machine(
                proposal.scope_source().root().semantic_entry(),
            ),
            boundary_application_coverage: Some(self.execution.boundary_application_coverage()),
            behavior_exclusions: proposal.behavior_exclusions(),
            verified_component_exclusions: &[],
            isolated_execution_grant,
            providers: ProviderAdmissionRequest {
                engine: provider_admission::ExecutionEngine::Native,
                profile: proposal.target_profile(),
                bootstrap_entry: proposal.scope_source().root().semantic_entry(),
                program_provider_context: None,
                installation_assumptions,
                selected_provider_plans: self.execution.selection(),
                checked_adapters: self.execution.local_adapters(),
                external_binding_rows: self.execution.external_bindings(),
                settlements,
                compiler_builtins: self.execution.compiler_builtins(),
                native_bindings: &proposal.providers().native_bindings,
                native_callbacks: self.callbacks,
                installed_interrupts: &proposal.occurrences().installed_interrupts,
                installed_calling: &proposal.boundary_applications().calling,
                callback_occurrences: &proposal.occurrences().callbacks,
                terminal_authority_policy,
                terminal_authority_permission_policy: receiving_permissions,
                x86_scalar_fma_provider: proposal.providers().x86_scalar_fma,
            },
        }
    }
}

/// Lower a native compilation root and prepare the providers from that same selected execution.
pub fn lower_native_root<'input, Workers: optimization_core::function_ranges::FunctionRanges>(
    proposal: &'input TerminalNativeRealizationProposal,
    inputs: RetainedNativeProviderInputs<'input>,
    private_entry_ram: &[psi_entry_memory::CheckedPrivateEntryRamRecipe],
    scalars: Option<crate::abstract_lowering::NativeScalarApplications<'_>>,
) -> Result<
    (
        VerifiedNativeArtifactInput,
        PreparedRetainedNativeProviders<'input>,
    ),
    Vec<Diagnostic>,
> {
    let root = crate::abstract_lowering::selected_execution::lower_native_execution::<Workers>(
        proposal,
        inputs.execution,
        private_entry_ram,
        scalars,
    )?;
    let providers = prepare_native_providers(proposal, inputs)?;
    Ok((root, providers))
}

pub fn prepare_native_providers<'input>(
    proposal: &'input TerminalNativeRealizationProposal,
    inputs: RetainedNativeProviderInputs<'input>,
) -> Result<PreparedRetainedNativeProviders<'input>, Vec<Diagnostic>> {
    if proposal.post_terminal_optimizations().selections() != inputs.optimization_selections {
        return Err(diagnostics::error_in_context(
            "Terminal native proposal",
            "receiving lowerer selections differ from the exact post-Terminal build proposal",
        ));
    }
    provider_admission::terminal_authority_permissions::validate_retained_package_terminal_authority_permissions(
        proposal.package_terminal_authority_permissions(),
        proposal.package_terminal_authority_permission_identities(),
        inputs.accepted_package_permissions,
    )?;
    let callbacks = proposal
        .occurrences()
        .callback_arguments
        .as_deref()
        .ok_or_else(|| {
            diagnostics::error_in_context(
                "Terminal callback custody",
                "callback placement has no private registrar materialization",
            )
        })?;
    let bindings = prepare_source_evaluated_bindings(
        inputs.execution.selection(),
        inputs.execution.demands(),
    )?;

    Ok(PreparedRetainedNativeProviders {
        execution: inputs.execution,
        proposal,
        bindings,
        callbacks,
    })
}

#[derive(Clone, Copy)]
pub struct NativeAdmissionRequest<'request, 'execution> {
    pub entry: terminal_psi::TargetMachineCallable, // Target entry callable being admitted.
    pub private_entry_ram: &'request [psi_entry_memory::CheckedPrivateEntryRamRecipe], // Entry RAM recipes carried alongside the lowered root.
    pub providers: ProviderAdmissionRequest<'request, 'execution>, // Unscoped provider inputs narrowed to executed boundaries and call sites before admission.
    pub boundary_application_coverage: Option<&'request TerminalBoundaryApplicationCoverage>, // Optional coverage record preserved verbatim on the admitted realization.
    pub behavior_exclusions: &'request native_behavior_exclusions::BehaviorExclusions, // Exclusions verified against the artifact and provider closure review.
    pub verified_component_exclusions:
        &'request [native_behavior_exclusions::VerifiedComponentBoundaryExclusion<'request>], // Component-level exclusions already verified upstream.
    pub isolated_execution_grant: Option<&'request provider_admission::IsolatedExecutionGrant>, // Optional isolation grant checked after provider admission succeeds.
}

pub struct AdmittedNativeRealization<'execution> {
    pub input: VerifiedNativeArtifactInput, // Lowered input now retaining its admitted native callbacks and installed interrupts.
    pub providers: AdmittedNativeProviders<'execution>, // Admitted provider table for downstream native lowering.
    pub boundary_application_coverage: Option<TerminalBoundaryApplicationCoverage>, // Cloned coverage record from the admission request, if supplied.
    pub behavior_exclusion_receipt: native_behavior_exclusions::BehaviorExclusionReceipt, // Proof receipt that requested behavior exclusions hold.
}

pub fn admit_prepared_native_realization<'execution>(
    input: VerifiedNativeArtifactInput,
    artifact: &CanonicalTerminalArtifact,
    request: &NativeAdmissionRequest<'_, 'execution>,
) -> Result<AdmittedNativeRealization<'execution>, Vec<Diagnostic>> {
    admit_prepared_native_realization_with_analyses::<optimization_core::function_ranges::SingleRange>(
        input, artifact, request, None,
    )
}

pub fn admit_prepared_native_realization_with_analyses<
    'execution,
    Workers: optimization_core::function_ranges::FunctionRanges,
>(
    input: VerifiedNativeArtifactInput,
    artifact: &CanonicalTerminalArtifact,
    request: &NativeAdmissionRequest<'_, 'execution>,
    shared_analyses: Option<&terminal_semantics::ModuleAnalyses<'_>>,
) -> Result<AdmittedNativeRealization<'execution>, Vec<Diagnostic>> {
    input
        .context()
        .authorization()
        .require_artifact(artifact)
        .map_err(|error| {
            vec![
                Diagnostic::error(error.to_string())
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]
        })?;
    let settlements = if request.providers.settlements.is_empty() {
        Vec::new()
    } else {
        let mut executed_boundaries: Vec<BoundaryMachineId> = input
            .plan()
            .boundary_machines
            .iter()
            .map(|boundary| boundary.id)
            .collect();
        if executed_boundaries.len() > 1 && !executed_boundaries.is_sorted() {
            executed_boundaries.sort_unstable();
        }
        let module = input.context().module();
        let mut targets: Vec<_> = module
            .interfaces
            .boundary_machines
            .iter()
            .filter_map(|boundary| {
                let requirement = module
                    .identities
                    .text(boundary.identity)
                    .unwrap_or_default();
                let target = request
                    .providers
                    .selected_provider_plans
                    .selected_requirement_target(requirement)?;
                Some((
                    target,
                    executed_boundaries.binary_search(&boundary.id).is_ok(),
                ))
            })
            .collect();
        targets.sort_unstable();
        request
            .providers
            .settlements
            .iter()
            .copied()
            .filter(|settlement| {
                let execution = &settlement.provider_execution;
                retain_settlement(
                    &targets,
                    execution.requirement_identity(),
                    execution.provider_plan_report_identity(),
                )
            })
            .collect::<Vec<_>>()
    };
    let (native_callbacks, installed_interrupts) = if request.providers.native_callbacks.is_empty()
        && request.providers.installed_interrupts.is_empty()
    {
        (Vec::new(), Vec::new())
    } else {
        // Restrict inspection to the requested registrars. A missing or malformed
        // site must reach provider admission for diagnosis. Only a known Psi
        // boundary call absent from the lowered plan is out of scope.
        let mut registrars: Vec<_> = request
            .providers
            .native_callbacks
            .iter()
            .map(|callback| callback.registrar_machine)
            .chain(
                request
                    .providers
                    .installed_interrupts
                    .iter()
                    .map(|entry| entry.machine),
            )
            .collect();
        registrars.sort_unstable();
        registrars.dedup();
        let functions = &input.plan().functions;
        let mut executed = Vec::new();
        for machine in registrars {
            // Lowering preserves the canonical machine order even under selection.
            if let Ok(position) =
                functions.binary_search_by_key(&machine, |function| function.machine)
            {
                for operation in functions[position].operations() {
                    if let abstract_operations::AbstractOperation::BoundaryCall {
                        psi_operation,
                        ..
                    } = operation
                    {
                        executed.push((machine, *psi_operation));
                    }
                }
            }
        }
        executed.sort_unstable();
        let in_scope = |machine, operation| {
            executed.binary_search(&(machine, operation)).is_ok()
                || !input
                    .context()
                    .module()
                    .machine(machine)
                    .and_then(|owner| owner.operation(operation))
                    .is_some_and(|site| {
                        matches!(site.kind, terminal_psi::OperationKind::BoundaryCall { .. })
                    })
        };
        let native_callbacks = request
            .providers
            .native_callbacks
            .iter()
            .filter(|callback| in_scope(callback.registrar_machine, callback.terminal_operation))
            .cloned()
            .collect::<Vec<_>>();
        let mut callback_occurrences = vec![None; request.providers.callback_occurrences.len()];
        for occurrence in request.providers.callback_occurrences {
            let Some(slot) = callback_occurrences.get_mut(occurrence.placement_index()) else {
                return Err(realization_error(
                    "installed interrupt callback scope",
                    "callback placement falls outside the original complete roster",
                ));
            };
            if slot.replace(occurrence).is_some() {
                return Err(realization_error(
                    "installed interrupt callback scope",
                    "original callback placement identity is duplicated",
                ));
            }
        }
        // Also retain interrupts whose callback thunk occurrence targets this
        // plan's entry directly, since the thunk itself may be lowered as an
        // independent entry without its registrar's `BoundaryCall` in the plan.
        let installed_interrupts = request
            .providers
            .installed_interrupts
            .iter()
            .filter(|entry| {
                in_scope(entry.machine, entry.operation)
                    || callback_occurrences
                        .get(entry.placement_index)
                        .copied()
                        .flatten()
                        .is_some_and(|occurrence| {
                            occurrence.callback_thunk_artifact().entry() == input.plan().entry
                                && occurrence.terminal_operation() == entry.operation
                                && occurrence.application_index()
                                    == entry.placement.application_index
                                && occurrence.callback_thunk_identity() == entry.callback_function
                        })
            })
            .cloned()
            .collect::<Vec<_>>();
        (native_callbacks, installed_interrupts)
    };
    let scoped_providers = ProviderAdmissionRequest {
        engine: request.providers.engine,
        profile: request.providers.profile,
        bootstrap_entry: request.providers.bootstrap_entry,
        program_provider_context: request.providers.program_provider_context,
        installation_assumptions: request.providers.installation_assumptions,
        selected_provider_plans: request.providers.selected_provider_plans,
        checked_adapters: request.providers.checked_adapters,
        external_binding_rows: request.providers.external_binding_rows,
        settlements: &settlements,
        compiler_builtins: request.providers.compiler_builtins,
        native_bindings: request.providers.native_bindings,
        native_callbacks: &native_callbacks,
        installed_interrupts: &installed_interrupts,
        installed_calling: request.providers.installed_calling,
        callback_occurrences: request.providers.callback_occurrences,
        terminal_authority_policy: request.providers.terminal_authority_policy,
        terminal_authority_permission_policy: request
            .providers
            .terminal_authority_permission_policy,
        x86_scalar_fma_provider: request.providers.x86_scalar_fma_provider,
    };
    let mut providers = admit_native_providers_with_workers::<AdmissionSchedule<Workers>>(
        &input.admission_source(),
        artifact,
        &scoped_providers,
        shared_analyses,
    )?;
    let behavior_exclusion_receipt = native_behavior_exclusions::with_exclusion_workers(
        |left, right| {
            Workers::join(left, right);
        },
        || {
            input.optimization_input().verify_behavior_exclusions(
                artifact,
                request.behavior_exclusions,
                scoped_providers.selected_provider_plans,
                providers.terminal_authority_closure_review(),
                scoped_providers.profile,
                request.verified_component_exclusions,
            )
        },
    )?;
    if let Some(grant) = request.isolated_execution_grant {
        providers.check_isolated_execution_grant(grant)?;
    }
    let mut input = input;
    if matches!(
        request.providers.target().architecture,
        target::Architecture::Wasm32 | target::Architecture::Wasm64
    ) {
        input.bind_stack_abi(&providers).map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]
        })?;
    }
    input
        .bind_boundary_calls::<Workers>(
            request.boundary_application_coverage,
            scoped_providers.selected_provider_plans,
            &providers,
        )
        .map_err(|reason| {
            provider_admission::realization_error("boundary call admission", reason)
        })?;
    input.retain_admitted_native_callbacks(providers.take_native_callbacks());
    let installed_interrupts = providers.take_installed_interrupts();
    if installed_interrupts.psi() != input.plan().psi {
        return Err(vec![
            Diagnostic::error("installed interrupt entries belong to another Terminal program")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
        ]);
    }
    input.retain_admitted_installed_interrupts(installed_interrupts);
    input
        .seal_native_calls::<Workers>(providers.installation.as_ref())
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]
        })?;
    Ok(AdmittedNativeRealization {
        input,
        providers,
        boundary_application_coverage: request.boundary_application_coverage.cloned(),
        behavior_exclusion_receipt,
    })
}

pub fn artifact_lowering_error(error: ArtifactLoweringError) -> Vec<Diagnostic> {
    realization_error("native artifact lowering", error)
}

// A requirement can match both an unrestricted and a plan-specific row.
// Keep unmatched settlements for the provider admission diagnostic.
fn retain_settlement(
    targets: &[((&str, Option<u64>), bool)],
    requirement: &str,
    plan: u64,
) -> bool {
    let mut matched = false;
    for identity in [None, Some(plan)] {
        let key = (requirement, identity);
        let end = targets.partition_point(|(target, _)| *target <= key);
        if let Some(&(target, executed)) = targets[..end].last()
            && target == key
        {
            // Sorting the execution bit last puts any executed duplicate last.
            if executed {
                return true;
            }
            matched = true;
        }
    }
    !matched
}

#[test]
fn dangling_settlements_reach_admission_and_only_unexecuted_matches_are_filtered() {
    let targets = [
        (("a", None), false),
        (("a", Some(2)), true),
        (("b", Some(3)), false),
        (("b", Some(3)), true),
        (("c", Some(4)), false),
    ];
    assert!(retain_settlement(&targets, "unknown", 1));
    assert!(retain_settlement(&targets, "c", 3));
    assert!(!retain_settlement(&targets, "c", 4));
    assert!(retain_settlement(&targets, "b", 3));
    assert!(retain_settlement(&targets, "a", 2));
    assert!(!retain_settlement(&targets, "a", 3));
}
