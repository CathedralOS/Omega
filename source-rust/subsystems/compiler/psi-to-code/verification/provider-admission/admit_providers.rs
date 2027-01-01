// Orchestrates native provider admission: verifies reached boundary coverage,
// settles external/builtin/interrupt/lifecycle executions, runs terminal
// authority closure review, and mints `AdmittedNativeProviders` with sealed
// callback, interrupt, and callable-authority receipts.

use crate::terminal_authority_policy::{file_handle_release, posix_imports};
use crate::terminal_authority_review::reachability::{AuthorityGraph, ReachableAuthorityEdges};
use crate::{
    AdmissionSource, AdmittedBoundaryExecution, AdmittedBoundarySettlement,
    AdmittedProgramProviderContext, AdmittedProviderInstallation, ProviderAdmissionRequest,
    access_lifecycles, callback_entries, compiler_builtins, settlements, static_interrupts,
    terminal_authority_review,
};
use ::diagnostics::Diagnostic;
use application_identity::type_identity::callable_display_path as requirement_path;

pub fn realization_error(context: &str, error: impl std::fmt::Display) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(format!("native artifact {context} failed: {error}"))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
    ]
}

/// Report identities supplied when admitting a source-evaluated or component provider call.
pub trait ProviderExecutionEvidence: std::fmt::Debug + Sync {
    fn requirement_identity(&self) -> &str;
    fn provider_plan_report_identity(&self) -> u64;
    fn provider_execution_report_identity(&self) -> u64;
    fn provider_execution_report_fingerprint(&self) -> u64;
    fn normalized_root_report_identity(&self) -> u64;
    fn boundary_contract_report_fingerprint(&self) -> u64;
}

// Wraps `TerminalAuthorityClosureReviewReceipt` so it can only be minted by
// `admit_native_providers` after full closure review against the canonical
// artifact and selected entry.
#[derive(Debug, Clone)]
pub struct AdmittedNativeCallableAuthority {
    subject: terminal_psi::TerminalPsiIdentity, // Admitted artifact identity.
    entry: semantic_vocabulary::MachineId,      // Selected entry machine whose reach was reviewed.
    review: terminal_authority_receipts::TerminalAuthorityClosureReviewReceipt,
}

impl AdmittedNativeCallableAuthority {
    fn from_admission(
        subject: terminal_psi::TerminalPsiIdentity,
        entry: semantic_vocabulary::MachineId,
        review: terminal_authority_receipts::TerminalAuthorityClosureReviewReceipt,
    ) -> Self {
        Self {
            subject,
            entry,
            review,
        }
    }

    pub const fn subject(&self) -> terminal_psi::TerminalPsiIdentity {
        self.subject
    }

    pub const fn entry(&self) -> semantic_vocabulary::MachineId {
        self.entry
    }

    pub const fn review(
        &self,
    ) -> &terminal_authority_receipts::TerminalAuthorityClosureReviewReceipt {
        &self.review
    }
}

pub struct AdmittedNativeProviders<'execution> {
    native_bindings: native_binding_admission::RetainedNativeBindings,
    native_calling: std::sync::Arc<[calling_conventions::BoundaryCallingApplication]>,
    pub settlements: Vec<AdmittedBoundarySettlement<'execution>>,
    pub(crate) native_callbacks: crate::AdmittedNativeCallbackCohort, // Scoped to this executable occurrence scope, never the full retained catalog.
    pub(crate) installed_interrupts: crate::AdmittedInstalledInterruptCohort,
    pub executions: Vec<&'execution dyn ProviderExecutionEvidence>,
    pub terminal_authority_policy_identity:
        terminal_authority_receipts::TerminalAuthorityPolicyIdentity,
    pub terminal_authority_permission_policy_identity:
        Option<terminal_authority_receipts::TerminalAuthorityPermissionPolicyIdentity>, // `Some` only when a receiving permission policy was explicitly supplied.
    callable_authority: AdmittedNativeCallableAuthority,
    program_provider_context: std::sync::Arc<AdmittedProgramProviderContext>,
    pub installation: Option<AdmittedProviderInstallation>,
}

impl AdmittedNativeProviders<'_> {
    pub fn native_bindings(&self) -> &native_binding_admission::RetainedNativeBindings {
        &self.native_bindings
    }
    pub fn native_calling(&self) -> &[calling_conventions::BoundaryCallingApplication] {
        &self.native_calling
    }
    pub fn native_calling_shared(
        &self,
    ) -> std::sync::Arc<[calling_conventions::BoundaryCallingApplication]> {
        std::sync::Arc::clone(&self.native_calling)
    }
    pub const fn program_provider_context(
        &self,
    ) -> &std::sync::Arc<AdmittedProgramProviderContext> {
        &self.program_provider_context
    }

    pub fn take_native_callbacks(&mut self) -> crate::AdmittedNativeCallbackCohort {
        let psi = self.native_callbacks.psi();
        std::mem::replace(
            &mut self.native_callbacks,
            crate::AdmittedNativeCallbackCohort::empty(psi),
        )
    }

    pub fn take_installed_interrupts(&mut self) -> crate::AdmittedInstalledInterruptCohort {
        let psi = self.installed_interrupts.psi();
        std::mem::replace(
            &mut self.installed_interrupts,
            crate::AdmittedInstalledInterruptCohort::empty(psi),
        )
    }

    pub const fn callable_authority(&self) -> &AdmittedNativeCallableAuthority {
        &self.callable_authority
    }

    pub const fn terminal_authority_closure_review(
        &self,
    ) -> &terminal_authority_receipts::TerminalAuthorityClosureReviewReceipt {
        self.callable_authority.review()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct AdmittedTerminalMechanism {
    pub boundary: semantic_vocabulary::BoundaryMachineId,
    pub mechanism: terminal_authority_receipts::TerminalMechanismIdentity,
}

// Only static_interrupts::settle issues this sorted list, after matching
// every reached call to its admitted installation or arrival helper.
fn admitted_interrupt(
    mechanisms: &[AdmittedTerminalMechanism],
    boundary: semantic_vocabulary::BoundaryMachineId,
    operation: language_core::static_interrupts::StaticInterruptOperation,
) -> bool {
    let expected =
        native_intrinsics::CompilerIntrinsicExecutionIdentity::StaticInterrupt(operation);
    mechanisms
        .binary_search_by_key(&boundary, |row| row.boundary)
        .is_ok_and(|position| mechanisms[position].mechanism == expected.into())
}

// Psi identifies a boundary call. Only the settled builtin identifies an
// implicit wait, worker or interrupt operation. Require a decision on every
// new builtin before it can cross the serial synchronization boundary.
fn serial_builtin(execution: target_vocabulary::CompilerBuiltinExecution) -> bool {
    use target_vocabulary::CompilerBuiltinExecution::*;
    match execution {
        FixedActivation(_)
        | StaticInterrupt { .. }
        | WasmAtomicWait32
        | WasmAtomicWait64
        | WasmAtomicNotify => false,
        CoreResident(_)
        | CoreResidentPinnedFieldMut
        | CoreEach(_)
        | AccessLifecycle { .. }
        | AccessorScalarAccess { .. }
        | HostedExitProcessI32
        | ProgramImageRetainedSuffixStart
        | HostedWriteByteI32
        | WasmMemoryGrow
        | AlphaConsoleReadByte
        | AlphaConsoleWriteByte
        | NearestIeeeFloatArithmetic { .. } => true,
    }
}

pub fn admit_native_providers<'request>(
    input: &AdmissionSource,
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    request: &ProviderAdmissionRequest<'_, 'request>,
) -> Result<AdmittedNativeProviders<'request>, Vec<Diagnostic>> {
    admit_native_providers_with_analyses(input, artifact, request, None)
}

pub fn admit_native_providers_with_analyses<'request>(
    input: &AdmissionSource,
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    request: &ProviderAdmissionRequest<'_, 'request>,
    shared_analyses: Option<&terminal_semantics::ModuleAnalyses<'_>>,
) -> Result<AdmittedNativeProviders<'request>, Vec<Diagnostic>> {
    admit_native_providers_with_workers::<SerialAdmission>(
        input,
        artifact,
        request,
        shared_analyses,
    )
}

/// The native driver supplies ordered ranges without coupling admission to the optimizer.
pub trait AdmissionWorkers {
    fn map_ranges<ResultRow: Send>(
        count: usize,
        run: impl Fn(std::ops::Range<usize>) -> ResultRow + Sync + Send,
    ) -> Vec<ResultRow>;
}
/// Reject a scheduler that drops, duplicates or reorders any proof input.
pub(crate) fn ordered_ranges<Workers: AdmissionWorkers, Row: Send>(
    count: usize,
    run: impl Fn(std::ops::Range<usize>) -> Row + Sync + Send,
) -> Vec<Row> {
    let chunks = Workers::map_ranges(count, |range| (range.clone(), run(range)));
    let mut next = 0;
    for (range, _) in &chunks {
        assert_eq!(range.start, next, "noncontiguous admission ranges");
        assert!(range.end >= range.start && range.end <= count);
        next = range.end;
    }
    assert_eq!(next, count, "incomplete admission scan");
    chunks.into_iter().map(|(_, rows)| rows).collect()
}

pub(crate) struct SerialAdmission;
impl AdmissionWorkers for SerialAdmission {
    fn map_ranges<ResultRow: Send>(
        count: usize,
        run: impl Fn(std::ops::Range<usize>) -> ResultRow + Sync + Send,
    ) -> Vec<ResultRow> {
        vec![run(0..count)]
    }
}
pub fn admit_native_providers_with_workers<'request, Workers: AdmissionWorkers>(
    input: &AdmissionSource,
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    request: &ProviderAdmissionRequest<'_, 'request>,
    shared_analyses: Option<&terminal_semantics::ModuleAnalyses<'_>>,
) -> Result<AdmittedNativeProviders<'request>, Vec<Diagnostic>> {
    if let Some(shared) =
        shared_analyses.filter(|shared| std::ptr::eq(shared.module(), input.module()))
    {
        admit_native_providers_inner::<Workers>(input, artifact, request, Some(shared))
    } else {
        let owned = terminal_semantics::ModuleAnalyses::new(input.module()).ok();
        admit_native_providers_inner::<Workers>(input, artifact, request, owned.as_ref())
    }
}

fn admit_native_providers_inner<'request, Workers: AdmissionWorkers>(
    input: &AdmissionSource,
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    request: &ProviderAdmissionRequest<'_, 'request>,
    analyses_ref: Option<&terminal_semantics::ModuleAnalyses<'_>>,
) -> Result<AdmittedNativeProviders<'request>, Vec<Diagnostic>> {
    if let Some(context) = request.program_provider_context {
        context
            .require(
                artifact.view().identity(),
                request.profile,
                request.selected_provider_plans,
            )
            .map_err(|reason| realization_error("program provider context", reason))?;
    }
    let terminal_artifact_identity = *artifact.manifest().identity().as_bytes();
    // Every call graph admission builds reads one set of callable values.
    // Native lowering admits `artifact` only as the authorized program the
    // plan was lowered from, so the analyses of `input`'s module serve both.
    // When they cannot be built, each graph is built alone and refuses as
    // it did before.
    let entry_custody = callback_entries::PreparedEntries::new(input, request)
        .map_err(|reason| realization_error("callback entry admission", reason))?;
    let (boundary_calls, sites) = crate::bindings::boundary_calls::BoundaryCalls::scan::<Workers>(
        input.plan(),
        artifact.semantic_module(),
    );
    let reached_operations = crate::admission_source::ReachedOperations { sites: &sites };
    let installation = admit_checked_provider_installation(&boundary_calls, artifact, request)?;
    let installed_interrupts = static_interrupts::admit(
        &reached_operations,
        input,
        analyses_ref,
        artifact,
        request,
        installation.as_ref().map(|row| row.terminal_selection()),
        &entry_custody,
    )?;
    let (interrupt_settlements, interrupt_mechanisms) = static_interrupts::settle(
        input,
        &installed_interrupts,
        request.terminal_authority_policy,
    )?;
    let compiler_builtins = compiler_builtins::reached_builtins(input, artifact, request)?;
    let (native_settlements, native_mechanisms) = crate::native_binding_settlements::settle(
        input,
        &boundary_calls,
        request,
        &compiler_builtins,
    )?;
    let (fixed_settlements, fixed_mechanisms) = match request.engine {
        crate::ExecutionEngine::Native => crate::fixed_activations::settle(
            input,
            request.profile,
            request.terminal_authority_policy,
        )?,
        crate::ExecutionEngine::Psi => (Vec::new(), Vec::new()),
    };
    let graph = AuthorityGraph::new(input, analyses_ref, request.profile, &installed_interrupts)
        .map_err(|error| realization_error("provider supply", error))?;
    let root_edges = graph
        .reachable_authority_edges::<Workers>(input.plan().entry)
        .map_err(|error| realization_error("provider supply", error))?;
    require_reached_providers(
        input,
        &root_edges,
        request.profile,
        request.engine,
        request.selected_provider_plans,
        &interrupt_mechanisms,
        &native_settlements,
    )?;
    let (lifecycle_settlements, lifecycle_mechanisms) =
        access_lifecycles::settle_native_lifecycles(
            input,
            &reached_operations,
            installation.as_ref(),
            request.terminal_authority_policy,
        )?;
    let (settlements, executions, mut mechanisms, mut cohort_rows) =
        settlements::settle_provider_executions(
            input,
            &boundary_calls,
            request,
            artifact.view().identity(),
        )?;
    let mut settlements = settlements;
    settlements.extend(interrupt_settlements);
    mechanisms.extend_from_slice(&interrupt_mechanisms);
    let selected_provider_calls: Vec<_> = installation
        .as_ref()
        .map(|row| row.terminal_selection().providers().collect())
        .unwrap_or_default();
    let (builtin_settlements, builtin_mechanisms) = compiler_builtins::settle_compiler_builtins(
        input,
        request,
        &compiler_builtins,
        &selected_provider_calls,
    )?;
    settlements.extend(builtin_settlements);
    mechanisms.extend(builtin_mechanisms);
    let (accessor_settlements, accessor_mechanisms) = access_lifecycles::settle_native_accessors(
        input,
        &reached_operations,
        &settlements,
        &selected_provider_calls,
        request.terminal_authority_policy,
    )?;
    settlements.extend(accessor_settlements);
    mechanisms.extend(accessor_mechanisms);
    settlements.extend(native_settlements);
    mechanisms.extend(native_mechanisms);
    for settlement in &settlements {
        let checked_component = matches!(
            &settlement.realization,
            target_vocabulary::BoundarySettlementRealization::NormalizedForeignCall(binding)
                if matches!(&binding.mechanism,
                    target_vocabulary::NormalizedForeignCallMechanism::Component { .. })
        );
        let module = input.module();
        let opaque_foreign = matches!(
            &settlement.realization,
            target_vocabulary::BoundarySettlementRealization::NormalizedForeignCall(_)
        ) && !checked_component;
        if let Some(boundary) = module.boundary_machine(settlement.boundary)
            && opaque_foreign
            && boundary.requires_checked_non_observation(|id| module.structural_type(id))
        {
            return Err(vec![Diagnostic::error(format!(
                "opaque native provider for `{}` requires an admitted write-only non-observation judgment bound to its exact selected implementation and receipt",
                module
                    .identities
                    .text(boundary.identity)
                    .unwrap_or_default(),
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]);
        }
        if let Some(boundary) = module.boundary_machine(settlement.boundary)
            && boundary.requires_checked_result(
                &module.types.structural_domains,
                &module.types.scalar_qualifications.domains,
            )
            && !settlement_allows_qualified_result(&settlement.realization)
        {
            return Err(vec![Diagnostic::error(format!(
                "native provider for `{}` cannot establish result provenance owned by another issuer; a checked provider must return the qualified value",
                module
                    .identities
                    .text(boundary.identity)
                    .unwrap_or_default(),
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]);
        }
    }
    settlements.extend(fixed_settlements);
    mechanisms.extend(fixed_mechanisms);
    settlements.extend(lifecycle_settlements);
    mechanisms.extend(lifecycle_mechanisms);
    if request.engine == crate::ExecutionEngine::Psi {
        use native_intrinsics::CompilerIntrinsicExecutionIdentity;
        // The interpreter implements these declarations itself. Include the
        // mechanism in the same authority review as the selected worker body.
        for boundary in &input.plan().boundary_machines {
            if let Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(operation)) =
                boundary.declaration.as_ref().map(|row| row.execution)
            {
                if artifact.semantic_module().boundary_machine(boundary.id) != Some(boundary) {
                    return Err(vec![
                        Diagnostic::error(
                            "interpreted worker operation differs from the canonical declaration",
                        )
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ProviderAdmissionInvalid,
                        ),
                    ]);
                }
                let execution = CompilerIntrinsicExecutionIdentity::FixedActivation(operation);
                mechanisms.push(AdmittedTerminalMechanism {
                    boundary: boundary.id,
                    mechanism: execution.into(),
                });
            }
        }
    }
    let (run_settlements, run_mechanisms) = access_lifecycles::settle_empty_releases(
        input.module(),
        &boundary_calls,
        request.profile,
        request.terminal_authority_policy,
    )?;
    settlements.extend(run_settlements);
    mechanisms.extend(run_mechanisms);
    for settlement in &settlements {
        if let AdmittedBoundaryExecution::CompilerBuiltin(builtin) = settlement.execution
            && !serial_builtin(builtin.execution())
            && !{
                use target_vocabulary::CompilerBuiltinExecution::*;
                let module = artifact.semantic_module();
                let root = input.plan().entry;
                match builtin.execution() {
                    StaticInterrupt {
                        boundary,
                        operation,
                    } => {
                        request.engine == crate::ExecutionEngine::Native
                            && boundary == settlement.boundary
                            && module
                                .boundary_machine(boundary)
                                .and_then(|decl| decl.declaration.as_ref())
                                .and_then(|call| call.execution.static_interrupt_operation())
                                == Some(operation)
                            && admitted_interrupt(&interrupt_mechanisms, boundary, operation)
                    }
                    FixedActivation(binding) => {
                        binding.boundary == settlement.boundary
                            && module.activation_operation(binding.boundary)
                                == Some(binding.operation)
                            && module.caller_owned_transfers(root)
                    }
                    WasmAtomicNotify => true, // notify never waits for a participant
                    WasmAtomicWait32 => module.wait_is_immediate(root, settlement.boundary, 32),
                    WasmAtomicWait64 => module.wait_is_immediate(root, settlement.boundary, 64),
                    CoreResident(_)
                    | CoreResidentPinnedFieldMut
                    | CoreEach(_)
                    | AccessLifecycle { .. }
                    | AccessorScalarAccess { .. }
                    | HostedExitProcessI32
                    | ProgramImageRetainedSuffixStart
                    | HostedWriteByteI32
                    | WasmMemoryGrow
                    | AlphaConsoleReadByte
                    | AlphaConsoleWriteByte
                    | NearestIeeeFloatArithmetic { .. } => false,
                }
            }
        {
            return Err(realization_error(
                "synchronization admission",
                format!(
                    "unreviewed builtin {:?} at boundary {}",
                    builtin.execution(),
                    settlement.boundary.get()
                ),
            ));
        }
    }
    posix_imports::classify_checked_calls(
        artifact,
        &boundary_calls,
        &settlements,
        &mut mechanisms,
        request.terminal_authority_policy,
        &mut cohort_rows,
    );
    file_handle_release::classify_bounded_releases(
        artifact,
        &boundary_calls,
        &settlements,
        &mut mechanisms,
        request.terminal_authority_policy,
        &mut cohort_rows,
    );
    let effective_policy = request
        .terminal_authority_policy
        .with_reviewed_operations(cohort_rows, mechanisms.iter().map(|leaf| leaf.mechanism))
        .map_err(|error| {
            vec![Diagnostic::error(format!(
                "could not construct the receiving policy from the reviewed native operations ({error:?})"
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]
        })?;
    let effective_policy = effective_policy
        .as_ref()
        .unwrap_or(request.terminal_authority_policy);
    let terminal_authority_closure_review =
        terminal_authority_review::review_terminal_authority_closure::<Workers>(
            terminal_artifact_identity,
            request.profile,
            request.engine,
            input,
            graph,
            root_edges,
            request.selected_provider_plans,
            effective_policy,
            request.terminal_authority_permission_policy.as_ref(),
            &mechanisms,
            &settlements,
            installation
                .as_ref()
                .map(AdmittedProviderInstallation::installed_candidates)
                .unwrap_or_default(),
            request.settlements,
            &installed_interrupts,
        )
        .map_err(|error| realization_error("terminal-authority closure review", error))?;
    let program_provider_context = request
        .program_provider_context
        .cloned()
        .unwrap_or_else(|| {
            std::sync::Arc::new(AdmittedProgramProviderContext::new(
                artifact.view().identity(),
                request.profile,
                request.selected_provider_plans,
                installation.as_ref().map(|row| row.terminal_selection()),
            ))
        });
    let mut native_calling = Vec::new();
    for settlement in &settlements {
        if !matches!(
            settlement.execution,
            AdmittedBoundaryExecution::NativeBinding { .. }
        ) {
            continue;
        }
        let abi = artifact
            .semantic_module()
            .calling_abi_identity(settlement.boundary)
            .map_err(|reason| realization_error("native binding calling custody", reason))?;
        let application = request
            .installed_calling
            .iter()
            .find(|application| application.abi == abi)
            .ok_or_else(|| {
                realization_error(
                    "native binding calling custody",
                    "admitted application disappeared",
                )
            })?;
        native_calling.push(application.clone());
    }
    Ok(AdmittedNativeProviders {
        native_bindings: request.native_bindings.clone(),
        native_calling: native_calling.into(),
        installed_interrupts,
        settlements,
        native_callbacks: crate::AdmittedNativeCallbackCohort::issue(
            provider_cohorts::issuer::PROVIDER_COHORT_ISSUER,
            input.plan().psi,
            callback_entries::admit_entries(input, request, &entry_custody)
                .map_err(|reason| realization_error("callback entry admission", reason))?
                .into(),
        ),
        executions,
        terminal_authority_policy_identity: terminal_authority_closure_review.physical_policy(),
        terminal_authority_permission_policy_identity: request
            .terminal_authority_permission_policy
            .as_ref()
            .map(|policy| policy.identity()),
        callable_authority: AdmittedNativeCallableAuthority::from_admission(
            artifact.view().identity(),
            input.plan().entry,
            terminal_authority_closure_review,
        ),
        installation,
        program_provider_context,
    })
}

fn admit_checked_provider_installation(
    boundary_calls: &crate::bindings::boundary_calls::BoundaryCalls<'_>,
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    request: &ProviderAdmissionRequest<'_, '_>,
) -> Result<Option<AdmittedProviderInstallation>, Vec<Diagnostic>> {
    let plan = boundary_calls.plan();
    let view = artifact.view();
    let dependencies = target_provider_admission::matching_folded_constant_dependencies(
        view,
        request.profile.target_name(),
        request.selected_provider_plans.plans().iter(),
    )
    .map_err(|reason| realization_error("folded constant realization closure", reason))?;
    if plan.provider_candidates.is_empty() || request.checked_adapters.is_empty() {
        if view.module().scalars.folded_constants.target.is_none() {
            return Ok(None);
        }
        let selection = psi_provider_selections::admit_provider_installation(view, &[])
            .map_err(|error| {
                realization_error("historical-only catalog admission", format!("{error:?}"))
            })?
            .admit_folded_constant_closure(view, request.profile.target_name(), &dependencies)
            .map_err(|reason| realization_error("folded constant realization closure", reason))?;
        return Ok(Some(AdmittedProviderInstallation {
            terminal_selection: selection,
            installed_candidates: Vec::new(),
            installed_calls: Vec::new(),
        }));
    }
    let mut installation =
        crate::provider_installation::admit_provider_installation_with_projection(
            boundary_calls,
            view,
            request.checked_adapters,
        )
        .map_err(|error| {
            realization_error("checked-provider installation", format!("{error:?}"))
        })?;
    if view.module().scalars.folded_constants.target.is_some() {
        installation.terminal_selection = installation
            .terminal_selection
            .admit_folded_constant_closure(view, request.profile.target_name(), &dependencies)
            .map_err(|reason| realization_error("folded constant realization closure", reason))?;
    }
    Ok(Some(installation))
}

fn require_reached_providers(
    input: &crate::AdmissionSource<'_>,
    reached: &ReachableAuthorityEdges,
    target_profile: target::TargetProfile,
    engine: crate::ExecutionEngine,
    selected: &build_providers::selections::SelectedProviderPlanFacts,
    interrupt_mechanisms: &[AdmittedTerminalMechanism],
    native_settlements: &[AdmittedBoundarySettlement<'_>],
) -> Result<(), Vec<Diagnostic>> {
    let plan = input.plan();
    let diagnostics = reached
        .boundaries
        .iter()
        .filter_map(|boundary| {
            let declaration = plan.boundary_machine(*boundary)?;
            if declaration.declaration.as_ref().is_some_and(|row| {
                matches!(
                    row.execution,
                    terminal_psi::CheckedBoundaryExecution::CoreResident(_)
                        | terminal_psi::CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                        | terminal_psi::CheckedBoundaryExecution::CoreEach(_)
                        | terminal_psi::CheckedBoundaryExecution::OwnedActivation(_)
                        | terminal_psi::CheckedBoundaryExecution::AlphaConsoleReadByte
                        | terminal_psi::CheckedBoundaryExecution::AlphaConsoleWriteByte
                )
            }) {
                return None;
            }
            if terminal_semantics::hosted_program_launcher(input.module(), declaration).is_some() {
                if engine == crate::ExecutionEngine::Psi {
                    return None;
                }
                let requirement = plan.identities.text(declaration.identity)?;
                return Some(Diagnostic::error(format!(
                    "`{}` requires interpreted Psi execution (`omega run --run-allow ProgramLaunch`); no native provider is selected on target `{}`",
                    requirement_path(requirement),
                    target_profile.target_name(),
                )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid));
            }
            if terminal_semantics::hosted_compiler_invocation(input.module(), declaration).is_some()
            {
                if engine == crate::ExecutionEngine::Psi {
                    return None;
                }
                let requirement = plan.identities.text(declaration.identity)?;
                return Some(Diagnostic::error(format!(
                    "`{}` requires interpreted Psi execution (`omega run --run-allow CompilerInvocation`); no native provider is selected on target `{}`",
                    requirement_path(requirement),
                    target_profile.target_name(),
                )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid));
            }
            if terminal_semantics::hosted_provider_loader(input.module(), declaration).is_some() {
                if engine == crate::ExecutionEngine::Psi {
                    return None;
                }
                let requirement = plan.identities.text(declaration.identity)?;
                return Some(Diagnostic::error(format!(
                    "`{}` requires interpreted Psi execution (`omega run --run-allow ProviderLoader`); no native provider is selected on target `{}`",
                    requirement_path(requirement),
                    target_profile.target_name(),
                )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid));
            }
            if let Some(kind) = declaration
                .declaration
                .as_ref()
                .and_then(|callable| callable.execution.static_interrupt_operation())
            {
                return (!admitted_interrupt(interrupt_mechanisms, *boundary, kind)).then(|| {
                    Diagnostic::error(
                        "static interrupt operation requires its exact admitted installation or arrival execution",
                    ).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)
                });
            }
            if declaration
                .declaration
                .as_ref()
                .and_then(|declaration| declaration.execution.placement_operation())
                .is_some()
                || access_lifecycles::is_generated_accessor_boundary(input.module(), *boundary)
            {
                return None;
            }
            if native_settlements.iter().any(|settlement| settlement.boundary == *boundary) { return None; }
            let requirement = plan.identities.text(declaration.identity)?;
            selected.selected_requirement_row(requirement).is_none()
            .then(|| {
                // A canonical float operation is never Build-selected; when the
                // target's realization table declares it unsupported, say so.
                if let Some(target::CanonicalFloatRealization::Unsupported { constraint }) =
                    declaration.numeric_intrinsic.and_then(|meaning| terminal_semantics::numeric_primitives::float_declaration(meaning).ok()).map(|operation| target_profile.float_realization(operation))
                {
                    return Diagnostic::error(format!(
                        "canonical float operation `{}` has no realization on target `{}`: {constraint}",
                        requirement_path(requirement),
                        target_profile.target_name(),
                    )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid);
                }
                Diagnostic::error(format!(
                    "no provider is selected for boundary requirement `{}`, which the program entry reaches on target `{}`",
                    requirement_path(requirement),
                    target_profile.target_name(),
                )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)
            })
        })
        .collect::<Vec<_>>();
    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}

/// Returns whether a settled boundary realization may return a value or borrow
/// carrying domain qualifications owned by another issuer.
///
/// Checked components prove their own result contracts; `view_static_interrupt_context`
/// only re-borrows the already-qualified `@Context` supplied to
/// `X86StaticInterruptScope::run`, so it never fabricates provenance.
fn settlement_allows_qualified_result(
    realization: &target_vocabulary::BoundarySettlementRealization,
) -> bool {
    matches!(
        realization,
        target_vocabulary::BoundarySettlementRealization::NormalizedForeignCall(binding)
            if matches!(
                &binding.mechanism,
                target_vocabulary::NormalizedForeignCallMechanism::Component { .. }
            )
    ) || matches!(
        realization,
        target_vocabulary::BoundarySettlementRealization::Builtin(
            target_vocabulary::BoundaryRealization::StaticInterrupt {
                operation: language_core::static_interrupts::StaticInterruptOperation::Context,
                ..
            }
        )
    )
}

#[cfg(test)]
mod synchronization_tests {
    use super::serial_builtin;
    use target_vocabulary::CompilerBuiltinExecution::*;

    #[test]
    fn static_interrupts_require_the_settled_boundary_and_operation() {
        use language_core::static_interrupts::StaticInterruptOperation::{Context, Install};
        use native_intrinsics::CompilerIntrinsicExecutionIdentity;
        use semantic_vocabulary::BoundaryMachineId;

        let boundary = BoundaryMachineId::new(1).unwrap();
        let other = BoundaryMachineId::new(2).unwrap();
        let verified = [super::AdmittedTerminalMechanism {
            boundary,
            mechanism: CompilerIntrinsicExecutionIdentity::StaticInterrupt(Install).into(),
        }];
        assert!(!serial_builtin(StaticInterrupt {
            boundary,
            operation: Install
        }));
        assert!(super::admitted_interrupt(&verified, boundary, Install));
        assert!(!super::admitted_interrupt(&verified, other, Install));
        assert!(!super::admitted_interrupt(&verified, boundary, Context));
        assert!(!super::admitted_interrupt(&[], boundary, Install));
    }

    #[test]
    fn wasm_memory_management_cannot_authorize_atomic_waits() {
        assert!(serial_builtin(WasmMemoryGrow));
        for event in [WasmAtomicWait32, WasmAtomicWait64, WasmAtomicNotify] {
            assert!(!serial_builtin(event));
        }
    }
}

#[cfg(test)]
mod qualified_result_tests {
    use super::settlement_allows_qualified_result;
    use language_core::static_interrupts::StaticInterruptOperation;
    use semantic_vocabulary::BoundaryMachineId;
    use target_vocabulary::{BoundaryRealization, BoundarySettlementRealization};

    fn static_interrupt_realization(
        operation: StaticInterruptOperation,
    ) -> BoundarySettlementRealization {
        BoundarySettlementRealization::Builtin(BoundaryRealization::StaticInterrupt {
            boundary: BoundaryMachineId::new(1).expect("nonzero boundary id"),
            operation,
        })
    }

    #[test]
    fn static_interrupt_context_borrow_is_allowed_for_qualified_contexts() {
        assert!(settlement_allows_qualified_result(
            &static_interrupt_realization(StaticInterruptOperation::Context)
        ));
    }

    #[test]
    fn other_static_interrupt_builtins_cannot_bypass_result_provenance() {
        assert!(!settlement_allows_qualified_result(
            &static_interrupt_realization(StaticInterruptOperation::Install)
        ));
        assert!(!settlement_allows_qualified_result(
            &static_interrupt_realization(StaticInterruptOperation::ArrivalFrame)
        ));
    }
}
