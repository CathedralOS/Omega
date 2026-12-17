//! Check the caller-supplied provider against each authored readiness operation before
//! Build entry, then install its checked component into the waiting interpreter.

use crate::build_execution::host::bindings::BuildProviderRequest;
use build_time_evaluation::scalars::{ScalarScopeEvaluation, prepare_scalar_applications};
use psi_provider_selections::ProviderInstallationSelection;
use psi_provider_selections::{AdmittedComponentProvider, admit_component_provider};
use psi_target_layouts::{
    AdmittedTargetLayouts, TerminalTargetContext, admit_target_layouts, terminal_target_context,
};
use source_compiler::compile_time_invocations::SourceCompletionAccounting;
use source_compiler::publication::ProducedBuildProvider;
use target::TargetProfile;
use terminal_codec::TerminalExecutionView;
use terminal_interpreter::{
    TerminalComponentBinding, TerminalProgram, TerminalRuntimeSupplyRequest,
};
use terminal_psi::TargetMachineCallable;

/// Resolve each authored backing in its own file's Build scope. The host supplies the
/// Product that owns the declaration, and its candidate must satisfy this exact requirement.
#[cfg(feature = "legacy-typed-trees")]
pub(super) fn check_backings(
    accepted: &source_compiler::publication::AcceptedTerminalSource,
    produced: &source_compiler::publication::ProducedTerminalProgram,
    mut provide: impl FnMut(
        semantic_vocabulary::PackageKeyIdentity,
        &str,
    )
        -> Result<ProducedBuildProvider, crate::build_execution::CompileFailure>,
) -> Result<
    Vec<(BuildProviderRequest, ProducedBuildProvider)>,
    crate::build_execution::CompileFailure,
> {
    use source_compiler::representations::declaration_selection::BuildSelectionRequest;
    let receiver = produced.view();
    let calls = produced
        .build_bindings()
        .calls_for(receiver)
        .ok_or_else(|| {
            vec![
                diagnostics::Diagnostic::error(
                    "Build provider bindings lost their artifact custody",
                )
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
            ]
        })?;
    let mut selected = Vec::new();
    for call in calls.iter() {
        let BuildSelectionRequest::ProviderReadiness(request) = &call.request else {
            continue;
        };
        if selected.iter().any(|(already, _)| already == request) {
            continue;
        }
        let operand = &request.backing;
        let refuse = |why: &str| {
            vec![
                diagnostics::Diagnostic::error(why)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid)
                    .with_source_span(operand.source_span),
            ]
        };
        let declaration = accepted.resolve_build_backing(operand)?;
        let provider = provide(declaration.package, &declaration.path)?;
        if !declaration.matches(&provider) {
            return Err(
                refuse("supplied Build provider differs from the checked declaration").into(),
            );
        }
        let identities = &receiver.module().identities;
        if identities.text(request.requirement.declaration.identity())
            != Some(provider.requirement())
            || identities.text(request.requirement.application) != Some(provider.application())
        {
            return Err(refuse(
                "supplied Build provider satisfies a different exact requirement application",
            )
            .into());
        }
        selected.push((request.clone(), provider));
    }
    Ok(selected)
}

/// Source-free provider backing identity supplied for a summary-backed Build
/// invocation's authored `ProviderReadiness` call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedSummaryProviderBacking {
    pub package: semantic_vocabulary::PackageKeyIdentity,
    pub path: String,
    pub requirement: String,
    pub application: String,
}

/// Check authored `ProviderReadiness` backing calls for a source-free
/// [`source_compiler::publication::AcceptedTerminalSummary`] Build invocation.
/// When a pre-resolved [`ResolvedSummaryProviderBacking`] is available for an
/// authored backing, it is requested from `provide` and verified identically to
/// the legacy path; unresolved backings fail closed.
pub(super) fn check_backings_for_summary(
    produced: &source_compiler::publication::ProducedTerminalProgram,
    resolved_backings: &[ResolvedSummaryProviderBacking],
    mut provide: impl FnMut(
        semantic_vocabulary::PackageKeyIdentity,
        &str,
    )
        -> Result<ProducedBuildProvider, crate::build_execution::CompileFailure>,
) -> Result<
    Vec<(BuildProviderRequest, ProducedBuildProvider)>,
    crate::build_execution::CompileFailure,
> {
    use source_compiler::representations::declaration_selection::BuildSelectionRequest;
    let receiver = produced.view();
    let calls = produced
        .build_bindings()
        .calls_for(receiver)
        .ok_or_else(|| {
            vec![
                diagnostics::Diagnostic::error(
                    "Build provider bindings lost their artifact custody",
                )
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
            ]
        })?;
    let mut selected = Vec::new();
    for call in calls.iter() {
        let BuildSelectionRequest::ProviderReadiness(request) = &call.request else {
            continue;
        };
        if selected.iter().any(|(already, _)| already == request) {
            continue;
        }
        let operand = &request.backing;
        let refuse = |why: &str| {
            vec![
                diagnostics::Diagnostic::error(why)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid)
                    .with_source_span(operand.source_span),
            ]
        };
        let Some(declaration) = resolved_backings
            .iter()
            .find(|decl| decl.path == operand.path)
        else {
            return Err(refuse(
                "side-table Build invocation requires a resolved provider declaration for authored readiness backing",
            )
            .into());
        };
        let provider = provide(declaration.package, &declaration.path)?;
        if declaration.requirement != provider.requirement()
            || declaration.application != provider.application()
        {
            return Err(
                refuse("supplied Build provider differs from the checked declaration").into(),
            );
        }
        let identities = &receiver.module().identities;
        if identities.text(request.requirement.declaration.identity())
            != Some(provider.requirement())
            || identities.text(request.requirement.application) != Some(provider.application())
        {
            return Err(refuse(
                "supplied Build provider satisfies a different exact requirement application",
            )
            .into());
        }
        selected.push((request.clone(), provider));
    }
    Ok(selected)
}

pub(super) fn prepare<'host, 'code>(
    receiver: TerminalExecutionView<'_>,
    request: &BuildProviderRequest,
    provider: &ProducedBuildProvider,
    profile: TargetProfile,
    account: &build_model::accounting::EvaluationInvocationAccount,
    accounting: &mut SourceCompletionAccounting,
) -> Result<Vec<TerminalComponentBinding<'host, 'code>>, String> {
    let identities = &receiver.module().identities;
    let Some(artifact) = provider.artifact() else {
        return if request.requirement.boundaries.is_empty() {
            Ok(Vec::new())
        } else {
            Err("Build provider has no executable code for its demanded slots".into())
        };
    };
    let module = artifact.view().module();
    let program =
        TerminalProgram::retain(artifact.retain_code()).map_err(|error| error.to_string())?;
    let targets = terminal_target_context(artifact.view(), profile.target_name());
    let target_facts = profile
        .layout_target_facts()
        .ok_or("Build helper target has no representation facts")?;
    let layouts = admit_target_layouts(artifact.view(), &targets, &target_facts)
        .map_err(|error| format!("Build helper layouts: {error:?}"))?;
    let provider_declaration = provider.declaration();
    let mut matching_candidates: Vec<_> = module
        .interfaces
        .provider_candidates
        .iter()
        .filter_map(|candidate| {
            if module
                .identities
                .text(candidate.provider_declaration.identity())
                != Some(provider_declaration)
            {
                return None;
            }
            let requirement_identity = module.identities.text(candidate.requirement_identity)?;
            Some((requirement_identity, candidate))
        })
        .collect();
    if matching_candidates.len() > 1
        && !matching_candidates.is_sorted_by_key(|(requirement_identity, _)| *requirement_identity)
    {
        matching_candidates.sort_unstable_by_key(|(requirement_identity, _)| *requirement_identity);
    }

    let mut bindings = Vec::with_capacity(request.requirement.boundaries.len());
    for boundary in &request.requirement.boundaries {
        let receiving = receiver
            .module()
            .boundary_machine(*boundary)
            .ok_or("Build readiness names an absent receiving slot")?;
        let identity = identities
            .text(receiving.identity)
            .ok_or("Build slot lost its exact requirement identity")?;
        let candidate = match unique_candidate_by_requirement(&matching_candidates, identity) {
            CandidateLookup::Missing => {
                return Err(
                    "named Build provider has no checked candidate for a demanded slot".into(),
                );
            }
            CandidateLookup::Unique(candidate) => candidate,
            CandidateLookup::Ambiguous => {
                return Err(
                    "named Build provider has ambiguous candidates for one demanded slot".into(),
                );
            }
        };
        let selected = ProviderInstallationSelection {
            boundary: candidate.boundary,
            provider_identity: module
                .identities
                .text(candidate.provider_identity)
                .ok_or("Build provider lost its callable identity")?
                .to_owned(),
            provider_declaration: provider.declaration().to_owned(),
            candidate: candidate.candidate,
        };
        let admitted = admit_component_provider(receiver, *boundary, artifact.view(), &selected)?;
        let supplies = runtime_supplies(&program, &admitted, &targets, &layouts)?;
        let requirements = program
            .execution_requirements(Some(&supplies))
            .map_err(|error| format!("Build helper demands: {error:?}"))?;
        let completed = prepare_scalar_applications(
            artifact,
            profile.target_name(),
            None,
            &requirements.scalar_applications,
            Some(account),
            accounting,
            |scope| {
                let scope = scope.ok_or("Build helper requires its explicit deployment")?;
                let scope_profile = TargetProfile::from_canonical_target_name(scope)
                    .map_err(|diagnostic| diagnostic.message)?;
                Ok(ScalarScopeEvaluation {
                    application_roots: None,
                    import_realizations: None,
                    layout_target: Some(
                        scope_profile
                            .layout_target_facts()
                            .ok_or("scalar evaluation target has no immutable layout catalogue")?,
                    ),
                    targets: Some(terminal_target_context(artifact.view(), scope)),
                    providers: admitted.selection().clone(),
                    address_model: Ok(target::TargetSemantics::close_address_model(scope_profile)
                        .map(|model| semantic_vocabulary::ScalarAddressModel {
                            target: scope.to_owned(),
                            carrier: model.carrier(),
                            semantics_version: model.semantics_version(),
                            commitment: model.commitment(),
                        })),
                    carrier_layout: scope_profile
                        .native_realization()
                        .map(runtime_abi::target_carrier_layout),
                })
            },
        )
        .map_err(|reason| format!("Build helper scalar completion: {reason}"))?
        .into_admitted();
        let supplies = runtime_supplies(
            &program,
            &admitted,
            completed
                .primary()
                .targets()
                .ok_or("Build helper lost its deployment selection")?,
            completed
                .primary()
                .layouts()
                .ok_or("Build helper lost its deployment layouts")?,
        )?;
        bindings.push(TerminalComponentBinding::new(
            admitted,
            program.clone(),
            supplies,
            Some(std::borrow::Cow::Owned(completed)),
        )?);
    }
    Ok(bindings)
}

fn runtime_supplies(
    program: &TerminalProgram<'_>,
    admitted: &AdmittedComponentProvider,
    targets: &TerminalTargetContext,
    layouts: &AdmittedTargetLayouts,
) -> Result<terminal_interpreter::TerminalRuntimeSupplies, String> {
    program
        .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
            native_code_layouts: None,
            installation: Some(admitted.selection()),
            entry: Some(TargetMachineCallable::Machine(admitted.candidate())),
            host_imports: &[],
            external_completions: &[],
            x86_flags: None,
            memory_ordering: None,
            target_machines: Some(targets),
            target_layouts: Some(layouts),
        })
        .map_err(|error| format!("Build helper closure admission: {error:?}"))
}

#[derive(Debug, PartialEq, Eq)]
enum CandidateLookup<T> {
    Missing,
    Unique(T),
    Ambiguous,
}

fn unique_candidate_by_requirement<T: Copy>(
    sorted: &[(&str, T)],
    identity: &str,
) -> CandidateLookup<T> {
    let first_match = first_sorted_index_by(sorted, |(requirement_identity, _)| {
        *requirement_identity < identity
    });
    let Some((matched_identity, candidate)) = sorted.get(first_match) else {
        return CandidateLookup::Missing;
    };
    if *matched_identity != identity {
        return CandidateLookup::Missing;
    }
    if sorted
        .get(first_match + 1)
        .is_some_and(|(next_identity, _)| *next_identity == identity)
    {
        return CandidateLookup::Ambiguous;
    }
    CandidateLookup::Unique(*candidate)
}

fn first_sorted_index_by<T>(slice: &[T], mut is_less: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = slice.first() else {
        return 0;
    };
    if !is_less(first) {
        return 0;
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if is_less(&slice[last_index]) {
        return slice.len();
    }
    if last_index == 1 || is_less(&slice[last_index - 1]) {
        return last_index;
    }
    1 + slice[1..last_index].partition_point(is_less)
}

#[cfg(test)]
mod tests {
    use super::{CandidateLookup, unique_candidate_by_requirement};

    #[test]
    fn unique_candidate_by_requirement_distinguishes_missing_unique_and_ambiguous() {
        let empty: [(&str, u32); 0] = [];
        assert_eq!(
            unique_candidate_by_requirement(&empty, "req.a"),
            CandidateLookup::Missing
        );

        let rows = [("req.a", 1u32), ("req.b", 2), ("req.b", 3), ("req.d", 4)];
        assert_eq!(
            unique_candidate_by_requirement(&rows, "req.0"),
            CandidateLookup::Missing
        );
        assert_eq!(
            unique_candidate_by_requirement(&rows, "req.a"),
            CandidateLookup::Unique(1)
        );
        assert_eq!(
            unique_candidate_by_requirement(&rows, "req.b"),
            CandidateLookup::Ambiguous
        );
        assert_eq!(
            unique_candidate_by_requirement(&rows, "req.c"),
            CandidateLookup::Missing
        );
        assert_eq!(
            unique_candidate_by_requirement(&rows, "req.d"),
            CandidateLookup::Unique(4)
        );
        assert_eq!(
            unique_candidate_by_requirement(&rows, "req.z"),
            CandidateLookup::Missing
        );
    }
}
