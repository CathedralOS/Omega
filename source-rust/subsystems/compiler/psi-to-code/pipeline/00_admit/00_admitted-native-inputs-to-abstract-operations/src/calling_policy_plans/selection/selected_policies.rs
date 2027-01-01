//! Evaluate source-selected Calling policies for reached execution and independent package review.
//! A binding receipt may reuse a settled default. Each selected declaration and signature
//! executes at most once for this artifact, deployment and authorization scope.

// Support module for `calling_policy_plans`: caches evaluated source-selected calling policies per `(request_index, CallingSignatureId)` and joins them with default native plans without letting failed selections fall back silently.

use super::{CallingProgram, NativeCallingResults};
use crate::target_supply::NormalizedNativeSupply;
use calling_conventions::BoundaryCallingApplication;
use declaration_scope::PackageDeclarationScope;
use diagnostics::Diagnostic;
use semantic_vocabulary::CallingSignatureId;
use target::TargetProfile;
use terminal_psi::{CallingPolicyInstance, TerminalIdentityIndex};

fn refuse(reason: String) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(reason)
            .with_refusal_kind(diagnostics::NativeRefusalKind::CallingPolicyInvalid),
    ]
}

pub(crate) fn refuse_at_calling_declaration(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    declaration: TerminalIdentityIndex,
    reason: String,
) -> Vec<Diagnostic> {
    let mut diagnostic = Diagnostic::error(reason)
        .with_refusal_kind(diagnostics::NativeRefusalKind::CallingPolicyInvalid);
    if let Some(location) = artifact
        .publication_metadata()
        .and_then(|metadata| metadata.calling_relationship_location(declaration))
    {
        diagnostic.resolved_location = Some(diagnostics::ResolvedSourceLocation {
            package: None,
            path: std::path::PathBuf::from(location.path.as_ref()),
            line: location.line,
            column: location.column,
        });
    }
    vec![diagnostic]
}

// A request with unavailable ownership is still a selected policy request.
// Validate that roster before deciding whether a native binding has no policy.
fn calling_policy_instances(
    module: &terminal_psi::TerminalModule,
) -> Result<
    Vec<(
        terminal_psi::TerminalIdentityIndex,
        &terminal_psi::CallingPolicyInstance,
    )>,
    String,
> {
    let mut instances = Vec::new();
    for request in &module.interfaces.calling_policy_requests {
        let declaration = *request.declaration.as_ref().map_err(ToString::to_string)?;
        if module
            .identities
            .text(declaration)
            .unwrap_or_default()
            .is_empty()
        {
            return Err("selected Calling policy lost its source declaration".into());
        }
        let applications = request
            .instances
            .as_ref()
            .map_err(|reasons| reasons.join("; "))?;
        if applications.is_empty() {
            return Err("selected Calling policy has no retained application".into());
        }
        instances.extend(applications.iter().map(|instance| (declaration, instance)));
    }
    Ok(instances)
}

fn require_unselected_calling_policy(
    instances: &[(
        terminal_psi::TerminalIdentityIndex,
        &terminal_psi::CallingPolicyInstance,
    )],
    application: terminal_psi::TerminalIdentityIndex,
) -> Result<(), String> {
    if instances
        .iter()
        .any(|(_, instance)| instance.declaring_application == application)
    {
        return Err("native binding has no result from its selected Calling policy".into());
    }
    Ok(())
}

fn admit_calling_policy_providers(
    reach: &psi_provider_selections::logical_reach::ProviderReach<'_>,
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    target: &str,
    entry: terminal_psi::TargetMachineCallable,
    shared_analyses: Option<&crate::execution::CallAnalysesAccess<'_, '_>>,
    empty_providers: &mut Option<psi_provider_selections::AdmittedProviderSelections>,
) -> Result<(psi_provider_selections::AdmittedProviderSelections, bool), String> {
    use semantic_vocabulary::source_selections::CompositionMode;
    use terminal_semantics::logical_providers::LogicalRealization;
    let module = artifact.semantic_module();
    let mut selections = Vec::new();
    if module
        .interfaces
        .provider_selections
        .iter()
        .any(|row| row.target.as_ref() == target)
    {
        let selected = psi_target_layouts::terminal_target_context(artifact.view(), target);
        let selected_entry = selected
            .entry(selected.terminal_psi(), module, entry)
            .map_err(|error| format!("calling policy canonical selection: {error}"))?;
        let analyses = shared_analyses
            .and_then(|access| access.get().ok())
            .filter(|analyses| std::ptr::eq(analyses.module(), module));
        let closure = reach
            .close(
                psi_provider_selections::logical_reach::ProviderClosureRequest {
                    entry_roots: &[selected_entry],
                    analyses,
                    ..psi_provider_selections::logical_reach::ProviderClosureRequest::for_target(
                        target,
                    )
                },
            )
            .map(|outcome| outcome.closed)
            .map_err(|diagnostics| {
                diagnostics
                    .into_iter()
                    .map(|diagnostic| diagnostic.message)
                    .collect::<Vec<_>>()
                    .join("; ")
            })?;
        for provider in closure.selection().providers() {
            let name = module
                .identities
                .text(provider.choice.provider_declaration)
                .ok_or("calling policy provider lost its declaration")?;
            if provider.choice.composition_mode == CompositionMode::Independent {
                return Err(format!(
                    "calling policy provider `{name}` requires an admitted independent component"
                ));
            }
            for row in &provider.rows {
                let LogicalRealization::Checked(positions) = &row.realization else {
                    return Err(format!(
                        "calling policy provider `{name}` has no checked implementation for `{}`",
                        row.requirement
                    ));
                };
                for &position in positions {
                    let candidate = &module.interfaces.provider_candidates[position];
                    let identity = module.identities.text(candidate.provider_identity).ok_or(
                        "calling policy provider lost its checked implementation identity",
                    )?;
                    selections.push(psi_provider_selections::ProviderInstallationSelection {
                        boundary: candidate.boundary,
                        candidate: candidate.candidate,
                        provider_declaration: name.into(),
                        provider_identity: identity.into(),
                    });
                }
            }
        }
        if selections.len() > 1 {
            if !selections.is_sorted() {
                selections.sort_unstable();
            }
            selections.dedup();
        }
    }
    let has_selected_providers = !selections.is_empty();
    let providers = if !has_selected_providers {
        if let Some(empty) = empty_providers {
            empty.clone()
        } else {
            let admitted =
                psi_provider_selections::admit_provider_installation(artifact.view(), &[])
                    .map_err(|error| format!("{error:?}"))?;
            *empty_providers = Some(admitted.clone());
            admitted
        }
    } else {
        psi_provider_selections::admit_provider_installation(artifact.view(), &selections)
            .map_err(|error| format!("{error:?}"))?
    };
    Ok((providers, has_selected_providers))
}

pub(crate) struct SelectedPolicies<'program, 'artifact, 'analyses> {
    calling: &'artifact CallingProgram,
    terminal: &'program terminal_interpreter::TerminalProgram<'artifact>,
    profile: TargetProfile,
    authority: Option<&'program PackageDeclarationScope>,
    shared_analyses: Option<&'program crate::execution::CallAnalysesAccess<'analyses, 'program>>,
    requests: Vec<(TerminalIdentityIndex, &'artifact CallingPolicyInstance)>,
    provider_reach: psi_provider_selections::logical_reach::ProviderReach<'program>,
    empty_providers: Option<psi_provider_selections::AdmittedProviderSelections>, // Cached empty provider installation reused by policies that need no providers.
    evaluated: Vec<((usize, CallingSignatureId), BoundaryCallingApplication)>, // Sorted by `(request_index, signature)` for binary-search memoization.
}

impl<'program, 'artifact, 'analyses> SelectedPolicies<'program, 'artifact, 'analyses> {
    pub fn new(
        calling: &'artifact CallingProgram,
        terminal: &'program terminal_interpreter::TerminalProgram<'artifact>,
        profile: TargetProfile,
        authority: Option<&'program PackageDeclarationScope>,
        shared_analyses: Option<
            &'program crate::execution::CallAnalysesAccess<'analyses, 'program>,
        >,
    ) -> Result<Self, Vec<Diagnostic>> {
        let artifact = &calling.artifact;
        if !artifact
            .semantic_module()
            .interfaces
            .calling_policy_requests
            .is_empty()
        {
            artifact
                .publication_metadata()
                .ok_or_else(|| {
                    refuse(
                        "saved Psi lacks calling declaration owners; recompile it to publish them"
                            .into(),
                    )
                })?
                .require_calling_custody()
                .map_err(refuse)?;
        }
        Ok(Self {
            calling,
            terminal,
            profile,
            authority,
            shared_analyses,
            requests: calling_policy_instances(artifact.semantic_module()).map_err(refuse)?,
            provider_reach: psi_provider_selections::logical_reach::ProviderReach::with_shared(
                artifact.semantic_module(),
                artifact.view().identity(),
                shared_analyses
                    .filter(|access| {
                        access.for_module(artifact.semantic_module())
                            && !artifact
                                .semantic_module()
                                .interfaces
                                .calling_policy_requests
                                .is_empty()
                    })
                    .and_then(|access| access.get().ok()),
                None,
            ),
            empty_providers: None,
            evaluated: Vec::new(),
        })
    }

    pub fn plan(
        &mut self,
        bindings: &[NormalizedNativeSupply],
        extra_requirements: &[&str],
        extra_schemas: &[(TerminalIdentityIndex, TerminalIdentityIndex)],
        retained: Option<&NativeCallingResults>,
    ) -> Result<(Vec<BoundaryCallingApplication>, NativeCallingResults), Vec<Diagnostic>> {
        let calling = self.calling;
        let module = calling.artifact.semantic_module();
        let mut requirements = extra_requirements.to_vec();
        let mut schemas = extra_schemas.to_vec();
        let mut calling_applications: Vec<BoundaryCallingApplication> = Vec::new();
        let mut calling_application_by_abi: Vec<usize> = Vec::new();
        let mut pending_evaluations: Vec<(usize, CallingSignatureId)> = Vec::new();
        for supply in bindings {
            let schema = direct_boundary_bindings::DirectBoundaryLeaf::declared_schema(
                module,
                supply.boundary,
            )
            .map_err(refuse)?;
            schemas.push((schema.declaration, schema.application));
            let abi = module
                .boundary_calling_abi(supply.boundary)
                .map_err(refuse)?;
            requirements.push(
                module
                    .identities
                    .text(abi.requirement_identity)
                    .ok_or_else(|| {
                        refuse("native binding lost its original method template".into())
                    })?,
            );
        }
        if requirements.len() > 1 {
            if !requirements.is_sorted() {
                requirements.sort_unstable();
            }
            requirements.dedup();
        }
        if schemas.len() > 1 {
            if !schemas.is_sorted() {
                schemas.sort_unstable();
            }
            schemas.dedup();
        }
        let requests_by_application = if self.requests.is_empty() {
            Vec::new()
        } else {
            let mut indexed: Vec<_> = self
                .requests
                .iter()
                .enumerate()
                .map(|(index, &(_, instance))| (instance.declaring_application, index))
                .collect();
            if indexed.len() > 1 && !indexed.is_sorted_by_key(|&(application, _)| application) {
                indexed.sort_unstable_by_key(|&(application, _)| application);
            }
            indexed
        };
        for (schema_declaration, schema_application) in schemas {
            let schema = module
                .service_schema(schema_declaration, schema_application)
                .map_err(refuse)?;
            if requests_by_application.is_empty() {
                continue;
            }
            let first_request = requests_by_application
                .partition_point(|&(application, _)| application < schema_application);
            if !requests_by_application
                .get(first_request)
                .is_some_and(|&(application, _)| application == schema_application)
            {
                continue;
            }
            if !schema.surface.methods.iter().any(|method| {
                requirements
                    .binary_search(&schema.surface.identity_text(method.requirement_identity))
                    .is_ok()
            }) {
                continue;
            }
            // Nominal schema ownership and source-selection custody have different
            // identities. The retained full declaring application joins them; its
            // request still supplies the authenticated semantic source declaration.
            for &(_, index) in requests_by_application[first_request..]
                .iter()
                .take_while(|&&(application, _)| application == schema_application)
            {
                let (_, instance) = self.requests[index];
                for &signature in instance
                    .signatures
                    .as_ref()
                    .map_err(|reason| refuse(reason.to_string()))?
                {
                    let abi = module.calling_abi_signature(signature).ok_or_else(|| {
                        refuse("provider policy names an absent ABI declaration".into())
                    })?;
                    let requirement = module
                        .identities
                        .text(abi.requirement_identity)
                        .ok_or_else(|| {
                            refuse("provider ABI lost its requirement identity".into())
                        })?;
                    if requirements.binary_search(&requirement).is_err() {
                        continue;
                    }
                    pending_evaluations.push((index, signature));
                }
            }
        }
        // The registrar can install a handler without ever making an
        // ordinary outbound service call to it. Only the exact registered
        // owner and signature may request that policy's evaluation.
        if retained.is_none() {
            for registration in &module.interfaces.installed_interrupt_registrations {
                let registrar = (
                    registration.registrar_boundary,
                    &registration.registrar_application,
                );
                let handlers = registration.callbacks.iter().map(|handler| {
                    let boundary = handler
                        .boundary
                        .filter(|_| handler.entry_admitted)
                        .ok_or_else(|| {
                            refuse("installed callback lacks an admitted boundary".into())
                        })?;
                    Ok((boundary, &handler.calling_owner_application))
                });
                for entry in std::iter::once(Ok::<_, Vec<Diagnostic>>(registrar)).chain(handlers) {
                    let (boundary, owner) = entry?;
                    let abi = module.boundary_calling_abi(boundary).map_err(refuse)?;
                    let mut selected = None;
                    for (index, (_, instance)) in self.requests.iter().enumerate() {
                        if module.identities.text(instance.declaring_application)
                            != Some(owner.as_ref())
                        {
                            continue;
                        }
                        let signatures = instance
                            .signatures
                            .as_ref()
                            .map_err(|error| refuse(error.to_string()))?;
                        if signatures.contains(&abi.id) && selected.replace(index).is_some() {
                            return Err(refuse(format!(
                                "competing installed calling policies for {owner}"
                            )));
                        }
                    }
                    let index = selected.ok_or_else(|| {
                        refuse(format!(
                            "installed owner {owner} has no policy for its exact signature {:?}",
                            abi.id
                        ))
                    })?;
                    pending_evaluations.push((index, abi.id));
                }
            }
        }
        // Group pending (policy_index, signature) pairs by policy so each policy
        // pays `prepare_terminal_calling_policy` once, and execute distinct groups
        // and declarations in stable request order.
        if !pending_evaluations.is_empty() {
            let mut to_compute: Vec<(usize, CallingSignatureId)> = Vec::new();
            for &(index, signature) in &pending_evaluations {
                if self
                    .evaluated
                    .binary_search_by_key(&(index, signature), |&(key, _)| key)
                    .is_err()
                {
                    to_compute.push((index, signature));
                }
            }
            if to_compute.len() > 1 {
                to_compute.sort_unstable();
                to_compute.dedup();
            }
            let mut grouped: Vec<(usize, Vec<CallingSignatureId>)> = Vec::new();
            for (index, signature) in to_compute {
                if let Some((last_index, sigs)) = grouped.last_mut()
                    && *last_index == index
                {
                    sigs.push(signature);
                } else {
                    grouped.push((index, vec![signature]));
                }
            }
            // Deduplicate provider admission and group requests that share the
            // exact same calling policy entry so `admit_calling_policy_providers`,
            // `TerminalCallableAnalysis`, and `prepare_terminal_calling_policy`
            // each execute once per distinct policy machine.
            let mut admitted_by_entry: Vec<(
                terminal_psi::TargetMachineCallable,
                psi_provider_selections::AdmittedProviderSelections,
            )> = Vec::new();
            let mut policy_batches: Vec<(
                terminal_psi::TargetMachineCallable,
                psi_provider_selections::AdmittedProviderSelections,
                Vec<(
                    usize,
                    TerminalIdentityIndex,
                    &terminal_psi::CallingPolicyInstance,
                    Vec<CallingSignatureId>,
                    build_model::admission::AdmittedCompilerEvaluation,
                )>,
            )> = Vec::new();
            for (index, signatures) in grouped {
                let (declaration, instance) = self.requests[index];
                let artifact = &self.calling.artifact;
                let refuse_policy =
                    |reason: String| refuse_at_calling_declaration(artifact, declaration, reason);
                let requester = artifact
                    .calling_declaration_owner(artifact.view().into(), declaration)
                    .map_err(refuse_policy)?;
                let policy_entry = *instance
                    .policy
                    .as_ref()
                    .map_err(|reason| refuse_policy(reason.to_string()))?;
                let providers = if let Some((_, existing)) = admitted_by_entry
                    .iter()
                    .find(|(entry, _)| *entry == policy_entry)
                {
                    existing.clone()
                } else {
                    let (admitted, _has_selected_providers) = admit_calling_policy_providers(
                        &self.provider_reach,
                        artifact,
                        self.profile.target_name(),
                        policy_entry,
                        self.shared_analyses,
                        &mut self.empty_providers,
                    )
                    .map_err(refuse_policy)?;
                    admitted_by_entry.push((policy_entry, admitted.clone()));
                    admitted
                };
                let admission = build_model::admission::admit_compiler_evaluation(
                    artifact.view(),
                    self.profile.target_name(),
                    *instance
                        .policy_declaration
                        .as_ref()
                        .map_err(|reason| refuse_policy(reason.to_string()))?,
                    providers.clone(),
                    requester,
                    self.authority,
                )
                .map_err(refuse_policy)?;
                if let Some((_, _, entries)) = policy_batches
                    .iter_mut()
                    .find(|(entry, _, _)| *entry == policy_entry)
                {
                    entries.push((index, declaration, instance, signatures, admission));
                } else {
                    policy_batches.push((
                        policy_entry,
                        providers,
                        vec![(index, declaration, instance, signatures, admission)],
                    ));
                }
            }
            let batches =
                ordered_policy_results(&policy_batches, |(policy_entry, providers, entries)| {
                    let artifact = &self.calling.artifact;
                    let local_analysis;
                    let analysis = if let Some(shared) = self
                        .shared_analyses
                        .and_then(|access| access.get().ok())
                        .filter(|analyses| {
                            std::ptr::eq(analyses.module(), artifact.semantic_module())
                        }) {
                        local_analysis = self
                            .terminal
                            .callable_analysis_with_shared(shared, Some(providers));
                        &local_analysis
                    } else {
                        local_analysis = self.terminal.callable_analysis(Some(providers));
                        &local_analysis
                    };
                    let request_slices: Vec<(
                        TerminalIdentityIndex,
                        &[CallingSignatureId],
                        &build_model::admission::AdmittedCompilerEvaluation,
                    )> = entries
                        .iter()
                        .map(|(_, _, instance, signatures, admission)| {
                            (
                                instance.declaring_application,
                                signatures.as_slice(),
                                admission,
                            )
                        })
                        .collect();
                    let batch_results = self
                        .calling
                        .evaluate_shared_policy_requests(
                            analysis,
                            *policy_entry,
                            self.profile,
                            &request_slices,
                            &[],
                        )
                        .map_err(|(req_pos, reason)| {
                            refuse_at_calling_declaration(artifact, entries[req_pos].1, reason)
                        })?;
                    Ok::<_, Vec<Diagnostic>>(batch_results)
                })?;
            for ((_, _, entries), batch_results) in policy_batches.into_iter().zip(batches) {
                for ((index, _, _, signatures, _), results) in
                    entries.into_iter().zip(batch_results)
                {
                    for (signature, application) in signatures.into_iter().zip(results) {
                        self.evaluated.push(((index, signature), application));
                    }
                }
            }
            if self.evaluated.len() > 1 && !self.evaluated.is_sorted_by_key(|&(key, _)| key) {
                self.evaluated.sort_unstable_by_key(|&(key, _)| key);
            }
            for (index, signature) in pending_evaluations {
                let slot = self
                    .evaluated
                    .binary_search_by_key(&(index, signature), |&(key, _)| key)
                    .expect("just evaluated");
                let application = self.evaluated[slot].1.clone();
                match calling_application_by_abi.binary_search_by(|&existing_index| {
                    calling_applications[existing_index]
                        .abi
                        .cmp(&application.abi)
                }) {
                    Ok(found_position) => {
                        if calling_applications[calling_application_by_abi[found_position]]
                            != application
                        {
                            return Err(refuse(
                                "provider ABI has competing calling policy results".into(),
                            ));
                        }
                    }
                    Err(insert_position) => {
                        let next_index = calling_applications.len();
                        calling_applications.push(application);
                        calling_application_by_abi.insert(insert_position, next_index);
                    }
                }
            }
        }
        // Explicit selections remain authoritative. Only an undeclared policy uses
        // the existing native default planner; a failed or missing selected result
        // cannot silently become a default ABI.
        if !self.requests.is_empty() {
            for supply in bindings {
                let abi = direct_boundary_bindings::DirectBoundaryLeaf::declared_calling_abi(
                    module,
                    supply.boundary,
                )
                .map_err(refuse)?
                .identity(&module.identities)
                .map_err(refuse)?;
                if calling_application_by_abi
                    .binary_search_by(|&existing_index| {
                        calling_applications[existing_index].abi.cmp(&abi)
                    })
                    .is_ok()
                {
                    continue;
                }
                let schema = direct_boundary_bindings::DirectBoundaryLeaf::declared_schema(
                    module,
                    supply.boundary,
                )
                .map_err(refuse)?;
                require_unselected_calling_policy(&self.requests, schema.application)
                    .map_err(refuse)?;
            }
        }
        let settled = crate::calling_policy_plans::native_calling_results(
            self.profile,
            self.calling,
            bindings,
            &calling_applications,
            retained,
        )?;
        for application in &settled.applications {
            let first = calling_application_by_abi.partition_point(|&existing_index| {
                calling_applications[existing_index].abi < application.abi
            });
            let exists = calling_application_by_abi[first..]
                .iter()
                .take_while(|&&existing_index| {
                    calling_applications[existing_index].abi == application.abi
                })
                .any(|&existing_index| &calling_applications[existing_index] == application);
            if !exists {
                let next_index = calling_applications.len();
                calling_applications.push(application.clone());
                calling_application_by_abi.insert(first, next_index);
            }
        }
        Ok::<_, Vec<Diagnostic>>((calling_applications, settled))
    }
}

// Collect before propagating errors so scheduling never selects a later refusal.
pub(super) fn ordered_policy_results<Input: Sync, Output: Send, Error: Send>(
    inputs: &[Input],
    evaluate: impl Fn(&Input) -> Result<Output, Error> + Sync,
) -> Result<Vec<Output>, Error> {
    use worker_budget::prelude::*;
    if worker_budget::current_workers() <= 1 || inputs.len() < 2 {
        return inputs.iter().map(evaluate).collect();
    }
    inputs
        .par_iter()
        .map(&evaluate)
        .collect_vec()
        .into_iter()
        .collect()
}

#[test]
fn policy_results_and_refusals_follow_request_order() {
    for workers in [1, 16] {
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                let requests = [7, 3, 5, 2];
                assert_eq!(
                    ordered_policy_results(&requests, |&value| Ok::<_, usize>(value * 2)),
                    Ok(vec![14, 6, 10, 4])
                );
                assert_eq!(
                    ordered_policy_results(&requests, |&value| if value == 7 {
                        Ok(value)
                    } else {
                        Err(value)
                    }),
                    Err(3)
                );
            });
    }
}

#[cfg(test)]
mod tests {
    use super::{calling_policy_instances, require_unselected_calling_policy};

    #[test]
    fn unavailable_selected_calling_policy_is_not_an_absent_policy() {
        let mut module = terminal_psi::TerminalModule::declarations();
        assert!(calling_policy_instances(&module).unwrap().is_empty());
        module
            .interfaces
            .calling_policy_requests
            .push(terminal_psi::CallingPolicyRequest {
                declaration: Err("selected owner is unavailable".into()),
                display_name: "selected".into(),
                instances: Ok(Vec::new()),
            });
        assert_eq!(
            calling_policy_instances(&module).unwrap_err(),
            "selected owner is unavailable"
        );
    }
    #[test]
    fn native_default_requires_absence_of_the_exact_policy_application() {
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let declaration = identities.intern("semantic declaration");
        let selected = identities.intern("selected full application");
        let other = identities.intern("another full application");
        let mut module = terminal_psi::TerminalModule::declarations();
        module.identities = identities.build();
        require_unselected_calling_policy(&calling_policy_instances(&module).unwrap(), selected)
            .unwrap();
        module
            .interfaces
            .calling_policy_requests
            .push(terminal_psi::CallingPolicyRequest {
                declaration: Ok(declaration),
                display_name: "selected".into(),
                instances: Ok(vec![terminal_psi::CallingPolicyInstance {
                    declaring_application: selected,
                    policy_declaration: Err("unavailable policy declaration".into()),
                    policy: Err("unavailable policy body".into()),
                    signatures: Err("missing evaluated Calling result".into()),
                }]),
            });
        let instances = calling_policy_instances(&module).unwrap();
        assert_eq!(
            require_unselected_calling_policy(&instances, selected).unwrap_err(),
            "native binding has no result from its selected Calling policy"
        );
        require_unselected_calling_policy(&instances, other).unwrap();
    }
}
