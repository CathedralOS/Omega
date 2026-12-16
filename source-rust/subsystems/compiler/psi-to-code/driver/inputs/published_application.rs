//! Receive source and saved Psi publications for the ordinary native driver.
use artifacts::compile_timings::{CompileTimings, StageMeta};
use diagnostics::Diagnostic;
use provider_realization::NativeApplicationSettings;
use std::sync::Arc;

/// A saved publication carries its declaration custody, not the source
/// Build's grants for each selected Product dependency.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ProductPolicySource {
    SourceBuild,
    SavedPsi,
}

impl ProductPolicySource {
    pub(crate) fn admit_native_emission(
        self,
        artifact: &terminal_codec::CanonicalTerminalArtifact,
        reached: &[semantic_vocabulary::MachineId],
    ) -> Result<(), Vec<Diagnostic>> {
        if self == Self::SourceBuild {
            return Ok(());
        }
        let module = artifact.semantic_module();
        for &machine in reached {
            let body = module.machine(machine).ok_or_else(|| {
                vec![
                    Diagnostic::error("native reach names a missing Psi machine")
                        .with_refusal_kind(diagnostics::NativeRefusalKind::SavedPsiPolicyMissing),
                ]
            })?;
            for operation in body.operations() {
                let Some((name, atoms)) =
                    terminal_semantics::storage::native_borrows::required_authority(
                        module, operation,
                    )
                    .map_err(|reason| {
                        vec![Diagnostic::error(reason).with_refusal_kind(
                            diagnostics::NativeRefusalKind::SavedPsiPolicyMissing,
                        )]
                    })?
                else {
                    continue;
                };
                let reach = std::iter::once("Unsafe")
                    .chain(atoms.iter().map(|atom| atom.name()))
                    .collect::<Vec<_>>()
                    .join(" + ");
                let caller = artifact
                    .publication_metadata()
                    .map(|metadata| metadata.machine_provenance().label(machine))
                    .unwrap_or_else(|| format!("Psi machine {machine}"));
                return Err(vec![
                    Diagnostic::error(format!(
                        "saved Psi has no source Build policy for {name} ({reach}) in {caller}; build the original source Product to check its unsafe grants and dependency ceilings"
                    ))
                    .with_refusal_kind(diagnostics::NativeRefusalKind::SavedPsiPolicyMissing),
                ]);
            }
        }
        Ok(())
    }
}

/// Target, permissions and installations explicitly supplied by the receiving host.
pub struct SavedProgramTarget<'a> {
    pub profile: target::TargetProfile,
    pub requested_boundaries: Vec<semantic_vocabulary::BoundaryMachineId>,
    pub installation: host_provider_inputs::TargetProviderInstallation,
    pub application: target::NativeApplicationMetadata,
    pub optimizations: &'a optimization_core::OptimizationSelections,
    pub behavior_exclusions: &'a [build_model::behavior_exclusions::PublishedBehaviorExclusion],
    pub x86_features: target::X86FeatureSet,
    pub x86_scalar_fma_provider: Option<target::AdmittedX86ScalarFmaProvider>,
}

pub struct SourceNativeTarget<'a> {
    pub profile: target::TargetProfile,
    pub settings: NativeApplicationSettings<'a>,
    /// Receiving execution in an isolated domain supplies only these physical classes
    /// and has no ambient foreign-call adapter.
    pub isolated_execution_grant: Option<provider_admission::IsolatedExecutionGrant>,
    pub package_permissions: Option<declaration_scope::ProductDeclarationScope>,
    pub semantic_bindings: Arc<[build_providers::acceptance::AcceptedSemanticBinding]>,
    pub installation_assumptions: Vec<installation_conditions::InstallationEnvironmentAssumption>,
}

pub fn prepare_source_program_with_timings(
    authorization: psi_authorization::AuthorizedTerminalArtifact,
    publication: provider_demand::PublishedTargetProviders,
    exclusions: &[build_model::behavior_exclusions::PublishedBehaviorExclusion],
    publish: impl FnMut(
        semantic_vocabulary::PackageKeyIdentity,
        target::TargetProfile,
    ) -> Result<super::components::ComponentSourcePublication, Vec<Diagnostic>>,
    target: SourceNativeTarget<'_>,
    timings: &mut CompileTimings,
    receive: impl FnOnce(&crate::NativeProgram) -> Result<(), Vec<Diagnostic>>,
) -> Result<crate::NativeProgram, provider_realization::TargetPreparationError> {
    prepare_source_cohort_program_with_timings(
        authorization,
        publication,
        exclusions,
        publish,
        target,
        &[],
        timings,
        receive,
    )
}

pub fn prepare_source_cohort_program_with_timings(
    authorization: psi_authorization::AuthorizedTerminalArtifact,
    publication: provider_demand::PublishedTargetProviders,
    exclusions: &[build_model::behavior_exclusions::PublishedBehaviorExclusion],
    publish: impl FnMut(
        semantic_vocabulary::PackageKeyIdentity,
        target::TargetProfile,
    ) -> Result<super::components::ComponentSourcePublication, Vec<Diagnostic>>,
    target: SourceNativeTarget<'_>,
    cohort_extra_roots: &[semantic_vocabulary::MachineId],
    timings: &mut CompileTimings,
    receive: impl FnOnce(&crate::NativeProgram) -> Result<(), Vec<Diagnostic>>,
) -> Result<crate::NativeProgram, provider_realization::TargetPreparationError> {
    let packages = publication.independent_packages().map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::ComponentSupplyInvalid),
        ]
    })?;
    let issued = timings.record_result(
        StageMeta::new("Native 00 demand", "PublishedPsi", "IssuedDemand"),
        || {
            source_demand(
                &authorization,
                publication,
                target.profile,
                target.package_permissions,
                target.semantic_bindings,
            )
        },
    )?;
    let supplied = super::components::verify(packages, target.profile, publish)?;
    let descriptions = supplied
        .iter()
        .map(|(package, supplier)| (*package, Arc::clone(&supplier.component)))
        .collect();
    let psi_bytes = timings
        .is_enabled()
        .then(|| authorization.artifact().semantic_bytes().len() as u64);
    let psi_ops = timings
        .is_enabled()
        .then(|| authorization.artifact().semantic_module().operation_count());
    let (terminal, permissions) = timings.record_result_counted(
        StageMeta::new("Native 01 binding", "IssuedDemand", "BoundProgram"),
        || {
            if cohort_extra_roots.is_empty() {
                provider_realization::bind(provider_realization::PublishedApplicationBinding {
                    authorization: authorization.into(),
                    demand: issued,
                    settings: target.settings,
                    components: descriptions,
                    behavior_exclusions: exclusions,
                })
            } else {
                provider_realization::bind(
                    provider_realization::PublishedCohortApplicationBinding {
                        authorization: authorization.into(),
                        demand: issued,
                        settings: target.settings,
                        components: descriptions,
                        behavior_exclusions: exclusions,
                        cohort_extra_roots,
                    },
                )
            }
        },
        |result| {
            let input = psi_bytes.unwrap_or(0);
            match result {
                Ok(_) => artifacts::compile_timings::BoundaryCounts::new(
                    input,
                    "psi_bytes",
                    psi_ops.unwrap_or(0),
                    "psi_ops",
                ),
                Err(_) => artifacts::compile_timings::BoundaryCounts::input(input, "psi_bytes"),
            }
        },
    )?;
    let program = crate::NativeProgram {
        terminal,
        policy_source: ProductPolicySource::SourceBuild,
        suppliers: supplied,
        permissions,
        terminal_authority_policy: None,
        terminal_authority_permission_policy: None,
        isolated_execution_grant: target.isolated_execution_grant,
        installation_assumptions: target.installation_assumptions,
    };
    receive(&program)?;
    Ok(program)
}

/// Determine the checked target supply for a package, including an entryless library.
/// Selecting providers does not require a process-entry ABI.
pub fn review_source_providers(
    authorization: psi_authorization::AuthorizedTerminalArtifact,
    publication: provider_demand::PublishedTargetProviders,
    target: SourceNativeTarget<'_>,
    components: impl IntoIterator<
        Item = (
            semantic_vocabulary::PackageKeyIdentity,
            Arc<component_description::VerifiedComponent>,
        ),
    >,
    package: semantic_vocabulary::PackageKeyIdentity,
) -> Result<
    (
        provider_realization::SelectedProviderResult,
        Option<Vec<u8>>,
    ),
    Vec<Diagnostic>,
> {
    let issued = source_demand(
        &authorization,
        publication,
        target.profile,
        target.package_permissions,
        target.semantic_bindings,
    )?;
    let selected = provider_realization::bind(provider_realization::PublishedProviderSelection {
        authorization: authorization.into(),
        demand: issued,
        components: components.into_iter().collect(),
    })?;
    let artifact = selected.published_authorization().shared_artifact();
    let interfaces = &artifact.semantic_module().interfaces;
    let needs_description = !interfaces.provider_exports.is_empty()
        || interfaces
            .provider_candidates
            .iter()
            .any(|candidate| candidate.source_candidate_package_identity == Some(package));
    let description = if needs_description {
        Some(
            native_artifact::describe_portable_component(artifact, selected.plans()).map_err(
                |error| {
                    vec![Diagnostic::error(error.to_string()).with_refusal_kind(
                        diagnostics::NativeRefusalKind::NativeInputAdmissionFailed,
                    )]
                },
            )?,
        )
    } else {
        None
    };
    Ok((selected.result().clone(), description))
}

/// Determine the checked target supply for a side-table-compiled package directly
/// from its authorized `PublishedPsi` without legacy `PublishedTargetProviders`
/// or `TypedTrees`.
pub fn review_side_table_providers(
    authorization: psi_authorization::AuthorizedTerminalArtifact,
    target: SourceNativeTarget<'_>,
    components: impl IntoIterator<
        Item = (
            semantic_vocabulary::PackageKeyIdentity,
            Arc<component_description::VerifiedComponent>,
        ),
    >,
    package: semantic_vocabulary::PackageKeyIdentity,
) -> Result<
    (
        provider_realization::SelectedProviderResult,
        Option<Vec<u8>>,
    ),
    Vec<Diagnostic>,
> {
    let (issued, _) = side_table_demand(
        &authorization,
        target.profile,
        target.package_permissions,
        target.semantic_bindings,
    )?;
    let selected = provider_realization::bind(provider_realization::PublishedProviderSelection {
        authorization: authorization.into(),
        demand: issued,
        components: components.into_iter().collect(),
    })?;
    let artifact = selected.published_authorization().shared_artifact();
    let interfaces = &artifact.semantic_module().interfaces;
    let needs_description = !interfaces.provider_exports.is_empty()
        || interfaces
            .provider_candidates
            .iter()
            .any(|candidate| candidate.source_candidate_package_identity == Some(package));
    let description = if needs_description {
        Some(
            native_artifact::describe_portable_component(artifact, selected.plans()).map_err(
                |error| {
                    vec![Diagnostic::error(error.to_string()).with_refusal_kind(
                        diagnostics::NativeRefusalKind::NativeInputAdmissionFailed,
                    )]
                },
            )?,
        )
    } else {
        None
    };
    Ok((selected.result().clone(), description))
}

/// Prepare a native program directly from an authorized side-table `PublishedPsi`
/// artifact, supporting independent component suppliers (`external_providers`),
/// `package_permissions`, `semantic_bindings`, `isolated_execution_grant`, and
/// `installation_assumptions` under `ProductPolicySource::SourceBuild`.
#[allow(clippy::too_many_arguments)]
pub fn prepare_side_table_source_cohort_program_with_timings(
    authorization: psi_authorization::AuthorizedTerminalArtifact,
    exclusions: &[build_model::behavior_exclusions::PublishedBehaviorExclusion],
    publish: impl FnMut(
        semantic_vocabulary::PackageKeyIdentity,
        target::TargetProfile,
    ) -> Result<super::components::ComponentSourcePublication, Vec<Diagnostic>>,
    target: SourceNativeTarget<'_>,
    cohort_extra_roots: &[semantic_vocabulary::MachineId],
    timings: &mut CompileTimings,
    receive: impl FnOnce(&crate::NativeProgram) -> Result<(), Vec<Diagnostic>>,
) -> Result<crate::NativeProgram, provider_realization::TargetPreparationError> {
    let (issued, packages) = timings.record_result(
        StageMeta::new("Native 00 demand", "PublishedPsi", "IssuedDemand"),
        || {
            side_table_demand(
                &authorization,
                target.profile,
                target.package_permissions,
                target.semantic_bindings,
            )
        },
    )?;
    let supplied = super::components::verify(packages, target.profile, publish)?;
    let descriptions = supplied
        .iter()
        .map(|(package, supplier)| (*package, Arc::clone(&supplier.component)))
        .collect();
    let psi_bytes = timings
        .is_enabled()
        .then(|| authorization.artifact().semantic_bytes().len() as u64);
    let psi_ops = timings
        .is_enabled()
        .then(|| authorization.artifact().semantic_module().operation_count());
    let (terminal, permissions) = timings.record_result_counted(
        StageMeta::new("Native 01 binding", "IssuedDemand", "BoundProgram"),
        || {
            if cohort_extra_roots.is_empty() {
                provider_realization::bind(provider_realization::PublishedApplicationBinding {
                    authorization: authorization.into(),
                    demand: issued,
                    settings: target.settings,
                    components: descriptions,
                    behavior_exclusions: exclusions,
                })
            } else {
                provider_realization::bind(
                    provider_realization::PublishedCohortApplicationBinding {
                        authorization: authorization.into(),
                        demand: issued,
                        settings: target.settings,
                        components: descriptions,
                        behavior_exclusions: exclusions,
                        cohort_extra_roots,
                    },
                )
            }
        },
        |result| {
            let input = psi_bytes.unwrap_or(0);
            match result {
                Ok(_) => artifacts::compile_timings::BoundaryCounts::new(
                    input,
                    "psi_bytes",
                    psi_ops.unwrap_or(0),
                    "psi_ops",
                ),
                Err(_) => artifacts::compile_timings::BoundaryCounts::input(input, "psi_bytes"),
            }
        },
    )?;
    let program = crate::NativeProgram {
        terminal,
        policy_source: ProductPolicySource::SourceBuild,
        suppliers: supplied,
        permissions,
        terminal_authority_policy: None,
        terminal_authority_permission_policy: None,
        isolated_execution_grant: target.isolated_execution_grant,
        installation_assumptions: target.installation_assumptions,
    };
    receive(&program)?;
    Ok(program)
}

fn side_table_demand(
    authorization: &psi_authorization::AuthorizedTerminalArtifact,
    profile: target::TargetProfile,
    permissions: Option<declaration_scope::ProductDeclarationScope>,
    bindings: Arc<[build_providers::acceptance::AcceptedSemanticBinding]>,
) -> Result<
    (
        provider_demand::IssuedProviderDemand<terminal_codec::TerminalArtifactIdentity>,
        Vec<semantic_vocabulary::PackageKeyIdentity>,
    ),
    Vec<Diagnostic>,
> {
    let artifact = authorization.shared_artifact();
    let module = artifact.semantic_module();
    let target_name = profile.target_name();
    let roots: Vec<semantic_vocabulary::MachineId> =
        match module.program_entry_contract(target_name) {
            Ok(contract) => vec![contract.entry],
            Err(_) => match module.entry {
                Some(semantic_vocabulary::TargetMachineCallable::Machine(id)) => vec![id],
                _ => Vec::new(),
            },
        };
    let numeric_support = profile.numeric_source_capabilities();
    let closed = psi_provider_selections::logical_reach::ProviderReach::with_identity(
        module,
        artifact.view().identity(),
    )
    .close_roots_with_numeric_support(target_name, &roots, &[], Some(&numeric_support))?;
    let mut packages: Vec<semantic_vocabulary::PackageKeyIdentity> = closed
        .selection()
        .providers()
        .iter()
        .filter(|provider| {
            provider.choice.composition_mode
                == semantic_vocabulary::source_selections::CompositionMode::Independent
        })
        .map(|provider| {
            provider.choice.provider_package.ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "separately compiled supplier needs a package-owned provider",
                    )
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ComponentSupplyInvalid),
                ]
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    packages.sort_unstable();
    packages.dedup();
    let (logical, bodies) = closed.into_parts();
    let requirements = logical.requirements();
    let mut labels = Vec::with_capacity(requirements.len());
    for id in requirements {
        if let Some(boundary) = module.boundary_machine(*id)
            && let Some(text) = module.identities.text(boundary.identity)
        {
            labels.push((*id, text.to_owned()));
        }
    }
    let has_bound_applications = artifact
        .publication_metadata()
        .is_some_and(|metadata| metadata.has_bound_applications());
    let origins = host_provider_inputs::ProviderExecutionOrigins::from_inputs(
        Arc::clone(artifact),
        profile,
        host_provider_inputs::ProviderInstallationInputs {
            bindings: Vec::new(),
            package_permissions: permissions,
            semantic_bindings: bindings,
        },
    );
    let issued = provider_demand::IssuedProviderDemand::issue(
        artifact.manifest().identity(),
        provider_demand::ProviderDemandInputs::Target {
            profile,
            logical,
            has_bound_applications,
            bodies,
            labels,
            origins,
            review: None,
        },
    );
    Ok((issued, packages))
}

fn source_demand(
    authorization: &psi_authorization::AuthorizedTerminalArtifact,
    publication: provider_demand::PublishedTargetProviders,
    profile: target::TargetProfile,
    permissions: Option<declaration_scope::ProductDeclarationScope>,
    bindings: Arc<[build_providers::acceptance::AcceptedSemanticBinding]>,
) -> Result<
    provider_demand::IssuedProviderDemand<terminal_codec::TerminalArtifactIdentity>,
    Vec<Diagnostic>,
> {
    let artifact = authorization.shared_artifact();
    let demand = publication.receive(artifact, profile.target_name())?;
    provider_demand::IssuedProviderDemand::from_publication(
        artifact.manifest().identity(),
        Arc::clone(artifact),
        Some(profile),
        demand,
        permissions,
        bindings,
    )
}

pub fn prepare_saved_program(
    authorization: psi_authorization::AuthorizedTerminalArtifact,
    target: SavedProgramTarget<'_>,
) -> Result<crate::NativeProgram, Vec<Diagnostic>> {
    prepare_saved_program_with_timings(authorization, target, &mut Default::default())
}

pub fn prepare_saved_program_with_timings(
    authorization: psi_authorization::AuthorizedTerminalArtifact,
    target: SavedProgramTarget<'_>,
    timings: &mut CompileTimings,
) -> Result<crate::NativeProgram, Vec<Diagnostic>> {
    prepare_admitted_saved_program(authorization.into(), target, timings)
}

/// Prepare saved Psi the host admitted only for contained interpretation.
/// The result supports runtime admission alone: optimization, image emission,
/// component emission and foreign-adapter compilation refuse it.
pub fn prepare_contained_saved_program(
    contained: psi_authorization::ContainedTerminalArtifact,
    target: SavedProgramTarget<'_>,
) -> Result<crate::NativeProgram, Vec<Diagnostic>> {
    prepare_admitted_saved_program(contained.into(), target, &mut Default::default())
}

fn prepare_admitted_saved_program(
    authorization: psi_authorization::AdmittedTerminalArtifact,
    target: SavedProgramTarget<'_>,
    timings: &mut CompileTimings,
) -> Result<crate::NativeProgram, Vec<Diagnostic>> {
    let issued = if let Some(shared) = target.application.foreign_shared_library.as_ref() {
        let roots = resolve_saved_shared_library_roots(
            authorization.shared_artifact(),
            target.profile,
            shared,
        )?;
        provider_demand::IssuedProviderDemand::from_saved_shared_library(
            authorization.shared_artifact(),
            target.profile,
            &roots,
            target.requested_boundaries,
            target.installation,
        )?
    } else {
        provider_demand::IssuedProviderDemand::from_saved_program(
            authorization.shared_artifact(),
            target.profile,
            target.requested_boundaries,
            target.installation,
        )?
    };
    prepare_issued_program(
        authorization,
        ProductPolicySource::SavedPsi,
        issued,
        Default::default(),
        NativeApplicationSettings {
            application: target.application,
            optimizations: target.optimizations,
            x86_features: target.x86_features,
            x86_scalar_fma_provider: target.x86_scalar_fma_provider,
        },
        target.behavior_exclusions,
        Vec::new(),
        None,
        timings,
    )
    .map_err(Into::into)
}

fn strip_module_qualifier_prefix(path: &str) -> &str {
    path.strip_prefix('|')
        .and_then(|rest| rest.split_once("|::").map(|(_, tail)| tail))
        .unwrap_or(path)
}

fn resolve_saved_shared_library_roots(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    profile: target::TargetProfile,
    shared: &target::ForeignSharedLibraryRequest,
) -> Result<Vec<semantic_vocabulary::MachineId>, Vec<Diagnostic>> {
    let refuse = |reason: String| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
        ]
    };
    let publication = artifact.publication_metadata().ok_or_else(|| {
        refuse("saved Psi lacks entry declaration owners; recompile it to publish them".into())
    })?;
    let module = artifact.semantic_module();
    let provenance = publication.machine_provenance();
    let target_name = profile.target_name();
    let mut roots = Vec::with_capacity(shared.exports.len());
    let mut matching_data = Vec::new();
    let mut exact = Vec::new();
    let mut by_leaf = Vec::new();
    for export in &shared.exports {
        let path = export.declaration_path.as_str();
        let lookup_path = strip_module_qualifier_prefix(path);
        let leaf = lookup_path.rsplit("::").next().unwrap_or(lookup_path);
        let path_has_separator = path.contains("::");
        let allow_leaf = !lookup_path.contains("::");
        matching_data.clear();
        for row in publication.exported_data() {
            if row.target == target_name
                && (row.declaration_path == path
                    || (!path_has_separator
                        && row.declaration_path.rsplit("::").next() == Some(leaf)))
            {
                matching_data.push(row);
            }
        }
        exact.clear();
        by_leaf.clear();
        for machine in &module.machines {
            let Some(name) = provenance.exact_name(machine.id) else {
                continue;
            };
            if name == path || name == lookup_path {
                exact.push(machine.id);
            } else if allow_leaf && exact.is_empty() && name.rsplit("::").next() == Some(leaf) {
                by_leaf.push(machine.id);
            }
        }
        let matching_machines = if !exact.is_empty() {
            exact.as_slice()
        } else {
            by_leaf.as_slice()
        };
        match (matching_data.as_slice(), matching_machines) {
            ([data], []) => {
                for reloc in &data.relocations {
                    if !roots.contains(&reloc.target_machine) {
                        roots.push(reloc.target_machine);
                    }
                }
            }
            ([], [machine_id]) => {
                if !roots.contains(machine_id) {
                    roots.push(*machine_id);
                }
            }
            ([_, ..], [_, ..]) => {
                return Err(refuse(format!(
                    "shared library export `{path}` matches both a lowered machine and a data object for target `{target_name}`"
                )));
            }
            _ => {
                return Err(refuse(format!(
                    "shared library export `{path}` did not resolve to one lowered machine or data object for target `{target_name}`"
                )));
            }
        }
    }
    if roots.is_empty() && !shared.exports.is_empty() {
        let anchor = module
            .machines
            .iter()
            .find(|machine| {
                provenance
                    .exact_name(machine.id)
                    .is_some_and(|name| name == "@foreign-shared-library-data-anchor")
            })
            .or_else(|| {
                module.machines.iter().find(|machine| {
                    machine.parameters.is_empty()
                        && machine.structural_parameters.is_empty()
                        && machine.result == terminal_psi::TerminalMachineResult::Unit
                })
            })
            .or_else(|| module.machines.first());
        if let Some(machine) = anchor {
            roots.push(machine.id);
        }
    }
    Ok(roots)
}

/// Admit an issued target demand against its authorized Psi, then use its selected
/// providers and application settings to prepare one native invocation.
fn prepare_issued_program<Publisher>(
    authorization: psi_authorization::AdmittedTerminalArtifact,
    policy_source: ProductPolicySource,
    issued: provider_demand::IssuedProviderDemand<Publisher>,
    components: super::components::VerifiedSuppliers,
    settings: NativeApplicationSettings<'_>,
    behavior_exclusions: &[build_model::behavior_exclusions::PublishedBehaviorExclusion],
    installation_assumptions: Vec<installation_conditions::InstallationEnvironmentAssumption>,
    isolated_execution_grant: Option<provider_admission::IsolatedExecutionGrant>,
    timings: &mut CompileTimings,
) -> Result<crate::NativeProgram, provider_realization::TargetPreparationError> {
    let psi_bytes = timings
        .is_enabled()
        .then(|| authorization.artifact().semantic_bytes().len() as u64);
    let psi_ops = timings
        .is_enabled()
        .then(|| authorization.artifact().semantic_module().operation_count());
    let descriptions = components
        .iter()
        .map(|(package, supplier)| (*package, Arc::clone(&supplier.component)))
        .collect();
    let (terminal, permissions) = timings.record_result_counted(
        StageMeta::new("Native 01 binding", "IssuedDemand", "BoundProgram"),
        || {
            provider_realization::bind(provider_realization::PublishedApplicationBinding {
                authorization,
                demand: issued,
                settings,
                components: descriptions,
                behavior_exclusions,
            })
        },
        |result| {
            let input = psi_bytes.unwrap_or(0);
            match result {
                Ok(_) => artifacts::compile_timings::BoundaryCounts::new(
                    input,
                    "psi_bytes",
                    psi_ops.unwrap_or(0),
                    "psi_ops",
                ),
                Err(_) => artifacts::compile_timings::BoundaryCounts::input(input, "psi_bytes"),
            }
        },
    )?;
    Ok(crate::NativeProgram {
        terminal,
        policy_source,
        suppliers: components,
        permissions,
        terminal_authority_policy: None,
        terminal_authority_permission_policy: None,
        isolated_execution_grant,
        installation_assumptions,
    })
}

#[cfg(test)]
mod tests {
    use super::strip_module_qualifier_prefix;

    #[test]
    fn strip_module_qualifier_prefix_handles_qualified_and_plain_paths() {
        assert_eq!(strip_module_qualifier_prefix("|math|::add"), "add");
        assert_eq!(
            strip_module_qualifier_prefix("|pkg|::nested::fn"),
            "nested::fn"
        );
        assert_eq!(
            strip_module_qualifier_prefix("plain::entry"),
            "plain::entry"
        );
        assert_eq!(strip_module_qualifier_prefix("|unclosed"), "|unclosed");
    }
}
