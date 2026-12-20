//! Receive source and saved Psi publications for the ordinary native driver.
// Support module for `driver::inputs`: entry points that turn source-built,
// side-table, or saved Psi publications into a `NativeProgram` and enforce
// saved-Psi policy boundaries for unsafe native borrows.

use artifacts::compile_timings::{CompileTimings, StageMeta};
use diagnostics::Diagnostic;
use provider_admission::ExecutionEngine;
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
    native_bindings: Vec<build_model::receipts::NativeBindingMaterialization>,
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
        ExecutionEngine::Native,
        &[],
        target.package_permissions,
        target.semantic_bindings,
        native_bindings,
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
pub fn prepare_side_table_source_cohort_program_with_timings(
    authorization: psi_authorization::AuthorizedTerminalArtifact,
    exclusions: &[build_model::behavior_exclusions::PublishedBehaviorExclusion],
    native_bindings: Vec<build_model::receipts::NativeBindingMaterialization>,
    publish: impl FnMut(
        semantic_vocabulary::PackageKeyIdentity,
        target::TargetProfile,
    ) -> Result<super::components::ComponentSourcePublication, Vec<Diagnostic>>,
    target: SourceNativeTarget<'_>,
    engine: ExecutionEngine,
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
                engine,
                cohort_extra_roots,
                target.package_permissions,
                target.semantic_bindings,
                native_bindings,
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
    engine: ExecutionEngine,
    cohort_extra_roots: &[semantic_vocabulary::MachineId],
    permissions: Option<declaration_scope::ProductDeclarationScope>,
    bindings: Arc<[build_providers::acceptance::AcceptedSemanticBinding]>,
    native_bindings: Vec<build_model::receipts::NativeBindingMaterialization>,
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
    let mut roots: Vec<semantic_vocabulary::MachineId> =
        match module.program_entry_contract(target_name) {
            Ok(contract) => vec![contract.entry],
            Err(_) => match module.entry {
                Some(semantic_vocabulary::TargetMachineCallable::Machine(id)) => vec![id],
                _ => Vec::new(),
            },
        };
    if let Some(metadata) = artifact.publication_metadata() {
        for export in metadata.exported_machines() {
            if export.target == target_name && !roots.contains(&export.machine) {
                roots.push(export.machine);
            }
        }
        for data in metadata.exported_data() {
            if data.target == target_name {
                for relocation in &data.relocations {
                    if !roots.contains(&relocation.target_machine) {
                        roots.push(relocation.target_machine);
                    }
                }
            }
        }
    }
    roots.extend_from_slice(cohort_extra_roots);
    let mut requested_boundaries =
        if engine == ExecutionEngine::Psi || !cohort_extra_roots.is_empty() {
            target_bound_program::NativeScopeSource::provider_exit_boundaries(module)
        } else {
            Vec::new()
        };
    if let Ok(contract) = module.program_entry_contract(target_name)
        && let Ok(schema) =
            module.service_schema(contract.schema_declaration, contract.schema_application)
    {
        let bound_slot = profile
            .entry_slot_for_boundary_schema(schema.surface.identity_text(schema.surface.trait_name))
            .unwrap_or_else(|| profile.program_entry_slot());
        if bound_slot.schema != target::ProgramEntrySchema::UefiPhysicalImage
            && let Some(arrival) = bound_slot.physical_arrival_requirement
            && let Ok(method) = schema.surface.entry_requirement(arrival)
        {
            let requirement = schema.surface.identity_text(method.requirement_identity);
            let target_prefix = format!("targets::{target_name}::");
            let matches_req = |candidate_req: &str| {
                candidate_req == requirement
                    || requirement
                        .strip_prefix(target_prefix.as_str())
                        .is_some_and(|local| candidate_req == local)
            };
            let candidates = &module.interfaces.provider_candidates;
            for choice in module
                .interfaces
                .provider_selections
                .iter()
                .filter(|choice| choice.target == target_name)
            {
                if let Ok(chosen_schema) =
                    module.service_schema(choice.schema_declaration, choice.schema_application)
                {
                    let chosen = &chosen_schema.surface;
                    if !candidates.is_empty()
                        && chosen
                            .methods
                            .iter()
                            .any(|m| matches_req(chosen.identity_text(m.requirement_identity)))
                    {
                        requested_boundaries.extend(candidates.iter().filter_map(|candidate| {
                            (candidate.provider_identity == choice.provider_identity
                                && candidate.provider_declaration.identity()
                                    == choice.provider_declaration
                                && module
                                    .identities
                                    .text(candidate.source_requirement_identity)
                                    .is_some_and(matches_req))
                            .then_some(candidate.boundary)
                        }));
                    }
                }
            }
        }
    }
    if requested_boundaries.len() > 1 {
        requested_boundaries.sort_unstable();
        requested_boundaries.dedup();
    }
    let numeric_support = profile.numeric_source_capabilities();
    let closed = psi_provider_selections::logical_reach::ProviderReach::with_identity(
        module,
        artifact.view().identity(),
    )
    .close_roots_with_numeric_support(
        target_name,
        &roots,
        &requested_boundaries,
        Some(&numeric_support),
    )?;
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
    if packages.len() > 1 {
        if !packages.is_sorted() {
            packages.sort_unstable();
        }
        packages.dedup();
    }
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
            bindings: native_bindings.into_iter().map(Ok).collect(),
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
    prepare_saved_program_with_timings(
        authorization,
        target,
        ExecutionEngine::Native,
        &[],
        &mut Default::default(),
    )
}

pub fn prepare_saved_program_with_timings(
    authorization: psi_authorization::AuthorizedTerminalArtifact,
    target: SavedProgramTarget<'_>,
    engine: ExecutionEngine,
    cohort_extra_roots: &[semantic_vocabulary::MachineId],
    timings: &mut CompileTimings,
) -> Result<crate::NativeProgram, Vec<Diagnostic>> {
    prepare_admitted_saved_program(
        authorization.into(),
        target,
        engine,
        cohort_extra_roots,
        timings,
    )
}

/// Prepare saved Psi the host admitted only for contained interpretation.
/// The result supports runtime admission alone: optimization, image emission,
/// component emission and foreign-adapter compilation refuse it.
pub fn prepare_contained_saved_program(
    contained: psi_authorization::ContainedTerminalArtifact,
    target: SavedProgramTarget<'_>,
) -> Result<crate::NativeProgram, Vec<Diagnostic>> {
    prepare_admitted_saved_program(
        contained.into(),
        target,
        ExecutionEngine::Psi,
        &[],
        &mut Default::default(),
    )
}

fn prepare_admitted_saved_program(
    authorization: psi_authorization::AdmittedTerminalArtifact,
    target: SavedProgramTarget<'_>,
    engine: ExecutionEngine,
    cohort_extra_roots: &[semantic_vocabulary::MachineId],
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
        let mut requested = target.requested_boundaries;
        if engine == ExecutionEngine::Psi {
            requested.extend(
                target_bound_program::NativeScopeSource::provider_exit_boundaries(
                    authorization.artifact().semantic_module(),
                ),
            );
        }
        provider_demand::IssuedProviderDemand::from_saved_program(
            authorization.shared_artifact(),
            target.profile,
            cohort_extra_roots,
            requested,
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
        cohort_extra_roots,
        Vec::new(),
        None,
        timings,
    )
    .map_err(Into::into)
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
    let mut roots = OrderedUniqueMachines::with_capacity(shared.exports.len());
    for export in &shared.exports {
        let path = export.declaration_path.as_str();
        let matching_data = publication.exported_object(target_name, path);
        let explicit = match &export.target {
            target::ForeignSharedLibraryExportTarget::Function { machine_id } => Some(*machine_id),
            target::ForeignSharedLibraryExportTarget::Unresolved
            | target::ForeignSharedLibraryExportTarget::Data { .. } => None,
        };
        let matching_machine = publication
            .selected_export_machine(target_name, path, explicit)
            .filter(|&machine| module.machine(machine).is_some());
        match (matching_data, matching_machine) {
            (Some(data), None) => {
                for reloc in &data.relocations {
                    roots.insert(reloc.target_machine);
                }
            }
            (None, Some(machine_id)) => {
                roots.insert(machine_id);
            }
            (Some(_), Some(_)) => {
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
    let mut roots = roots.into_vec();
    // A data-only shared library has no exported function roots, so we fall
    // back to the synthetic data anchor (or a Unit/first machine) to keep the
    // module's execution scope nonempty.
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

const ORDERED_UNIQUE_INLINE_LIMIT: usize = 16;

fn mix_machine_id(raw: u64) -> usize {
    let mut mixed = raw.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    (mixed ^ (mixed >> 31)) as usize
}

// Preserves first-seen order while avoiding heap hash-table allocation for
// <=16 unique machine IDs; spills to a power-of-two linear-probing table past
// `ORDERED_UNIQUE_INLINE_LIMIT`.
struct OrderedUniqueMachines {
    ordered: Vec<semantic_vocabulary::MachineId>,
    table: Vec<Option<u64>>, // Empty while inline; power-of-two length >= 64 once spilled.
}

impl OrderedUniqueMachines {
    fn with_capacity(capacity: usize) -> Self {
        Self {
            ordered: Vec::with_capacity(capacity),
            table: Vec::new(),
        }
    }

    fn insert_slot(slots: &mut [Option<u64>], raw: u64) -> bool {
        let mask = slots.len() - 1;
        let mut idx = mix_machine_id(raw) & mask;
        loop {
            match slots[idx] {
                Some(existing) if existing == raw => return false,
                Some(_) => idx = (idx + 1) & mask,
                None => {
                    slots[idx] = Some(raw);
                    return true;
                }
            }
        }
    }

    fn insert(&mut self, id: semantic_vocabulary::MachineId) {
        let raw = id.get();
        if self.table.is_empty() {
            if self.ordered.contains(&id) {
                return;
            }
            if self.ordered.len() < ORDERED_UNIQUE_INLINE_LIMIT {
                self.ordered.push(id);
                return;
            }
            let mut slots = vec![None; 64];
            for &existing in &self.ordered {
                let _ = Self::insert_slot(&mut slots, existing.get());
            }
            self.table = slots;
        }
        if (self.ordered.len() + 1) * 4 >= self.table.len() * 3 {
            let mut grown = vec![None; self.table.len() * 2];
            for existing in self.table.iter().flatten().copied() {
                let _ = Self::insert_slot(&mut grown, existing);
            }
            self.table = grown;
        }
        if Self::insert_slot(&mut self.table, raw) {
            self.ordered.push(id);
        }
    }

    fn into_vec(self) -> Vec<semantic_vocabulary::MachineId> {
        self.ordered
    }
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
    cohort_extra_roots: &[semantic_vocabulary::MachineId],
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
            provider_realization::bind(provider_realization::PublishedCohortApplicationBinding {
                cohort_extra_roots,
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
    use super::OrderedUniqueMachines;
    use semantic_vocabulary::MachineId;

    #[test]
    fn ordered_unique_machines_preserves_order_inline_and_spilled() {
        let mut set = OrderedUniqueMachines::with_capacity(4);
        let mut expected = Vec::new();
        for raw in (1u64..=64u64).rev() {
            let id = MachineId::new(raw).expect("non-zero machine id");
            set.insert(id);
            set.insert(id);
            expected.push(id);
        }
        // Re-inserting earlier entries must not duplicate or reorder.
        set.insert(MachineId::new(64).expect("non-zero machine id"));
        set.insert(MachineId::new(1).expect("non-zero machine id"));
        assert_eq!(set.into_vec(), expected);
    }
}
