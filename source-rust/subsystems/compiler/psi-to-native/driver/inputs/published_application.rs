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

/// Receive the ordinary source publisher's target-bound program and Build choices.
pub fn prepare_source_program(
    authorization: psi_authorization::AuthorizedTerminalArtifact,
    publication: provider_demand::PublishedTargetProviders,
    exclusions: &[build_model::behavior_exclusions::PublishedBehaviorExclusion],
    publish: impl FnMut(
        semantic_vocabulary::PackageKeyIdentity,
        target::TargetProfile,
    ) -> Result<super::components::ComponentSourcePublication, Vec<Diagnostic>>,
    target: SourceNativeTarget<'_>,
    receive: impl FnOnce(&crate::NativeProgram) -> Result<(), Vec<Diagnostic>>,
) -> Result<crate::NativeProgram, Vec<Diagnostic>> {
    prepare_source_program_with_timings(
        authorization,
        publication,
        exclusions,
        publish,
        target,
        &mut Default::default(),
        receive,
    )
    .map_err(Into::into)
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
    let program = prepare_issued_program(
        authorization.into(),
        ProductPolicySource::SourceBuild,
        issued,
        supplied,
        target.settings,
        exclusions,
        target.installation_assumptions,
        target.isolated_execution_grant,
        timings,
    )?;
    receive(&program)?;
    Ok(program)
}

/// Determine the checked target supply for a package, including an entryless library.
/// Selecting providers does not require a process-entry ABI.
pub fn review_source_providers(
    authorization: psi_authorization::AuthorizedTerminalArtifact,
    publication: provider_demand::PublishedTargetProviders,
    target: SourceNativeTarget<'_>,
    components: std::collections::BTreeMap<
        semantic_vocabulary::PackageKeyIdentity,
        Arc<component_description::VerifiedComponent>,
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
    let admitted = native_inputs::admit(authorization.into(), issued).map_err(|error| {
        vec![
            Diagnostic::error(error.to_string())
                .with_refusal_kind(diagnostics::NativeRefusalKind::NativeInputAdmissionFailed),
        ]
    })?;
    let selected = provider_realization::bind(provider_realization::PublishedProviderSelection {
        demand: admitted,
        components,
    })?;
    let artifact = selected.published_authorization().shared_artifact();
    let interfaces = &artifact.semantic_module().interfaces;
    let has_candidates = interfaces
        .provider_candidates
        .iter()
        .any(|candidate| candidate.source_candidate_package_identity == Some(package));
    // An explicit export promises a loadable record even when no consumer
    // selected this package. Only the older candidate-only publication is optional.
    let description = if !interfaces.provider_exports.is_empty() {
        Some(
            native_artifact::describe_portable_component(artifact, selected.plans()).map_err(
                |error| {
                    vec![Diagnostic::error(error.to_string()).with_refusal_kind(
                        diagnostics::NativeRefusalKind::NativeInputAdmissionFailed,
                    )]
                },
            )?,
        )
    } else if has_candidates {
        native_artifact::describe_portable_component(artifact, selected.plans()).ok()
    } else {
        None
    };
    Ok((selected.result().clone(), description))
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
    let issued = provider_demand::IssuedProviderDemand::from_saved_program(
        authorization.shared_artifact(),
        target.profile,
        target.requested_boundaries,
        target.installation,
    )?;
    prepare_issued_program(
        authorization,
        ProductPolicySource::SavedPsi,
        issued,
        Default::default(),
        NativeApplicationSettings {
            application: target.application,
            optimizations: target.optimizations,
            x86_scalar_fma_provider: target.x86_scalar_fma_provider,
        },
        target.behavior_exclusions,
        Vec::new(),
        None,
        timings,
    )
    .map_err(Into::into)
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
    let admitted = timings
        .record_result(
            StageMeta::new(
                "Native 00 admission",
                "IssuedDemand",
                "AdmittedNativeInputs",
            ),
            || native_inputs::admit(authorization, issued),
        )
        .map_err(|error| {
            vec![
                Diagnostic::error(error.to_string())
                    .with_refusal_kind(diagnostics::NativeRefusalKind::NativeInputAdmissionFailed),
            ]
        })?;
    let descriptions = components
        .iter()
        .map(|(&package, supplier)| (package, Arc::clone(&supplier.component)))
        .collect();
    let (terminal, permissions) = timings.record_result(
        StageMeta::new("Native 01 binding", "AdmittedNativeInputs", "BoundProgram"),
        || {
            provider_realization::bind(provider_realization::PublishedApplicationBinding {
                demand: admitted,
                settings,
                components: descriptions,
                behavior_exclusions,
            })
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
