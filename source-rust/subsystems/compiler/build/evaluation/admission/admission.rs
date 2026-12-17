// Pre-effect semantic and package admission for the `Build` program (`checking`,
// `program`, `provider_execution`).

pub(crate) mod checking;
pub(crate) mod provider_execution;

/*
Bind the exact accepted invocation source and selected Build entry to the actual
host filesystem scope before authored code runs. The source-owned selection,
structural protocol rows and independently admitted host grants each retain
separate authority; an old checked result cannot replace any of them.
*/

use build_model::accounting::BuildEvaluationSponsor;
#[cfg(feature = "legacy-typed-trees")]
use declaration_scope::DeclarationSelectionAuthority;
#[cfg(feature = "legacy-typed-trees")]
use diagnostics::Diagnostic;
use package_compilation::BuildMachineFilesystemScope;
#[cfg(feature = "legacy-typed-trees")]
use package_compilation::build_declarations::DependencyPurpose;
use package_compilation::build_execution::RestrictedBuildRequest;
use package_compilation::build_execution::SelectedBuildMachine;
#[cfg(feature = "legacy-typed-trees")]
use package_compilation::build_execution::admit_build_machine_with_timings;
#[cfg(feature = "legacy-typed-trees")]
use psi_authorization::selection_questions::SelectionAuthorities;
#[cfg(feature = "legacy-typed-trees")]
use symbols::SymbolHandle;

#[cfg(feature = "legacy-typed-trees")]
#[must_use = "an admitted build program must prepare its execution"]
pub(crate) struct AdmittedBuildProgram {
    pub(crate) network: package_compilation::build_execution::BuildNetworkInvocation,
    pub(crate) programs:
        std::sync::Arc<crate::build_execution::host::programs::ProgramInstallation>,
    pub(crate) prepared: std::sync::Arc<source_compiler::publication::AcceptedTerminalSource>,
    pub(crate) produced: std::sync::Arc<source_compiler::publication::ProducedTerminalProgram>,
    pub(crate) providers: provider_execution::BuildProviderInstallation,
    pub(crate) machine: SelectedBuildMachine,
    pub(crate) filesystem_scope: BuildMachineFilesystemScope,
    pub(crate) evaluation_sponsor: Option<BuildEvaluationSponsor>,
    pub(crate) execution_profile: Option<target::TargetProfile>,
    pub(crate) artifact_only: bool, // Validated `Build::artifact_only(builder)` modifier: publishes retained outputs only, forbids executable roots/providers, and requires at least one required output.
    pub(crate) default_source: bool,
    pub(crate) default_sources:
        Option<std::sync::Arc<package_compilation::PackageCompilationSourceInputs>>,
}

#[cfg_attr(not(feature = "legacy-typed-trees"), allow(dead_code))]
#[cfg(feature = "legacy-typed-trees")]
impl AdmittedBuildProgram {
    pub fn restricted_build_requests(&self) -> Vec<RestrictedBuildRequest> {
        let mut requests = self.filesystem_scope.restricted_build_requests(
            self.evaluation_sponsor.as_ref(),
            self.artifact_only,
            &self.machine.execution_mode,
        );
        let bounds = package_compilation::build_execution::RestrictedBuildBounds::from_retained(
            None,
            self.evaluation_sponsor
                .as_ref()
                .map(BuildEvaluationSponsor::limits),
            self.filesystem_scope.required_outputs().to_vec(),
            self.artifact_only,
        );
        requests.extend(self.programs.requests(&bounds, self.execution_profile));
        for call in &self.providers.network {
            requests.push(RestrictedBuildRequest::for_udp(
                call.access,
                call.peer,
                call.call_path.clone(),
                bounds.clone(),
                self.execution_profile,
            ));
        }
        requests
    }
}

#[cfg(feature = "legacy-typed-trees")]
pub(crate) fn admit_build_program(
    invocation: source_compiler::CheckedBuildInvocation,
    diagnostic_output_bytes: Option<u64>,
    providers: provider_execution::BuildProviderScope,
    machine_symbol: SymbolHandle,
    filesystem_scope: &BuildMachineFilesystemScope,
    evaluation_sponsor: Option<&BuildEvaluationSponsor>,
    execution_profile: Option<target::TargetProfile>,
    artifact_only: bool,
    source: package_compilation::BuildSourceSelection,
    package_inputs: Option<&package_compilation::PackageCompilationInputs>,
    programs: &package_compilation::build_execution::BuildProgramInvocation,
    network: package_compilation::build_execution::BuildNetworkInvocation,
    root_path: &std::path::Path,
    timings: &mut artifacts::compile_timings::CompileTimings,
) -> Result<AdmittedBuildProgram, Vec<Diagnostic>> {
    let entry_span = invocation
        .entry_source_span(machine_symbol)
        .filter(|span| span.source_id == source.source_id())
        .ok_or_else(|| {
            vec![
                Diagnostic::error("Build entry differs from its source-owned selection")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
            ]
        })?;
    let mut filesystem_scope = filesystem_scope.clone();
    let (machine, publication) = admit_build_machine_with_timings(
        invocation,
        machine_symbol,
        &mut filesystem_scope,
        timings,
    )?;
    let (prepared, produced) = publication.publish_with_timings(timings)?;
    let (providers, programs) = timings.record_result(
        artifacts::compile_timings::StageMeta::new(
            "Build/admit",
            "ProducedTerminalProgram",
            "AdmittedBuildProgram",
        ),
        || {
            let build_authority = providers.selection_scope(DependencyPurpose::Build);
            let product_authority = providers.selection_scope(DependencyPurpose::Product);
            let selections = produced.source_selections().ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "Build invocation has no source-owned declaration-selection companion",
                    )
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
                ]
            })?;
            selections
                .admit(
                    produced.view(),
                    &SelectionAuthorities {
                        build: build_authority
                            .as_ref()
                            .map(|authority| authority as &dyn DeclarationSelectionAuthority),
                        product: product_authority
                            .as_ref()
                            .map(|authority| authority as &dyn DeclarationSelectionAuthority),
                    },
                )
                .map_err(|reason| {
                    vec![
                        Diagnostic::error(format!(
                            "Build declaration-selection admission: {reason}"
                        ))
                        .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
                    ]
                })?;
            let providers = providers
                .admit(
                    &produced,
                    &prepared,
                    diagnostic_output_bytes,
                    &filesystem_scope,
                    &network,
                    root_path,
                )
                .map_err(|mut errors| {
                    let attribution_span = if machine.symbol == machine_symbol {
                        Some(entry_span)
                    } else {
                        prepared.source().symbols.symbol_source_span(machine.symbol)
                    };
                    if let Some(span) = attribution_span {
                        for error in &mut errors {
                            error.source_span.get_or_insert(span);
                        }
                    }
                    errors
                })?;

            let programs = crate::build_execution::host::programs::ProgramInstallation::admit(
                &produced,
                programs,
                &machine.name,
                &filesystem_scope,
                &providers.imports,
            )?;
            Ok::<_, Vec<Diagnostic>>((providers, programs))
        },
    )?;
    Ok(AdmittedBuildProgram {
        programs,
        network,
        prepared: std::sync::Arc::new(prepared),
        produced: std::sync::Arc::new(produced),
        providers,
        machine,
        filesystem_scope,
        evaluation_sponsor: evaluation_sponsor.cloned(),
        execution_profile,
        artifact_only,
        default_source: source.is_default(),
        default_sources: package_inputs
            .filter(|_| source.is_default())
            .map(package_compilation::PackageCompilationInputs::source_inputs),
    })
}
