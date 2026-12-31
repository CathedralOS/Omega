// Admit one checked Build judgment, then issue a single execution host.
// Source planning owns compilation. Admission binds the selected sources,
// provider reach, filesystem and program grants to that same invocation.
// The project driver can suspend the activation for dependencies before
// settling its return against the original acquisition.

#[path = "activation/activation.rs"]
mod activation;
#[path = "admission/admission.rs"]
mod admission;
mod catalog_declaration;
pub mod host;

pub use catalog_declaration::SourceBuildDeclaration;

pub use crate::build_evaluation_result::{
    BuildConstants, BuildSubjectValidation, CompileFailure, ComputedBuildConfig,
    DependencyValidationSubject, EvaluatedBuild,
};
pub use activation::preparation::PreparedBuildExecution;
pub use activation::{
    BuildDependencySelection, BuildSourceResult, DependencyBacking, ReturnedBuild,
    TerminalBuildActivation, TerminalBuildHost, TerminalBuildStep,
};
pub use admission::checking::settle_rejoined_build_slice_from_side_tables;
pub use build_consent::build_output::BuildStagedOutputEntryKind;
pub use build_model::behavior_exclusions::AuthoredBehaviorExclusion;
pub use package_compilation::build_execution::{
    BUILD_OBSERVATION_SCHEMA_VERSION, BUILD_OUTPUT_ROOT_IDENTITY, BUILD_SOURCE_ROOT_IDENTITY,
    BuildActivation, BuildCanonicalSourceMetadataIdentity, BuildCapturedSourceInventory,
    BuildEvaluationUsage, BuildFilesystemAuthorizedPath, BuildFilesystemGrantAccess,
    BuildFilesystemGrantRefusal, BuildFilesystemGrantRefusalReason,
    BuildFilesystemLogicalHandleIdentity, BuildFilesystemLogicalHandleInput,
    BuildFilesystemLogicalHandleInputResolution, BuildFilesystemLogicalHandleKind,
    BuildFilesystemLogicalHandleOutput, BuildFilesystemLogicalHandleOutputSource,
    BuildFilesystemOperationAttempt, BuildFilesystemOperationResult, BuildFilesystemProvider,
    BuildFilesystemRoot, BuildMachineFilesystemScope, BuildObservationIdentity,
    BuildObservationSummary, BuildRequiredOutputSettlement, BuildSnapshotCapture,
    BuildSnapshotRequest, RestrictedBuildRequest, prepare_filesystem_scope,
};
pub use source_compiler::WireCompatibilityDemand;
pub use source_compiler::publication::ProducedBuildProvider;
pub use target::{ApplicationIdentifier, HostedApplicationIntent};

pub use source_compiler::RootBinding;

#[cfg(test)]
#[path = "../../../../../tests/support/frontend.rs"]
mod frontend_fixture;

#[cfg(test)]
use artifacts::compile_timings::CompileTimings;
use diagnostics::Diagnostic;
pub use package_compilation::build_execution::RestrictedBuildGrants;
use package_compilation::{
    BuildExecutionInputs, PackageCompilationInputs, PackageSourceConsumptionCommitment,
};
use std::path::Path;
use std::sync::Arc;

pub struct PreparedBuildEvaluation {
    execution: PreparedBuildExecution,
    restricted_build_requests: Vec<RestrictedBuildRequest>, // Projected filesystem, program, and UDP consent requests.
    base_source_consumption_commitment: Option<PackageSourceConsumptionCommitment>, // `None` for initially unbound source Builds.
    constants: crate::build_evaluation_result::BuildConstants,
    interpreter_providers: source_compiler::InterpretedProviderSelections,
    source_completion_accounting:
        source_compiler::compile_time_invocations::SourceCompletionAccounting,
    restricted_build_grants: Option<Box<dyn RestrictedBuildGrants>>, // Held live until settlement drops them in `finish`.
    subject_validation: BuildSubjectValidation,
    declaration_usage: source_compiler::DeclarationUsageAdvisories,
}

impl PreparedBuildEvaluation {
    pub fn used_programs(&self) -> package_compilation::ProgramLaunchTable {
        self.execution.programs.used_table()
    }

    pub fn source_completion_accounting(
        &self,
    ) -> &source_compiler::compile_time_invocations::SourceCompletionAccounting {
        &self.source_completion_accounting
    }

    pub fn declaration_usage(&self) -> &source_compiler::DeclarationUsageAdvisories {
        &self.declaration_usage
    }

    /// Retain provider helper work charged to this returned activation with its source work
    /// and release checked summaries, source maps, and host installations immediately.
    pub fn record_return(
        &mut self,
        returned: &crate::build_execution::ReturnedBuild,
    ) -> Result<(), CompileFailure> {
        self.validate_return(returned)?;
        self.source_completion_accounting
            .append(returned.helper_accounting.clone());
        self.execution
            .release_after_interpret()
            .map_err(|diagnostics| {
                CompileFailure::source_completion(
                    diagnostics,
                    self.source_completion_accounting.clone(),
                )
            })?;
        Ok(())
    }

    fn validate_return(
        &self,
        returned: &crate::build_execution::ReturnedBuild,
    ) -> Result<(), CompileFailure> {
        self.execution
            .validate_return(returned)
            .map_err(|diagnostics| {
                CompileFailure::source_completion(
                    diagnostics,
                    self.source_completion_accounting.clone(),
                )
            })
    }

    pub fn source_result<'result>(
        &self,
        returned: &'result mut crate::build_execution::ReturnedBuild,
    ) -> Result<crate::build_execution::BuildSourceResult<'result>, CompileFailure> {
        self.validate_return(returned)?;
        Ok(crate::build_execution::BuildSourceResult::executed(
            returned,
        ))
    }

    pub fn execution(&mut self) -> &mut PreparedBuildExecution {
        &mut self.execution
    }

    /// Settle the returned activation against the source graph supplied for Product.
    pub fn complete_with_sources(
        self,
        returned: crate::build_execution::ReturnedBuild,
        inputs: Option<&PackageCompilationInputs>,
    ) -> Result<EvaluatedBuild, CompileFailure> {
        let initially_unbound = self.base_source_consumption_commitment.is_none();
        self.settle(returned, inputs, initially_unbound)
    }

    fn settle(
        self,
        returned: crate::build_execution::ReturnedBuild,
        inputs: Option<&PackageCompilationInputs>,
        initially_unbound: bool,
    ) -> Result<EvaluatedBuild, CompileFailure> {
        self.validate_return(&returned)?;
        returned
            .validate_source_join(inputs, initially_unbound)
            .map_err(|reason| {
                CompileFailure::source_completion(
                    vec![
                        Diagnostic::error(reason).with_refusal_kind(
                            diagnostics::BuildRefusalKind::BuildEvaluationInvalid,
                        ),
                    ],
                    self.source_completion_accounting.clone(),
                )
            })?;
        self.finish(returned, |execution, returned| execution.complete(returned))
    }

    pub fn complete_successor(
        self,
        returned: crate::build_execution::ReturnedBuild,
        libraries: &[package_compilation::source_imports::SuppliedBuildLibrary],
    ) -> Result<EvaluatedBuild, CompileFailure> {
        self.finish(returned, |execution, returned| {
            execution.complete_successor(returned, libraries)
        })
    }

    fn finish(
        self,
        mut returned: crate::build_execution::ReturnedBuild,
        settle: impl FnOnce(
            PreparedBuildExecution,
            crate::build_execution::ReturnedBuild,
        )
            -> Result<crate::build_execution::ComputedBuildConfig, Vec<Diagnostic>>,
    ) -> Result<EvaluatedBuild, CompileFailure> {
        let Self {
            execution,
            restricted_build_requests,
            base_source_consumption_commitment,
            constants,
            interpreter_providers,
            source_completion_accounting,
            restricted_build_grants,
            subject_validation,
            declaration_usage: _,
        } = self;
        let failure = |diagnostics| {
            CompileFailure::source_completion(diagnostics, source_completion_accounting.clone())
        };
        if !returned.validation_requests.is_empty() {
            return Err(failure(vec![
                Diagnostic::error("Build validation requires its registered package occurrence")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
            ]));
        }
        let dependency_validation = std::mem::take(&mut returned.validation_subjects);
        let configuration = Arc::new(settle(execution, returned).map_err(failure)?);
        drop(restricted_build_grants);
        Ok(EvaluatedBuild {
            preparations: Vec::new(),
            configuration,
            dependency_validation,
            restricted_build_requests,
            base_source_consumption_commitment,
            constants,
            interpreter_providers,
            subject_validation,
            source_completion_accounting,
        })
    }
}

pub(crate) struct BuildEvaluationRequest<'request> {
    pub preceding_entries: Vec<&'request source_admission::RetainedDeclaration>,
    pub root_path: &'request Path,
    pub judgment: source_compiler::SideTableBuildJudgment,
    pub package_inputs: Option<&'request PackageCompilationInputs>,
    pub anonymous_source: Option<&'request package_compilation::AnonymousSourceCapture>,
    pub generated_source_custody: &'request [(
        source_text::SourceId,
        build_consent::build_output::PackageGeneratedSource,
    )],
    pub source_acquisition:
        Option<&'request package_compilation::source_assembly::BuildStageAcquisition>,
    pub needs_owner_check: bool,
    pub execution: BuildExecutionInputs,
    pub artifact_only: bool,
    pub default_source: bool,
}

struct AdmittedBuildHost {
    filesystem_scope: package_compilation::BuildMachineFilesystemScope,
    providers: crate::build_execution::admission::provider_execution::BuildProviderInstallation,
    programs: Arc<crate::build_execution::host::programs::ProgramInstallation>,
}

fn admit_host(
    invocation: &source_compiler::SideTableBuildInvocation,
    sources: &source_compiler::representations::source_inputs::SourceMap,
    root_path: &Path,
    execution: &BuildExecutionInputs,
    package_inputs: Option<&PackageCompilationInputs>,
    anonymous_source: Option<&package_compilation::AnonymousSourceCapture>,
    libraries: &[package_compilation::source_imports::SuppliedBuildLibrary],
) -> Result<AdmittedBuildHost, CompileFailure> {
    let filesystem_scope = crate::build_execution::prepare_filesystem_scope(
        root_path,
        package_inputs,
        anonymous_source,
        sources,
        execution.profile,
        execution.directory.as_deref(),
        execution.filesystem_sponsor.clone(),
        execution.snapshot.as_ref(),
    )?;
    let owner = package_inputs
        .map(|inputs| inputs.root())
        .or_else(|| anonymous_source.and_then(|owner| owner.build_owner()));
    let mut provider_scope =
        crate::build_execution::admission::provider_execution::BuildProviderScope::for_packages(
            package_inputs,
            libraries,
            owner,
        );
    provider_scope.admit_prepared_unsafe_atoms(execution.prepared_unsafe_atoms);
    let providers = provider_scope.admit_for_summary(
        &invocation.produced,
        &invocation.accepted.dependency_calls(),
        execution.diagnostic_output_bytes,
        &filesystem_scope,
        &execution.network,
        root_path,
    )?;
    let programs = crate::build_execution::host::programs::ProgramInstallation::admit(
        &invocation.produced,
        &execution.programs,
        &invocation.entry_name,
        &filesystem_scope,
        &providers.imports,
    )?;
    Ok(AdmittedBuildHost {
        filesystem_scope,
        providers,
        programs,
    })
}

pub(crate) fn prepare_build_evaluation(
    request: BuildEvaluationRequest<'_>,
) -> Result<PreparedBuildEvaluation, CompileFailure> {
    let BuildEvaluationRequest {
        preceding_entries,
        root_path,
        judgment,
        package_inputs,
        anonymous_source,
        generated_source_custody,
        source_acquisition,
        needs_owner_check,
        execution,
        artifact_only,
        default_source,
    } = request;
    let mut invocation = judgment.invocation;
    if let Err(reason) = invocation.build_receiver_validation {
        return Err(vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid)
                .with_source_span(invocation.entry_span),
        ]
        .into());
    }
    let module = invocation.produced.view().module();
    if module.identities.invocation_scope().is_none() {
        return Err(vec![
            Diagnostic::error("Build evaluation requires an Invocation publication")
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
        ]
        .into());
    }

    if invocation
        .evaluated_constants
        .iter()
        .any(|read| read.value.is_none())
    {
        return Err(vec![
            Diagnostic::error("Build stage has unevaluated constant reads")
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
        ]
        .into());
    }
    let sources = invocation.accepted.source_map().ok_or_else(|| {
        vec![
            Diagnostic::error("Build stage publication is missing a source map")
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
        ]
    })?;
    let capture = anonymous_source
        .filter(|_| package_inputs.is_none())
        .and_then(|owner| owner.acquired_for_sources(sources));
    let libraries = match source_acquisition {
        Some(stage) => capture
            .and_then(|capture| stage.supplied_libraries_for_sources(capture, sources))
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "the Build library inputs belong to another source activation",
                    )
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
                ]
            })?,
        None => Arc::default(),
    };
    let AdmittedBuildHost {
        filesystem_scope,
        providers,
        programs,
    } = admit_host(
        &invocation,
        sources,
        root_path,
        &execution,
        package_inputs,
        anonymous_source,
        &libraries,
    )?;
    let BuildExecutionInputs {
        diagnostic_output_bytes: _,
        programs: _,
        network,
        interpreter_providers,
        prepared_unsafe_atoms: _,
        profile: execution_profile,
        directory: _,
        filesystem_sponsor: _,
        evaluation_sponsor,
        snapshot,
        restricted_grants: mut restricted_build_grants,
        dependency_activation,
        stdlib_reuse: _,
    } = execution;
    let snapshot = snapshot.as_ref();
    if default_source && artifact_only {
        return Err(vec![Diagnostic::error(
            "an artifact-only application requires a build machine that completes at least one required output",
        )
        .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid)]
        .into());
    }
    if default_source && snapshot.is_some_and(|snapshot| !snapshot.required_outputs().is_empty()) {
        return Err(vec![
            Diagnostic::error(
                "a required-output request requires a build machine that completes those outputs",
            )
            .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
        ]
        .into());
    }
    let program = &invocation.produced;
    let filesystem_calls = program
        .build_filesystem()
        .calls_for(program.view())
        .ok_or_else(|| {
            vec![
                Diagnostic::error("Build filesystem calls lost their artifact custody")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
            ]
        })?;
    let mut restricted_build_requests = if filesystem_calls.is_empty() {
        Vec::new()
    } else {
        filesystem_scope.admitted_filesystem_requests(evaluation_sponsor.as_ref(), artifact_only)
    };
    let bounds = package_compilation::build_execution::RestrictedBuildBounds::from_retained(
        None,
        evaluation_sponsor
            .as_ref()
            .map(build_model::accounting::BuildEvaluationSponsor::limits),
        filesystem_scope.required_outputs().to_vec(),
        artifact_only,
    );
    restricted_build_requests.extend(programs.requests(&bounds, execution_profile));
    for call in &providers.network {
        restricted_build_requests.push(RestrictedBuildRequest::for_udp(
            call.access,
            call.call_path.clone(),
            bounds.clone(),
            execution_profile,
        ));
    }
    if !restricted_build_requests.is_empty() {
        let site = package_compilation::build_execution::RestrictedBuildSite {
            subject: restricted_build_grants
                .as_ref()
                .and_then(|grants| grants.subject()),
            entry: Arc::clone(&invocation.entry_name),
            program: *program.view().identity().program_fingerprint.as_bytes(),
        };
        let mut pending = Vec::new();
        for request in &restricted_build_requests {
            let accepted = match restricted_build_grants.as_mut() {
                Some(grants) => grants.admits(&site, request)?,
                None => false,
            };
            if !accepted {
                pending.push(request.clone());
            }
        }
        if !pending.is_empty() {
            return Err(CompileFailure::BuildConsentRequired {
                site,
                requests: pending,
                accounting: Default::default(),
            });
        }
    }
    let base_source_consumption_commitment = package_inputs
        .map(|packages| {
            package_compilation::derive_package_compilation_subject(
                sources.selected_files(),
                packages,
                generated_source_custody,
            )
            .map(|subject| subject.source_consumption_commitment())
        })
        .transpose()?;
    let original_sources = capture
        .map(|capture| {
            let source_file = sources.file_at(invocation.entry_span).ok_or_else(|| {
                vec![
                    Diagnostic::error("selected declaration lost its source custody")
                        .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
                ]
            })?;
            let declaration = source_admission::RetainedDeclaration::from_source_occurrence(
                source_file.clone(),
                invocation.entry_span.span,
                symbols::SymbolKind::Machine,
            );
            let build_entries = package_compilation::PackageBuildEntries::from_selected(
                capture.canonical_live_root(),
                capture.tree(),
                preceding_entries.into_iter().chain([&declaration]),
            )
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
                ]
            })?;
            Ok::<_, Vec<Diagnostic>>(Arc::new(
                crate::build_execution::activation::OriginalBuildSources {
                    capture: capture.clone(),
                    libraries,
                    build_entries,
                },
            ))
        })
        .transpose()?;
    let default_sources = package_inputs
        .filter(|_| default_source)
        .map(PackageCompilationInputs::source_inputs);
    let arguments: Arc<[Arc<str>]> = snapshot
        .map(package_compilation::BuildSnapshotRequest::arguments)
        .unwrap_or_default();
    let evaluated_constants = std::mem::take(&mut invocation.evaluated_constants);
    let folded_under_providers = invocation.folded_under_providers;
    let declaration_usage = judgment.declaration_usage;
    let execution = PreparedBuildExecution::prepare(
        invocation,
        filesystem_scope,
        providers,
        programs,
        network,
        evaluation_sponsor,
        execution_profile,
        default_source,
        default_sources,
        original_sources,
        arguments,
    )?;
    let subject_validation = if dependency_activation {
        BuildSubjectValidation::EntryOnly
    } else if needs_owner_check {
        BuildSubjectValidation::NeedsOwnerCheck
    } else {
        BuildSubjectValidation::Checked
    };
    Ok(PreparedBuildEvaluation {
        execution,
        restricted_build_requests,
        base_source_consumption_commitment,
        constants: crate::build_evaluation_result::BuildConstants {
            folded_under_providers,
            read: evaluated_constants,
        },
        interpreter_providers,
        source_completion_accounting: Default::default(),
        restricted_build_grants,
        subject_validation,
        declaration_usage,
    })
}

#[cfg(test)]
impl BuildEvaluationRequest<'static> {
    pub(crate) fn standalone(judgment: source_compiler::SideTableBuildJudgment) -> Self {
        Self {
            judgment,
            root_path: Path::new("."),
            execution: BuildExecutionInputs::default(),
            preceding_entries: Vec::new(),
            package_inputs: None,
            anonymous_source: None,
            generated_source_custody: &[],
            source_acquisition: None,
            needs_owner_check: false,
            artifact_only: false,
            default_source: false,
        }
    }
}

#[cfg(test)]
pub(crate) fn run_self_contained(
    judgment: source_compiler::SideTableBuildJudgment,
) -> Result<EvaluatedBuild, CompileFailure> {
    let mut prepared = prepare_build_evaluation(BuildEvaluationRequest::standalone(judgment))?;
    let host = prepared.execution().host()?;
    let mut activation = host.start(|_, _| {
        Err(vec![
            Diagnostic::error("self-contained Build test does not admit external Build providers")
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
        ]
        .into())
    })?;
    const STEP_WORK: u64 = 100_000;
    loop {
        match activation.advance(STEP_WORK).map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
            ]
        })? {
            TerminalBuildStep::Returned => break,
            TerminalBuildStep::NeedsWork => continue,
            TerminalBuildStep::Provide
            | TerminalBuildStep::Prepare(_)
            | TerminalBuildStep::Query(_) => {
                return Err(vec![
                    Diagnostic::error(
                        "self-contained Build test does not serve host suspension requests",
                    )
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
                ]
                .into());
            }
        }
    }
    let returned = activation.complete().map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
        ]
    })?;
    prepared.record_return(&returned)?;
    prepared.complete_with_sources(returned, None)
}

#[cfg(test)]
pub(crate) fn fixture_build_prelude() -> String {
    use package_compilation::optimization_requests::Optimization;
    let plan = r#"
public data BuildProduct<'storage> {
    case Unselected;
    case Package(name: @'storage [u8]);
    case Application(name: @'storage [u8]);
}
public data BuildPackageRoot { case Current; }
public data BuildDirectories {}
public data X86DeploymentFeatures { case Baseline; case AvxFma3; }
public data CpuFeaturePolicies {}
public data Subsystem {
    case Console;
    case Gui;
    case EfiApplication;
    case Unspecified(value: u16);
}
public data ElfInterpreterSelection<'storage> {
    linux_arm64: @'storage[u8];
    linux_x86_64: @'storage[u8];
}
public data BuildTests { disabled: bool8; }
public data ProofWorkPolicy [copy] { index_expansion_terms: u64; }
public data BuildPlan<'storage> {
    arguments: @'storage[@'storage[u8]];
    product: BuildProduct<'storage>;
    package_root: BuildPackageRoot;
    directories: BuildDirectories;
    x86_deployment_features: X86DeploymentFeatures;
    cpu_features: CpuFeaturePolicies;
    subsystem: Subsystem;
    identifier: @'storage[u8];
    elf_interpreter: ElfInterpreterSelection<'storage>;
    optimizations: Optimizations;
    proof: ProofWorkPolicy;
    tests: BuildTests;
}
"#;
    format!(
        "{plan}public data Optimizations {{ human_report: u8; selected: [u8; {}]; }}\n",
        Optimization::ALL.len()
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use package_compilation::build_declarations::BuildDeclaration;
    use source_admission::{SourceOrigin, SourceResolutionStratum};
    use source_compiler::representations::source_inputs::SourceMap;
    use source_compiler::{BuildStageSource, ParsedStageSources};
    use source_provenance::DependencyScope;
    use source_text::{SourceSpan, Span};

    pub(super) fn compile_build_fixture(source: &str) -> source_compiler::SideTableBuildJudgment {
        compile_with_prelude(source, fixture_build_prelude())
    }

    fn compile_with_prelude(
        source: &str,
        prelude: String,
    ) -> source_compiler::SideTableBuildJudgment {
        compile_build_fixture_with_sources(&prelude, "build.omg", ".", source, None).1
    }

    fn compile_build_fixture_with_sources(
        prelude: &str,
        build_path: &str,
        package_root: &str,
        build_text: &str,
        product_file: Option<(&str, &str)>,
    ) -> (SourceSpan, source_compiler::SideTableBuildJudgment) {
        let mut files = SourceMap::default();
        let build_id = files
            .add_checked_instance(
                build_path.into(),
                build_text,
                package_root.into(),
                None,
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .source_id;
        let prelude_id = files
            .add_checked_instance(
                source_admission::source_identity::BUILD_PRELUDE_ROOT.into(),
                prelude,
                source_admission::source_identity::BUILD_PRELUDE_ROOT.into(),
                None,
                SourceOrigin::Toolchain,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .source_id;
        let mut roots = vec![build_id, prelude_id];
        if let Some((product_path, product_text)) = product_file {
            let product_id = files
                .add_checked_instance(
                    product_path.into(),
                    product_text,
                    package_root.into(),
                    None,
                    SourceOrigin::User,
                    SourceResolutionStratum::Base,
                    DependencyScope::Product,
                )
                .source_id;
            roots.push(product_id);
        }
        let parsed = ParsedStageSources::parse(Arc::new(files), roots, Vec::new())
            .expect("parse build.omg fixture");
        let build_name_offset = build_text
            .find("machine build")
            .expect("build machine declaration")
            + "machine ".len();
        let entry = SourceSpan::new(
            build_id,
            Span::new(build_name_offset, build_name_offset + "build".len()),
        );
        let stage = BuildStageSource {
            parsed,
            build_sources: vec![build_id],
            pending_imports: Vec::new(),
            entry,
        };
        let mut timings = CompileTimings::default();
        let judgment = stage
            .prepare_side_table(&Default::default(), &mut timings)
            .and_then(|interval| {
                interval.judge_and_publish(
                    source_compiler::BuildEntry::Selected,
                    terminal_codec::TerminalPublication::Invocation,
                    &mut timings,
                )
            })
            .expect("compile BuildStageSource via side tables without TypedTrees");
        (entry, judgment)
    }

    #[test]
    fn checked_invocation_executes_and_returns_the_selected_package() {
        let source = r#"
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches none {
    plan.product = BuildProduct::Package { name: "demo" };
}
"#;
        let judgment = compile_build_fixture(source);
        assert!(
            judgment
                .invocation
                .produced
                .view()
                .module()
                .identities
                .invocation_scope()
                .is_some()
        );
        assert_eq!(judgment.invocation.entry_name.as_ref(), "build");

        let evaluated = run_self_contained(judgment)
            .expect("execute SideTableBuildInvocation through TerminalBuildHost");

        match evaluated.configuration.project_declaration.as_ref() {
            Some(BuildDeclaration::Package(package)) => {
                assert_eq!(package.name.as_str(), "demo");
            }
            other => panic!("expected Package(\"demo\"), got {other:?}"),
        }
        assert!(evaluated.configuration.executed_entry.is_some());
        assert_eq!(
            evaluated.configuration.settings.proof_index_expansion_terms,
            64
        );
    }

    #[test]
    fn checked_invocation_reads_explicit_build_settings() {
        let judgment = compile_build_fixture(
            r#"
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches none {
    plan.product = BuildProduct::Package { name: "settings" };
    plan.tests.disabled = true;
    plan.proof.index_expansion_terms = 18446744073709551615u64;
    plan.optimizations.selected[0] = 2u8;
    plan.optimizations.human_report = 1u8;
}
"#,
        );
        let config = run_self_contained(judgment)
            .expect("execute settings")
            .configuration;
        assert!(config.settings.tests_disabled);
        assert_eq!(config.settings.proof_index_expansion_terms, u64::MAX);
        assert_eq!(
            config.optimization_report_request,
            package_compilation::optimization_requests::OptimizationReportRequest::EmitHumanText
        );
        assert!(
            !config
                .settings
                .optimizations
                .contains(package_compilation::optimization_requests::Optimization::ALL[0])
        );
    }

    #[test]
    fn proof_budget_requires_a_positive_u64() {
        let source = r#"
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches none {
    plan.product = BuildProduct::Package { name: "budget" };
    plan.proof.index_expansion_terms = 0;
}
"#;
        for (width, expected) in [
            ("u32", "BuildPlan.proof.index_expansion_terms must be a u64"),
            (
                "u64",
                "Build.proof.index_expansion_terms must be a positive integer",
            ),
        ] {
            let prelude = fixture_build_prelude().replace(
                "index_expansion_terms: u64;",
                &format!("index_expansion_terms: {width};"),
            );
            let refusal = run_self_contained(compile_with_prelude(source, prelude))
                .err()
                .expect("refuse an invalid proof budget");
            assert!(format!("{refusal:?}").contains(expected), "{refusal:?}");
        }
    }

    #[test]
    fn incomplete_build_plans_are_refused() {
        let source = r#"
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches none {
    plan.product = BuildProduct::Package { name: "incomplete" };
}
"#;
        for (field, expected) in [
            ("proof: ProofWorkPolicy;", "no `proof` field"),
            ("tests: BuildTests;", "all eight toolchain settings"),
            ("disabled: bool8;", "no `disabled` field"),
            (
                "linux_x86_64: @'storage[u8];",
                "must declare every ELF target row",
            ),
        ] {
            let prelude = fixture_build_prelude().replace(field, "");
            let refusal = run_self_contained(compile_with_prelude(source, prelude))
                .err()
                .expect("refuse incomplete plan");
            assert!(format!("{refusal:?}").contains(expected), "{refusal:?}");
        }
    }

    #[test]
    fn unknown_setting_subfields_are_refused() {
        let source = r#"
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches none {
    plan.product = BuildProduct::Package { name: "unknown_subfield" };
}
"#;
        for (target, replacement, expected) in [
            (
                "tests: BuildTests;",
                "tests: BuildTests;\n    extra_setting: u64;",
                "BuildPlan has unknown field `extra_setting`",
            ),
            (
                "linux_x86_64: @'storage[u8];",
                "linux_x86_64: @'storage[u8];\n    macos_arm64: @'storage[u8];",
                "Build.elf_interpreter has unknown field `macos_arm64`",
            ),
            (
                "disabled: bool8;",
                "disabled: bool8; extra: bool8;",
                "Build.tests has unknown field `extra`",
            ),
            (
                "index_expansion_terms: u64;",
                "index_expansion_terms: u64; extra: u64;",
                "BuildPlan.proof has unknown field `extra`",
            ),
            (
                "human_report: u8;",
                "human_report: u8; extra: u8;",
                "Build.optimizations has unknown field `extra`",
            ),
            (
                "public data CpuFeaturePolicies {}",
                "public data CpuFeaturePolicies { unknown_target: [u8; 1]; }",
                "unknown CPU feature target row `unknown_target`",
            ),
        ] {
            let prelude = fixture_build_prelude().replace(target, replacement);
            let refusal = run_self_contained(compile_with_prelude(source, prelude))
                .err()
                .expect("refuse unknown setting subfield");
            assert!(format!("{refusal:?}").contains(expected), "{refusal:?}");
        }

        let cpu_prelude = fixture_build_prelude().replace(
            "public data CpuFeaturePolicies {}",
            r#"
public data FakeFeature [copy] { case Sse2; }
public data FakePolicy [copy] { case Runtime; }
public data CpuFeatureSetting<Extension> {
    case Unset;
    case Set(wrong_feature: Extension, wrong_policy: FakePolicy);
}
public data CpuFeaturePolicies {
    linux_x86_64: [CpuFeatureSetting<FakeFeature>; 1];
}
"#,
        );
        let cpu_source = r#"
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches none {
    plan.product = BuildProduct::Package { name: "bad_cpu_fields" };
    plan.cpu_features.linux_x86_64[0] = CpuFeatureSetting::<FakeFeature>::Set {
        wrong_feature: FakeFeature::Sse2,
        wrong_policy: FakePolicy::Runtime
    };
}
"#;
        let refusal = run_self_contained(compile_with_prelude(cpu_source, cpu_prelude))
            .err()
            .expect("refuse mismatched CpuFeatureSetting::Set field names");
        assert!(
            format!("{refusal:?}")
                .contains("CPU feature policy setting fields must be `feature` and `policy`"),
            "{refusal:?}"
        );
    }

    #[test]
    fn admission_keeps_the_checked_build_declaration_usage() {
        let judgment = compile_build_fixture(
            r#"
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches none {
    plan.product = BuildProduct::Package { name: "demo" };
}
machine unused_helper() reaches none {}
"#,
        );
        let prepared = prepare_build_evaluation(BuildEvaluationRequest::standalone(judgment))
            .expect("admit the compiled Build");
        let warnings = prepared.declaration_usage().warnings();
        assert!(diagnostics::join_messages(&warnings).contains("unused_helper"));
    }

    #[test]
    fn build_host_refuses_duplicate_issue_restart_and_default_artifact_only() {
        let source = r#"
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches none {
    plan.product = BuildProduct::Package { name: "demo" };
}
"#;
        let judgment = compile_build_fixture(source);
        let refusal = prepare_build_evaluation(BuildEvaluationRequest {
            artifact_only: true,
            default_source: true,
            ..BuildEvaluationRequest::standalone(judgment)
        });
        assert!(
            refusal.is_err(),
            "default_source + artifact_only must fail closed"
        );

        let judgment = compile_build_fixture(source);
        let mut prepared = prepare_build_evaluation(BuildEvaluationRequest::standalone(judgment))
            .expect("prepare side-table build evaluation");
        let host = prepared.execution().host().expect("issue host");
        assert!(prepared.execution().host().is_err());
        let _activation = host
            .start(|_, _| unreachable!("no providers"))
            .expect("first start succeeds");
        let second_start = host.start(|_, _| unreachable!("no providers"));
        assert!(
            second_start.is_err(),
            "starting TerminalBuildHost twice must fail closed"
        );
    }

    #[test]
    fn side_table_build_host_admits_application_product_and_provider_closure() {
        let source = r#"
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches none {
    plan.product = BuildProduct::Application { name: "demo_app" };
}
"#;
        let judgment = compile_build_fixture(source);
        let evaluated = run_self_contained(judgment)
            .expect("execute Application SideTableBuildInvocation through widened host");
        match evaluated.configuration.project_declaration.as_ref() {
            Some(BuildDeclaration::Application(app)) => {
                assert_eq!(app.name.as_str(), "demo_app");
                assert!(!app.artifact_only);
            }
            other => panic!("expected Application(\"demo_app\"), got {other:?}"),
        }
    }

    #[test]
    fn side_table_build_bind_sample_probes_stage_progress_and_executes_when_ready() {
        let prelude = fixture_build_prelude() + "public data Build {}\n";
        let build_text = r#"
use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "demo_app" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#;
        let (_, judgment) = compile_build_fixture_with_sources(
            &prelude,
            "package/build.omg",
            "package",
            build_text,
            Some((
                "package/main.omg",
                "public machine main() -> u64 reaches none { 0 }\n",
            )),
        );
        let evaluated =
            run_self_contained(judgment).expect("execute compiled Build::bind invocation");
        assert!(matches!(
            evaluated.configuration.project_declaration.as_ref(),
            Some(BuildDeclaration::Application(app)) if app.name.as_str() == "demo_app"
        ));
    }

    #[test]
    fn side_table_build_bind_emits_protocol_calls_and_records_root_binding_request() {
        let prelude = fixture_build_prelude()
            + r#"
public data BuildTarget [copy] { case WindowsX86_64; }
public const windows_x86_64: BuildTarget = BuildTarget::WindowsX86_64;
public data Build {}
public boundary trait BuildBindingOperations {
    machine prepare(builder: @BuildPlan) -> u64 reaches none;
    machine bind(activation: u64) reaches none;
    machine select_provider<Value>(activation: u64, target: u64, option: Value) reaches none;
}
"#;
        let build_text = r#"
use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "demo_app" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::select_provider::<|app|::Output, |app|::Writer>(builder, windows_x86_64);
}
"#;
        let (entry_span, judgment) = compile_build_fixture_with_sources(
            &prelude,
            "package/build.omg",
            "package",
            build_text,
            Some((
                "package/main.omg",
                "public machine main() -> u64 reaches none { 0 }\n",
            )),
        );
        let evaluated =
            run_self_contained(judgment).expect("execute compiled Build::bind invocation");
        assert_eq!(evaluated.configuration.root_binding_requests.len(), 1);
        let [selection] = evaluated
            .configuration
            .product_selection_requests
            .as_slice()
        else {
            panic!("expected one executed provider selection");
        };
        assert_eq!(selection.target.unwrap().canonical_name(), "windows_x86_64");
        assert_eq!(selection.selecting_machine, Some(entry_span));
        assert_eq!(selection.request.operands[0].path.as_ref(), "|app|::Output");
        assert_eq!(selection.request.operands[1].path.as_ref(), "|app|::Writer");
        let binding = &evaluated.configuration.root_binding_requests[0];
        assert_eq!(binding.slot.as_ref(), "linux_x86_64::ProgramEntry");
        assert_eq!(
            binding.implementation,
            source_compiler::representations::declaration_selection::RootBindingSelection::AuthoredPath(
                Box::from("|app|::main")
            )
        );
    }

    #[test]
    fn rejoin_settles_provider_folded_constants_and_fails_closed_on_drift_or_missing_facts() {
        let source = r#"
const LIMIT: u64 = 4u64;
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches none {
    let _limit: u64 = LIMIT;
    plan.product = BuildProduct::Package { name: "rejoin" };
}
"#;
        let judgment = compile_build_fixture(source);
        settle_rejoined_build_slice_from_side_tables(
            &BuildConstants::default(),
            &BuildConstants::default(),
            &judgment.invocation,
            BuildSubjectValidation::Checked,
        )
        .expect("empty constants settle cleanly without TypedTrees");

        // Positive twin: provider-folded constants with matching provenance and values settle.
        let matching_provider_folded = BuildConstants {
            folded_under_providers: true,
            read: judgment.invocation.evaluated_constants.clone(),
        };
        settle_rejoined_build_slice_from_side_tables(
            &matching_provider_folded,
            &matching_provider_folded,
            &judgment.invocation,
            BuildSubjectValidation::Checked,
        )
        .expect("matching provider-folded Build constants must settle on rejoin");

        // Negative twin 1: provider-folding provenance drift (true vs false and false vs true).
        let non_provider = BuildConstants {
            folded_under_providers: false,
            read: judgment.invocation.evaluated_constants.clone(),
        };
        let drift_err = settle_rejoined_build_slice_from_side_tables(
            &matching_provider_folded,
            &non_provider,
            &judgment.invocation,
            BuildSubjectValidation::Checked,
        )
        .expect_err("provider-folding provenance drift (true vs false) must fail closed");
        assert!(
            drift_err
                .into_diagnostics()
                .iter()
                .any(|diag| diag.refusal_kind
                    == Some(diagnostics::BuildRefusalKind::BuildAdmissionInvalid.into())),
            "provenance drift must fail with BuildAdmissionInvalid"
        );
        assert!(
            settle_rejoined_build_slice_from_side_tables(
                &non_provider,
                &matching_provider_folded,
                &judgment.invocation,
                BuildSubjectValidation::Checked,
            )
            .is_err(),
            "provider-folding provenance drift (false vs true) must fail closed"
        );

        // Negative twin 2: provider-folded constant value differs on rejoin.
        let mut diverged_provider_folded = matching_provider_folded.clone();
        diverged_provider_folded.read[0].value = Some("u:99".to_owned().into());
        let value_err = settle_rejoined_build_slice_from_side_tables(
            &matching_provider_folded,
            &diverged_provider_folded,
            &judgment.invocation,
            BuildSubjectValidation::Checked,
        )
        .expect_err("diverging provider-folded constant value must fail closed");
        let value_messages = diagnostics::join_messages(&value_err.into_diagnostics());
        assert!(
            value_messages.contains(
                "retyped Build constant demand or value differs from the executed Build context"
            ),
            "unexpected value mismatch diagnostic: {value_messages}"
        );

        // Negative twin 3: missing declaration or missing value fails closed with BuildAdmissionInvalid.
        let mut missing_declaration = matching_provider_folded.clone();
        missing_declaration.read[0].declaration = None;
        let missing_decl_err = settle_rejoined_build_slice_from_side_tables(
            &missing_declaration,
            &matching_provider_folded,
            &judgment.invocation,
            BuildSubjectValidation::Checked,
        )
        .expect_err("ConstantRead with declaration: None must fail closed");
        assert!(
            missing_decl_err
                .into_diagnostics()
                .iter()
                .any(|diag| diag.refusal_kind
                    == Some(diagnostics::BuildRefusalKind::BuildAdmissionInvalid.into()))
        );

        let mut missing_value = matching_provider_folded.clone();
        missing_value.read[0].value = None;
        let missing_value_err = settle_rejoined_build_slice_from_side_tables(
            &matching_provider_folded,
            &missing_value,
            &judgment.invocation,
            BuildSubjectValidation::Checked,
        )
        .expect_err("ConstantRead with value: None must fail closed");
        assert!(
            missing_value_err
                .into_diagnostics()
                .iter()
                .any(|diag| diag.refusal_kind
                    == Some(diagnostics::BuildRefusalKind::BuildAdmissionInvalid.into()))
        );
    }

    #[test]
    fn side_table_build_admission_refuses_spoofed_local_plan_receiver() {
        let spoof_source = r#"
data LocalPlan<'storage> {
    product: BuildProduct<'storage>;
}

machine build<'storage>(plan: @mutable LocalPlan<'storage>) reaches none {
    plan.product = BuildProduct::Package { name: "spoof" };
}
"#;
        let judgment = compile_build_fixture(spoof_source);
        let err = judgment
            .invocation
            .build_receiver_validation
            .as_ref()
            .expect_err("spoofed LocalPlan receiver must fail validation");
        assert!(
            err.contains("Build entry receiver must name the exact toolchain BuildPlan type"),
            "unexpected receiver validation error: {err}"
        );
        let refusal = prepare_build_evaluation(BuildEvaluationRequest::standalone(judgment))
            .err()
            .expect("admission must refuse spoofed LocalPlan receiver");
        let refusal_debug = format!("{refusal:?}");
        assert!(
            refusal_debug
                .contains("Build entry receiver must name the exact toolchain BuildPlan type"),
            "unexpected admission refusal: {refusal_debug}"
        );
    }
}
