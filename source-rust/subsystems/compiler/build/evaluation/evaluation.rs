//! Admit a checked Build invocation, run it in the interpreter with its granted
//! services, and return its settings, requests and execution receipts.
//! [`prepare_build_evaluation`] checks and binds the Build before its first host effect.

#[path = "activation/activation.rs"]
mod activation;
#[path = "admission/admission.rs"]
mod admission;
mod catalog_declaration;
pub mod host;

pub use catalog_declaration::SourceBuildDeclaration;

pub use crate::build_evaluation_result::{
    BuildConfig, BuildConstants, BuildSubjectValidation, CompileFailure, ComputedBuildConfig,
    DependencyValidationSubject, EvaluatedBuild,
};
pub use activation::preparation::PreparedBuildExecution;
pub use activation::{
    BuildDependencySelection, BuildSourceResult, DependencyBacking, ReturnedBuild,
    TerminalBuildActivation, TerminalBuildHost, TerminalBuildStep,
};
#[cfg(feature = "legacy-typed-trees")]
pub(crate) use admission::AdmittedBuildProgram;
#[cfg(feature = "legacy-typed-trees")]
use admission::admit_build_program;
#[cfg(feature = "legacy-typed-trees")]
pub use admission::checking::settle_rejoined_build_slice;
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

use artifacts::compile_timings::CompileTimings;
use diagnostics::Diagnostic;
pub use package_compilation::build_execution::RestrictedBuildGrants;
#[cfg(feature = "legacy-typed-trees")]
use package_compilation::build_execution::select_build_machine_from_interval;
use package_compilation::{
    BuildExecutionInputs, PackageCompilationInputs, PackageSourceConsumptionCommitment,
};
#[cfg(feature = "legacy-typed-trees")]
use source_compiler::TypedBuildInterval;
use std::path::Path;
use std::sync::Arc;

#[cfg(feature = "legacy-typed-trees")]
pub struct BuildEvaluationRequest<'request> {
    pub preceding_entries: Vec<&'request source_admission::RetainedDeclaration>,
    pub execution_purpose: artifacts::compile_timings::counters::BuildExecutionPurpose, // Measurement only; source custody and admission independently establish authority.
    pub root_path: &'request Path,
    pub interval: &'request TypedBuildInterval,
    /// The complete Build typed with the root's own files under the
    /// anonymous capture's check-only owner.
    /// Judged once before Build runs, then dropped.
    pub check_only_subject: Option<&'request TypedBuildInterval>,
    pub build_source: Option<package_compilation::BuildSourceSelection>,
    pub sources: &'request source_compiler::representations::source_inputs::SourceMap,
    pub package_inputs: Option<&'request PackageCompilationInputs>,
    pub anonymous_source: Option<&'request package_compilation::AnonymousSourceCapture>,
    pub generated_source_custody: &'request [(
        source_text::SourceId,
        build_consent::build_output::PackageGeneratedSource,
    )],
    pub source_acquisition:
        Option<&'request package_compilation::source_assembly::BuildStageAcquisition>,
    pub execution: BuildExecutionInputs,
    pub artifact_only: bool,
}

pub struct PreparedBuildEvaluation {
    execution: PreparedBuildExecution,
    restricted_build_requests: Vec<RestrictedBuildRequest>,
    base_source_consumption_commitment: Option<PackageSourceConsumptionCommitment>,
    constants: crate::build_evaluation_result::BuildConstants,
    interpreter_providers: source_compiler::InterpretedProviderSelections,
    source_completion_accounting:
        source_compiler::compile_time_invocations::SourceCompletionAccounting,
    restricted_build_grants: Option<Box<dyn RestrictedBuildGrants>>,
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

    /// Retain provider helper work charged to this returned activation with its source work.
    pub fn record_return(
        &mut self,
        returned: &crate::build_execution::ReturnedBuild,
    ) -> Result<(), CompileFailure> {
        self.validate_return(returned)?;
        self.source_completion_accounting
            .append(returned.helper_accounting.clone());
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

/*
Admission-to-execution protocol for a single `Build` activation
(`prepare_build_evaluation`, `PreparedBuildEvaluation`).

`prepare_build_evaluation` enforces the strict ordering required before any
authored `build.omg` code can run:
1. Entry selection (`select_build_machine`) and package source-consumption
   commitment derivation require no interpreter or host filesystem resources.
   When a synthesized default `build` machine is used, we reject `artifact_only`
   applications or non-empty `required_outputs` requests up front because a
   default `build` machine cannot stage outputs.
2. Semantic checking (`admission::checking::prepare_admitted_build`) validates the
   `Build` machine and its helpers before any snapshot capture or host effects.
   Package authority narrows what is allowed on top of that semantic floor;
   standalone source never bypasses it. A complete root with no package owner
   yet is also checked whole, before it runs, under a check-only owner
   (`admission::checking::check_subject_before_execution`), and checked again
   under its real owner once Build returns.
3. Filesystem scope preparation (`prepare_filesystem_scope`) and program
   admission (`admit_build_program`) project any restricted host requests
   (`RestrictedBuildRequest`). If the caller supplied `restricted_grants`, each
   request must be admitted before execution; otherwise any non-empty request
   list halts immediately with `CompileFailure::BuildConsentRequired` before the
   reviewed action can execute.
4. The accepted invocation executes under its fresh admission and account.
   The old result cache is deleted; no prior checked result substitutes
   for this source owner, accepted module, or invocation authority.

`PreparedBuildEvaluation` holds the admitted execution
without borrowing the source map or compiler session, allowing the project Build driver
to compile dependency packages while the activation is suspended and then rejoin
its returned activation with the acquired source graph in `complete_with_sources`.
*/
#[cfg(feature = "legacy-typed-trees")]
pub fn prepare_build_evaluation(
    request: BuildEvaluationRequest<'_>,
    timings: &mut CompileTimings,
) -> Result<PreparedBuildEvaluation, CompileFailure> {
    let BuildEvaluationRequest {
        preceding_entries,
        execution_purpose,
        root_path,
        interval,
        check_only_subject,
        build_source,
        sources,
        package_inputs,
        anonymous_source,
        generated_source_custody,
        source_acquisition,
        execution,
        artifact_only,
    } = request;
    if let Some(build_source) = build_source
        && is_side_table_build_evaluation_eligible(
            check_only_subject.is_some(),
            package_inputs.is_some(),
            anonymous_source.is_some(),
            source_acquisition.is_some(),
            !generated_source_custody.is_empty(),
            !preceding_entries.is_empty(),
        )
        && let Some(interval_sources) = interval.source_map()
    {
        let mut scratch = scratch_timings(timings);
        if let Some(prepared) = try_prepare_side_table_from_source_map(
            interval_sources,
            build_source,
            root_path,
            &execution,
            &mut scratch,
        ) {
            timings.extend(&scratch);
            return finish_admitted_side_table_build_evaluation(
                prepared,
                execution_purpose,
                execution,
                SideTableCustodyInputs::default(),
                false,
                artifact_only,
                build_source.is_default(),
            );
        }
    }
    #[cfg(feature = "legacy-typed-trees")]
    {
        let typed = interval.program.as_ref();
        let checks_whole_subject_first =
            execution.checks_whole_subject_first(package_inputs, anonymous_source);
        let BuildExecutionInputs {
            diagnostic_output_bytes,
            programs,
            network,
            interpreter_providers,
            prepared_unsafe_atoms,
            profile: execution_profile,
            directory: build_directory,
            filesystem_sponsor,
            evaluation_sponsor,
            snapshot,
            restricted_grants: mut restricted_build_grants,
            dependency_activation,
        } = execution;
        let build_directory = build_directory.as_deref();
        let snapshot = snapshot.as_ref();
        let build_source = build_source.ok_or_else(|| {
            vec![
                Diagnostic::error("Build execution requires its source-owned selection")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
            ]
        })?;
        let selected_machine = select_build_machine_from_interval(interval, build_source)?;
        if build_source.is_default() && artifact_only {
            return Err(vec![Diagnostic::error(
            "an artifact-only application requires a build machine that completes at least one required output",
        ).with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid)]
        .into());
        } else if build_source.is_default()
            && snapshot.is_some_and(|snapshot| !snapshot.required_outputs().is_empty())
        {
            return Err(vec![
            Diagnostic::error(
                "a required-output request requires a build machine that completes those outputs",
            )
            .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
        ]
            .into());
        }
        let base_source_consumption_commitment = package_inputs
            .map(|packages| {
                package_compilation::derive_package_compilation_subject(
                    interval.source_files(),
                    packages,
                    generated_source_custody,
                )
                .map(|subject| subject.source_consumption_commitment())
            })
            .transpose()?;
        // A complete Build with no package owner yet is checked whole under a
        // check-only owner before it runs, and again under its real owner after it
        // returns.
        let check_only = match (check_only_subject, anonymous_source) {
            (Some(subject), Some(capture)) if checks_whole_subject_first => {
                Some((subject.program.as_ref(), capture))
            }
            _ => None,
        };
        let subject_validation = if dependency_activation {
            BuildSubjectValidation::EntryOnly
        } else if check_only.is_some() {
            BuildSubjectValidation::NeedsOwnerCheck
        } else {
            BuildSubjectValidation::Checked
        };
        let interval_sources = interval.source_map();
        let capture = anonymous_source
            .filter(|owner| {
                package_inputs.is_none() && std::ptr::eq(owner.sources().as_ref(), sources)
            })
            .and_then(|owner| {
                interval_sources
                    .as_ref()
                    .and_then(|map| owner.acquired_for_sources(map))
            });
        let libraries = match source_acquisition {
            Some(stage) => capture
                .and_then(|capture| {
                    interval_sources
                        .as_ref()
                        .and_then(|map| stage.supplied_libraries_for_sources(capture, map))
                })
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
        let (
            prepared,
            mut providers,
            entry_constants,
            source_completion_accounting,
            mut declaration_usage,
        ) = crate::build_execution::admission::checking::prepare_admitted_build(
            typed,
            selected_machine,
            package_inputs,
            anonymous_source,
            &libraries,
            &interpreter_providers,
            subject_validation == BuildSubjectValidation::Checked,
            timings,
        )?;
        providers.admit_prepared_unsafe_atoms(prepared_unsafe_atoms);
        let constants = match check_only {
            Some((subject, capture)) => {
                let (checked_constants, checked_usage) =
                    crate::build_execution::admission::checking::check_subject_before_execution(
                        subject,
                        typed,
                        build_source,
                        capture,
                        &libraries,
                        &interpreter_providers,
                        timings,
                    )
                    .map_err(|failure| {
                        failure
                            .with_source_completion_accounting(source_completion_accounting.clone())
                    })?;
                declaration_usage.extend(&checked_usage);
                checked_constants
            }
            None => entry_constants,
        };
        let result = (|| {
            let filesystem_scope = crate::build_execution::prepare_filesystem_scope(
                root_path,
                package_inputs,
                anonymous_source,
                sources,
                execution_profile,
                build_directory,
                filesystem_sponsor,
                snapshot,
            )?;
            let admitted = crate::build_execution::admit_build_program(
                prepared,
                diagnostic_output_bytes,
                providers,
                selected_machine,
                &filesystem_scope,
                evaluation_sponsor.as_ref(),
                execution_profile,
                artifact_only,
                build_source,
                package_inputs,
                &programs,
                network,
                root_path,
                timings,
            )?;
            let restricted_build_requests = admitted.restricted_build_requests();
            if !restricted_build_requests.is_empty() {
                let site = package_compilation::build_execution::RestrictedBuildSite {
                    subject: restricted_build_grants
                        .as_ref()
                        .and_then(|grants| grants.subject()),
                    entry: admitted.machine.normalized_callable_identity.clone(),
                    program: *admitted
                        .produced
                        .view()
                        .identity()
                        .program_fingerprint
                        .as_bytes(),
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
                        accounting: source_completion_accounting.clone(),
                    });
                }
            }
            let original_sources = capture
                .map(|capture| {
                    let declaration =
                        interval
                            .retain_declaration(selected_machine)
                            .map_err(|reason| {
                                vec![Diagnostic::error(reason).with_refusal_kind(
                                    diagnostics::BuildRefusalKind::BuildEvaluationInvalid,
                                )]
                            })?;
                    let build_entries = package_compilation::PackageBuildEntries::from_selected(
                        capture.canonical_live_root(),
                        capture.tree(),
                        preceding_entries.into_iter().chain([&declaration]),
                    )
                    .map_err(|reason| {
                        vec![Diagnostic::error(reason).with_refusal_kind(
                            diagnostics::BuildRefusalKind::BuildEvaluationInvalid,
                        )]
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
            let arguments = snapshot
                .map(|request| request.arguments())
                .unwrap_or_default();
            let execution = PreparedBuildExecution::prepare(
                admitted,
                execution_purpose,
                original_sources,
                arguments,
            )?;
            Ok(PreparedBuildEvaluation {
                execution,
                restricted_build_requests,
                base_source_consumption_commitment,
                constants,
                interpreter_providers,
                source_completion_accounting: source_completion_accounting.clone(),
                restricted_build_grants,
                subject_validation,
                declaration_usage,
            })
        })();
        result.map_err(|failure: CompileFailure| {
            failure.with_source_completion_accounting(source_completion_accounting)
        })
    }
    #[cfg(not(feature = "legacy-typed-trees"))]
    {
        let _ = (
            sources,
            check_only_subject,
            package_inputs,
            anonymous_source,
            generated_source_custody,
            source_acquisition,
            preceding_entries,
            root_path,
            interval,
            execution_purpose,
            execution,
            artifact_only,
            build_source,
        );
        Err(CompileFailure::Diagnostics(vec![
            Diagnostic::error("side-table Build evaluation was ineligible and legacy TypedTrees fallback is disabled")
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
        ]))
    }
}

fn scratch_timings(timings: &CompileTimings) -> CompileTimings {
    if timings.is_enabled() {
        CompileTimings::enabled()
    } else {
        CompileTimings::default()
    }
}

fn is_side_table_build_evaluation_eligible(
    has_check_only_subject: bool,
    has_package_inputs: bool,
    has_anonymous_source: bool,
    has_source_acquisition: bool,
    has_generated_source_custody: bool,
    has_preceding_entries: bool,
) -> bool {
    !has_check_only_subject
        && !has_package_inputs
        && !has_anonymous_source
        && !has_source_acquisition
        && !has_generated_source_custody
        && !has_preceding_entries
}

struct AdmittedSideTableBuild {
    judgment: source_compiler::SideTableBuildJudgment,
    filesystem_scope: package_compilation::BuildMachineFilesystemScope,
    providers: crate::build_execution::admission::provider_execution::BuildProviderInstallation,
    programs: Arc<crate::build_execution::host::programs::ProgramInstallation>,
}

fn try_prepare_side_table_from_source_map(
    sources: Arc<source_compiler::representations::source_inputs::SourceMap>,
    build_source: package_compilation::BuildSourceSelection,
    root_path: &Path,
    execution: &BuildExecutionInputs,
    timings: &mut CompileTimings,
) -> Option<AdmittedSideTableBuild> {
    try_prepare_side_table_for_entry(
        sources,
        build_source.source_id(),
        build_source.entry(),
        root_path,
        execution,
        timings,
    )
}

fn try_prepare_side_table_for_entry(
    sources: Arc<source_compiler::representations::source_inputs::SourceMap>,
    build_source_id: source_text::SourceId,
    entry: source_text::SourceSpan,
    root_path: &Path,
    execution: &BuildExecutionInputs,
    timings: &mut CompileTimings,
) -> Option<AdmittedSideTableBuild> {
    let selected_roots: Vec<_> = sources
        .files()
        .filter(|file| sources.source_is_selected(file.source_id))
        .map(|file| file.source_id)
        .collect();
    if selected_roots.is_empty() {
        return None;
    }
    let parsed =
        source_compiler::ParsedStageSources::parse(sources, selected_roots, Vec::new()).ok()?;
    let stage = source_compiler::BuildStageSource {
        parsed,
        build_sources: vec![build_source_id],
        pending_imports: Vec::new(),
        entry,
    };
    let judgment = stage.compile_side_table_with_timings(timings).ok()?;
    admit_side_table_build_judgment(judgment, root_path, execution, None, None, &[]).ok()
}

#[derive(Default)]
struct SideTableCustodyInputs<'request> {
    preceding_entries: Vec<&'request source_admission::RetainedDeclaration>,
    package_inputs: Option<&'request PackageCompilationInputs>,
    anonymous_source: Option<&'request package_compilation::AnonymousSourceCapture>,
    generated_source_custody: &'request [(
        source_text::SourceId,
        build_consent::build_output::PackageGeneratedSource,
    )],
    source_acquisition:
        Option<&'request package_compilation::source_assembly::BuildStageAcquisition>,
}

fn admit_side_table_build_judgment(
    judgment: source_compiler::SideTableBuildJudgment,
    root_path: &Path,
    execution: &BuildExecutionInputs,
    package_inputs: Option<&PackageCompilationInputs>,
    anonymous_source: Option<&package_compilation::AnonymousSourceCapture>,
    libraries: &[package_compilation::source_imports::SuppliedBuildLibrary],
) -> Result<AdmittedSideTableBuild, CompileFailure> {
    if let Err(reason) = &judgment.invocation.build_receiver_validation {
        return Err(vec![
            Diagnostic::error(reason.clone())
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid)
                .with_source_span(judgment.invocation.entry_span),
        ]
        .into());
    }
    let module = judgment.invocation.produced.view().module();
    if module.identities.invocation_scope().is_none() {
        return Err(vec![
            Diagnostic::error("side-table Build evaluation requires an Invocation publication")
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
        ]
        .into());
    }
    let fallback_sources =
        source_compiler::representations::source_inputs::SourceMap::from_files(Vec::new());
    let sources = judgment
        .invocation
        .accepted
        .source_map()
        .map(Arc::as_ref)
        .unwrap_or(&fallback_sources);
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
        &judgment.invocation.produced,
        execution.diagnostic_output_bytes,
        &filesystem_scope,
        &execution.network,
        root_path,
    )?;
    let programs = crate::build_execution::host::programs::ProgramInstallation::admit(
        &judgment.invocation.produced,
        &execution.programs,
        &judgment.invocation.entry_name,
        &filesystem_scope,
        &providers.imports,
    )?;
    Ok(AdmittedSideTableBuild {
        judgment,
        filesystem_scope,
        providers,
        programs,
    })
}

fn finish_admitted_side_table_build_evaluation(
    admitted: AdmittedSideTableBuild,
    execution_purpose: artifacts::compile_timings::counters::BuildExecutionPurpose,
    execution: BuildExecutionInputs,
    custody: SideTableCustodyInputs<'_>,
    needs_owner_check: bool,
    artifact_only: bool,
    default_source: bool,
) -> Result<PreparedBuildEvaluation, CompileFailure> {
    let SideTableCustodyInputs {
        preceding_entries,
        package_inputs,
        anonymous_source,
        generated_source_custody,
        source_acquisition,
    } = custody;
    let AdmittedSideTableBuild {
        judgment,
        filesystem_scope,
        providers,
        programs,
    } = admitted;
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
    let mut restricted_build_requests = filesystem_scope.restricted_build_requests(
        evaluation_sponsor.as_ref(),
        artifact_only,
        &package_compilation::build_execution::BuildMachineExecutionMode::Pure,
    );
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
            call.peer,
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
            entry: judgment.invocation.entry_name.clone(),
            program: *judgment
                .invocation
                .produced
                .view()
                .identity()
                .program_fingerprint
                .as_bytes(),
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
    let invocation_sources = judgment.invocation.accepted.source_map();
    let base_source_consumption_commitment = package_inputs
        .map(|packages| {
            let map = invocation_sources.ok_or_else(|| {
                vec![
                    Diagnostic::error("package Build evaluation lost its source map")
                        .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
                ]
            })?;
            package_compilation::derive_package_compilation_subject(
                map.selected_files(),
                packages,
                generated_source_custody,
            )
            .map(|subject| subject.source_consumption_commitment())
        })
        .transpose()?;
    let capture = anonymous_source
        .filter(|_| package_inputs.is_none())
        .and_then(|owner| invocation_sources.and_then(|map| owner.acquired_for_sources(map)));
    let libraries = match source_acquisition {
        Some(stage) => capture
            .and_then(|capture| {
                invocation_sources
                    .and_then(|map| stage.supplied_libraries_for_sources(capture, map))
            })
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
    let original_sources = capture
        .map(|capture| {
            let map = invocation_sources.ok_or_else(|| {
                vec![
                    Diagnostic::error("selected declaration lost its source custody")
                        .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
                ]
            })?;
            let source_file = map.file_at(judgment.invocation.entry_span).ok_or_else(|| {
                vec![
                    Diagnostic::error("selected declaration lost its source custody")
                        .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
                ]
            })?;
            let declaration = source_admission::RetainedDeclaration::from_source_occurrence(
                source_file.clone(),
                judgment.invocation.entry_span.span,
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
    let arguments = snapshot
        .map(|request| request.arguments())
        .unwrap_or_default();
    let evaluated_constants = judgment.invocation.evaluated_constants.clone();
    let declaration_usage = judgment.declaration_usage;
    let execution = PreparedBuildExecution::prepare_side_table(
        judgment.invocation,
        execution_purpose,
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
            folded_under_providers: false,
            read: evaluated_constants,
        },
        interpreter_providers,
        source_completion_accounting: Default::default(),
        restricted_build_grants,
        subject_validation,
        declaration_usage,
    })
}

/// Compile and prepare a [`source_compiler::BuildStageSource`] directly through
/// the zero-`TypedTrees` side-table pipeline and `TerminalBuildHost` admission.
pub fn prepare_build_stage_evaluation(
    stage: source_compiler::BuildStageSource,
    execution_purpose: artifacts::compile_timings::counters::BuildExecutionPurpose,
    root_path: &Path,
    execution: BuildExecutionInputs,
    artifact_only: bool,
    default_source: bool,
    timings: &mut CompileTimings,
) -> Result<PreparedBuildEvaluation, CompileFailure> {
    let judgment = stage.compile_side_table_with_timings(timings)?;
    let admitted =
        admit_side_table_build_judgment(judgment, root_path, &execution, None, None, &[])?;
    finish_admitted_side_table_build_evaluation(
        admitted,
        execution_purpose,
        execution,
        SideTableCustodyInputs::default(),
        false,
        artifact_only,
        default_source,
    )
}

/// Compile, prepare, execute, and settle a [`source_compiler::BuildStageSource`]
/// end-to-end without constructing legacy `TypedTrees`.
pub fn evaluate_build_stage_via_side_tables(
    stage: source_compiler::BuildStageSource,
    execution_purpose: artifacts::compile_timings::counters::BuildExecutionPurpose,
    root_path: &Path,
    execution: BuildExecutionInputs,
    artifact_only: bool,
    default_source: bool,
    timings: &mut CompileTimings,
) -> Result<EvaluatedBuild, CompileFailure> {
    let prepared = prepare_build_stage_evaluation(
        stage,
        execution_purpose,
        root_path,
        execution,
        artifact_only,
        default_source,
        timings,
    )?;
    run_prepared_side_table_build_evaluation(prepared)
}

/// Request for preparing a zero-`TypedTrees` Build evaluation directly from a
/// compiled [`source_compiler::SideTableBuildInvocation`].
pub struct SideTableBuildEvaluationRequest<'request> {
    pub preceding_entries: Vec<&'request source_admission::RetainedDeclaration>,
    pub execution_purpose: artifacts::compile_timings::counters::BuildExecutionPurpose,
    pub root_path: &'request Path,
    pub invocation: source_compiler::SideTableBuildInvocation,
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

/// Prepare a zero-`TypedTrees` Build evaluation from a compiled
/// [`source_compiler::SideTableBuildInvocation`] backed by
/// [`source_compiler::publication::AcceptedTerminalSummary`] and
/// [`source_compiler::publication::ProducedTerminalProgram`].
///
/// Fails closed if the publication is not an `Invocation` artifact, if it
/// requires boundary imports not yet admitted on the side-table path, or if
/// restricted host consent is required and not granted.
pub fn prepare_side_table_build_evaluation(
    request: SideTableBuildEvaluationRequest<'_>,
    _timings: &mut CompileTimings,
) -> Result<PreparedBuildEvaluation, CompileFailure> {
    let SideTableBuildEvaluationRequest {
        preceding_entries,
        execution_purpose,
        root_path,
        invocation,
        package_inputs,
        anonymous_source,
        generated_source_custody,
        source_acquisition,
        needs_owner_check,
        execution,
        artifact_only,
        default_source,
    } = request;
    let libraries = match source_acquisition {
        Some(stage) => {
            let invocation_sources = invocation.accepted.source_map();
            let capture = anonymous_source
                .filter(|_| package_inputs.is_none())
                .and_then(|owner| {
                    invocation_sources.and_then(|map| owner.acquired_for_sources(map))
                });
            capture
                .and_then(|capture| {
                    invocation_sources
                        .and_then(|map| stage.supplied_libraries_for_sources(capture, map))
                })
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error(
                            "the Build library inputs belong to another source activation",
                        )
                        .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
                    ]
                })?
        }
        None => Arc::default(),
    };
    let judgment = source_compiler::SideTableBuildJudgment {
        invocation,
        declaration_usage: Default::default(),
        stats: Default::default(),
    };
    let admitted = admit_side_table_build_judgment(
        judgment,
        root_path,
        &execution,
        package_inputs,
        anonymous_source,
        &libraries,
    )?;
    finish_admitted_side_table_build_evaluation(
        admitted,
        execution_purpose,
        execution,
        SideTableCustodyInputs {
            preceding_entries,
            package_inputs,
            anonymous_source,
            generated_source_custody,
            source_acquisition,
        },
        needs_owner_check,
        artifact_only,
        default_source,
    )
}

/// Prepare, start, advance to completion, and settle a compiled
/// [`source_compiler::SideTableBuildInvocation`] without touching legacy `TypedTrees`.
pub fn evaluate_side_table_build_invocation(
    request: SideTableBuildEvaluationRequest<'_>,
    timings: &mut CompileTimings,
) -> Result<EvaluatedBuild, CompileFailure> {
    let prepared = prepare_side_table_build_evaluation(request, timings)?;
    run_prepared_side_table_build_evaluation(prepared)
}

fn run_prepared_side_table_build_evaluation(
    mut prepared: PreparedBuildEvaluation,
) -> Result<EvaluatedBuild, CompileFailure> {
    let host = prepared.execution().host()?;
    let mut activation = host.start(|_, _| {
        Err(vec![
            Diagnostic::error(
                "side-table Build invocation does not admit external Build providers",
            )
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
                        "standalone side-table Build evaluation does not serve host suspension requests",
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
mod tests {
    use super::*;
    use package_compilation::build_declarations::BuildDeclaration;
    use source_admission::{SourceOrigin, SourceResolutionStratum};
    use source_compiler::representations::source_inputs::SourceMap;
    use source_compiler::{BuildStageSource, ParsedStageSources};
    use source_provenance::DependencyScope;
    use source_text::{SourceSpan, Span};

    const MOCK_BUILD_PRELUDE: &str = r#"
public data BuildProduct<'storage> {
    case Unselected;
    case Package(name: @'storage [u8]);
    case Application(name: @'storage [u8]);
}

public data BuildPackageRoot {
    case Current;
}

public data BuildDirectories {}

public data BuildPlan<'storage> {
    product: BuildProduct<'storage>;
    package_root: BuildPackageRoot;
    directories: BuildDirectories;
}
"#;

    fn add_mock_build_prelude(files: &mut SourceMap) -> source_text::SourceId {
        files
            .add_checked_instance(
                source_admission::source_identity::BUILD_PRELUDE_ROOT.into(),
                MOCK_BUILD_PRELUDE,
                source_admission::source_identity::BUILD_PRELUDE_ROOT.into(),
                None,
                SourceOrigin::Toolchain,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .source_id
    }

    fn compile_build_stage_via_side_tables(
        source: &str,
    ) -> source_compiler::SideTableBuildJudgment {
        let mut files = SourceMap::default();
        let prelude_id = add_mock_build_prelude(&mut files);
        let source_id = files
            .add_checked_instance(
                "build.omg".into(),
                source,
                ".".into(),
                None,
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .source_id;
        let parsed =
            ParsedStageSources::parse(Arc::new(files), vec![prelude_id, source_id], Vec::new())
                .expect("parse build.omg fixture");
        let build_name_offset = source
            .find("machine build")
            .expect("build machine declaration")
            + "machine ".len();
        let entry = SourceSpan::new(
            source_id,
            Span::new(build_name_offset, build_name_offset + "build".len()),
        );
        let stage = BuildStageSource {
            parsed,
            build_sources: vec![source_id],
            pending_imports: Vec::new(),
            entry,
        };
        let mut timings = CompileTimings::default();
        stage
            .compile_side_table_with_timings(&mut timings)
            .expect("compile BuildStageSource via side tables without TypedTrees")
    }

    #[test]
    fn side_table_build_invocation_compiles_and_executes_without_typed_trees() {
        let source = r#"
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches none {
    plan.product = BuildProduct::Package { name: "demo" };
}
"#;
        let judgment = compile_build_stage_via_side_tables(source);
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
        assert_eq!(judgment.invocation.entry_name, "build");

        let mut timings = CompileTimings::default();
        let evaluated = evaluate_side_table_build_invocation(
            SideTableBuildEvaluationRequest {
                preceding_entries: Vec::new(),
                execution_purpose:
                    artifacts::compile_timings::counters::BuildExecutionPurpose::Source,
                root_path: Path::new("."),
                invocation: judgment.invocation,
                package_inputs: None,
                anonymous_source: None,
                generated_source_custody: &[],
                source_acquisition: None,
                needs_owner_check: false,
                execution: BuildExecutionInputs::default(),
                artifact_only: false,
                default_source: false,
            },
            &mut timings,
        )
        .expect("execute SideTableBuildInvocation through TerminalBuildHost");

        match evaluated.configuration.project_declaration.as_ref() {
            Some(BuildDeclaration::Package(package)) => {
                assert_eq!(package.name.as_str(), "demo");
            }
            other => panic!("expected Package(\"demo\"), got {other:?}"),
        }
        assert!(evaluated.configuration.executed_entry.is_some());
    }

    #[test]
    fn side_table_build_host_fails_closed_on_double_start_and_default_artifact_only() {
        let source = r#"
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches none {
    plan.product = BuildProduct::Package { name: "demo" };
}
"#;
        let judgment = compile_build_stage_via_side_tables(source);
        let mut timings = CompileTimings::default();
        let refusal = prepare_side_table_build_evaluation(
            SideTableBuildEvaluationRequest {
                preceding_entries: Vec::new(),
                execution_purpose:
                    artifacts::compile_timings::counters::BuildExecutionPurpose::Source,
                root_path: Path::new("."),
                invocation: judgment.invocation,
                package_inputs: None,
                anonymous_source: None,
                generated_source_custody: &[],
                source_acquisition: None,
                needs_owner_check: false,
                execution: BuildExecutionInputs::default(),
                artifact_only: true,
                default_source: true,
            },
            &mut timings,
        );
        assert!(
            refusal.is_err(),
            "default_source + artifact_only must fail closed"
        );

        let judgment = compile_build_stage_via_side_tables(source);
        let mut prepared = prepare_side_table_build_evaluation(
            SideTableBuildEvaluationRequest {
                preceding_entries: Vec::new(),
                execution_purpose:
                    artifacts::compile_timings::counters::BuildExecutionPurpose::Source,
                root_path: Path::new("."),
                invocation: judgment.invocation,
                package_inputs: None,
                anonymous_source: None,
                generated_source_custody: &[],
                source_acquisition: None,
                needs_owner_check: false,
                execution: BuildExecutionInputs::default(),
                artifact_only: false,
                default_source: false,
            },
            &mut timings,
        )
        .expect("prepare side-table build evaluation");
        let host = prepared.execution().host().expect("issue host");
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
        let judgment = compile_build_stage_via_side_tables(source);
        let mut timings = CompileTimings::default();
        let evaluated = evaluate_side_table_build_invocation(
            SideTableBuildEvaluationRequest {
                preceding_entries: Vec::new(),
                execution_purpose:
                    artifacts::compile_timings::counters::BuildExecutionPurpose::Source,
                root_path: Path::new("."),
                invocation: judgment.invocation,
                package_inputs: None,
                anonymous_source: None,
                generated_source_custody: &[],
                source_acquisition: None,
                needs_owner_check: false,
                execution: BuildExecutionInputs::default(),
                artifact_only: false,
                default_source: false,
            },
            &mut timings,
        )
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
        let mut files = SourceMap::default();
        let prelude = r#"
public data Build {}
public data BuildProduct<'storage> {
    case Unselected;
    case Application(name: @'storage [u8]);
}
public data BuildPackageRoot {
    case Current;
}
public data BuildDirectories {}
public data BuildPlan<'storage> {
    product: BuildProduct<'storage>;
    package_root: BuildPackageRoot;
    directories: BuildDirectories;
}
"#;
        let build_text = r#"
use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "demo_app" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#;
        let main_text = "public machine main() -> u64 reaches none { 0 }\n";
        let build_id = files
            .add_checked_instance(
                "package/build.omg".into(),
                build_text,
                "package".into(),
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
        let main_id = files
            .add_checked_instance(
                "package/main.omg".into(),
                main_text,
                "package".into(),
                None,
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;
        let parsed = ParsedStageSources::parse(
            Arc::new(files),
            vec![build_id, prelude_id, main_id],
            Vec::new(),
        )
        .expect("parse Build::bind sample");
        let build_name_offset = build_text
            .find("machine build")
            .expect("build machine declaration")
            + "machine ".len();
        let stage = BuildStageSource {
            parsed,
            build_sources: vec![build_id],
            pending_imports: Vec::new(),
            entry: SourceSpan::new(
                build_id,
                Span::new(build_name_offset, build_name_offset + "build".len()),
            ),
        };
        let mut timings = CompileTimings::default();
        let judgment = stage
            .compile_side_table_with_timings(&mut timings)
            .expect("compile Build::bind sample via additive side tables without TypedTrees");
        let evaluated = evaluate_side_table_build_invocation(
            SideTableBuildEvaluationRequest {
                preceding_entries: Vec::new(),
                execution_purpose:
                    artifacts::compile_timings::counters::BuildExecutionPurpose::Source,
                root_path: Path::new("."),
                invocation: judgment.invocation,
                package_inputs: None,
                anonymous_source: None,
                generated_source_custody: &[],
                source_acquisition: None,
                needs_owner_check: false,
                execution: BuildExecutionInputs::default(),
                artifact_only: false,
                default_source: false,
            },
            &mut timings,
        )
        .expect("execute compiled Build::bind invocation");
        assert!(matches!(
            evaluated.configuration.project_declaration.as_ref(),
            Some(BuildDeclaration::Application(app)) if app.name.as_str() == "demo_app"
        ));
    }

    #[test]
    fn live_prepare_build_evaluation_and_stage_entrypoint_route_via_side_tables() {
        let source = r#"
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches none {
    plan.product = BuildProduct::Package { name: "live_side_table" };
}
"#;
        // 1. Direct zero-TypedTrees BuildStageSource entrypoint.
        let mut files = SourceMap::default();
        let prelude_id = add_mock_build_prelude(&mut files);
        let source_id = files
            .add_checked_instance(
                "build.omg".into(),
                source,
                ".".into(),
                None,
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .source_id;
        let files = Arc::new(files);
        let parsed =
            ParsedStageSources::parse(Arc::clone(&files), vec![prelude_id, source_id], Vec::new())
                .expect("parse build.omg");
        let build_name_offset = source
            .find("machine build")
            .expect("build machine declaration")
            + "machine ".len();
        let entry = SourceSpan::new(
            source_id,
            Span::new(build_name_offset, build_name_offset + "build".len()),
        );
        let stage = BuildStageSource {
            parsed: parsed.clone(),
            build_sources: vec![source_id],
            pending_imports: Vec::new(),
            entry,
        };
        let mut stage_timings = CompileTimings::enabled();
        let evaluated = evaluate_build_stage_via_side_tables(
            stage,
            artifacts::compile_timings::counters::BuildExecutionPurpose::Source,
            Path::new("."),
            BuildExecutionInputs::default(),
            false,
            false,
            &mut stage_timings,
        )
        .expect("evaluate_build_stage_via_side_tables succeeds without TypedTrees");
        match evaluated.configuration.project_declaration.as_ref() {
            Some(BuildDeclaration::Package(package)) => {
                assert_eq!(package.name.as_str(), "live_side_table");
            }
            other => panic!("expected Package(\"live_side_table\"), got {other:?}"),
        }

        // 2. Live `prepare_build_evaluation` side-table routing helper: eligible build
        //    routes onto the `AcceptedTerminalSummary` host (`uses_side_table_summary`).
        assert!(is_side_table_build_evaluation_eligible(
            false, false, false, false, false, false
        ));
        assert!(!is_side_table_build_evaluation_eligible(
            true, false, false, false, false, false
        ));
        assert!(!is_side_table_build_evaluation_eligible(
            false, true, false, false, false, false
        ));
        let mut live_timings = CompileTimings::enabled();
        let mut scratch = scratch_timings(&live_timings);
        let admitted = try_prepare_side_table_for_entry(
            Arc::clone(&files),
            source_id,
            entry,
            Path::new("."),
            &BuildExecutionInputs::default(),
            &mut scratch,
        )
        .expect("live side-table helper admits eligible build.omg without TypedTrees");
        live_timings.extend(&scratch);
        let mut prepared = finish_admitted_side_table_build_evaluation(
            admitted,
            artifacts::compile_timings::counters::BuildExecutionPurpose::Source,
            BuildExecutionInputs::default(),
            SideTableCustodyInputs::default(),
            false,
            false,
            false,
        )
        .expect("finish admitted side-table build evaluation");
        let host = prepared.execution().host().expect("issue live host");
        assert!(
            host.uses_side_table_summary(),
            "live side-table route must produce an AcceptedTerminalSummary host"
        );
        let mut activation = host
            .start(|_, _| unreachable!("no providers"))
            .expect("start side-table host");
        assert!(matches!(
            activation.advance(100_000).expect("advance"),
            TerminalBuildStep::Returned
        ));
        let returned = activation.complete().expect("complete activation");
        let live_evaluated = prepared
            .complete_with_sources(returned, None)
            .expect("settle live evaluation");
        match live_evaluated.configuration.project_declaration.as_ref() {
            Some(BuildDeclaration::Package(package)) => {
                assert_eq!(package.name.as_str(), "live_side_table");
            }
            other => panic!("expected Package(\"live_side_table\"), got {other:?}"),
        }

        // 3. Zero-TypedTrees constant rejoin settlement (positive + fail-closed negative).
        let judgment = compile_build_stage_via_side_tables(source);
        settle_rejoined_build_slice_from_side_tables(
            &BuildConstants::default(),
            &BuildConstants::default(),
            &judgment.invocation,
            BuildSubjectValidation::Checked,
        )
        .expect("empty constants settle cleanly without TypedTrees");
        let provider_folded = BuildConstants {
            folded_under_providers: true,
            ..Default::default()
        };
        assert!(
            settle_rejoined_build_slice_from_side_tables(
                &provider_folded,
                &BuildConstants::default(),
                &judgment.invocation,
                BuildSubjectValidation::Checked,
            )
            .is_err(),
            "provider-folded constants must fail closed on side-table rejoin"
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
        let judgment = compile_build_stage_via_side_tables(spoof_source);
        let err = judgment
            .invocation
            .build_receiver_validation
            .as_ref()
            .expect_err("spoofed LocalPlan receiver must fail validation");
        assert!(
            err.contains("Build entry receiver must name the exact toolchain BuildPlan type"),
            "unexpected receiver validation error: {err}"
        );
        let refusal = admit_side_table_build_judgment(
            judgment,
            Path::new("."),
            &BuildExecutionInputs::default(),
            None,
            None,
            &[],
        )
        .err()
        .expect("admit_side_table_build_judgment must refuse spoofed LocalPlan receiver");
        let refusal_debug = format!("{refusal:?}");
        assert!(
            refusal_debug
                .contains("Build entry receiver must name the exact toolchain BuildPlan type"),
            "unexpected admission refusal: {refusal_debug}"
        );
    }
}
