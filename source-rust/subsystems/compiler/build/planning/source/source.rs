//! Prepare the complete Build from its captured source and open its Product after settlement.

use super::super::{PlanningServices, refusal};
#[cfg(feature = "legacy-typed-trees")]
use crate::build_execution::{BuildEvaluationRequest, prepare_build_evaluation};

mod build_recheck;
mod handoff_cache;
mod product_queries;
mod successor_providers;
use crate::build_execution::{
    CompileFailure, EvaluatedBuild, PreparedBuildEvaluation, TerminalBuildActivation,
};
use artifacts::compile_timings::{CompileTimings, counters::BuildExecutionPurpose};
use build_recheck::BuildRecheck;
#[doc(hidden)]
pub use build_recheck::test_support as build_recheck_test_support;
pub use build_recheck::{
    OwedBuildRecheck, PendingProduct, rechecks_outlive_caller, with_build_rechecks,
};
use diagnostics::Diagnostic;
use package_compilation::source_assembly::{
    AssembledSyntax, DeferredProductSources, ImmutableSourceParseCheckpoint, ProductEntrySources,
};
use package_compilation::source_imports::{ProductQueryInputs, SuppliedBuildLibrary};
use package_compilation::{BuildExecutionInputs, CapturedLocalSource, PackageCompilationInputs};
use review_evidence::permission_acceptance::TerminalPermissionAcceptance;
#[cfg(feature = "legacy-typed-trees")]
use source_compiler::ProductDeclarations;
use source_compiler::SourcePreparation;
#[cfg(feature = "legacy-typed-trees")]
use source_compiler::TypedBuildInterval;
use source_compiler::representations::source_inputs::SourceMap;
use std::{path::Path, sync::Arc};
use target::TargetProfile;

impl crate::SettledDependency {
    /// Write the Build choices that determine the dependency handoff. File
    /// numbers belong to this compilation's catalogue. Keep the actual author
    /// files and byte ranges when numbering selection operands for comparison.
    pub fn write_handoff_observations(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Option<()> {
        use record_storage::Record;
        let source = self.source.as_ref()?;
        let authors = source.query_authors.as_ref()?;
        let mut evaluated = self.evaluated().clone();
        let build = Arc::make_mut(&mut evaluated.configuration);
        // As in same_product_and_observations, resource usage belongs to
        // the current invocation. Never replace its accounting on a hit.
        build.evaluation_usage = None;
        let mut files = Vec::new();
        let mut invalid = false;
        let mut remap = |span: source_text::SourceSpan| {
            let Some(file) = authors.file_at(span) else {
                invalid = true;
                return span;
            };
            let mut file = file.clone();
            file.source_id = source_text::SourceId(0);
            let index = files
                .iter()
                .position(|saved| saved == &file)
                .unwrap_or_else(|| {
                    files.push(file);
                    files.len() - 1
                });
            source_text::SourceSpan::new(source_text::SourceId(index), span.span)
        };
        for request in &mut build.declared_product_selections {
            Arc::make_mut(request).remap_source_spans(&mut remap);
        }
        for event in &mut build.product_selection_requests {
            Arc::make_mut(&mut event.request).remap_source_spans(&mut remap);
            event.selecting_machine = event.selecting_machine.map(&mut remap);
            if let Some(environment) = &mut event.static_environment {
                Arc::make_mut(environment).remap_source_spans(&mut remap);
            }
        }
        if invalid {
            return None;
        }
        files.write(output).ok()?;
        crate::build_evaluation_result::bundled_record::write_evaluated_build(&evaluated, output)
            .ok()
    }
}

pub enum PlanningSources<'a> {
    Captured(&'a CapturedLocalSource),
    /// The receiving Build has no declaration owner yet. Each library already has its own.
    CapturedWithLibraries {
        source: &'a CapturedLocalSource,
        libraries: Vec<SuppliedBuildLibrary>,
    },
    Successor(super::super::PreparedSuccessor),
    Package(&'a PackageCompilationInputs),
}

pub struct PlanningRequest<'a> {
    pub root: &'a Path,
    pub sources: PlanningSources<'a>,
    pub execution: BuildExecutionInputs,
    pub artifact_only: bool,
}

/// The Build entry and the unopened Product belong to the same source checkpoint.
pub struct PreparedPlanningStage {
    pub(crate) preparations: super::super::BuildPreparations,
    pub(crate) evaluation: PreparedBuildEvaluation,
    pub(crate) source: PlanningSource,
}

#[cfg(feature = "legacy-typed-trees")]
#[derive(Clone)]
struct PreparedProductDeclarations {
    base_inputs: ProductQueryInputs,
    frontier: source_compiler::ProductDeclarationFrontier,
    declarations: ProductDeclarations,
}

#[derive(Clone)]
pub(crate) struct PlanningSource {
    pub(crate) file_imports: source_compiler::FileImportAdvisories,
    pub(crate) declaration_usage: source_compiler::DeclarationUsageAdvisories,
    query_authors: Option<Arc<SourceMap>>,
    query_inputs: Vec<(ProductQueryInputs, usize)>,
    #[cfg(feature = "legacy-typed-trees")]
    query_frontiers: Vec<PreparedProductDeclarations>,
    pub(crate) deferred: DeferredProductSources,
    pub(crate) preparation: SourcePreparation,
    pub(crate) timings: CompileTimings,
    pub(crate) supplied_libraries: Arc<[SuppliedBuildLibrary]>,
    original: Option<PackageCompilationInputs>,
    profile: TargetProfile,
}

pub type RuntimePolicyDecision =
    Result<TerminalPermissionAcceptance, (TargetProfile, Vec<Diagnostic>)>;

/// The opened Product and the exact Build and package graph that admitted it.
pub struct PlannedProduct {
    file_imports: source_compiler::FileImportAdvisories,
    declaration_usage: source_compiler::DeclarationUsageAdvisories,
    pub(crate) supplied_build_libraries: Arc<[SuppliedBuildLibrary]>,
    pub(crate) evaluated: EvaluatedBuild,
    pub(crate) build_profile: TargetProfile,
    pub(crate) runtime_consents: Option<Arc<[RuntimePolicyDecision]>>,
    pub(crate) source: AssembledSyntax,
    pub(crate) package_inputs: Option<PackageCompilationInputs>,
    pub(crate) suppliers: Vec<(semantic_vocabulary::PackageKeyIdentity, PlannedProduct)>,
    pub(crate) preparation: SourcePreparation,
    pub(crate) timings: CompileTimings,
    /// Build work spent opening the dependency Products this one was formed from.
    dependency_timings: CompileTimings,
    /// Work spent resolving and capturing dependency Build handoff declarations.
    handoff_timings: CompileTimings,
}

impl PlannedProduct {
    /// Restrict native and runtime requests to the reviewed Product occurrences of this lock.
    pub fn with_runtime_consents(mut self, accepted: Arc<[RuntimePolicyDecision]>) -> Self {
        self.runtime_consents = Some(accepted);
        self
    }

    /// Captured Products from the same resolver traversal as the receiving Build.
    pub fn with_component_suppliers(
        mut self,
        mut suppliers: Vec<(semantic_vocabulary::PackageKeyIdentity, Self)>,
    ) -> Self {
        if suppliers.len() > 1 {
            let mut strictly_sorted = true;
            for pair in suppliers.windows(2) {
                if pair[0].0 >= pair[1].0 {
                    strictly_sorted = false;
                    break;
                }
            }
            if !strictly_sorted {
                // Stable sort + last-wins compaction preserves `BTreeMap::from_iter` semantics.
                suppliers.sort_by_key(|(package, _)| *package);
                let mut write_index = 0usize;
                for read_index in 0..suppliers.len() {
                    if write_index > 0 && suppliers[write_index - 1].0 == suppliers[read_index].0 {
                        suppliers.swap(write_index - 1, read_index);
                    } else {
                        if write_index != read_index {
                            suppliers.swap(write_index, read_index);
                        }
                        write_index += 1;
                    }
                }
                suppliers.truncate(write_index);
            }
        }
        self.suppliers = suppliers;
        self
    }

    pub fn evaluated(&self) -> &EvaluatedBuild {
        &self.evaluated
    }
    pub fn build_profile(&self) -> TargetProfile {
        self.build_profile
    }
    pub fn source(&self) -> &AssembledSyntax {
        &self.source
    }
    pub fn package_inputs(&self) -> Option<&PackageCompilationInputs> {
        self.package_inputs.as_ref()
    }

    /// Rebinds this already-settled `PlannedProduct` to updated target-level
    /// review inputs (such as accepted semantic bindings or independent
    /// component descriptions) when its source inputs, compilation purpose,
    /// and dependency Build handoffs are identical to the inputs it was
    /// settled under.
    pub fn rebind_package_inputs(
        &mut self,
        inputs: PackageCompilationInputs,
    ) -> Result<(), Vec<Diagnostic>> {
        if !self.suppliers.is_empty() {
            return Err(vec![Diagnostic::error(
                "cannot rebind a settled Product that already holds component suppliers",
            )]);
        }
        let Some(existing) = &self.package_inputs else {
            return Err(vec![Diagnostic::error(
                "settled Product has no package inputs to rebind",
            )]);
        };
        if !existing.same_source_review_inputs(&inputs) {
            return Err(vec![Diagnostic::error(
                "cannot rebind settled Product when source review inputs changed",
            )]);
        }
        self.package_inputs = Some(inputs);
        Ok(())
    }
    /// Source subject carried by `build_handoff`. A Build-purpose handoff
    /// retains the sources consumed before seeding unimported validation-subject
    /// modules so full-package review and `open_pending_for_handoff` produce the
    /// same Build-library handoff; Product handoffs commit to the checked
    /// Product's complete selected sources.
    pub fn handoff_subject(
        &self,
    ) -> Result<package_compilation::PackageCompilationSubject, CompileFailure> {
        let inputs = self
            .package_inputs()
            .ok_or_else(|| refusal("dependency has no acquired package graph".into()))?;
        let source = self.source();
        if inputs.compilation_purpose()
            == package_compilation::build_declarations::DependencyPurpose::Build
        {
            package_compilation::derive_package_compilation_subject_from_map(
                source.handoff_source_files(),
                &source.parsed.files,
                inputs,
                &source.generated_source_custody,
            )
            .map_err(Into::into)
        } else {
            package_compilation::derive_package_compilation_subject_from_map(
                source.parsed.files.selected_files(),
                &source.parsed.files,
                inputs,
                &source.generated_source_custody,
            )
            .map_err(Into::into)
        }
    }

    pub fn build_handoff(
        &self,
        profile: TargetProfile,
    ) -> Result<package_compilation::PackageBuildHandoff, CompileFailure> {
        self.build_handoff_with_timings(profile, &mut CompileTimings::default())
    }

    pub fn build_handoff_with_timings(
        &self,
        profile: TargetProfile,
        timings: &mut CompileTimings,
    ) -> Result<package_compilation::PackageBuildHandoff, CompileFailure> {
        let inputs = self
            .package_inputs()
            .ok_or_else(|| refusal("dependency has no acquired package graph".into()))?;
        let subject = timings.record_result(
            artifacts::compile_timings::StageMeta::new(
                "dependency handoff / bind sources",
                "PlannedProduct",
                "PackageCompilationSubject",
            ),
            || self.handoff_subject(),
        )?;
        let build = &self.evaluated.configuration;
        let handoff = package_compilation::PackageBuildHandoff::from_checked(
            inputs.root(),
            inputs.compilation_purpose(),
            profile,
            Some(self.build_profile),
            subject.dependency_closure().clone(),
            subject.source_consumption_commitment(),
            build.generated_sources.clone(),
        )
        .with_enabled_unsafe_atoms(build.enabled_unsafe_atoms);
        if build.declared_product_selections.is_empty()
            && build.product_selection_requests.is_empty()
            && build.native_formations.is_empty()
            && build.native_binding_requests.is_empty()
        {
            return Ok(handoff);
        }
        let stage = timings.record_result(
            artifacts::compile_timings::StageMeta::new(
                "dependency handoff / select Product",
                "PlannedProduct",
                "ProductStage",
            ),
            || self.product_stage(&[profile]),
        )?;
        let lookup = timings.is_enabled().then(std::time::Instant::now);
        let cache = source_compiler::core_artifact_backend().and_then(|backend| {
            handoff_cache::Entry::new(
                backend,
                stage.source().declaration_source_key()?,
                &handoff,
                build,
            )
        });
        if let Some(entry) = &cache
            && let Some(saved) = entry.load()
        {
            timings.add_completed(
                artifacts::compile_timings::StageMeta::new(
                    "dependency handoff / reuse admitted declarations",
                    "ProductStage",
                    "PackageBuildHandoff",
                ),
                lookup.map_or(0, |started| started.elapsed().as_micros()),
            );
            return Ok(saved);
        }
        #[cfg(feature = "legacy-typed-trees")]
        let declarations = source_compiler::package_handoff_declarations_with_timings(
            stage.source(),
            &build.native_formations,
            timings,
        )?;
        #[cfg(not(feature = "legacy-typed-trees"))]
        let declarations: source_compiler::PackageHandoffDeclarations = {
            let _ = (&stage, &build.native_formations, &timings);
            source_compiler::PackageHandoffDeclarations {
                providers: Vec::new(),
                native: Vec::new(),
                intents: Vec::new(),
                deferred_services: Vec::new(),
            }
        };
        let handoff = handoff
            .with_retained_provider_selections(
                declarations.providers,
                build
                    .observation_summary
                    .as_ref()
                    .map(|summary| summary.identity().digest()),
            )
            .map_err(|why| refusal(why.to_owned()))?
            .with_deferred_services(declarations.deferred_services);
        let handoff = handoff
            .with_native_binding_outputs(
                declarations.native,
                declarations.intents,
                build.config.native_binding_evaluation.clone(),
            )
            .map_err(refusal)?;
        if let Some(entry) = cache {
            entry.save(&handoff);
        }
        Ok(handoff)
    }

    pub fn attribute_diagnostics(&self, rows: &mut [Diagnostic]) {
        package_compilation::attribute_diagnostics(
            rows,
            &self.source.parsed.files,
            self.package_inputs(),
        );
    }

    /// Fold all prepared dependencies into the same invocation's import warnings.
    pub fn collect_file_imports(&self, uses: &mut source_compiler::FileImportAdvisories) {
        uses.extend(&self.file_imports);
        for (_, supplier) in &self.suppliers {
            supplier.collect_file_imports(uses);
        }
    }

    /// Fold this validation subject's Build-stage declaration usage into the invocation's advisories.
    pub fn collect_declaration_usage(
        &self,
        uses: &mut source_compiler::DeclarationUsageAdvisories,
    ) {
        uses.extend(&self.declaration_usage);
    }

    pub fn preparation(&self) -> &SourcePreparation {
        &self.preparation
    }

    /// Release the invocation's retained parsed-unit table and source catalogue
    /// on this Product and its dependency suppliers once project opening completes.
    pub fn release_catalogue(&self) {
        self.preparation.release_catalogue();
        for (_, supplier) in &self.suppliers {
            supplier.release_catalogue();
        }
    }

    /// Release Build-stage frontend snapshots on this Product and its dependency
    /// suppliers while keeping the shared source catalogue and parsed-unit table
    /// intact for any packages or targets still opening.
    pub fn release_frontend_caches(&self) {
        self.preparation.release_retained_frontends();
        for (_, supplier) in &self.suppliers {
            supplier.release_frontend_caches();
        }
    }
    pub fn timings(&self) -> &CompileTimings {
        &self.timings
    }

    /// Attribute the Build work of the dependency Products this one consumed.
    pub fn with_dependency_timings(mut self, timings: CompileTimings) -> Self {
        self.dependency_timings = timings;
        self
    }

    /// Phases spent planning and opening this Product's dependencies.
    pub fn dependency_timings(&self) -> &CompileTimings {
        &self.dependency_timings
    }

    /// Attribute work spent forming dependency Build handoffs for this Product.
    pub fn with_handoff_timings(mut self, timings: CompileTimings) -> Self {
        self.handoff_timings = timings;
        self
    }

    /// Phases spent resolving and capturing dependency Build handoffs.
    pub fn handoff_timings(&self) -> &CompileTimings {
        &self.handoff_timings
    }
}

pub fn prepare(
    request: PlanningRequest<'_>,
    preparation: SourcePreparation,
    timings: CompileTimings,
) -> Result<PreparedPlanningStage, CompileFailure> {
    prepare_in_project(request, preparation, &mut Default::default(), timings)
}

pub struct AssembledPlanningStage {
    root: std::path::PathBuf,
    preparations: super::super::BuildPreparations,
    execution: BuildExecutionInputs,
    profile: TargetProfile,
    supplied_libraries: Arc<[SuppliedBuildLibrary]>,
    assembled: AssembledSyntax,
    preparation: SourcePreparation,
    timings: CompileTimings,
    original: Option<PackageCompilationInputs>,
    artifact_only: bool,
}

pub fn prepare_in_project(
    request: PlanningRequest<'_>,
    preparation: SourcePreparation,
    project_core: &mut package_compilation::source_assembly::ProjectCore,
    timings: CompileTimings,
) -> Result<PreparedPlanningStage, CompileFailure> {
    let assembled = assemble_in_project(request, preparation, project_core, timings)?;
    finish_assembled_in_project(assembled)
}

/// Assemble a Build stage against the shared project source catalogue and
/// bundled core so callers can assign `SourceId`s in deterministic order before
/// running resolution, lowering, and checking on worker threads.
pub fn assemble_in_project(
    request: PlanningRequest<'_>,
    preparation: SourcePreparation,
    project_core: &mut package_compilation::source_assembly::ProjectCore,
    mut timings: CompileTimings,
) -> Result<AssembledPlanningStage, CompileFailure> {
    use package_compilation::source_assembly::CapturedBuildEntry;
    let requested_profile = request
        .execution
        .snapshot
        .as_ref()
        .and_then(|snapshot| snapshot.profile_name())
        .map(str::to_owned);
    let mut entry = match requested_profile.as_deref() {
        Some(name) => CapturedBuildEntry::Profile {
            path: request.root,
            name,
        },
        None => CapturedBuildEntry::Initial(request.root),
    };
    let mut preparations = super::super::BuildPreparations::default();
    let successor_source;
    let successor_owner;
    let mut execution = request.execution;
    let (inputs, capture, supplied_libraries) = match request.sources {
        PlanningSources::Captured(capture) => (None, Some(capture), Vec::new()),
        PlanningSources::CapturedWithLibraries { source, libraries } => {
            (None, Some(source), libraries)
        }
        PlanningSources::Successor(successor) => {
            if successor.path != request.root {
                return Err(refusal(
                    "the requested entry differs from the preparing Build's selection".into(),
                ));
            }
            execution.prepared_unsafe_atoms = successor.enabled_unsafe_atoms;
            execution.interpreter_providers = successor.providers;
            successor_source = successor.capture;
            successor_owner = successor.source_owner;
            preparations = successor.preparations;
            // Only the selected package and explicitly returned runtime mounts cross this handoff.
            execution.snapshot = preparations
                .package_capture
                .take()
                .map(package_compilation::BuildSnapshotRequest::new);
            if !successor.directories.is_empty() {
                let snapshot = execution.snapshot.take().unwrap_or_else(|| {
                    package_compilation::BuildSnapshotRequest::for_activation(false)
                });
                execution.snapshot =
                    Some(snapshot.with_successor_directories(successor.directories));
            }
            entry = CapturedBuildEntry::Successor {
                path: request.root,
                source_owner: successor_owner.as_ref(),
                previous_build_files: &preparations.files,
            };
            (None, Some(&successor_source), successor.libraries)
        }
        PlanningSources::Package(inputs) => (Some(inputs), None, Vec::new()),
    };
    let supplied_libraries: Arc<[_]> = supplied_libraries.into();
    let mut execution = execution.resolve_compilation_defaults(inputs, capture.is_some());
    preparations.package_capture = execution
        .snapshot
        .as_ref()
        .map(|request| request.capture().clone());
    let profile = execution.profile.ok_or_else(|| {
        vec![
            Diagnostic::error(
                "Build execution requires an explicit profile on an uncatalogued host",
            )
            .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
        ]
    })?;
    for library in supplied_libraries.iter() {
        library
            .require_execution_profile(profile)
            .map_err(refusal)?;
    }
    execution.admit_interpreter_providers(inputs, &supplied_libraries)?;
    let started = timings.is_enabled().then(std::time::Instant::now);
    let assembled = {
        let mut catalogue = preparation.catalogue()?;
        let checkpoint = ImmutableSourceParseCheckpoint::prepare_in_project(
            entry,
            inputs,
            capture,
            project_core,
            &mut timings,
            &mut catalogue,
        )?;
        if supplied_libraries.is_empty() {
            checkpoint
                .assemble(
                    inputs,
                    &execution.interpreter_providers,
                    &mut timings,
                    &mut catalogue,
                )?
                .1
        } else {
            checkpoint.assemble_supplied_build_libraries(
                Arc::clone(&supplied_libraries),
                &execution.interpreter_providers,
                &mut timings,
                &mut catalogue,
            )?
        }
    };
    if let Some(started) = started {
        timings.add_completed(
            artifacts::compile_timings::StageMeta::new(
                "Build/assemble",
                "CapturedBuildEntry",
                "AssembledSyntax",
            ),
            started.elapsed().as_micros(),
        );
    }
    Ok(AssembledPlanningStage {
        root: request.root.to_path_buf(),
        preparations,
        execution,
        profile,
        supplied_libraries,
        assembled,
        preparation,
        timings,
        original: inputs.cloned(),
        artifact_only: request.artifact_only,
    })
}

/// Complete resolution, lowering, checking, and evaluation preparation for an
/// already assembled Build stage.
pub fn finish_assembled_in_project(
    stage: AssembledPlanningStage,
) -> Result<PreparedPlanningStage, CompileFailure> {
    let AssembledPlanningStage {
        root,
        mut preparations,
        execution,
        profile,
        supplied_libraries,
        assembled,
        preparation,
        mut timings,
        original,
        artifact_only,
    } = stage;
    let inputs = original.as_ref();
    let root = root.as_path();
    if let Some(build_source) = assembled.build_source
        && execution.interpreter_providers.is_empty()
        && let Ok(stage) = assembled.build_stage_source()
    {
        let mut scratch = if timings.is_enabled() {
            CompileTimings::enabled()
        } else {
            CompileTimings::default()
        };
        if let Ok(interval) = stage.prepare_side_table(&mut scratch) {
            let needs_provisional_check = execution
                .checks_whole_subject_first(inputs, assembled.anonymous_owner.as_ref())
                && interval.requires_provisional_subject_check(
                    &assembled.build_scope_sources,
                    Some(build_source.entry()),
                );
            let provisional_usage = if needs_provisional_check {
                let check_only_stage = {
                    let mut catalogue = preparation.catalogue()?;
                    assembled.check_only_build_stage_source(&mut catalogue)?
                };
                check_only_stage.and_then(|stage| {
                    check_provisional_subject_via_side_tables(stage, &mut scratch)
                })
            } else {
                Some(source_compiler::DeclarationUsageAdvisories::default())
            };
            if let Some(provisional_usage) = provisional_usage
                && let Ok(entry_item) = interval.selected_machine_at(build_source.entry())
                && let Ok(judgment) = interval.judge_and_publish_with_timings(
                    entry_item,
                    terminal_codec::TerminalPublication::Invocation,
                    &mut scratch,
                )
            {
                if let Err(reason) = &judgment.invocation.build_receiver_validation {
                    return Err(locate_failure(
                        vec![
                            Diagnostic::error(reason.clone())
                                .with_refusal_kind(
                                    diagnostics::BuildRefusalKind::BuildAdmissionInvalid,
                                )
                                .with_source_span(judgment.invocation.entry_span),
                        ]
                        .into(),
                        &assembled.parsed.files,
                        inputs,
                    ));
                }
                if judgment
                    .invocation
                    .evaluated_constants
                    .iter()
                    .all(|read| read.value.is_some())
                    && let Some(query_authors) = judgment.invocation.accepted.source_map().cloned()
                    && can_admit_side_table_build_without_moving_execution(
                        &judgment.invocation,
                        root,
                        &execution,
                        inputs,
                        assembled.anonymous_owner.as_ref(),
                    )
                {
                    let preceding_entries = preparations.stages
                        [preparations.first_stage_in_package..]
                        .iter()
                        .map(|(_, stage)| {
                            stage
                                .configuration
                                .executed_entry
                                .as_ref()
                                .map(|entry| &entry.declaration)
                                .ok_or_else(|| {
                                    refusal(
                                        "a preparing Build lost its entered declaration".to_owned(),
                                    )
                                })
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    timings.extend(&scratch);
                    let mut side_table_usage = judgment.declaration_usage;
                    side_table_usage.extend(&provisional_usage);
                    let evaluation = crate::build_execution::prepare_side_table_build_evaluation(
                        crate::build_execution::SideTableBuildEvaluationRequest {
                            preceding_entries,
                            execution_purpose: BuildExecutionPurpose::Source,
                            root_path: root,
                            invocation: judgment.invocation,
                            package_inputs: inputs,
                            anonymous_source: assembled.anonymous_owner.as_ref(),
                            generated_source_custody: &assembled.generated_source_custody,
                            source_acquisition: assembled.build_source_acquisition.as_ref(),
                            needs_owner_check: needs_provisional_check,
                            execution,
                            artifact_only,
                            default_source: build_source.is_default(),
                        },
                        &mut timings,
                    )
                    .map_err(|failure| locate_failure(failure, &assembled.parsed.files, inputs))?;
                    let file_imports = std::mem::take(&mut preparations.file_imports);
                    let mut declaration_usage = std::mem::take(&mut preparations.declaration_usage);
                    declaration_usage.extend(&side_table_usage);
                    declaration_usage.extend(evaluation.declaration_usage());
                    return Ok(PreparedPlanningStage {
                        preparations,
                        evaluation,
                        source: PlanningSource {
                            file_imports,
                            declaration_usage,
                            supplied_libraries,
                            query_authors: Some(query_authors),
                            query_inputs: Vec::new(),
                            #[cfg(feature = "legacy-typed-trees")]
                            query_frontiers: Vec::new(),
                            deferred: deferred(assembled)?,
                            preparation,
                            timings,
                            original,
                            profile,
                        },
                    });
                }
            }
        }
    }
    let started = timings.is_enabled().then(std::time::Instant::now);
    #[cfg(feature = "legacy-typed-trees")]
    {
        let interval = resolve(
            &assembled,
            &preparation,
            profile,
            inputs,
            &supplied_libraries,
            source_compiler::BuildSourceCheck {
                providers: &execution.interpreter_providers,
                check_entry_file: !execution.dependency_activation,
            },
            &mut timings,
        )?;
        if let Some(started) = started {
            timings.add_completed(
                artifacts::compile_timings::StageMeta::new(
                    "Build/resolve",
                    "AssembledSyntax",
                    "BuildInterval",
                ),
                started.elapsed().as_micros(),
            );
        }
        // A dependency Build checks only what its entry reaches, so typing its
        // file under a check-only owner would produce a subject nothing judges.
        // Likewise, a root Build with no boundary traits, no implementations, and no
        // non-entry machines has nothing beyond the entry machine already checked.
        let check_only_subject = if execution
            .checks_whole_subject_first(inputs, assembled.anonymous_owner.as_ref())
            && interval.requires_provisional_subject_check(
                &assembled.build_scope_sources,
                assembled
                    .build_source
                    .map(package_compilation::source_assembly::BuildSourceSelection::entry),
            ) {
            check_only_subject(
                &assembled,
                &preparation,
                profile,
                &supplied_libraries,
                &execution.interpreter_providers,
                &mut timings,
            )?
        } else {
            None
        };
        let started = timings.is_enabled().then(std::time::Instant::now);
        let evaluation = prepare_build_evaluation(
            BuildEvaluationRequest {
                preceding_entries: preparations.stages[preparations.first_stage_in_package..]
                    .iter()
                    .map(|(_, stage)| {
                        stage
                            .configuration
                            .executed_entry
                            .as_ref()
                            .map(|entry| &entry.declaration)
                            .ok_or_else(|| {
                                refusal("a preparing Build lost its entered declaration".to_owned())
                            })
                    })
                    .collect::<Result<_, _>>()?,
                execution_purpose: BuildExecutionPurpose::Source,
                root_path: root,
                interval: &interval,
                check_only_subject: check_only_subject.as_ref(),
                build_source: assembled.build_source,
                sources: &assembled.parsed.files,
                package_inputs: inputs,
                anonymous_source: assembled.anonymous_owner.as_ref(),
                generated_source_custody: &assembled.generated_source_custody,
                execution,
                source_acquisition: assembled.build_source_acquisition.as_ref(),
                artifact_only,
            },
            &mut timings,
        )
        .map_err(|failure| {
            let failure = locate_failure(failure, &assembled.parsed.files, inputs);
            // The check-only subject types the Build's files again under a
            // provisional owner, so its refusals name those copies.
            match check_only_subject
                .as_ref()
                .and_then(|subject| subject.source_map())
            {
                Some(copies) => locate_failure(failure, &copies, inputs),
                None => failure,
            }
        })?;
        if let Some(started) = started {
            timings.add_completed(
                artifacts::compile_timings::StageMeta::new(
                    "Build/prepare evaluation",
                    "BuildInterval",
                    "BuildEvaluation",
                ),
                started.elapsed().as_micros(),
            );
        }
        let mut file_imports = std::mem::take(&mut preparations.file_imports);
        interval.observe_file_imports(&assembled.parsed, &mut file_imports);
        let mut declaration_usage = std::mem::take(&mut preparations.declaration_usage);
        declaration_usage.extend(evaluation.declaration_usage());
        Ok(PreparedPlanningStage {
            preparations,
            evaluation,
            source: PlanningSource {
                file_imports,
                declaration_usage,
                supplied_libraries,
                query_authors: interval.source_map(),
                query_inputs: Vec::new(),
                query_frontiers: Vec::new(),
                deferred: deferred(assembled)?,
                preparation,
                timings,
                original,
                profile,
            },
        })
    }
    #[cfg(not(feature = "legacy-typed-trees"))]
    {
        let _ = (assembled, preparation, profile, inputs, timings, execution);
        Err(refusal(
            "Build stage did not complete on the side-table path and legacy-typed-trees is disabled"
                .into(),
        ))
    }
}

/// Type the complete root Build again with its own files under a check-only
/// owner, so the whole file is checked before Build runs.
#[cfg(feature = "legacy-typed-trees")]
fn check_only_subject(
    assembled: &AssembledSyntax,
    preparation: &SourcePreparation,
    profile: TargetProfile,
    libraries: &[SuppliedBuildLibrary],
    providers: &source_compiler::InterpretedProviderSelections,
    timings: &mut CompileTimings,
) -> Result<Option<TypedBuildInterval>, CompileFailure> {
    let stage = {
        let mut catalogue = preparation.catalogue()?;
        assembled.check_only_build_stage_source(&mut catalogue)?
    };
    let Some(stage) = stage else {
        return Ok(None);
    };
    let check_owner = assembled
        .anonymous_owner
        .as_ref()
        .filter(|_| !libraries.is_empty())
        .map(|capture| capture.provisional_check_owner())
        .transpose()
        .map_err(refusal)?;
    let scope = SuppliedBuildLibrary::declaration_scope(libraries, check_owner).map(Arc::new);
    stage
        .prepare_with_timings(
            preparation,
            profile.target_name(),
            scope,
            source_compiler::BuildSourceCheck {
                providers,
                check_entry_file: true,
            },
            timings,
        )
        .map(Some)
        .map_err(|rows| locate_failure(rows.into(), &assembled.parsed.files, None))
}

#[cfg(feature = "legacy-typed-trees")]
fn resolve(
    assembled: &AssembledSyntax,
    preparation: &SourcePreparation,
    profile: TargetProfile,
    inputs: Option<&PackageCompilationInputs>,
    libraries: &[SuppliedBuildLibrary],
    check: source_compiler::BuildSourceCheck<'_>,
    timings: &mut CompileTimings,
) -> Result<TypedBuildInterval, CompileFailure> {
    let scope = inputs
        .map(|inputs| {
            inputs.declaration_scope(
                package_compilation::build_declarations::DependencyPurpose::Build,
            )
        })
        .or_else(|| SuppliedBuildLibrary::declaration_scope(libraries, assembled.build_owner()))
        .map(Arc::new);
    let stage = assembled.build_stage_source()?;
    let prepared =
        stage.prepare_with_timings(preparation, profile.target_name(), scope, check, timings);
    prepared.map_err(|rows| locate_failure(rows.into(), &assembled.parsed.files, inputs))
}

/// Judge every user machine and conformance in a provisional check-only stage
/// via Stage 02–06 additive side-tables (`entry_specialization: None`).
pub(super) fn check_provisional_subject_via_side_tables(
    stage: source_compiler::BuildStageSource,
    timings: &mut CompileTimings,
) -> Option<source_compiler::DeclarationUsageAdvisories> {
    let interval = stage.prepare_side_table(timings).ok()?;
    let (_constants, usage) = interval.check_whole_subject_with_timings(timings).ok()?;
    Some(usage)
}

/// Pre-check that a compiled [`source_compiler::SideTableBuildInvocation`] can
/// be admitted by the zero-`TypedTrees` Build host before moving `execution`
/// out of `prepare_in_project`. Admits interpreted providers, `Build::*` host
/// boundary bindings (`Request`, `Binding`, `Filesystem`), and awaited
/// `ProviderReadiness` boundaries while failing closed on any unbound foreign
/// boundary import.
fn can_admit_side_table_build_without_moving_execution(
    invocation: &source_compiler::SideTableBuildInvocation,
    root_path: &Path,
    execution: &BuildExecutionInputs,
    package_inputs: Option<&PackageCompilationInputs>,
    anonymous_source: Option<&package_compilation::AnonymousSourceCapture>,
) -> bool {
    use source_compiler::representations::declaration_selection::BuildSelectionRequest;

    if invocation.build_receiver_validation.is_err() {
        return false;
    }
    let artifact = invocation.produced.view();
    if artifact.module().identities.invocation_scope().is_none() {
        return false;
    }
    let Ok(checked) = psi_provider_selections::logical_reach::admit_interpreted_providers(
        artifact,
        Some(semantic_vocabulary::source_selections::ProductTarget::Interpreter.canonical_name()),
    ) else {
        return false;
    };
    let Some(requests) = invocation.produced.build_requests().calls_for(artifact) else {
        return false;
    };
    let Some(bindings) = invocation.produced.build_bindings().calls_for(artifact) else {
        return false;
    };
    let Some(queries) = invocation.produced.build_bindings().queries_for(artifact) else {
        return false;
    };
    let Some(filesystem) = invocation.produced.build_filesystem().calls_for(artifact) else {
        return false;
    };

    let mut awaited = Vec::new();
    let mut host_imports =
        Vec::with_capacity(requests.len() + bindings.len() + queries.len() + filesystem.len());
    for call in requests.iter() {
        host_imports.push(call.site.boundary);
    }
    for call in bindings.iter() {
        host_imports.push(call.site.boundary);
        if let BuildSelectionRequest::ProviderReadiness(request) = &call.request {
            awaited.extend_from_slice(&request.requirement.boundaries);
        }
    }
    for call in queries.iter() {
        host_imports.push(call.site.boundary);
    }
    for call in filesystem.iter() {
        host_imports.push(call.site.boundary);
    }
    host_imports.sort_unstable();
    host_imports.dedup();
    awaited.sort_unstable();
    awaited.dedup();

    let Ok(program) = terminal_interpreter::TerminalProgram::borrow(artifact) else {
        return false;
    };
    let Ok(mut supplies) =
        program.admit_runtime_supplies(terminal_interpreter::TerminalRuntimeSupplyRequest {
            installation: Some(&checked),
            native_code_layouts: None,
            host_imports: &host_imports,
            external_completions: &[],
            entry: None,
            x86_flags: None,
            memory_ordering: None,
            target_machines: None,
            target_layouts: None,
        })
    else {
        return false;
    };
    for &boundary in &awaited {
        let Ok(next) = program.defer_component(supplies, boundary) else {
            return false;
        };
        supplies = next;
    }
    let Ok(demand) = program.execution_requirements(Some(&supplies)) else {
        return false;
    };
    if !demand.missing_providers.is_empty()
        || demand.imports.iter().any(|slot| {
            host_imports.binary_search(slot).is_err() && awaited.binary_search(slot).is_err()
        })
    {
        return false;
    }
    let fallback_sources = SourceMap::from_files(Vec::new());
    let sources = invocation
        .accepted
        .source_map()
        .map(Arc::as_ref)
        .unwrap_or(&fallback_sources);
    crate::build_execution::prepare_filesystem_scope(
        root_path,
        package_inputs,
        anonymous_source,
        sources,
        execution.profile,
        execution.directory.as_deref(),
        execution.filesystem_sponsor.clone(),
        execution.snapshot.as_ref(),
    )
    .is_ok()
}

/// Compile, execute, and settle an eligible [`source_compiler::BuildStageSource`]
/// directly through the zero-`TypedTrees` side-table pipeline without
/// constructing [`TypedBuildInterval`].
#[allow(dead_code)]
pub fn evaluate_build_stage_via_side_tables(
    stage: source_compiler::BuildStageSource,
    root_path: &Path,
    execution: BuildExecutionInputs,
    artifact_only: bool,
    default_source: bool,
    timings: &mut CompileTimings,
) -> Result<EvaluatedBuild, CompileFailure> {
    crate::build_execution::evaluate_build_stage_via_side_tables(
        stage,
        BuildExecutionPurpose::Source,
        root_path,
        execution,
        artifact_only,
        default_source,
        timings,
    )
}

/// Resolve and type an assembled Build stage over frozen `SyntaxTrees` and
/// Stage 02–03 additive side-tables without constructing legacy `TypedTrees`.
#[allow(dead_code)]
pub fn prepare_build_interval_via_side_tables(
    assembled: &AssembledSyntax,
    inputs: Option<&PackageCompilationInputs>,
    timings: &mut CompileTimings,
) -> Result<source_compiler::SideTableBuildInterval, CompileFailure> {
    let stage = assembled.build_stage_source()?;
    stage
        .prepare_side_table(timings)
        .map_err(|rows| locate_failure(rows.into(), &assembled.parsed.files, inputs))
}

/// Compile, judge, and publish an assembled Build stage end-to-end through
/// Stages `02 -> 07` (`TerminalPublication::Invocation`) over additive
/// side-tables without constructing legacy `TypedTrees`.
#[allow(dead_code)]
pub fn compile_build_stage_via_side_tables(
    assembled: &AssembledSyntax,
    inputs: Option<&PackageCompilationInputs>,
    timings: &mut CompileTimings,
) -> Result<source_compiler::SideTableBuildJudgment, CompileFailure> {
    let stage = assembled.build_stage_source()?;
    stage
        .compile_side_table_with_timings(timings)
        .map_err(|rows| locate_failure(rows.into(), &assembled.parsed.files, inputs))
}

fn locate_failure(
    mut failure: CompileFailure,
    sources: &SourceMap,
    inputs: Option<&PackageCompilationInputs>,
) -> CompileFailure {
    match &mut failure {
        CompileFailure::Diagnostics(rows)
        | CompileFailure::SourceCompletion {
            diagnostics: rows, ..
        } => {
            package_compilation::attribute_diagnostics(rows, sources, inputs);
        }
        CompileFailure::BuildConsentRequired { .. } => {}
    }
    failure
}

fn deferred(assembled: AssembledSyntax) -> Result<DeferredProductSources, CompileFailure> {
    assembled.product_sources.ok_or_else(|| {
        vec![
            Diagnostic::error(
                "project Build lost the Product roots deferred by its package capture",
            )
            .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
        ]
        .into()
    })
}

impl PlanningSource {
    /// Release this owner's Build snapshots when no recheck is pending.
    /// Other owners keep their pool. A later full-package check can use the
    /// shared source catalogue and parsed files to type the Build again.
    pub(crate) fn release_unused_build_frontends(&mut self, evaluated: &EvaluatedBuild) {
        if !BuildRecheck::required(evaluated) {
            self.preparation.frontends = Default::default();
        }
    }

    pub(crate) fn retain_build_files(&self, root: &Path, previous: &mut Vec<std::path::PathBuf>) {
        if let Some(authors) = &self.query_authors {
            for file in authors.selected_files().filter(|file| {
                file.package_root == root
                    && file.dependency_scope == source_provenance::DependencyScope::Build
            }) {
                if !previous.contains(&file.path) {
                    previous.push(file.path.clone());
                }
            }
        }
    }

    pub(crate) fn provide(
        &self,
        owner: semantic_vocabulary::PackageKeyIdentity,
        declaration: &str,
        services: &mut impl PlanningServices,
    ) -> Result<crate::build_execution::ProducedBuildProvider, CompileFailure> {
        let mut available = self
            .supplied_libraries
            .iter()
            .filter_map(|library| library.provider_handoff(owner))
            .chain(self.original.iter().flat_map(|inputs| {
                inputs
                    .dependency_build_handoff_instances()
                    .filter(move |(scope, handoff)| {
                        *scope == package_compilation::build_declarations::DependencyPurpose::Build
                            && handoff.package() == owner
                    })
                    .map(|(_, handoff)| handoff)
            }));
        let selected = available.next().ok_or_else(|| {
            refusal(
                "Build provider requires an implementation from an invoker-supplied library".into(),
            )
        })?;
        if available.any(|other| other != selected) {
            return Err(refusal(
                "Build libraries disagree on the source of the selected provider".into(),
            ));
        }
        let product = services.provider_product(selected)?;
        if product.build_handoff(self.profile)? != *selected {
            return Err(refusal(
                "Build provider Product differs from the supplied library handoff".into(),
            ));
        }
        product
            .product_stage(&[self.profile])?
            .produce_build_provider(self.profile, declaration)
            .map_err(Into::into)
    }

    fn named_source(
        &self,
        activation: &TerminalBuildActivation,
        services: &mut impl PlanningServices,
    ) -> Result<PackageCompilationInputs, CompileFailure> {
        let graph = match &self.original {
            Some(original) => original.clone(),
            None => services
                .declared_source(activation)?
                .ok_or_else(|| refusal("named Build requires its acquired root".into()))?,
        };
        let declaration = activation.project_declaration().map_err(refusal)?;
        let name = match &declaration {
            package_compilation::build_declarations::BuildDeclaration::Package(package) => {
                &package.name
            }
            package_compilation::build_declarations::BuildDeclaration::Application(application) => {
                &application.name
            }
            package_compilation::build_declarations::BuildDeclaration::SharedLibrary(library) => {
                &library.name
            }
            package_compilation::build_declarations::BuildDeclaration::Workspace(_) => {
                return Err(refusal("workspace has no named Product root".into()));
            }
        };
        if graph.package_name(graph.root()) != Some(name.as_str())
            || graph.root_role() != declaration.kind()
        {
            return Err(refusal(
                "acquired source differs from the executed Build declaration".into(),
            ));
        }
        Ok(graph)
    }

    /// Open the Product and check its returned Build again on the Product's
    /// sources before returning it.
    pub(crate) fn open_product(
        self,
        evaluated: EvaluatedBuild,
        inputs: Option<&PackageCompilationInputs>,
    ) -> Result<PlannedProduct, CompileFailure> {
        let product = self.open_unchecked(evaluated, inputs, false)?;
        match BuildRecheck::owed_by(&product) {
            None => Ok(product),
            Some((recheck, owed)) => {
                let checked = recheck.run();
                product.settle_recheck(Some(owed), Some(checked))
            }
        }
    }

    /// Open the Product and start checking its returned Build again on the
    /// Product's sources on an idle worker. The Product is released only by
    /// [`PendingProduct::settle`], after that check passes.
    pub(crate) fn open_pending(
        self,
        evaluated: EvaluatedBuild,
        inputs: Option<&PackageCompilationInputs>,
    ) -> Result<PendingProduct, CompileFailure> {
        self.open_pending_scoped(evaluated, inputs, false)
    }

    /// Open only the entry, operand, and imported files needed to form a
    /// dependency Build handoff without seeding every unimported module of the
    /// dependency package.
    pub(crate) fn open_pending_for_handoff(
        self,
        evaluated: EvaluatedBuild,
        inputs: Option<&PackageCompilationInputs>,
    ) -> Result<PendingProduct, CompileFailure> {
        self.open_pending_scoped(evaluated, inputs, true)
    }

    /// Like [`Self::open_pending_for_handoff`], using a forked copy of the
    /// admitted source coordinate prefix so independent dependency handoffs
    /// open concurrently without mutating shared coordinate state.
    pub(crate) fn open_pending_for_handoff_isolated(
        mut self,
        evaluated: EvaluatedBuild,
        inputs: Option<&PackageCompilationInputs>,
    ) -> Result<PendingProduct, CompileFailure> {
        self.preparation = self.preparation.fork_catalogue()?;
        self.open_pending_scoped(evaluated, inputs, true)
    }

    fn open_pending_scoped(
        self,
        evaluated: EvaluatedBuild,
        inputs: Option<&PackageCompilationInputs>,
        exclude_product_subject: bool,
    ) -> Result<PendingProduct, CompileFailure> {
        let product = self.open_unchecked(evaluated, inputs, exclude_product_subject)?;
        let owed = BuildRecheck::owed_by(&product).map(|(recheck, owed)| (owed, recheck.start()));
        Ok(PendingProduct::new(product, owed))
    }

    pub(super) fn open_unchecked(
        mut self,
        evaluated: EvaluatedBuild,
        inputs: Option<&PackageCompilationInputs>,
        exclude_product_subject: bool,
    ) -> Result<PlannedProduct, CompileFailure> {
        for library in self.supplied_libraries.iter() {
            let joined = inputs.ok_or_else(|| {
                refusal("a supplied Build library has no joined Product inputs".into())
            })?;
            library.validate_handoff(joined).map_err(refusal)?;
        }
        let source = self
            .deferred
            .assemble(
                inputs,
                ProductEntrySources {
                    bindings: &evaluated.configuration.root_binding_requests,
                    has_registered_tests: evaluated
                        .configuration
                        .product_selection_requests
                        .iter()
                        .any(|event| event.test_group.is_some()),
                    exclude_product_subject,
                    is_shared_library: matches!(
                        evaluated.configuration.project_declaration,
                        Some(package_compilation::build_declarations::BuildDeclaration::SharedLibrary(_))
                    ),
                },
                &evaluated.configuration.generated_sources,
                &evaluated.configuration.declared_product_selections,
                &evaluated.interpreter_providers,
                &mut self.timings,
                &mut *self.preparation.catalogue()?,
            )
            .map_err(|diagnostics| {
                CompileFailure::source_completion(
                    diagnostics,
                    evaluated.source_completion_accounting.clone(),
                )
            })?
            .1;
        self.file_imports.observe_product(&source.parsed);
        Ok(PlannedProduct {
            file_imports: self.file_imports,
            declaration_usage: self.declaration_usage,
            supplied_build_libraries: self.supplied_libraries,
            evaluated,
            build_profile: self.profile,
            runtime_consents: None,
            source,
            package_inputs: inputs.cloned(),
            suppliers: Default::default(),
            preparation: self.preparation,
            timings: self.timings,
            dependency_timings: CompileTimings::default(),
            handoff_timings: CompileTimings::default(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use source_admission::{SourceOrigin, SourceResolutionStratum};
    use source_compiler::BuildStageSource;
    use source_compiler::ParsedStageSources;
    use source_provenance::DependencyScope;
    use source_text::{SourceSpan, Span};

    fn standalone_build_stage_with_prelude(
        source_text: &str,
        entry_name: &str,
    ) -> BuildStageSource {
        let prelude = r#"
public data BuildProduct<'storage> {
    case Unselected;
    case Package(name: @'storage [u8]);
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
        let mut files = SourceMap::default();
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
        let build_id = files
            .add_checked_instance(
                Path::new("planning_source_side_table").join("build.omg"),
                source_text,
                "planning_source_side_table".into(),
                None,
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .source_id;
        let parsed =
            ParsedStageSources::parse(Arc::new(files), vec![prelude_id, build_id], Vec::new())
                .expect("parse standalone build.omg fixture");
        let start = source_text
            .find(entry_name)
            .expect("entry machine name in fixture");
        let entry = SourceSpan::new(build_id, Span::new(start, start + entry_name.len()));
        BuildStageSource {
            parsed,
            build_sources: vec![build_id],
            pending_imports: Vec::new(),
            entry,
        }
    }

    fn standalone_build_stage(source_text: &str, entry_name: &str) -> BuildStageSource {
        let mut files = SourceMap::default();
        let build_id = files
            .add_checked_instance(
                Path::new("planning_source_side_table").join("build.omg"),
                source_text,
                "planning_source_side_table".into(),
                None,
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .source_id;
        let parsed = ParsedStageSources::parse(Arc::new(files), vec![build_id], Vec::new())
            .expect("parse standalone build.omg fixture");
        let start = source_text
            .find(entry_name)
            .expect("entry machine name in fixture");
        let entry = SourceSpan::new(build_id, Span::new(start, start + entry_name.len()));
        BuildStageSource {
            parsed,
            build_sources: vec![build_id],
            pending_imports: Vec::new(),
            entry,
        }
    }

    #[test]
    fn planning_source_build_stage_compiles_and_rejoins_via_side_tables_without_typed_trees() {
        let valid_build = "\
const PORT: u64 = 8080;
machine build() -> u64 { PORT }
";
        let mut timings = CompileTimings::default();

        // 1. Prepare side-table Build interval and inspect provisional check + retained declaration.
        let stage = standalone_build_stage(valid_build, "build");
        let build_sources = stage.build_sources.clone();
        let entry_span = stage.entry;
        let interval = stage
            .prepare_side_table(&mut timings)
            .expect("prepare_side_table succeeds without TypedTrees");
        assert!(
            !interval.requires_provisional_subject_check(&build_sources, Some(entry_span)),
            "single-entry Build needs no provisional subject check"
        );
        let entry_item = interval
            .selected_machine_at(entry_span)
            .expect("locate build entry item");
        let wrong_span = SourceSpan::new(entry_span.source_id, Span::new(0, 1));
        assert!(interval.selected_machine_at(wrong_span).is_err());
        let retained = interval
            .retain_machine_declaration(entry_item)
            .expect("retain build entry declaration");
        assert_eq!(interval.rejoinable_const_declarations().len(), 1);

        // 2. Compile end-to-end through Stages 02 -> 07 (Invocation publication) without TypedTrees.
        let compiled = standalone_build_stage(valid_build, "build")
            .compile_side_table_with_timings(&mut timings)
            .expect("compile_side_table_with_timings succeeds");
        assert!(compiled.invocation.accepted.is_invocation());
        assert_eq!(compiled.invocation.rejoinable_constants.len(), 1);
        assert!(compiled.stats.resolved.symbol_count > 0);
        assert!(compiled.stats.lowered_psi.machine_count > 0);

        // 3. Rejoin through build_recheck::rejoin_build_stage_via_side_tables without TypedTrees.
        let rejoined = build_recheck::rejoin_build_stage_via_side_tables(
            standalone_build_stage(valid_build, "build"),
            None,
            &retained,
            &mut timings,
        )
        .expect("rejoin_build_stage_via_side_tables succeeds");
        assert!(rejoined.invocation.accepted.is_invocation());

        // 4. Negative twin: unproved postcondition in build() must fail closed.
        let invalid_build = "\
machine build() -> u64 ensures result == 1 { 2 }
";
        assert!(
            standalone_build_stage(invalid_build, "build")
                .compile_side_table_with_timings(&mut timings)
                .is_err(),
            "invalid Build postcondition must fail closed"
        );
    }

    #[test]
    fn planning_source_executes_and_settles_build_stage_without_typed_trees() {
        let source_text = r#"
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches none {
    plan.product = BuildProduct::Package { name: "planning_side_table" };
}
"#;
        let stage = standalone_build_stage_with_prelude(source_text, "build");
        let mut timings = CompileTimings::enabled();
        let evaluated = evaluate_build_stage_via_side_tables(
            stage.clone(),
            Path::new("."),
            BuildExecutionInputs::default(),
            false,
            false,
            &mut timings,
        )
        .expect("planning/source executes BuildStageSource end-to-end without TypedTrees");
        match evaluated.configuration.project_declaration.as_ref() {
            Some(package_compilation::build_declarations::BuildDeclaration::Package(package)) => {
                assert_eq!(package.name.as_str(), "planning_side_table");
            }
            other => panic!("expected Package(\"planning_side_table\"), got {other:?}"),
        }

        let declaration = evaluated
            .configuration
            .selected_build_declaration()
            .expect("settled build retains selected declaration")
            .clone();
        let mut recheck_timings = CompileTimings::enabled();
        let rejoined = build_recheck::rejoin_build_stage_via_side_tables(
            stage,
            None,
            &declaration,
            &mut recheck_timings,
        )
        .expect("rejoin build stage via side tables without TypedTrees");
        crate::build_execution::settle_rejoined_build_slice_from_side_tables(
            &evaluated.constants,
            &crate::build_execution::BuildConstants::default(),
            &rejoined.invocation,
            evaluated.subject_validation,
        )
        .expect("settle rejoined build slice via side tables");
    }

    #[test]
    fn planning_source_admission_admits_invocation_and_refuses_portable_or_unbound_boundary() {
        let valid_source = r#"
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches none {
    plan.product = BuildProduct::Package { name: "admitted_pkg" };
}
"#;
        let mut timings = CompileTimings::default();
        let execution = BuildExecutionInputs::default();

        // 1. Invocation publication is admitted by `can_admit_side_table_build_without_moving_execution`.
        let valid_judgment = standalone_build_stage_with_prelude(valid_source, "build")
            .compile_side_table_with_timings(&mut timings)
            .expect("compile valid build");
        assert!(can_admit_side_table_build_without_moving_execution(
            &valid_judgment.invocation,
            Path::new("."),
            &execution,
            None,
            None,
        ));
        assert!(valid_judgment.invocation.accepted.source_map().is_some());

        // 1b. Spoofed user BuildPlan fails closed even when structurally identical.
        let spoof_source = r#"
data BuildProduct<'storage> {
    case Unselected;
    case Package(name: @'storage [u8]);
}
data BuildPackageRoot { case Current; }
data BuildDirectories {}
data BuildPlan<'storage> {
    product: BuildProduct<'storage>;
    package_root: BuildPackageRoot;
    directories: BuildDirectories;
}
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches none {
    plan.product = BuildProduct::Package { name: "spoof_pkg" };
}
"#;
        let spoof_judgment = standalone_build_stage(spoof_source, "build")
            .compile_side_table_with_timings(&mut timings)
            .expect("compile spoof build");
        assert!(
            !can_admit_side_table_build_without_moving_execution(
                &spoof_judgment.invocation,
                Path::new("."),
                &execution,
                None,
                None,
            ),
            "spoofed user BuildPlan must fail closed for Build execution"
        );

        // 2. Portable publication fails closed (must be Invocation).
        let interval = standalone_build_stage_with_prelude(valid_source, "build")
            .prepare_side_table(&mut timings)
            .expect("prepare side-table interval");
        let entry_item = interval
            .machine_selection_entries()
            .into_iter()
            .next()
            .expect("entry item")
            .2;
        let portable = interval
            .judge_and_publish_with_timings(
                entry_item,
                terminal_codec::TerminalPublication::Portable,
                &mut timings,
            )
            .expect("publish portable");
        assert!(
            !can_admit_side_table_build_without_moving_execution(
                &portable.invocation,
                Path::new("."),
                &execution,
                None,
                None,
            ),
            "Portable publication must fail closed for Build execution"
        );

        // 3. Unbound foreign boundary trait call fails closed (not in host_imports or awaited).
        let unbound_boundary_source = r#"
boundary trait ForeignHostOp {
    machine ping() -> u64 reaches none;
}
data BuildProduct<'storage> {
    case Unselected;
    case Package(name: @'storage [u8]);
}
data BuildPackageRoot { case Current; }
data BuildDirectories {}
data BuildPlan<'storage> {
    product: BuildProduct<'storage>;
    package_root: BuildPackageRoot;
    directories: BuildDirectories;
}
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches ForeignHostOp terminates? {
    _ = ForeignHostOp::ping();
    plan.product = BuildProduct::Package { name: "demo" };
}
"#;
        let unbound_judgment = standalone_build_stage(unbound_boundary_source, "build")
            .compile_side_table_with_timings(&mut timings)
            .expect("compile build with foreign boundary trait");
        assert!(
            !can_admit_side_table_build_without_moving_execution(
                &unbound_judgment.invocation,
                Path::new("."),
                &execution,
                None,
                None,
            ),
            "unbound foreign boundary import must fail closed"
        );
    }

    #[test]
    fn side_table_captured_build_retains_original_source_acquisition_and_refuses_foreign_capture() {
        struct NoServices;
        impl crate::PlanningServices for NoServices {}

        let owner_dir = platform_custody::temporary_directory::TemporaryDirectory::create(
            "side-table-captured-owner",
            false,
        )
        .expect("create owner temp dir");
        let build_path = owner_dir.path().join("build.omg");
        std::fs::write(
            &build_path,
            "machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: \"owner_identity_library\" }; }\n",
        )
        .expect("write owner build.omg");
        let captured = package_compilation::capture_anonymous_compilation_source(&build_path)
            .expect("capture owner build source");

        let other_dir = platform_custody::temporary_directory::TemporaryDirectory::create(
            "side-table-captured-foreign",
            false,
        )
        .expect("create foreign temp dir");
        let other_build_path = other_dir.path().join("build.omg");
        std::fs::write(
            &other_build_path,
            "machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: \"foreign_library\" }; }\n",
        )
        .expect("write foreign build.omg");
        let foreign_captured =
            package_compilation::capture_anonymous_compilation_source(&other_build_path)
                .expect("capture foreign build source");

        let execution = BuildExecutionInputs {
            profile: Some(TargetProfile::LinuxX64),
            ..Default::default()
        };
        let stage = prepare_in_project(
            PlanningRequest {
                root: &build_path,
                sources: PlanningSources::Captured(&captured),
                execution,
                artifact_only: false,
            },
            SourcePreparation::default(),
            &mut package_compilation::source_assembly::ProjectCore::default(),
            CompileTimings::default(),
        )
        .expect("prepare captured library Build via side-table path");
        let returned =
            crate::interpret(stage, &mut NoServices).expect("interpret captured library Build");

        // Positive twin: original source acquisition owns the returned declaration and build entries.
        let entries = returned
            .returned()
            .require_source_acquisition(&captured)
            .expect("original source acquisition must match returned side-table Build");
        assert_ne!(
            entries,
            &package_compilation::PackageBuildEntries::default(),
            "retained build entries must include the authored build.omg entry"
        );
        assert!(matches!(
            returned.returned().declaration(),
            Some(package_compilation::build_declarations::BuildDeclaration::Package(package))
                if package.name.as_str() == "owner_identity_library"
        ));

        // Negative twin: a different local source capture must fail closed.
        let refusal = returned
            .returned()
            .require_source_acquisition(&foreign_captured)
            .expect_err("foreign source capture must be refused fail-closed");
        assert!(
            refusal
                .contains("Build declaration does not belong to this original source acquisition"),
            "unexpected refusal message: {refusal}"
        );
    }

    #[test]
    fn side_table_provisional_subject_check_admits_valid_helper_and_refuses_invalid_helper() {
        struct NoServices;
        impl crate::PlanningServices for NoServices {}

        // Positive twin: valid non-entry helper machine + toolchain target constant
        // passes provisional check on the side-table path and retains NeedsOwnerCheck.
        let valid_dir = platform_custody::temporary_directory::TemporaryDirectory::create(
            "side-table-provisional-valid",
            false,
        )
        .expect("create valid provisional temp dir");
        let valid_build = valid_dir.path().join("build.omg");
        std::fs::write(
            &valid_build,
            r#"machine helper() -> u64 { 42u64 }
machine build(builder: @mutable BuildPlan) {
    let _target: BuildTarget = linux_x86_64;
    let _value: u64 = helper();
    builder.product = BuildProduct::Package { name: "provisional_valid_pkg" };
}
"#,
        )
        .expect("write valid build.omg");
        let captured = package_compilation::capture_anonymous_compilation_source(&valid_build)
            .expect("capture valid build");
        let execution = BuildExecutionInputs {
            profile: Some(TargetProfile::LinuxX64),
            ..Default::default()
        };
        let stage = prepare_in_project(
            PlanningRequest {
                root: &valid_build,
                sources: PlanningSources::Captured(&captured),
                execution,
                artifact_only: false,
            },
            SourcePreparation::default(),
            &mut package_compilation::source_assembly::ProjectCore::default(),
            CompileTimings::default(),
        )
        .expect("prepare valid provisional build via side-table path");
        let returned = crate::interpret(stage, &mut NoServices).expect("interpret valid build");
        returned
            .returned()
            .require_source_acquisition(&captured)
            .expect("provisional side-table Build retains original source acquisition");
        assert!(matches!(
            returned.returned().declaration(),
            Some(package_compilation::build_declarations::BuildDeclaration::Package(package))
                if package.name.as_str() == "provisional_valid_pkg"
        ));

        // Negative twin: invalid unused helper machine must fail closed before Build executes.
        let invalid_dir = platform_custody::temporary_directory::TemporaryDirectory::create(
            "side-table-provisional-invalid",
            false,
        )
        .expect("create invalid provisional temp dir");
        let invalid_build = invalid_dir.path().join("build.omg");
        std::fs::write(
            &invalid_build,
            r#"machine unused_invalid() { let bad: u8 = true; }
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "provisional_invalid_pkg" };
}
"#,
        )
        .expect("write invalid build.omg");
        let invalid_captured =
            package_compilation::capture_anonymous_compilation_source(&invalid_build)
                .expect("capture invalid build");
        let invalid_execution = BuildExecutionInputs {
            profile: Some(TargetProfile::LinuxX64),
            ..Default::default()
        };
        let failure = prepare_in_project(
            PlanningRequest {
                root: &invalid_build,
                sources: PlanningSources::Captured(&invalid_captured),
                execution: invalid_execution,
                artifact_only: false,
            },
            SourcePreparation::default(),
            &mut package_compilation::source_assembly::ProjectCore::default(),
            CompileTimings::default(),
        );
        assert!(
            failure.is_err(),
            "invalid non-entry helper machine must fail closed during provisional check"
        );
    }

    #[test]
    fn side_table_default_build_and_mismatched_source_acquisition_custody() {
        struct NoServices;
        impl crate::PlanningServices for NoServices {}

        // Positive twin: synthesized default Build (main.omg without build.omg)
        // runs on the side-table path and retains its original source acquisition.
        let default_dir = platform_custody::temporary_directory::TemporaryDirectory::create(
            "side-table-default-build",
            false,
        )
        .expect("create default build temp dir");
        let main_path = default_dir.path().join("main.omg");
        std::fs::write(&main_path, "public machine main() {}\n").expect("write main.omg");
        let captured = package_compilation::capture_anonymous_compilation_source(&main_path)
            .expect("capture default build source");
        let execution = BuildExecutionInputs {
            profile: Some(TargetProfile::LinuxX64),
            ..Default::default()
        };
        let stage = prepare_in_project(
            PlanningRequest {
                root: &main_path,
                sources: PlanningSources::Captured(&captured),
                execution,
                artifact_only: false,
            },
            SourcePreparation::default(),
            &mut package_compilation::source_assembly::ProjectCore::default(),
            CompileTimings::default(),
        )
        .expect("prepare synthesized default Build via side-table path");
        let returned =
            crate::interpret(stage, &mut NoServices).expect("interpret synthesized default Build");
        assert!(
            returned.returned().declaration().is_none(),
            "synthesized default Build has no authored project declaration"
        );

        // Negative twin: a BuildStageAcquisition bound to another capture must fail closed.
        let stage = standalone_build_stage(
            r#"
data BuildProduct<'storage> {
    case Unselected;
    case Package(name: @'storage [u8]);
}
data BuildPackageRoot { case Current; }
data BuildDirectories {}
data BuildPlan<'storage> {
    product: BuildProduct<'storage>;
    package_root: BuildPackageRoot;
    directories: BuildDirectories;
}
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches none {
    plan.product = BuildProduct::Package { name: "demo" };
}
"#,
            "build",
        );
        let mut timings = CompileTimings::default();
        let judgment = stage
            .compile_side_table_with_timings(&mut timings)
            .expect("compile standalone build");
        let foreign_checkpoint =
            package_compilation::source_assembly::ImmutableSourceParseCheckpoint::prepare_in_project(
                package_compilation::source_assembly::CapturedBuildEntry::Initial(&main_path),
                None,
                Some(&captured),
                &mut package_compilation::source_assembly::ProjectCore::default(),
                &mut timings,
                &mut SourcePreparation::default()
                    .catalogue()
                    .expect("source catalogue"),
            )
            .expect("prepare foreign checkpoint");
        let foreign_assembled = foreign_checkpoint
            .assemble_supplied_build_libraries(
                Arc::default(),
                &source_compiler::InterpretedProviderSelections::default(),
                &mut timings,
                &mut SourcePreparation::default()
                    .catalogue()
                    .expect("source catalogue"),
            )
            .expect("assemble foreign acquisition");
        let foreign_acquisition = foreign_assembled
            .build_source_acquisition
            .expect("assembled supplied libraries carries BuildStageAcquisition");
        let refusal = crate::build_execution::prepare_side_table_build_evaluation(
            crate::build_execution::SideTableBuildEvaluationRequest {
                preceding_entries: Vec::new(),
                execution_purpose: BuildExecutionPurpose::Source,
                root_path: Path::new("."),
                invocation: judgment.invocation,
                package_inputs: None,
                anonymous_source: None,
                generated_source_custody: &[],
                source_acquisition: Some(&foreign_acquisition),
                needs_owner_check: false,
                execution: BuildExecutionInputs::default(),
                artifact_only: false,
                default_source: false,
            },
            &mut timings,
        );
        let messages = match refusal {
            Ok(_) => panic!("mismatched BuildStageAcquisition must fail closed"),
            Err(failure) => diagnostics::join_messages(&failure.into_diagnostics()),
        };
        assert!(
            messages.contains("the Build library inputs belong to another source activation"),
            "unexpected refusal: {messages}"
        );
    }

    #[test]
    fn side_table_user_const_evaluation_and_whole_subject_check() {
        let mut timings = CompileTimings::default();
        let build_with_const = r#"
const TARGET_LIMIT: u64 = 42u64;
data BuildProduct<'storage> {
    case Unselected;
    case Package(name: @'storage [u8]);
}
data BuildPackageRoot { case Current; }
data BuildDirectories {}
data BuildPlan<'storage> {
    product: BuildProduct<'storage>;
    package_root: BuildPackageRoot;
    directories: BuildDirectories;
}
machine helper() -> u64 { TARGET_LIMIT }
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches none {
    let _limit: u64 = helper();
    plan.product = BuildProduct::Package { name: "const_pkg" };
}
"#;
        let stage = standalone_build_stage(build_with_const, "build");
        let (whole_constants, _usage) = stage
            .clone()
            .prepare_side_table(&mut timings)
            .expect("prepare side-table interval")
            .check_whole_subject_with_timings(&mut timings)
            .expect("whole-subject check admits valid helper + user const");
        assert_eq!(whole_constants.len(), 1);
        assert_eq!(whole_constants[0].name, "TARGET_LIMIT");
        assert!(whole_constants[0].value.is_some());

        let judgment = stage
            .compile_side_table_with_timings(&mut timings)
            .expect("compile side-table build with user const");
        assert_eq!(judgment.invocation.evaluated_constants.len(), 1);
        assert_eq!(
            judgment.invocation.evaluated_constants[0].name,
            "TARGET_LIMIT"
        );
        assert!(judgment.invocation.evaluated_constants[0].value.is_some());

        // Positive twin: matching evaluated constants settle cleanly on side tables.
        let matching = crate::build_execution::BuildConstants {
            folded_under_providers: false,
            read: judgment.invocation.evaluated_constants.clone(),
        };
        crate::build_execution::settle_rejoined_build_slice_from_side_tables(
            &matching,
            &matching,
            &judgment.invocation,
            crate::build_execution::BuildSubjectValidation::Checked,
        )
        .expect("matching evaluated constants must settle cleanly");

        // Negative twin: mutated constant value must fail closed.
        let mut mismatched = matching.clone();
        mismatched.read[0].value =
            Some(numeric_literals::EvaluatedConstant::from("u:99".to_owned()));
        let refusal = crate::build_execution::settle_rejoined_build_slice_from_side_tables(
            &matching,
            &mismatched,
            &judgment.invocation,
            crate::build_execution::BuildSubjectValidation::Checked,
        )
        .expect_err("mutated constant value must fail closed");
        let messages = diagnostics::join_messages(&refusal.into_diagnostics());
        assert!(
            messages.contains("retyped Build constant demand or value differs"),
            "unexpected refusal: {messages}"
        );

        // Negative twin: whole-subject check refuses an unused invalid helper machine fail-closed.
        let invalid_subject = r#"
machine unused_invalid() { let bad: u8 = true; }
machine build() -> u64 { 0u64 }
"#;
        let invalid_interval =
            standalone_build_stage(invalid_subject, "build").prepare_side_table(&mut timings);
        let whole_result = invalid_interval
            .and_then(|interval| interval.check_whole_subject_with_timings(&mut timings));
        assert!(
            whole_result.is_err(),
            "whole-subject check must refuse an unused invalid helper machine fail-closed"
        );
    }
}
