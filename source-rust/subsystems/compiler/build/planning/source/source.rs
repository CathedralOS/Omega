//! Prepare the complete Build from its captured source and open its Product after settlement.

// We own the source-side lifecycle of a Build stage:
//   1. `assemble_in_project` freezes a deterministic `ImmutableSourceParseCheckpoint`
//      against the shared project `SourcePreparation` catalogue and assembles the
//      Build's syntax in source order. Each frozen entry can start its own
//      side-table checks while the caller assembles the next dependency.
//   2. `finish_assembled_in_project` joins the entry judgment before admitting
//      the host. Synchronous callers run both steps inline. Each path produces a
//      `PreparedPlanningStage` carrying both the runnable evaluation and a
//      `PlanningSource` holding `DeferredProductSources`.
//   3. After `project_build::interpret` completes, `open_product` / `open_pending`
//      assembles the deferred Product sources into a `PlannedProduct` and
//      schedules any owed `BuildRecheck` (either synchronously or on a budget
//      worker) before the Product can be settled.
//
// `PlannedProduct::build_handoff_with_timings` derives the dependency's
// `PackageBuildHandoff` directly from its checked source binding and Product selection.
//
// We intentionally keep Build evaluation stepping in `project_build.rs` and
// Build-script host bindings in `evaluation/`; this module only bridges source
// assembly, side-table Build judgment, Product queries, and Product opening.

use super::super::{PlanningServices, refusal};
use source_compiler::SourcePreparation;

mod build_recheck;
mod pending_check;
mod product_queries;
mod successor_providers;
use crate::build_execution::{
    CompileFailure, EvaluatedBuild, PreparedBuildEvaluation, TerminalBuildActivation,
};
use artifacts::compile_timings::CompileTimings;
use build_recheck::BuildRecheck;
#[doc(hidden)]
pub use build_recheck::test_support as build_recheck_test_support;
pub use build_recheck::{
    OwedBuildRecheck, PendingProduct, SpeculativeBuildRecheck, rechecks_outlive_caller,
    with_build_rechecks,
};

/// Prepared Product import closure, isolated source preparation, and timings
/// produced concurrently with dependency handoff opening and adopted on match.
pub struct PreparedProductSyntax {
    closure: PreparedSyntaxClosure,
    preparation: SourcePreparation,
    timings: CompileTimings,
}
use diagnostics::Diagnostic;
use package_compilation::source_assembly::{
    AssembledSyntax, DeferredProductSources, ImmutableSourceParseCheckpoint, PreparedSyntaxClosure,
    ProductEntrySources,
};
use package_compilation::source_imports::SuppliedBuildLibrary;
use package_compilation::{BuildExecutionInputs, CapturedLocalSource, PackageCompilationInputs};
use review_evidence::permission_acceptance::TerminalPermissionAcceptance;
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

#[derive(Clone)]
pub(crate) struct PlanningSource {
    pub(crate) file_imports: source_compiler::FileImportAdvisories,
    pub(crate) declaration_usage: source_compiler::DeclarationUsageAdvisories,
    query_authors: Option<Arc<SourceMap>>, // SourceMap from the Build's accepted Invocation publication; anchors query/selection spans.
    pub(crate) deferred: DeferredProductSources, // Unopened Product roots held until Build settlement.
    pub(crate) preparation: SourcePreparation,
    pub(crate) build_frontend: source_compiler::SourceFrontends,
    pub(crate) timings: CompileTimings,
    pub(crate) supplied_libraries: Arc<[SuppliedBuildLibrary]>,
    original: Option<PackageCompilationInputs>, // Present for named package Builds; `None` for anonymous local captures.
    profile: TargetProfile,
}

pub type RuntimePolicyDecision =
    Result<TerminalPermissionAcceptance, (TargetProfile, Vec<Diagnostic>)>;

/// The opened Product and the exact Build and package graph that admitted it.
pub struct PlannedProduct {
    query_authors: Option<Arc<SourceMap>>,
    file_imports: source_compiler::FileImportAdvisories,
    observed_product_imports: bool,
    declaration_usage: source_compiler::DeclarationUsageAdvisories,
    pub(crate) evaluated: EvaluatedBuild,
    pub(crate) build_profile: TargetProfile,
    pub(crate) runtime_consents: Option<Arc<[RuntimePolicyDecision]>>,
    pub(crate) source: AssembledSyntax,
    pub(crate) package_inputs: Option<PackageCompilationInputs>,
    pub(crate) suppliers: Vec<(semantic_vocabulary::PackageKeyIdentity, PlannedProduct)>, // Strictly sorted by package key, deduplicated last-wins via `with_component_suppliers`.
    pub(crate) preparation: SourcePreparation,
    pub(crate) build_frontend: source_compiler::SourceFrontends,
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
    /// retains the sources consumed before seeding package-local tests and
    /// unimported validation-subject modules so full-package review and
    /// `open_pending_for_handoff` produce the exact same dependency handoff.
    pub fn handoff_subject(
        &self,
    ) -> Result<package_compilation::PackageCompilationSubject, CompileFailure> {
        let inputs = self
            .package_inputs()
            .ok_or_else(|| refusal("dependency has no acquired package graph".into()))?;
        let source = self.source();
        package_compilation::derive_package_compilation_subject_from_map(
            source.handoff_source_files(),
            &source.parsed.files,
            inputs,
            &source.generated_source_custody,
        )
        .map_err(Into::into)
    }

    // Test groups belong to the registering package. No declaration crosses
    // its dependency boundary. Require the same unique activation and valid
    // authored coordinate as declaration capture, falling back to the full
    // path for diagnostics or any other selection.
    fn only_local_tests(&self, package: semantic_vocabulary::PackageKeyIdentity) -> bool {
        let build = &self.evaluated.configuration;
        if !build.native_formations.is_empty()
            || !build.native_binding_requests.is_empty()
            || !build.native_export_requests.is_empty()
            || !build.behavior_exclusion_requests.is_empty()
            || build.product_selection_requests.is_empty()
            || !build
                .declared_product_selections
                .iter()
                .all(|request| request.operation.uses_tests_facet())
            || !build.product_selection_requests.iter().all(|event| {
                event.request.operation.uses_tests_facet() && event.test_group.is_some()
            })
        {
            return false;
        }
        let Some(activation) = build.selected_build_declaration() else {
            return false;
        };
        let mut candidates = self
            .source
            .parsed
            .files
            .selected_files()
            .filter(|file| file.continues_capture_of(activation.source()));
        let (Some(file), None) = (candidates.next(), candidates.next()) else {
            return false;
        };
        file.package_identity == Some(package)
            && source_admission::RetainedDeclaration::from_retained_parts(
                file.clone(),
                activation.span(),
                activation.kind(),
            )
            .is_ok()
    }

    /// Derives a sibling-purpose handoff (e.g. `Build` from an already-opened
    /// leaf `Product` handoff on the same host profile and source inputs)
    /// without re-assembling source files or re-running declaration capture.
    pub fn build_handoff_for_sibling_purpose(
        &self,
        profile: TargetProfile,
        sibling_inputs: &PackageCompilationInputs,
        existing_handoff: &package_compilation::PackageBuildHandoff,
    ) -> Result<package_compilation::PackageBuildHandoff, CompileFailure> {
        let inputs = self
            .package_inputs()
            .ok_or_else(|| refusal("dependency has no acquired package graph".into()))?;
        if inputs.root() != sibling_inputs.root()
            || inputs.source_inputs() != sibling_inputs.source_inputs()
            || !inputs.required_dependency_source_instances().is_empty()
            || !sibling_inputs
                .required_dependency_source_instances()
                .is_empty()
            || existing_handoff.package() != sibling_inputs.root()
            || existing_handoff.target() != profile
            || existing_handoff.build_execution_profile() != Some(self.build_profile)
        {
            return Err(refusal(
                "sibling handoff inputs do not match the opened leaf dependency Product".into(),
            ));
        }
        let source = self.source();
        let subject = package_compilation::derive_package_compilation_subject_from_map(
            source.handoff_source_files(),
            &source.parsed.files,
            sibling_inputs,
            &source.generated_source_custody,
        )?;
        Ok(existing_handoff.with_rebound_purpose_and_subject(
            sibling_inputs.compilation_purpose(),
            subject.dependency_closure().clone(),
            subject.source_consumption_commitment(),
        ))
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
        let authors = self
            .query_authors
            .as_deref()
            .ok_or_else(|| refusal("dependency Build lost its selection authors".into()))?;
        let local_tests = self.only_local_tests(inputs.root());
        let declarations = if local_tests {
            source_compiler::PackageHandoffDeclarations {
                providers: Vec::new(),
                native: Vec::new(),
                intents: Vec::new(),
                deferred_services: Vec::new(),
            }
        } else {
            let stage = timings.record_result(
                artifacts::compile_timings::StageMeta::new(
                    "dependency handoff / select Product",
                    "PlannedProduct",
                    "ProductStage",
                ),
                || self.product_stage(&[profile]),
            )?;
            source_compiler::PackageHandoffDeclarations::capture(
                &stage.source(),
                &build.native_formations,
                authors,
                timings,
            )?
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
                build.native_binding_evaluation.clone(),
            )
            .map_err(refusal)?;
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
        if !self.observed_product_imports {
            uses.observe_product(&self.source.parsed);
        }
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
    /// Tear down source syntax, preparation tables, package inputs, and suppliers concurrently.
    pub fn parallel_drop(self) {
        let Self {
            query_authors,
            file_imports,
            observed_product_imports: _,
            declaration_usage,
            evaluated,
            build_profile: _,
            runtime_consents,
            mut source,
            package_inputs,
            suppliers,
            preparation,
            build_frontend: _,
            timings,
            dependency_timings,
            handoff_timings,
        } = self;
        if worker_budget::current_workers() <= 1 {
            drop(preparation);
            drop(source);
            drop(package_inputs);
            drop(evaluated);
            drop(suppliers);
            drop(query_authors);
            drop(file_imports);
            drop(declaration_usage);
            drop(runtime_consents);
            drop(timings);
            drop(dependency_timings);
            drop(handoff_timings);
            return;
        }
        use worker_budget::prelude::*;
        let syntax = std::mem::take(&mut source.parsed.syntax);
        worker_budget::join(
            || {
                worker_budget::join(
                    || preparation.parallel_drop(),
                    || {
                        worker_budget::join(|| syntax.parallel_drop(), || drop(source));
                    },
                );
            },
            || {
                worker_budget::join(
                    || {
                        worker_budget::join(|| drop(package_inputs), || drop(evaluated));
                    },
                    || {
                        worker_budget::join(
                            || {
                                suppliers
                                    .into_par_iter()
                                    .for_each(|(_, supplier)| supplier.parallel_drop());
                            },
                            || {
                                drop(query_authors);
                                drop(file_imports);
                                drop(declaration_usage);
                                drop(runtime_consents);
                                drop(timings);
                                drop(dependency_timings);
                                drop(handoff_timings);
                            },
                        );
                    },
                );
            },
        );
    }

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

    pub fn take_timings(&mut self) -> CompileTimings {
        std::mem::take(&mut self.timings)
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

/// A frozen source selection whose entry can be checked while later siblings
/// are still being assembled. Only finishing the stage admits a host.
pub struct AssembledPlanningStage(pending_check::PendingCheck<Result<JudgedStage, CompileFailure>>);

struct BuildCompilation {
    build_frontend: source_compiler::SourceFrontends,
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
    let compilation = assemble_sources(request, preparation, project_core, timings)?;
    prepare_judged_stage(judge_stage(compilation)?)
}

/// Assign source IDs in walk order, then offer the frozen entry to the worker
/// budget immediately. The caller still owns the decision to admit and run it.
pub fn assemble_in_project(
    request: PlanningRequest<'_>,
    preparation: SourcePreparation,
    project_core: &mut package_compilation::source_assembly::ProjectCore,
    timings: CompileTimings,
) -> Result<AssembledPlanningStage, CompileFailure> {
    let compilation = assemble_sources(request, preparation, project_core, timings)?;
    Ok(AssembledPlanningStage(pending_check::PendingCheck::start(
        move || judge_stage(compilation),
    )))
}

fn assemble_sources(
    request: PlanningRequest<'_>,
    preparation: SourcePreparation,
    project_core: &mut package_compilation::source_assembly::ProjectCore,
    mut timings: CompileTimings,
) -> Result<BuildCompilation, CompileFailure> {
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
    Ok(BuildCompilation {
        build_frontend: project_core.build_frontend.clone(),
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

/// Claim an unstarted check or receive its result before admitting this Build.
pub fn finish_assembled_in_project(
    stage: AssembledPlanningStage,
) -> Result<PreparedPlanningStage, CompileFailure> {
    let judged = stage
        .0
        .join()
        .ok_or_else(|| refusal("Build lost its entry judgment".into()))??;
    prepare_judged_stage(judged)
}

struct JudgedStage {
    compilation: BuildCompilation,
    judgment: source_compiler::SideTableBuildJudgment,
    needs_provisional_check: bool,
    default_source: bool,
}

fn judge_stage(mut compilation: BuildCompilation) -> Result<JudgedStage, CompileFailure> {
    let BuildCompilation {
        build_frontend,
        preparations,
        execution,
        assembled,
        preparation,
        timings,
        original,
        ..
    } = &mut compilation;
    let inputs = original.as_ref();
    let build_source = assembled
        .build_source
        .ok_or_else(|| refusal("Build stage requires a selected declaration".into()))?;
    let mut stage = assembled
        .build_stage_source()
        .map_err(|rows| locate_failure(rows.into(), &assembled.parsed.files, inputs))?;
    let new_catalog =
        if !execution.interpreter_providers.is_empty() || !stage.pending_imports.is_empty() {
            None
        } else if let Some(checked) = preparation.build_catalog.get() {
            stage.reuse_build_catalog(checked);
            None
        } else {
            stage.implicit_build_catalog()
        };
    let interval = stage
        .prepare_in_project(build_frontend, &execution.interpreter_providers, timings)
        .map_err(|rows| locate_failure(rows.into(), &assembled.parsed.files, inputs))?;
    preparations
        .file_imports
        .observe_build_syntax(&assembled.parsed);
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
        if let Some(check_stage) = check_only_stage {
            let check_files = Arc::clone(&check_stage.parsed.files);
            check_provisional_subject_via_side_tables_result(check_stage, timings)
                .map_err(|rows| locate_failure(rows.into(), &check_files, inputs))?
        } else {
            source_compiler::DeclarationUsageAdvisories::default()
        }
    } else {
        source_compiler::DeclarationUsageAdvisories::default()
    };
    let judgment = interval
        .judge_and_publish(
            source_compiler::BuildEntry::Selected,
            terminal_codec::TerminalPublication::Invocation,
            timings,
        )
        .map_err(|rows| locate_failure(rows.into(), &assembled.parsed.files, inputs))?;
    if let Some(catalog) = new_catalog {
        let _ = preparation.build_catalog.set(catalog);
    }
    preparations.declaration_usage.extend(&provisional_usage);
    Ok(JudgedStage {
        default_source: build_source.is_default(),
        compilation,
        judgment,
        needs_provisional_check,
    })
}

fn prepare_judged_stage(stage: JudgedStage) -> Result<PreparedPlanningStage, CompileFailure> {
    let JudgedStage {
        compilation,
        judgment,
        needs_provisional_check,
        default_source,
    } = stage;
    let BuildCompilation {
        root,
        build_frontend,
        mut preparations,
        execution,
        profile,
        supplied_libraries,
        assembled,
        preparation,
        timings,
        original,
        artifact_only,
        ..
    } = compilation;
    let inputs = original.as_ref();
    let root = root.as_path();
    let query_authors = judgment
        .invocation
        .accepted
        .source_map()
        .cloned()
        .ok_or_else(|| refusal("Build stage publication is missing a source map".into()))?;
    let preceding_entries = preparations.stages[preparations.first_stage_in_package..]
        .iter()
        .map(|(_, stage)| {
            stage
                .configuration
                .executed_entry
                .as_ref()
                .map(|entry| &entry.declaration)
                .ok_or_else(|| refusal("a preparing Build lost its entered declaration".to_owned()))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let evaluation = crate::build_execution::prepare_build_evaluation(
        crate::build_execution::BuildEvaluationRequest {
            preceding_entries,
            root_path: root,
            judgment,
            package_inputs: inputs,
            anonymous_source: assembled.anonymous_owner.as_ref(),
            generated_source_custody: &assembled.generated_source_custody,
            source_acquisition: assembled.build_source_acquisition.as_ref(),
            needs_owner_check: needs_provisional_check,
            execution,
            artifact_only,
            default_source,
        },
    )
    .map_err(|failure| locate_failure(failure, &assembled.parsed.files, inputs))?;
    let file_imports = std::mem::take(&mut preparations.file_imports);
    let mut declaration_usage = std::mem::take(&mut preparations.declaration_usage);
    declaration_usage.extend(evaluation.declaration_usage());
    Ok(PreparedPlanningStage {
        preparations,
        evaluation,
        source: PlanningSource {
            file_imports,
            declaration_usage,
            supplied_libraries,
            query_authors: Some(query_authors),
            deferred: deferred(assembled)?,
            preparation,
            build_frontend,
            timings,
            original,
            profile,
        },
    })
}

/// Judge every user machine and conformance in a provisional check-only stage
/// via Stage 02–06 additive side-tables (`entry_specialization: None`).
fn check_provisional_subject_via_side_tables_result(
    stage: source_compiler::BuildStageSource,
    timings: &mut CompileTimings,
) -> Result<source_compiler::DeclarationUsageAdvisories, Vec<Diagnostic>> {
    let interval = stage.prepare_side_table(&Default::default(), timings)?;
    let (_constants, usage) = interval.check_whole_subject_with_timings(timings)?;
    Ok(usage)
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
            self.build_frontend = Default::default();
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
        let product = self.open_unchecked(evaluated, inputs, false, true)?;
        match BuildRecheck::owed_by(&product) {
            None => Ok(product),
            Some((recheck, owed)) => {
                let checked = recheck.run();
                product.settle_recheck(Some(owed), Some(checked))
            }
        }
    }

    /// Start a speculative `BuildRecheck` from `Build`-scope sources only so it
    /// runs concurrently with dependency handoff waves. Returns `None` if no
    /// recheck is required or Build-scope assembly cannot proceed early.
    pub(crate) fn start_speculative_build_recheck(
        mut self,
        evaluated: EvaluatedBuild,
        inputs: Option<&PackageCompilationInputs>,
    ) -> Option<SpeculativeBuildRecheck> {
        if !BuildRecheck::required(&evaluated) {
            return None;
        }
        self.preparation = self.preparation.fork_catalogue().ok()?;
        let mut catalogue = self.preparation.catalogue().ok()?;
        let stage = self
            .deferred
            .assemble_build_scope_only(
                inputs,
                &evaluated.interpreter_providers,
                &mut self.timings,
                &mut catalogue,
            )
            .ok()?;
        drop(catalogue);
        let (recheck, token, fingerprint) = BuildRecheck::from_stage_inputs(
            stage,
            &evaluated,
            inputs.cloned(),
            Some(self.build_frontend.clone()),
            self.timings.is_enabled(),
        );
        let validation = recheck.subject_validation();
        let pending = recheck.start();
        Some(SpeculativeBuildRecheck::new(
            fingerprint,
            validation,
            token,
            pending,
        ))
    }

    /// Populate shared operator-family inventories and parsed syntax units for
    /// this Product's base closure concurrently with dependency handoff waves.
    pub(crate) fn prepare_product_syntax_closure(
        mut self,
        evaluated: &EvaluatedBuild,
        inputs: &PackageCompilationInputs,
    ) -> Option<PreparedProductSyntax> {
        if !evaluated.configuration.generated_sources.is_empty() {
            return None;
        }
        self.preparation = self.preparation.fork_catalogue().ok()?;
        let mut timings = if self.timings.is_enabled() {
            CompileTimings::enabled()
        } else {
            CompileTimings::default()
        };
        let closure = {
            let mut catalogue = self.preparation.catalogue().ok()?;
            self.deferred
                .prepare_syntax_closure(
                    inputs,
                    ProductEntrySources {
                        bindings: &evaluated.configuration.root_binding_requests,
                        has_registered_tests: evaluated
                            .configuration
                            .entry_schema
                            .has_registered_tests,
                        exclude_product_subject: false,
                        is_shared_library: evaluated.configuration.entry_schema.shared_library(),
                    },
                    &evaluated.configuration.generated_sources,
                    &evaluated.configuration.declared_product_selections,
                    &mut timings,
                    &mut catalogue,
                )
                .ok()?
        };
        Some(PreparedProductSyntax {
            closure,
            preparation: self.preparation,
            timings,
        })
    }

    /// Open the Product and adopt `speculative` if its canonical Build-scope
    /// fingerprint matches the opened Product's `BuildScopeStageInputs`;
    /// otherwise discard it and start a fresh recheck fail-closed.
    pub(crate) fn open_pending_with_speculative(
        mut self,
        evaluated: EvaluatedBuild,
        inputs: Option<&PackageCompilationInputs>,
        speculative: Option<SpeculativeBuildRecheck>,
        prepared_syntax: Option<PreparedProductSyntax>,
    ) -> Result<PendingProduct, CompileFailure> {
        let prepared_closure = if let Some(prepared) = prepared_syntax {
            if prepared.timings.is_enabled() {
                self.timings.extend(&prepared.timings);
            }
            self.preparation = prepared.preparation;
            Some(prepared.closure)
        } else {
            None
        };
        let product = self.open_unchecked_with_prepared_closure(
            evaluated,
            inputs,
            false,
            true,
            prepared_closure,
        )?;
        let owed = BuildRecheck::owed_by(&product).map(|(recheck, owed)| {
            if let Some(adopted) = speculative.and_then(|spec| spec.into_owed_if_matches(&recheck))
            {
                adopted
            } else {
                (owed, recheck.start())
            }
        });
        Ok(PendingProduct::new(product, owed))
    }

    /// Open the Product and start checking its returned Build again on the
    /// Product's sources on an idle worker. The Product is released only by
    /// [`PendingProduct::settle`], after that check passes.
    pub(crate) fn open_pending(
        self,
        evaluated: EvaluatedBuild,
        inputs: Option<&PackageCompilationInputs>,
    ) -> Result<PendingProduct, CompileFailure> {
        self.open_pending_scoped(evaluated, inputs, false, true)
    }

    /// Open only the entry, operand, and imported files needed to form a
    /// dependency Build handoff without seeding every unimported module of the
    /// dependency package.
    pub(crate) fn open_pending_for_handoff(
        self,
        evaluated: EvaluatedBuild,
        inputs: Option<&PackageCompilationInputs>,
    ) -> Result<PendingProduct, CompileFailure> {
        self.open_pending_scoped(evaluated, inputs, true, true)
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
        self.open_pending_scoped(evaluated, inputs, true, false)
    }

    fn open_pending_scoped(
        self,
        evaluated: EvaluatedBuild,
        inputs: Option<&PackageCompilationInputs>,
        exclude_product_subject: bool,
        observe_file_imports: bool,
    ) -> Result<PendingProduct, CompileFailure> {
        let product = self.open_unchecked(
            evaluated,
            inputs,
            exclude_product_subject,
            observe_file_imports,
        )?;
        let owed = BuildRecheck::owed_by(&product).map(|(recheck, owed)| (owed, recheck.start()));
        Ok(PendingProduct::new(product, owed))
    }

    pub(super) fn open_unchecked(
        self,
        evaluated: EvaluatedBuild,
        inputs: Option<&PackageCompilationInputs>,
        exclude_product_subject: bool,
        observe_file_imports: bool,
    ) -> Result<PlannedProduct, CompileFailure> {
        self.open_unchecked_with_prepared_closure(
            evaluated,
            inputs,
            exclude_product_subject,
            observe_file_imports,
            None,
        )
    }

    fn open_unchecked_with_prepared_closure(
        mut self,
        evaluated: EvaluatedBuild,
        inputs: Option<&PackageCompilationInputs>,
        exclude_product_subject: bool,
        observe_file_imports: bool,
        prepared_closure: Option<PreparedSyntaxClosure>,
    ) -> Result<PlannedProduct, CompileFailure> {
        for library in self.supplied_libraries.iter() {
            let joined = inputs.ok_or_else(|| {
                refusal("a supplied Build library has no joined Product inputs".into())
            })?;
            library.validate_handoff(joined).map_err(refusal)?;
        }
        let source = self
            .deferred
            .assemble_with_prepared_closure(
                inputs,
                ProductEntrySources {
                    bindings: &evaluated.configuration.root_binding_requests,
                    has_registered_tests: evaluated.configuration.entry_schema.has_registered_tests,
                    exclude_product_subject,
                    is_shared_library: evaluated.configuration.entry_schema.shared_library(),
                },
                &evaluated.configuration.generated_sources,
                &evaluated.configuration.declared_product_selections,
                &evaluated.interpreter_providers,
                &mut self.timings,
                &mut *self.preparation.catalogue()?,
                prepared_closure,
            )
            .map_err(|diagnostics| {
                CompileFailure::source_completion(
                    diagnostics,
                    evaluated.source_completion_accounting.clone(),
                )
            })?
            .1;
        if observe_file_imports {
            self.file_imports.observe_product(&source.parsed);
        }
        Ok(PlannedProduct {
            query_authors: self.query_authors,
            file_imports: self.file_imports,
            observed_product_imports: observe_file_imports,
            declaration_usage: self.declaration_usage,
            evaluated,
            build_profile: self.profile,
            runtime_consents: None,
            source,
            package_inputs: inputs.cloned(),
            suppliers: Default::default(),
            preparation: self.preparation,
            build_frontend: self.build_frontend,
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
            .prepare_side_table(&Default::default(), &mut timings)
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
            .prepare_side_table(&Default::default(), &mut timings)
            .and_then(|interval| {
                interval.judge_and_publish(
                    source_compiler::BuildEntry::Selected,
                    terminal_codec::TerminalPublication::Invocation,
                    &mut timings,
                )
            })
            .expect("selected Build entry publishes");
        assert!(compiled.invocation.accepted.is_invocation());
        assert_eq!(compiled.invocation.rejoinable_constants.len(), 1);
        assert!(compiled.stats.resolved.symbol_count > 0);
        assert!(compiled.stats.lowered_psi.machine_count > 0);

        // 3. Rejoin through build_recheck::rejoin_build_stage without TypedTrees.
        let rejoined = build_recheck::rejoin_build_stage(
            standalone_build_stage(valid_build, "build"),
            None,
            &retained,
            &Default::default(),
            crate::build_execution::BuildSubjectValidation::NeedsOwnerCheck,
            &mut timings,
        )
        .expect("rejoin_build_stage succeeds");
        assert!(rejoined.invocation.accepted.is_invocation());

        // 4. Negative twin: unproved postcondition in build() must fail closed.
        let invalid_build = "\
machine build() -> u64 ensures result == 1 { 2 }
";
        assert!(
            standalone_build_stage(invalid_build, "build")
                .prepare_side_table(&Default::default(), &mut timings)
                .and_then(|interval| interval.judge_and_publish(
                    source_compiler::BuildEntry::Selected,
                    terminal_codec::TerminalPublication::Invocation,
                    &mut timings
                ))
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
        let judgment = stage
            .clone()
            .prepare_side_table(&Default::default(), &mut timings)
            .and_then(|interval| {
                interval.judge_and_publish(
                    source_compiler::BuildEntry::Selected,
                    terminal_codec::TerminalPublication::Invocation,
                    &mut timings,
                )
            })
            .unwrap();
        let evaluated = crate::build_execution::run_self_contained(judgment)
            .expect("execute checked Build and retain its declaration for rejoin");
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
        let rejoined = build_recheck::rejoin_build_stage(
            stage,
            None,
            &declaration,
            &Default::default(),
            crate::build_execution::BuildSubjectValidation::EntryOnly,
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
        let admit = |judgment| {
            crate::build_execution::prepare_build_evaluation(
                crate::build_execution::BuildEvaluationRequest::standalone(judgment),
            )
            .is_ok()
        };

        // 1. Invocation publication is admitted by `prepare_build_evaluation`.
        let valid_judgment = standalone_build_stage_with_prelude(valid_source, "build")
            .prepare_side_table(&Default::default(), &mut timings)
            .and_then(|interval| {
                interval.judge_and_publish(
                    source_compiler::BuildEntry::Selected,
                    terminal_codec::TerminalPublication::Invocation,
                    &mut timings,
                )
            })
            .expect("compile valid build");
        assert!(valid_judgment.invocation.accepted.source_map().is_some());
        assert!(admit(valid_judgment));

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
            .prepare_side_table(&Default::default(), &mut timings)
            .and_then(|interval| {
                interval.judge_and_publish(
                    source_compiler::BuildEntry::Selected,
                    terminal_codec::TerminalPublication::Invocation,
                    &mut timings,
                )
            })
            .expect("compile spoof build");
        assert!(
            !admit(spoof_judgment),
            "spoofed user BuildPlan must fail closed for Build execution"
        );

        // 2. Portable publication fails closed (must be Invocation).
        let interval = standalone_build_stage_with_prelude(valid_source, "build")
            .prepare_side_table(&Default::default(), &mut timings)
            .expect("prepare side-table interval");
        let portable = interval
            .judge_and_publish(
                source_compiler::BuildEntry::Selected,
                terminal_codec::TerminalPublication::Portable,
                &mut timings,
            )
            .expect("publish portable");
        assert!(
            !admit(portable),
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
            .prepare_side_table(&Default::default(), &mut timings)
            .and_then(|interval| {
                interval.judge_and_publish(
                    source_compiler::BuildEntry::Selected,
                    terminal_codec::TerminalPublication::Invocation,
                    &mut timings,
                )
            })
            .expect("compile build with foreign boundary trait");
        assert!(
            !admit(unbound_judgment),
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
        let stage = standalone_build_stage_with_prelude(
            r#"
machine build<'storage>(plan: @mutable BuildPlan<'storage>) reaches none {
    plan.product = BuildProduct::Package { name: "demo" };
}
"#,
            "build",
        );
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
        let refusal = crate::build_execution::prepare_build_evaluation(
            crate::build_execution::BuildEvaluationRequest {
                source_acquisition: Some(&foreign_acquisition),
                ..crate::build_execution::BuildEvaluationRequest::standalone(judgment)
            },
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
            .prepare_side_table(&Default::default(), &mut timings)
            .expect("prepare side-table interval")
            .check_whole_subject_with_timings(&mut timings)
            .expect("whole-subject check admits valid helper + user const");
        assert_eq!(whole_constants.len(), 1);
        assert_eq!(whole_constants[0].name, "TARGET_LIMIT");
        assert!(whole_constants[0].value.is_some());

        let judgment = stage
            .prepare_side_table(&Default::default(), &mut timings)
            .and_then(|interval| {
                interval.judge_and_publish(
                    source_compiler::BuildEntry::Selected,
                    terminal_codec::TerminalPublication::Invocation,
                    &mut timings,
                )
            })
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
        let invalid_interval = standalone_build_stage(invalid_subject, "build")
            .prepare_side_table(&Default::default(), &mut timings);
        let whole_result = invalid_interval
            .and_then(|interval| interval.check_whole_subject_with_timings(&mut timings));
        assert!(
            whole_result.is_err(),
            "whole-subject check must refuse an unused invalid helper machine fail-closed"
        );
    }
}
