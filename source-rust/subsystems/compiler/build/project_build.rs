//! Run accepted Build entries, retain their activations until sources settle, and
//! produce `PlannedProduct` / `SettledDependency` handoffs for compilation.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Mechanism (Notes Last Updated: 2026-12-17)
//
// In Omega, `build.omg` is a normal checked Omega program that we evaluate on
// the Psi interpreter against a bounded host service trait (`PlanningServices`).
// `interpret()` advances a `TerminalBuildActivation` in 1024-step slices,
// answering four kinds of host pauses:
//   - `Query`: assembles the queried Product declarations and verifies that
//     every mounted dependency matches an issued `DependencyPurpose::Product`
//     registration.
//   - `Provide`: installs a provider resolved from invoker-supplied libraries.
//   - `Prepare`: prepares a dependency and binds its inputs/handoff digests to
//     the activation's registered ordinal and alias.
//   - `Returned`: resolves post-return validation requests and returns a
//     `ReturnedPlanningStage`.
//
// A returned Build can either chain into a `PreparedSuccessor` (carrying earlier
// stages' files, advisories, and `used_programs` in `BuildPreparations` while
// refusing repeated `(path, content_identity, libraries, providers, unsafe_atoms)`
// cycles), settle as a `SettledDependency` for downstream consumers, or open
// directly into a `PlannedProduct` / `PendingProduct`. `open_pending` schedules
// any owed full-package Build recheck on a background budget worker while the
// caller constructs handoffs, settling the Product only after the recheck passes.

// Scope Boundary
//
// This crate owns Build-script evaluation, multi-stage Build chaining,
// dependency handoff custody, and `PlannedProduct` / `RegisteredTestPlan`
// construction. We intentionally do not acquire remote packages or write
// lockfiles (that belongs to `package-manager`), and we delegate source/native
// compilation to `compiler`.

// Why `PreparedSuccessor::capture_for` and `SettledDependency::require_own_graph`
// bind handoffs to their issuing acquisition:
//
// A Build entry may only supply source trees and directory mappings that belong
// to the same captured source acquisition that invoked it. Checking `self.issuer`
// and `inputs.source_inputs()` stops a stale or cross-graph dependency handoff
// from smuggling unreviewed files into a Product compilation.

// Lifecycle (evaluate a dependency Build and open its Product):
//   1. Prepare a `PreparedPlanningStage` via `prepare` / `prepare_in_project`
//      and run `interpret(stage, &mut services)`.
//   2. Call `returned.settle_dependency(inputs)` to retain `SettledDependency`.
//   3. Call `settled.open_product(inputs)` — or `open_pending` + `.settle()` to
//      overlap the owed Build recheck with handoff construction. Passing
//      `inputs` from a different acquired source graph is refused by
//      `require_own_graph`.

pub use source_compiler::SourcePreparation;

#[path = "evaluation/result/result.rs"]
pub mod build_evaluation_result;
#[path = "evaluation/evaluation.rs"]
pub mod build_execution;
#[path = "settings/settings.rs"]
pub mod build_settings;

mod planning;
pub use planning::native_entry::NativeEntryLimits;
pub use planning::observations;
pub use planning::package_review::{
    CheckedPackagePolicy, RetainedPackageSourceReview, ReviewedNativeExecution,
    ReviewedNativeExecutionOperation, ReviewedPreparation, ReviewedUnsafeAdmission,
    ReviewedUnsafeAuthority, ReviewedUnsafeDependency, ReviewedUnsafeOrigin, ReviewedUnsafePath,
    ReviewedUnsafeUse, SourceFreePackageReviewInputs, SourceFreePackageReviewReport,
    SourceFreeServiceDeclaration, review_package_from_accepted_summary,
};
pub use planning::product::{
    CheckedEntry, CheckedEntryOutgoingOperations, CheckedProduct, CoverageGap,
    OutgoingBoundaryOperation, OutgoingCoverage, OutgoingOperationAssumption,
    OutgoingOperationBinding, ProductStage, PublishedDeployment, PublishedProduct,
};
pub use planning::registered_tests::{RegisteredTestPlan, TestExecution};
#[doc(hidden)]
pub use planning::source::build_recheck_test_support;
pub use planning::source::{
    AssembledPlanningStage, OwedBuildRecheck, PendingProduct, PlannedProduct, PlanningRequest,
    PlanningSources, PreparedPlanningStage, SpeculativeBuildRecheck, assemble_in_project,
    finish_assembled_in_project, prepare, prepare_in_project, rechecks_outlive_caller,
    with_build_rechecks,
};
pub use planning::wave_scheduler::{PackageId, PackageJobQueue, PackageWaves, WaveScheduleError};
pub use source_compiler::AutomaticDischargeMode;

use planning::source;

use crate::build_execution::host::bindings::BuildProductQuery;
use crate::build_execution::host::requests::BuildDependencyPreparation;
use crate::build_execution::{
    BuildDependencySelection, BuildSourceResult, CompileFailure, EvaluatedBuild,
    PreparedBuildEvaluation, ReturnedBuild, SourceBuildDeclaration, TerminalBuildActivation,
    TerminalBuildStep,
};
use diagnostics::{BuildDiagnosticContext, Diagnostic};
use package_compilation::PackageCompilationInputs;
use package_compilation::build_declarations::BuildRequest;
use package_compilation::source_imports::ProductQueryDependency;

/// Resolves Build requests against the services granted to this stage. The activation
/// checks each answer against its pending call before resuming.
pub trait PlanningServices {
    fn query_dependencies(
        &mut self,
        _activation: &TerminalBuildActivation,
        _request: &BuildProductQuery,
    ) -> Result<Vec<ProductQueryDependency>, CompileFailure> {
        Err(vec![
            Diagnostic::error(
                "Build requested a Product description without a granted query service",
            )
            .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
        ]
        .into())
    }

    fn prepare_dependency(
        &mut self,
        _activation: &TerminalBuildActivation,
        _request: &BuildDependencyPreparation,
    ) -> Result<ProductQueryDependency, CompileFailure> {
        Err(vec![
            Diagnostic::error(
                "Build requested dependency preparation without a granted dependency service",
            )
            .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
        ]
        .into())
    }

    /// Resolves the registration chosen for a full check after the Build returns.
    fn validation_subject(
        &mut self,
        _issued: &[crate::build_execution::host::requests::IssuedBuildRequest],
        _request: &crate::build_execution::host::requests::BuildValidationRequest,
    ) -> Result<crate::build_execution::DependencyValidationSubject, CompileFailure> {
        Err(refusal(
            "Build validation requires a registered dependency service".into(),
        ))
    }

    /// Returns the named root acquired from this activation when a later stage needs it.
    fn declared_source(
        &mut self,
        _activation: &TerminalBuildActivation,
    ) -> Result<Option<PackageCompilationInputs>, CompileFailure> {
        Ok(None)
    }

    /// Returns the resolved Product that supplied this Build provider declaration.
    fn provider_product(
        &mut self,
        _handoff: &package_compilation::PackageBuildHandoff,
    ) -> Result<PlannedProduct, CompileFailure> {
        Err(refusal(
            "Build requested a provider without a granted provider service".into(),
        ))
    }
}

impl PlanningServices for () {}

/// Controls whether a dependency contributes only declarations its caller reaches or
/// checks the whole package, including its Build helpers.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DependencyCheck {
    DemandedClosure,
    FullPackage,
}

/// A named dependency whose Build has finished against this source graph.
pub struct SettledDependency {
    evaluated: EvaluatedBuild,
    source: Option<source::PlanningSource>, // `None` for restored bundled Builds; opening requires a live source.
    inputs: PackageCompilationInputs, // Locks `open_*` calls to this exact acquired source graph.
}

impl SettledDependency {
    #[doc(hidden)]
    pub fn from_restored_bundled(
        evaluated: EvaluatedBuild,
        inputs: PackageCompilationInputs,
    ) -> Self {
        Self {
            evaluated,
            source: None,
            inputs,
        }
    }

    /// Release the live Build-stage `PlanningSource` once bundled handoffs have
    /// been precomputed and stored, keeping the evaluated Build and inputs.
    pub fn into_restored_bundled(self) -> Self {
        Self {
            evaluated: self.evaluated,
            source: None,
            inputs: self.inputs,
        }
    }

    pub fn has_live_source(&self) -> bool {
        self.source.is_some()
    }

    pub fn inputs(&self) -> &PackageCompilationInputs {
        &self.inputs
    }

    pub fn evaluated(&self) -> &EvaluatedBuild {
        &self.evaluated
    }

    pub fn open_product(
        &self,
        inputs: PackageCompilationInputs,
    ) -> Result<PlannedProduct, CompileFailure> {
        self.open_pending(inputs, DependencyCheck::DemandedClosure)?
            .settle()
    }

    /// Starts a speculative Build recheck from `Build`-scope sources only so it
    /// can overlap with dependency handoff waves; adopted only on an exact
    /// fail-closed fingerprint match in [`Self::open_pending_with_speculative_recheck`].
    pub fn start_speculative_build_recheck(
        &self,
        inputs: &PackageCompilationInputs,
        scope: DependencyCheck,
    ) -> Option<SpeculativeBuildRecheck> {
        if self.require_own_graph(inputs).is_err() {
            return None;
        }
        let mut evaluated = self.evaluated.clone();
        if scope == DependencyCheck::FullPackage
            && evaluated.subject_validation
                == crate::build_execution::BuildSubjectValidation::EntryOnly
        {
            evaluated.subject_validation =
                crate::build_execution::BuildSubjectValidation::NeedsOwnerCheck;
        }
        let source = self.source.as_ref()?.clone();
        source.start_speculative_build_recheck(evaluated, Some(inputs))
    }

    /// Populate shared operator-family inventories and parsed syntax units for
    /// this Product's base closure concurrently with dependency handoff waves.
    pub fn prepare_product_syntax_closure(
        &self,
        inputs: &PackageCompilationInputs,
    ) -> Option<artifacts::compile_timings::CompileTimings> {
        if self.require_own_graph(inputs).is_err() {
            return None;
        }
        let source = self.source.as_ref()?.clone();
        source.prepare_product_syntax_closure(&self.evaluated, inputs)
    }

    /// Like [`Self::open_pending`], adopting `speculative` when its canonical
    /// `Build`-scope fingerprint matches the opened Product byte-for-byte.
    pub fn open_pending_with_speculative_recheck(
        &self,
        inputs: PackageCompilationInputs,
        scope: DependencyCheck,
        speculative: Option<SpeculativeBuildRecheck>,
        prepared_timings: Option<artifacts::compile_timings::CompileTimings>,
    ) -> Result<PendingProduct, CompileFailure> {
        self.require_own_graph(&inputs)?;
        let mut evaluated = self.evaluated.clone();
        if scope == DependencyCheck::FullPackage
            && evaluated.subject_validation
                == crate::build_execution::BuildSubjectValidation::EntryOnly
        {
            evaluated.subject_validation =
                crate::build_execution::BuildSubjectValidation::NeedsOwnerCheck;
        }
        let source = self
            .source
            .as_ref()
            .ok_or_else(|| refusal("restored bundled Build has no live planning source".into()))?
            .clone();
        source.open_pending_with_speculative(
            evaluated,
            Some(&inputs),
            speculative,
            prepared_timings,
        )
    }

    /// Opens the Product while an idle worker rechecks this Build on the Product's
    /// sources. Callers can build its handoff at once; the Product opens after the check passes.
    pub fn open_pending(
        &self,
        inputs: PackageCompilationInputs,
        scope: DependencyCheck,
    ) -> Result<PendingProduct, CompileFailure> {
        self.require_own_graph(&inputs)?;
        let mut evaluated = self.evaluated.clone();
        if scope == DependencyCheck::FullPackage
            && evaluated.subject_validation
                == crate::build_execution::BuildSubjectValidation::EntryOnly
        {
            evaluated.subject_validation =
                crate::build_execution::BuildSubjectValidation::NeedsOwnerCheck;
        }
        let source = self
            .source
            .as_ref()
            .ok_or_else(|| refusal("restored bundled Build has no live planning source".into()))?
            .clone();
        source.open_pending(evaluated, Some(&inputs))
    }

    /// Opens only the entry, operand, and imported files needed for a dependency Build
    /// handoff, without loading unimported package files.
    pub fn open_pending_for_handoff(
        &self,
        inputs: PackageCompilationInputs,
    ) -> Result<PendingProduct, CompileFailure> {
        self.require_own_graph(&inputs)?;
        let source = self
            .source
            .as_ref()
            .ok_or_else(|| refusal("restored bundled Build has no live planning source".into()))?
            .clone();
        source.open_pending_for_handoff(self.evaluated.clone(), Some(&inputs))
    }

    /// Like [`Self::open_pending_for_handoff`], opening against a forked copy of
    /// the admitted source coordinate prefix so independent dependency Products
    /// can open concurrently in a handoff batch.
    pub fn open_pending_for_handoff_isolated(
        &self,
        inputs: PackageCompilationInputs,
    ) -> Result<PendingProduct, CompileFailure> {
        self.require_own_graph(&inputs)?;
        let source = self
            .source
            .as_ref()
            .ok_or_else(|| refusal("restored bundled Build has no live planning source".into()))?
            .clone();
        source.open_pending_for_handoff_isolated(self.evaluated.clone(), Some(&inputs))
    }

    fn require_own_graph(&self, inputs: &PackageCompilationInputs) -> Result<(), CompileFailure> {
        if inputs.source_inputs() != self.inputs.source_inputs() {
            return Err(refusal(
                "Product handoffs belong to another acquired source graph".into(),
            ));
        }
        Ok(())
    }
}

/// Normal return from the invocation that accepted and checked this Build entry.
pub struct ReturnedPlanningStage {
    evaluation: PreparedBuildEvaluation,
    source: source::PlanningSource,
    returned: ReturnedBuild,
    preparations: BuildPreparations,
}

/// Earlier stages of one package that returned another Build entry. Their chosen files
/// and recorded observations stay on the final Product, separate from its own settings.
#[derive(Default)]
struct BuildPreparations {
    file_imports: source_compiler::FileImportAdvisories,
    declaration_usage: source_compiler::DeclarationUsageAdvisories,
    package_capture: Option<package_compilation::BuildSnapshotCapture>,
    first_stage_in_package: usize, // Advances when a successor freezes into a new directory so `preceding_entries` stays within one package.
    used_programs: package_compilation::ProgramLaunchTable,
    stages: Vec<(
        package_compilation::build_declarations::BuildEntryPath,
        EvaluatedBuild,
    )>,
    files: Vec<std::path::PathBuf>, // Build files retained from earlier stages in the same package directory.
    entries: Vec<(
        std::path::PathBuf,
        String,
        Vec<package_compilation::source_imports::SuppliedBuildLibrary>,
        source_compiler::InterpretedProviderSelections,
        language_core::core_vocabulary::UnsafeAtomSet,
    )>, // Cycle-detection history of `(path, content_identity, libraries, providers, unsafe_atoms)`.
}

/// Next Build entry returned by a stage; only that Build may supply its source and bindings.
pub struct PreparedSuccessor {
    directories: package_compilation::build_execution::BuildDirectoryMappings,
    issuer: package_compilation::CapturedLocalSource,
    enabled_unsafe_atoms: language_core::core_vocabulary::UnsafeAtomSet,
    source_owner: Option<package_compilation::CompletedAnonymousSource>,
    providers: source_compiler::InterpretedProviderSelections,
    capture: package_compilation::CapturedLocalSource,
    path: std::path::PathBuf,
    libraries: Vec<package_compilation::source_imports::SuppliedBuildLibrary>,
    preparations: BuildPreparations,
}

pub use source_compiler::{DeclarationUsageAdvisories, FileImportAdvisories};

impl PreparedSuccessor {
    /// Returns the successor source capture only for the acquisition that issued it.
    pub fn capture_for(
        &self,
        issuer: &package_compilation::CapturedLocalSource,
    ) -> Result<&package_compilation::CapturedLocalSource, String> {
        if self.issuer != *issuer {
            return Err("successor directory was issued by another source acquisition".into());
        }
        Ok(&self.capture)
    }

    pub fn path(&self) -> &std::path::Path {
        &self.path
    }
}

impl ReturnedPlanningStage {
    pub fn finish_successor(
        self,
        libraries: Vec<package_compilation::source_imports::SuppliedBuildLibrary>,
    ) -> Result<PreparedSuccessor, CompileFailure> {
        let directory = self.returned.successor_directory().cloned();
        let directories = self.returned.successor_directories.clone();
        let (entry, capture) = self.returned.successor_source().map_err(refusal)?;
        let entry = entry.clone();
        let capture = capture.clone();
        let mut preparations = self.preparations;
        for grant in self.evaluation.used_programs().values() {
            if preparations
                .used_programs
                .get(grant.logical_path())
                .is_none()
            {
                let _ = preparations.used_programs.insert(grant.clone());
            }
        }
        let evaluated = self
            .evaluation
            .complete_successor(self.returned, &libraries)?;
        let mut source = self.source;
        preparations.file_imports = std::mem::take(&mut source.file_imports);
        preparations.declaration_usage = std::mem::take(&mut source.declaration_usage);
        let issuer = capture.clone();
        let capture = match directory {
            Some(directory) => {
                preparations.package_capture =
                    Some(package_compilation::BuildSnapshotCapture::PackageInventory);
                let staging = evaluated
                    .configuration
                    .observation_summary
                    .as_ref()
                    .and_then(|summary| summary.staged_output_tree());
                let next = directory
                    .freeze(capture.canonical_live_root(), staging)
                    .map_err(refusal)?;
                if next == capture {
                    source
                        .retain_build_files(capture.canonical_live_root(), &mut preparations.files);
                } else {
                    preparations.files.clear();
                    preparations.first_stage_in_package = preparations.stages.len() + 1;
                }
                next
            }
            None => {
                source.retain_build_files(capture.canonical_live_root(), &mut preparations.files);
                capture
            }
        };
        let path = capture.canonical_live_root().join(entry.as_str());
        let identity = &capture.normalized().content_identity;
        let (providers, source_owner) =
            source.successor_provider_selections(&entry, &libraries, &evaluated)?;
        let enabled_unsafe_atoms = evaluated.configuration.enabled_unsafe_atoms;
        if preparations
            .entries
            .iter()
            .any(|(file, content, inputs, choices, atoms)| {
                file == &path
                    && content == identity
                    && inputs == &libraries
                    && choices == &providers
                    && atoms == &enabled_unsafe_atoms
            })
        {
            return Err(refusal(format!(
                "Build successor repeats the same inputs for {}",
                path.display()
            )));
        }
        preparations.stages.push((entry, evaluated));
        preparations.entries.push((
            path.clone(),
            identity.clone(),
            libraries.clone(),
            providers.clone(),
            enabled_unsafe_atoms,
        ));
        Ok(PreparedSuccessor {
            directories,
            issuer,
            enabled_unsafe_atoms,
            source_owner,
            providers,
            capture,
            path,
            preparations,
            libraries,
        })
    }

    pub fn source_completion_accounting(
        &self,
    ) -> &source_compiler::compile_time_invocations::SourceCompletionAccounting {
        self.evaluation.source_completion_accounting()
    }

    /// Returns all executable grants consumed by this Build and its earlier stages.
    pub fn used_programs(&self) -> package_compilation::ProgramLaunchTable {
        let mut combined = self.preparations.used_programs.clone();
        for grant in self.evaluation.used_programs().values() {
            if combined.get(grant.logical_path()).is_none() {
                let _ = combined.insert(grant.clone());
            }
        }
        combined
    }

    pub fn returned(&self) -> &ReturnedBuild {
        &self.returned
    }

    pub fn has_dependency_validation(&self) -> bool {
        self.returned.has_dependency_validation()
            || self
                .preparations
                .stages
                .iter()
                .any(|(_, build)| !build.dependency_validation.is_empty())
    }

    pub fn has_independent_composition(&self) -> bool {
        self.returned.product_selections.iter().any(|selection| {
            selection.composition
                == Some(semantic_vocabulary::source_selections::CompositionMode::Independent)
        }) || self.preparations.stages.iter().any(|(_, build)| {
            build
                .configuration
                .product_selection_requests
                .iter()
                .any(|request| {
                    request.composition
                        == Some(
                            semantic_vocabulary::source_selections::CompositionMode::Independent,
                        )
                })
        })
    }

    pub fn observe_source_declaration(&self) -> Result<SourceBuildDeclaration, CompileFailure> {
        self.evaluation.observe_source_declaration(&self.returned)
    }

    pub fn settle_workspace_declaration(self) -> Result<SourceBuildDeclaration, CompileFailure> {
        self.evaluation.settle_workspace_declaration(self.returned)
    }

    /// Completes this activation and opens the Product held by its original capture.
    pub fn open_product(
        self,
        inputs: Option<&PackageCompilationInputs>,
    ) -> Result<PlannedProduct, CompileFailure> {
        let (source, evaluated) = self.complete_activation(inputs)?;
        source.open_product(evaluated, inputs)
    }

    /// Like [`Self::open_product`], but rechecks the returned Build on an idle worker.
    /// Call [`PendingProduct::settle`] or [`PendingProduct::release_for_check`] to open it.
    pub fn open_pending(
        self,
        inputs: Option<&PackageCompilationInputs>,
    ) -> Result<PendingProduct, CompileFailure> {
        let (source, evaluated) = self.complete_activation(inputs)?;
        source.open_pending(evaluated, inputs)
    }

    fn complete_activation(
        mut self,
        inputs: Option<&PackageCompilationInputs>,
    ) -> Result<(source::PlanningSource, EvaluatedBuild), CompileFailure> {
        let mut verify = || -> Result<(), String> {
            match (self.returned.declaration(), inputs) {
                (
                    Some(package_compilation::build_declarations::BuildDeclaration::Workspace(_)),
                    _,
                ) => Err("a workspace Build returns a member roster and has no Product".into()),
                (Some(_), None) => Err(
                    "a named Build requires its acquired source graph before Product compilation"
                        .into(),
                ),
                (_, Some(inputs)) => self.returned.join_preacquired_sources(inputs),
                (None, None) => Ok(()),
            }
        };
        verify().map_err(|reason| {
            CompileFailure::source_completion(
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                ],
                self.evaluation.source_completion_accounting().clone(),
            )
        })?;
        let evaluated = self
            .evaluation
            .complete_with_sources(self.returned, inputs)?;
        Ok((
            self.source,
            retain_preparations(self.preparations, evaluated),
        ))
    }

    /// Saves this dependency's deferred Product after its Build invocation returns.
    pub fn settle_dependency(
        mut self,
        inputs: PackageCompilationInputs,
    ) -> Result<SettledDependency, CompileFailure> {
        self.returned
            .join_preacquired_sources(&inputs)
            .map_err(refusal)?;
        let evaluated = self
            .evaluation
            .complete_with_sources(self.returned, Some(&inputs))?;
        self.source.release_unused_build_frontends(&evaluated);
        Ok(SettledDependency {
            evaluated: retain_preparations(self.preparations, evaluated),
            source: Some(self.source),
            inputs,
        })
    }

    /// Matches the acquired sources to the dependency requests this Build issued.
    pub fn source_result(&mut self) -> Result<BuildSourceResult<'_>, CompileFailure> {
        self.evaluation.source_result(&mut self.returned)
    }

    pub fn complete(
        self,
        inputs: Option<&PackageCompilationInputs>,
    ) -> Result<EvaluatedBuild, CompileFailure> {
        let evaluated = self
            .evaluation
            .complete_with_sources(self.returned, inputs)?;
        Ok(retain_preparations(self.preparations, evaluated))
    }
}

fn retain_preparations(
    preparations: BuildPreparations,
    mut product: EvaluatedBuild,
) -> EvaluatedBuild {
    product.preparations.reserve(preparations.stages.len());
    for (entry, preparation) in preparations.stages {
        product
            .preparations
            .push((entry, preparation.configuration));
        for subject in preparation.dependency_validation {
            if !product.dependency_validation.contains(&subject) {
                product.dependency_validation.push(subject);
            }
        }
        for request in preparation.restricted_build_requests {
            if !product.restricted_build_requests.contains(&request) {
                product.restricted_build_requests.push(request);
            }
        }
    }
    product
}

const BUILD_INTERPRET: artifacts::compile_timings::StageMeta =
    artifacts::compile_timings::StageMeta::new(
        "Build/interpret",
        "ProducedTerminalProgram",
        "ReturnedBuild",
    );

pub fn interpret(
    stage: PreparedPlanningStage,
    services: &mut impl PlanningServices,
) -> Result<ReturnedPlanningStage, CompileFailure> {
    let PreparedPlanningStage {
        preparations,
        mut evaluation,
        mut source,
    } = stage;
    let measure = source.timings.is_enabled();
    let mut interpret_us: u128 = 0;
    let mut context = None;
    let result = (|| {
        let host_start = measure.then(std::time::Instant::now);
        let host = evaluation.execution().host()?;
        if let Some(start) = host_start {
            interpret_us = interpret_us.saturating_add(start.elapsed().as_micros());
        }
        let mut provide_us: u128 = 0;
        let start_begin = measure.then(std::time::Instant::now);
        let mut activation = host.start(|owner, declaration| {
            let provide_start = measure.then(std::time::Instant::now);
            let provided = source.provide(owner, declaration, services);
            if let Some(start) = provide_start {
                provide_us = provide_us.saturating_add(start.elapsed().as_micros());
            }
            provided
        })?;
        if let Some(start) = start_begin {
            interpret_us =
                interpret_us.saturating_add(start.elapsed().as_micros().saturating_sub(provide_us));
        }
        let ran = run(
            &mut activation,
            &mut source,
            services,
            &mut context,
            measure,
            &mut interpret_us,
        );
        let spent = activation.helper_evaluation_accounting().clone();
        ran.map_err(|failure| failure.with_source_completion_accounting(spent.clone()))?;
        let complete_start = measure.then(std::time::Instant::now);
        let completed = activation
            .complete()
            .map_err(refusal)
            .map_err(|failure| failure.with_source_completion_accounting(spent));
        if let Some(start) = complete_start {
            interpret_us = interpret_us.saturating_add(start.elapsed().as_micros());
        }
        completed
    })();
    if measure {
        source.timings.add_completed(BUILD_INTERPRET, interpret_us);
    }
    let mut returned = result.map_err(|failure| {
        let failure = match context {
            Some(context) => failure.in_build_context(context),
            None => failure,
        };
        failure.with_source_completion_accounting(evaluation.source_completion_accounting().clone())
    })?;
    returned.resolve_validation_requests(|issued, request| {
        services.validation_subject(issued, request)
    })?;
    evaluation.record_return(&returned)?;
    Ok(ReturnedPlanningStage {
        preparations,
        evaluation,
        returned,
        source,
    })
}

fn run(
    activation: &mut TerminalBuildActivation,
    source: &mut source::PlanningSource,
    services: &mut impl PlanningServices,
    context: &mut Option<BuildDiagnosticContext>,
    measure: bool,
    interpret_us: &mut u128,
) -> Result<(), CompileFailure> {
    loop {
        let step_start = measure.then(std::time::Instant::now);
        let step = activation
            .advance_diagnostic(1024)
            .map_err(|mut diagnostic| {
                diagnostic.message = format!("Build activation failed: {}", diagnostic.message);
                vec![*diagnostic]
            })?;
        if let Some(start) = step_start {
            *interpret_us = interpret_us.saturating_add(start.elapsed().as_micros());
        }
        match step {
            TerminalBuildStep::Returned => return Ok(()),
            TerminalBuildStep::NeedsWork => continue,
            TerminalBuildStep::Query(query) => {
                let (description, selections) =
                    source.describe_product(activation, &query, services)?;
                let answer_start = measure.then(std::time::Instant::now);
                activation
                    .answer_query(&query, description, &selections)
                    .map_err(refusal)?;
                if let Some(start) = answer_start {
                    *interpret_us = interpret_us.saturating_add(start.elapsed().as_micros());
                }
            }
            TerminalBuildStep::Provide => {
                let provide_start = measure.then(std::time::Instant::now);
                activation.install_provider().map_err(refusal)?;
                if let Some(start) = provide_start {
                    *interpret_us = interpret_us.saturating_add(start.elapsed().as_micros());
                }
            }
            TerminalBuildStep::Prepare(request) => {
                *context = Some(BuildDiagnosticContext::PreparingDependency);
                let dependency = services.prepare_dependency(activation, &request)?;
                let registered_alias = activation
                    .requests()
                    .iter()
                    .filter_map(|issued| match issued.request() {
                        BuildRequest::Dependency { purpose, alias, .. }
                            if *purpose == request.purpose =>
                        {
                            Some(alias.as_ref())
                        }
                        BuildRequest::ArtifactOnly | BuildRequest::Dependency { .. } => None,
                    })
                    .nth(request.request_ordinal)
                    .ok_or_else(|| {
                        refusal("dependency preparation has no issued registration".into())
                    })?;
                let root = dependency.inputs.root();
                let alias = registered_alias
                    .map(|name| name.as_str())
                    .or_else(|| dependency.inputs.package_name(root));
                if alias != Some(dependency.alias.as_str()) {
                    return Err(refusal(
                        "prepared dependency differs from its registered alias".into(),
                    ));
                }
                let selected = BuildDependencySelection {
                    purpose: request.purpose,
                    request_ordinal: request.request_ordinal,
                    package: root,
                };
                let inputs = dependency.inputs.identity_digest();
                let child_build_source = dependency
                    .child_build_source
                    .map(|commitment| commitment.digest());
                let handoff = dependency
                    .generated
                    .as_ref()
                    .map(package_compilation::PackageBuildHandoff::identity_digest);
                activation
                    .dependency_prepared(selected, inputs, child_build_source, handoff)
                    .map_err(refusal)?;
                *context = Some(BuildDiagnosticContext::ResumingBuild);
            }
        }
    }
}

fn refusal(reason: String) -> CompileFailure {
    vec![
        Diagnostic::error(format!("Build activation failed: {reason}"))
            .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
    ]
    .into()
}
