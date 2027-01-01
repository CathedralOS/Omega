//! Resolves package dependencies and runs each declaration's Build.

// Mechanism (Notes Last Updated: 2026-12-17)
//
// We drive the Build-to-Product opening pipeline for a local project, workspace
// catalog, or package-review transaction. `SourceHost` executes each package's
// Build stages (`stages.rs`), satisfies suspended dependency queries
// (`services.rs`), forwards ordinary dependency registrations across successor
// entries (`successor_inputs.rs`), and joins independent registrations of the
// same source (`dependency_executions.rs`) into one `ResolvedProject`.
//
// The session retains immutable bundled Builds and their checked reviews.
// A restored Build runs again only when a caller needs live planning inputs.
// Its normalized product digest must match the session's record.
//
// `open_products` runs the root Build once for all requested targets, settles
// lockfile deployment policies, validates explicitly selected dependencies
// (`validation.rs`), forms dependency Build handoffs, and returns a
// `ProjectProducts` bundle whose pending Build rechecks settle before reporting.

// Scope Boundary
//
// This module owns Build execution, source-graph joining, and opening planned
// Products. It does not compile Product code to Psi/native images, decide
// package review policies (`crate::review`), or mutate lockfiles
// (`crate::transaction`). Workspace catalogs are admitted only through the
// check entry points (`workspace_check.rs`), never `open_products`.
mod bundled_store;
mod dependency_executions;
mod services;
mod stages;
mod successor_inputs;
mod validation;
mod workspace_check;
pub(crate) use bundled_store::BundledStore;
pub use workspace_check::{
    CheckSubject, GraphProduct, GraphSubject, ProjectGraph, discover_check_root,
    open_check_subjects, open_graph_subjects,
};

use crate::resolution::source::{
    AcquiredBuildSource, AcquiredWorkspaceBuild, BuildSourceAcquisition, BuildSourceAcquisitions,
    CatalogInput, CatalogPreparation, DeclaredBuildSource, ExecutedSourceResolution,
    ResolvedBuildSources, WorkspaceMemberObservation,
};
use crate::{PackageBuildSession, PackageCommandError};
use artifacts::compile_timings::{CompileTimings, StageMeta};
use dependency_executions::{SettledRegistration, SettledSource, require_programs};
use diagnostics::Diagnostic;
use package_compilation::build_declarations::DependencyPurpose;
use package_compilation::{BuildSnapshotRequest, PackageCompilationInputs};
use project_build::ReturnedPlanningStage;
use std::cell::RefCell;
use std::path::Path;
use std::rc::Rc;
use std::sync::Arc;
use target::TargetProfile;

/// Root Build joined with its resolved source graph, ready to check against
/// the project lock and open its Product.
struct ResolvedProject {
    sources: ResolvedBuildSources,
    root: ReturnedPlanningStage,
    inputs: PackageCompilationInputs, // Root compilation inputs joined with the resolved source graph.
}

/// Completed Build executions from one package transaction; each Product opens
/// against the exact source graph its Build acquired.
///
/// A bundled dependency can reuse its evaluated Build within the session.
/// A review miss materializes the live Build and verifies the result before use.
pub(crate) struct PackageReviewBuilds(Vec<PackageReviewBuildEntry>);

struct BundledBuildContext {
    staged: bool,
    diagnostic_sink: DiagnosticSinkGrant,
    stdlib_reuse: package_compilation::stdlib_bundle::StdlibReusePolicy,
    source: AcquiredBuildSource,
    bundled_store_key: [u8; 32], // Domain-separated key for the session's bundled Build.
    profile: TargetProfile,      // Host Build profile used if live materialization is needed.
}

struct PackageReviewBuildEntry {
    build: std::sync::Mutex<project_build::SettledDependency>, // Upgraded in place from restored to live on a review-store miss.
    bundled_context: Option<BundledBuildContext>, // Present only for eligible immutable bundled dependencies.
}

/// Resolved package graph and the Build results that produced it.
pub struct ResolvedPackageProject {
    pub(crate) sources: ResolvedBuildSources,
    pub(crate) builds: PackageReviewBuilds,
}

impl PackageReviewBuilds {
    fn find_entry(
        &self,
        inputs: &PackageCompilationInputs,
    ) -> Result<&PackageReviewBuildEntry, project_build::build_evaluation_result::CompileFailure>
    {
        let source = inputs.source_inputs();
        let mut matched: Option<&PackageReviewBuildEntry> = None;
        for entry in &self.0 {
            let guard = entry
                .build
                .lock()
                .expect("package review build lock poisoned");
            if guard.inputs().root() == inputs.root() && guard.inputs().source_inputs() == source {
                if matched.is_some() {
                    return Err(vec![
                        Diagnostic::error(
                            "package review has multiple Build executions for the same source occurrence",
                        )
                        .with_refusal_kind(diagnostics::PackageRefusalKind::ProjectConfigurationInvalid),
                    ]
                    .into());
                }
                matched = Some(entry);
            }
        }
        matched.ok_or_else(|| {
            vec![
                Diagnostic::error(
                    "package review has no settled Build for its exact acquired sources",
                )
                .with_refusal_kind(diagnostics::PackageRefusalKind::ProjectConfigurationInvalid),
            ]
            .into()
        })
    }

    /// Returns the bundled build store key and evaluated Build when this
    /// occurrence belongs to an eligible immutable bundled dependency.
    pub(crate) fn bundled_review_context(
        &self,
        inputs: &PackageCompilationInputs,
    ) -> Result<
        Option<(
            [u8; 32],
            project_build::build_evaluation_result::EvaluatedBuild,
        )>,
        project_build::build_evaluation_result::CompileFailure,
    > {
        let entry = self.find_entry(inputs)?;
        let Some(context) = &entry.bundled_context else {
            return Ok(None);
        };
        let guard = entry
            .build
            .lock()
            .expect("package review build lock poisoned");
        if !crate::review::is_eligible_bundled_review_evaluated(guard.evaluated()) {
            return Ok(None);
        }
        Ok(Some((context.bundled_store_key, guard.evaluated().clone())))
    }

    pub(crate) fn product(
        &self,
        inputs: &PackageCompilationInputs,
        session: &mut PackageBuildSession,
    ) -> Result<project_build::PlannedProduct, project_build::build_evaluation_result::CompileFailure>
    {
        let entry = self.find_entry(inputs)?;
        let mut guard = entry
            .build
            .lock()
            .expect("package review build lock poisoned");
        if !guard.has_live_source() {
            let Some(context) = &entry.bundled_context else {
                return Err(vec![
                    Diagnostic::error("restored bundled Build has no live planning source")
                        .with_refusal_kind(
                            diagnostics::PackageRefusalKind::ProjectConfigurationInvalid,
                        ),
                ]
                .into());
            };
            let live = materialize_bundled_live_build(context, &guard, session)?;
            *guard = live;
        }
        guard
            .open_pending(inputs.clone(), project_build::DependencyCheck::FullPackage)?
            .settle()
    }
}

fn materialize_bundled_live_build(
    context: &BundledBuildContext,
    restored: &project_build::SettledDependency,
    session: &mut PackageBuildSession,
) -> Result<project_build::SettledDependency, project_build::build_evaluation_result::CompileFailure>
{
    let invalid = |reason: String| -> project_build::build_evaluation_result::CompileFailure {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::PackageRefusalKind::ProjectConfigurationInvalid),
        ]
        .into()
    };
    let resolver = build_consent::source_acquisition::SourceResolver::for_current_user(
        build_consent::source_acquisition::PrimaryGitChoices::default(),
    )
    .map_err(|error| invalid(error.to_string()))?;
    let mut acquisitions = BuildSourceAcquisitions::new(
        &resolver,
        crate::resolution::graph::GitResolutionOptions {
            pins: None,
            offline: true,
        },
        context.source.root_request().clone(),
    );
    let acquired = acquisitions
        .retain_root(context.source.clone())
        .map_err(|error| invalid(error.to_string()))?;
    let mut host = SourceHost {
        staged: context.staged,
        keep_live_bundled_builds: true,
        check_log: None,
        root_programs: Default::default(),
        root_network: Default::default(),
        diagnostic_sink: context.diagnostic_sink,
        stdlib_reuse: context.stdlib_reuse,
        session,
        acquisitions: &mut acquisitions,
        profile: context.profile,
        timings: false,
        preparation: Default::default(),
        observed: Default::default(),
        active: Vec::new(),
        settled: Vec::new(),
        settled_by_source: Default::default(),
        settled_by_identity: Vec::new(),
        target_profiles: vec![context.profile],
        toolchain_identity_slot: None,
        bundled_timings: CompileTimings::default(),
        ready_builds: Default::default(),
        project_core: Default::default(),
        active_bundled_children: Default::default(),
        deferred: Default::default(),
        in_defer_scope: false,
    };
    let purpose = restored.inputs().compilation_purpose();
    let executed = host
        .execute(
            &acquired.entry_path(),
            &acquired,
            None,
            Some((purpose, &Default::default())),
            &[],
        )
        .map_err(|error| {
            error
                .compilation_failure()
                .cloned()
                .unwrap_or_else(|| invalid(error.to_string()))
        })?;
    let child = executed.receiving;
    let stage = executed.stage;
    let declared = child
        .declare_build(stage.returned())
        .map_err(|error| invalid(error.to_string()))?;
    declared
        .require_dependency()
        .map_err(|error| invalid(error.to_string()))?;
    let resolved = host.join(child, stage, false).map_err(|error| {
        error
            .compilation_failure()
            .cloned()
            .unwrap_or_else(|| invalid(error.to_string()))
    })?;
    let live = resolved.root.settle_dependency(resolved.inputs)?;
    host.session
        .record_source_completion(live.evaluated().source_completion_accounting.clone());
    let live_digest =
        crate::review::evaluated_build_product_digest(live.evaluated()).map_err(invalid)?;
    let restored_digest =
        crate::review::evaluated_build_product_digest(restored.evaluated()).map_err(invalid)?;
    if live.inputs().source_inputs() != restored.inputs().source_inputs()
        || live_digest != restored_digest
    {
        return Err(invalid(
            "lazily materialized bundled Build differs from its restored build-store entry"
                .to_owned(),
        ));
    }
    Ok(live)
}

/// Runs the root Build and resolves its requested dependency graph.
pub fn resolve_build_sources(
    session: &mut PackageBuildSession,
    acquired: AcquiredBuildSource,
    acquisitions: &mut BuildSourceAcquisitions<'_>,
    inputs: RootBuildInputs,
) -> Result<ResolvedPackageProject, PackageCommandError> {
    let profile = TargetProfile::host_if_supported()
        .ok_or_else(|| "package Build execution requires a supported host".to_owned())?;
    let acquired = acquisitions.retain_root(acquired)?;
    let mut host = SourceHost {
        staged: false,
        keep_live_bundled_builds: true,
        check_log: None,
        root_programs: inputs.programs,
        root_network: inputs.network,
        diagnostic_sink: inputs.diagnostic_sink,
        stdlib_reuse: inputs.stdlib_reuse,
        session,
        acquisitions,
        profile,
        timings: false,
        preparation: Default::default(),
        observed: Default::default(),
        active: Vec::new(),
        settled: Vec::new(),
        settled_by_source: Default::default(),
        settled_by_identity: Vec::new(),
        target_profiles: vec![profile],
        toolchain_identity_slot: None,
        bundled_timings: CompileTimings::default(),
        ready_builds: Default::default(),
        project_core: Default::default(),
        active_bundled_children: Default::default(),
        deferred: Default::default(),
        in_defer_scope: false,
    };
    let result = host.resolve(&acquired.entry_path(), acquired, inputs.snapshot);
    if let Err(error) = &result {
        host.session
            .record_source_completion(error.source_completion_accounting().clone());
    }
    let project = result.map_err(|error| {
        error.with_source_completion_accounting(host.session.source_completion_accounting().clone())
    })?;
    let root = project
        .root
        .settle_dependency(project.inputs)
        .map_err(|failure| {
            let error = PackageCommandError::from(failure);
            host.session
                .record_source_completion(error.source_completion_accounting().clone());
            error.with_source_completion_accounting(
                host.session.source_completion_accounting().clone(),
            )
        })?;
    host.session
        .record_source_completion(root.evaluated().source_completion_accounting.clone());
    for index in 0..host.settled.len() {
        let can_defer_live = host.settled[index].bundled_store_key.is_some()
            && crate::review::is_eligible_bundled_review_evaluated(
                host.settled[index].build.evaluated(),
            );
        if !can_defer_live {
            host.ensure_live_settled(index)?;
        }
    }
    let mut builds = Vec::with_capacity(host.settled.len() + 1);
    builds.extend(host.settled.into_iter().map(|dependency| {
        let bundled_context = dependency
            .bundled_store_key
            .filter(|_| {
                crate::review::is_eligible_bundled_review_evaluated(dependency.build.evaluated())
            })
            .map(|bundled_store_key| BundledBuildContext {
                source: dependency.source,
                staged: false,
                diagnostic_sink: DiagnosticSinkGrant::Default,
                stdlib_reuse: inputs.stdlib_reuse,
                bundled_store_key,
                profile,
            });
        PackageReviewBuildEntry {
            build: std::sync::Mutex::new(dependency.build),
            bundled_context,
        }
    }));
    builds.push(PackageReviewBuildEntry {
        build: std::sync::Mutex::new(root),
        bundled_context: None,
    });
    Ok(ResolvedPackageProject {
        sources: project.sources,
        builds: PackageReviewBuilds(builds),
    })
}

struct PreparedRequest {
    settled: usize,
    acquisition: AcquiredBuildSource,
}

struct ExecutedBuild {
    receiving: AcquiredBuildSource,
    preparations: Vec<(
        package_compilation::build_declarations::BuildEntryPath,
        Vec<successor_inputs::PreparedInput>,
    )>,
    stage: ReturnedPlanningStage,
    /// Requests use a purpose-local ordinal because alias lookup may inspect several candidates.
    requests: Vec<((DependencyPurpose, usize), PreparedRequest)>,
    /// True when `prepare_local_wave` already discovered and queued this Build's Product children.
    wave_expanded: bool,
}

impl ExecutedBuild {
    fn catalog_inputs(
        &mut self,
        settled: &[SettledSource],
    ) -> Result<Vec<CatalogInput>, PackageCommandError> {
        let result = self.stage.source_result()?;
        let demanded = result.demanded_sources();
        let prep_count: usize = self.preparations.iter().map(|(_, deps)| deps.len()).sum();
        let mut inputs = Vec::with_capacity(prep_count + demanded.len());
        for (ordinal, (successor, dependencies)) in self.preparations.iter().enumerate() {
            for dependency in dependencies {
                let selected = &dependency.prepared;
                let supplier = &settled[selected.settled];
                let graph = supplier
                    .graph
                    .as_ref()
                    .ok_or_else(|| {
                        PackageCommandError::from(
                            "settled dependency lost its resolved source graph".to_owned(),
                        )
                    })?
                    .rooted_at(&supplier.declaration, &selected.acquisition)?;
                inputs.push(CatalogInput {
                    preparation: Some(CatalogPreparation {
                        ordinal,
                        successor: successor.clone(),
                    }),
                    purpose: dependency.purpose,
                    ordinal: dependency.ordinal,
                    request: dependency.request.clone(),
                    graph: Arc::new(graph),
                });
            }
        }
        if !demanded.is_empty() {
            let issued =
                crate::declarations::dependencies::read::DependencyProjections::from_executed_requests(
                    result.requests(),
                )?;
            for demand in demanded {
                let prepared_request_index = search_sorted_by(&self.requests, |(key, _)| {
                    key.cmp(&(demand.purpose, demand.request_ordinal))
                })
                .map_err(|_| {
                    "workspace member demanded a dependency that was never prepared".to_owned()
                })?;
                let request = &self.requests[prepared_request_index].1;
                let provider = &settled[request.settled];
                if provider.declaration.identity() != demand.package {
                    return Err("workspace catalog demanded another dependency instance"
                        .to_owned()
                        .into());
                }
                let registration = issued
                    .requests(demand.purpose)
                    .get(demand.request_ordinal)
                    .ok_or("catalog provider has no issued request".to_owned())?;
                inputs.push(CatalogInput {
                    preparation: None,
                    purpose: demand.purpose,
                    ordinal: demand.request_ordinal,
                    request: registration.clone(),
                    graph: Arc::new(
                        provider
                            .graph
                            .as_ref()
                            .ok_or_else(|| {
                                PackageCommandError::from(
                                    "settled dependency lost its resolved source graph".to_owned(),
                                )
                            })?
                            .rooted_at(&provider.declaration, &request.acquisition)?,
                    ),
                });
            }
        }
        Ok(inputs)
    }

    fn observe(
        &mut self,
        settled: &[SettledSource],
    ) -> Result<WorkspaceMemberObservation, PackageCommandError> {
        let inputs = self.catalog_inputs(settled)?;
        let declaration = self.stage.observe_source_declaration()?;
        let result = self.stage.source_result()?;
        Ok(WorkspaceMemberObservation::new(
            &self.receiving,
            declaration,
            &result,
            inputs,
        )?)
    }
}

type BuildLogSink<'a> = &'a dyn Fn(&[u8]) -> std::io::Result<()>;

struct SourceHost<'session, 'policy> {
    // Invocation configuration and root grants.
    staged: bool, // True when running source-based without consulting a neighboring lockfile.
    keep_live_bundled_builds: bool, // Keep the live planning stage after retaining the bundled Build.
    check_log: Option<BuildLogSink<'session>>,
    root_programs: package_compilation::build_execution::BuildProgramInvocation,
    root_network: package_compilation::build_execution::BuildNetworkInvocation,
    diagnostic_sink: DiagnosticSinkGrant,
    stdlib_reuse: package_compilation::stdlib_bundle::StdlibReusePolicy,
    session: &'session mut PackageBuildSession,
    acquisitions: &'session mut BuildSourceAcquisitions<'policy>,
    profile: TargetProfile, // Host profile executing Build programs.
    timings: bool,
    target_profiles: Vec<TargetProfile>, // Canonical sorted, deduplicated deployment targets.

    // Per-walk mutable state.
    preparation: project_build::SourcePreparation,
    observed: stages::ObservedBuilds, // Workspace member Builds run during name discovery so selection can reuse them.
    active: Vec<AcquiredBuildSource>, // Current descent stack for cycle detection.
    settled: Vec<SettledSource>,      // Deduplicated settled dependency Builds in settlement order.
    settled_by_source: dependency_executions::SettledSourceIndex, // O(1) open-addressed index into `settled` keyed by source lineage + navigation.
    settled_by_identity: Vec<(semantic_vocabulary::PackageKeyIdentity, usize)>, // Sorted by identity for O(log N) requester lookup.
    project_core: package_compilation::source_assembly::ProjectCore,
    ready_builds: stages::ReadyBuildQueue,
    bundled_timings: CompileTimings,
    toolchain_identity_slot: Option<(String, std::path::PathBuf)>, // Cached once per host so all store keys share one toolchain identity.
    active_bundled_children: bundled_store::BundledChildStack, // Tracks transitive bundled children for the currently executing Build frame.
    deferred: dependency_executions::DeferredSettlements,
    in_defer_scope: bool,
}

impl SourceHost<'_, '_> {
    fn execute(
        &mut self,
        entry: &Path,
        acquired: &AcquiredBuildSource,
        snapshot: Option<BuildSnapshotRequest>,
        dependency: Option<(
            DependencyPurpose,
            &project_build::build_execution::DependencyBacking,
        )>,
        libraries: &[BuildLibraryRequest],
    ) -> Result<ExecutedBuild, PackageCommandError> {
        self.acquisitions
            .admit_build_descent(&self.active, acquired)?;
        self.acquisitions.admit_locked_activation(acquired)?;
        self.active.push(acquired.clone());
        let result = self.execute_stages(entry, acquired, snapshot, dependency, libraries);
        self.active.pop();
        result
    }

    fn resolve(
        &mut self,
        entry: &Path,
        acquired: AcquiredBuildSource,
        snapshot: Option<BuildSnapshotRequest>,
    ) -> Result<ResolvedProject, PackageCommandError> {
        let root = self.execute(entry, &acquired, snapshot, None, &[])?;
        self.join(root.receiving, root.stage, true)
    }

    fn join(
        &mut self,
        acquired: AcquiredBuildSource,
        root: ReturnedPlanningStage,
        allow_pre_execute: bool,
    ) -> Result<ResolvedProject, PackageCommandError> {
        self.acquisitions
            .admit_build_descent(&self.active, &acquired)?;
        self.active.push(acquired.clone());
        let owns_defer_scope = allow_pre_execute
            && !self.in_defer_scope
            && !self.acquisitions.is_locked()
            && self.acquisitions.local_members.is_none()
            && !self.active_bundled_children.has_active_frame()
            && self.deferred.is_empty();
        if owns_defer_scope {
            self.in_defer_scope = true;
        }
        let result = self.join_sources(acquired, root, allow_pre_execute, owns_defer_scope);
        if owns_defer_scope {
            self.in_defer_scope = false;
            self.deferred.clear();
            self.ready_builds.clear();
        }
        self.active.pop();
        result
    }

    fn finalize_deferred(
        &mut self,
        graph: &ResolvedBuildSources,
    ) -> Result<(), PackageCommandError> {
        if self.deferred.is_empty() {
            return Ok(());
        }
        // Source requests determine the graph serially. Once identities are final,
        // independent returned Builds can settle together, with ordered commits.
        let jobs = self
            .deferred
            .take_all()
            .into_iter()
            .filter(|entry| entry.promoted.is_none())
            .map(|mut entry| {
                let inputs = graph.compilation_inputs_with_memo(
                    entry.declaration.identity(),
                    &mut self.session.nested_captures,
                );
                (entry.stage.take(), inputs, entry)
            })
            .collect();
        for result in project_build::map_dependency_wave(
            jobs,
            |(stage, inputs, entry)| -> Result<_, PackageCommandError> {
                let stage = stage.ok_or_else(|| {
                    "deferred dependency Build lost its execution stage".to_owned()
                })?;
                Ok((entry, stage.settle_dependency(inputs?)?))
            },
        ) {
            let (entry, settled) = result?;
            self.session
                .record_source_completion(settled.evaluated().source_completion_accounting.clone());
            self.remember_settled(SettledSource {
                source: entry.source,
                declaration: entry.declaration,
                registrations: entry.registrations,
                build: settled,
                graph: None,
                stored_handoffs: Arc::from([]),
                bundled_store_key: None,
                transitive_bundled_children: Arc::from([]),
            })?;
        }
        Ok(())
    }

    fn join_sources(
        &mut self,
        acquired: AcquiredBuildSource,
        mut root: ReturnedPlanningStage,
        allow_pre_execute: bool,
        owns_defer_scope: bool,
    ) -> Result<ResolvedProject, PackageCommandError> {
        let declaration = acquired.declare_build(root.returned())?;
        static EMPTY_BACKING: std::sync::OnceLock<
            project_build::build_execution::DependencyBacking,
        > = std::sync::OnceLock::new();
        let empty_backing = EMPTY_BACKING.get_or_init(Default::default);
        if allow_pre_execute
            && (owns_defer_scope || self.active_bundled_children.has_active_frame())
        {
            self.prepare_local_wave(&acquired, &declaration, &root);
        }
        let root_identity = declaration.identity();
        let mut settled_source_indexes = Vec::<usize>::new();
        #[derive(Clone, Copy)]
        enum RequesterRef {
            Root,
            Settled(usize),
            Deferred(usize),
        }
        let mut last_requester: Option<(semantic_vocabulary::PackageKeyIdentity, RequesterRef)> =
            None;
        let mut next = declaration.clone().resolve()?;
        loop {
            let pending = match next {
                ExecutedSourceResolution::Complete(graph) => {
                    if owns_defer_scope {
                        self.in_defer_scope = false;
                        self.finalize_deferred(&graph)?;
                    }
                    for settled_source_index in settled_source_indexes {
                        let settled = &self.settled[settled_source_index];
                        if let Some(settled_graph) = &settled.graph
                            && graph
                                .agrees_with_settled_graph(settled.declaration.key(), settled_graph)
                        {
                            continue;
                        }
                        let current = graph.compilation_inputs_with_memo(
                            settled.declaration.identity(),
                            &mut self.session.nested_captures,
                        )?;
                        if current.source_inputs() != settled.build.inputs().source_inputs() {
                            return Err("settled helper Build differs from the final source graph"
                                .to_owned()
                                .into());
                        }
                    }
                    let inputs = graph.join_source_result_with_memo(
                        root_identity,
                        &mut root.source_result()?,
                        &mut self.session.nested_captures,
                    )?;
                    return Ok(ResolvedProject {
                        sources: graph,
                        root,
                        inputs,
                    });
                }
                ExecutedSourceResolution::Request(pending) => pending,
            };
            let pending_requester = pending.requester();
            let requester_ref = if declaration.identity() == pending_requester {
                RequesterRef::Root
            } else if let Some((prior_requester, prior_ref)) = last_requester
                && prior_requester == pending_requester
            {
                prior_ref
            } else if let Ok(slot) = search_sorted_by(&self.settled_by_identity, |(id, _)| {
                id.cmp(&pending_requester)
            }) {
                let found = RequesterRef::Settled(self.settled_by_identity[slot].1);
                last_requester = Some((pending_requester, found));
                found
            } else if let Some(deferred_index) = self.deferred.find_by_identity(pending_requester) {
                let found =
                    if let Some(settled_index) = self.deferred.entries[deferred_index].promoted {
                        RequesterRef::Settled(settled_index)
                    } else {
                        RequesterRef::Deferred(deferred_index)
                    };
                last_requester = Some((pending_requester, found));
                found
            } else {
                return Err("source resolution lost the requesting Build declaration"
                    .to_owned()
                    .into());
            };
            let requester_settled_index = match requester_ref {
                RequesterRef::Root | RequesterRef::Deferred(_) => None,
                RequesterRef::Settled(index) => Some(index),
            };
            // Fast path: when an unlocked requester is already settled with its
            // verified source graph, drain all consecutive matching edges in one
            // tight loop without re-searching `settled_by_identity`, cloning
            // `DependencyBacking`, allocating `alias`, or re-scanning edges.
            let mut pending_slot = Some(pending);
            if !self.acquisitions.is_locked()
                && !self.active_bundled_children.has_active_frame()
                && let Some(requester_index) = requester_settled_index
                && let Some(settled_graph) = &self.settled[requester_index].graph
                && let Some(requester_node) = settled_graph
                    .closure
                    .graph()
                    .package(self.settled[requester_index].declaration.key())
            {
                let requester_declaration = &self.settled[requester_index].declaration;
                let edges = requester_node.dependencies();
                let mut edge_cursor = 0usize;
                let mut advanced_next = None;
                while let Some(current_pending) = pending_slot.take() {
                    let edge_purpose = current_pending.purpose();
                    let edge_index = current_pending.dependency_index();
                    let edge_backing = current_pending
                        .backing(requester_declaration)
                        .unwrap_or(empty_backing);
                    let matched_edge = if edge_backing.frozen.is_none() {
                        edges
                            .get(edge_cursor)
                            .filter(|edge| {
                                edge.purpose() == edge_purpose
                                    && edge.dependency_index() == edge_index
                            })
                            .inspect(|_| {
                                edge_cursor += 1;
                            })
                            .or_else(|| {
                                edges
                                    .iter()
                                    .position(|edge| {
                                        edge.purpose() == edge_purpose
                                            && edge.dependency_index() == edge_index
                                    })
                                    .map(|position| {
                                        edge_cursor = position + 1;
                                        &edges[position]
                                    })
                            })
                    } else {
                        None
                    };
                    let Some(edge) = matched_edge else {
                        pending_slot = Some(current_pending);
                        break;
                    };
                    let Some(target_custody) = settled_graph.closure.custody(edge.target()) else {
                        pending_slot = Some(current_pending);
                        break;
                    };
                    let Ok(target_slot) = search_sorted_by(&self.settled_by_identity, |(id, _)| {
                        id.cmp(&target_custody.key().identity())
                    }) else {
                        pending_slot = Some(current_pending);
                        break;
                    };
                    let target_index = self.settled_by_identity[target_slot].1;
                    let target_settled = &self.settled[target_index];
                    if target_settled.declaration.key() != target_custody.key() {
                        pending_slot = Some(current_pending);
                        break;
                    }
                    let Some(registration) = target_settled
                        .registrations
                        .iter()
                        .find(|registration| registration.matches(edge_backing))
                    else {
                        pending_slot = Some(current_pending);
                        break;
                    };
                    if require_programs(&registration.required_programs, &edge_backing.programs)
                        .is_err()
                    {
                        pending_slot = Some(current_pending);
                        break;
                    }
                    self.acquisitions
                        .admit_build_descent(&self.active, &target_settled.source)?;
                    let (reused, completed_next) =
                        current_pending.complete_settled(target_custody.clone())?;
                    if !reused {
                        settled_source_indexes.push(target_index);
                    }
                    match completed_next {
                        ExecutedSourceResolution::Request(next_pending) => {
                            if next_pending.requester() == pending_requester {
                                pending_slot = Some(next_pending);
                            } else {
                                advanced_next =
                                    Some(ExecutedSourceResolution::Request(next_pending));
                                break;
                            }
                        }
                        ExecutedSourceResolution::Complete(graph) => {
                            advanced_next = Some(ExecutedSourceResolution::Complete(graph));
                            break;
                        }
                    }
                }
                if let Some(other) = advanced_next {
                    next = other;
                    continue;
                }
            }
            let pending =
                pending_slot.expect("pending source resolution retained on fast-path miss");
            let requester = match requester_ref {
                RequesterRef::Root => &declaration,
                RequesterRef::Settled(index) => &self.settled[index].declaration,
                RequesterRef::Deferred(index) => &self.deferred.entries[index].declaration,
            };
            let purpose = pending.purpose();
            let alias = pending.explicit_alias().map(str::to_owned);
            let backing = pending.backing(requester).unwrap_or(empty_backing).clone();
            let frozen = backing
                .frozen
                .as_ref()
                .map(|binding| {
                    self.frozen_library(binding.library())
                        .map(|index| self.settled[index].source.clone())
                })
                .transpose()?;
            let mut acquisition = self.acquisitions.acquire_or_reuse(pending, frozen)?;
            next = loop {
                match acquisition {
                    BuildSourceAcquisition::Reused(source, next) => {
                        self.settle_dependency_command_for_join(
                            &source,
                            purpose,
                            &backing,
                            alias.as_deref(),
                        )?;
                        break next;
                    }
                    BuildSourceAcquisition::Workspace { pending, workspace } => {
                        // Promotion joins each pending Build and can reach another
                        // workspace while its execution stage is in use. Only the
                        // join leaving the defer scope owns the promotion pass.
                        if self.in_defer_scope {
                            self.in_defer_scope = false;
                            self.promote_all_deferred_live()?;
                        }
                        let selected = self.select_workspace(workspace)?;
                        acquisition = pending.select(selected)?;
                    }
                    BuildSourceAcquisition::Execute(dependency) => {
                        let acquired = dependency.acquired_source();
                        let settled_ref = self.settle_dependency_command_for_join(
                            acquired,
                            purpose,
                            &backing,
                            alias.as_deref(),
                        )?;
                        let target_declaration = match settled_ref {
                            dependency_executions::SettledRef::Settled(index) => {
                                settled_source_indexes.push(index);
                                &self.settled[index].declaration
                            }
                            dependency_executions::SettledRef::Deferred(index) => {
                                &self.deferred.entries[index].declaration
                            }
                        };
                        let (_, next) = dependency.complete_declared(target_declaration)?;
                        break next;
                    }
                }
            };
        }
    }

    fn member_or_execute(
        &mut self,
        acquired: &AcquiredBuildSource,
        purpose: DependencyPurpose,
        backing: &project_build::build_execution::DependencyBacking,
        alias: Option<&str>,
    ) -> Result<ExecutedBuild, PackageCommandError> {
        if backing.programs.is_empty()
            && backing.directories.is_empty()
            && backing.delegated_filesystem.is_none()
            && backing.network.is_none()
            && let Some((source, mut stage)) = self.observed.take_by_source(acquired)
        {
            acquired.verify_reused_capture(&source)?;
            stage.receiving.adopt_selection(acquired)?;
            return Ok(stage);
        }
        self.execute(
            &acquired.entry_path(),
            acquired,
            None,
            Some((purpose, backing)),
            &[],
        )
        .map_err(|error| error.in_dependency_registration(&acquired.registration_name(alias)))
    }

    fn select_workspace(
        &mut self,
        workspace: AcquiredWorkspaceBuild,
    ) -> Result<AcquiredBuildSource, PackageCommandError> {
        let root = self.execute(
            &workspace.entry_path(),
            workspace.acquired_source(),
            None,
            Some((DependencyPurpose::Build, &Default::default())),
            &[],
        )?;
        for index in 0..self.settled.len() {
            self.ensure_live_settled_with_graph(index)?;
        }
        let mut root = root;
        let inputs = root.catalog_inputs(&self.settled)?;
        let declaration = root.stage.settle_workspace_declaration()?;
        let members = self
            .acquisitions
            .workspace_members(workspace, declaration, inputs)?;
        let mut observations = Vec::with_capacity(members.sources().size_hint().0);
        for source in members.sources() {
            let mut member = self.member_or_execute(
                source,
                DependencyPurpose::Build,
                &Default::default(),
                None,
            )?;
            observations.push(member.observe(&self.settled)?);
            self.observed.push(source.clone(), member);
        }
        Ok(self
            .acquisitions
            .complete_workspace(members, observations)?)
    }
}

type Deployment = Result<Rc<project_build::PlannedProduct>, Vec<Diagnostic>>;

/// Planned Product per target and any pending Build rechecks (shared when
/// targets share a Product).
pub struct ProjectProducts(
    Vec<(TargetProfile, Deployment)>,
    Vec<(TargetProfile, Rc<RefCell<OwedRechecks>>)>,
    CompileTimings,
);

/// Pending Build rechecks for one deployment, cached after first resolution.
enum OwedRechecks {
    Running(services::DependencyRechecks),
    Settled(Result<(), Vec<Diagnostic>>),
}

impl ProjectProducts {
    fn shared(
        profiles: &[TargetProfile],
        planned: project_build::PlannedProduct,
        rechecks: services::DependencyRechecks,
        open_timings: CompileTimings,
    ) -> Self {
        let planned = Rc::new(planned);
        let owed = Rc::new(RefCell::new(OwedRechecks::Running(rechecks)));
        Self(
            profiles
                .iter()
                .map(|&target| (target, Ok(Rc::clone(&planned))))
                .collect(),
            profiles
                .iter()
                .map(|&target| (target, Rc::clone(&owed)))
                .collect(),
            open_timings,
        )
    }

    /// Opens one Product shared across targets. With `alongside`, the root Build
    /// recheck may still be running on return (see [`open_check_subjects`]).
    fn open_shared(
        profiles: &[TargetProfile],
        root: ReturnedPlanningStage,
        inputs: Option<&PackageCompilationInputs>,
        alongside: bool,
        open_timings: CompileTimings,
    ) -> Result<Self, project_build::build_evaluation_result::CompileFailure> {
        if !(alongside && project_build::rechecks_outlive_caller()) {
            return Ok(Self::shared(
                profiles,
                root.open_product(inputs)?,
                Default::default(),
                open_timings,
            ));
        }
        let (planned, own) = root.open_pending(inputs)?.release_for_check();
        Ok(Self::shared(
            profiles,
            planned,
            services::DependencyRechecks::own(own),
            open_timings,
        ))
    }

    pub fn open_timings(&self) -> &CompileTimings {
        &self.2
    }

    /// Waits for `target`'s pending Build rechecks (its own and its dependencies').
    /// Returns Build timings once on the first call; recheck errors take precedence
    /// over Product errors, so call this before reporting Product results.
    pub fn settle_rechecks(
        &self,
        target: TargetProfile,
    ) -> Result<CompileTimings, Vec<Diagnostic>> {
        let Some((_, owed)) = self.1.iter().find(|(profile, _)| *profile == target) else {
            return Ok(CompileTimings::default());
        };
        let mut owed = owed.borrow_mut();
        let settled = match std::mem::replace(&mut *owed, OwedRechecks::Settled(Ok(()))) {
            OwedRechecks::Running(rechecks) => rechecks
                .settle()
                .map_err(|failure| failure.into_diagnostics()),
            OwedRechecks::Settled(result) => result.map(|()| CompileTimings::default()),
        };
        *owed = OwedRechecks::Settled(settled.as_ref().map(|_| ()).map_err(Clone::clone));
        settled
    }

    /// Consume a single-target opening so its syntax can move into the last
    /// compilation. A shared multi-target opening must keep borrowing instead.
    pub fn into_single(
        mut self,
    ) -> Result<(project_build::PlannedProduct, CompileTimings), Vec<Diagnostic>> {
        let invalid = || {
            vec![
                Diagnostic::error("expected a single owned project deployment").with_refusal_kind(
                    diagnostics::PackageRefusalKind::ProjectConfigurationInvalid,
                ),
            ]
        };
        if self.0.len() != 1 {
            return Err(invalid());
        }
        let (target, result) = self.0.pop().ok_or_else(invalid)?;
        self.settle_rechecks(target)?;
        let product = Rc::try_unwrap(result?).map_err(|_| invalid())?;
        Ok((product, self.2))
    }

    /// Release retained parsed-unit catalogues on every opened target once
    /// target preparation has finished assembling Product stages.
    pub fn release_catalogues(&self) {
        for (_, deployment) in &self.0 {
            if let Ok(planned) = deployment {
                planned.release_catalogue();
            }
        }
    }

    /// Take sole ownership of `SourceSyntax` from each uniquely-owned opened
    /// `PlannedProduct` so single-use product stages materialize deferred parse
    /// pages in place and drop them right after Psi lowering instead of keeping
    /// a duplicate copy pinned through Psi and Native compilation.
    pub fn take_unique_source_syntax(&mut self) -> Vec<(usize, project_build::SourceSyntax)> {
        let mut taken = Vec::new();
        for (_, deployment) in &mut self.0 {
            if let Ok(planned_rc) = deployment
                && let Some(planned) = Rc::get_mut(planned_rc)
            {
                let key = (planned as *const project_build::PlannedProduct) as usize;
                taken.push((key, planned.take_source_syntax()));
            }
        }
        taken
    }

    /// Release Build-only handles (and dependency `suppliers` when
    /// `drop_suppliers` is true for `--emit-psi`) on every uniquely-owned
    /// `PlannedProduct` after import advisories have been collected.
    pub fn release_unique_build_state(&mut self, drop_suppliers: bool) {
        for (_, deployment) in &mut self.0 {
            if let Ok(planned_rc) = deployment
                && let Some(planned) = Rc::get_mut(planned_rc)
            {
                planned.release_unique_build_state(drop_suppliers);
            }
        }
    }

    /// Tear down opened target plans and their syntax/preparation tables in parallel.
    pub fn parallel_drop(self) {
        let Self(deployments, rechecks, timings) = self;
        drop(rechecks);
        drop(timings);
        for (_, deployment) in deployments {
            if let Ok(rc) = deployment
                && let Ok(planned) = Rc::try_unwrap(rc)
            {
                planned.parallel_drop();
            }
        }
    }

    pub fn select(
        &self,
        target: TargetProfile,
    ) -> Result<&project_build::PlannedProduct, Vec<Diagnostic>> {
        self.0
            .iter()
            .find(|(profile, _)| *profile == target)
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(format!(
                        "project did not prepare target {}",
                        target.target_name()
                    ))
                    .with_refusal_kind(
                        diagnostics::PackageRefusalKind::ProjectConfigurationInvalid,
                    ),
                ]
            })?
            .1
            .as_deref()
            .map_err(Clone::clone)
    }
}

fn planning_timings(enabled: bool) -> CompileTimings {
    if enabled {
        CompileTimings::enabled()
    } else {
        CompileTimings::default()
    }
}

/// Initial library supplied by the root invoker and resolved before entering Build.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuildLibraryRequest {
    /// Reach limit supplied directly by the invoker.
    pub max_reach: semantic_vocabulary::dependency_reach::DependencyReach,
    pub alias: package_compilation::build_declarations::ProjectName,
    pub source: package_compilation::build_declarations::BuildDependencySource,
}

pub enum ProjectInput<'a> {
    /// Entry file on the v4 compilation route.
    File(&'a Path),
    /// Source-based Build ignoring any neighboring lockfile.
    Staged(&'a Path),
    /// Source-based Build with explicit initial packages.
    WithBuildLibraries {
        file: &'a Path,
        libraries: &'a [BuildLibraryRequest],
    },
}

impl ProjectInput<'_> {
    fn path(&self) -> &Path {
        match self {
            Self::File(path) | Self::Staged(path) | Self::WithBuildLibraries { file: path, .. } => {
                path
            }
        }
    }
}

/// Prepares one target on the source Build route without reading a neighboring `omega.lock`.
pub fn open_product(
    root: &Path,
    profile: TargetProfile,
    offline: bool,
    build_directory: &Path,
    snapshot: Option<BuildSnapshotRequest>,
) -> Deployment {
    open_product_with_stdlib_reuse(
        root,
        profile,
        offline,
        build_directory,
        snapshot,
        package_compilation::stdlib_bundle::StdlibReusePolicy::Enabled,
    )
}

/// Prepares one target on the source Build route with an explicit shipped stdlib
/// `.psi` reuse policy (used by stdlib emission to bypass shipped `.psi`).
pub fn open_product_with_stdlib_reuse(
    root: &Path,
    profile: TargetProfile,
    offline: bool,
    build_directory: &Path,
    snapshot: Option<BuildSnapshotRequest>,
    stdlib_reuse: package_compilation::stdlib_bundle::StdlibReusePolicy,
) -> Deployment {
    open_products(
        ProjectInput::Staged(root),
        &[profile],
        offline,
        false,
        build_directory,
        RootBuildInputs {
            snapshot,
            stdlib_reuse,
            ..Default::default()
        },
    )?
    .0
    .into_iter()
    .next()
    .expect("one deployment was requested")
    .1
}

/// Controls the diagnostic output sink passed to Build sandboxes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum DiagnosticSinkGrant {
    /// Use the session's default bounded diagnostic sink.
    #[default]
    Default,
    /// Supply a bounded diagnostic sink with this byte limit.
    Bounded(u64),
    /// Withhold the sink so any Build requesting StandardOutput fails before entry.
    Withheld,
}

/// Inputs for the root Build (snapshot, programs, network grant, diagnostic sink, stdlib reuse policy).
/// Child dependencies declare their own resource grants.
#[derive(Default)]
pub struct RootBuildInputs {
    pub snapshot: Option<BuildSnapshotRequest>,
    pub programs: package_compilation::build_execution::BuildProgramInvocation,
    pub network: package_compilation::build_execution::BuildNetworkInvocation,
    pub diagnostic_sink: DiagnosticSinkGrant,
    pub stdlib_reuse: package_compilation::stdlib_bundle::StdlibReusePolicy,
}

/// Runs the root Build once for all requested targets and waits for all
/// dependency rechecks before returning.
pub fn open_products(
    input: ProjectInput<'_>,
    profiles: &[TargetProfile],
    offline: bool,
    timings: bool,
    build_directory: &Path,
    root_inputs: RootBuildInputs,
) -> Result<ProjectProducts, Vec<diagnostics::Diagnostic>> {
    open_products_with(
        input,
        profiles,
        offline,
        timings,
        build_directory,
        root_inputs,
        OpenPurpose::Product,
    )?
    .into_product()
}

/// Workspace catalogs are allowed only for check invocations.
enum OpenPurpose<'a> {
    Product,
    Check(BuildLogSink<'a>),
    Graph(BuildLogSink<'a>),
    Member(
        &'a AcquiredBuildSource,
        &'a Arc<crate::resolution::source::LocalWorkspaceMembers>,
        BuildLogSink<'a>,
    ),
}

enum OpenedRoot {
    Product(
        ProjectProducts,
        Option<package_compilation::build_declarations::ProjectName>,
    ),
    Graph(ProjectGraph),
    Catalog(project_build::build_execution::SourceBuildDeclaration),
}

impl OpenedRoot {
    fn into_product(self) -> Result<ProjectProducts, Vec<Diagnostic>> {
        match self {
            Self::Product(products, _) => Ok(products),
            Self::Graph(_) => Err(vec![
                Diagnostic::error("a package graph has no compiled Product").with_refusal_kind(
                    diagnostics::PackageRefusalKind::ProjectConfigurationInvalid,
                ),
            ]),
            Self::Catalog(_) => Err(vec![
                Diagnostic::error("a workspace catalog has no Product").with_refusal_kind(
                    diagnostics::PackageRefusalKind::ProjectConfigurationInvalid,
                ),
            ]),
        }
    }
}

const OPEN_PREPARE: StageMeta = StageMeta::new("prepare", "ProjectInput", "LocalPreparation");
const OPEN_ACQUIRE_ROOT: StageMeta =
    StageMeta::new("acquire root", "LocalPreparation", "CapturedRoot");
const OPEN_EXECUTE_BUILD: StageMeta = StageMeta::new("execute Build", "CapturedRoot", "BuildStage");
const OPEN_RESOLVE_SOURCES: StageMeta =
    StageMeta::new("resolve sources", "BuildStage", "ProjectSources");
const OPEN_RESOLVE_JOIN: StageMeta = StageMeta::new(
    "resolve sources / join dependency Builds",
    "BuildStage",
    "ResolvedProject",
);
const OPEN_RESOLVE_LOCKFILE: StageMeta = StageMeta::new(
    "resolve sources / lockfile resolution",
    "ResolvedProject",
    "ResolvedProject",
);
const OPEN_RESOLVE_POLICY: StageMeta = StageMeta::new(
    "resolve sources / deployment policy",
    "ResolvedProject",
    "ProjectSources",
);
const OPEN_DEPENDENCY_HANDOFF: StageMeta =
    StageMeta::new("dependency handoff", "ProjectSources", "PlannedProducts");
const OPEN_DISPOSE_SESSION: StageMeta =
    StageMeta::new("dispose session", "PlannedProducts", "ProjectProducts");

fn open_products_with(
    input: ProjectInput<'_>,
    profiles: &[TargetProfile],
    offline: bool,
    timings: bool,
    build_directory: &Path,
    root_inputs: RootBuildInputs,
    purpose: OpenPurpose<'_>,
) -> Result<OpenedRoot, Vec<diagnostics::Diagnostic>> {
    build_consent::source_acquisition::capture::reads::with_source_reads_or_current(|| {
        build_consent::source_acquisition::capture::with_workspace_tree_or_current(|| {
            let mut session = PackageBuildSession::create(&build_directory.join("package-manager"))
                .map_err(|failure| open_error(failure.into()))?;
            let result = open_products_with_scoped(
                input,
                profiles,
                offline,
                timings,
                &mut session,
                root_inputs,
                purpose,
            );
            // Always close, preserving a primary planning error over a cleanup failure.
            let dispose_start = timings.then(std::time::Instant::now);
            let cleanup = session.close();
            let mut opened = result?;
            cleanup.map_err(|failure| open_error(failure.into()))?;
            if let (Some(started), OpenedRoot::Product(products, _)) = (dispose_start, &mut opened)
            {
                products
                    .2
                    .add_completed(OPEN_DISPOSE_SESSION, started.elapsed().as_micros());
            }
            build_consent::source_acquisition::capture::verify_current_workspace_tree().map_err(
                |error| {
                    vec![Diagnostic::error(error.to_string()).with_refusal_kind(
                        diagnostics::PackageRefusalKind::ProjectConfigurationInvalid,
                    )]
                },
            )?;
            Ok(opened)
        })
    })
}

fn open_error(error: PackageCommandError) -> Vec<Diagnostic> {
    error
        .compilation_failure()
        .cloned()
        .map(|failure| failure.into_diagnostics())
        .unwrap_or_else(|| {
            vec![
                diagnostics::Diagnostic::error(error.to_string()).with_refusal_kind(
                    diagnostics::PackageRefusalKind::ProjectConfigurationInvalid,
                ),
            ]
        })
}

fn open_products_with_scoped(
    input: ProjectInput<'_>,
    profiles: &[TargetProfile],
    offline: bool,
    timings: bool,
    session: &mut PackageBuildSession,
    root_inputs: RootBuildInputs,
    purpose: OpenPurpose<'_>,
) -> Result<OpenedRoot, Vec<diagnostics::Diagnostic>> {
    let snapshot = root_inputs.snapshot;
    let alongside = !matches!(purpose, OpenPurpose::Product);
    let graph_only = matches!(purpose, OpenPurpose::Graph(..));
    use crate::operations::begin_local_project_preparation;
    use package_compilation::build_execution::BuildSnapshotCapture;
    let mut open_timings = planning_timings(timings);
    let profile = TargetProfile::host_if_supported().ok_or_else(|| {
        vec![
            diagnostics::Diagnostic::error("project Build execution needs a supported host")
                .with_refusal_kind(diagnostics::PackageRefusalKind::ProjectConfigurationInvalid),
        ]
    })?;
    let root = input.path();
    let staged = !matches!(input, ProjectInput::File(_));
    let preparation = open_timings
        .record_result(OPEN_PREPARE, || {
            if let OpenPurpose::Member(source, ..) = purpose {
                crate::operations::LocalProjectPreparation::for_unlocked_member(
                    source, profiles, offline,
                )
            } else if staged {
                crate::operations::LocalProjectPreparation::for_staged_entry(
                    root, profiles, offline,
                )
            } else {
                begin_local_project_preparation(root, profiles, offline)
            }
        })
        .map_err(|failure| open_error(failure.into()))?;
    let result = (|| -> Result<_, PackageCommandError> {
        let rejected: Vec<_> = preparation
            .requested_target_errors()
            .map(|(target, reason)| {
                (
                    target,
                    Err(vec![
                        Diagnostic::error(reason.to_string()).with_refusal_kind(
                            diagnostics::PackageRefusalKind::ProjectConfigurationInvalid,
                        ),
                    ]),
                )
            })
            .collect();
        if rejected.len() == profiles.len() {
            return Ok(OpenedRoot::Product(
                ProjectProducts(rejected, Vec::new(), open_timings.clone()),
                None,
            ));
        }
        let step = timings.then(std::time::Instant::now);
        let selected = match snapshot.as_ref().map(|snapshot| snapshot.capture()) {
            Some(BuildSnapshotCapture::Scoped(selected)) => Some(selected),
            _ => None,
        };
        let acquired = match (&purpose, selected) {
            (OpenPurpose::Member(source, ..), _) => (*source).clone(),
            (_, Some(selection)) => preparation.acquire_selected_root(selection)?,
            (_, None) => preparation.acquire_root()?,
        };
        let mut acquisitions = preparation.source_acquisitions()?;
        if let OpenPurpose::Member(_, members, _) = purpose {
            acquisitions.local_members = Some(Arc::clone(members));
        }
        let acquired = acquisitions.retain_root(acquired)?;
        if let Some(started) = step {
            open_timings.add_completed(OPEN_ACQUIRE_ROOT, started.elapsed().as_micros());
        }
        let mut canonical_targets = profiles.to_vec();
        if canonical_targets.len() > 1 {
            canonical_targets.sort_unstable_by_key(|target| target.target_name());
            canonical_targets.dedup();
        }
        let mut host = SourceHost {
            staged,
            keep_live_bundled_builds: true,
            check_log: match purpose {
                OpenPurpose::Product => None,
                OpenPurpose::Check(log)
                | OpenPurpose::Graph(log)
                | OpenPurpose::Member(_, _, log) => Some(log),
            },
            root_programs: root_inputs.programs,
            root_network: root_inputs.network,
            diagnostic_sink: root_inputs.diagnostic_sink,
            stdlib_reuse: root_inputs.stdlib_reuse,
            session,
            acquisitions: &mut acquisitions,
            profile,
            timings,
            preparation: Default::default(),
            observed: Default::default(),
            active: Vec::new(),
            settled: Vec::new(),
            settled_by_source: Default::default(),
            settled_by_identity: Vec::new(),
            target_profiles: canonical_targets,
            toolchain_identity_slot: None,
            bundled_timings: CompileTimings::default(),
            ready_builds: Default::default(),
            project_core: Default::default(),
            active_bundled_children: Default::default(),
            deferred: Default::default(),
            in_defer_scope: false,
        };
        let entry = if matches!(purpose, OpenPurpose::Check(..) | OpenPurpose::Graph(..))
            && root.file_name().is_some_and(|name| name == "main.omg")
        {
            acquired.entry_path()
        } else {
            preparation.entry_path()
        };
        let libraries = if let ProjectInput::WithBuildLibraries { libraries, .. } = input {
            libraries
        } else {
            &[]
        };
        let executed = open_timings.record_result(OPEN_EXECUTE_BUILD, || {
            host.execute(&entry, &acquired, snapshot, None, libraries)
        })?;
        let acquired = executed.receiving;
        let returned = executed.stage;
        let name = match returned.returned().declaration() {
            Some(package_compilation::build_declarations::BuildDeclaration::Workspace(_)) => {
                match purpose {
                    OpenPurpose::Check(..) | OpenPurpose::Graph(..) => {
                        preparation.require_unlocked_anonymous()?;
                        return Ok(OpenedRoot::Catalog(
                            returned.settle_workspace_declaration()?,
                        ));
                    }
                    OpenPurpose::Member(..) => {
                        return Err("a workspace member cannot itself be a catalog"
                            .to_owned()
                            .into());
                    }
                    OpenPurpose::Product => {
                        return Err(
                            "a workspace declaration does not name a Product source owner"
                                .to_owned()
                                .into(),
                        );
                    }
                }
            }
            Some(package_compilation::build_declarations::BuildDeclaration::Package(package)) => {
                Some(package.name.clone())
            }
            Some(package_compilation::build_declarations::BuildDeclaration::Application(
                application,
            )) => Some(application.name.clone()),
            Some(package_compilation::build_declarations::BuildDeclaration::SharedLibrary(
                library,
            )) => Some(library.name.clone()),
            None if matches!(purpose, OpenPurpose::Member(..)) => {
                return Err(
                    "a workspace member must declare a package or application name"
                        .to_owned()
                        .into(),
                );
            }
            None => None,
        };
        if returned.returned().declaration().is_none() {
            preparation.require_unlocked_anonymous()?;
            return Ok(OpenedRoot::Product(
                ProjectProducts::open_shared(
                    profiles,
                    returned,
                    None,
                    alongside,
                    open_timings.clone(),
                )?,
                name,
            ));
        }
        let step = timings.then(std::time::Instant::now);
        let resolved = open_timings
            .record_result(OPEN_RESOLVE_JOIN, || host.join(acquired, returned, true))?;
        open_timings.extend(&host.bundled_timings);
        host.ensure_live_before_lock(&resolved.root, profiles, preparation.has_accepted_lock())?;
        let mut settled = host.settled;
        let settled_by_identity = host.settled_by_identity;
        let project = open_timings.record_result(OPEN_RESOLVE_LOCKFILE, || {
            preparation.complete_source_resolution(resolved.sources)
        })?;
        // Source acquisition follows the lockfile pins. Checking starts from
        // captured source without installing recorded trust approvals; runtime
        // consent is separate.
        let policy_step = timings.then(std::time::Instant::now);
        let mut accepted_deployment = project.deployment_validator();
        let mut decisions = Vec::with_capacity(profiles.len());
        let mut policies = Vec::new();
        for target in project.policy_targets() {
            let decision = accepted_deployment(target)
                .and_then(|accepted| {
                    if let Some(deployment) = accepted {
                        policies.push(Ok(deployment.root_permissions()?));
                    }
                    Ok(accepted)
                })
                .map_err(|reason| {
                    vec![Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::PackageRefusalKind::ProjectConfigurationInvalid,
                    )]
                });
            if let Err(errors) = &decision {
                policies.push(Err((target, errors.clone())));
            }
            if profiles.contains(&target) {
                decisions.push((target, decision));
            }
        }
        let policies = Arc::from(policies);
        if let Some(started) = policy_step {
            open_timings.add_completed(OPEN_RESOLVE_POLICY, started.elapsed().as_micros());
        }
        if let Some(started) = step {
            open_timings.add_completed(OPEN_RESOLVE_SOURCES, started.elapsed().as_micros());
        }
        if !resolved.root.has_dependency_validation()
            && resolved
                .inputs
                .required_dependency_source_instances()
                .is_empty()
            && decisions
                .iter()
                .all(|(_, policy)| matches!(policy, Ok(None)))
        {
            return Ok(OpenedRoot::Product(
                ProjectProducts::open_shared(
                    profiles,
                    resolved.root,
                    Some(&resolved.inputs),
                    alongside,
                    open_timings.clone(),
                )?,
                name,
            ));
        }
        let step = timings.then(std::time::Instant::now);
        let root = resolved.root.settle_dependency(resolved.inputs)?;
        if graph_only {
            let graph_targets = decisions
                .into_iter()
                .map(|(target, decision)| {
                    let result = decision
                        .and_then(|accepted| {
                            let inputs = loop {
                                let sources = services::HandoffSources {
                                    profile,
                                    settled: &settled,
                                    settled_by_identity: &settled_by_identity,
                                    accepted,
                                    timings,
                                };
                                let mut dependencies = sources.deployment_products(&root, target);
                                let resolved_inputs = sources
                                    .validate_dependencies(&root, target, &mut dependencies)
                                    .and_then(|()| {
                                        sources.dependency_inputs(
                                            &root,
                                            DependencyPurpose::Product,
                                            target,
                                            &mut dependencies,
                                        )
                                    });
                                match resolved_inputs {
                                    Ok(inputs) => break inputs,
                                    Err(services::HandoffFailure::Compile(failure)) => {
                                        return Err(open_error(failure.into()));
                                    }
                                    Err(services::HandoffFailure::NeedsLiveBuild(index)) => {
                                        let child = &mut settled[index];
                                        let bundled_store_key =
                                            child.bundled_store_key.ok_or_else(|| {
                                                open_error(
                                                    "missing bundled Build context"
                                                        .to_owned()
                                                        .into(),
                                                )
                                            })?;
                                        let context = BundledBuildContext {
                                            source: child.source.clone(),
                                            bundled_store_key,
                                            profile,
                                            staged,
                                            diagnostic_sink: root_inputs.diagnostic_sink,
                                            stdlib_reuse: root_inputs.stdlib_reuse,
                                        };
                                        child.build = materialize_bundled_live_build(
                                            &context,
                                            &child.build,
                                            session,
                                        )
                                        .map_err(|failure| open_error(failure.into()))?;
                                    }
                                }
                            };
                            Ok(GraphProduct {
                                inputs,
                                dependency_validation: Arc::from(
                                    root.evaluated().dependency_validation.as_slice(),
                                ),
                            })
                        })
                        .map_err(Arc::from);
                    (target, result)
                })
                .collect();
            if let Some(started) = step {
                open_timings.add_completed(OPEN_DEPENDENCY_HANDOFF, started.elapsed().as_micros());
            }
            return Ok(OpenedRoot::Graph(ProjectGraph(graph_targets)));
        }
        let mut owed = Vec::with_capacity(decisions.len());
        let products = decisions
            .into_iter()
            .map(|(target, decision)| {
                let product = decision.and_then(|accepted| {
                    let (planned, rechecks, mut dependencies) = loop {
                        let sources = services::HandoffSources {
                            profile,
                            settled: &settled,
                            settled_by_identity: &settled_by_identity,
                            accepted,
                            timings,
                        };
                        // The same Build host can have different accepted bindings per section.
                        let mut dependencies = sources.deployment_products(&root, target);
                        let opened = sources
                            .validate_dependencies(&root, target, &mut dependencies)
                            .and_then(|()| {
                                sources.dependency_product(
                                    &root,
                                    DependencyPurpose::Product,
                                    target,
                                    &mut dependencies,
                                    project_build::DependencyCheck::DemandedClosure,
                                    alongside,
                                )
                            });
                        match opened {
                            Ok((planned, rechecks)) => break (planned, rechecks, dependencies),
                            Err(services::HandoffFailure::Compile(failure)) => {
                                return Err(open_error(failure.into()));
                            }
                            Err(services::HandoffFailure::NeedsLiveBuild(index)) => {
                                // A target slot alone cannot prove the joined inputs match.
                                // Reopen only the missing Build against its frozen graph, then
                                // retry with the same policy after all earlier rechecks settled.
                                let child = &mut settled[index];
                                let bundled_store_key =
                                    child.bundled_store_key.ok_or_else(|| {
                                        open_error(
                                            "missing bundled Build context".to_owned().into(),
                                        )
                                    })?;
                                let context = BundledBuildContext {
                                    source: child.source.clone(),
                                    bundled_store_key,
                                    profile,
                                    staged,
                                    diagnostic_sink: root_inputs.diagnostic_sink,
                                    stdlib_reuse: root_inputs.stdlib_reuse,
                                };
                                child.build =
                                    materialize_bundled_live_build(&context, &child.build, session)
                                        .map_err(|failure| open_error(failure.into()))?;
                            }
                        }
                    };
                    owed.push((
                        target,
                        Rc::new(RefCell::new(OwedRechecks::Running(rechecks))),
                    ));
                    let dependency_timings = dependencies.take_timings();
                    let handoff_timings = dependencies.take_handoff_timings();
                    let suppliers = dependencies.into_suppliers();
                    let planned = planned
                        .with_dependency_timings(dependency_timings)
                        .with_handoff_timings(handoff_timings)
                        .with_component_suppliers(suppliers);
                    Ok(Rc::new(if accepted.is_some() {
                        planned.with_runtime_consents(Arc::clone(&policies))
                    } else {
                        planned
                    }))
                });
                (target, product)
            })
            .collect::<Vec<(TargetProfile, Deployment)>>();
        // The Build frontend belongs to ProjectCore. Its remaining readers
        // (including outstanding rechecks) release their handles as they finish.
        // Only alongside checks can discard the source catalogue here.
        if alongside {
            for (_, product) in &products {
                if let Ok(planned) = product {
                    planned.release_catalogue();
                }
            }
        }
        if let Some(started) = step {
            open_timings.add_completed(OPEN_DEPENDENCY_HANDOFF, started.elapsed().as_micros());
        }
        Ok(OpenedRoot::Product(
            ProjectProducts(products, owed, open_timings.clone()),
            name,
        ))
    })();
    result.map_err(open_error)
}

/// Opens a bundled `omega::` package (`Source::Bundled { name }`) as a full
/// Product with its canonical bundled `PackageKeyIdentity` and `capture_member`
/// source tree, matching every downstream consumer that imports that bundled
/// package. Used exclusively by explicit Format 332 stdlib `.psi` emission.
pub fn open_bundled_package_whole_product(
    package_name: &str,
    target: TargetProfile,
    scratch: &Path,
) -> Result<project_build::PlannedProduct, Vec<Diagnostic>> {
    use crate::resolution::graph::PackageRootSourceRequest;
    let wrapper_dir = scratch.join(format!(
        "bundled-wrapper-{package_name}-{}",
        target.target_name()
    ));
    let session_dir = scratch.join(format!(
        "bundled-session-{package_name}-{}",
        target.target_name()
    ));
    std::fs::create_dir_all(&wrapper_dir).map_err(|error| {
        vec![Diagnostic::error(format!(
            "cannot create bundled emitter wrapper {}: {error}",
            wrapper_dir.display()
        ))]
    })?;
    std::fs::create_dir_all(&session_dir).map_err(|error| {
        vec![Diagnostic::error(format!(
            "cannot create bundled emitter session {}: {error}",
            session_dir.display()
        ))]
    })?;
    std::fs::write(
        wrapper_dir.join("build.omg"),
        format!(
            "use {{omega}}/build/dependency.omg;\n\
             machine build(builder: @mutable BuildPlan) {{\n\
                 builder.product = BuildProduct::Package {{ name: \"stdlib_emitter_host\" }};\n\
                 _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled {{ name: \"{package_name}\" }}));\n\
             }}\n"
        ),
    )
    .map_err(|error| vec![Diagnostic::error(format!("cannot write wrapper build.omg: {error}"))])?;
    std::fs::write(
        wrapper_dir.join("main.omg"),
        "public machine stdlib_emitter_anchor() -> u64 reaches none { 0 }\n",
    )
    .map_err(|error| {
        vec![Diagnostic::error(format!(
            "cannot write wrapper main.omg: {error}"
        ))]
    })?;

    let mut session = PackageBuildSession::create(&session_dir).map_err(|error| {
        vec![Diagnostic::error(format!(
            "cannot open build session: {error}"
        ))]
    })?;
    let opened = (|| -> Result<project_build::PlannedProduct, PackageCommandError> {
        let preparation = crate::operations::begin_local_project_preparation(
            &wrapper_dir.join("main.omg"),
            &[target],
            true,
        )?;
        let resolved = resolve_build_sources(
            &mut session,
            preparation.acquire_root()?,
            &mut preparation.source_acquisitions()?,
            RootBuildInputs {
                stdlib_reuse: package_compilation::stdlib_bundle::StdlibReusePolicy::Disabled,
                ..Default::default()
            },
        )?;
        let entry = resolved
            .builds
            .0
            .iter()
            .find(|entry| {
                entry.bundled_context.as_ref().is_some_and(|context| {
                    matches!(
                        context.source.root_request(),
                        PackageRootSourceRequest::Bundled { name } if name.as_str() == package_name
                    )
                })
            })
            .ok_or_else(|| {
                PackageCommandError::from(format!(
                    "bundled package `{package_name}` did not resolve in wrapper host"
                ))
            })?;
        let inputs = entry
            .build
            .lock()
            .expect("bundled package build lock poisoned")
            .inputs()
            .clone();
        Ok(resolved.builds.product(&inputs, &mut session)?)
    })();
    session
        .dispose(opened)
        .map_err(|failure| vec![Diagnostic::error(failure.to_string())])
}

fn search_sorted_by<T>(
    entries: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let Some(first) = entries.first() else {
        return Err(0);
    };
    match compare(first) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = entries.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match compare(&entries[last_index]) {
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Less => return Err(entries.len()),
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return Err(1);
    }
    match entries[1..last_index].binary_search_by(compare) {
        Ok(offset) => Ok(offset + 1),
        Err(offset) => Err(offset + 1),
    }
}

#[cfg(test)]
mod bundled_review_tests {
    use super::*;
    use platform_custody::temporary_directory::TemporaryDirectory;

    fn resolve_consumer(
        session: &mut PackageBuildSession,
        project: &Path,
    ) -> ResolvedPackageProject {
        let preparation = crate::operations::begin_local_project_preparation(
            &project.join("main.omg"),
            &[TargetProfile::host_if_supported().unwrap()],
            true,
        )
        .unwrap();
        resolve_build_sources(
            session,
            preparation.acquire_root().unwrap(),
            &mut preparation.source_acquisitions().unwrap(),
            Default::default(),
        )
        .unwrap()
    }

    fn system_entry(resolved: &ResolvedPackageProject) -> &PackageReviewBuildEntry {
        use crate::resolution::graph::PackageRootSourceRequest;
        resolved
            .builds
            .0
            .iter()
            .find(|entry| {
                entry.bundled_context.as_ref().is_some_and(|context| {
                    matches!(context.source.root_request(),
                    PackageRootSourceRequest::Bundled { name } if name.as_str() == "system")
                })
            })
            .expect("system should be eligible for the bundled store")
    }

    #[test]
    fn warm_system_review_reopens_the_product_for_another_consumer() {
        let cache = TemporaryDirectory::create("system-review-cache", false).unwrap();
        if std::env::var_os("OMEGA_SYSTEM_REVIEW_TEST").is_none() {
            let status = std::process::Command::new(std::env::current_exe().unwrap())
                .arg("--exact")
                .arg(std::thread::current().name().unwrap())
                .env("OMEGA_SYSTEM_REVIEW_TEST", "1")
                .env("OMEGA_CACHE_DIR", cache.path())
                .status()
                .unwrap();
            assert!(status.success());
            return;
        }
        let repository = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
        package_compilation::toolchain_library::configure(&repository.join("source/library"))
            .unwrap();
        let workspace = TemporaryDirectory::create("review-session", false).unwrap();
        let mut session = PackageBuildSession::create(workspace.path()).unwrap();
        for (sample, cold) in [("horner_eval", true), ("insertion_sort", false)] {
            // Both consumers belong to this invocation.
            let fixture = repository.join("samples/programs/algorithms").join(sample);
            let project = TemporaryDirectory::create(sample, false).unwrap();
            for name in ["build.omg", "main.omg"] {
                std::fs::copy(fixture.join(name), project.path().join(name)).unwrap();
            }
            let resolved = resolve_consumer(&mut session, project.path());
            let entry = system_entry(&resolved);
            let inputs = {
                let build = entry.build.lock().unwrap();
                assert_eq!(build.has_live_source(), cold, "{sample}");
                build.inputs().clone()
            };
            resolved.builds.product(&inputs, &mut session).unwrap();
            assert!(entry.build.lock().unwrap().has_live_source());
            let key = entry.bundled_context.as_ref().unwrap().bundled_store_key;
            assert!(session.bundled.build(&key).is_some());
            let independent = PackageBuildSession::create(workspace.path()).unwrap();
            assert!(independent.bundled.build(&key).is_none());
        }
    }

    #[test]
    fn bundled_system_review_reproduces_the_stored_program_fingerprint() {
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
        package_compilation::toolchain_library::configure(
            &manifest.join("../../../source/library"),
        )
        .unwrap();
        let fixture = manifest.join("tests/fixtures/bundled_review/pass/system");
        let project = TemporaryDirectory::create("bundled-system-review", false).unwrap();
        for name in ["build.omg", "main.omg"] {
            std::fs::copy(fixture.join(name), project.path().join(name)).unwrap();
        }
        let workspace = TemporaryDirectory::create("bundled-session", false).unwrap();
        let mut session = PackageBuildSession::create(workspace.path()).unwrap();
        let resolved = resolve_consumer(&mut session, project.path());
        let context = system_entry(&resolved).bundled_context.as_ref().unwrap();
        let key_for = |targets: &[TargetProfile]| {
            bundled_store::compute_bundled_store_key(
                &context.source,
                DependencyPurpose::Product,
                context.profile,
                context.profile,
                targets,
                false,
                "test toolchain",
                manifest,
                &Default::default(),
            )
            .unwrap()
        };
        let linux = TargetProfile::LinuxX64;
        let arm = TargetProfile::LinuxArm64;
        assert_ne!(key_for(&[linux]), key_for(&[arm]));
        assert_eq!(key_for(&[linux, arm]), key_for(&[arm, linux, arm]));
        let key = context.bundled_store_key;
        let stored = session.bundled.build(&key).unwrap();
        assert_eq!(
            stored.inputs.structural_content_digest(),
            system_entry(&resolved)
                .build
                .lock()
                .unwrap()
                .inputs()
                .structural_content_digest()
        );
        let mut other_key = key;
        other_key[31] ^= 1;
        assert!(session.bundled.build(&other_key).is_none());
        assert!(session.bundled.review(&key).is_none());
        let stored = stored.clone();
        let restored = project_build::SettledDependency::from_restored_bundled(
            stored.evaluated.clone(),
            stored.inputs.clone(),
        );
        let live = materialize_bundled_live_build(context, &restored, &mut session).unwrap();
        assert!(live.has_live_source());

        let mut altered = stored.evaluated;
        let config = Arc::make_mut(&mut altered.configuration);
        let evaluation = Arc::make_mut(config.native_binding_evaluation.as_mut().unwrap());
        evaluation.terminal_code.program_fingerprint =
            terminal_psi::SemanticFingerprint::from_bytes([0; 32]);
        let tampered =
            project_build::SettledDependency::from_restored_bundled(altered, stored.inputs);
        let failure = materialize_bundled_live_build(context, &tampered, &mut session)
            .err()
            .expect("a different program fingerprint must be refused");
        assert!(
            failure.into_diagnostics()[0]
                .message
                .contains("differs from its restored build-store entry")
        );
    }
}

#[cfg(test)]
mod owed_recheck_tests {
    use super::{OwedRechecks, ProjectProducts};
    use artifacts::compile_timings::CompileTimings;
    use diagnostics::Diagnostic;
    use std::cell::RefCell;
    use std::rc::Rc;
    use target::TargetProfile;

    /// Repeated `settle_rechecks` calls keep returning a refused dependency recheck.
    #[test]
    fn a_settled_recheck_refusal_is_returned_every_time() {
        let refused = vec![Diagnostic::error("dependency recheck refused")];
        let products = ProjectProducts(
            Vec::new(),
            vec![
                (
                    TargetProfile::LinuxX64,
                    Rc::new(RefCell::new(OwedRechecks::Settled(Err(refused.clone())))),
                ),
                (
                    TargetProfile::LinuxArm64,
                    Rc::new(RefCell::new(OwedRechecks::Running(Default::default()))),
                ),
            ],
            CompileTimings::default(),
        );
        for _ in 0..2 {
            assert_eq!(
                products
                    .settle_rechecks(TargetProfile::LinuxX64)
                    .unwrap_err(),
                refused
            );
            assert!(products.settle_rechecks(TargetProfile::LinuxArm64).is_ok());
        }
        // Targets with no pending rechecks succeed immediately.
        assert!(products.settle_rechecks(TargetProfile::MacosArm64).is_ok());
    }
}

#[cfg(test)]
mod parallel_open_tests {
    use super::{ProjectInput, open_products};
    use platform_custody::temporary_directory::TemporaryDirectory;
    use std::path::Path;
    use target::TargetProfile;

    fn write_package(dir: &Path, build: &str, main: &str) {
        std::fs::create_dir_all(dir).unwrap();
        std::fs::write(dir.join("build.omg"), build).unwrap();
        std::fs::write(dir.join("main.omg"), main).unwrap();
    }

    #[test]
    fn bundled_and_transitive_products_agree_across_worker_counts() {
        // The worker budget is process-wide.
        const FIXTURE: &str = "OMEGA_PRODUCT_WAVE_FIXTURE";
        if let Some(path) = std::env::var_os(FIXTURE) {
            let scratch = Path::new(&path);
            let workers = std::env::var("OMEGA_WORKERS").unwrap();
            package_compilation::toolchain_library::configure(
                &Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../source/library"),
            )
            .unwrap();
            let target = TargetProfile::host_if_supported().unwrap();
            let products = open_products(
                ProjectInput::File(&scratch.join("app/build.omg")),
                &[target],
                false,
                false,
                &scratch.join(format!("out-{workers}")),
                Default::default(),
            )
            .unwrap();
            let planned = products.select(target).unwrap();
            let inputs = planned.package_inputs().unwrap();
            let mut commitments = inputs.identity_digest().to_vec();
            for handoff in inputs.dependency_build_handoffs() {
                commitments.extend_from_slice(&handoff.identity_digest());
            }
            assert!(inputs.dependency_build_handoffs().count() >= 4);
            std::fs::write(scratch.join(workers), commitments).unwrap();
            return;
        }
        let scratch = TemporaryDirectory::create("product-waves", false).unwrap();
        let root = scratch.path().join("app");
        for (name, dependencies) in [
            ("leaf", ""),
            (
                "left",
                r#"_ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "../leaf" }));"#,
            ),
            (
                "right",
                r#"_ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "../leaf" }));"#,
            ),
            (
                "app",
                r#"
                _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "left" }));
                _ = Build::dependency(builder, |dependency|::from_source(Source::Bundled { name: "system" }));
                _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "right" }));"#,
            ),
        ] {
            let dir = if name == "app" {
                root.clone()
            } else {
                root.join(name)
            };
            write_package(
                &dir,
                &format!(
                    r#"use {{omega}}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Package {{ name: "{name}" }};
    {dependencies}
}}"#
                ),
                "public machine value() -> i32 { 1 }",
            );
        }
        for workers in ["1", "4"] {
            let status = std::process::Command::new(std::env::current_exe().unwrap())
                .arg("--exact")
                .arg(std::thread::current().name().unwrap())
                .env(FIXTURE, scratch.path())
                .env("OMEGA_WORKERS", workers)
                .env(
                    "OMEGA_CACHE_DIR",
                    scratch.path().join(format!("cache-{workers}")),
                )
                .status()
                .unwrap();
            assert!(status.success());
        }
        assert_eq!(
            std::fs::read(scratch.path().join("1")).unwrap(),
            std::fs::read(scratch.path().join("4")).unwrap()
        );
    }

    /// A root Build with a successor entry that forwards a frozen Build library
    /// still pre-executes its sibling local-path Product dependencies in parallel
    /// waves and forms handoffs in topological waves with identical commitments
    /// across 1 and 4 workers.
    #[test]
    fn successor_build_with_forwarded_library_matches_sequential_across_workers() {
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
        package_compilation::toolchain_library::configure(
            &manifest.join("../../../source/library"),
        )
        .unwrap();
        let scratch = TemporaryDirectory::create("successor-parallel-waves", false).unwrap();
        let root = scratch.path().join("app");
        write_package(
            &root.join("helper"),
            r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "helper" };
}"#,
            "public machine label() -> i32 { 1 }",
        );
        write_package(
            &root.join("leaf"),
            r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "leaf" };
}"#,
            "public machine base() -> i32 { 10 }",
        );
        write_package(
            &root.join("left"),
            r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "left" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "../leaf" }));
}"#,
            "use {leaf}/main.omg as leaf; public machine left_val() -> i32 { |leaf|::base() + 1 }",
        );
        write_package(
            &root.join("right"),
            r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "right" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "../leaf" }));
}"#,
            "use {leaf}/main.omg as leaf; public machine right_val() -> i32 { |leaf|::base() + 2 }",
        );
        write_package(
            &root,
            r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    let helper: DependencyDescription = |dependency|::from_source(Source::Path { location: "helper" });
    _ = |dependency|::add(builder, helper);
    builder.product = BuildProduct::InterpretedBuild { entry: "product.omg" };
}"#,
            "use {left}/main.omg as left; use {right}/main.omg as right; public machine total() -> i32 { |left|::left_val() + |right|::right_val() }",
        );
        std::fs::write(
            root.join("product.omg"),
            r#"use {omega}/build/dependency.omg;
use {helper}/main.omg as helper;
machine build(builder: @mutable BuildPlan) {
    _ = |helper|::label();
    builder.product = BuildProduct::Package { name: "app" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "left" }));
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "right" }));
}"#,
        )
        .unwrap();

        let target = TargetProfile::host_if_supported().unwrap();
        let open = |label: &str| {
            let products = open_products(
                ProjectInput::File(&root.join("build.omg")),
                &[target],
                false,
                false,
                &scratch.path().join(format!("out-{label}")),
                Default::default(),
            )
            .unwrap();
            let planned = products.select(target).unwrap();
            planned
                .package_inputs()
                .unwrap()
                .dependency_build_handoffs()
                .map(|handoff| (handoff.package(), handoff.source_consumption_commitment()))
                .collect::<Vec<_>>()
        };
        let sequential = open("first");
        assert_eq!(sequential.len(), 4);
        assert_eq!(open("second"), sequential);
    }

    #[test]
    fn successor_with_forwarded_product_dependency_discovers_sibling_wave() {
        const FIXTURE: &str = "OMEGA_SUCCESSOR_PRODUCT_WAVE_FIXTURE";
        if let Some(path) = std::env::var_os(FIXTURE) {
            let scratch = Path::new(&path);
            let workers = std::env::var("OMEGA_WORKERS").unwrap();
            package_compilation::toolchain_library::configure(
                &Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../source/library"),
            )
            .unwrap();
            let target = TargetProfile::host_if_supported().unwrap();
            let products = open_products(
                ProjectInput::File(&scratch.join("app/build.omg")),
                &[target],
                false,
                false,
                &scratch.join(format!("out-{workers}")),
                Default::default(),
            )
            .unwrap();
            let planned = products.select(target).unwrap();
            let inputs = planned.package_inputs().unwrap();
            let mut commitments = inputs.identity_digest().to_vec();
            for handoff in inputs.dependency_build_handoffs() {
                commitments.extend_from_slice(&handoff.identity_digest());
            }
            assert!(inputs.dependency_build_handoffs().count() >= 4);
            std::fs::write(scratch.join(workers), commitments).unwrap();
            return;
        }
        let scratch = TemporaryDirectory::create("successor-product-waves", false).unwrap();
        let root = scratch.path().join("app");
        write_package(
            &root.join("leaf"),
            r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "leaf" };
}"#,
            "public machine base() -> i32 { 7 }",
        );
        for (name, extra) in [("left", 1), ("right", 2)] {
            write_package(
                &root.join(name),
                &format!(
                    r#"use {{omega}}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Package {{ name: "{name}" }};
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path {{ location: "../leaf" }}));
}}"#
                ),
                &format!(
                    "use {{leaf}}/main.omg as leaf; public machine val() -> i32 {{ |leaf|::base() + {extra} }}"
                ),
            );
        }
        write_package(
            &root,
            r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system);
    builder.product = BuildProduct::InterpretedBuild { entry: "product.omg" };
}"#,
            "use {left}/main.omg as left; use {right}/main.omg as right; public machine total() -> i32 { |left|::val() + |right|::val() }",
        );
        std::fs::write(
            root.join("product.omg"),
            r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "app" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "left" }));
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "right" }));
}"#,
        )
        .unwrap();
        for workers in ["1", "4"] {
            let status = std::process::Command::new(std::env::current_exe().unwrap())
                .arg("--exact")
                .arg(std::thread::current().name().unwrap())
                .env(FIXTURE, scratch.path())
                .env("OMEGA_WORKERS", workers)
                .env(
                    "OMEGA_CACHE_DIR",
                    scratch.path().join(format!("cache-{workers}")),
                )
                .status()
                .unwrap();
            assert!(status.success());
        }
        assert_eq!(
            std::fs::read(scratch.path().join("1")).unwrap(),
            std::fs::read(scratch.path().join("4")).unwrap()
        );
    }
}
