// Executes a captured project's Build stages (including successor entries) and speculatively pre-executes independent local-path Product dependency Builds.
//! Follow the returned Build entries of one captured project until it declares its final role.
use super::{BuildLibraryRequest, ExecutedBuild, SourceHost, planning_timings, services};
use crate::PackageCommandError;
use crate::resolution::source::AcquiredBuildSource;
use package_compilation::BuildSnapshotRequest;
use project_build::{PlanningRequest, PlanningSources};
use std::path::Path;

impl SourceHost<'_, '_> {
    pub(super) fn execute_stages(
        &mut self,
        entry: &Path,
        acquired: &AcquiredBuildSource,
        mut snapshot: Option<BuildSnapshotRequest>,
        dependency: Option<(
            package_compilation::build_declarations::DependencyPurpose,
            &project_build::build_execution::DependencyBacking,
        )>,
        supplied: &[BuildLibraryRequest],
    ) -> Result<ExecutedBuild, PackageCommandError> {
        let subject = dependency
            .filter(|_| !self.staged)
            .map(|(purpose, _)| {
                crate::transaction::restricted_build::dependency_subject(acquired, purpose)
            })
            .transpose()?;
        let mut receiving = acquired.clone();
        let source = acquired.source_capture();
        let mut sources = PlanningSources::CapturedWithLibraries {
            source,
            libraries: self.supplied_libraries(acquired, supplied)?,
        };
        let mut path = entry.to_path_buf();
        let mut preparations = Vec::new();
        // The store key is independent of the caller's source IDs and checked float catalog.
        // Start every eligible Build in its own catalogue, including live
        // review and lazy materialization, so prior imports cannot change
        // its Psi fingerprint. Successor stages share that same catalogue.
        let bundled_preparation = dependency
            .filter(|(_, backing)| {
                super::bundled_store::is_eligible_bundled_child(acquired, backing)
            })
            .map(|_| project_build::SourcePreparation::default());
        loop {
            let child_snapshot = match (snapshot.take(), dependency) {
                (Some(request), _) => Some(request),
                (None, Some((_, backing)))
                    if !backing.directories.is_empty()
                        || backing.delegated_filesystem.is_some() =>
                {
                    let mut request = BuildSnapshotRequest::for_activation(true)
                        .with_successor_directories(backing.directories.clone());
                    if let Some(filesystem) = &backing.delegated_filesystem {
                        request = request.with_delegated_filesystem(filesystem.clone());
                    }
                    Some(request)
                }
                (None, _) => None,
            };
            let mut execution = self.session.source_build_inputs(
                self.profile,
                child_snapshot,
                dependency.is_some(),
            )?;
            match self.diagnostic_sink {
                super::DiagnosticSinkGrant::Default => {}
                super::DiagnosticSinkGrant::Bounded(limit) => {
                    execution.diagnostic_output_bytes = Some(limit);
                }
                super::DiagnosticSinkGrant::Withheld => {
                    execution.diagnostic_output_bytes = None;
                }
            }
            if let Some((_, backing)) = dependency {
                execution.network = backing.network.as_deref().copied().unwrap_or_default();
                execution.programs.allow = !backing.programs.is_empty();
                execution.programs.worker = self.root_programs.worker.clone();
                execution.programs.table = backing.programs.clone();
            } else {
                execution.programs = self.root_programs.clone();
                execution.network = self.root_network;
            }
            if self.staged {
                execution.restricted_grants = Some(Box::new(StagedGrants {
                    network: execution.network,
                    program_launch: execution.programs.allow,
                }));
            } else {
                let previously_accepted = crate::review::OccurrenceBuildGrants::for_source(
                    &self.acquisitions.root_policies,
                    acquired,
                    self.profile,
                    dependency.map(|(purpose, _)| purpose),
                );
                let phase = self.acquisitions.phase_grants.clone();
                let grants = match (previously_accepted, phase) {
                    (Some(mut previous), phase) => {
                        previous.phase = phase;
                        Some(previous)
                    }
                    (None, phase) => phase.map(crate::review::OccurrenceBuildGrants::for_phase),
                };
                if let Some(mut grants) = grants {
                    grants.subject = subject
                        .clone()
                        .unwrap_or(package_compilation::RestrictedBuildSubject::Root);
                    execution.restricted_grants = Some(Box::new(grants));
                }
            }
            let mut preparation = bundled_preparation
                .as_ref()
                .unwrap_or(&self.preparation)
                .clone();
            if matches!(
                dependency,
                Some((
                    package_compilation::build_declarations::DependencyPurpose::Product,
                    _
                ))
            ) {
                // Product dependencies do not share frontend pools with the parent Build.
                preparation.frontends = Default::default();
            }
            let stage = project_build::prepare_in_project(
                PlanningRequest {
                    root: &path,
                    sources,
                    execution,
                    artifact_only: false,
                },
                preparation,
                &mut self.project_core,
                planning_timings(self.timings),
            )?;
            let mut requests = Default::default();
            let stage = project_build::interpret(
                stage,
                &mut services::SourceServices {
                    host: self,
                    acquired: &receiving,
                    requests: &mut requests,
                },
            )?;
            self.session
                .record_source_completion(stage.source_completion_accounting().clone());
            if let Some(write_log) = self.check_log {
                let bytes = stage.returned().captured_log();
                if !bytes.is_empty() {
                    write_log(bytes).map_err(|error| format!("cannot write Build log: {error}"))?;
                }
            }
            let Some(next_entry) = stage.returned().successor_entry().cloned() else {
                return Ok(ExecutedBuild {
                    receiving,
                    stage,
                    requests,
                    preparations,
                    pre_executed: false,
                });
            };
            self.acquisitions.admit_successor()?;
            let speculative_config = if dependency.is_none() && worker_budget::current_workers() > 1
            {
                self.prepare_speculative_successor_pre_execute(&receiving, next_entry.as_str())
            } else {
                None
            };
            let (libraries, inputs) = if let Some(config) = speculative_config {
                let pool = worker_budget::PoolHandle::current();
                let speculative_thread = std::thread::spawn(move || {
                    pool.enter(|| run_speculative_local_pre_execute(config))
                });
                let successor_result =
                    self.successor_inputs(&receiving, stage.returned(), requests);
                // Always join speculative workers before returning so all sponsored
                // staging work finishes before the session disposes its root.
                let speculative_results = speculative_thread.join().unwrap_or_default();
                let (libraries, inputs) = successor_result?;
                self.commit_speculative_pre_executed(speculative_results);
                (libraries, inputs)
            } else {
                self.successor_inputs(&receiving, stage.returned(), requests)?
            };
            preparations.push((next_entry, inputs));
            let successor = stage.finish_successor(libraries)?;
            receiving.follow_successor(&successor)?;
            path = successor.path().to_owned();
            sources = PlanningSources::Successor(successor);
        }
    }

    /// Pre-execute independent local-path and bundled Product dependency Builds
    /// in parallel before `join_sources` settles the dependency graph in
    /// deterministic walk order. Worker threads perform filesystem capture,
    /// canonicalization, sponsored staging directory creation, warm bundled-store
    /// loading, Build compilation, and Build interpretation concurrently while
    /// preserving isolated catalogues for bundled packages. Any Build needing
    /// live host services, a successor entry, non-empty backing, or returning an
    /// error is discarded and re-run live in order.
    pub(super) fn pre_execute_local_dependency_builds(
        &mut self,
        root: &AcquiredBuildSource,
        declaration: &crate::resolution::source::DeclaredBuildSource,
        returned: &project_build::build_execution::ReturnedBuild,
    ) {
        use crate::resolution::graph::PackageRootSourceRequest;
        use crate::resolution::graph::reconcile::PackageSourceClosureLimits;
        use crate::resolution::source::{DeclaredBuildSource, external_local_dependency_root};
        use build_consent::source_acquisition::{
            ExternalSourceContext, LocalSourceLimits, SourceLineage,
        };
        use package_compilation::build_declarations::{
            BuildDependencySource, BuildRequest, DependencyPurpose,
        };
        use std::path::PathBuf;
        use worker_budget::prelude::*;

        if self.acquisitions.is_locked() {
            return;
        }
        let max_packages = PackageSourceClosureLimits::default().max_packages;
        let mut seen_canonical = SeenPathSet::default();
        let mut seen_lexical = SeenPathSet::default();
        let mut seen_bundled: Vec<String> = Vec::new();
        let record_seen = |source: &AcquiredBuildSource,
                           canonical: &mut SeenPathSet,
                           lexical: &mut SeenPathSet,
                           bundled: &mut Vec<String>| {
            match source.lineage() {
                SourceLineage::ExternalLocal(lineage) => {
                    let path = lineage.canonical_absolute_path().to_path_buf();
                    lexical.insert(normalize_lexical_path(&path));
                    canonical.insert(path);
                }
                SourceLineage::Bundled { .. } => {
                    if let PackageRootSourceRequest::Bundled { name } = source.root_request()
                        && !bundled.iter().any(|existing| existing == name.as_str())
                    {
                        bundled.push(name.as_str().to_owned());
                    }
                }
                SourceLineage::GitHub(_)
                | SourceLineage::GitLab(_)
                | SourceLineage::Git(_)
                | SourceLineage::Workspace(_) => {}
            }
        };
        record_seen(
            root,
            &mut seen_canonical,
            &mut seen_lexical,
            &mut seen_bundled,
        );
        for active in &self.active {
            record_seen(
                active,
                &mut seen_canonical,
                &mut seen_lexical,
                &mut seen_bundled,
            );
        }
        for settled in &self.settled {
            record_seen(
                &settled.source,
                &mut seen_canonical,
                &mut seen_lexical,
                &mut seen_bundled,
            );
        }
        for (source, _) in &self.observed {
            record_seen(
                source,
                &mut seen_canonical,
                &mut seen_lexical,
                &mut seen_bundled,
            );
        }
        for (source, stage) in &self.pre_executed {
            if stage.is_some() {
                record_seen(
                    source,
                    &mut seen_canonical,
                    &mut seen_lexical,
                    &mut seen_bundled,
                );
            }
        }

        enum PreExecuteTarget {
            LocalPath {
                root_path: PathBuf,
                source_context: ExternalSourceContext,
                limits: LocalSourceLimits,
                reservation: crate::review::build_session::ReservedBuildOccurrence,
            },
            Bundled {
                child: AcquiredBuildSource,
                store_key: Option<[u8; 32]>,
                reservation: crate::review::build_session::ReservedBuildOccurrence,
            },
        }

        let enqueue_requests = |host: &mut Self,
                                requester: &AcquiredBuildSource,
                                declared: &DeclaredBuildSource,
                                ret: &project_build::build_execution::ReturnedBuild,
                                lexical_seen: &mut SeenPathSet,
                                bundled_seen: &mut Vec<String>,
                                out: &mut Vec<PreExecuteTarget>|
         -> bool {
            let mut next_ordinal = [0usize; 2];
            for request in ret.source_requests() {
                let BuildRequest::Dependency {
                    purpose, source, ..
                } = request
                else {
                    continue;
                };
                let ordinal = &mut next_ordinal[usize::from(purpose.canonical_tag())];
                let request_ordinal = *ordinal;
                *ordinal += 1;
                if lexical_seen.len() + bundled_seen.len() >= max_packages {
                    break;
                }
                if *purpose != DependencyPurpose::Product {
                    continue;
                }
                // Skip only the specific dependency registration that carries
                // a non-empty backing (such as a frozen successor library or
                // delegated resources); sibling Product requests remain eligible.
                if declared.has_non_empty_backing(*purpose, request_ordinal) {
                    continue;
                }
                match source {
                    BuildDependencySource::Path(location) => match requester.lineage() {
                        SourceLineage::ExternalLocal(lineage) => {
                            let Ok(candidate_root) = external_local_dependency_root(
                                lineage.canonical_absolute_path(),
                                location,
                            ) else {
                                continue;
                            };
                            let lexical_path = normalize_lexical_path(&candidate_root);
                            if !lexical_seen.insert(lexical_path) {
                                continue;
                            }
                            let Ok(reservation) = host.session.reserve_build_occurrence() else {
                                return false;
                            };
                            out.push(PreExecuteTarget::LocalPath {
                                root_path: candidate_root,
                                source_context: lineage.source_context().clone(),
                                limits: requester.limits(),
                                reservation,
                            });
                        }
                        SourceLineage::Bundled { library, directory } => {
                            let Ok(child) = host.acquisitions.acquire_bundled_relative(
                                library,
                                directory,
                                location,
                                requester.limits(),
                            ) else {
                                continue;
                            };
                            let PackageRootSourceRequest::Bundled { name } = child.root_request()
                            else {
                                continue;
                            };
                            if bundled_seen
                                .iter()
                                .any(|existing| existing == name.as_str())
                            {
                                continue;
                            }
                            bundled_seen.push(name.as_str().to_owned());
                            let empty_backing = Default::default();
                            let store_key = if super::bundled_store::has_retained_records()
                                && super::bundled_store::is_eligible_bundled_child(
                                    &child,
                                    &empty_backing,
                                ) {
                                let Ok((toolchain_identity, toolchain_root)) =
                                    host.toolchain_identity()
                                else {
                                    continue;
                                };
                                super::bundled_store::compute_bundled_store_key(
                                    &child,
                                    DependencyPurpose::Product,
                                    host.profile,
                                    host.profile,
                                    &host.target_profiles,
                                    host.staged,
                                    &toolchain_identity,
                                    &toolchain_root,
                                    &empty_backing,
                                )
                            } else {
                                None
                            };
                            let Ok(reservation) = host.session.reserve_build_occurrence() else {
                                return false;
                            };
                            out.push(PreExecuteTarget::Bundled {
                                child,
                                store_key,
                                reservation,
                            });
                        }
                        SourceLineage::GitHub(_)
                        | SourceLineage::GitLab(_)
                        | SourceLineage::Git(_)
                        | SourceLineage::Workspace(_) => {}
                    },
                    BuildDependencySource::Bundled(name) => {
                        if bundled_seen
                            .iter()
                            .any(|existing| existing == name.as_str())
                        {
                            continue;
                        }
                        let Ok(child) = host
                            .acquisitions
                            .acquire_bundled_package(name.as_str(), requester.limits())
                        else {
                            continue;
                        };
                        bundled_seen.push(name.as_str().to_owned());
                        let empty_backing = Default::default();
                        let store_key = if super::bundled_store::has_retained_records()
                            && super::bundled_store::is_eligible_bundled_child(
                                &child,
                                &empty_backing,
                            ) {
                            let Ok((toolchain_identity, toolchain_root)) =
                                host.toolchain_identity()
                            else {
                                continue;
                            };
                            super::bundled_store::compute_bundled_store_key(
                                &child,
                                DependencyPurpose::Product,
                                host.profile,
                                host.profile,
                                &host.target_profiles,
                                host.staged,
                                &toolchain_identity,
                                &toolchain_root,
                                &empty_backing,
                            )
                        } else {
                            None
                        };
                        let Ok(reservation) = host.session.reserve_build_occurrence() else {
                            return false;
                        };
                        out.push(PreExecuteTarget::Bundled {
                            child,
                            store_key,
                            reservation,
                        });
                    }
                    BuildDependencySource::Git { .. } => {}
                }
            }
            true
        };

        let mut wave = Vec::new();
        if !enqueue_requests(
            self,
            root,
            declaration,
            returned,
            &mut seen_lexical,
            &mut seen_bundled,
            &mut wave,
        ) || wave.is_empty()
        {
            return;
        }

        let staged = self.staged;
        let profile = self.profile;
        let timings_enabled = self.timings;
        let diagnostic_sink = self.diagnostic_sink;
        let has_check_log = self.check_log.is_some();

        let assemble_captured = |host: &mut Self,
                                 child: AcquiredBuildSource,
                                 mut execution: package_compilation::BuildExecutionInputs,
                                 isolated_bundled: bool,
                                 assembled_jobs: &mut Vec<(
            AcquiredBuildSource,
            project_build::AssembledPlanningStage,
        )>|
         -> bool {
            match diagnostic_sink {
                super::DiagnosticSinkGrant::Default => {}
                super::DiagnosticSinkGrant::Bounded(limit) => {
                    execution.diagnostic_output_bytes = Some(limit);
                }
                super::DiagnosticSinkGrant::Withheld => {
                    execution.diagnostic_output_bytes = None;
                }
            }
            execution.network = Default::default();
            execution.programs.allow = false;
            execution.programs.worker = host.root_programs.worker.clone();
            execution.programs.table = Default::default();
            if staged {
                execution.restricted_grants = Some(Box::new(StagedGrants {
                    network: execution.network,
                    program_launch: execution.programs.allow,
                }));
            } else {
                let Ok(subject) = crate::transaction::restricted_build::dependency_subject(
                    &child,
                    DependencyPurpose::Product,
                ) else {
                    return true;
                };
                let previously_accepted = crate::review::OccurrenceBuildGrants::for_source(
                    &host.acquisitions.root_policies,
                    &child,
                    profile,
                    Some(DependencyPurpose::Product),
                );
                let phase = host.acquisitions.phase_grants.clone();
                let grants = match (previously_accepted, phase) {
                    (Some(mut previous), phase) => {
                        previous.phase = phase;
                        Some(previous)
                    }
                    (None, phase) => phase.map(crate::review::OccurrenceBuildGrants::for_phase),
                };
                if let Some(mut grants) = grants {
                    grants.subject = subject;
                    execution.restricted_grants = Some(Box::new(grants));
                }
            }
            let entry = child.entry_path();
            let source = child.source_capture();
            let mut preparation = if isolated_bundled {
                project_build::SourcePreparation::default()
            } else {
                host.preparation.clone()
            };
            preparation.frontends = Default::default();
            let Ok(assembled) = project_build::assemble_in_project(
                PlanningRequest {
                    root: &entry,
                    sources: PlanningSources::CapturedWithLibraries {
                        source,
                        libraries: Vec::new(),
                    },
                    execution,
                    artifact_only: false,
                },
                preparation,
                &mut host.project_core,
                planning_timings(timings_enabled),
            ) else {
                return true;
            };
            assembled_jobs.push((child, assembled));
            true
        };

        enum PreparedTarget {
            Ready {
                child: AcquiredBuildSource,
                execution: package_compilation::BuildExecutionInputs,
                isolated_bundled: bool,
                local_alias: Option<(PathBuf, ExternalSourceContext)>,
            },
            SessionFailed,
            Skipped,
        }

        let read_scope = build_consent::source_acquisition::capture::reads::current_scope();
        let prepare_in_worker = move |target: PreExecuteTarget,
                                      scope: Option<
            build_consent::source_acquisition::capture::reads::SourceReadScope,
        >|
              -> PreparedTarget {
            match target {
                PreExecuteTarget::LocalPath {
                    root_path,
                    source_context,
                    limits,
                    reservation,
                } => {
                    let run = || {
                        AcquiredBuildSource::capture_local(
                            &root_path,
                            limits,
                            source_context.clone(),
                        )
                        .ok()
                    };
                    let Some(child) = (match scope {
                        Some(scope) => scope.enter(run),
                        None => run(),
                    }) else {
                        return PreparedTarget::Skipped;
                    };
                    match reservation.materialize_source_build_inputs(profile, None, true) {
                        Ok(execution) => PreparedTarget::Ready {
                            child,
                            execution,
                            isolated_bundled: false,
                            local_alias: Some((root_path, source_context)),
                        },
                        Err(_) => PreparedTarget::SessionFailed,
                    }
                }
                PreExecuteTarget::Bundled {
                    child,
                    store_key,
                    reservation,
                } => {
                    if let Some(key) = store_key
                        && super::bundled_store::load_record(key).is_some()
                    {
                        // Verified entry is now retained in memory for `restore_bundled_into_host`.
                        return PreparedTarget::Skipped;
                    }
                    match reservation.materialize_source_build_inputs(profile, None, true) {
                        Ok(execution) => PreparedTarget::Ready {
                            child,
                            execution,
                            isolated_bundled: true,
                            local_alias: None,
                        },
                        Err(_) => PreparedTarget::SessionFailed,
                    }
                }
            }
        };

        let run_job = move |(child, assembled): (
            AcquiredBuildSource,
            project_build::AssembledPlanningStage,
        )| {
            let stage = project_build::finish_assembled_in_project(assembled).ok()?;
            let stage =
                project_build::interpret(stage, &mut PreExecuteServices { acquired: &child })
                    .ok()?;
            if stage.returned().successor_entry().is_some() {
                return None;
            }
            if has_check_log && !stage.returned().captured_log().is_empty() {
                return None;
            }
            let declared = child.declare_build(stage.returned()).ok()?;
            if declared.require_dependency().is_err() {
                return None;
            }
            // Warm the immutable tree's retained source metadata/hashes in
            // parallel on worker threads so sequential `join_sources` hits
            // the in-process binding in O(1).
            let _ = declared.source_binding();
            Some((child, declared, stage))
        };

        if worker_budget::on_budget_worker()
            && worker_budget::current_workers() >= 2
            && (staged || self.acquisitions.root_policies.is_empty())
            && self.project_core.ensure_core_captured().is_ok()
        {
            // Continuous event-driven pipeline: overlap filesystem capture,
            // staging directory creation, Build assembly (`prepare_in_project`),
            // Build execution, and transitive child discovery across all
            // dependency depths without serializing assembly on the coordinator.
            enum WorkEvent {
                SessionFailed,
                Skipped,
                Finished(
                    AcquiredBuildSource,
                    DeclaredBuildSource,
                    project_build::ReturnedPlanningStage,
                    Option<(PathBuf, ExternalSourceContext)>,
                ),
            }

            struct SendOnDrop {
                sender: std::sync::mpsc::Sender<WorkEvent>,
                event: Option<WorkEvent>,
            }
            impl Drop for SendOnDrop {
                fn drop(&mut self) {
                    let event = self.event.take().unwrap_or(WorkEvent::Skipped);
                    let _ = self.sender.send(event);
                }
            }

            struct WorkerContext {
                phase_grants: Option<crate::transaction::restricted_build::BuildPhaseGrants>,
                root_programs_worker: Option<std::path::PathBuf>,
                shared_project_core: package_compilation::source_assembly::ProjectCore,
                base_preparation: Option<project_build::SourcePreparation>,
                seen_canonical: std::sync::Mutex<SeenPathSet>,
                read_scope:
                    Option<build_consent::source_acquisition::capture::reads::SourceReadScope>,
                diagnostic_sink: super::DiagnosticSinkGrant,
                staged: bool,
                timings_enabled: bool,
                has_check_log: bool,
            }

            let worker_context = std::sync::Arc::new(WorkerContext {
                phase_grants: self.acquisitions.phase_grants.clone(),
                root_programs_worker: self.root_programs.worker.clone(),
                shared_project_core: self.project_core.clone(),
                base_preparation: self.preparation.fork_catalogue().ok(),
                seen_canonical: std::sync::Mutex::new(seen_canonical),
                read_scope: read_scope.clone(),
                diagnostic_sink,
                staged,
                timings_enabled,
                has_check_log,
            });
            let (event_sender, event_receiver) = std::sync::mpsc::channel::<WorkEvent>();
            let mut in_flight = 0usize;
            let mut session_ok = true;

            let spawn_targets = |batch: Vec<PreExecuteTarget>, in_flight: &mut usize| {
                for target in batch {
                    *in_flight += 1;
                    let sender = event_sender.clone();
                    let context = std::sync::Arc::clone(&worker_context);
                    worker_budget::spawn(move || {
                        let mut guard = SendOnDrop {
                            sender,
                            event: None,
                        };
                        let (child, mut execution, isolated_bundled, local_alias) =
                            match prepare_in_worker(target, context.read_scope.clone()) {
                                PreparedTarget::Ready {
                                    child,
                                    execution,
                                    isolated_bundled,
                                    local_alias,
                                } => (child, execution, isolated_bundled, local_alias),
                                PreparedTarget::SessionFailed => {
                                    guard.event = Some(WorkEvent::SessionFailed);
                                    return;
                                }
                                PreparedTarget::Skipped => return,
                            };
                        if let SourceLineage::ExternalLocal(lineage) = child.lineage() {
                            let canonical = lineage.canonical_absolute_path().to_path_buf();
                            let inserted = context
                                .seen_canonical
                                .lock()
                                .expect("pre-execute canonical set lock poisoned")
                                .insert(canonical);
                            if !inserted {
                                return;
                            }
                        }
                        match context.diagnostic_sink {
                            super::DiagnosticSinkGrant::Default => {}
                            super::DiagnosticSinkGrant::Bounded(limit) => {
                                execution.diagnostic_output_bytes = Some(limit);
                            }
                            super::DiagnosticSinkGrant::Withheld => {
                                execution.diagnostic_output_bytes = None;
                            }
                        }
                        execution.network = Default::default();
                        execution.programs.allow = false;
                        execution.programs.worker = context.root_programs_worker.clone();
                        execution.programs.table = Default::default();
                        if context.staged {
                            execution.restricted_grants = Some(Box::new(StagedGrants {
                                network: execution.network,
                                program_launch: execution.programs.allow,
                            }));
                        } else {
                            let Ok(subject) =
                                crate::transaction::restricted_build::dependency_subject(
                                    &child,
                                    DependencyPurpose::Product,
                                )
                            else {
                                return;
                            };
                            if let Some(mut grants) = context
                                .phase_grants
                                .clone()
                                .map(crate::review::OccurrenceBuildGrants::for_phase)
                            {
                                grants.subject = subject;
                                execution.restricted_grants = Some(Box::new(grants));
                            }
                        }
                        let entry = child.entry_path();
                        let source = child.source_capture();
                        let preparation = if isolated_bundled {
                            project_build::SourcePreparation::default()
                        } else {
                            context
                                .base_preparation
                                .as_ref()
                                .and_then(|base| base.fork_catalogue().ok())
                                .unwrap_or_default()
                        };
                        let mut worker_core = context.shared_project_core.clone();
                        let Ok(stage) = project_build::prepare_in_project(
                            PlanningRequest {
                                root: &entry,
                                sources: PlanningSources::CapturedWithLibraries {
                                    source,
                                    libraries: Vec::new(),
                                },
                                execution,
                                artifact_only: false,
                            },
                            preparation,
                            &mut worker_core,
                            planning_timings(context.timings_enabled),
                        ) else {
                            return;
                        };
                        let Ok(stage) = project_build::interpret(
                            stage,
                            &mut PreExecuteServices { acquired: &child },
                        ) else {
                            return;
                        };
                        if stage.returned().successor_entry().is_some() {
                            return;
                        }
                        if context.has_check_log && !stage.returned().captured_log().is_empty() {
                            return;
                        }
                        let Ok(declared) = child.declare_build(stage.returned()) else {
                            return;
                        };
                        if declared.require_dependency().is_err() {
                            return;
                        }
                        // Warm the immutable tree's retained source metadata/hashes in
                        // parallel on worker threads so sequential `join_sources` hits
                        // the in-process binding in O(1).
                        let _ = declared.source_binding();
                        guard.event =
                            Some(WorkEvent::Finished(child, declared, stage, local_alias));
                    });
                }
            };

            spawn_targets(std::mem::take(&mut wave), &mut in_flight);

            while in_flight > 0 {
                let Ok(event) = event_receiver.recv() else {
                    break;
                };
                in_flight -= 1;
                match event {
                    WorkEvent::SessionFailed => {
                        session_ok = false;
                    }
                    WorkEvent::Skipped => {}
                    WorkEvent::Finished(child, declared, stage, local_alias) => {
                        if self
                            .acquisitions
                            .retain_pre_captured(child.clone())
                            .is_err()
                        {
                            continue;
                        }
                        if let (
                            Some((root_path, source_context)),
                            SourceLineage::ExternalLocal(canonical),
                        ) = (local_alias, child.lineage())
                        {
                            self.acquisitions.record_canonical_local_root(
                                root_path,
                                source_context,
                                canonical.clone(),
                            );
                        }
                        if session_ok {
                            let mut newly_discovered = Vec::new();
                            if enqueue_requests(
                                self,
                                &child,
                                &declared,
                                stage.returned(),
                                &mut seen_lexical,
                                &mut seen_bundled,
                                &mut newly_discovered,
                            ) {
                                if !newly_discovered.is_empty() {
                                    spawn_targets(newly_discovered, &mut in_flight);
                                }
                            } else {
                                session_ok = false;
                            }
                        }
                        let executed = ExecutedBuild {
                            receiving: child.clone(),
                            stage,
                            requests: Default::default(),
                            preparations: Vec::new(),
                            pre_executed: true,
                        };
                        self.pre_executed.push((child, Some(executed)));
                    }
                }
            }
            sort_and_dedup_pre_executed(&mut self.pre_executed);
            return;
        }

        while !wave.is_empty() {
            let results: Vec<_> = if wave.len() == 1 {
                let mut assembled_jobs = Vec::with_capacity(1);
                let target = wave.pop().expect("wave has one entry");
                if let PreparedTarget::Ready {
                    child,
                    execution,
                    isolated_bundled,
                    local_alias: _,
                } = prepare_in_worker(target, read_scope.clone())
                {
                    let duplicate_local = match child.lineage() {
                        SourceLineage::ExternalLocal(lineage) => {
                            !seen_canonical.insert(lineage.canonical_absolute_path().to_path_buf())
                        }
                        SourceLineage::Bundled { .. }
                        | SourceLineage::GitHub(_)
                        | SourceLineage::GitLab(_)
                        | SourceLineage::Git(_)
                        | SourceLineage::Workspace(_) => false,
                    };
                    if !duplicate_local {
                        let _ = assemble_captured(
                            self,
                            child,
                            execution,
                            isolated_bundled,
                            &mut assembled_jobs,
                        );
                    }
                }
                if assembled_jobs.is_empty() {
                    break;
                }
                let job = assembled_jobs.pop().expect("assembled_jobs has one entry");
                vec![run_job(job)]
            } else {
                let mut assembled_jobs = Vec::with_capacity(wave.len());
                let prepared_batch: Vec<PreparedTarget> = std::mem::take(&mut wave)
                    .into_par_iter()
                    .with_max_len(1)
                    .map(|target| prepare_in_worker(target, read_scope.clone()))
                    .collect();
                for prepared in prepared_batch {
                    match prepared {
                        PreparedTarget::SessionFailed => break,
                        PreparedTarget::Skipped => {}
                        PreparedTarget::Ready {
                            child,
                            execution,
                            isolated_bundled,
                            local_alias: _,
                        } => {
                            if let SourceLineage::ExternalLocal(lineage) = child.lineage()
                                && !seen_canonical
                                    .insert(lineage.canonical_absolute_path().to_path_buf())
                            {
                                continue;
                            }
                            if !assemble_captured(
                                self,
                                child,
                                execution,
                                isolated_bundled,
                                &mut assembled_jobs,
                            ) {
                                break;
                            }
                        }
                    }
                }
                if assembled_jobs.is_empty() {
                    break;
                }
                if assembled_jobs.len() == 1 {
                    let job = assembled_jobs.pop().expect("assembled_jobs has one entry");
                    vec![run_job(job)]
                } else {
                    assembled_jobs
                        .into_par_iter()
                        .with_max_len(1)
                        .map(run_job)
                        .collect()
                }
            };

            let mut next_wave = Vec::new();
            for entry in results.into_iter().flatten() {
                let (child, declared, stage) = entry;
                if self
                    .acquisitions
                    .retain_pre_captured(child.clone())
                    .is_err()
                {
                    continue;
                }
                if !enqueue_requests(
                    self,
                    &child,
                    &declared,
                    stage.returned(),
                    &mut seen_lexical,
                    &mut seen_bundled,
                    &mut next_wave,
                ) {
                    next_wave.clear();
                    break;
                }
                let executed = ExecutedBuild {
                    receiving: child.clone(),
                    stage,
                    requests: Default::default(),
                    preparations: Vec::new(),
                    pre_executed: true,
                };
                match super::search_sorted_by(&self.pre_executed, |(existing, _)| {
                    existing.cmp_source(&child)
                }) {
                    Ok(slot) => self.pre_executed[slot] = (child, Some(executed)),
                    Err(slot) => {
                        if slot == self.pre_executed.len() {
                            self.pre_executed.push((child, Some(executed)));
                        } else {
                            self.pre_executed.insert(slot, (child, Some(executed)));
                        }
                    }
                }
            }
            wave = next_wave;
        }
    }
}

/// Read-only planning services for speculative parallel pre-execution of
/// independent local-path Product dependency Builds. Any callback that needs
/// live host state fails via `PlanningServices`'s default error so the Build
/// falls back to sequential execution in exact walk order.
struct PreExecuteServices<'a> {
    acquired: &'a AcquiredBuildSource,
}

impl project_build::PlanningServices for PreExecuteServices<'_> {
    fn declared_source(
        &mut self,
        activation: &project_build::build_execution::TerminalBuildActivation,
    ) -> Result<
        Option<package_compilation::PackageCompilationInputs>,
        project_build::build_evaluation_result::CompileFailure,
    > {
        self.acquired
            .declared_source_inputs(activation)
            .map(Some)
            .map_err(|detail| {
                vec![
                    diagnostics::Diagnostic::error(detail)
                        .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                ]
                .into()
            })
    }
}

/// The invocation or the parent registration supplied these resources to this
/// occurrence. Provider admission has already matched every executable binding
/// and identified the exact peer of each reachable live datagram request.
struct StagedGrants {
    network: package_compilation::build_execution::BuildNetworkInvocation,
    program_launch: bool,
}

impl package_compilation::build_execution::RestrictedBuildGrants for StagedGrants {
    fn admits(
        &mut self,
        _site: &package_compilation::build_execution::RestrictedBuildSite,
        request: &package_compilation::build_execution::RestrictedBuildRequest,
    ) -> Result<bool, Vec<diagnostics::Diagnostic>> {
        use package_compilation::build_execution::{
            BuildNetworkInvocation, RestrictedBuildOperation,
        };
        Ok(match request.operation() {
            RestrictedBuildOperation::SendDatagram | RestrictedBuildOperation::ReceiveDatagram => {
                self.network == BuildNetworkInvocation::Granted
            }
            RestrictedBuildOperation::ProgramLaunch(_) => self.program_launch,
            // Explicit directory mappings already have per-path custody in the
            // captured filesystem. These rows request a separate real filesystem.
            RestrictedBuildOperation::ScopedFilesystemExecution
            | RestrictedBuildOperation::UnscopedFilesystemExecution => false,
        })
    }
}

struct SpeculativeLocalEntry {
    child: AcquiredBuildSource,
    declared: crate::resolution::source::DeclaredBuildSource,
    stage: project_build::ReturnedPlanningStage,
    local_alias: (
        std::path::PathBuf,
        build_consent::source_acquisition::ExternalSourceContext,
    ),
}

struct SpeculativeSuccessorConfig {
    initial_targets: Vec<(
        std::path::PathBuf,
        build_consent::source_acquisition::ExternalSourceContext,
        build_consent::source_acquisition::LocalSourceLimits,
    )>,
    seen_canonical: SeenPathSet,
    seen_lexical: SeenPathSet,
    max_packages: usize,
    reserver: crate::review::build_session::SpeculativeOccurrenceReserver,
    phase_grants: Option<crate::transaction::restricted_build::BuildPhaseGrants>,
    root_programs_worker: Option<std::path::PathBuf>,
    shared_project_core: package_compilation::source_assembly::ProjectCore,
    base_preparation: Option<project_build::SourcePreparation>,
    read_scope: Option<build_consent::source_acquisition::capture::reads::SourceReadScope>,
    diagnostic_sink: super::DiagnosticSinkGrant,
    profile: target::TargetProfile,
    staged: bool,
    timings_enabled: bool,
    has_check_log: bool,
}

impl SourceHost<'_, '_> {
    fn prepare_speculative_successor_pre_execute(
        &mut self,
        receiving: &AcquiredBuildSource,
        next_entry: &str,
    ) -> Option<SpeculativeSuccessorConfig> {
        use crate::resolution::graph::reconcile::PackageSourceClosureLimits;
        use crate::resolution::source::external_local_dependency_root;
        use build_consent::source_acquisition::SourceLineage;

        if worker_budget::current_workers() < 2
            || self.acquisitions.is_locked()
            || self.acquisitions.local_members.is_some()
            || self.active_bundled_children.has_active_frame()
            || !(self.staged || self.acquisitions.root_policies.is_empty())
        {
            return None;
        }
        let SourceLineage::ExternalLocal(lineage) = receiving.lineage() else {
            return None;
        };
        let bytes = receiving
            .source_capture()
            .tree()
            .file_bytes(Path::new(next_entry))
            .ok()?;
        let locations = extract_source_path_literals(bytes);
        if locations.is_empty() {
            return None;
        }
        self.project_core.ensure_core_captured().ok()?;
        let reserver = self.session.spawn_speculative_reserver().ok()?;
        let max_packages = PackageSourceClosureLimits::default().max_packages;
        let mut seen_canonical = SeenPathSet::default();
        let mut seen_lexical = SeenPathSet::default();
        let record_existing = |source: &AcquiredBuildSource,
                               canonical: &mut SeenPathSet,
                               lexical: &mut SeenPathSet| {
            if let SourceLineage::ExternalLocal(existing) = source.lineage() {
                let path = existing.canonical_absolute_path().to_path_buf();
                lexical.insert(normalize_lexical_path(&path));
                canonical.insert(path);
            }
        };
        record_existing(receiving, &mut seen_canonical, &mut seen_lexical);
        for active in &self.active {
            record_existing(active, &mut seen_canonical, &mut seen_lexical);
        }
        for settled in &self.settled {
            record_existing(&settled.source, &mut seen_canonical, &mut seen_lexical);
        }
        for (source, _) in &self.observed {
            record_existing(source, &mut seen_canonical, &mut seen_lexical);
        }
        for (source, stage) in &self.pre_executed {
            if stage.is_some() {
                record_existing(source, &mut seen_canonical, &mut seen_lexical);
            }
        }
        let mut initial_targets = Vec::with_capacity(locations.len());
        let limits = receiving.limits();
        let source_context = lineage.source_context();
        for location in locations {
            if seen_lexical.len() >= max_packages {
                break;
            }
            let Ok(candidate_root) =
                external_local_dependency_root(lineage.canonical_absolute_path(), &location)
            else {
                continue;
            };
            let lexical_path = normalize_lexical_path(&candidate_root);
            if !seen_lexical.insert(lexical_path) {
                continue;
            }
            initial_targets.push((candidate_root, source_context.clone(), limits));
        }
        if initial_targets.is_empty() {
            return None;
        }
        Some(SpeculativeSuccessorConfig {
            initial_targets,
            seen_canonical,
            seen_lexical,
            max_packages,
            reserver,
            phase_grants: self.acquisitions.phase_grants.clone(),
            root_programs_worker: self.root_programs.worker.clone(),
            shared_project_core: self.project_core.clone(),
            base_preparation: self.preparation.fork_catalogue().ok(),
            read_scope: build_consent::source_acquisition::capture::reads::current_scope(),
            diagnostic_sink: self.diagnostic_sink,
            profile: self.profile,
            staged: self.staged,
            timings_enabled: self.timings,
            has_check_log: self.check_log.is_some(),
        })
    }

    fn commit_speculative_pre_executed(&mut self, results: Vec<SpeculativeLocalEntry>) {
        if results.is_empty() {
            return;
        }
        for entry in results {
            if self
                .acquisitions
                .retain_pre_captured(entry.child.clone())
                .is_err()
            {
                continue;
            }
            if let build_consent::source_acquisition::SourceLineage::ExternalLocal(canonical) =
                entry.child.lineage()
            {
                self.acquisitions.record_canonical_local_root(
                    entry.local_alias.0,
                    entry.local_alias.1,
                    canonical.clone(),
                );
            }
            let executed = ExecutedBuild {
                receiving: entry.child.clone(),
                stage: entry.stage,
                requests: Default::default(),
                preparations: Vec::new(),
                pre_executed: true,
            };
            self.pre_executed.push((entry.child, Some(executed)));
        }
        sort_and_dedup_pre_executed(&mut self.pre_executed);
    }
}

fn run_speculative_local_pre_execute(
    config: SpeculativeSuccessorConfig,
) -> Vec<SpeculativeLocalEntry> {
    use crate::resolution::source::external_local_dependency_root;
    use build_consent::source_acquisition::{
        ExternalSourceContext, LocalSourceLimits, SourceLineage,
    };
    use package_compilation::build_declarations::{
        BuildDependencySource, BuildRequest, DependencyPurpose,
    };
    use std::path::PathBuf;

    struct SendSpecOnDrop {
        sender: std::sync::mpsc::Sender<Option<SpeculativeLocalEntry>>,
        event: Option<SpeculativeLocalEntry>,
    }
    impl Drop for SendSpecOnDrop {
        fn drop(&mut self) {
            let _ = self.sender.send(self.event.take());
        }
    }

    struct SpecWorkerContext {
        reserver: crate::review::build_session::SpeculativeOccurrenceReserver,
        phase_grants: Option<crate::transaction::restricted_build::BuildPhaseGrants>,
        root_programs_worker: Option<PathBuf>,
        shared_project_core: package_compilation::source_assembly::ProjectCore,
        base_preparation: Option<project_build::SourcePreparation>,
        seen_canonical: std::sync::Mutex<SeenPathSet>,
        read_scope: Option<build_consent::source_acquisition::capture::reads::SourceReadScope>,
        diagnostic_sink: super::DiagnosticSinkGrant,
        profile: target::TargetProfile,
        staged: bool,
        timings_enabled: bool,
        has_check_log: bool,
    }

    let SpeculativeSuccessorConfig {
        initial_targets,
        seen_canonical,
        mut seen_lexical,
        max_packages,
        reserver,
        phase_grants,
        root_programs_worker,
        shared_project_core,
        base_preparation,
        read_scope,
        diagnostic_sink,
        profile,
        staged,
        timings_enabled,
        has_check_log,
    } = config;

    let context = std::sync::Arc::new(SpecWorkerContext {
        reserver,
        phase_grants,
        root_programs_worker,
        shared_project_core,
        base_preparation,
        seen_canonical: std::sync::Mutex::new(seen_canonical),
        read_scope,
        diagnostic_sink,
        profile,
        staged,
        timings_enabled,
        has_check_log,
    });
    let (event_sender, event_receiver) =
        std::sync::mpsc::channel::<Option<SpeculativeLocalEntry>>();
    let mut in_flight = 0usize;
    let spawn_batch = |batch: Vec<(PathBuf, ExternalSourceContext, LocalSourceLimits)>,
                       in_flight: &mut usize| {
        for (root_path, source_context, limits) in batch {
            *in_flight += 1;
            let sender = event_sender.clone();
            let context = std::sync::Arc::clone(&context);
            worker_budget::spawn(move || {
                let mut guard = SendSpecOnDrop {
                    sender,
                    event: None,
                };
                let run = || {
                    AcquiredBuildSource::capture_local(&root_path, limits, source_context.clone())
                        .ok()
                };
                let Some(child) = (match context.read_scope.clone() {
                    Some(scope) => scope.enter(run),
                    None => run(),
                }) else {
                    return;
                };
                let SourceLineage::ExternalLocal(lineage) = child.lineage() else {
                    return;
                };
                let canonical = lineage.canonical_absolute_path().to_path_buf();
                if !context
                    .seen_canonical
                    .lock()
                    .expect("speculative canonical set lock poisoned")
                    .insert(canonical)
                {
                    return;
                }
                let Ok(reservation) = context.reserver.reserve() else {
                    return;
                };
                let Ok(mut execution) =
                    reservation.materialize_source_build_inputs(context.profile, None, true)
                else {
                    return;
                };
                match context.diagnostic_sink {
                    super::DiagnosticSinkGrant::Default => {}
                    super::DiagnosticSinkGrant::Bounded(limit) => {
                        execution.diagnostic_output_bytes = Some(limit);
                    }
                    super::DiagnosticSinkGrant::Withheld => {
                        execution.diagnostic_output_bytes = None;
                    }
                }
                execution.network = Default::default();
                execution.programs.allow = false;
                execution.programs.worker = context.root_programs_worker.clone();
                execution.programs.table = Default::default();
                if context.staged {
                    execution.restricted_grants = Some(Box::new(StagedGrants {
                        network: execution.network,
                        program_launch: execution.programs.allow,
                    }));
                } else {
                    let Ok(subject) = crate::transaction::restricted_build::dependency_subject(
                        &child,
                        DependencyPurpose::Product,
                    ) else {
                        return;
                    };
                    if let Some(mut grants) = context
                        .phase_grants
                        .clone()
                        .map(crate::review::OccurrenceBuildGrants::for_phase)
                    {
                        grants.subject = subject;
                        execution.restricted_grants = Some(Box::new(grants));
                    }
                }
                let entry = child.entry_path();
                let source = child.source_capture();
                let preparation = context
                    .base_preparation
                    .as_ref()
                    .and_then(|base| base.fork_catalogue().ok())
                    .unwrap_or_default();
                let mut worker_core = context.shared_project_core.clone();
                let Ok(stage) = project_build::prepare_in_project(
                    PlanningRequest {
                        root: &entry,
                        sources: PlanningSources::CapturedWithLibraries {
                            source,
                            libraries: Vec::new(),
                        },
                        execution,
                        artifact_only: false,
                    },
                    preparation,
                    &mut worker_core,
                    planning_timings(context.timings_enabled),
                ) else {
                    return;
                };
                let Ok(stage) =
                    project_build::interpret(stage, &mut PreExecuteServices { acquired: &child })
                else {
                    return;
                };
                if stage.returned().successor_entry().is_some() {
                    return;
                }
                if context.has_check_log && !stage.returned().captured_log().is_empty() {
                    return;
                }
                let Ok(declared) = child.declare_build(stage.returned()) else {
                    return;
                };
                if declared.require_dependency().is_err() {
                    return;
                }
                let _ = declared.source_binding();
                guard.event = Some(SpeculativeLocalEntry {
                    child,
                    declared,
                    stage,
                    local_alias: (root_path, source_context),
                });
            });
        }
    };

    spawn_batch(initial_targets, &mut in_flight);
    let mut completed = Vec::new();
    while in_flight > 0 {
        let Ok(event) = event_receiver.recv() else {
            break;
        };
        in_flight -= 1;
        let Some(entry) = event else {
            continue;
        };
        if let SourceLineage::ExternalLocal(lineage) = entry.child.lineage() {
            let mut next_ordinal = [0usize; 2];
            let mut discovered = Vec::new();
            for request in entry.stage.returned().source_requests() {
                let BuildRequest::Dependency {
                    purpose, source, ..
                } = request
                else {
                    continue;
                };
                let ordinal = &mut next_ordinal[usize::from(purpose.canonical_tag())];
                let request_ordinal = *ordinal;
                *ordinal += 1;
                if seen_lexical.len() >= max_packages {
                    break;
                }
                if *purpose != DependencyPurpose::Product
                    || entry
                        .declared
                        .has_non_empty_backing(*purpose, request_ordinal)
                {
                    continue;
                }
                if let BuildDependencySource::Path(location) = source {
                    let Ok(candidate_root) =
                        external_local_dependency_root(lineage.canonical_absolute_path(), location)
                    else {
                        continue;
                    };
                    let lexical_path = normalize_lexical_path(&candidate_root);
                    if !seen_lexical.insert(lexical_path) {
                        continue;
                    }
                    discovered.push((
                        candidate_root,
                        lineage.source_context().clone(),
                        entry.child.limits(),
                    ));
                }
            }
            if !discovered.is_empty() {
                spawn_batch(discovered, &mut in_flight);
            }
        }
        completed.push(entry);
    }
    completed
}

fn sort_and_dedup_pre_executed(
    pre_executed: &mut Vec<(AcquiredBuildSource, Option<ExecutedBuild>)>,
) {
    if pre_executed.len() <= 1 {
        return;
    }
    pre_executed.sort_by(|left, right| left.0.cmp_source(&right.0));
    let mut write_index = 0usize;
    for read_index in 0..pre_executed.len() {
        if write_index > 0
            && pre_executed[write_index - 1]
                .0
                .same_source(&pre_executed[read_index].0)
        {
            pre_executed.swap(write_index - 1, read_index);
        } else {
            if write_index != read_index {
                pre_executed.swap(write_index, read_index);
            }
            write_index += 1;
        }
    }
    pre_executed.truncate(write_index);
}

/// Scans raw Omega source bytes for `Source::Path { location: "..." }` string
/// literals while skipping comments and unrelated strings. Returned paths are
/// strictly speculative seeds for parallel pre-execution; the authoritative
/// Build execution still validates every real dependency request.
fn extract_source_path_literals(bytes: &[u8]) -> Vec<String> {
    fn skip_ws_and_comments(bytes: &[u8], mut cursor: usize) -> usize {
        while cursor < bytes.len() {
            match bytes[cursor] {
                b' ' | b'\t' | b'\r' | b'\n' => cursor += 1,
                b'/' if cursor + 1 < bytes.len() && bytes[cursor + 1] == b'/' => {
                    cursor += 2;
                    while cursor < bytes.len() && bytes[cursor] != b'\n' {
                        cursor += 1;
                    }
                }
                b'/' if cursor + 1 < bytes.len() && bytes[cursor + 1] == b'*' => {
                    cursor += 2;
                    let mut depth = 1usize;
                    while cursor + 1 < bytes.len() && depth > 0 {
                        if bytes[cursor] == b'/' && bytes[cursor + 1] == b'*' {
                            depth += 1;
                            cursor += 2;
                        } else if bytes[cursor] == b'*' && bytes[cursor + 1] == b'/' {
                            depth -= 1;
                            cursor += 2;
                        } else {
                            cursor += 1;
                        }
                    }
                    if depth > 0 {
                        return bytes.len();
                    }
                }
                _ => break,
            }
        }
        cursor
    }

    fn consume_literal(bytes: &[u8], cursor: usize, expected: &[u8]) -> Option<usize> {
        let next = skip_ws_and_comments(bytes, cursor);
        if bytes[next..].starts_with(expected) {
            Some(next + expected.len())
        } else {
            None
        }
    }

    fn consume_ident(bytes: &[u8], cursor: usize, expected: &[u8]) -> Option<usize> {
        let next = consume_literal(bytes, cursor, expected)?;
        if next < bytes.len() && (bytes[next].is_ascii_alphanumeric() || bytes[next] == b'_') {
            return None;
        }
        Some(next)
    }

    fn skip_string(bytes: &[u8], mut cursor: usize) -> usize {
        // Assumes `bytes[cursor] == b'"'`.
        cursor += 1;
        while cursor < bytes.len() {
            match bytes[cursor] {
                b'\\' => cursor = cursor.saturating_add(2),
                b'"' => return cursor + 1,
                _ => cursor += 1,
            }
        }
        bytes.len()
    }

    let mut locations = Vec::new();
    let mut cursor = 0usize;
    while cursor < bytes.len() {
        cursor = skip_ws_and_comments(bytes, cursor);
        if cursor >= bytes.len() {
            break;
        }
        if bytes[cursor] == b'"' {
            cursor = skip_string(bytes, cursor);
            continue;
        }
        let is_ident_start = bytes[cursor].is_ascii_alphabetic() || bytes[cursor] == b'_';
        if is_ident_start {
            if let Some(after_source) = consume_ident(bytes, cursor, b"Source")
                && let Some(after_colons) = consume_literal(bytes, after_source, b"::")
                && let Some(after_path) = consume_ident(bytes, after_colons, b"Path")
                && let Some(after_brace) = consume_literal(bytes, after_path, b"{")
                && let Some(after_location) = consume_ident(bytes, after_brace, b"location")
                && let Some(after_colon) = consume_literal(bytes, after_location, b":")
            {
                let str_start = skip_ws_and_comments(bytes, after_colon);
                if str_start < bytes.len() && bytes[str_start] == b'"' {
                    let str_end = skip_string(bytes, str_start);
                    if str_end > str_start + 1 && bytes[str_end - 1] == b'"' {
                        let inner = &bytes[str_start + 1..str_end - 1];
                        if !inner.contains(&b'\\')
                            && let Ok(text) = std::str::from_utf8(inner)
                            && !text.is_empty()
                        {
                            locations.push(text.to_owned());
                        }
                        cursor = str_end;
                        continue;
                    }
                }
            }
            while cursor < bytes.len()
                && (bytes[cursor].is_ascii_alphanumeric() || bytes[cursor] == b'_')
            {
                cursor += 1;
            }
            continue;
        }
        cursor += 1;
    }
    locations
}

fn normalize_lexical_path(path: &std::path::Path) -> std::path::PathBuf {
    use std::path::{Component, PathBuf};

    let mut normalized = PathBuf::with_capacity(path.as_os_str().len());
    let mut normal_depth = 0usize;
    for component in path.components() {
        match component {
            Component::Prefix(prefix) => {
                normalized.push(prefix.as_os_str());
            }
            Component::RootDir => {
                normalized.push(component.as_os_str());
            }
            Component::CurDir => {}
            Component::ParentDir => {
                if normal_depth > 0 {
                    normalized.pop();
                    normal_depth -= 1;
                } else {
                    normalized.push(component.as_os_str());
                }
            }
            Component::Normal(segment) => {
                normalized.push(segment);
                normal_depth += 1;
            }
        }
    }
    normalized
}

const SEEN_PATH_INLINE_LIMIT: usize = 16;
const EMPTY_PATH_SLOT: u32 = u32::MAX;

#[inline]
fn hash_path_bytes(path: &std::path::Path) -> usize {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for &byte in path.as_os_str().as_encoded_bytes() {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    hash as usize
}

#[derive(Default)]
struct SeenPathSet {
    entries: Vec<std::path::PathBuf>, // Insertion-ordered canonical roots; scanned linearly until > `SEEN_PATH_INLINE_LIMIT`.
    slots: Option<Box<[u32]>>, // Power-of-two open-addressed index table (sentinel `EMPTY_PATH_SLOT`), allocated on demand.
}

impl SeenPathSet {
    fn len(&self) -> usize {
        self.entries.len()
    }

    fn contains(&self, path: &std::path::Path) -> bool {
        let Some(slots) = self.slots.as_deref() else {
            return self.entries.iter().any(|existing| existing == path);
        };
        let mask = slots.len() - 1;
        let mut slot_position = hash_path_bytes(path) & mask;
        loop {
            let entry_slot = slots[slot_position];
            if entry_slot == EMPTY_PATH_SLOT {
                return false;
            }
            if self.entries[entry_slot as usize] == path {
                return true;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![EMPTY_PATH_SLOT; slot_count].into_boxed_slice();
        let mask = slot_count - 1;
        for (entry_index, path) in self.entries.iter().enumerate() {
            let entry_slot = u32::try_from(entry_index).expect("seen path index fits u32");
            assert!(
                entry_slot != EMPTY_PATH_SLOT,
                "seen path index collides with empty slot sentinel"
            );
            let mut slot_position = hash_path_bytes(path) & mask;
            while slots[slot_position] != EMPTY_PATH_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = entry_slot;
        }
        self.slots = Some(slots);
    }

    fn insert(&mut self, path: std::path::PathBuf) -> bool {
        if self.contains(&path) {
            return false;
        }
        let entry_index = self.entries.len();
        let hash = hash_path_bytes(&path);
        self.entries.push(path);
        if let Some(slots) = self.slots.as_deref_mut() {
            if self.entries.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(64);
                self.rebuild_slots(next_slot_count);
            } else {
                let entry_slot = u32::try_from(entry_index).expect("seen path index fits u32");
                assert!(
                    entry_slot != EMPTY_PATH_SLOT,
                    "seen path index collides with empty slot sentinel"
                );
                let mask = slots.len() - 1;
                let mut slot_position = hash & mask;
                while slots[slot_position] != EMPTY_PATH_SLOT {
                    slot_position = (slot_position + 1) & mask;
                }
                slots[slot_position] = entry_slot;
            }
        } else if self.entries.len() > SEEN_PATH_INLINE_LIMIT {
            self.rebuild_slots(64);
        }
        true
    }
}

#[cfg(test)]
mod seen_path_set_tests {
    use super::{SeenPathSet, extract_source_path_literals, normalize_lexical_path};

    #[test]
    fn extract_source_path_literals_skips_comments_and_captures_paths() {
        let sample = br#"
            // Source::Path { location: "ignored/comment" }
            /* Source::Path { location: "ignored/block" } */
            let s = "Source::Path { location: \"ignored/string\" }";
            let a = Source::Path { location: "../alpha" };
            let b = Source :: Path {
                /* nested /* comment */ */
                location: "sub/beta",
            };
            let c = MySource::Path { location: "ignored/prefix" };
        "#;
        assert_eq!(
            extract_source_path_literals(sample),
            vec!["../alpha".to_owned(), "sub/beta".to_owned()]
        );
    }
    use std::path::{Path, PathBuf};

    #[test]
    fn normalize_lexical_path_collapses_relative_segments_cleanly() {
        assert_eq!(
            normalize_lexical_path(Path::new("/workspace/source/app/../foundation/./arena")),
            PathBuf::from("/workspace/source/foundation/arena")
        );
        assert_eq!(
            normalize_lexical_path(Path::new("/workspace/source/a/b/../../c")),
            PathBuf::from("/workspace/source/c")
        );
    }

    #[test]
    fn seen_path_set_deduplicates_inline_and_across_rehash() {
        let mut set = SeenPathSet::default();
        for index in 0..48usize {
            let path = PathBuf::from(format!("/workspace/pkg_{index}"));
            assert!(set.insert(path.clone()));
            assert!(!set.insert(path));
        }
        assert!(set.slots.is_some());
        assert_eq!(set.len(), 48);
        for index in 0..48usize {
            let path = PathBuf::from(format!("/workspace/pkg_{index}"));
            assert!(!set.insert(path));
        }
    }
}
