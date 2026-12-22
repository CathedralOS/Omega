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
            let (libraries, inputs) =
                self.successor_inputs(&receiving, stage.returned(), requests)?;
            preparations.push((next_entry, inputs));
            let successor = stage.finish_successor(libraries)?;
            receiving.follow_successor(&successor)?;
            path = successor.path().to_owned();
            sources = PlanningSources::Successor(successor);
        }
    }

    /// Pre-execute independent local-path Product dependency Builds in parallel
    /// waves before `join_sources` settles the dependency graph in deterministic
    /// walk order. Each wave captures local directories in parallel, assembles
    /// syntax sequentially into `self.preparation` with a fresh unshared
    /// frontend pool so `SourceId` assignment stays deterministic, and runs
    /// resolution, checking, and Build interpretation across worker threads.
    /// Any Build needing live host services, a successor entry, non-empty
    /// backing, or returning an error is discarded and re-run live in order.
    pub(super) fn pre_execute_local_dependency_builds(
        &mut self,
        root: &AcquiredBuildSource,
        declaration: &crate::resolution::source::DeclaredBuildSource,
        returned: &project_build::build_execution::ReturnedBuild,
    ) {
        use crate::resolution::graph::reconcile::PackageSourceClosureLimits;
        use crate::resolution::source::{DeclaredBuildSource, external_local_dependency_root};
        use build_consent::source_acquisition::{
            ExternalLocalLineage, ExternalSourceContext, LocalSourceLimits, SourceLineage,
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
        let mut seen_roots = SeenPathSet::default();
        let record_seen = |source: &AcquiredBuildSource, seen: &mut SeenPathSet| {
            if let SourceLineage::ExternalLocal(lineage) = source.lineage() {
                seen.insert(lineage.canonical_absolute_path().to_path_buf());
            }
        };
        record_seen(root, &mut seen_roots);
        for active in &self.active {
            record_seen(active, &mut seen_roots);
        }
        for settled in &self.settled {
            record_seen(&settled.source, &mut seen_roots);
        }
        for (source, _) in &self.observed {
            record_seen(source, &mut seen_roots);
        }
        for (source, stage) in &self.pre_executed {
            if stage.is_some() {
                record_seen(source, &mut seen_roots);
            }
        }

        let enqueue_requests =
            |requester: &AcquiredBuildSource,
             declared: &DeclaredBuildSource,
             ret: &project_build::build_execution::ReturnedBuild,
             seen: &mut SeenPathSet,
             out: &mut Vec<(PathBuf, ExternalSourceContext, LocalSourceLimits)>| {
                let SourceLineage::ExternalLocal(lineage) = requester.lineage() else {
                    return;
                };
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
                    if seen.len() >= max_packages {
                        break;
                    }
                    if *purpose != DependencyPurpose::Product {
                        continue;
                    }
                    let BuildDependencySource::Path(location) = source else {
                        continue;
                    };
                    // Skip only the specific dependency registration that carries
                    // a non-empty backing (such as a frozen successor library or
                    // delegated resources); sibling local-path Product requests
                    // remain eligible for parallel pre-execution.
                    if declared.has_non_empty_backing(*purpose, request_ordinal) {
                        continue;
                    }
                    let Ok(candidate_root) =
                        external_local_dependency_root(lineage.canonical_absolute_path(), location)
                    else {
                        continue;
                    };
                    let Ok(canonical_lineage) = ExternalLocalLineage::canonicalize(
                        &candidate_root,
                        lineage.source_context().clone(),
                    ) else {
                        continue;
                    };
                    let canonical_path = canonical_lineage.canonical_absolute_path().to_path_buf();
                    if !seen.insert(canonical_path) {
                        continue;
                    }
                    out.push((
                        candidate_root,
                        lineage.source_context().clone(),
                        requester.limits(),
                    ));
                }
            };

        let mut wave = Vec::new();
        enqueue_requests(root, declaration, returned, &mut seen_roots, &mut wave);
        if wave.is_empty() {
            return;
        }

        let staged = self.staged;
        let profile = self.profile;
        let timings_enabled = self.timings;
        let diagnostic_sink = self.diagnostic_sink;
        let has_check_log = self.check_log.is_some();

        let assemble_captured = |host: &mut Self,
                                 child: AcquiredBuildSource,
                                 assembled_jobs: &mut Vec<(
            AcquiredBuildSource,
            project_build::AssembledPlanningStage,
        )>|
         -> bool {
            let Ok(mut execution) = host.session.source_build_inputs(profile, None, true) else {
                return false;
            };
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
            let mut preparation = host.preparation.clone();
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

        let read_scope = build_consent::source_acquisition::capture::reads::current_scope();
        let capture_in_worker = |root_path: PathBuf,
                                 limits: LocalSourceLimits,
                                 source_context: ExternalSourceContext,
                                 scope: Option<
            build_consent::source_acquisition::capture::reads::SourceReadScope,
        >| {
            let run =
                || AcquiredBuildSource::capture_local(&root_path, limits, source_context).ok();
            match scope {
                Some(scope) => scope.enter(run),
                None => run(),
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

        if worker_budget::on_budget_worker() && worker_budget::current_workers() >= 4 {
            // Continuous event-driven pipeline: overlap filesystem capture,
            // sequential source-ID assembly, Build execution, and transitive
            // child discovery across all dependency depths without wave barriers.
            enum WorkEvent {
                Captured(Option<AcquiredBuildSource>),
                Finished(
                    Option<(
                        AcquiredBuildSource,
                        DeclaredBuildSource,
                        project_build::ReturnedPlanningStage,
                    )>,
                ),
            }

            let (event_sender, event_receiver) = std::sync::mpsc::channel::<WorkEvent>();
            let mut in_flight_captures = 0usize;
            let mut in_flight_runs = 0usize;
            let mut session_ok = true;
            let mut assembled_slot = Vec::with_capacity(1);

            let spawn_captures =
                |batch: Vec<(PathBuf, ExternalSourceContext, LocalSourceLimits)>,
                 in_flight: &mut usize| {
                    for (root_path, source_context, limits) in batch {
                        *in_flight += 1;
                        let sender = event_sender.clone();
                        let worker_scope = read_scope.clone();
                        worker_budget::spawn(move || {
                            let child =
                                capture_in_worker(root_path, limits, source_context, worker_scope);
                            let _ = sender.send(WorkEvent::Captured(child));
                        });
                    }
                };

            spawn_captures(std::mem::take(&mut wave), &mut in_flight_captures);

            while in_flight_captures > 0 || in_flight_runs > 0 {
                let Ok(event) = event_receiver.recv() else {
                    break;
                };
                match event {
                    WorkEvent::Captured(child) => {
                        in_flight_captures -= 1;
                        if session_ok && let Some(child) = child {
                            assembled_slot.clear();
                            if !assemble_captured(self, child, &mut assembled_slot) {
                                session_ok = false;
                            } else if let Some(job) = assembled_slot.pop() {
                                in_flight_runs += 1;
                                let sender = event_sender.clone();
                                worker_budget::spawn(move || {
                                    let _ = sender.send(WorkEvent::Finished(run_job(job)));
                                });
                            }
                        }
                    }
                    WorkEvent::Finished(outcome) => {
                        in_flight_runs -= 1;
                        if let Some((child, declared, stage)) = outcome {
                            if self
                                .acquisitions
                                .retain_pre_captured(child.clone())
                                .is_err()
                            {
                                continue;
                            }
                            if session_ok {
                                let mut newly_discovered = Vec::new();
                                enqueue_requests(
                                    &child,
                                    &declared,
                                    stage.returned(),
                                    &mut seen_roots,
                                    &mut newly_discovered,
                                );
                                if !newly_discovered.is_empty() {
                                    spawn_captures(newly_discovered, &mut in_flight_captures);
                                }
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
                    }
                }
            }
            return;
        }

        while !wave.is_empty() {
            let results: Vec<_> = if wave.len() == 1 {
                let mut assembled_jobs = Vec::with_capacity(1);
                let (root_path, source_context, limits) = wave.pop().expect("wave has one entry");
                if let Some(child) =
                    capture_in_worker(root_path, limits, source_context, read_scope.clone())
                {
                    let _ = assemble_captured(self, child, &mut assembled_jobs);
                }
                if assembled_jobs.is_empty() {
                    break;
                }
                let job = assembled_jobs.pop().expect("assembled_jobs has one entry");
                vec![run_job(job)]
            } else {
                let mut assembled_jobs = Vec::with_capacity(wave.len());
                let captured: Vec<Option<AcquiredBuildSource>> = std::mem::take(&mut wave)
                    .into_par_iter()
                    .with_max_len(1)
                    .map(|(root_path, source_context, limits)| {
                        capture_in_worker(root_path, limits, source_context, read_scope.clone())
                    })
                    .collect();
                for child in captured.into_iter().flatten() {
                    if !assemble_captured(self, child, &mut assembled_jobs) {
                        break;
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
                enqueue_requests(
                    &child,
                    &declared,
                    stage.returned(),
                    &mut seen_roots,
                    &mut next_wave,
                );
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
    use super::SeenPathSet;
    use std::path::PathBuf;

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
