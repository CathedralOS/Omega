// Executes a captured project's Build stages (including successor entries) sequentially.
//! Follow the returned Build entries of one captured project until it declares its final role.
use super::{BuildLibraryRequest, ExecutedBuild, SourceHost, planning_timings, services};
use crate::PackageCommandError;
use crate::resolution::source::AcquiredBuildSource;
use package_compilation::BuildSnapshotRequest;
use project_build::{PlanningRequest, PlanningSources};
use std::path::Path;

const EMPTY_SOURCE_SLOT: u32 = u32::MAX;
const SOURCE_INDEX_INLINE_LIMIT: usize = 16;

pub(super) type ReadyBuildStage = Result<
    std::ops::ControlFlow<
        project_build::ReturnedPlanningStage,
        project_build::PreparedPlanningStage,
    >,
    PackageCommandError,
>;

pub(super) struct ReadyBuildEntry {
    pub(super) source: AcquiredBuildSource,
    pub(super) preparation: Option<project_build::SourcePreparation>,
    pub(super) stage: ReadyBuildStage,
    pub(super) wave_expanded: bool,
}

/// Append-only queue of speculatively assembled dependency Builds with an O(1)
/// open-addressed source index for deduplication and tombstone-based removal.
#[derive(Default)]
pub(super) struct ReadyBuildQueue {
    entries: Vec<Option<ReadyBuildEntry>>,
    by_source_slots: Option<Box<[u32]>>,
    live_count: usize,
    occupied_slots: usize,
}

impl ReadyBuildQueue {
    pub(super) fn len(&self) -> usize {
        self.entries.len()
    }

    pub(super) fn clear(&mut self) {
        self.entries.clear();
        self.by_source_slots = None;
        self.live_count = 0;
        self.occupied_slots = 0;
    }

    fn find_entry_index(&self, source: &AcquiredBuildSource) -> Option<usize> {
        if self.live_count == 0 {
            return None;
        }
        if let Some(slots) = self.by_source_slots.as_deref() {
            let mask = slots.len() - 1;
            let mut slot_position = source.source_hash() & mask;
            loop {
                let entry_slot = slots[slot_position];
                if entry_slot == EMPTY_SOURCE_SLOT {
                    return None;
                }
                let entry_index = entry_slot as usize;
                if let Some(entry) = &self.entries[entry_index]
                    && entry.source.same_source(source)
                {
                    return Some(entry_index);
                }
                slot_position = (slot_position + 1) & mask;
            }
        }
        self.entries.iter().position(|slot| {
            slot.as_ref()
                .is_some_and(|entry| entry.source.same_source(source))
        })
    }

    pub(super) fn contains_source(&self, source: &AcquiredBuildSource) -> bool {
        self.find_entry_index(source).is_some()
    }

    pub(super) fn take_by_source(
        &mut self,
        source: &AcquiredBuildSource,
    ) -> Option<ReadyBuildEntry> {
        let entry_index = self.find_entry_index(source)?;
        let entry = self.entries[entry_index].take()?;
        self.live_count -= 1;
        Some(entry)
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![EMPTY_SOURCE_SLOT; slot_count].into_boxed_slice();
        let mask = slot_count - 1;
        let mut occupied = 0usize;
        for (entry_index, slot) in self.entries.iter().enumerate() {
            let Some(entry) = slot else {
                continue;
            };
            let entry_slot = u32::try_from(entry_index).expect("ready build index fits u32");
            assert!(
                entry_slot != EMPTY_SOURCE_SLOT,
                "ready build index collides with empty slot sentinel"
            );
            let mut slot_position = entry.source.source_hash() & mask;
            while slots[slot_position] != EMPTY_SOURCE_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = entry_slot;
            occupied += 1;
        }
        self.by_source_slots = Some(slots);
        self.occupied_slots = occupied;
    }

    pub(super) fn push(&mut self, entry: ReadyBuildEntry) {
        let entry_index = self.entries.len();
        let source_hash = entry.source.source_hash();
        self.entries.push(Some(entry));
        self.live_count += 1;
        if let Some(slots) = self.by_source_slots.as_deref_mut() {
            if (self.occupied_slots + 1) * 2 >= slots.len() {
                let next_slot_count = (self.live_count * 2).next_power_of_two().max(64);
                self.rebuild_slots(next_slot_count);
            } else {
                let entry_slot = u32::try_from(entry_index).expect("ready build index fits u32");
                assert!(
                    entry_slot != EMPTY_SOURCE_SLOT,
                    "ready build index collides with empty slot sentinel"
                );
                let mask = slots.len() - 1;
                let mut slot_position = source_hash & mask;
                while slots[slot_position] != EMPTY_SOURCE_SLOT {
                    slot_position = (slot_position + 1) & mask;
                }
                slots[slot_position] = entry_slot;
                self.occupied_slots += 1;
            }
        } else if self.entries.len() > SOURCE_INDEX_INLINE_LIMIT {
            let next_slot_count = (self.live_count * 2).next_power_of_two().max(64);
            self.rebuild_slots(next_slot_count);
        }
    }

    pub(super) fn entries_mut_from(&mut self, start: usize) -> &mut [Option<ReadyBuildEntry>] {
        &mut self.entries[start..]
    }
}

/// Workspace member Builds observed during catalog discovery, indexed by source
/// for O(1) deduplication and O(1) takeover during member selection.
#[derive(Default)]
pub(super) struct ObservedBuilds {
    entries: Vec<Option<(AcquiredBuildSource, ExecutedBuild)>>,
    by_source_slots: Option<Box<[u32]>>,
    live_count: usize,
    occupied_slots: usize,
}

impl ObservedBuilds {
    fn find_entry_index(&self, source: &AcquiredBuildSource) -> Option<usize> {
        if self.live_count == 0 {
            return None;
        }
        if let Some(slots) = self.by_source_slots.as_deref() {
            let mask = slots.len() - 1;
            let mut slot_position = source.source_hash() & mask;
            loop {
                let entry_slot = slots[slot_position];
                if entry_slot == EMPTY_SOURCE_SLOT {
                    return None;
                }
                let entry_index = entry_slot as usize;
                if let Some((prior, _)) = &self.entries[entry_index]
                    && prior.same_source(source)
                {
                    return Some(entry_index);
                }
                slot_position = (slot_position + 1) & mask;
            }
        }
        self.entries.iter().position(|slot| {
            slot.as_ref()
                .is_some_and(|(prior, _)| prior.same_source(source))
        })
    }

    pub(super) fn contains_source(&self, source: &AcquiredBuildSource) -> bool {
        self.find_entry_index(source).is_some()
    }

    pub(super) fn take_by_source(
        &mut self,
        source: &AcquiredBuildSource,
    ) -> Option<(AcquiredBuildSource, ExecutedBuild)> {
        let entry_index = self.find_entry_index(source)?;
        let entry = self.entries[entry_index].take()?;
        self.live_count -= 1;
        Some(entry)
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![EMPTY_SOURCE_SLOT; slot_count].into_boxed_slice();
        let mask = slot_count - 1;
        let mut occupied = 0usize;
        for (entry_index, slot) in self.entries.iter().enumerate() {
            let Some((prior, _)) = slot else {
                continue;
            };
            let entry_slot = u32::try_from(entry_index).expect("observed build index fits u32");
            assert!(
                entry_slot != EMPTY_SOURCE_SLOT,
                "observed build index collides with empty slot sentinel"
            );
            let mut slot_position = prior.source_hash() & mask;
            while slots[slot_position] != EMPTY_SOURCE_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = entry_slot;
            occupied += 1;
        }
        self.by_source_slots = Some(slots);
        self.occupied_slots = occupied;
    }

    pub(super) fn push(&mut self, source: AcquiredBuildSource, build: ExecutedBuild) {
        let entry_index = self.entries.len();
        let source_hash = source.source_hash();
        self.entries.push(Some((source, build)));
        self.live_count += 1;
        if let Some(slots) = self.by_source_slots.as_deref_mut() {
            if (self.occupied_slots + 1) * 2 >= slots.len() {
                let next_slot_count = (self.live_count * 2).next_power_of_two().max(64);
                self.rebuild_slots(next_slot_count);
            } else {
                let entry_slot = u32::try_from(entry_index).expect("observed build index fits u32");
                assert!(
                    entry_slot != EMPTY_SOURCE_SLOT,
                    "observed build index collides with empty slot sentinel"
                );
                let mask = slots.len() - 1;
                let mut slot_position = source_hash & mask;
                while slots[slot_position] != EMPTY_SOURCE_SLOT {
                    slot_position = (slot_position + 1) & mask;
                }
                slots[slot_position] = entry_slot;
                self.occupied_slots += 1;
            }
        } else if self.entries.len() > SOURCE_INDEX_INLINE_LIMIT {
            let next_slot_count = (self.live_count * 2).next_power_of_two().max(64);
            self.rebuild_slots(next_slot_count);
        }
    }
}

/// Wave-local open-addressed deduplication index over queued `AssemblyJob`s.
#[derive(Default)]
struct WaveSeenSources {
    slots: Option<Box<[u32]>>,
}

impl WaveSeenSources {
    fn contains(&self, jobs: &[AssemblyJob], source: &AcquiredBuildSource) -> bool {
        if let Some(slots) = self.slots.as_deref() {
            let mask = slots.len() - 1;
            let mut slot_position = source.source_hash() & mask;
            loop {
                let job_slot = slots[slot_position];
                if job_slot == EMPTY_SOURCE_SLOT {
                    return false;
                }
                if jobs[job_slot as usize].source.same_source(source) {
                    return true;
                }
                slot_position = (slot_position + 1) & mask;
            }
        }
        jobs.iter().any(|job| job.source.same_source(source))
    }

    fn rebuild(&mut self, jobs: &[AssemblyJob], slot_count: usize) {
        let mut slots = vec![EMPTY_SOURCE_SLOT; slot_count].into_boxed_slice();
        let mask = slot_count - 1;
        for (job_index, job) in jobs.iter().enumerate() {
            let job_slot = u32::try_from(job_index).expect("wave job index fits u32");
            assert!(
                job_slot != EMPTY_SOURCE_SLOT,
                "wave job index collides with empty slot sentinel"
            );
            let mut slot_position = job.source.source_hash() & mask;
            while slots[slot_position] != EMPTY_SOURCE_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = job_slot;
        }
        self.slots = Some(slots);
    }

    fn insert(&mut self, jobs: &[AssemblyJob], job_index: usize) {
        if let Some(slots) = self.slots.as_deref_mut() {
            if jobs.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(64);
                self.rebuild(jobs, next_slot_count);
            } else {
                let job_slot = u32::try_from(job_index).expect("wave job index fits u32");
                assert!(
                    job_slot != EMPTY_SOURCE_SLOT,
                    "wave job index collides with empty slot sentinel"
                );
                let mask = slots.len() - 1;
                let mut slot_position = jobs[job_index].source.source_hash() & mask;
                while slots[slot_position] != EMPTY_SOURCE_SLOT {
                    slot_position = (slot_position + 1) & mask;
                }
                slots[slot_position] = job_slot;
            }
        } else if jobs.len() > SOURCE_INDEX_INLINE_LIMIT {
            self.rebuild(jobs, 64);
        }
    }
}

struct AssemblyJob {
    order: usize,
    source: AcquiredBuildSource,
    bundled: Option<project_build::SourcePreparation>,
    preparation: project_build::SourcePreparation,
    execution: Result<package_compilation::BuildExecutionInputs, PackageCommandError>,
}

impl SourceHost<'_, '_> {
    // Use the batch capture path for local siblings. A single local request
    // can join a wider frontier from other parents. Bundled parents can also
    // issue bundled requests, but cannot supply a local path base.
    fn discover_products(
        acquisitions: &mut super::BuildSourceAcquisitions<'_>,
        parent: &AcquiredBuildSource,
        declaration: &super::DeclaredBuildSource,
        stage: &project_build::ReturnedPlanningStage,
    ) -> Vec<AcquiredBuildSource> {
        use crate::resolution::source::AcquiredSourceSelection;
        use build_consent::source_acquisition::SourceLineage;
        use package_compilation::build_declarations::{
            BuildDependencySource, BuildRequest, DependencyPurpose,
        };
        if acquisitions.is_locked() || acquisitions.local_members.is_some() {
            return Vec::new();
        }
        let local = matches!(parent.lineage(), SourceLineage::ExternalLocal(_));
        if !local && !matches!(parent.lineage(), SourceLineage::Bundled { .. }) {
            return Vec::new();
        }
        let products = stage.returned().source_requests().filter_map(|request| {
            if let BuildRequest::Dependency {
                purpose: DependencyPurpose::Product,
                source,
                ..
            } = request
            {
                Some(source)
            } else {
                None
            }
        });
        let mut products = products.peekable();
        let Some(first) = products.next() else {
            return Vec::new();
        };
        if local && declaration.backings_are_empty() && products.peek().is_some() {
            return acquisitions.local_product_wave(parent, declaration);
        }
        let mut ready = Vec::new();
        for (ordinal, source) in std::iter::once(first).chain(products).enumerate() {
            if declaration
                .backing_for(DependencyPurpose::Product, ordinal)
                .is_some_and(|backing| !super::bundled_store::backing_is_empty(backing))
            {
                continue;
            }
            let child = match source {
                BuildDependencySource::Bundled(name) => {
                    acquisitions.acquire_bundled_package(name.as_str(), parent.limits())
                }
                BuildDependencySource::Path(_) if local => {
                    let Ok(AcquiredSourceSelection::Source(child)) = acquisitions.acquire_requests(
                        parent,
                        stage.returned().source_requests(),
                        DependencyPurpose::Product,
                        ordinal,
                    ) else {
                        break;
                    };
                    Ok(child)
                }
                BuildDependencySource::Path(_) | BuildDependencySource::Git { .. } => continue,
            };
            // Leave acquisition failures to the ordered request walk.
            let Ok(child) = child else { break };
            ready.push(child);
        }
        ready
    }

    pub(super) fn prepare_local_wave(
        &mut self,
        root: &AcquiredBuildSource,
        declaration: &super::DeclaredBuildSource,
        stage: &project_build::ReturnedPlanningStage,
    ) {
        let mut ready = Self::discover_products(self.acquisitions, root, declaration, stage);
        let limits = crate::resolution::graph::reconcile::PackageSourceClosureLimits::default();
        for depth in self.active.len()..=limits.max_depth {
            if ready.is_empty() {
                break;
            }
            let start = self.ready_builds.len();
            self.assemble_wave(std::mem::take(&mut ready));
            if depth == limits.max_depth {
                break;
            }
            // Only inspect closed, final returns. Suspensions and errors stay
            // queued until the serial resolver reaches their original edge.
            for entry in self
                .ready_builds
                .entries_mut_from(start)
                .iter_mut()
                .flatten()
            {
                if let Ok(std::ops::ControlFlow::Break(returned)) = &entry.stage
                    && returned.returned().successor_entry().is_none()
                    && let Ok(declared) = entry.source.declare_build(returned.returned())
                    && declared.require_dependency().is_ok()
                {
                    entry.wave_expanded = true;
                    ready.extend(Self::discover_products(
                        self.acquisitions,
                        &entry.source,
                        &declared,
                        returned,
                    ));
                }
            }
        }
    }

    // Reserve staging directories and assign local source IDs in walk order.
    fn assemble_wave(&mut self, ready: Vec<AcquiredBuildSource>) {
        let empty_backing = project_build::build_execution::DependencyBacking::default();
        let mut local: Vec<AssemblyJob> = Vec::new();
        let mut isolated: Vec<AssemblyJob> = Vec::new();
        let mut local_seen = WaveSeenSources::default();
        let mut isolated_seen = WaveSeenSources::default();
        for child in ready {
            if self.find_settled_by_source(&child).is_some()
                || self.deferred.find_by_source(&child).is_some()
                || self.ready_builds.contains_source(&child)
                || local_seen.contains(&local, &child)
                || isolated_seen.contains(&isolated, &child)
                || self.observed.contains_source(&child)
                || self
                    .acquisitions
                    .admit_build_descent(&self.active, &child)
                    .is_err()
            {
                continue;
            }
            let is_eligible_bundled =
                super::bundled_store::is_eligible_bundled_child(&child, &empty_backing);
            if is_eligible_bundled && self.session.bundled.has_builds() {
                // Skip speculative work when this session already settled the exact Build.
                let already_stored = self.toolchain_identity().ok().is_some_and(
                    |(toolchain_identity, toolchain_root)| {
                        super::bundled_store::compute_bundled_store_key(
                            &child,
                            super::DependencyPurpose::Product,
                            self.profile,
                            self.profile,
                            &self.target_profiles,
                            self.staged,
                            &toolchain_identity,
                            &toolchain_root,
                            &empty_backing,
                        )
                        .is_some_and(|key| self.session.bundled.build(&key).is_some())
                    },
                );
                if already_stored {
                    continue;
                }
            }
            let child_bundled_prep =
                is_eligible_bundled.then(|| self.preparation.with_shared_parsed_table());
            let preparation = child_bundled_prep
                .clone()
                .unwrap_or_else(|| self.preparation.clone());
            let execution = self.execution_inputs(
                &child,
                Some((super::DependencyPurpose::Product, &empty_backing)),
                None,
            );
            let order = local.len() + isolated.len();
            let job = AssemblyJob {
                order,
                source: child,
                bundled: child_bundled_prep,
                preparation,
                execution,
            };
            if is_eligible_bundled {
                isolated.push(job);
                isolated_seen.insert(&isolated, isolated.len() - 1);
            } else {
                local.push(job);
                local_seen.insert(&local, local.len() - 1);
            }
        }
        let isolated_core = self.project_core.clone();
        let timings = self.timings;
        let assemble =
            |job: AssemblyJob, core: &mut package_compilation::source_assembly::ProjectCore| {
                let AssemblyJob {
                    order,
                    source: child,
                    bundled,
                    preparation,
                    execution,
                } = job;
                let stage = execution.and_then(|execution| {
                    Ok(project_build::assemble_in_project(
                        PlanningRequest {
                            root: &child.entry_path(),
                            sources: PlanningSources::CapturedWithLibraries {
                                source: child.source_capture(),
                                libraries: Vec::new(),
                            },
                            execution,
                            artifact_only: false,
                        },
                        preparation,
                        core,
                        planning_timings(timings),
                    )?)
                });
                let queries = bundled
                    .as_ref()
                    .map(|_| services::CapturedQueries(child.clone()));
                ((order, child, bundled), queries, stage)
            };
        let (mut finished, bundled) = project_build::SourcePreparation::join_build_work(
            || {
                let jobs = local
                    .into_iter()
                    .map(|job| assemble(job, &mut self.project_core))
                    .collect();
                project_build::finish_assembled_wave(jobs)
            },
            || {
                let jobs = project_build::map_dependency_wave(isolated, |job| {
                    assemble(job, &mut isolated_core.clone())
                });
                project_build::finish_assembled_wave(jobs)
            },
        );
        finished.extend(bundled);
        finished.sort_unstable_by_key(|((order, ..), _)| *order);
        for ((_, source, preparation), stage) in finished {
            self.ready_builds.push(ReadyBuildEntry {
                source,
                preparation,
                stage,
                wave_expanded: false,
            });
        }
    }

    fn execution_inputs(
        &mut self,
        acquired: &AcquiredBuildSource,
        dependency: Option<(
            super::DependencyPurpose,
            &project_build::build_execution::DependencyBacking,
        )>,
        child_snapshot: Option<BuildSnapshotRequest>,
    ) -> Result<package_compilation::BuildExecutionInputs, PackageCommandError> {
        let subject = dependency
            .filter(|_| !self.staged)
            .map(|(purpose, _)| {
                crate::transaction::restricted_build::dependency_subject(acquired, purpose)
            })
            .transpose()?;
        let mut execution =
            self.session
                .source_build_inputs(self.profile, child_snapshot, dependency.is_some())?;
        execution.stdlib_reuse = self.stdlib_reuse;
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
        Ok(execution)
    }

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
        let mut receiving = acquired.clone();
        let source = acquired.source_capture();
        let mut sources = PlanningSources::CapturedWithLibraries {
            source,
            libraries: self.supplied_libraries(acquired, supplied)?,
        };
        let mut path = entry.to_path_buf();
        let mut preparations = Vec::new();
        // The store key is independent of the caller's source IDs and checked float catalog.
        // Start every eligible Build with isolated source IDs and float catalog,
        // including live review and lazy materialization, so prior imports cannot
        // change its Psi fingerprint, while sharing only the immutable content-
        // addressed parsed-unit table. Successor stages share that same catalogue.
        let bundled_preparation = dependency
            .filter(|(_, backing)| {
                super::bundled_store::is_eligible_bundled_child(acquired, backing)
            })
            .map(|_| self.preparation.with_shared_parsed_table());
        let mut ready = if supplied.is_empty()
            && snapshot.is_none()
            && dependency.is_some_and(|(purpose, backing)| {
                purpose == super::DependencyPurpose::Product
                    && super::bundled_store::backing_is_empty(backing)
            }) {
            self.ready_builds.take_by_source(acquired)
        } else {
            None
        };
        let mut ready_wave_expanded = ready.as_ref().is_some_and(|entry| entry.wave_expanded);
        let child_preparation = ready
            .as_mut()
            .and_then(|entry| entry.preparation.take())
            .or(bundled_preparation);
        loop {
            let stage = if let Some(entry) = ready.take() {
                acquired.verify_reused_capture(&entry.source)?;
                entry.stage?
            } else {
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
                let execution = self.execution_inputs(acquired, dependency, child_snapshot)?;
                let preparation = child_preparation
                    .as_ref()
                    .unwrap_or(&self.preparation)
                    .clone();
                std::ops::ControlFlow::Continue(project_build::prepare_in_project(
                    PlanningRequest {
                        root: &path,
                        sources,
                        execution,
                        artifact_only: false,
                    },
                    preparation,
                    &mut self.project_core,
                    planning_timings(self.timings),
                )?)
            };
            let mut requests = Default::default();
            let stage = match stage {
                std::ops::ControlFlow::Break(returned) => returned,
                std::ops::ControlFlow::Continue(prepared) => project_build::interpret(
                    prepared,
                    &mut services::SourceServices {
                        host: self,
                        acquired: &receiving,
                        requests: &mut requests,
                    },
                )?,
            };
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
                    wave_expanded: ready_wave_expanded,
                });
            };
            ready_wave_expanded = false;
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
}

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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::resolution::source::AcquiredBuildSource;
    use platform_custody::temporary_directory::TemporaryDirectory;

    fn captured_source(root: &Path, name: &str) -> AcquiredBuildSource {
        let dir = root.join(name);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join("build.omg"),
            format!(
                r#"machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Package {{ name: "{name}" }};
}}"#
            ),
        )
        .unwrap();
        AcquiredBuildSource::capture_local(
            &dir,
            Default::default(),
            build_consent::source_acquisition::ExternalSourceContext::derive(b"ready-queue-index"),
        )
        .unwrap()
    }

    #[test]
    fn ready_build_queue_handles_open_addressing_tombstones_and_rehash() {
        let scratch = TemporaryDirectory::create("ready-queue-index", false).unwrap();
        let mut queue = ReadyBuildQueue::default();
        let mut sources = Vec::new();
        for index in 0..40usize {
            let source = captured_source(scratch.path(), &format!("pkg_{index}"));
            queue.push(ReadyBuildEntry {
                source: source.clone(),
                preparation: None,
                stage: Err(format!("marker-{index}").into()),
                wave_expanded: index % 2 == 0,
            });
            sources.push(source);
        }
        assert_eq!(queue.len(), 40);
        for source in &sources {
            assert!(queue.contains_source(source));
        }
        // Take all even entries first so open-addressed slots contain tombstones.
        for index in (0..40usize).step_by(2) {
            let entry = queue
                .take_by_source(&sources[index])
                .expect("present even source");
            assert!(entry.wave_expanded);
            assert!(!queue.contains_source(&sources[index]));
            assert!(queue.take_by_source(&sources[index]).is_none());
        }
        // Every remaining odd entry must remain reachable past tombstones.
        for index in (1..40usize).step_by(2) {
            assert!(queue.contains_source(&sources[index]));
        }
        // Push 24 more entries to trigger rehash compaction over tombstones.
        for index in 40..64usize {
            let source = captured_source(scratch.path(), &format!("pkg_{index}"));
            queue.push(ReadyBuildEntry {
                source: source.clone(),
                preparation: None,
                stage: Err(format!("marker-{index}").into()),
                wave_expanded: false,
            });
            sources.push(source);
        }
        for index in (1..40usize).step_by(2) {
            let entry = queue
                .take_by_source(&sources[index])
                .expect("odd source survived rehash");
            assert!(!entry.wave_expanded);
        }
        for source in &sources[40..64] {
            assert!(queue.take_by_source(source).is_some());
        }
        assert!(queue.take_by_source(&sources[0]).is_none());
    }
}
