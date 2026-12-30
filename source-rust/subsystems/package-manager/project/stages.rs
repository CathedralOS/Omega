// Executes a captured project's Build stages (including successor entries) sequentially.
//! Follow the returned Build entries of one captured project until it declares its final role.
use super::{BuildLibraryRequest, ExecutedBuild, SourceHost, planning_timings, services};
use crate::PackageCommandError;
use crate::resolution::source::AcquiredBuildSource;
use package_compilation::BuildSnapshotRequest;
use project_build::{PlanningRequest, PlanningSources};
use std::path::Path;

type AssemblyJob = (
    usize,
    AcquiredBuildSource,
    Option<project_build::SourcePreparation>,
    project_build::SourcePreparation,
    Result<package_compilation::BuildExecutionInputs, PackageCommandError>,
);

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
        if !declaration.backings_are_empty()
            || acquisitions.is_locked()
            || acquisitions.local_members.is_some()
        {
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
        if local && products.peek().is_some() {
            return acquisitions.local_product_wave(parent, declaration);
        }
        let mut ready = Vec::new();
        for source in std::iter::once(first).chain(products) {
            let child = match source {
                BuildDependencySource::Bundled(name) => {
                    acquisitions.acquire_bundled_package(name.as_str(), parent.limits())
                }
                BuildDependencySource::Path(_) if local => {
                    let Ok(AcquiredSourceSelection::Source(child)) = acquisitions.acquire_requests(
                        parent,
                        stage.returned().source_requests(),
                        DependencyPurpose::Product,
                        0,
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
        for _depth in self.active.len()..=limits.max_depth {
            if ready.is_empty() {
                break;
            }
            let start = self.ready_builds.len();
            self.assemble_wave(std::mem::take(&mut ready));
            // Only inspect closed, final returns. Suspensions and errors stay
            // queued until the serial resolver reaches their original edge.
            for (child, _, result) in self.ready_builds.range(start..) {
                if let Ok(std::ops::ControlFlow::Break(returned)) = result
                    && returned.returned().successor_entry().is_none()
                    && let Ok(declared) = child.declare_build(returned.returned())
                    && declared.require_dependency().is_ok()
                {
                    ready.extend(Self::discover_products(
                        self.acquisitions,
                        child,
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
        for child in ready {
            if self.find_settled_by_source(&child).is_some()
                || self.deferred.find_by_source(&child).is_some()
                || self
                    .ready_builds
                    .iter()
                    .any(|(prior, ..)| prior.same_source(&child))
                || local
                    .iter()
                    .chain(&isolated)
                    .any(|(_, prior, ..)| prior.same_source(&child))
                || self
                    .observed
                    .iter()
                    .any(|(prior, _)| prior.same_source(&child))
                || self
                    .acquisitions
                    .admit_build_descent(&self.active, &child)
                    .is_err()
            {
                continue;
            }
            let is_eligible_bundled =
                super::bundled_store::is_eligible_bundled_child(&child, &empty_backing);
            if is_eligible_bundled && super::bundled_store::has_retained_records() {
                // Skip speculative Build compilation when the in-process bundled
                // store already holds this exact package's settled record.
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
                        .is_some_and(|key| super::bundled_store::load_record(key).is_some())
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
            let queue = if is_eligible_bundled {
                &mut isolated
            } else {
                &mut local
            };
            queue.push((order, child, child_bundled_prep, preparation, execution));
        }
        let isolated_core = self.project_core.clone();
        let timings = self.timings;
        let assemble =
            |(order, child, bundled, preparation, execution): AssemblyJob,
             core: &mut package_compilation::source_assembly::ProjectCore| {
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
        self.ready_builds.extend(
            finished
                .into_iter()
                .map(|((_, child, bundled), stage)| (child, bundled, stage)),
        );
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
            self.ready_builds
                .iter()
                .position(|(child, _, _)| child.same_source(acquired))
                .and_then(|index| self.ready_builds.remove(index))
        } else {
            None
        };
        let bundled_preparation = ready
            .as_mut()
            .and_then(|(_, ready_prep, _)| ready_prep.take())
            .or(bundled_preparation);
        loop {
            let stage = if let Some((child, _, stage)) = ready.take() {
                acquired.verify_reused_capture(&child)?;
                stage?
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
                let preparation = bundled_preparation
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
