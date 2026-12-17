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
        // A store hit imports the bundled Product's handoff, never the files
        // used to evaluate its Build. Give a live evaluation the same boundary
        // so its temporary source IDs cannot shift the caller's Product IDs.
        // Successor stages must keep using the same private catalogue.
        let bundled_preparation = match dependency {
            Some((
                package_compilation::build_declarations::DependencyPurpose::Product,
                backing,
            )) if !self.keep_live_bundled_builds
                && super::bundled_store::is_eligible_bundled_child(acquired, backing) =>
            {
                Some(project_build::SourcePreparation::default())
            }
            _ => None,
        };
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
        use std::collections::BTreeSet;
        use std::path::PathBuf;
        use worker_budget::prelude::*;

        if self.acquisitions.is_locked() {
            return;
        }
        let max_packages = PackageSourceClosureLimits::default().max_packages;
        let mut seen_roots: BTreeSet<PathBuf> = BTreeSet::new();
        let record_seen = |source: &AcquiredBuildSource, seen: &mut BTreeSet<PathBuf>| {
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
        for (source, _) in &self.pre_executed {
            record_seen(source, &mut seen_roots);
        }

        let enqueue_requests =
            |requester: &AcquiredBuildSource,
             declared: &DeclaredBuildSource,
             ret: &project_build::build_execution::ReturnedBuild,
             seen: &mut BTreeSet<PathBuf>,
             out: &mut Vec<(PathBuf, ExternalSourceContext, LocalSourceLimits)>| {
                if !declared.backings_are_empty() {
                    return;
                }
                let SourceLineage::ExternalLocal(lineage) = requester.lineage() else {
                    return;
                };
                for request in ret.source_requests() {
                    if seen.len() >= max_packages {
                        break;
                    }
                    let BuildRequest::Dependency {
                        purpose: DependencyPurpose::Product,
                        source: BuildDependencySource::Path(location),
                        ..
                    } = request
                    else {
                        continue;
                    };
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

        while !wave.is_empty() {
            let captured: Vec<Option<AcquiredBuildSource>> = if wave.len() == 1 {
                let (root_path, source_context, limits) = wave.pop().expect("wave has one entry");
                vec![AcquiredBuildSource::capture_local(&root_path, limits, source_context).ok()]
            } else {
                std::mem::take(&mut wave)
                    .into_par_iter()
                    .with_max_len(1)
                    .map(|(root_path, source_context, limits)| {
                        AcquiredBuildSource::capture_local(&root_path, limits, source_context).ok()
                    })
                    .collect()
            };

            let mut assembled_jobs = Vec::with_capacity(captured.len());
            for child in captured.into_iter().flatten() {
                let Ok(mut execution) = self.session.source_build_inputs(profile, None, true)
                else {
                    break;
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
                execution.programs.worker = self.root_programs.worker.clone();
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
                        continue;
                    };
                    let previously_accepted = crate::review::OccurrenceBuildGrants::for_source(
                        &self.acquisitions.root_policies,
                        &child,
                        profile,
                        Some(DependencyPurpose::Product),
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
                        grants.subject = subject;
                        execution.restricted_grants = Some(Box::new(grants));
                    }
                }
                let entry = child.entry_path();
                let source = child.source_capture();
                let mut preparation = self.preparation.clone();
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
                    &mut self.project_core,
                    planning_timings(timings_enabled),
                ) else {
                    continue;
                };
                assembled_jobs.push((child, assembled));
            }
            if assembled_jobs.is_empty() {
                break;
            }

            let run_job = |(child, assembled): (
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
                Some((child, declared, stage))
            };

            let results: Vec<_> = if assembled_jobs.len() == 1 {
                let job = assembled_jobs.pop().expect("assembled_jobs has one entry");
                vec![run_job(job)]
            } else {
                assembled_jobs
                    .into_par_iter()
                    .with_max_len(1)
                    .map(run_job)
                    .collect()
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
                };
                self.pre_executed.push((child, executed));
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
            RestrictedBuildOperation::SendDatagram { peer }
            | RestrictedBuildOperation::ReceiveDatagram { peer } => {
                self.network == (BuildNetworkInvocation::Granted { peer: Some(*peer) })
            }
            RestrictedBuildOperation::ProgramLaunch(_) => self.program_launch,
            // Explicit directory mappings already have per-path custody in the
            // captured filesystem. These rows request a separate real filesystem.
            RestrictedBuildOperation::ScopedFilesystemExecution
            | RestrictedBuildOperation::UnscopedFilesystemExecution => false,
        })
    }
}

#[cfg(all(test, feature = "legacy-typed-trees"))]
mod parallel_local_dependency_tests {
    use crate::PackageBuildSession;
    use crate::operations::begin_local_project_preparation;
    use platform_custody::temporary_directory::TemporaryDirectory;
    use std::fs;
    use std::path::Path;
    use target::TargetProfile;

    /// Multi-wave local-path diamond dependencies resolve identically with
    /// parallel pre-execution and with one worker, and a broken dependency
    /// Build still falls back to sequential execution with the same refusal.
    #[test]
    fn parallel_local_dependency_pre_execution_matches_sequential_and_preserves_refusals() {
        let host = TargetProfile::host_if_supported().unwrap();
        let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../source/library");
        package_compilation::toolchain_library::configure(&library).unwrap();

        let temp = TemporaryDirectory::create("parallel-local-deps", false).unwrap();
        let root = temp.path();

        let leaf = root.join("leaf");
        fs::create_dir_all(&leaf).unwrap();
        fs::write(leaf.join("lib.omg"), "public data Leaf { value: u64; }\n").unwrap();
        fs::write(
            leaf.join("build.omg"),
            r#"use lib.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "leaf" };
}
"#,
        )
        .unwrap();

        for (dir_name, pkg_name, leaf_rel) in
            [("left", "left", "../leaf"), ("right", "right", "./../leaf")]
        {
            let dir = root.join(dir_name);
            fs::create_dir_all(&dir).unwrap();
            fs::write(
                dir.join("lib.omg"),
                "use {leaf}/lib.omg as leaf_lib;\npublic data Boxed { inner: |leaf_lib|::Leaf; }\n",
            )
            .unwrap();
            fs::write(
                dir.join("build.omg"),
                format!(
                    r#"use {{omega}}/build/dependency.omg;
use lib.omg;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Package {{ name: "{pkg_name}" }};
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path {{ location: "{leaf_rel}" }}));
}}
"#
                ),
            )
            .unwrap();
        }

        let app = root.join("app");
        fs::create_dir_all(&app).unwrap();
        fs::write(app.join("main.omg"), "machine main() {}\n").unwrap();
        fs::write(
            app.join("build.omg"),
            r#"use {omega}/build/dependency.omg;
use main.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "app" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "../left" }));
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "../right" }));
    Build::bind(builder, linux_x86_64::ProgramEntry, |main|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |main|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |main|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |main|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |main|::main);
}
"#,
        )
        .unwrap();

        let resolve_with_workers = |workers: usize, out: &Path| {
            let entry = app.join("build.omg");
            let pool = worker_budget::ExecutionBudget::with_workers(workers).unwrap();
            pool.run(|| {
                let preparation = begin_local_project_preparation(&entry, &[host], false)?;
                let acquired = preparation.acquire_root()?;
                let mut acquisitions = preparation.source_acquisitions()?;
                let mut session = PackageBuildSession::create(out)?;
                let result = crate::project::resolve_build_sources(
                    &mut session,
                    acquired,
                    &mut acquisitions,
                    Default::default(),
                );
                session.dispose(result)
            })
        };

        let sequential = resolve_with_workers(1, &root.join("out-seq"))
            .expect("sequential diamond resolution must succeed");
        let parallel = resolve_with_workers(4, &root.join("out-par"))
            .expect("parallel diamond resolution must succeed");
        let sorted_names = |resolved: &crate::project::ResolvedBuildSources| {
            let mut names: Vec<_> = resolved
                .closure
                .custodies()
                .iter()
                .map(|custody| custody.key().name().as_str().to_owned())
                .collect();
            names.sort_unstable();
            names
        };
        assert_eq!(
            sorted_names(&sequential.sources),
            ["app", "leaf", "left", "right"]
        );
        assert_eq!(
            sorted_names(&parallel.sources),
            sorted_names(&sequential.sources)
        );

        // Negative twin: a broken Build in wave 2 is discarded during
        // speculative pre-execution and still fails with the sequential error.
        fs::write(
            leaf.join("build.omg"),
            r#"use lib.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "leaf" };
}
"#,
        )
        .unwrap();
        let seq_error = resolve_with_workers(1, &root.join("out-seq-err"))
            .err()
            .expect("sequential resolution must refuse an Application dependency")
            .to_string();
        let par_error = resolve_with_workers(4, &root.join("out-par-err"))
            .err()
            .expect("parallel resolution must refuse an Application dependency")
            .to_string();
        assert_eq!(par_error, seq_error);
        assert!(
            par_error.contains("Build provider dependency must declare a package"),
            "{par_error}"
        );
    }
}
