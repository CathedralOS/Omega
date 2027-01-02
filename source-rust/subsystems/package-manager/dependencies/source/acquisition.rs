// We acquire immutable sources and bind the declarations their `Build`
// invocations execute. Package policy selects pins and offline behavior before
// execution, and the first acquisition freezes a selector for the operation so
// reuse never re-runs Git or recaptures a source whose `Build` already
// returned. Retaining a source always selects cache coordinates from this
// acquisition owner, and `capture_staged` captures proposed bytes without
// changing the original package lineage or the base used by relative dependency
// requests.

use super::build_resolution::{BuildSourceAcquisition, PendingBuildSource};
use crate::declarations::dependencies::read::{DependencySourceRequest, PackageSelection};
use crate::resolution::graph::{
    CanonicalSourceClosureSubject, GitResolutionOptions, admit_locked_build_activation,
    admit_locked_source_request,
};
use build_consent::source_acquisition::{GitSourceRequest, SourceResolver};

use super::{DeclaredBuildSource, GitPackageSourceRequest, PackageSourceCustody};
use crate::declarations::PackageKey;
use crate::declarations::dependencies::read::DependencyProjections;
use crate::resolution::graph::PackageRootSourceRequest;
use crate::resolution::graph::admit_locked_issued_source_request;
use crate::resolution::graph::reconcile::PackageSourceClosureLimits;
use build_consent::source_acquisition::local::operations::capture_local_source_input;
use build_consent::source_acquisition::local::resolution_observations::CapturedLocalSource;
use build_consent::source_acquisition::{
    ExternalLocalLineage, ExternalSourceContext, GitCommitId, GitTreeId, ImmutableSourceResolution,
    LocalSourceLimits, ResolvedGitSource, SourceContentDigest, SourceLineage,
};
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// Source custody shared by independent check subjects in one local workspace invocation.
/// Only an authored dependency request can install a member in a subject's own graph.
pub(crate) struct LocalWorkspaceMembers {
    pub(crate) catalog: CapturedLocalSource,
    pub(crate) members: Arc<[(PathBuf, AcquiredBuildSource)]>, // Sorted by path for binary search in `get`.
}

impl LocalWorkspaceMembers {
    pub(crate) fn get(&self, path: &Path) -> Option<&AcquiredBuildSource> {
        let first = self.members.first()?;
        match first.0.as_path().cmp(path) {
            std::cmp::Ordering::Equal => return Some(&first.1),
            std::cmp::Ordering::Greater => return None,
            std::cmp::Ordering::Less => {}
        }
        let last_index = self.members.len() - 1;
        if last_index == 0 {
            return None;
        }
        match self.members[last_index].0.as_path().cmp(path) {
            std::cmp::Ordering::Equal => return Some(&self.members[last_index].1),
            std::cmp::Ordering::Less => return None,
            std::cmp::Ordering::Greater => {}
        }
        if last_index == 1 {
            return None;
        }
        self.members[1..last_index]
            .binary_search_by(|(entry, _)| entry.as_path().cmp(path))
            .ok()
            .map(|offset| &self.members[offset + 1].1)
    }

    fn requested(&self, root: &Path) -> Option<AcquiredBuildSource> {
        let relative = root.strip_prefix(self.catalog.canonical_live_root()).ok()?;
        let selected = self.catalog.tree().canonicalize(relative).ok()?;
        self.get(&selected).cloned()
    }
}

pub(super) enum AcquisitionStorage<'operation> {
    Ready(&'operation SourceResolver),
    Lazy(&'operation crate::dependencies::prepare_project::LazyProjectStorage),
}

impl<'operation> AcquisitionStorage<'operation> {
    pub(super) fn get(&self) -> Result<&'operation SourceResolver, String> {
        match self {
            Self::Ready(storage) => Ok(storage),
            Self::Lazy(lazy) => lazy.get(),
        }
    }
}

// A workspace capture can be reused by multiple exact requests. Index the
// first request through its source and own only the additional selections.
enum RetainedRoot {
    Source(u32),
    Additional(Box<PackageRootSourceRequest>),
}

pub struct BuildSourceAcquisitions<'operation> {
    pub(super) storage: AcquisitionStorage<'operation>,
    pub(super) options: GitResolutionOptions<'operation>,
    root_request: PackageRootSourceRequest,
    locked_source: Option<&'operation CanonicalSourceClosureSubject>, // When `Some`, every dependency request must match a locked edge.
    pub(crate) phase_grants: Option<crate::transaction::restricted_build::BuildPhaseGrants>,
    pub(crate) root_policies: Vec<&'operation crate::lock::PackageLockTarget>,
    // Compilation also holds every Build activation, the root's included, to
    // the lock's exact source content. Inspection leaves the root mutable.
    locked_activations: bool,
    pub(crate) local_members: Option<Arc<LocalWorkspaceMembers>>,
    git_sources: Vec<(GitSourceRequest, ResolvedGitSource)>, // Memoized per-operation Git acquisitions so reuse never re-fetches.
    // A source's dense ID never changes. Only these small indexes move on insertion.
    sources: Vec<AcquiredBuildSource>,
    by_lineage: Vec<u32>,
    local_trees: Vec<u32>, // Whole, link-free local trees in canonical root order.
    retained_roots: Vec<RetainedRoot>,
    local_requests: Vec<(PathBuf, ExternalSourceContext, u32)>,
    pub(super) bundled: Option<super::bundled::BundledPackages>,
    pub(super) workspaces: Vec<super::workspace_acquisition::ExecutedWorkspace>,
}

fn compare_root_request(
    left: &PackageRootSourceRequest,
    right: &PackageRootSourceRequest,
) -> std::cmp::Ordering {
    use PackageRootSourceRequest::{Bundled, ExternalLocal, Git};
    fn member(selection: &PackageSelection) -> Option<&crate::declarations::PackageName> {
        match selection {
            PackageSelection::Root => None,
            PackageSelection::Named(name) => Some(name),
        }
    }
    match (left, right) {
        (Bundled { name: l }, Bundled { name: r }) => l.cmp(r),
        (Bundled { .. }, ExternalLocal { .. } | Git(_)) => std::cmp::Ordering::Less,
        (ExternalLocal { .. } | Git(_), Bundled { .. }) => std::cmp::Ordering::Greater,
        (
            ExternalLocal {
                requested_root: l_root,
                source_context: l_ctx,
            },
            ExternalLocal {
                requested_root: r_root,
                source_context: r_ctx,
            },
        ) => l_root.cmp(r_root).then_with(|| l_ctx.cmp(r_ctx)),
        (ExternalLocal { .. }, Git(_)) => std::cmp::Ordering::Less,
        (Git(_), ExternalLocal { .. }) => std::cmp::Ordering::Greater,
        (Git(left), Git(right)) => left
            .requested_locator()
            .cmp(right.requested_locator())
            .then_with(|| left.requested_revision().cmp(right.requested_revision()))
            .then_with(|| member(left.selection()).cmp(&member(right.selection()))),
    }
}

fn compare_acquired_source(
    source: &AcquiredBuildSource,
    lineage: &SourceLineage,
    navigation: &super::PackageSourceNavigation,
) -> std::cmp::Ordering {
    source
        .lineage
        .cmp(lineage)
        .then_with(|| source.navigation.cmp(navigation))
}

impl<'operation> BuildSourceAcquisitions<'operation> {
    pub fn admit_build_descent(
        &self,
        active: &[AcquiredBuildSource],
        acquired: &AcquiredBuildSource,
    ) -> Result<(), String> {
        if active.iter().any(|source| source.same_source(acquired)) {
            return Err(format!(
                "cyclic Build readiness dependency at {}",
                acquired.entry_path().display()
            ));
        }
        if active.len() > PackageSourceClosureLimits::default().max_depth {
            return Err("Build dependency depth exceeds the package resolution limit".into());
        }
        Ok(())
    }

    pub(crate) fn new(
        storage: &'operation SourceResolver,
        options: GitResolutionOptions<'operation>,
        root_request: PackageRootSourceRequest,
    ) -> Self {
        Self::from_storage(AcquisitionStorage::Ready(storage), options, root_request)
    }

    pub(crate) fn with_lazy_storage(
        storage: &'operation crate::dependencies::prepare_project::LazyProjectStorage,
        options: GitResolutionOptions<'operation>,
        root_request: PackageRootSourceRequest,
    ) -> Self {
        Self::from_storage(AcquisitionStorage::Lazy(storage), options, root_request)
    }

    fn from_storage(
        storage: AcquisitionStorage<'operation>,
        options: GitResolutionOptions<'operation>,
        root_request: PackageRootSourceRequest,
    ) -> Self {
        Self {
            storage,
            options,
            root_request,
            locked_source: None,
            root_policies: Vec::new(),
            phase_grants: None,
            locked_activations: false,
            local_members: None,
            git_sources: Vec::new(),
            local_requests: Vec::new(),
            by_lineage: Vec::new(),
            local_trees: Vec::new(),
            retained_roots: Vec::new(),
            sources: Vec::new(),
            bundled: None,
            workspaces: Vec::new(),
        }
    }

    /// A shared Build can use an old portable grant during review only when
    /// every selected deployment has matching compiler and library custody.
    pub(crate) fn select_reviewed_root(
        &mut self,
        lock: Option<&'operation crate::lock::PackageLock>,
        targets: &[target::TargetProfile],
    ) -> Result<(), String> {
        let Some(lock) = lock else { return Ok(()) };
        let current = crate::dependencies::compiler_input_identity()?;
        self.root_policies = targets
            .iter()
            .map(|&target| {
                let section = lock.target(target)?;
                crate::dependencies::accepted_compilation_identity::require_current_compiler(
                    section, current,
                )
                .ok()?;
                Some(section)
            })
            .collect::<Option<Vec<_>>>()
            .unwrap_or_default();
        Ok(())
    }

    pub(crate) fn require_locked_graph(
        &mut self,
        source: &'operation CanonicalSourceClosureSubject,
    ) {
        self.locked_source = Some(source);
    }

    /// Hold every request edge and every Build activation to the lock, so a
    /// stale or unreviewed Build never runs on the compile route.
    pub(crate) fn require_locked_activations(
        &mut self,
        source: &'operation CanonicalSourceClosureSubject,
    ) {
        self.locked_source = Some(source);
        self.locked_activations = true;
    }

    /// A version 4 lock records one Build callable per source occurrence.
    pub fn admit_successor(&self) -> Result<(), String> {
        if self.locked_activations {
            return Err("a version 4 package lock cannot authorize a successor Build entry".into());
        }
        Ok(())
    }

    /// Admit a package's Build activation only when the lock accepted its
    /// exact source. Call this before the Build is scheduled to run.
    pub fn admit_locked_activation(&self, acquired: &AcquiredBuildSource) -> Result<(), String> {
        match self.locked_source {
            Some(subject) if self.locked_activations => {
                admit_locked_build_activation(subject, acquired.acquisition_origin())
            }
            _ => Ok(()),
        }
    }

    pub fn retain_root(
        &mut self,
        acquired: AcquiredBuildSource,
    ) -> Result<AcquiredBuildSource, String> {
        if acquired.root_request != self.root_request {
            return Err("source acquisition policy belongs to another project request".into());
        }
        self.retain_source(acquired)
    }

    /// Freeze sibling local and bundled requests in authored order, capturing
    /// uncached filesystem trees in parallel before retaining them in exact
    /// authored order. The normal resolution cursor still checks every edge
    /// and reports acquisition errors in order.
    pub(crate) fn local_product_wave(
        &mut self,
        root: &AcquiredBuildSource,
        declaration: &DeclaredBuildSource,
    ) -> Vec<AcquiredBuildSource> {
        use build_consent::source_acquisition::capture::canonicalize_in_workspace;
        use package_compilation::build_declarations::DependencyPurpose;
        if self.is_locked()
            || self.local_members.is_some()
            || !declaration.backings_are_empty()
            || !matches!(root.lineage(), SourceLineage::ExternalLocal(_))
            || declaration
                .custody
                .dependency_projections()
                .authored_request_count()
                > PackageSourceClosureLimits::default().max_dependency_requests
        {
            return Vec::new();
        }
        let requests = declaration
            .custody
            .dependency_requests(DependencyPurpose::Product);
        if requests.len() <= 1 {
            return Vec::new();
        }
        let origin = root.acquisition_origin();
        let SourceLineage::ExternalLocal(root_lineage) = origin.lineage else {
            return Vec::new();
        };
        enum CaptureWaveJob {
            Local {
                canonical_root: PathBuf,
                requested_root: PathBuf,
                limits: LocalSourceLimits,
                context: ExternalSourceContext,
            },
            Bundled {
                slot: usize,
                library_root: PathBuf,
                directory_name: String,
                limits: LocalSourceLimits,
            },
        }
        enum CaptureWaveOutput {
            Local {
                canonical_root: PathBuf,
                captured: Result<AcquiredBuildSource, String>,
            },
            Bundled {
                slot: usize,
                captured: Result<CapturedLocalSource, String>,
            },
        }

        let mut capture_jobs: Vec<CaptureWaveJob> = Vec::new();
        let mut planned_local_roots: Vec<PathBuf> = Vec::new();
        let mut planned_bundled_slots: Vec<usize> = Vec::new();
        for request in requests {
            match &request.source {
                DependencySourceRequest::Path { location, .. } => {
                    let Ok(requested_root) = super::external_local_dependency_root(
                        root_lineage.canonical_absolute_path(),
                        location,
                    ) else {
                        break;
                    };
                    if self
                        .local_requests
                        .binary_search_by(|(path, source_context, _)| {
                            path.as_os_str()
                                .cmp(requested_root.as_os_str())
                                .then_with(|| source_context.cmp(root_lineage.source_context()))
                        })
                        .is_ok()
                    {
                        continue;
                    }
                    let Ok(canonical_lineage) = (match canonicalize_in_workspace(&requested_root) {
                        Ok(Some(path)) => path
                            .into_os_string()
                            .into_string()
                            .map_err(|_| "local package path is not UTF-8".to_owned())
                            .and_then(|utf8| {
                                ExternalLocalLineage::from_canonical_path(
                                    utf8,
                                    root_lineage.source_context().clone(),
                                )
                                .map_err(|error| error.to_string())
                            }),
                        Ok(None) => ExternalLocalLineage::canonicalize(
                            &requested_root,
                            root_lineage.source_context().clone(),
                        )
                        .map_err(|error| error.to_string()),
                        Err(error) => Err(error.to_string()),
                    }) else {
                        break;
                    };
                    let lineage = SourceLineage::ExternalLocal(canonical_lineage.clone());
                    if self
                        .lookup_source(&lineage, &super::PackageSourceNavigation::Root)
                        .is_ok()
                    {
                        continue;
                    }
                    if matches!(
                        self.project_local(&canonical_lineage, origin.limits.compiler_bounded()),
                        Ok(Some(_))
                    ) {
                        continue;
                    }
                    let canonical_root = canonical_lineage.canonical_absolute_path().to_path_buf();
                    if !planned_local_roots.contains(&canonical_root) {
                        planned_local_roots.push(canonical_root.clone());
                        capture_jobs.push(CaptureWaveJob::Local {
                            canonical_root,
                            requested_root,
                            limits: origin.limits,
                            context: root_lineage.source_context().clone(),
                        });
                    }
                }
                DependencySourceRequest::Bundled { name, .. } => {
                    let Ok(pending) = self.prepare_bundled_capture_slot(name, origin.limits) else {
                        break;
                    };
                    if let Some((slot, library_root, directory_name, limits)) = pending
                        && !planned_bundled_slots.contains(&slot)
                    {
                        planned_bundled_slots.push(slot);
                        capture_jobs.push(CaptureWaveJob::Bundled {
                            slot,
                            library_root,
                            directory_name,
                            limits,
                        });
                    }
                }
                DependencySourceRequest::Git { .. } => continue,
            }
        }

        let mut captured_locals: Vec<(PathBuf, AcquiredBuildSource)> = Vec::new();
        if !capture_jobs.is_empty() {
            let outputs = project_build::map_dependency_wave(capture_jobs, |job| match job {
                CaptureWaveJob::Local {
                    canonical_root,
                    requested_root,
                    limits,
                    context,
                } => CaptureWaveOutput::Local {
                    canonical_root,
                    captured: AcquiredBuildSource::capture_local(&requested_root, limits, context)
                        .map_err(|error| error.to_string()),
                },
                CaptureWaveJob::Bundled {
                    slot,
                    library_root,
                    directory_name,
                    limits,
                } => CaptureWaveOutput::Bundled {
                    slot,
                    captured: package_compilation::toolchain_library::capture_member(
                        &library_root,
                        &directory_name,
                        limits,
                    )
                    .map_err(|error| error.to_string()),
                },
            });
            for output in outputs {
                match output {
                    CaptureWaveOutput::Local {
                        canonical_root,
                        captured: Ok(source),
                    } => {
                        captured_locals.push((canonical_root, source));
                    }
                    CaptureWaveOutput::Bundled {
                        slot,
                        captured: Ok(member),
                    } => {
                        self.install_bundled_member_capture(slot, member);
                    }
                    CaptureWaveOutput::Local {
                        captured: Err(_), ..
                    }
                    | CaptureWaveOutput::Bundled {
                        captured: Err(_), ..
                    } => {}
                }
            }
        }

        let mut ready: Vec<AcquiredBuildSource> = Vec::new();
        for request in requests {
            let child = match &request.source {
                DependencySourceRequest::Path { location, .. } => {
                    let Ok(requested_root) = super::external_local_dependency_root(
                        root_lineage.canonical_absolute_path(),
                        location,
                    ) else {
                        break;
                    };
                    let Ok(acquired) = self.acquire_local_with_precaptured(
                        requested_root,
                        root_lineage.source_context(),
                        origin.limits,
                        &mut captured_locals,
                    ) else {
                        break;
                    };
                    acquired
                }
                DependencySourceRequest::Bundled { .. } => {
                    let Ok(AcquiredSourceSelection::Source(child)) =
                        self.acquire_source(root.acquisition_origin(), &request.source)
                    else {
                        break;
                    };
                    child
                }
                DependencySourceRequest::Git { .. } => continue,
            };
            if !ready.iter().any(|prior| prior.same_source(&child)) {
                ready.push(child);
            }
        }
        ready
    }

    pub(crate) fn acquire_or_reuse(
        &mut self,
        pending: PendingBuildSource,
        frozen: Option<AcquiredBuildSource>,
    ) -> Result<BuildSourceAcquisition, String> {
        let pending_root = pending.request.root_request();
        if pending_root != &self.root_request && self.root_position(pending_root).is_err() {
            return Err(pending
                .request
                .fail("source acquisition policy belongs to another project request")
                .to_string());
        }
        if let Some(source) = self.locked_source
            && let Err(error) = admit_locked_source_request(source, &pending.request)
        {
            return Err(pending.request.fail(error).to_string());
        }
        if let Some(frozen) = frozen {
            return pending.select(frozen);
        }
        let requester = pending.request.requester();
        let origin = SourceAcquisitionOrigin {
            lineage: requester.key().source_lineage(),
            resolution: requester.resolution(),
            navigation: requester.navigation(),
            limits: requester.source_limits(),
        };
        let selection = match self.acquire_source(origin, pending.request.source()) {
            Ok(selection) => selection,
            Err(error) => return Err(pending.request.fail(error).to_string()),
        };
        match selection {
            AcquiredSourceSelection::Source(source) => pending.select(source),
            AcquiredSourceSelection::Workspace(workspace) => {
                Ok(BuildSourceAcquisition::Workspace { pending, workspace })
            }
        }
    }

    pub fn acquire_issued(
        &mut self,
        requester: &AcquiredBuildSource,
        requests: &[project_build::build_execution::host::requests::IssuedBuildRequest],
        purpose: package_compilation::build_declarations::DependencyPurpose,
        ordinal: usize,
    ) -> Result<AcquiredSourceSelection, String> {
        if requests.iter().filter(|issued| matches!(issued.request(), package_compilation::build_declarations::BuildRequest::Dependency {purpose: registered, ..} if *registered == purpose)).nth(ordinal).is_some_and(|issued| issued.forwarded().is_some()) {
            return Err("a forwarded binding requires its already settled source".into());
        }
        self.acquire_requests(
            requester,
            requests.iter().map(|issued| issued.request()),
            purpose,
            ordinal,
        )
    }

    pub(crate) fn acquire_requests<'request>(
        &mut self,
        requester: &AcquiredBuildSource,
        requests: impl Iterator<Item = &'request package_compilation::build_declarations::BuildRequest>,
        purpose: package_compilation::build_declarations::DependencyPurpose,
        ordinal: usize,
    ) -> Result<AcquiredSourceSelection, String> {
        self.acquire_requests_or_reuse(requester, requests, purpose, ordinal, None)
    }

    pub(crate) fn acquire_requests_or_reuse<'request>(
        &mut self,
        requester: &AcquiredBuildSource,
        requests: impl Iterator<Item = &'request package_compilation::build_declarations::BuildRequest>,
        purpose: package_compilation::build_declarations::DependencyPurpose,
        ordinal: usize,
        frozen: Option<AcquiredBuildSource>,
    ) -> Result<AcquiredSourceSelection, String> {
        if !self
            .find_source(&requester.lineage, &requester.navigation)
            .is_some_and(|source| {
                source.resolution == requester.resolution && source.capture == requester.capture
            })
        {
            return Err(
                "requesting Build has no source custody in this acquisition operation".into(),
            );
        }
        let projected = DependencyProjections::from_executed_requests(requests)?;
        if projected.authored_request_count()
            > PackageSourceClosureLimits::default().max_dependency_requests
        {
            return Err("issued Build requests exceed the package resolution limit".into());
        }
        let request = &projected
            .requests(purpose)
            .get(ordinal)
            .ok_or("Build dependency occurrence has not been issued")?
            .source;
        let origin = requester.acquisition_origin();
        if let Some(subject) = self.locked_source {
            admit_locked_issued_source_request(subject, origin, purpose, ordinal, request)?;
        }
        match frozen {
            Some(source) => Ok(AcquiredSourceSelection::Source(source)),
            None => self.acquire_source(origin, request),
        }
    }

    fn lookup_source(
        &self,
        lineage: &SourceLineage,
        navigation: &super::PackageSourceNavigation,
    ) -> Result<usize, usize> {
        self.by_lineage.binary_search_by(|&id| {
            compare_acquired_source(&self.sources[id as usize], lineage, navigation)
        })
    }

    pub(super) fn find_source(
        &self,
        lineage: &SourceLineage,
        navigation: &super::PackageSourceNavigation,
    ) -> Option<&AcquiredBuildSource> {
        self.lookup_source(lineage, navigation)
            .ok()
            .map(|slot| &self.sources[self.by_lineage[slot] as usize])
    }

    fn acquire_source(
        &mut self,
        requester: SourceAcquisitionOrigin<'_>,
        request: &DependencySourceRequest,
    ) -> Result<AcquiredSourceSelection, String> {
        let acquired = match request {
            DependencySourceRequest::Bundled { name, .. } => {
                self.acquire_bundled(name, requester.limits)?
            }
            DependencySourceRequest::Path { location, .. }
                if let SourceLineage::Bundled { library, directory } = requester.lineage =>
            {
                self.acquire_bundled_relative(library, directory, location, requester.limits)?
            }
            DependencySourceRequest::Path { location, .. } => {
                if let SourceLineage::ExternalLocal(lineage) = requester.lineage {
                    let root = super::external_local_dependency_root(
                        lineage.canonical_absolute_path(),
                        location,
                    )?;
                    if let Some(source) = self
                        .local_members
                        .as_ref()
                        .and_then(|members| members.requested(&root))
                    {
                        return self
                            .retain_source(source)
                            .map(AcquiredSourceSelection::Source);
                    }
                    return self
                        .acquire_local(root, lineage.source_context(), requester.limits)
                        .map(AcquiredSourceSelection::Source);
                } else {
                    self.acquire_workspace_path(requester, location)?
                }
            }
            DependencySourceRequest::Git {
                repository,
                revision,
                selection,
                ..
            } => {
                let selected = GitSourceRequest::new(repository.clone(), Some(revision.clone()))
                    .map_err(|error| error.to_string())?;
                let request = GitPackageSourceRequest::new(selected, selection.clone());
                if let PackageSelection::Named(package) = selection {
                    return self.acquire_workspace_member(request, package, requester.limits);
                }
                let source = self.acquire_git(request.acquisition(), requester.limits)?;
                if let Some(existing) =
                    self.find_source(source.lineage(), &super::PackageSourceNavigation::Root)
                {
                    let resolution = git_resolution(source.commit(), source.tree())?;
                    if existing.resolution != resolution
                        || super::PackageSourceMaterialization::from_local(
                            existing.capture.normalized(),
                        ) != super::PackageSourceMaterialization::from_local(source.local())
                    {
                        return Err(
                            "Git requests for the same source history resolve to different commits"
                                .into(),
                        );
                    }
                    let mut acquired = existing.clone();
                    acquired.root_request = PackageRootSourceRequest::Git(request);
                    acquired
                } else {
                    AcquiredBuildSource::capture_git(&source, request)?
                }
            }
        };
        self.retain_source(acquired)
            .map(AcquiredSourceSelection::Source)
    }

    fn acquire_local(
        &mut self,
        root: PathBuf,
        context: &ExternalSourceContext,
        limits: LocalSourceLimits,
    ) -> Result<AcquiredBuildSource, String> {
        self.acquire_local_with_precaptured(root, context, limits, &mut Vec::new())
    }

    fn acquire_local_with_precaptured(
        &mut self,
        root: PathBuf,
        context: &ExternalSourceContext,
        limits: LocalSourceLimits,
        precaptured: &mut Vec<(PathBuf, AcquiredBuildSource)>,
    ) -> Result<AcquiredBuildSource, String> {
        use build_consent::source_acquisition::capture::canonicalize_in_workspace;

        let insert_at = match self
            .local_requests
            .binary_search_by(|(path, source_context, _)| {
                path.as_os_str()
                    .cmp(root.as_os_str())
                    .then_with(|| source_context.cmp(context))
            }) {
            Ok(slot) => return Ok(self.sources[self.local_requests[slot].2 as usize].clone()),
            Err(slot) => slot,
        };
        let canonical =
            match canonicalize_in_workspace(&root).map_err(|error| error.to_string())? {
                Some(path) => ExternalLocalLineage::from_canonical_path(
                    path.into_os_string()
                        .into_string()
                        .map_err(|_| "local package path is not UTF-8")?,
                    context.clone(),
                ),
                None => ExternalLocalLineage::canonicalize(&root, context.clone()),
            }
            .map_err(|error| error.to_string())?;
        let lineage = SourceLineage::ExternalLocal(canonical);
        let id = match self.lookup_source(&lineage, &super::PackageSourceNavigation::Root) {
            Ok(slot) => self.by_lineage[slot],
            Err(position) => {
                let SourceLineage::ExternalLocal(local) = &lineage else {
                    return Err("missing local package lineage".into());
                };
                let acquired = match self.project_local(local, limits.compiler_bounded())? {
                    Some(source) => source,
                    None => {
                        let target_canonical = local.canonical_absolute_path();
                        if let Some(found_index) = precaptured
                            .iter()
                            .position(|(path, _)| path.as_path() == target_canonical)
                        {
                            precaptured.swap_remove(found_index).1
                        } else {
                            AcquiredBuildSource::capture_local(&root, limits, context.clone())
                                .map_err(|error| error.to_string())?
                        }
                    }
                };
                if acquired.lineage != lineage {
                    return Err("local package root changed during acquisition".into());
                }
                if acquired.navigation != super::PackageSourceNavigation::Root {
                    return Err("local package acquisition lost its root".into());
                }
                self.insert_source(position, acquired)?
            }
        };
        self.local_requests
            .insert(insert_at, (root, context.clone(), id));
        Ok(self.sources[id as usize].clone())
    }

    // Only path prefixes can supply this member. Prefer the outermost complete
    // inventory, as in lineage order, without scanning unrelated packages.
    fn project_local(
        &self,
        local: &ExternalLocalLineage,
        limits: LocalSourceLimits,
    ) -> Result<Option<AcquiredBuildSource>, String> {
        let target = local.canonical_absolute_path();
        let mut projection = None;
        for parent in target.ancestors().skip(1) {
            let Ok(slot) = self.local_trees.binary_search_by(|&id| {
                self.sources[id as usize]
                    .capture
                    .canonical_live_root()
                    .as_os_str()
                    .cmp(parent.as_os_str())
            }) else {
                continue;
            };
            let capture = &self.sources[self.local_trees[slot] as usize].capture;
            let relative = target.strip_prefix(parent).expect("ancestor is a prefix");
            if capture.tree().is_dir(relative) {
                projection = Some((capture, relative));
            }
        }
        let Some((capture, relative)) = projection else {
            return Ok(None);
        };
        let selection = build_consent::source_acquisition::SourceCaptureRequest::entire_tree();
        let member = capture
            .workspace_member(relative, &selection)
            .map_err(|error| error.to_string())?;
        if member.normalized().byte_count > limits.max_bytes
            || member.tree().entries_slice().len() > limits.max_entries
            || member
                .tree()
                .entries_slice()
                .iter()
                .any(|(path, _)| path.components().count() > limits.max_depth)
        {
            return Err("captured package member exceeds source limits".into());
        }
        AcquiredBuildSource::from_local_capture(member, limits, local.source_context().clone())
            .map(Some)
            .map_err(|error| error.to_string())
    }

    pub(crate) fn is_locked(&self) -> bool {
        self.locked_source.is_some()
    }

    fn retained_request<'a>(&'a self, entry: &'a RetainedRoot) -> &'a PackageRootSourceRequest {
        match entry {
            RetainedRoot::Source(id) => &self.sources[*id as usize].root_request,
            RetainedRoot::Additional(request) => request,
        }
    }

    fn root_position(&self, request: &PackageRootSourceRequest) -> Result<usize, usize> {
        let start = self.retained_roots.partition_point(|entry| {
            compare_root_request(self.retained_request(entry), request).is_lt()
        });
        // Locator, revision and selection narrow the search. Policy still
        // requires equality of the entire request, including the transport.
        self.retained_roots[start..]
            .iter()
            .map(|entry| self.retained_request(entry))
            .take_while(|candidate| compare_root_request(candidate, request).is_eq())
            .position(|candidate| candidate == request)
            .map(|offset| start + offset)
            .ok_or(start)
    }

    pub(super) fn retain_source(
        &mut self,
        acquired: AcquiredBuildSource,
    ) -> Result<AcquiredBuildSource, String> {
        let insert_at = match self.lookup_source(&acquired.lineage, &acquired.navigation) {
            Ok(slot) => {
                let id = self.by_lineage[slot];
                let existing = &self.sources[id as usize];
                if existing.resolution != acquired.resolution
                    || existing.capture != acquired.capture
                {
                    return Err("source requests select conflicting immutable content".into());
                }
                if existing.root_request != acquired.root_request
                    && let Err(position) = self.root_position(&acquired.root_request)
                {
                    self.retained_roots.insert(
                        position,
                        RetainedRoot::Additional(Box::new(acquired.root_request.clone())),
                    );
                }
                return Ok(acquired);
            }
            Err(slot) => slot,
        };
        self.insert_source(insert_at, acquired.clone())?;
        Ok(acquired)
    }

    fn insert_source(
        &mut self,
        insert_at: usize,
        acquired: AcquiredBuildSource,
    ) -> Result<u32, String> {
        if self.sources.len() >= PackageSourceClosureLimits::default().max_packages {
            return Err("acquired Build sources exceed the package resolution limit".into());
        }
        let id =
            u32::try_from(self.sources.len()).map_err(|_| "too many acquired Build sources")?;
        if let Err(position) = self.root_position(&acquired.root_request) {
            self.retained_roots
                .insert(position, RetainedRoot::Source(id));
        }
        if matches!(acquired.lineage, SourceLineage::ExternalLocal(_))
            && acquired.capture.is_entire_tree_selection()
            && !acquired.capture.tree().has_symlinks()
        {
            let root = acquired.capture.canonical_live_root();
            if let Err(slot) = self.local_trees.binary_search_by(|&existing| {
                self.sources[existing as usize]
                    .capture
                    .canonical_live_root()
                    .as_os_str()
                    .cmp(root.as_os_str())
            }) {
                self.local_trees.insert(slot, id);
            }
        }
        self.sources.push(acquired);
        self.by_lineage.insert(insert_at, id);
        Ok(id)
    }

    fn acquire_git(
        &mut self,
        request: &GitSourceRequest,
        limits: build_consent::source_acquisition::LocalSourceLimits,
    ) -> Result<ResolvedGitSource, String> {
        use build_consent::source_acquisition::git::resolution::{
            resolve_git_source_at_revision_in_lane, resolve_git_source_from_pin_in_lane,
        };
        if let Some((_, source)) = self
            .git_sources
            .iter()
            .find(|(selected, _)| selected == request)
        {
            return Ok(source.clone());
        }
        let recorded = self
            .options
            .exact_revision(request)
            .map_err(|error| error.to_string())?;
        let storage = self.storage.get()?;
        storage
            .verify_path_identity()
            .map_err(|error| error.to_string())?;
        let primary_git = storage.primary_git().map_err(|error| error.to_string())?;
        let source = if let Some(recorded) = recorded {
            resolve_git_source_at_revision_in_lane(
                primary_git,
                request,
                &recorded.commit,
                recorded.tree.as_ref(),
                recorded.acquisition,
                storage.git_sources(),
                limits,
            )
        } else {
            resolve_git_source_from_pin_in_lane(
                primary_git,
                request,
                None,
                storage.git_sources(),
                limits,
            )
        }
        .map_err(|error| error.to_string())?;
        storage
            .verify_path_identity()
            .map_err(|error| error.to_string())?;
        self.git_sources.push((request.clone(), source.clone()));
        Ok(source)
    }
}

pub enum AcquiredSourceSelection {
    Source(AcquiredBuildSource),
    Workspace(super::AcquiredWorkspaceBuild),
}

#[derive(Clone, Copy)]
pub(crate) struct SourceAcquisitionOrigin<'source> {
    pub lineage: &'source SourceLineage,
    pub resolution: &'source ImmutableSourceResolution,
    pub navigation: &'source super::PackageSourceNavigation,
    pub limits: LocalSourceLimits,
}

#[derive(Clone)]
pub struct AcquiredBuildSource {
    pub(super) capture: CapturedLocalSource, // Initial immutable acquisition of this source.
    pub(super) successor_capture: Option<CapturedLocalSource>, // Set only when a preparing Build produced a distinct successor tree; `source_capture()` prefers this.
    pub(super) lineage: SourceLineage,
    pub(super) limits: LocalSourceLimits,
    pub(super) resolution: ImmutableSourceResolution,
    pub(super) root_request: PackageRootSourceRequest,
    pub(super) navigation: super::PackageSourceNavigation,
    pub(super) selection: super::PackageSourceSelectionEvidence,
}

#[derive(Debug)]
pub enum BuildSourceAcquisitionError {
    Source(build_consent::source_acquisition::SourceResolveError),
    Identity(build_consent::source_acquisition::IdentityError),
}

impl std::fmt::Display for BuildSourceAcquisitionError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Source(error) => error.fmt(formatter),
            Self::Identity(error) => error.fmt(formatter),
        }
    }
}

impl std::error::Error for BuildSourceAcquisitionError {}

impl AcquiredBuildSource {
    /// Identify a failed registration even when its Build ran from a cache snapshot.
    pub(crate) fn registration_name<'a>(
        &'a self,
        alias: Option<&'a str>,
    ) -> std::borrow::Cow<'a, str> {
        if let Some(alias) = alias {
            return alias.into();
        }
        match &self.root_request {
            PackageRootSourceRequest::ExternalLocal { requested_root, .. } => {
                requested_root.to_string_lossy()
            }
            PackageRootSourceRequest::Bundled { name } => name.as_str().into(),
            PackageRootSourceRequest::Git(request) => match request.selection() {
                PackageSelection::Named(member) => format!(
                    "{} at {} package {}",
                    request.requested_locator(),
                    request.requested_revision(),
                    member.as_str()
                )
                .into(),
                PackageSelection::Root => format!(
                    "{} at {}",
                    request.requested_locator(),
                    request.requested_revision()
                )
                .into(),
            },
        }
    }

    pub fn same_source(&self, other: &Self) -> bool {
        self.lineage == other.lineage && self.navigation == other.navigation
    }

    pub fn source_hash(&self) -> usize {
        use std::hash::{Hash, Hasher};

        struct FnvHasher(u64);

        impl Hasher for FnvHasher {
            fn finish(&self) -> u64 {
                self.0
            }

            fn write(&mut self, bytes: &[u8]) {
                for &byte in bytes {
                    self.0 ^= u64::from(byte);
                    self.0 = self.0.wrapping_mul(0x0100_0000_01b3);
                }
            }
        }

        let mut hasher = FnvHasher(0xcbf2_9ce4_8422_2325);
        self.lineage.hash(&mut hasher);
        self.navigation.hash(&mut hasher);
        hasher.finish() as usize
    }

    pub fn cmp_source(&self, other: &Self) -> std::cmp::Ordering {
        self.lineage
            .cmp(&other.lineage)
            .then_with(|| self.navigation.cmp(&other.navigation))
    }

    /// Admit a completed Build only for the same source and exact captured authority.
    pub fn verify_reused_capture(&self, other: &Self) -> Result<(), String> {
        if !self.same_source(other) {
            return Err("reused Build belongs to another source".into());
        }
        if self.capture != other.capture {
            return Err("reused Build source changed its immutable capture".into());
        }
        Ok(())
    }

    /// Carry the caller's request and workspace selection evidence onto a reused
    /// member execution after verifying that both describe the same immutable capture.
    pub(crate) fn adopt_selection(&mut self, acquired: &Self) -> Result<(), String> {
        acquired.verify_reused_capture(self)?;
        self.root_request = acquired.root_request.clone();
        self.selection = acquired.selection.clone();
        Ok(())
    }

    pub(crate) fn require_compilation_source(
        &self,
        relative: &Path,
    ) -> Result<(), BuildSourceAcquisitionError> {
        if !self.capture.tree().is_file(relative) {
            return Err(BuildSourceAcquisitionError::Source(
                build_consent::source_acquisition::SourceResolveError::Io {
                    path: self.capture.canonical_live_root().join(relative),
                    message:
                        "required compilation source is absent from the caller-selected inventory"
                            .to_owned(),
                },
            ));
        }
        Ok(())
    }

    pub(crate) fn acquisition_origin(&self) -> SourceAcquisitionOrigin<'_> {
        SourceAcquisitionOrigin {
            lineage: &self.lineage,
            resolution: &self.resolution,
            navigation: &self.navigation,
            limits: self.limits,
        }
    }

    pub(crate) fn capture_staged(
        stage: &build_consent::source_acquisition::local::staging::StagedLocalSnapshot,
        context: ExternalSourceContext,
    ) -> Result<Self, String> {
        let mut acquired = Self::capture_selected_local(
            stage.snapshot_root(),
            LocalSourceLimits::default(),
            context.clone(),
            stage.selection(),
        )
        .map_err(|error| error.to_string())?;
        if acquired.capture.normalized().content_identity != stage.normalized().content_identity {
            return Err("captured candidate differs from its staged source".into());
        }
        let canonical_live_path = stage
            .canonical_live_root()
            .to_str()
            .ok_or_else(|| "staged local package root is not UTF-8".to_owned())?;
        acquired.lineage = SourceLineage::ExternalLocal(
            ExternalLocalLineage::from_canonical_path(
                canonical_live_path.to_owned(),
                context.clone(),
            )
            .map_err(|error| error.to_string())?,
        );
        acquired.root_request = PackageRootSourceRequest::ExternalLocal {
            requested_root: stage.requested_root().to_path_buf(),
            source_context: context,
        };
        Ok(acquired)
    }

    pub fn entry_path(&self) -> std::path::PathBuf {
        let filename = if self.capture.tree().is_file(Path::new("build.omg")) {
            "build.omg"
        } else {
            "main.omg"
        };
        self.capture.canonical_live_root().join(filename)
    }

    pub fn capture_local(
        root: &Path,
        limits: LocalSourceLimits,
        context: ExternalSourceContext,
    ) -> Result<Self, BuildSourceAcquisitionError> {
        Self::capture_selected_local(
            root,
            limits,
            context,
            &build_consent::source_acquisition::SourceCaptureRequest::entire_tree(),
        )
    }

    pub fn capture_selected_local(
        root: &Path,
        limits: LocalSourceLimits,
        context: ExternalSourceContext,
        selected: &build_consent::source_acquisition::SourceCaptureRequest,
    ) -> Result<Self, BuildSourceAcquisitionError> {
        let limits = limits.compiler_bounded();
        let capture = build_consent::source_acquisition::local::operations::capture_selected_local_source_input(
            root, limits, selected,
        )
        .map_err(BuildSourceAcquisitionError::Source)?;
        Self::from_local_capture(capture, limits, context)
    }

    pub(crate) fn from_local_capture(
        capture: CapturedLocalSource,
        limits: LocalSourceLimits,
        context: ExternalSourceContext,
    ) -> Result<Self, BuildSourceAcquisitionError> {
        let canonical_path = capture.canonical_live_root().to_str().ok_or_else(|| {
            BuildSourceAcquisitionError::Identity(
                build_consent::source_acquisition::IdentityError::UnsupportedNonUtf8Path(
                    capture.canonical_live_root().to_path_buf(),
                ),
            )
        })?;
        let lineage = SourceLineage::ExternalLocal(
            ExternalLocalLineage::from_canonical_path(canonical_path.to_owned(), context.clone())
                .map_err(BuildSourceAcquisitionError::Identity)?,
        );
        let resolution = ImmutableSourceResolution::external_local(SourceContentDigest::derive(
            capture.normalized().content_identity.as_bytes(),
        ));
        let root_request = PackageRootSourceRequest::ExternalLocal {
            requested_root: capture.requested_root().to_path_buf(),
            source_context: context,
        };
        Ok(Self {
            successor_capture: None,
            capture,
            lineage,
            limits,
            resolution,
            root_request,
            navigation: super::PackageSourceNavigation::Root,
            selection: super::PackageSourceSelectionEvidence::Root,
        })
    }

    pub(super) fn capture_git(
        source: &ResolvedGitSource,
        request: GitPackageSourceRequest,
    ) -> Result<Self, String> {
        let navigation = match (request.selection(), source.selected_member()) {
            (PackageSelection::Root, None) => super::PackageSourceNavigation::Root,
            (PackageSelection::Named(_), Some(path)) => {
                super::PackageSourceNavigation::Member(path.clone())
            }
            _ => return Err("Git acquisition has the wrong source selection".into()),
        };
        if source.lineage() != request.acquisition().lineage()
            || source.requested_locator() != request.requested_locator()
            || source.requested_revision() != request.requested_revision()
            || source.transport_profile() != request.transport_profile()
        {
            return Err("Git acquisition does not match the requested root source".into());
        }
        let capture = capture_local_source_input(source.snapshot_root(), source.source_limits())
            .map_err(|error| error.to_string())?;
        if capture.normalized().content_identity != source.content_identity() {
            return Err("captured Git source differs from its authenticated snapshot".into());
        }
        let resolution = git_resolution(source.commit(), source.tree())?;
        Ok(Self {
            successor_capture: None,
            capture,
            lineage: source.lineage().clone(),
            limits: source.source_limits(),
            resolution,
            root_request: PackageRootSourceRequest::Git(request),
            navigation,
            selection: super::PackageSourceSelectionEvidence::Root,
        })
    }

    pub fn source_capture(&self) -> &CapturedLocalSource {
        self.successor_capture.as_ref().unwrap_or(&self.capture)
    }

    pub fn lineage(&self) -> &SourceLineage {
        &self.lineage
    }

    pub fn resolution(&self) -> &ImmutableSourceResolution {
        &self.resolution
    }

    pub(crate) fn root_request(&self) -> &PackageRootSourceRequest {
        &self.root_request
    }

    pub fn successor_capture(&self) -> Option<&CapturedLocalSource> {
        self.successor_capture.as_ref()
    }

    pub const fn limits(&self) -> LocalSourceLimits {
        self.limits
    }

    pub(crate) fn follow_successor(
        &mut self,
        successor: &project_build::PreparedSuccessor,
    ) -> Result<(), String> {
        let next = successor.capture_for(self.source_capture())?;
        self.successor_capture = (next != &self.capture).then(|| next.clone());
        Ok(())
    }

    /// A source continuation may name this acquired package after its Build
    /// issued a named declaration. Reuse final declaration admission for its
    /// lineage and capture, without claiming a completed dependency graph.
    pub fn declared_source_inputs(
        &self,
        activation: &project_build::build_execution::TerminalBuildActivation,
    ) -> Result<package_compilation::PackageCompilationInputs, String> {
        let entries = activation.require_source_acquisition(self.source_capture())?;
        let declaration = activation.project_declaration()?;
        let mut source = self.declare_requests(Some(&declaration), std::iter::empty())?;
        source.custody.build_entries = entries.clone();
        package_compilation::PackageCompilationInputs::new(
            source.identity(),
            declaration.kind(),
            vec![source.source_binding()?],
            Vec::new(),
        )
        .map_err(|errors| format!("cannot admit named query source: {errors:?}"))
    }

    pub fn declare_build(
        &self,
        returned: &project_build::build_execution::ReturnedBuild,
    ) -> Result<DeclaredBuildSource, String> {
        let entries = returned.require_source_acquisition(self.source_capture())?;
        let mut source =
            self.declare_requests(returned.declaration(), returned.source_requests())?;
        source.backings = returned.dependency_backings();
        source.custody.build_entries = entries.clone();
        Ok(source)
    }

    pub fn declare_source_result(
        &self,
        result: &project_build::build_execution::BuildSourceResult<'_>,
    ) -> Result<DeclaredBuildSource, String> {
        let entries = result.require_source_acquisition(self.source_capture())?;
        let mut source = self.declare_requests(result.declaration(), result.source_requests())?;
        source.backings = result.dependency_backings();
        source.custody.build_entries = entries.clone();
        Ok(source)
    }

    pub(crate) fn declare_restored_bundled_build(
        &self,
        declaration: &package_compilation::build_declarations::BuildDeclaration,
        build_entries: package_compilation::PackageBuildEntries,
        requests: &[package_compilation::build_declarations::BuildRequest],
    ) -> Result<DeclaredBuildSource, String> {
        let mut source = self.declare_requests(Some(declaration), requests.iter())?;
        source.custody.build_entries = build_entries;
        Ok(source)
    }

    fn declare_requests<'request>(
        &self,
        declaration: Option<&package_compilation::build_declarations::BuildDeclaration>,
        requests: impl Iterator<Item = &'request package_compilation::build_declarations::BuildRequest>,
    ) -> Result<DeclaredBuildSource, String> {
        let declaration = declaration.ok_or("default Build has no declared named source owner")?;
        let name = match declaration {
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
                return Err("a workspace declaration does not name a Product source owner".into());
            }
        };
        let is_transitive_bundled_compiler_member = matches!(
            &self.lineage,
            SourceLineage::Bundled { directory, .. }
                if super::bundled::is_bundled_compiler_source_directory(directory.as_str())
                    && directory.as_str() != super::bundled::BUNDLED_COMPILER_PACKAGE_DIRECTORY
        );
        if let PackageRootSourceRequest::Bundled { name: requested } = &self.root_request
            && (!matches!(
                declaration,
                package_compilation::build_declarations::BuildDeclaration::Package(_)
            ) || (!is_transitive_bundled_compiler_member
                && name.as_str() != requested.as_str()))
        {
            return Err(format!(
                "bundled package requested as {} must return a Package with that name; its Build declared {}",
                requested.as_str(),
                name.as_str()
            ));
        }
        if let super::PackageSourceSelectionEvidence::GitWorkspace(evidence) = &self.selection
            && name != evidence.plan().selected_member().package_name()
        {
            return Err("returned Build name differs from its executed workspace selection".into());
        }
        let requests = DependencyProjections::from_executed_requests(requests)?;
        let custody = PackageSourceCustody::from_resolved_parts(
            PackageKey::new(name.clone().into(), self.lineage.clone()),
            declaration.kind(),
            self.resolution.clone(),
            super::PackageSourceMaterialization::from_local(self.source_capture().normalized()),
            self.source_capture().canonical_live_root().to_path_buf(),
            self.navigation.clone(),
            self.selection.clone(),
            self.limits,
            requests,
        )
        .with_captured_source(std::sync::Arc::clone(self.source_capture().tree()))
        .with_preparing_source(
            self.successor_capture
                .as_ref()
                .map(|_| self.capture.clone()),
        );
        Ok(DeclaredBuildSource {
            backings: Default::default(),
            custody,
            root_request: self.root_request.clone(),
        })
    }
}

/// The immutable resolution an authenticated Git snapshot names.
pub(super) fn git_resolution(
    commit: &str,
    tree: &str,
) -> Result<ImmutableSourceResolution, String> {
    ImmutableSourceResolution::git(
        GitCommitId::parse_hex(commit).map_err(|error| error.to_string())?,
        GitTreeId::parse_hex(tree).map_err(|error| error.to_string())?,
    )
    .map_err(|error| error.to_string())
}
