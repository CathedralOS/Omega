// We resolve source requests issued by actual `Build` returns. Application code
// executes each acquired source while this owner tracks source custody without
// invoking a compiler. A new source needs one executed declaration, whereas a
// repeated acquisition keeps the first immutable capture and advances the graph
// while still validating this occurrence's role, alias, and dependency edge.

use super::{AcquiredBuildSource, PackageSourceCustody};
use crate::resolution::graph::reconcile::{
    PendingSourceResolution, SourceClosureStep, begin_source_closure,
};
use crate::resolution::graph::{PackageRootSourceRequest, ResolvedPackageSourceClosure};
use package_compilation::{
    CapturedLocalSource, NestedCaptureMemo, PackageCompilationInputs, PackageSourceBinding,
};
use semantic_vocabulary::PackageKeyIdentity;
use std::sync::Arc;

#[derive(Clone)]
pub struct DeclaredBuildSource {
    pub(super) custody: PackageSourceCustody,
    // Sorted by `(DependencyPurpose, ordinal)` for binary search in `PendingBuildSource::backing`.
    pub(super) backings: Vec<(
        (
            package_compilation::build_declarations::DependencyPurpose,
            usize,
        ),
        project_build::build_execution::DependencyBacking,
    )>,
    pub(super) root_request: PackageRootSourceRequest,
}

impl DeclaredBuildSource {
    pub fn package_name(&self) -> &str {
        self.custody.key().name().as_str()
    }

    pub fn require_dependency(&self) -> Result<(), String> {
        if self.custody.role() != crate::declarations::BuildDeclarationKind::Package {
            return Err("Build provider dependency must declare a package".into());
        }
        Ok(())
    }

    pub fn identity(&self) -> PackageKeyIdentity {
        self.custody.key().identity()
    }

    pub(crate) fn key(&self) -> &crate::declarations::PackageKey {
        self.custody.key()
    }

    fn is_empty_backing(backing: &project_build::build_execution::DependencyBacking) -> bool {
        backing.frozen.is_none()
            && backing.programs.is_empty()
            && backing.directories.is_empty()
            && backing.delegated_filesystem.is_none()
            && backing.network.is_none()
    }

    pub(crate) fn backings_are_empty(&self) -> bool {
        self.backings
            .iter()
            .all(|(_, backing)| Self::is_empty_backing(backing))
    }

    pub(crate) fn backing_for(
        &self,
        purpose: package_compilation::build_declarations::DependencyPurpose,
        ordinal: usize,
    ) -> Option<&project_build::build_execution::DependencyBacking> {
        let key = (purpose, ordinal);
        let first = self.backings.first()?;
        match first.0.cmp(&key) {
            std::cmp::Ordering::Equal => return Some(&first.1),
            std::cmp::Ordering::Greater => return None,
            std::cmp::Ordering::Less => {}
        }
        let last_index = self.backings.len() - 1;
        if last_index == 0 {
            return None;
        }
        match self.backings[last_index].0.cmp(&key) {
            std::cmp::Ordering::Equal => return Some(&self.backings[last_index].1),
            std::cmp::Ordering::Less => return None,
            std::cmp::Ordering::Greater => {}
        }
        if last_index == 1 {
            return None;
        }
        self.backings[1..last_index]
            .binary_search_by_key(&key, |(entry, _)| *entry)
            .ok()
            .map(|offset| &self.backings[offset + 1].1)
    }

    pub(crate) fn build_entries(&self) -> &package_compilation::PackageBuildEntries {
        &self.custody.build_entries
    }

    pub fn source_binding(&self) -> Result<PackageSourceBinding, String> {
        let custody = &self.custody;
        let tree = custody
            .captured_source()
            .ok_or("executed source lost its capture")?;
        PackageSourceBinding::new(
            custody.key().identity(),
            custody.key().name().as_str(),
            custody.snapshot_root().to_path_buf(),
        )
        .with_resolution(custody.resolution())
        .with_preparing_source(custody.preparing_source().cloned())
        .with_captured_source(std::sync::Arc::clone(tree))?
        .with_build_entries(custody.build_entries.clone())
    }

    pub fn resolve(self) -> Result<ExecutedSourceResolution, String> {
        let step =
            begin_source_closure::<String>(self.root_request, self.custody, Default::default())
                .map_err(|error| error.to_string())?;
        Ok(ExecutedSourceResolution::from_step(step))
    }
}

pub enum ExecutedSourceResolution {
    Request(PendingBuildSource),
    Complete(ResolvedBuildSources),
}

impl ExecutedSourceResolution {
    pub(super) fn from_step(step: SourceClosureStep) -> Self {
        match step {
            SourceClosureStep::Request(request) => Self::Request(PendingBuildSource { request }),
            SourceClosureStep::Complete(closure) => Self::Complete(ResolvedBuildSources {
                closure: Arc::new(closure),
            }),
        }
    }
}

pub struct PendingBuildSource {
    pub(super) request: PendingSourceResolution,
}

pub enum BuildSourceAcquisition {
    Execute(AcquiredBuildDependency),
    Reused(AcquiredBuildSource, ExecutedSourceResolution),
    Workspace {
        pending: PendingBuildSource,
        workspace: super::AcquiredWorkspaceBuild,
    },
}

impl PendingBuildSource {
    pub(crate) fn requester(&self) -> PackageKeyIdentity {
        self.request.requester().key().identity()
    }

    pub(crate) fn purpose(&self) -> package_compilation::build_declarations::DependencyPurpose {
        self.request.purpose()
    }

    pub(crate) fn dependency_index(&self) -> usize {
        self.request.dependency_index()
    }

    pub(crate) fn explicit_alias(&self) -> Option<&str> {
        self.request
            .source()
            .explicit_alias()
            .map(|alias| alias.as_str())
    }

    pub(crate) fn backing<'a>(
        &self,
        from: &'a DeclaredBuildSource,
    ) -> Option<&'a project_build::build_execution::DependencyBacking> {
        from.backing_for(self.request.purpose(), self.request.dependency_index())
    }

    pub fn select(self, acquired: AcquiredBuildSource) -> Result<BuildSourceAcquisition, String> {
        if let Some(custody) = self
            .request
            .acquired_source(&acquired.lineage, &acquired.navigation)
        {
            if custody.resolution() != &acquired.resolution
                || !custody.matches_requested_content(&acquired.capture)
            {
                return Err(self
                    .request
                    .fail("source requests select conflicting immutable content")
                    .to_string());
            }
            let custody = custody.clone();
            let next = self
                .request
                .complete::<String>(custody)
                .map_err(|error| error.to_string())?;
            return Ok(BuildSourceAcquisition::Reused(
                acquired,
                ExecutedSourceResolution::from_step(next),
            ));
        }
        Ok(BuildSourceAcquisition::Execute(AcquiredBuildDependency {
            pending: self.request,
            acquired,
        }))
    }

    /// Complete a dependency edge directly from a previously settled graph's
    /// verified custody, returning `(reused, next)` so callers preserve
    /// `settled_source_indexes` identically without repeating path/canonicalize
    /// or `find_settled_by_source` work.
    pub(crate) fn complete_settled(
        self,
        custody: crate::resolution::source::PackageSourceCustody,
    ) -> Result<(bool, ExecutedSourceResolution), String> {
        let (reused, next) = self
            .request
            .complete_if_compatible::<String>(custody, || {
                "source requests select conflicting immutable content".to_owned()
            })
            .map_err(|error| error.to_string())?;
        Ok((reused, ExecutedSourceResolution::from_step(next)))
    }
}

pub struct AcquiredBuildDependency {
    pub(super) pending: PendingSourceResolution,
    pub(super) acquired: AcquiredBuildSource,
}

impl AcquiredBuildDependency {
    pub fn acquired_source(&self) -> &AcquiredBuildSource {
        &self.acquired
    }

    pub fn entry_path(&self) -> std::path::PathBuf {
        self.acquired.entry_path()
    }

    pub fn source_capture(&self) -> &CapturedLocalSource {
        self.acquired.source_capture()
    }

    pub fn complete_declared(
        self,
        declared: &DeclaredBuildSource,
    ) -> Result<(PackageKeyIdentity, ExecutedSourceResolution), String> {
        let custody = &declared.custody;
        if custody.key().source_lineage() != &self.acquired.lineage
            || custody.navigation() != &self.acquired.navigation
            || custody.resolution() != &self.acquired.resolution
            || !custody.matches_acquisition(&self.acquired.capture)
        {
            return Err(self
                .pending
                .fail("returned declaration belongs to another acquired source")
                .to_string());
        }
        let identity = declared.identity();
        let step = self
            .pending
            .complete::<String>(custody.clone())
            .map_err(|error| error.to_string())?;
        Ok((identity, ExecutedSourceResolution::from_step(step)))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedBuildSources {
    pub(crate) closure: Arc<ResolvedPackageSourceClosure>,
}

impl ResolvedBuildSources {
    pub(crate) fn into_source_closure(self) -> ResolvedPackageSourceClosure {
        Arc::unwrap_or_clone(self.closure)
    }

    /// A Build encountered while resolving a provider can itself be requested later.
    /// Review it with its own root and only the dependencies reachable from that root.
    pub(crate) fn rooted_at(
        &self,
        declared: &DeclaredBuildSource,
        acquisition: &AcquiredBuildSource,
    ) -> Result<Self, String> {
        let root = &declared.custody;
        if self.closure.graph().root() == root.key()
            && self.closure.source_requests().root().request() == &acquisition.root_request
            && root.selection_evidence() == &acquisition.selection
        {
            return Ok(self.clone());
        }
        // Two requests can reach the same captured package through different Git revisions.
        // Begin with this request's selection and follow the dependency edges already checked.
        let mut step = begin_source_closure::<String>(
            acquisition.root_request.clone(),
            root.clone()
                .with_selection_evidence(acquisition.selection.clone()),
            Default::default(),
        )
        .map_err(|error| error.to_string())?;
        loop {
            let request = match step {
                SourceClosureStep::Complete(closure) => {
                    return Ok(Self {
                        closure: Arc::new(closure),
                    });
                }
                SourceClosureStep::Request(request) => request,
            };
            let edge = self
                .closure
                .graph()
                .package(request.requester().key())
                .and_then(|node| {
                    node.dependencies().iter().find(|edge| {
                        edge.purpose() == request.purpose()
                            && edge.dependency_index() == request.dependency_index()
                    })
                })
                .ok_or("settled package has no source for this dependency request")?;
            let child = self
                .closure
                .custody(edge.target())
                .ok_or("settled dependency has no captured source")?;
            step = request
                .complete::<String>(child.clone())
                .map_err(|error| error.to_string())?;
        }
    }

    pub fn root(&self) -> PackageKeyIdentity {
        self.closure.graph().root().identity()
    }

    pub fn join_source_result(
        &self,
        root: PackageKeyIdentity,
        result: &mut project_build::build_execution::BuildSourceResult<'_>,
    ) -> Result<PackageCompilationInputs, String> {
        self.join_source_result_with_memo(root, result, &mut NestedCaptureMemo::default())
    }

    pub(crate) fn join_source_result_with_memo(
        &self,
        root: PackageKeyIdentity,
        result: &mut project_build::build_execution::BuildSourceResult<'_>,
        nested: &mut NestedCaptureMemo,
    ) -> Result<PackageCompilationInputs, String> {
        let custody = if self.closure.graph().root().identity() == root {
            self.closure
                .custody(self.closure.graph().root())
                .ok_or("Build does not belong to this resolved source graph")?
        } else {
            self.closure
                .custodies()
                .iter()
                .find(|custody| custody.key().identity() == root)
                .ok_or("Build does not belong to this resolved source graph")?
        };
        let requests =
            crate::declarations::dependencies::read::DependencyProjections::from_executed_requests(
                result.source_requests(),
            )?;
        if &requests != custody.dependency_projections() {
            return Err("Build source requests differ from the executed acquisition ledger".into());
        }
        let node = self
            .closure
            .graph()
            .package(custody.key())
            .ok_or("resolved source has no graph node")?;
        let selections = node
            .dependencies()
            .iter()
            .map(
                |dependency| project_build::build_execution::BuildDependencySelection {
                    purpose: dependency.purpose(),
                    request_ordinal: dependency.dependency_index(),
                    package: dependency.target().identity(),
                },
            )
            .collect::<Vec<_>>();
        let inputs = self.compilation_inputs_for_key(custody.key(), nested)?;
        result.join_dependency_sources(&inputs, &selections)?;
        Ok(inputs)
    }

    pub fn compilation_inputs(
        &self,
        root: PackageKeyIdentity,
    ) -> Result<PackageCompilationInputs, String> {
        self.compilation_inputs_with_memo(root, &mut NestedCaptureMemo::default())
    }

    pub(crate) fn compilation_inputs_with_memo(
        &self,
        root: PackageKeyIdentity,
        nested: &mut NestedCaptureMemo,
    ) -> Result<PackageCompilationInputs, String> {
        let custody = if self.closure.graph().root().identity() == root {
            self.closure
                .custody(self.closure.graph().root())
                .ok_or("requested package does not belong to the resolved Build source graph")?
        } else {
            self.closure
                .custodies()
                .iter()
                .find(|custody| custody.key().identity() == root)
                .ok_or("requested package does not belong to the resolved Build source graph")?
        };
        self.compilation_inputs_for_key(custody.key(), nested)
    }

    /// Exact, zero-allocation fast check that `self` induces the identical
    /// `PackageCompilationSourceInputs` at `settled_root` as `settled_graph`.
    /// Returns `true` only when `settled_root` has the same role in both
    /// closures and every package in `settled_graph` has identical custody and
    /// outgoing dependency edges in `self`.
    pub(crate) fn agrees_with_settled_graph(
        &self,
        settled_root: &crate::declarations::PackageKey,
        settled_graph: &Self,
    ) -> bool {
        if settled_graph.closure.graph().root() != settled_root {
            return false;
        }
        let outer_role = if settled_root == self.closure.graph().root() {
            self.closure.root_role()
        } else {
            crate::declarations::BuildDeclarationKind::Package
        };
        if outer_role != settled_graph.closure.root_role() {
            return false;
        }
        let outer_custodies = self.closure.custodies();
        let outer_packages = self.closure.graph().packages();
        let inner_custodies = settled_graph.closure.custodies();
        let inner_packages = settled_graph.closure.graph().packages();
        if inner_custodies.len() != inner_packages.len()
            || outer_custodies.len() != outer_packages.len()
        {
            return false;
        }
        for (inner_custody, inner_node) in inner_custodies.iter().zip(inner_packages.iter()) {
            let Some(outer_slot) = self.closure.graph().package_position(inner_custody.key())
            else {
                return false;
            };
            if outer_custodies[outer_slot] != *inner_custody
                || outer_packages[outer_slot] != *inner_node
            {
                return false;
            }
        }
        true
    }

    fn compilation_inputs_for_key(
        &self,
        root: &crate::declarations::PackageKey,
        nested: &mut NestedCaptureMemo,
    ) -> Result<PackageCompilationInputs, String> {
        crate::resolution::PackageCompilationScope::new(&self.closure, root)
            .compilation_inputs_reusing(&mut None, nested)
            .map_err(|errors| format!("cannot join executed source graph: {errors:?}"))
    }
}
