// We drive multi-step Git workspace catalog acquisition, retaining
// authenticated root and member captures before selecting one package source.

use super::acquisition::{AcquiredSourceSelection, SourceAcquisitionOrigin, git_resolution};
use super::workspace_path::source_relative_path;
use super::{
    AcquiredBuildSource, BuildSourceAcquisitions, GitPackageSourceRequest, PackageSourceNavigation,
    PackageSourceSelectionEvidence,
};
use crate::declarations::dependencies::read::{DependencyPurpose, DependencyUse, PackageSelection};
use crate::resolution::graph::PackageRootSourceRequest;
use build_consent::source_acquisition::git::resolution::{
    GitWorkspaceCatalog, GitWorkspaceSession,
};
use build_consent::source_acquisition::{ImmutableSourceResolution, LocalSourceLimits};
use package_compilation::CapturedLocalSource;
use package_compilation::build_declarations::{BuildDeclaration, WorkspaceMemberPath};
use project_build::build_execution::SourceBuildDeclaration;
use std::path::Path;
use std::sync::Arc;

/// The registration belongs to the Build that chose this successor. A source
/// file can run more than once with different admitted inputs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CatalogPreparation {
    pub ordinal: usize,
    pub successor: package_compilation::build_declarations::BuildEntryPath,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CatalogInput {
    pub preparation: Option<CatalogPreparation>,
    pub purpose: DependencyPurpose,
    pub ordinal: usize,
    pub request: DependencyUse,
    pub graph: Arc<super::ResolvedBuildSources>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkspaceMemberObservation {
    declaration: SourceBuildDeclaration,
    pub(crate) source: super::PackageSourceCustody,
    pub(crate) inputs: Vec<CatalogInput>,
}

impl WorkspaceMemberObservation {
    pub(crate) fn new(
        acquired: &AcquiredBuildSource,
        declaration: SourceBuildDeclaration,
        result: &project_build::build_execution::BuildSourceResult<'_>,
        inputs: Vec<CatalogInput>,
    ) -> Result<Self, String> {
        if Some(declaration.declaration()) != result.declaration() {
            return Err("workspace observation belongs to another returned declaration".into());
        }
        if acquired.source_capture() != declaration.source_capture() {
            return Err("workspace observation belongs to another source capture".into());
        }
        let source = acquired.declare_source_result(result)?.custody;
        Ok(Self {
            declaration,
            source,
            inputs,
        })
    }

    pub fn declaration(&self) -> &SourceBuildDeclaration {
        &self.declaration
    }
}

pub struct AcquiredWorkspaceBuild {
    source: GitWorkspaceSession,
    request: GitPackageSourceRequest,
    root: AcquiredBuildSource,
}

pub struct AcquiredWorkspaceMembers {
    source: Arc<GitWorkspaceCatalog>,
    request: GitPackageSourceRequest,
    root: SourceBuildDeclaration,
    root_inputs: Vec<CatalogInput>,
    members: Vec<(WorkspaceMemberPath, AcquiredBuildSource)>,
}

pub(super) struct ExecutedWorkspace {
    source: Arc<GitWorkspaceCatalog>,
    resolution: ImmutableSourceResolution,
    acquisition: build_consent::source_acquisition::GitSourceRequest,
    root: SourceBuildDeclaration,
    root_inputs: Vec<CatalogInput>,
    members: Vec<(
        WorkspaceMemberPath,
        AcquiredBuildSource,
        WorkspaceMemberObservation,
    )>,
}

impl AcquiredWorkspaceBuild {
    pub fn acquired_source(&self) -> &AcquiredBuildSource {
        &self.root
    }

    pub fn source_capture(&self) -> &CapturedLocalSource {
        self.root.source_capture()
    }
    pub fn entry_path(&self) -> std::path::PathBuf {
        self.source_capture()
            .canonical_live_root()
            .join("build.omg")
    }

    fn members(
        self,
        storage: &build_consent::source_acquisition::SourceResolver,
        root: SourceBuildDeclaration,
        root_inputs: Vec<CatalogInput>,
    ) -> Result<AcquiredWorkspaceMembers, String> {
        if !root.is_settled() || root.source_capture() != self.root.source_capture() {
            return Err("workspace catalog return does not match its acquired source".into());
        }
        let BuildDeclaration::Workspace(workspace) = root.declaration() else {
            return Err("named package selection requires an executed workspace".into());
        };
        if workspace.members.len() > super::git::workspace::MAX_WORKSPACE_MEMBERS {
            return Err("workspace catalog exceeds its member resource limit".into());
        }
        let paths = workspace
            .members
            .iter()
            .map(source_relative_path)
            .collect::<Vec<_>>();
        let catalog = Arc::new(
            self.source
                .open_members(storage, &paths)
                .map_err(|error| error.to_string())?,
        );
        let mut members = Vec::with_capacity(workspace.members.len());
        let mut entries = 0usize;
        let mut bytes = 0u64;
        // Re-project each member's subtree directly from the authenticated root
        // capture and compare it against the materialized member checkout so a
        // workspace member cannot diverge from the root commit tree.
        for (path, relative_member_path) in workspace.members.iter().zip(paths) {
            let prefix = Path::new(path.as_str());
            let mut found_dir = false;
            let mut projected = Vec::new();
            let mut member_bytes = 0u64;
            let mut bytes_overflowed = false;
            for (entry, node) in root.source_capture().tree().entries() {
                if entry == prefix {
                    if matches!(
                        node,
                        build_consent::source_acquisition::capture::CapturedSourceNode::Directory
                    ) {
                        found_dir = true;
                    }
                    continue;
                }
                let Ok(relative) = entry.strip_prefix(prefix) else {
                    continue;
                };
                if relative.as_os_str().is_empty() {
                    continue;
                }
                if let build_consent::source_acquisition::capture::CapturedSourceNode::File {
                    bytes: content,
                    ..
                } = node
                {
                    match u64::try_from(content.len())
                        .ok()
                        .and_then(|len| member_bytes.checked_add(len))
                    {
                        Some(next) => member_bytes = next,
                        None => bytes_overflowed = true,
                    }
                }
                projected.push((relative.to_path_buf(), node.clone()));
            }
            if !found_dir {
                return Err(format!(
                    "workspace member `{}` is not an authenticated directory",
                    path.as_str()
                ));
            }
            if bytes_overflowed {
                return Err("workspace inventory byte count overflowed".into());
            }
            entries = entries
                .checked_add(projected.len())
                .ok_or("workspace inventory entry count overflowed")?;
            bytes = bytes
                .checked_add(member_bytes)
                .ok_or("workspace inventory byte count overflowed")?;
            if entries > self.root.limits.max_entries || bytes > self.root.limits.max_bytes {
                return Err(
                    "workspace catalog exceeds its captured-inventory resource ceiling".into(),
                );
            }
            let expected =
                build_consent::source_acquisition::capture::CapturedSourceTree::new(projected)
                    .map_err(|error| error.to_string())?;
            let materialized = catalog
                .materialize(storage, &relative_member_path)
                .map_err(|error| error.to_string())?;
            let acquired = AcquiredBuildSource::capture_git(&materialized, self.request.clone())?;
            let capture = acquired.capture;
            if capture.tree().as_ref() != &expected {
                return Err(
                    "workspace member capture differs from its authenticated subtree".into(),
                );
            }
            members.push((
                path.clone(),
                AcquiredBuildSource {
                    successor_capture: None,
                    capture,
                    lineage: self.root.lineage.clone(),
                    limits: self.root.limits,
                    resolution: self.root.resolution.clone(),
                    root_request: PackageRootSourceRequest::Git(self.request.clone()),
                    navigation: PackageSourceNavigation::Member(relative_member_path),
                    selection: PackageSourceSelectionEvidence::Root,
                },
            ));
        }
        Ok(AcquiredWorkspaceMembers {
            source: catalog,
            request: self.request,
            root,
            root_inputs,
            members,
        })
    }
}

impl AcquiredWorkspaceMembers {
    pub fn sources(&self) -> impl Iterator<Item = &AcquiredBuildSource> {
        self.members.iter().map(|(_, source)| source)
    }
}

impl BuildSourceAcquisitions<'_> {
    pub(super) fn acquire_workspace_member(
        &mut self,
        request: GitPackageSourceRequest,
        selected: &crate::declarations::PackageName,
        limits: LocalSourceLimits,
    ) -> Result<AcquiredSourceSelection, String> {
        if let Some(workspace) = self
            .workspaces
            .iter()
            .find(|workspace| &workspace.acquisition == request.acquisition())
        {
            let source = workspace.select(request, selected)?;
            return self
                .retain_source(source)
                .map(AcquiredSourceSelection::Source);
        }
        let declarations = super::git::workspace::git_workspace_declaration_limits();
        let recorded = self
            .options
            .exact_revision(request.acquisition())
            .map_err(|error| error.to_string())?;
        let storage = self.storage.get()?;
        let source = if let Some(recorded) = recorded {
            GitWorkspaceSession::open_at_revision(
                storage,
                request.acquisition(),
                &recorded.commit,
                recorded.tree.as_ref(),
                recorded.acquisition,
                limits,
                declarations,
            )
        } else {
            GitWorkspaceSession::open(storage, request.acquisition(), None, limits, declarations)
        }
        .map_err(|error| error.to_string())?;
        let capture = source
            .capture_inventory(storage)
            .map_err(|error| error.to_string())?;
        let root = self.retain_source(AcquiredBuildSource {
            successor_capture: None,
            capture,
            lineage: request.acquisition().lineage().clone(),
            limits,
            resolution: git_resolution(source.commit(), source.tree())?,
            root_request: PackageRootSourceRequest::Git(request.clone()),
            navigation: PackageSourceNavigation::Root,
            selection: PackageSourceSelectionEvidence::Root,
        })?;
        Ok(AcquiredSourceSelection::Workspace(AcquiredWorkspaceBuild {
            source,
            request,
            root,
        }))
    }

    pub(crate) fn workspace_members(
        &mut self,
        workspace: AcquiredWorkspaceBuild,
        root: SourceBuildDeclaration,
        root_inputs: Vec<CatalogInput>,
    ) -> Result<AcquiredWorkspaceMembers, String> {
        let storage = self.storage.get()?;
        let mut members = workspace.members(storage, root, root_inputs)?;
        for (_, source) in &mut members.members {
            *source = self.retain_source(source.clone())?;
        }
        Ok(members)
    }

    pub fn complete_workspace(
        &mut self,
        acquired: AcquiredWorkspaceMembers,
        declarations: Vec<WorkspaceMemberObservation>,
    ) -> Result<AcquiredBuildSource, String> {
        if acquired.members.len() != declarations.len()
            || acquired
                .members
                .iter()
                .zip(&declarations)
                .any(|((_, source), declaration)| {
                    source.source_capture() != declaration.declaration().source_capture()
                })
        {
            return Err("workspace observations differ from their acquired member roster".into());
        }
        let PackageSelection::Named(selected) = acquired.request.selection() else {
            return Err("workspace acquisition lost its selected package name".into());
        };
        let selected = selected.clone();
        let session = acquired.source.session();
        let resolution = git_resolution(session.commit(), session.tree())?;
        let workspace = ExecutedWorkspace {
            source: acquired.source,
            root: acquired.root,
            root_inputs: acquired.root_inputs,
            resolution,
            acquisition: acquired.request.acquisition().clone(),
            members: acquired
                .members
                .into_iter()
                .zip(declarations)
                .map(|((path, source), declaration)| (path, source, declaration))
                .collect(),
        };
        let result = workspace.select(acquired.request, &selected)?;
        self.workspaces.push(workspace);
        self.retain_source(result)
    }

    pub(super) fn acquire_workspace_path(
        &self,
        requester: SourceAcquisitionOrigin<'_>,
        location: &str,
    ) -> Result<AcquiredBuildSource, String> {
        let workspace = self
            .workspaces
            .iter()
            .find(|workspace| {
                workspace.source.session().request().lineage() == requester.lineage
                    && &workspace.resolution == requester.resolution
            })
            .ok_or(
                "Git-relative Path has no executed workspace catalog at its repository resolution",
            )?;
        let base = match requester.navigation {
            PackageSourceNavigation::Root => None,
            PackageSourceNavigation::Member(path) => Some(path.as_str()),
        };
        let path = super::workspace_path::normalize_member_path(base, location)?;
        let (_, _, declaration) = workspace
            .members
            .iter()
            .find(|(member, _, _)| member == &path)
            .ok_or_else(|| {
                format!(
                    "Git-relative Path selects undeclared workspace member `{}`",
                    path.as_str()
                )
            })?;
        let name = match declaration.declaration().declaration() {
            BuildDeclaration::Package(package) => &package.name,
            BuildDeclaration::Application(application) => &application.name,
            BuildDeclaration::SharedLibrary(library) => &library.name,
            BuildDeclaration::Workspace(_) => {
                return Err("a workspace member cannot itself be a catalog".into());
            }
        };
        let selected = crate::declarations::PackageName::parse(name.as_str())
            .map_err(|error| error.to_string())?;
        let request = GitPackageSourceRequest::new(
            workspace.acquisition.clone(),
            PackageSelection::Named(selected.clone()),
        );
        workspace.select(request, &selected)
    }
}

impl ExecutedWorkspace {
    fn select(
        &self,
        request: GitPackageSourceRequest,
        selected: &crate::declarations::PackageName,
    ) -> Result<AcquiredBuildSource, String> {
        let selected =
            package_compilation::build_declarations::ProjectName::parse(selected.as_str())
                .map_err(|error| error.to_string())?;
        let evidence = super::GitWorkspaceSelectionEvidence::from_executed(
            &selected,
            self.root.clone(),
            self.root_inputs.clone(),
            self.members
                .iter()
                .map(|(_, _, declaration)| declaration.clone())
                .collect(),
        )?;
        let path = evidence.plan().selected_member_path();
        let (_, source, _) = self
            .members
            .iter()
            .find(|(member, _, _)| member == path)
            .ok_or("executed workspace lost its selected member")?;
        let mut source = source.clone();
        source.root_request = PackageRootSourceRequest::Git(request);
        source.selection = PackageSourceSelectionEvidence::GitWorkspace(evidence);
        Ok(source)
    }
}
