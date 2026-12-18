// Staged workspace discovery (`GitWorkspaceSession`, `GitWorkspaceCatalog`)
// over one authenticated, pinned Git tree.
//
// Build execution may pause between reading the root `build.omg` catalog,
// requesting member declarations, and materializing a selected member package.
// `GitWorkspaceSession::open` (or `open_at_revision`) pins one authenticated
// commit and root tree, holds the payload-free `AuthenticatedGitTreeInspection`
// graph and root declaration, and lets `open_members` read only the requested
// `<member>/build.omg` blobs offline against that pinned revision. Once the
// caller chooses a member from the resulting `GitWorkspaceCatalog`,
// `materialize` projects and publishes only that member through
// `workspace_member`.

// Scope boundary: staged sessions keep unselected package payloads unopened
// across build pauses. When root `Build` evaluation needs the full repository
// inventory, `inventory::capture_inventory` reads it into memory without
// writing a disk snapshot or widening any selected member's source budget.

use super::GitExactRevisionAcquisition;
use super::acquisition::{
    resolve_git_source_from_retained_cache, with_git_repository_from_retained_cache,
};
use super::selection::{ExactGitRevision, GitRevisionSelection};
use super::workspace_member::{declarations, materialize_member};
use crate::source_acquisition::git::executable::selection::resolver_package_controlled_roots;
use crate::source_acquisition::git::objects::{
    AuthenticatedGitTreeInspection, inspect_git_tree_graph,
};
use crate::source_acquisition::git::request::GitSourceRequest;
use crate::source_acquisition::git::workspace::{
    GitWorkspaceDeclaration, GitWorkspaceDeclarationLimits,
};
use crate::source_acquisition::{
    GitCommitId, GitTreeId, LocalSourceLimits, ResolvedGitSource, SourceRelativePath,
    SourceResolveError, SourceResolver,
};

mod inventory;

#[derive(Debug)]
pub struct GitWorkspaceSession {
    request: GitSourceRequest,
    commit: String, // Authenticated hex commit OID pinned by `open` or `open_at_revision`.
    tree: String,   // Authenticated root tree OID corresponding to `commit`.
    inspection: AuthenticatedGitTreeInspection, // Payload-free tree graph; blobs stay unopened until explicitly requested.
    root: GitWorkspaceDeclaration,              // Authenticated root `build.omg` declaration.
    limits: LocalSourceLimits, // Compiler-bounded source limits applied to member materialization.
    declaration_limits: GitWorkspaceDeclarationLimits,
}

#[derive(Debug)]
pub struct GitWorkspaceCatalog {
    session: GitWorkspaceSession,
    members: Vec<GitWorkspaceDeclaration>, // Authenticated `<member>/build.omg` roster; `materialize` only accepts members in this list.
}

impl GitWorkspaceSession {
    pub fn open(
        storage: &SourceResolver,
        request: &GitSourceRequest,
        pin: Option<&crate::source_acquisition::GitAcquisitionPin>,
        limits: LocalSourceLimits,
        declaration_limits: GitWorkspaceDeclarationLimits,
    ) -> Result<Self, SourceResolveError> {
        Self::acquire(
            storage,
            request,
            limits,
            declaration_limits,
            GitRevisionSelection::Ordinary(pin),
        )
    }

    pub fn open_at_revision(
        storage: &SourceResolver,
        request: &GitSourceRequest,
        commit: &GitCommitId,
        tree: Option<&GitTreeId>,
        acquisition: GitExactRevisionAcquisition,
        limits: LocalSourceLimits,
        declaration_limits: GitWorkspaceDeclarationLimits,
    ) -> Result<Self, SourceResolveError> {
        let revision = ExactGitRevision::new(request, commit, tree, acquisition)?;
        Self::acquire(
            storage,
            request,
            limits,
            declaration_limits,
            GitRevisionSelection::Exact(&revision),
        )
    }

    fn acquire(
        storage: &SourceResolver,
        request: &GitSourceRequest,
        limits: LocalSourceLimits,
        declaration_limits: GitWorkspaceDeclarationLimits,
        selection: GitRevisionSelection<'_>,
    ) -> Result<Self, SourceResolveError> {
        let limits = limits.compiler_bounded();
        storage.verify_path_identity()?;
        let lane = storage.git_sources();
        let controlled_roots = resolver_package_controlled_roots(&[lane.path()])?;
        let result = with_git_repository_from_retained_cache(
            storage.primary_git()?,
            &controlled_roots,
            request,
            lane.path(),
            lane.directory(),
            limits,
            selection,
            |executor, repository, commit, tree, limits| {
                let inspection = inspect_git_tree_graph(executor, repository, tree)?;
                let root = declarations::open_root(
                    &inspection,
                    executor,
                    repository,
                    limits,
                    declaration_limits,
                )?;
                Ok(Self {
                    request: request.clone(),
                    commit: commit.to_owned(),
                    tree: tree.to_owned(),
                    inspection,
                    root,
                    limits,
                    declaration_limits,
                })
            },
            |evidence, _lock, _root| Ok(evidence),
        );
        storage.verify_path_identity()?;
        result
    }

    pub fn acquisition_pin(&self) -> crate::source_acquisition::GitAcquisitionPin {
        crate::source_acquisition::GitAcquisitionPin::authenticated_revision(
            &self.request,
            self.commit.clone(),
            self.tree.clone(),
        )
    }
    pub fn source_limits(&self) -> LocalSourceLimits {
        self.limits
    }

    pub fn request(&self) -> &GitSourceRequest {
        &self.request
    }
    pub fn commit(&self) -> &str {
        &self.commit
    }
    pub fn tree(&self) -> &str {
        &self.tree
    }
    pub fn root_declaration(&self) -> &GitWorkspaceDeclaration {
        &self.root
    }

    pub fn open_members(
        self,
        storage: &SourceResolver,
        paths: &[SourceRelativePath],
    ) -> Result<GitWorkspaceCatalog, SourceResolveError> {
        storage.verify_path_identity()?;
        let lane = storage.git_sources();
        let controlled_roots = resolver_package_controlled_roots(&[lane.path()])?;
        let revision = self.recorded_revision()?;
        let result = with_git_repository_from_retained_cache(
            storage.primary_git()?,
            &controlled_roots,
            &self.request,
            lane.path(),
            lane.directory(),
            self.limits,
            GitRevisionSelection::Exact(&revision),
            |executor, repository, _commit, _tree, limits| {
                declarations::open_members(
                    &self.inspection,
                    executor,
                    repository,
                    &self.root,
                    paths,
                    limits,
                    self.declaration_limits,
                )
            },
            |evidence, _lock, _root| Ok(evidence),
        );
        storage.verify_path_identity()?;
        let members = result?;
        Ok(GitWorkspaceCatalog {
            session: self,
            members,
        })
    }

    fn recorded_revision(&self) -> Result<ExactGitRevision, SourceResolveError> {
        let commit = GitCommitId::parse_hex(&self.commit).map_err(|error| {
            SourceResolveError::GitObjectInvalid {
                oid: self.commit.clone(),
                message: error.to_string(),
            }
        })?;
        let tree = GitTreeId::parse_hex(&self.tree).map_err(|error| {
            SourceResolveError::GitObjectInvalid {
                oid: self.tree.clone(),
                message: error.to_string(),
            }
        })?;
        ExactGitRevision::new(
            &self.request,
            &commit,
            Some(&tree),
            GitExactRevisionAcquisition::Offline,
        )
    }
}

impl GitWorkspaceCatalog {
    pub fn session(&self) -> &GitWorkspaceSession {
        &self.session
    }
    pub fn member_declarations(&self) -> &[GitWorkspaceDeclaration] {
        &self.members
    }

    pub fn materialize(
        &self,
        storage: &SourceResolver,
        selected: &SourceRelativePath,
    ) -> Result<ResolvedGitSource, SourceResolveError> {
        if !self
            .members
            .iter()
            .any(|member| member.member_path() == Some(selected))
        {
            return Err(SourceResolveError::GitTreeInvalid {
                path: selected.as_str().as_bytes().to_vec(),
                message: "selected member is absent from the acquired declaration roster"
                    .to_owned(),
            });
        }
        storage.verify_path_identity()?;
        let git_lane = storage.git_sources();
        let member_lane = storage.workspace_members();
        let revision = self.session.recorded_revision()?;
        let result = resolve_git_source_from_retained_cache(
            storage.primary_git()?,
            &[git_lane, member_lane],
            &self.session.request,
            self.session.limits,
            GitRevisionSelection::Exact(&revision),
            |executor, repository, _tree, limits| {
                materialize_member(
                    &self.session.inspection,
                    executor,
                    repository,
                    member_lane,
                    limits,
                    self.session.root.clone(),
                    self.members.clone(),
                    selected.clone(),
                )
            },
        );
        storage.verify_path_identity()?;
        result
    }
}
