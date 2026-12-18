// Snapshot publication for one declared member of an authenticated Git
// workspace (`materialize_member`).
//
// After `GitWorkspaceSession` opens the root and requested member declarations
// through `declarations`, `materialize_member` projects only the selected member
// subtree from the authenticated tree graph, records `GitWorkspaceProjectionCustody`,
// and publishes the read-only member snapshot into `member_lane`.

// Why we scope member publication by repository namespace instead of content alone:
// Identical Git member subtrees can belong to distinct package lineages that
// require disjoint physical source roots, so we retain a repository-specific
// child directory (`member_lane.retain_child(repository_namespace)`) rather than
// sharing a content-only member namespace.

use super::GitMaterializedSource;
use crate::source_acquisition::error::SourceResolveError;
use crate::source_acquisition::git::cache::repository::VerifiedGitRepository;
use crate::source_acquisition::git::executable::GitExecutor;
use crate::source_acquisition::git::objects::{
    AuthenticatedGitTreeInspection, GitTreeProjectionRequest,
};
use crate::source_acquisition::git::snapshot::publish_git_member_snapshot;
use crate::source_acquisition::git::workspace::{
    GitWorkspaceDeclaration, GitWorkspaceProjectionCustody,
};
use crate::source_acquisition::limits::LocalSourceLimits;
use crate::source_acquisition::storage::RetainedStorageLane;

pub(super) mod declarations;

pub(super) fn materialize_member(
    inspection: &AuthenticatedGitTreeInspection,
    executor: &GitExecutor,
    repository: &VerifiedGitRepository,
    member_lane: &RetainedStorageLane,
    limits: LocalSourceLimits,
    root_declaration: GitWorkspaceDeclaration,
    member_declarations: Vec<GitWorkspaceDeclaration>,
    selected_member_path: crate::source_acquisition::SourceRelativePath,
) -> Result<GitMaterializedSource, SourceResolveError> {
    let projection = inspection.project(
        executor,
        repository,
        &GitTreeProjectionRequest::new(
            std::iter::empty(),
            selected_member_path.as_str().as_bytes().to_vec(),
        ),
        limits,
    )?;
    let member = projection.into_member();
    let materialized_tree = member.tree_oid().to_owned();
    let workspace_projection = GitWorkspaceProjectionCustody::new(
        root_declaration,
        member_declarations,
        selected_member_path,
        materialized_tree.clone(),
    );
    let repository_namespace = repository
        .entry_name
        .to_str()
        .expect("compiler-generated Git cache names are ASCII");
    let scoped_member_lane = member_lane.retain_child(repository_namespace)?;
    let (snapshot_root, local) = publish_git_member_snapshot(
        executor,
        &scoped_member_lane,
        &materialized_tree,
        member.into_entries(),
        limits,
    )?;

    Ok(GitMaterializedSource {
        materialized_tree,
        snapshot_root,
        local,
        workspace_projection: Some(workspace_projection),
    })
}
