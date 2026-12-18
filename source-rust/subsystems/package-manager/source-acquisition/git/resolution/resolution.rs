// Git source resolution lifecycle from validated request through authenticated
// immutable snapshot issuance.
//
// We coordinate Git acquisition across four stages: `acquisition` opens or
// creates the retained bare-repository cache entry under an entry lock and
// verifies lane path identities around the entire resolution; `repository`
// selects or fetches the target commit and authenticates the commit and root
// tree objects; a materializer (`materialize_whole_git_source` for whole
// repositories, or `tree_session` for staged workspace catalog discovery that
// publishes one member through `workspace_member`) authenticates and publishes
// the selected snapshot; and `issuance` re-verifies snapshot bytes and retained
// storage custody before returning `ResolvedGitSource`.

// Why selection intent is separated from authenticated source custody:
// Callers may resolve a floating selector (`resolve_git_source_in_lane`), reuse
// an operation-local acquisition pin (`resolve_git_source_from_pin_in_lane`),
// or reconstruct an exact recorded commit and tree from a lockfile
// (`resolve_git_source_at_revision_in_lane` with `Offline` or `AllowFetch`).
// `selection` and `exact_objects` isolate when transport is permitted so an
// offline or pinned lookup never drifts to a new ref or mistakes a missing
// historical object for cache corruption.

// Unit tests for bounded fetch filtering and issuance custody live in `tests/`.

use super::request::GitSourceRequest;
#[cfg(test)]
use crate::source_acquisition::SourceResolver;
use crate::source_acquisition::error::SourceResolveError;
use crate::source_acquisition::git::cache::repository::VerifiedGitRepository;
use crate::source_acquisition::git::executable::GitExecutor;
use crate::source_acquisition::git::executable::selection::PrimaryGitSelection;
use crate::source_acquisition::git::objects::inspect_git_tree;
use crate::source_acquisition::git::snapshot::resolve_git_snapshot;
use crate::source_acquisition::git::workspace::GitWorkspaceProjectionCustody;
use crate::source_acquisition::limits::LocalSourceLimits;
use crate::source_acquisition::observations::resolved::ResolvedGitSource;
use crate::source_acquisition::storage::RetainedStorageLane;
use crate::source_acquisition::tree::ResolvedLocalSource;
use acquisition::resolve_whole_git_source_from_retained_lanes;
pub use exact_revision::{GitExactRevisionAcquisition, resolve_git_source_at_revision_in_lane};
pub use pinned_source::resolve_git_source_from_pin_in_lane;
use selection::GitRevisionSelection;
use std::ffi::OsString;
use std::path::PathBuf;
pub use tree_session::{GitWorkspaceCatalog, GitWorkspaceSession};

mod acquisition;
mod exact_objects;
mod exact_revision;
mod issuance;
mod pinned_source;
mod repository;
mod selection;
#[path = "tree_session/tree_session.rs"]
mod tree_session;
#[path = "workspace_member/workspace_member.rs"]
mod workspace_member;

#[cfg(test)]
mod tests;

pub fn resolve_git_source_in_lane(
    primary_git: &PrimaryGitSelection,
    request: &GitSourceRequest,
    lane: &RetainedStorageLane,
    limits: LocalSourceLimits,
) -> Result<ResolvedGitSource, SourceResolveError> {
    resolve_whole_git_source_from_retained_lanes(
        primary_git,
        &[lane],
        request,
        limits,
        GitRevisionSelection::Ordinary(None),
    )
}

#[cfg(test)]
pub(crate) fn resolve_git_source(
    request: &GitSourceRequest,
    resolver: &SourceResolver,
    limits: LocalSourceLimits,
) -> Result<ResolvedGitSource, SourceResolveError> {
    resolver.verify_path_identity()?;
    let result = resolve_git_source_in_lane(
        resolver.primary_git()?,
        request,
        resolver.git_sources(),
        limits,
    );
    resolver.verify_path_identity()?;
    result
}

struct GitMaterializedSource {
    pub(super) materialized_tree: String, // Equals the root tree for whole repos; holds the member subtree OID for workspace projections.
    pub(super) snapshot_root: PathBuf,
    pub(super) local: ResolvedLocalSource,
    pub(super) workspace_projection: Option<GitWorkspaceProjectionCustody>, // `Some` only when materialized from a workspace member.
}

fn materialize_whole_git_source(
    executor: &GitExecutor,
    repository: &VerifiedGitRepository,
    tree: &str,
    limits: LocalSourceLimits,
) -> Result<GitMaterializedSource, SourceResolveError> {
    let entries = inspect_git_tree(executor, repository, tree, limits)?;
    let (snapshot_root, local) = resolve_git_snapshot(executor, repository, tree, entries, limits)?;
    Ok(GitMaterializedSource {
        materialized_tree: tree.to_owned(),
        snapshot_root,
        local,
        workspace_projection: None,
    })
}

// We pass `--filter=blob:limit=<max_bytes + 1>` so any single blob exceeding the
// package byte ceiling is omitted during fetch and rejected before admission.
pub(crate) fn bounded_git_fetch_arguments(
    fetch_locator: &str,
    requested_rev: &str,
    limits: LocalSourceLimits,
) -> Vec<OsString> {
    let first_inadmissible_blob_size = limits
        .max_bytes
        .checked_add(1)
        .expect("compiler-owned Git source byte ceiling leaves room for one sentinel byte");
    vec![
        OsString::from("fetch"),
        OsString::from("--quiet"),
        OsString::from("--depth=1"),
        OsString::from("--no-tags"),
        OsString::from("--no-recurse-submodules"),
        OsString::from(format!(
            "--filter=blob:limit={first_inadmissible_blob_size}"
        )),
        OsString::from("--"),
        OsString::from(fetch_locator),
        OsString::from(requested_rev),
    ]
}
