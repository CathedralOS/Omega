// Exposes exact-commit Git resolution with offline or fetch-on-miss acquisition
// for `git::resolution`.

use crate::source_acquisition::error::SourceResolveError;
use crate::source_acquisition::git::executable::selection::PrimaryGitSelection;
use crate::source_acquisition::git::request::GitSourceRequest;
use crate::source_acquisition::identity::{GitCommitId, GitTreeId};
use crate::source_acquisition::limits::LocalSourceLimits;
use crate::source_acquisition::observations::resolved::ResolvedGitSource;
use crate::source_acquisition::storage::RetainedStorageLane;

use super::acquisition::resolve_whole_git_source_from_retained_lanes;
use super::selection::{ExactGitRevision, GitRevisionSelection};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GitExactRevisionAcquisition {
    Offline,    // Use retained objects only; fail with `GitExactRevisionUnavailable` if missing.
    AllowFetch, // Fetch the recorded commit when missing from the retained repository.
}

pub fn resolve_git_source_at_revision_in_lane(
    primary_git: &PrimaryGitSelection,
    request: &GitSourceRequest,
    commit: &GitCommitId,
    tree: Option<&GitTreeId>,
    acquisition: GitExactRevisionAcquisition,
    lane: &RetainedStorageLane,
    limits: LocalSourceLimits,
) -> Result<ResolvedGitSource, SourceResolveError> {
    let revision = ExactGitRevision::new(request, commit, tree, acquisition)?;
    resolve_whole_git_source_from_retained_lanes(
        primary_git,
        &[lane],
        request,
        limits,
        GitRevisionSelection::Exact(&revision),
    )
}
