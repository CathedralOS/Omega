// Commit and root-tree selection, bounded fetching, and commit authentication
// (`inspect_verified_git_cache_entry`) inside a verified Git cache entry.
//
// For unpinned full-OID requests on an existing cache entry, we probe exact
// object availability first because an earlier failed fetch may have left a
// healthy empty repository. Before running `git fetch`, we snapshot the
// canonical `config` bytes and restore them afterward (even if `fetch` fails)
// so Git's internal config writes never poison a reusable cache entry.

use crate::source_acquisition::error::SourceResolveError;
use crate::source_acquisition::git::cache::repository::VerifiedGitRepository;
use crate::source_acquisition::git::executable::GitExecutor;
use crate::source_acquisition::git::objects::authentication::{
    authenticate_git_commit, verify_exact_git_revision,
};
use crate::source_acquisition::git::objects::identity::is_object_id;
use crate::source_acquisition::git::objects::{ExactGitObjectAvailability, probe_exact_git_object};
use crate::source_acquisition::git::request::GitExecutionTransport;
use crate::source_acquisition::limits::LocalSourceLimits;
use platform_custody::capability::fs::Dir as CapabilityDirectory;
use std::ffi::OsStr;
use std::path::Path;

use super::bounded_git_fetch_arguments;
use super::exact_objects::exact_revision_needs_fetch;
use super::selection::GitRevisionSelection;

#[allow(clippy::too_many_arguments)]
pub(super) fn inspect_verified_git_cache_entry<Evidence>(
    executor: &GitExecutor,
    cache_directory: &CapabilityDirectory,
    entry_name: &OsStr,
    entry_root: &Path,
    locator_identity: &str,
    fetch_locator: &str,
    requested_rev: &str,
    execution_transport: GitExecutionTransport,
    limits: LocalSourceLimits,
    fetch_remote: bool,
    selection: GitRevisionSelection<'_>,
    inspect: impl FnOnce(
        &GitExecutor,
        &VerifiedGitRepository,
        &str,
        &str,
        LocalSourceLimits,
    ) -> Result<Evidence, SourceResolveError>,
) -> Result<Evidence, SourceResolveError> {
    let (repository, canonical_config) = VerifiedGitRepository::open_with_config(
        cache_directory,
        entry_name,
        entry_root,
        locator_identity,
        requested_rev,
        execution_transport,
        limits,
    )?;

    let mut needs_verify_after_probe = false;
    let fetch_remote = match selection {
        GitRevisionSelection::Exact(revision) => {
            exact_revision_needs_fetch(executor, &repository, canonical_config, revision, limits)?
        }
        GitRevisionSelection::Ordinary(None) if !fetch_remote && is_object_id(requested_rev) => {
            needs_verify_after_probe = true;
            matches!(
                probe_exact_git_object(executor, &repository, requested_rev)?,
                ExactGitObjectAvailability::Missing
            )
        }
        GitRevisionSelection::Ordinary(_) => fetch_remote,
    };
    if fetch_remote {
        let fetch_revision = selection.fetch_revision(requested_rev);
        let arguments = bounded_git_fetch_arguments(fetch_locator, fetch_revision, limits);
        let fetched = repository.run_git(executor, arguments.iter());
        if let Err(error @ SourceResolveError::GitCleanupFailed { .. }) = fetched {
            return Err(error);
        }
        repository.restore_canonical_config(canonical_config)?;
        fetched?;
        repository.verify_current(limits)?;
    } else if needs_verify_after_probe {
        repository.verify_current(limits)?;
    }

    let selected_revision = if let Some(commit) = selection.expected_commit() {
        commit
    } else if fetch_remote {
        "FETCH_HEAD"
    } else {
        requested_rev
    };
    let mut commit = repository.run_git_stdout(
        executor,
        [
            OsStr::new("rev-parse"),
            OsStr::new("--verify"),
            OsStr::new(&format!("{selected_revision}^{{commit}}")),
        ],
    )?;
    trim_in_place(&mut commit);
    verify_exact_git_revision(requested_rev, &commit)?;
    if selection
        .expected_commit()
        .is_some_and(|expected| expected != commit)
    {
        return Err(SourceResolveError::GitObjectInvalid {
            oid: commit,
            message: "reused Git acquisition selected a different commit".to_owned(),
        });
    }
    let mut tree = repository.run_git_stdout(
        executor,
        [
            OsStr::new("rev-parse"),
            OsStr::new("--verify"),
            OsStr::new(&format!("{commit}^{{tree}}")),
        ],
    )?;
    trim_in_place(&mut tree);
    if selection
        .expected_tree()
        .is_some_and(|expected| expected != tree)
    {
        return Err(SourceResolveError::GitObjectInvalid {
            oid: tree,
            message: "reused Git acquisition selected a different root tree".to_owned(),
        });
    }
    repository.verify_current(limits)?;
    authenticate_git_commit(executor, &repository, &commit, Some(&tree))?;
    let evidence = inspect(executor, &repository, &commit, &tree, limits)?;
    repository.verify_current(limits)?;
    Ok(evidence)
}

fn trim_in_place(value: &mut String) {
    let trimmed_end = value.trim_end().len();
    value.truncate(trimmed_end);
    let leading = value.len() - value.trim_start().len();
    if leading > 0 {
        value.drain(..leading);
    }
}
