// In-process Git object-graph parsing, SHA-1/SHA-256 cryptographic
// authentication, selective member projection, and bounded `cat-file --batch`
// transfer.
//
// We authenticate a Git tree in two phases so workspace resolution does not
// have to read every blob in a repository before knowing which member it needs.
// First, `inspect_git_tree_graph` runs `git ls-tree --full-tree -r -t -l -z`,
// parses the listing (`tree`), and reconstructs every child and root tree hash
// bottom-up in `AuthenticatedGitTreeGraph` (`authentication`) without fetching
// any blob payloads. Next, callers use `AuthenticatedGitTreeInspection` to read
// either the full catalog (`open_catalog_inventory`, filtering out inert
// `Gitlink` edges), exact declaration files (`open_regular_files`), or a
// workspace-member subtree (`project`), fetching only the selected blobs in one
// bounded `cat-file --batch` call (`batch`) and verifying each blob's digest
// before returning.

// Scope boundary:
//
// This module authenticates commits, tree graphs, and blob payloads in memory
// and rejects submodules/gitlinks in source projections. Materializing
// authenticated bytes into read-only on-disk snapshot directories belongs to
// `snapshot`.

pub(crate) mod authentication;
#[path = "batch/batch.rs"]
pub(crate) mod batch;
pub(crate) mod identity;
mod object_rows;
mod projection;
pub(crate) mod tree;

use self::authentication::authenticate_git_tree_graph;
use crate::source_acquisition::error::SourceResolveError;
pub(in crate::source_acquisition::git) use batch::{
    ExactGitObjectAvailability, ExactGitObjectKind, probe_exact_git_object,
};
pub(crate) use object_rows::{GitBlobBytes, GitTreeEntry, GitTreeEntryKind};
pub(crate) use projection::GitTreeProjectionRequest;

#[cfg(test)]
mod tests;

use std::ffi::OsStr;

use crate::source_acquisition::error::cache_invalid;
use crate::source_acquisition::git::cache::repository::VerifiedGitRepository;
use crate::source_acquisition::git::executable::GitExecutor;
use crate::source_acquisition::limits::LocalSourceLimits;

use authentication::authenticate_git_tree_payloads;
use batch::read_git_blobs_batch;
use identity::is_object_id;
use projection::AuthenticatedGitTreeProjection;
use projection::{GitTreeProjectionPlan, select_regular_files};
use tree::{parse_git_tree_entries, parse_git_tree_graph_entries};

#[derive(Debug)]
struct AuthenticatedGitTreeGraph {
    root_tree_oid: String, // 40- or 64-hex OID already verified against `entries`.
    entries: Vec<GitTreeEntry>, // Sorted lexicographically by `relative_bytes` for binary search.
}

impl AuthenticatedGitTreeGraph {
    pub(super) fn authenticate(
        root_tree_oid: &str,
        entries: Vec<GitTreeEntry>,
    ) -> Result<Self, SourceResolveError> {
        authenticate_git_tree_graph(root_tree_oid, &entries)?;
        Ok(Self {
            root_tree_oid: root_tree_oid.to_owned(),
            entries,
        })
    }

    pub(super) fn root_tree_oid(&self) -> &str {
        &self.root_tree_oid
    }

    pub(super) fn entries(&self) -> &[GitTreeEntry] {
        &self.entries
    }

    // Check the first and last entries before binary searching so out-of-range
    // and boundary lookups short-circuit without dividing the slice.
    pub(super) fn entry(&self, exact_path: &[u8]) -> Option<&GitTreeEntry> {
        let first = self.entries.first()?;
        match first.relative_bytes.as_slice().cmp(exact_path) {
            std::cmp::Ordering::Equal => return Some(first),
            std::cmp::Ordering::Greater => return None,
            std::cmp::Ordering::Less => {}
        }
        let last_index = self.entries.len() - 1;
        if last_index == 0 {
            return None;
        }
        let last = &self.entries[last_index];
        match last.relative_bytes.as_slice().cmp(exact_path) {
            std::cmp::Ordering::Equal => return Some(last),
            std::cmp::Ordering::Less => return None,
            std::cmp::Ordering::Greater => {}
        }
        if last_index <= 1 {
            return None;
        }
        self.entries[1..last_index]
            .binary_search_by(|entry| entry.relative_bytes.as_slice().cmp(exact_path))
            .ok()
            .map(|offset| &self.entries[offset + 1])
    }
}

#[derive(Debug)]
pub(crate) struct AuthenticatedGitTreeInspection {
    graph: AuthenticatedGitTreeGraph, // Payload-free authenticated graph reused across declaration and member reads.
}

impl AuthenticatedGitTreeInspection {
    pub(crate) fn open_catalog_inventory(
        &self,
        executor: &GitExecutor,
        repository: &VerifiedGitRepository,
        limits: LocalSourceLimits,
    ) -> Result<Vec<GitTreeEntry>, SourceResolveError> {
        let mut entries = self
            .graph
            .entries()
            .iter()
            .filter(|entry| !matches!(entry.kind, GitTreeEntryKind::Gitlink))
            .cloned()
            .collect::<Vec<_>>();
        read_git_blobs_batch(executor, repository, &mut entries, limits)?;
        authenticate_git_tree_payloads(self.graph.root_tree_oid(), &entries)?;
        Ok(entries)
    }

    pub(crate) fn open_regular_files<P: AsRef<[u8]>>(
        &self,
        executor: &GitExecutor,
        repository: &VerifiedGitRepository,
        exact_paths: &[P],
        limits: LocalSourceLimits,
    ) -> Result<Vec<GitTreeEntry>, SourceResolveError> {
        let mut entries = select_regular_files(&self.graph, exact_paths, limits)?;
        read_git_blobs_batch(executor, repository, &mut entries, limits)?;
        authenticate_git_tree_payloads(self.graph.root_tree_oid(), &entries)?;
        Ok(entries)
    }

    pub(crate) fn project(
        &self,
        executor: &GitExecutor,
        repository: &VerifiedGitRepository,
        request: &GitTreeProjectionRequest,
        limits: LocalSourceLimits,
    ) -> Result<AuthenticatedGitTreeProjection, SourceResolveError> {
        GitTreeProjectionPlan::from_graph(&self.graph, request, limits)?
            .open_and_authenticate(executor, repository, limits)
    }
}

pub(crate) fn inspect_git_tree(
    executor: &GitExecutor,
    repository: &VerifiedGitRepository,
    tree: &str,
    limits: LocalSourceLimits,
) -> Result<Vec<GitTreeEntry>, SourceResolveError> {
    validate_tree_oid(repository, tree)?;
    let listing = list_tree(executor, repository, tree)?;
    let mut entries = parse_git_tree_entries(&listing, repository.path(), limits)?;
    authenticate_git_tree_graph(tree, &entries)?;
    read_git_blobs_batch(executor, repository, &mut entries, limits)?;
    Ok(entries)
}

#[cfg(test)]
pub(crate) fn inspect_git_tree_projection(
    executor: &GitExecutor,
    repository: &VerifiedGitRepository,
    tree: &str,
    request: &GitTreeProjectionRequest,
    limits: LocalSourceLimits,
) -> Result<AuthenticatedGitTreeProjection, SourceResolveError> {
    inspect_git_tree_graph(executor, repository, tree)?
        .project(executor, repository, request, limits)
}

pub(crate) fn inspect_git_tree_graph(
    executor: &GitExecutor,
    repository: &VerifiedGitRepository,
    tree: &str,
) -> Result<AuthenticatedGitTreeInspection, SourceResolveError> {
    validate_tree_oid(repository, tree)?;
    let listing = list_tree(executor, repository, tree)?;
    let entries = parse_git_tree_graph_entries(&listing, repository.path())?;
    Ok(AuthenticatedGitTreeInspection {
        graph: AuthenticatedGitTreeGraph::authenticate(tree, entries)?,
    })
}

fn validate_tree_oid(
    repository: &VerifiedGitRepository,
    tree: &str,
) -> Result<(), SourceResolveError> {
    if !is_object_id(tree) {
        return Err(cache_invalid(
            repository.path(),
            "Git returned an invalid tree object ID",
        ));
    }
    Ok(())
}

fn list_tree(
    executor: &GitExecutor,
    repository: &VerifiedGitRepository,
    tree: &str,
) -> Result<Vec<u8>, SourceResolveError> {
    repository.run_git_bytes_stdout(
        executor,
        [
            OsStr::new("ls-tree"),
            OsStr::new("--full-tree"),
            OsStr::new("-r"),
            OsStr::new("-t"),
            OsStr::new("-l"),
            OsStr::new("-z"),
            OsStr::new(tree),
        ],
    )
}
