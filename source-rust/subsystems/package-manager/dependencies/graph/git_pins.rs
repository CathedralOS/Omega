// Enforces repository-level Git pin preservation for unselected packages during selective updates and offline resolution.

use crate::declarations::PackageKey;
use crate::resolution::graph::{
    CanonicalDependencySourceRequest, CanonicalRootSourceRequest, CanonicalSourceClosureSubject,
    ResolvedSourceIdentity,
};
use crate::resolution::source::ResolvePackageSourceError;
use build_consent::source_acquisition::git::resolution::GitExactRevisionAcquisition;
use build_consent::source_acquisition::{
    GitCommitId, GitSourceRequest, GitTreeId, ImmutableSourceResolution,
};
use std::fmt;

#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct GitResolutionOptions<'a> {
    pub pins: Option<GitDependencyPins<'a>>, // Present when resolving against an accepted lock; `None` for fresh resolution.
    pub offline: bool, // Forbids network fetches; requires either a retained pin or a full commit ID.
}

pub(crate) struct ExactGitSource {
    pub commit: GitCommitId,
    pub tree: Option<GitTreeId>, // Present when pinned from an accepted lock; `None` for a bare authored commit ID.
    pub acquisition: GitExactRevisionAcquisition,
}

impl<'a> GitResolutionOptions<'a> {
    pub(crate) fn exact_revision(
        &self,
        request: &GitSourceRequest,
    ) -> Result<Option<ExactGitSource>, ResolvePackageSourceError> {
        if let Some(policy) = &self.pins
            && let Some(resolution) = policy.resolution(request)?
        {
            let ImmutableSourceResolution::Git { commit, tree, .. } = resolution else {
                return Err(pin_error(
                    request,
                    "recorded Git source has a non-Git resolution",
                ));
            };
            return Ok(Some(ExactGitSource {
                commit: commit.clone(),
                tree: Some(tree.clone()),
                acquisition: if self.offline {
                    GitExactRevisionAcquisition::Offline
                } else {
                    policy.acquisition
                },
            }));
        }
        if self.pins.is_none()
            && let Ok(commit) = GitCommitId::parse_hex(request.requested_revision())
        {
            return Ok(Some(ExactGitSource {
                commit,
                tree: None,
                acquisition: if self.offline {
                    GitExactRevisionAcquisition::Offline
                } else {
                    GitExactRevisionAcquisition::AllowFetch
                },
            }));
        }
        if self.offline {
            let reason = if self.pins.is_none() {
                "offline source selection requires a full commit ID in the Build declaration"
            } else {
                "offline lock resolution requires an unchanged recorded Git pin"
            };
            return Err(pin_error(request, reason));
        }
        Ok(None)
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct GitDependencyPins<'a> {
    accepted: &'a CanonicalSourceClosureSubject,
    updates: &'a [PackageKey], // Validated unique keys present in `accepted`; their entire repository lineage refreshes together.
    acquisition: GitExactRevisionAcquisition,
}

impl<'a> GitDependencyPins<'a> {
    pub fn new(
        accepted: &'a CanonicalSourceClosureSubject,
        updates: &'a [PackageKey],
        acquisition: GitExactRevisionAcquisition,
    ) -> Result<Self, GitDependencyPinsError> {
        let mut updates_strictly_ascending = true;
        let mut seen_updates: Vec<&PackageKey> = Vec::new();
        for (update_index, package) in updates.iter().enumerate() {
            if !accepted
                .execution_source_graphs()
                .any(|graph| ResolvedSourceIdentity::index_in(graph.packages(), package).is_some())
            {
                return Err(GitDependencyPinsError::UnknownPackage(package.clone()));
            }
            if is_duplicate_package(
                updates,
                update_index,
                &mut updates_strictly_ascending,
                &mut seen_updates,
            ) {
                return Err(GitDependencyPinsError::DuplicatePackage(package.clone()));
            }
        }
        Ok(Self {
            accepted,
            updates,
            acquisition,
        })
    }

    fn resolution(
        &self,
        request: &GitSourceRequest,
    ) -> Result<Option<&'a ImmutableSourceResolution>, ResolvePackageSourceError> {
        // Any package selected for update unpins its entire repository lineage so sibling
        // packages from the same repository refresh as a unit rather than mixing commits.
        if self
            .updates
            .iter()
            .any(|package| package.source_lineage() == request.lineage())
        {
            return Ok(None);
        }
        let matches = |locator: &str, revision: &str| {
            locator == request.requested_locator() && revision == request.requested_revision()
        };
        let mut retained = None;
        for graph in self.accepted.execution_source_graphs() {
            if let CanonicalRootSourceRequest::Git {
                requested_locator,
                requested_revision,
                ..
            } = graph.root().request()
                && matches(requested_locator, requested_revision)
            {
                let resolution = graph.root().selected().resolution();
                if retained.is_some_and(|previous| previous != resolution) {
                    return Err(pin_error(
                        request,
                        "accepted requests disagree on the repository revision",
                    ));
                }
                retained = Some(resolution);
            }
            for edge in graph.dependency_requests() {
                if let CanonicalDependencySourceRequest::Git {
                    repository,
                    revision,
                    ..
                } = edge.request()
                    && matches(repository, revision)
                {
                    let resolution = edge.selected().resolution();
                    if retained.is_some_and(|previous| previous != resolution) {
                        return Err(pin_error(
                            request,
                            "accepted requests disagree on the repository revision",
                        ));
                    }
                    retained = Some(resolution);
                }
            }
        }
        Ok(retained)
    }
}

// Checks duplicates in O(1) per element while `items` stays strictly ascending; falls back
// to linear scan for `<= 16` items and materializes a sorted `seen` table only for larger
// unsorted slices.
fn is_duplicate_package<'a, K: Ord>(
    items: &'a [K],
    item_index: usize,
    strictly_ascending: &mut bool,
    seen: &mut Vec<&'a K>,
) -> bool {
    if item_index == 0 {
        return false;
    }
    let previous = &items[item_index - 1];
    let current = &items[item_index];
    if *strictly_ascending && previous < current {
        return false;
    }
    if previous == current {
        return true;
    }
    *strictly_ascending = false;
    if items.len() > 16 {
        if seen.is_empty() {
            seen.reserve(items.len());
            seen.extend(items[..item_index].iter());
            seen.sort_unstable();
        }
        let lookup = if let Some(&last) = seen.last() {
            let last_index = seen.len() - 1;
            match last.cmp(current) {
                std::cmp::Ordering::Less => Err(seen.len()),
                std::cmp::Ordering::Equal => Ok(last_index),
                std::cmp::Ordering::Greater => {
                    if last_index == 0 {
                        Err(0)
                    } else {
                        match seen[0].cmp(current) {
                            std::cmp::Ordering::Greater => Err(0),
                            std::cmp::Ordering::Equal => Ok(0),
                            std::cmp::Ordering::Less => {
                                if last_index == 1 {
                                    Err(1)
                                } else {
                                    match seen[1..last_index].binary_search(&current) {
                                        Ok(offset) => Ok(offset + 1),
                                        Err(offset) => Err(offset + 1),
                                    }
                                }
                            }
                        }
                    }
                }
            }
        } else {
            Err(0)
        };
        match lookup {
            Ok(_) => true,
            Err(insert_position) => {
                if insert_position == seen.len() {
                    seen.push(current);
                } else {
                    seen.insert(insert_position, current);
                }
                false
            }
        }
    } else {
        items[..item_index].contains(current)
    }
}

pub(super) fn pin_error(request: &GitSourceRequest, message: &str) -> ResolvePackageSourceError {
    ResolvePackageSourceError::RecordedGitPin {
        locator: request.requested_locator().to_owned(),
        revision: request.requested_revision().to_owned(),
        message: message.to_owned(),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum GitDependencyPinsError {
    UnknownPackage(PackageKey),
    DuplicatePackage(PackageKey),
}

impl fmt::Display for GitDependencyPinsError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownPackage(package) => write!(
                formatter,
                "update package `{}` is absent from the accepted graph",
                package.name().as_str()
            ),
            Self::DuplicatePackage(package) => write!(
                formatter,
                "update package `{}` was selected more than once",
                package.name().as_str()
            ),
        }
    }
}

impl std::error::Error for GitDependencyPinsError {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn offline_without_a_lock_requires_a_full_authored_commit() {
        let options = GitResolutionOptions {
            pins: None,
            offline: true,
        };
        let hex = "72bc01f59de8a314c60155e8c3b7474b261490fe";
        let request = |rev: &str| {
            GitSourceRequest::new("https://example.org/board.git", Some(rev.to_owned())).unwrap()
        };
        let selected = options.exact_revision(&request(hex)).unwrap().unwrap();
        assert_eq!(selected.commit.to_hex(), hex);
        assert_eq!(selected.tree, None);
        assert_eq!(selected.acquisition, GitExactRevisionAcquisition::Offline);
        let online = GitResolutionOptions::default();
        let fetched = online.exact_revision(&request(hex)).unwrap().unwrap();
        assert_eq!(fetched.commit, selected.commit);
        assert_eq!(fetched.tree, None);
        assert_eq!(fetched.acquisition, GitExactRevisionAcquisition::AllowFetch);
        for floating in ["stable", "refs/heads/stable", &hex[..12]] {
            let Err(error) = options.exact_revision(&request(floating)) else {
                panic!("accepted floating revision {floating} offline");
            };
            assert!(error.to_string().contains("full commit ID"), "{error}");
            assert!(online.exact_revision(&request(floating)).unwrap().is_none());
        }
    }

    #[test]
    fn duplicate_package_check_handles_sorted_and_large_unsorted_slices() {
        let first_dup = |keys: &[u32]| {
            let mut strictly_ascending = true;
            let mut seen = Vec::new();
            (0..keys.len()).find(|&item_index| {
                is_duplicate_package(keys, item_index, &mut strictly_ascending, &mut seen)
            })
        };

        let ascending: Vec<u32> = (0..24).collect();
        assert_eq!(first_dup(&ascending), None);

        let mut unsorted_unique: Vec<u32> = (0..24).collect();
        unsorted_unique.swap(1, 20);
        assert_eq!(first_dup(&unsorted_unique), None);

        let mut unsorted_dup: Vec<u32> = (0..24).collect();
        unsorted_dup[21] = unsorted_dup[4];
        assert_eq!(first_dup(&unsorted_dup), Some(21));

        let small_dup = [7, 2, 9, 2];
        assert_eq!(first_dup(&small_dup), Some(3));
    }
}
