// Plan `build.omg` dependency edits and source-qualified package update selections for `install` and `update`.

use super::{PackageCommandError, PackageCommandKind, failure};
use crate::declarations::{
    AliasName, BuildDependencyEditPlan, BuildFileReplacement, DependencySourceRequest, PackageKey,
    PackageName, PackageSelection, plan_dependency_addition_from_source,
    plan_git_revision_from_source,
};
use crate::lock::PackageLock;
use crate::resolution::graph::{CanonicalDependencySourceRequest, CanonicalSourceClosureSubject};
use crate::review::inspect_source::PackageSourceRequest;
use crate::review::inspect_source::SourceAdapter;
use build_consent::source_acquisition::GitSourceRequest;
use std::path::Path;

pub(super) struct Plan {
    pub kind: PackageCommandKind,
    pub replacement: BuildFileReplacement,
    pub updates: Option<Vec<PackageKey>>, // `None` refreshes all selectors; `Some(empty)` preserves every accepted pin
}

pub(super) fn install(
    source: String,
    revision: Option<String>,
    alias: Option<String>,
    package: Option<String>,
    root: &Path,
    before: &str,
) -> Result<Plan, PackageCommandError> {
    let build_path = root.join("build.omg");
    let alias = alias.map(AliasName::parse).transpose().map_err(failure)?;
    let request = source_request(source, revision, alias, package)?;
    let edit =
        plan_dependency_addition_from_source(build_path.clone(), before.to_owned(), &request)
            .map_err(failure)?;
    let proposed = proposed(edit, before)?;
    Ok(Plan {
        kind: PackageCommandKind::Install,
        replacement: BuildFileReplacement::from_sources(build_path, before, proposed),
        updates: Some(Vec::new()),
    })
}

pub(super) fn update(
    packages: Vec<String>,
    revision: Option<String>,
    root: &Path,
    before: &str,
    accepted: Option<&PackageLock>,
) -> Result<Plan, PackageCommandError> {
    let build_path = root.join("build.omg");
    let subject = accepted.map(|lock| lock.targets()[0].source());
    if revision.is_some() && packages.len() != 1 {
        return Err(failure(
            "--to requires exactly one package or root dependency alias",
        ));
    }
    let updates = if packages.is_empty() {
        None
    } else {
        let subject = subject.ok_or_else(|| failure("omega.lock is missing; run omega packages update without package selections to review the complete graph first"))?;
        Some(select_packages(subject, &packages)?)
    };
    let mut proposed_source = before.to_owned();
    if let Some(revision) = revision {
        let subject = subject.expect("selected update has an accepted graph");
        let updates = updates.as_ref().expect("--to has one selection");
        // One authored alias can resolve to different packages across `Product` vs. `Build`
        // scopes, so `--to` requires a single selected package and updates every root-authored
        // Git edge sharing that package's repository lineage in lockstep.
        let [selected] = updates.as_slice() else {
            return Err(failure(
                "--to requires exactly one package or root dependency alias",
            ));
        };
        let mut replaced = false;
        for edge in root_dependency_requests(subject)
            .iter()
            .filter(|edge| edge.selected().key().source_lineage() == selected.source_lineage())
        {
            let CanonicalDependencySourceRequest::Git {
                explicit_alias,
                repository,
                revision: before_revision,
                selection,
            } = edge.request()
            else {
                continue;
            };
            let validated = GitSourceRequest::new(repository.clone(), Some(revision.clone()))
                .map_err(failure)?;
            let before_request = DependencySourceRequest::Git {
                explicit_alias: explicit_alias.clone(),
                repository: repository.clone(),
                revision: before_revision.clone(),
                selection: selection.clone(),
            };
            let edit = plan_git_revision_from_source(
                build_path.clone(),
                proposed_source.clone(),
                edge.purpose(),
                &before_request,
                validated.requested_revision(),
            )
            .map_err(failure)?;
            proposed_source = proposed(edit, &proposed_source)?;
            replaced = true;
        }
        if !replaced {
            return Err(failure(
                "--to requires a root-authored Git dependency; transitive requests belong to their declaring package and local paths have no Git revision",
            ));
        }
    }
    Ok(Plan {
        kind: PackageCommandKind::Update,
        replacement: BuildFileReplacement::from_sources(build_path, before, proposed_source),
        updates,
    })
}

fn proposed(edit: BuildDependencyEditPlan, before: &str) -> Result<String, PackageCommandError> {
    match edit {
        BuildDependencyEditPlan::Unchanged => Ok(before.to_owned()),
        BuildDependencyEditPlan::Automatic(replacement) => {
            Ok(replacement.replacement_source().to_owned())
        }
        BuildDependencyEditPlan::Manual(patch) => Err(failure(format!(
            "build.omg needs a manually placed dependency edit: {}\n{}\nAccepted project files are unchanged; edit the declaration and run omega packages update to review it.",
            patch.reason(),
            patch.proposed_statement(),
        ))),
    }
}

fn is_network_source(source: &str) -> bool {
    (source.contains("://") && !source.starts_with("file://"))
        || source
            .split_once('@')
            .is_some_and(|(_, tail)| tail.contains(':'))
}

fn source_request(
    source: String,
    revision: Option<String>,
    alias: Option<AliasName>,
    package: Option<String>,
) -> Result<DependencySourceRequest, PackageCommandError> {
    if is_network_source(&source) {
        let selection = package
            .map(PackageName::parse)
            .transpose()
            .map_err(failure)?
            .map_or(PackageSelection::Root, PackageSelection::Named);
        let request = GitSourceRequest::new(source, revision).map_err(failure)?;
        Ok(DependencySourceRequest::Git {
            explicit_alias: alias,
            repository: request.requested_locator().to_owned(),
            revision: request.requested_revision().to_owned(),
            selection,
        })
    } else {
        if package.is_some() {
            return Err(failure(
                "--package is only valid for a Git source; use the local package directory directly",
            ));
        }
        let request = PackageSourceRequest::parse(SourceAdapter::Local, source, revision)
            .map_err(|error| failure(format!("invalid local package source: {error:?}")))?;
        let PackageSourceRequest::LocalPath(path) = request else {
            unreachable!()
        };
        let location = path
            .to_str()
            .ok_or_else(|| failure("local dependency locations must be UTF-8 Omega strings"))?
            .to_owned();
        Ok(DependencySourceRequest::Path {
            explicit_alias: alias,
            location,
        })
    }
}

fn root_dependency_requests(
    subject: &CanonicalSourceClosureSubject,
) -> &[crate::resolution::graph::CanonicalDependencySourceSelection] {
    let root_key = subject.root().selected().key();
    let requests = subject.dependency_requests();
    let Some(first) = requests.first() else {
        return &[];
    };
    if root_key < first.requester() {
        return &[];
    }
    let last_index = requests.len() - 1;
    let last = &requests[last_index];
    if root_key > last.requester() {
        return &[];
    }
    if first.requester() == last.requester() {
        return requests;
    }
    if first.requester() == root_key {
        let mut end = 1;
        while end < requests.len() && requests[end].requester() == root_key {
            end += 1;
        }
        return &requests[..end];
    }
    if last.requester() == root_key {
        let mut start = last_index;
        while start > 0 && requests[start - 1].requester() == root_key {
            start -= 1;
        }
        return &requests[start..];
    }
    if last_index <= 1 {
        return &[];
    }
    let start = 1 + requests[1..last_index].partition_point(|edge| edge.requester() < root_key);
    let end = start + requests[start..].partition_point(|edge| edge.requester() == root_key);
    &requests[start..end]
}

// Open-addressed duplicate index over `selected` indices, used when `names.len() > 4`
// to avoid quadratic scans while staying in flat `Vec` storage.
struct FlatSelectedPackageIndex {
    buckets: Vec<usize>, // Power-of-two table storing indices into `selected`; `usize::MAX` marks empty slots.
    entry_count: usize,
}

impl FlatSelectedPackageIndex {
    fn with_capacity(expected_entries: usize) -> Self {
        let bucket_count = (expected_entries.saturating_mul(2))
            .next_power_of_two()
            .max(16);
        Self {
            buckets: vec![usize::MAX; bucket_count],
            entry_count: 0,
        }
    }

    #[inline]
    fn key_seed(package: &PackageKey) -> usize {
        let digest = package.identity().digest();
        let mut low_bytes = [0u8; 8];
        low_bytes.copy_from_slice(&digest[..8]);
        u64::from_ne_bytes(low_bytes) as usize
    }

    fn grow(&mut self, selected: &[PackageKey]) {
        let new_bucket_count = (self.buckets.len() * 2).max(16);
        let mask = new_bucket_count - 1;
        let mut new_buckets = vec![usize::MAX; new_bucket_count];
        for (selected_index, existing) in selected.iter().enumerate() {
            let mut slot = Self::key_seed(existing) & mask;
            while new_buckets[slot] != usize::MAX {
                slot = (slot + 1) & mask;
            }
            new_buckets[slot] = selected_index;
        }
        self.buckets = new_buckets;
    }

    fn insert_unique(&mut self, selected: &[PackageKey], package: &PackageKey) -> bool {
        if (self.entry_count + 1) * 2 > self.buckets.len() {
            self.grow(selected);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = Self::key_seed(package) & mask;
        loop {
            let occupied = self.buckets[slot];
            if occupied == usize::MAX {
                self.buckets[slot] = selected.len();
                self.entry_count += 1;
                return true;
            }
            if &selected[occupied] == package {
                return false;
            }
            slot = (slot + 1) & mask;
        }
    }
}

fn select_packages(
    subject: &CanonicalSourceClosureSubject,
    names: &[String],
) -> Result<Vec<PackageKey>, PackageCommandError> {
    let root_key = subject.root().selected().key();
    let root_edges = root_dependency_requests(subject);
    let packages = subject.packages();
    let mut selected: Vec<PackageKey> = Vec::with_capacity(names.len());
    let mut seen_large: Option<FlatSelectedPackageIndex> =
        (names.len() > 4).then(|| FlatSelectedPackageIndex::with_capacity(names.len()));
    let mut aliased = Vec::new();
    for name in names {
        aliased.clear();
        aliased.extend(
            root_edges
                .iter()
                .filter(|edge| edge.alias().as_str() == name)
                .map(|edge| edge.selected().key()),
        );
        if aliased.is_empty() {
            let start = first_package_by_name(packages, name.as_str(), |source| {
                source.key().name().as_str()
            });
            let mut candidates = packages[start..]
                .iter()
                .take_while(|source| source.key().name().as_str() == name.as_str())
                .filter(|source| source.key() != root_key);
            let candidate = candidates
                .next()
                .ok_or_else(|| failure(format!("no accepted dependency matches {name:?}")))?;
            if candidates.next().is_some() {
                return Err(failure(format!(
                    "package name {name:?} occurs in multiple sources; use a root dependency alias"
                )));
            }
            let package = candidate.key();
            let is_duplicate = if let Some(seen) = &mut seen_large {
                !seen.insert_unique(&selected, package)
            } else {
                selected.contains(package)
            };
            if is_duplicate {
                return Err(failure(format!(
                    "dependency {name:?} was selected more than once"
                )));
            }
            selected.push(package.clone());
        } else {
            if aliased.len() > 1 && !aliased.windows(2).all(|pair| pair[0] < pair[1]) {
                if !aliased.is_sorted() {
                    aliased.sort_unstable();
                }
                aliased.dedup();
            }
            for &package in &aliased {
                let is_duplicate = if let Some(seen) = &mut seen_large {
                    !seen.insert_unique(&selected, package)
                } else {
                    selected.contains(package)
                };
                if is_duplicate {
                    return Err(failure(format!(
                        "dependency {name:?} was selected more than once"
                    )));
                }
                selected.push(package.clone());
            }
        }
    }
    Ok(selected)
}

fn first_package_by_name<T>(packages: &[T], name: &str, name_of: impl Fn(&T) -> &str) -> usize {
    let Some(first) = packages.first() else {
        return 0;
    };
    if name <= name_of(first) {
        return 0;
    }
    let last_index = packages.len() - 1;
    let last_name = name_of(&packages[last_index]);
    if name > last_name {
        return packages.len();
    }
    if name == last_name {
        let mut start = last_index;
        while start > 0 && name_of(&packages[start - 1]) == name {
            start -= 1;
        }
        return start;
    }
    if last_index <= 1 {
        return 1;
    }
    1 + packages[1..last_index].partition_point(|source| name_of(source) < name)
}
