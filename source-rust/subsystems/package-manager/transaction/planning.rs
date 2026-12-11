// Plan `build.omg` dependency edits and source-qualified update selections (`install` and `update`).
// Because one authored alias may select a different package per dependency scope (`Product` vs. `Build`), `--to` requires that selection to resolve to a single package and updates every root-authored Git edge sharing that package's repository lineage in lockstep.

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
    let start = requests.partition_point(|edge| edge.requester() < root_key);
    let end = start + requests[start..].partition_point(|edge| edge.requester() == root_key);
    &requests[start..end]
}

fn insert_sorted_unique<'a>(seen: &mut Vec<&'a PackageKey>, package: &'a PackageKey) -> bool {
    if let Some(&last) = seen.last() {
        match last.cmp(package) {
            std::cmp::Ordering::Less => {
                seen.push(package);
                return true;
            }
            std::cmp::Ordering::Equal => return false,
            std::cmp::Ordering::Greater => {
                return match seen[..seen.len() - 1].binary_search(&package) {
                    Ok(_) => false,
                    Err(insert_at) => {
                        seen.insert(insert_at, package);
                        true
                    }
                };
            }
        }
    }
    seen.push(package);
    true
}

fn select_packages(
    subject: &CanonicalSourceClosureSubject,
    names: &[String],
) -> Result<Vec<PackageKey>, PackageCommandError> {
    let root_key = subject.root().selected().key();
    let root_edges = root_dependency_requests(subject);
    let packages = subject.packages();
    let mut selected: Vec<PackageKey> = Vec::with_capacity(names.len());
    let mut seen_large: Option<Vec<&PackageKey>> =
        (names.len() > 4).then(|| Vec::with_capacity(names.len()));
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
            let start =
                packages.partition_point(|source| source.key().name().as_str() < name.as_str());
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
                !insert_sorted_unique(seen, package)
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
            if aliased.len() > 1 {
                aliased.sort_unstable();
                aliased.dedup();
            }
            for &package in &aliased {
                let is_duplicate = if let Some(seen) = &mut seen_large {
                    !insert_sorted_unique(seen, package)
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
