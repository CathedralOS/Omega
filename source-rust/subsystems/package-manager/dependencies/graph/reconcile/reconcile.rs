// We drive bounded source-closure traversal, custody reconciliation, and
// conflict-path collection. A `PendingSourceResolution` owns the traversal
// until its selected source has a declaration, allowing acquisition to yield to
// application-owned `Build` execution without a compiler callback, provisional
// key, or second graph reconciliation. Acquisition identity exists before the
// `Build`-produced package name, so executed-source adapters reuse their
// invocation's first capture while graph reconciliation validates every alias,
// role, edge, and cycle. Empty dependency rosters are drained iteratively so a
// wide frontier never turns into a chain of recursive resumes.

mod dependency_paths;
mod errors;
mod resolved_closure;
pub(crate) use dependency_paths::{
    DependencyRequestPath, DependencyRequestPathStep, DependencyRequestPaths,
};
pub(crate) use errors::{
    PackageSourceClosureConflict, PackageSourceClosureConflictCandidate,
    PackageSourceClosureLimitKind, PackageSourceClosureLimits, PackageSourceClosureResolutionError,
};
pub(crate) use resolved_closure::{ExactTargetPackageSourceClosure, ResolvedPackageSourceClosure};

pub(crate) use super::root_request::PackageRootSourceRequest;
use super::{
    ResolvedDependency, ResolvedPackageClosure, ResolvedPackageNode, ResolvedSourceIdentity,
};
use crate::declarations::BuildDeclarationKind;
use crate::declarations::dependencies::read::{DependencyPurpose, DependencySourceRequest};
use crate::declarations::{AliasName, PackageKey};
use crate::resolution::source::PackageSourceCustody;

use crate::resolution::source::PackageSourceNavigation;
use std::collections::VecDeque;

#[cfg(test)]
mod tests;

#[derive(Debug, Clone)]
enum CustodyOrigin {
    Root,
    Dependency {
        requester_index: usize,
        purpose: DependencyPurpose,
        dependency_index: usize,
        alias: AliasName,
    },
}

#[derive(Debug)]
struct ObservedCustody {
    custody: PackageSourceCustody,
    origins: Vec<CustodyOrigin>,
}

struct AcceptedPackage {
    key: PackageKey,
    custody: PackageSourceCustody,
    depth: usize,
    dependencies: Vec<ResolvedDependency>,
    primary_origins: Vec<CustodyOrigin>,
    conflicting_custodies: Vec<ObservedCustody>,
}

type AcquiredKey = (
    build_consent::source_acquisition::SourceLineage,
    PackageSourceNavigation,
);

pub(crate) enum SourceClosureStep {
    Request(PendingSourceResolution),
    Complete(ResolvedPackageSourceClosure),
}

struct SourceClosureTraversal {
    root_request: PackageRootSourceRequest,
    root_index: usize,
    root_key: PackageKey,
    root_role: BuildDeclarationKind,
    limits: PackageSourceClosureLimits,
    packages: Vec<AcceptedPackage>,
    // Sorted indices into `packages` ordered by `packages[package_index].key`.
    package_index: Vec<usize>,
    acquired: Vec<(AcquiredKey, PackageSourceCustody)>,
    dependency_request_count: usize,
    pending: VecDeque<usize>,
}

struct SelectedDependency {
    purpose: DependencyPurpose,
    dependency_index: usize,
    custody: PackageSourceCustody,
    alias: AliasName,
    depth: usize,
}

struct RequesterResolution {
    traversal: SourceClosureTraversal,
    requester_index: usize,
    requester: PackageSourceCustody,
    depth: usize,
    selected: Vec<SelectedDependency>,
}

pub(crate) struct PendingSourceResolution {
    owner: RequesterResolution,
    purpose: DependencyPurpose,
    dependency_index: usize,
    dependency_depth: usize,
}

pub(crate) fn begin_source_closure<E>(
    root_request: PackageRootSourceRequest,
    root: PackageSourceCustody,
    limits: PackageSourceClosureLimits,
) -> Result<SourceClosureStep, PackageSourceClosureResolutionError<E>> {
    if limits.max_packages == 0 {
        return Err(PackageSourceClosureResolutionError::LimitExceeded {
            kind: PackageSourceClosureLimitKind::Packages,
            limit: limits.max_packages,
        });
    }
    let root_key = root.key().clone();
    let root_role = root.role();
    let acquired = vec![(
        (root_key.source_lineage().clone(), root.navigation().clone()),
        root.clone(),
    )];
    let packages = vec![AcceptedPackage {
        key: root_key.clone(),
        custody: root,
        depth: 0,
        dependencies: Vec::new(),
        primary_origins: vec![CustodyOrigin::Root],
        conflicting_custodies: Vec::new(),
    }];
    let package_index = vec![0];
    SourceClosureTraversal {
        root_request,
        root_index: 0,
        root_key,
        root_role,
        limits,
        packages,
        package_index,
        acquired,
        dependency_request_count: 0,
        pending: VecDeque::from([0]),
    }
    .advance()
}

fn lookup_package_index(
    packages: &[AcceptedPackage],
    package_index: &[usize],
    key: &PackageKey,
) -> Option<usize> {
    package_index
        .binary_search_by(|&package_position| packages[package_position].key.cmp(key))
        .ok()
        .map(|position| package_index[position])
}

impl PendingSourceResolution {
    pub(crate) fn root_request(&self) -> &PackageRootSourceRequest {
        &self.owner.traversal.root_request
    }

    pub(crate) fn acquired_source(
        &self,
        lineage: &build_consent::source_acquisition::SourceLineage,
        navigation: &PackageSourceNavigation,
    ) -> Option<&PackageSourceCustody> {
        self.owner
            .traversal
            .acquired
            .binary_search_by(|((candidate_lineage, candidate_navigation), _)| {
                candidate_lineage
                    .cmp(lineage)
                    .then_with(|| candidate_navigation.cmp(navigation))
            })
            .ok()
            .map(|position| &self.owner.traversal.acquired[position].1)
    }

    pub(crate) const fn purpose(&self) -> DependencyPurpose {
        self.purpose
    }

    pub(crate) const fn dependency_index(&self) -> usize {
        self.dependency_index
    }

    pub(crate) fn requester(&self) -> &PackageSourceCustody {
        &self.owner.requester
    }

    pub(crate) fn source(&self) -> &DependencySourceRequest {
        &self.owner.requester.dependency_requests(self.purpose)[self.dependency_index].source
    }

    pub(crate) fn fail<E>(self, error: E) -> PackageSourceClosureResolutionError<E> {
        PackageSourceClosureResolutionError::Adapter {
            requester: self.owner.requester.key().clone(),
            purpose: self.purpose,
            dependency_index: self.dependency_index,
            #[cfg(test)]
            request: self.source().clone(),
            error,
        }
    }

    pub(crate) fn complete<E>(
        mut self,
        dependency: PackageSourceCustody,
    ) -> Result<SourceClosureStep, PackageSourceClosureResolutionError<E>> {
        if dependency.role() != BuildDeclarationKind::Package {
            return Err(PackageSourceClosureResolutionError::InvalidDependencyRole {
                requester: self.owner.requester.key().clone(),
                purpose: self.purpose,
                dependency_index: self.dependency_index,
                selected: dependency.key().clone(),
                role: dependency.role(),
            });
        }
        let alias = self.source().resolved_alias(dependency.key().name());
        let lineage = dependency.key().source_lineage();
        let navigation = dependency.navigation();
        if let Err(position) = self.owner.traversal.acquired.binary_search_by(
            |((candidate_lineage, candidate_navigation), _)| {
                candidate_lineage
                    .cmp(lineage)
                    .then_with(|| candidate_navigation.cmp(navigation))
            },
        ) {
            self.owner.traversal.acquired.insert(
                position,
                ((lineage.clone(), navigation.clone()), dependency.clone()),
            );
        }
        self.owner.selected.push(SelectedDependency {
            purpose: self.purpose,
            dependency_index: self.dependency_index,
            custody: dependency,
            alias,
            depth: self.dependency_depth,
        });
        self.owner.advance()
    }
}

impl SourceClosureTraversal {
    fn advance<E>(mut self) -> Result<SourceClosureStep, PackageSourceClosureResolutionError<E>> {
        while let Some(requester_index) = self.pending.pop_front() {
            let count = self.packages[requester_index]
                .custody
                .dependency_projections()
                .authored_request_count();
            if count == 0 {
                continue;
            }
            let requester = self.packages[requester_index].custody.clone();
            let depth = self.packages[requester_index].depth;
            let requester = RequesterResolution {
                traversal: self,
                requester_index,
                requester,
                depth,
                selected: Vec::with_capacity(count),
            };
            return requester.advance();
        }
        self.finish().map(SourceClosureStep::Complete)
    }

    fn finish<E>(
        self,
    ) -> Result<ResolvedPackageSourceClosure, PackageSourceClosureResolutionError<E>> {
        let conflicts = collect_conflicts(
            self.root_index,
            &self.root_key,
            &self.packages,
            &self.package_index,
        );
        if !conflicts.is_empty() {
            return Err(PackageSourceClosureResolutionError::ConflictingCustody { conflicts });
        }
        let mut package_slots: Vec<Option<AcceptedPackage>> =
            self.packages.into_iter().map(Some).collect();
        let package_count = self.package_index.len();
        let mut nodes = Vec::with_capacity(package_count);
        let mut custodies = Vec::with_capacity(package_count);
        for package_position in self.package_index {
            let package = package_slots[package_position]
                .take()
                .expect("package_index references each accepted package once");
            let resolution = package.custody.resolution().clone();
            nodes.push(ResolvedPackageNode::new(
                ResolvedSourceIdentity::from_validated_parts(package.key, resolution),
                package.dependencies,
            ));
            custodies.push(package.custody);
        }
        let graph = ResolvedPackageClosure::new(self.root_key, self.root_role, nodes)
            .map_err(|errors| PackageSourceClosureResolutionError::InvalidClosure { errors })?;
        Ok(ResolvedPackageSourceClosure {
            root_request: self.root_request,
            graph,
            custodies,
        })
    }
}

impl RequesterResolution {
    fn advance<E>(mut self) -> Result<SourceClosureStep, PackageSourceClosureResolutionError<E>> {
        let mut position = self.selected.len();
        for purpose in DependencyPurpose::ALL {
            let count = self.requester.dependency_requests(purpose).len();
            if position >= count {
                position -= count;
                continue;
            }
            self.traversal.dependency_request_count =
                self.traversal.dependency_request_count.saturating_add(1);
            let limits = self.traversal.limits;
            if self.traversal.dependency_request_count > limits.max_dependency_requests {
                return Err(PackageSourceClosureResolutionError::LimitExceeded {
                    kind: PackageSourceClosureLimitKind::DependencyRequests,
                    limit: limits.max_dependency_requests,
                });
            }
            let dependency_depth = self.depth.saturating_add(1);
            if dependency_depth > limits.max_depth {
                return Err(PackageSourceClosureResolutionError::LimitExceeded {
                    kind: PackageSourceClosureLimitKind::Depth,
                    limit: limits.max_depth,
                });
            }
            return Ok(SourceClosureStep::Request(PendingSourceResolution {
                owner: self,
                purpose,
                dependency_index: position,
                dependency_depth,
            }));
        }
        self.join()?.advance()
    }

    fn join<E>(mut self) -> Result<SourceClosureTraversal, PackageSourceClosureResolutionError<E>> {
        let mut selected_package_names = Vec::new();
        for purpose in DependencyPurpose::ALL {
            let authored_count = self.requester.dependency_requests(purpose).len();
            if authored_count <= 1 {
                debug_assert_eq!(
                    self.selected
                        .iter()
                        .filter(|dependency| dependency.purpose == purpose)
                        .count(),
                    authored_count
                );
                continue;
            }
            selected_package_names.clear();
            selected_package_names.reserve(authored_count);
            selected_package_names.extend(
                self.selected
                    .iter()
                    .filter(|dependency| dependency.purpose == purpose)
                    .map(|dependency| dependency.custody.key().name().clone()),
            );
            self.requester
                .dependency_projections()
                .validate_aliases(purpose, &selected_package_names)
                .map_err(
                    |error| PackageSourceClosureResolutionError::InvalidAliases {
                        requester: self.requester.key().clone(),
                        purpose,
                        error,
                    },
                )?;
        }
        let mut resolved = Vec::with_capacity(self.selected.len());
        for selected in self.selected {
            let target = selected.custody.key().clone();
            resolved.push(ResolvedDependency::new(
                selected.purpose,
                selected.dependency_index,
                selected.alias.clone(),
                target.clone(),
            ));
            let origin = CustodyOrigin::Dependency {
                requester_index: self.requester_index,
                purpose: selected.purpose,
                dependency_index: selected.dependency_index,
                alias: selected.alias,
            };
            match self
                .traversal
                .package_index
                .binary_search_by(|&package_position| {
                    self.traversal.packages[package_position].key.cmp(&target)
                }) {
                Ok(position) => {
                    let target_index = self.traversal.package_index[position];
                    let package = &mut self.traversal.packages[target_index];
                    if package.custody.semantically_equivalent(&selected.custody) {
                        package.primary_origins.push(origin);
                    } else if let Some(candidate) =
                        package.conflicting_custodies.iter_mut().find(|candidate| {
                            candidate.custody.semantically_equivalent(&selected.custody)
                        })
                    {
                        candidate.origins.push(origin);
                    } else {
                        package.conflicting_custodies.push(ObservedCustody {
                            custody: selected.custody,
                            origins: vec![origin],
                        });
                    }
                }
                Err(position) => {
                    if self.traversal.packages.len() >= self.traversal.limits.max_packages {
                        return Err(PackageSourceClosureResolutionError::LimitExceeded {
                            kind: PackageSourceClosureLimitKind::Packages,
                            limit: self.traversal.limits.max_packages,
                        });
                    }
                    let target_index = self.traversal.packages.len();
                    self.traversal.packages.push(AcceptedPackage {
                        key: target,
                        custody: selected.custody,
                        depth: selected.depth,
                        dependencies: Vec::new(),
                        primary_origins: vec![origin],
                        conflicting_custodies: Vec::new(),
                    });
                    self.traversal.package_index.insert(position, target_index);
                    self.traversal.pending.push_back(target_index);
                }
            }
        }
        self.traversal.packages[self.requester_index].dependencies = resolved;
        Ok(self.traversal)
    }
}

fn collect_conflicts(
    root_index: usize,
    root: &PackageKey,
    packages: &[AcceptedPackage],
    package_index: &[usize],
) -> Vec<PackageSourceClosureConflict> {
    package_index
        .iter()
        .filter_map(|&package_position| {
            let package = &packages[package_position];
            if package.conflicting_custodies.is_empty() {
                return None;
            }
            let key = &package.key;
            let candidates =
                std::iter::once((&package.custody, package.primary_origins.as_slice()))
                    .chain(
                        package
                            .conflicting_custodies
                            .iter()
                            .map(|candidate| (&candidate.custody, candidate.origins.as_slice())),
                    )
                    .map(|(custody, origins)| PackageSourceClosureConflictCandidate {
                        custody: custody.clone(),
                        requesting_paths: origins
                            .iter()
                            .flat_map(|origin| {
                                paths_for_origin(
                                    root_index,
                                    root,
                                    origin,
                                    key,
                                    packages,
                                    package_index,
                                )
                            })
                            .collect(),
                    })
                    .collect();
            Some(PackageSourceClosureConflict {
                key: key.clone(),
                candidates,
            })
        })
        .collect()
}

fn paths_for_origin(
    root_index: usize,
    root: &PackageKey,
    origin: &CustodyOrigin,
    target: &PackageKey,
    packages: &[AcceptedPackage],
    package_index: &[usize],
) -> Vec<DependencyRequestPath> {
    match origin {
        CustodyOrigin::Root => vec![DependencyRequestPath {
            root: root.clone(),
            steps: Vec::new(),
        }],
        CustodyOrigin::Dependency {
            requester_index,
            purpose,
            dependency_index,
            alias,
        } => {
            let requester = &packages[*requester_index].key;
            let mut requester_paths =
                paths_to_package(root_index, root, *requester_index, packages, package_index);
            for path in &mut requester_paths {
                path.steps.push(DependencyRequestPathStep {
                    requester: requester.clone(),
                    purpose: *purpose,
                    dependency_index: *dependency_index,
                    alias: alias.clone(),
                    target: target.clone(),
                });
            }
            requester_paths
        }
    }
}

fn paths_to_package(
    root_index: usize,
    root: &PackageKey,
    target_index: usize,
    packages: &[AcceptedPackage],
    package_index: &[usize],
) -> Vec<DependencyRequestPath> {
    let mut paths = Vec::new();
    let mut steps = Vec::new();
    let mut active = vec![false; packages.len()];
    collect_paths(
        root,
        root_index,
        target_index,
        packages,
        package_index,
        &mut active,
        &mut steps,
        &mut paths,
    );
    paths
}

#[allow(clippy::too_many_arguments)]
fn collect_paths(
    root: &PackageKey,
    current_index: usize,
    target_index: usize,
    packages: &[AcceptedPackage],
    package_index: &[usize],
    active: &mut [bool],
    steps: &mut Vec<DependencyRequestPathStep>,
    paths: &mut Vec<DependencyRequestPath>,
) {
    if current_index == target_index {
        paths.push(DependencyRequestPath {
            root: root.clone(),
            steps: steps.clone(),
        });
        return;
    }
    if active[current_index] {
        return;
    }
    active[current_index] = true;

    let current = &packages[current_index];
    debug_assert_eq!(
        current
            .custody
            .dependency_projections()
            .authored_request_count(),
        current.dependencies.len()
    );
    for dependency in &current.dependencies {
        let Some(next_index) = lookup_package_index(packages, package_index, dependency.target())
        else {
            continue;
        };
        if active[next_index] {
            continue;
        }
        steps.push(DependencyRequestPathStep {
            requester: current.key.clone(),
            purpose: dependency.purpose(),
            dependency_index: dependency.dependency_index(),
            alias: dependency.alias().clone(),
            target: dependency.target().clone(),
        });
        collect_paths(
            root,
            next_index,
            target_index,
            packages,
            package_index,
            active,
            steps,
            paths,
        );
        steps.pop();
    }

    active[current_index] = false;
}
