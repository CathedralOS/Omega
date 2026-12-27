// Bounded source-closure traversal, custody reconciliation, and conflict-path collection.
//
// `begin_source_closure` drives a pull-based state machine (`SourceClosureStep::Request` /
// `Complete`). While waiting for a dependency's source to be acquired and its Build
// declaration executed, `PendingSourceResolution` owns the traversal state directly—avoiding
// compiler callbacks, provisional keys, or a second graph reconciliation pass. Because
// acquisition identity exists before the Build-produced package name, we index already-acquired
// custodies by `(SourceLineage, PackageSourceNavigation)` so adapters can reuse their
// invocation's first capture. `SourceClosureTraversal::advance` drains packages with empty
// dependency rosters iteratively so a wide frontier never turns into recursive resumes.

// This module does not perform transport acquisition or execute Build machines; it yields
// each `PendingSourceResolution` to the caller, enforces `PackageSourceClosureLimits` before
// issuing work, and delegates final graph invariants to `ResolvedPackageClosure::new`.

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
        requester_index: u32,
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
    dependency_target_indices: std::sync::Arc<[u32]>,
    primary_origins: Vec<CustodyOrigin>,
    conflicting_custodies: Vec<ObservedCustody>,
}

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
    package_indices_by_key: Vec<u32>, // Slot indices into `packages`, kept sorted by `packages[slot].key`.
    acquired: Vec<PackageSourceCustody>, // Append-only custody storage indexed by `acquired_indices_by_key`.
    acquired_indices_by_key: Vec<u32>, // Slot indices into `acquired`, kept sorted by `(custody.key().source_lineage(), custody.navigation())`.
    dependency_request_count: usize,
    pending: VecDeque<u32>, // BFS frontier of package slot indices whose dependencies have not been joined yet.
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

fn compare_acquired_custody(
    custody: &PackageSourceCustody,
    lineage: &build_consent::source_acquisition::SourceLineage,
    navigation: &PackageSourceNavigation,
) -> std::cmp::Ordering {
    custody
        .key()
        .source_lineage()
        .cmp(lineage)
        .then_with(|| custody.navigation().cmp(navigation))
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
    let acquired = vec![root.clone()];
    let acquired_indices_by_key = vec![0u32];
    let packages = vec![AcceptedPackage {
        key: root_key.clone(),
        custody: root,
        depth: 0,
        dependencies: Vec::new(),
        dependency_target_indices: std::sync::Arc::from([]),
        primary_origins: vec![CustodyOrigin::Root],
        conflicting_custodies: Vec::new(),
    }];
    let package_indices_by_key = vec![0u32];
    SourceClosureTraversal {
        root_request,
        root_index: 0,
        root_key,
        root_role,
        limits,
        packages,
        package_indices_by_key,
        acquired,
        acquired_indices_by_key,
        dependency_request_count: 0,
        pending: VecDeque::from([0u32]),
    }
    .advance()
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
            .lookup_acquired(lineage, navigation)
            .ok()
            .map(|position| {
                let slot = self.owner.traversal.acquired_indices_by_key[position] as usize;
                &self.owner.traversal.acquired[slot]
            })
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
        if let Err(insert_at) = self.owner.traversal.lookup_acquired(lineage, navigation) {
            let slot = u32::try_from(self.owner.traversal.acquired.len())
                .expect("acquired package count fits in u32");
            self.owner.traversal.acquired.push(dependency.clone());
            self.owner
                .traversal
                .acquired_indices_by_key
                .insert(insert_at, slot);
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

    /// Single-lookup variant of `complete` for callers supplying a custody from
    /// an already-settled graph. Checks any existing acquired entry for exact
    /// `(key, resolution)` agreement, records the custody once if absent using
    /// `push` + `rotate_right(1)`, and returns `(reused, next_step)`.
    pub(crate) fn complete_if_compatible<E>(
        mut self,
        dependency: PackageSourceCustody,
        conflict_error: impl FnOnce() -> E,
    ) -> Result<(bool, SourceClosureStep), PackageSourceClosureResolutionError<E>> {
        if dependency.role() != BuildDeclarationKind::Package {
            return Err(PackageSourceClosureResolutionError::InvalidDependencyRole {
                requester: self.owner.requester.key().clone(),
                purpose: self.purpose,
                dependency_index: self.dependency_index,
                selected: dependency.key().clone(),
                role: dependency.role(),
            });
        }
        let lineage = dependency.key().source_lineage();
        let navigation = dependency.navigation();
        let reused = match self.owner.traversal.lookup_acquired(lineage, navigation) {
            Ok(position) => {
                let slot = self.owner.traversal.acquired_indices_by_key[position] as usize;
                let existing = &self.owner.traversal.acquired[slot];
                if existing.resolution() != dependency.resolution()
                    || existing.key() != dependency.key()
                {
                    return Err(self.fail(conflict_error()));
                }
                true
            }
            Err(insert_at) => {
                let slot = u32::try_from(self.owner.traversal.acquired.len())
                    .expect("acquired package count fits in u32");
                self.owner.traversal.acquired.push(dependency.clone());
                self.owner.traversal.acquired_indices_by_key.push(slot);
                let tail_start = insert_at;
                if tail_start + 1 < self.owner.traversal.acquired_indices_by_key.len() {
                    self.owner.traversal.acquired_indices_by_key[tail_start..].rotate_right(1);
                }
                false
            }
        };
        let alias = self.source().resolved_alias(dependency.key().name());
        self.owner.selected.push(SelectedDependency {
            purpose: self.purpose,
            dependency_index: self.dependency_index,
            custody: dependency,
            alias,
            depth: self.dependency_depth,
        });
        self.owner.advance().map(|step| (reused, step))
    }
}

impl SourceClosureTraversal {
    fn lookup_package_slot(&self, target: &PackageKey) -> Result<usize, usize> {
        let Some(&last_slot) = self.package_indices_by_key.last() else {
            return Err(0);
        };
        let last_index = self.package_indices_by_key.len() - 1;
        match self.packages[last_slot as usize].key.cmp(target) {
            std::cmp::Ordering::Less => return Err(self.package_indices_by_key.len()),
            std::cmp::Ordering::Equal => return Ok(last_index),
            std::cmp::Ordering::Greater => {}
        }
        if last_index == 0 {
            return Err(0);
        }
        let first_slot = self.package_indices_by_key[0] as usize;
        match self.packages[first_slot].key.cmp(target) {
            std::cmp::Ordering::Greater => return Err(0),
            std::cmp::Ordering::Equal => return Ok(0),
            std::cmp::Ordering::Less => {}
        }
        if last_index == 1 {
            return Err(1);
        }
        match self.package_indices_by_key[1..last_index]
            .binary_search_by(|&slot| self.packages[slot as usize].key.cmp(target))
        {
            Ok(offset) => Ok(offset + 1),
            Err(offset) => Err(offset + 1),
        }
    }

    fn lookup_acquired(
        &self,
        lineage: &build_consent::source_acquisition::SourceLineage,
        navigation: &PackageSourceNavigation,
    ) -> Result<usize, usize> {
        let Some(&last_slot) = self.acquired_indices_by_key.last() else {
            return Err(0);
        };
        let last_index = self.acquired_indices_by_key.len() - 1;
        match compare_acquired_custody(&self.acquired[last_slot as usize], lineage, navigation) {
            std::cmp::Ordering::Less => return Err(self.acquired_indices_by_key.len()),
            std::cmp::Ordering::Equal => return Ok(last_index),
            std::cmp::Ordering::Greater => {}
        }
        if last_index == 0 {
            return Err(0);
        }
        let first_slot = self.acquired_indices_by_key[0] as usize;
        match compare_acquired_custody(&self.acquired[first_slot], lineage, navigation) {
            std::cmp::Ordering::Greater => return Err(0),
            std::cmp::Ordering::Equal => return Ok(0),
            std::cmp::Ordering::Less => {}
        }
        if last_index == 1 {
            return Err(1);
        }
        match self.acquired_indices_by_key[1..last_index].binary_search_by(|&slot| {
            compare_acquired_custody(&self.acquired[slot as usize], lineage, navigation)
        }) {
            Ok(offset) => Ok(offset + 1),
            Err(offset) => Err(offset + 1),
        }
    }

    fn advance<E>(mut self) -> Result<SourceClosureStep, PackageSourceClosureResolutionError<E>> {
        while let Some(requester_u32) = self.pending.pop_front() {
            let requester_index = requester_u32 as usize;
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
            &self.package_indices_by_key,
        );
        if !conflicts.is_empty() {
            return Err(PackageSourceClosureResolutionError::ConflictingCustody { conflicts });
        }
        let mut package_slots: Vec<Option<AcceptedPackage>> =
            self.packages.into_iter().map(Some).collect();
        let package_count = self.package_indices_by_key.len();
        let mut nodes = Vec::with_capacity(package_count);
        let mut custodies = Vec::with_capacity(package_count);
        for package_position in self.package_indices_by_key {
            let package = package_slots[package_position as usize]
                .take()
                .expect("package_indices_by_key references each accepted package once");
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
        let mut purpose_offset = 0usize;
        for purpose in DependencyPurpose::ALL {
            let authored_count = self.requester.dependency_requests(purpose).len();
            let purpose_slice = &self.selected[purpose_offset..purpose_offset + authored_count];
            purpose_offset += authored_count;
            debug_assert!(
                purpose_slice
                    .iter()
                    .all(|dependency| dependency.purpose == purpose)
            );
            if authored_count <= 1 {
                continue;
            }
            selected_package_names.clear();
            selected_package_names.reserve(authored_count);
            selected_package_names.extend(
                purpose_slice
                    .iter()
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
        debug_assert_eq!(purpose_offset, self.selected.len());
        let mut resolved = Vec::with_capacity(self.selected.len());
        let mut dependency_target_indices = Vec::with_capacity(self.selected.len());
        let requester_u32 = u32::try_from(self.requester_index)
            .expect("source closure requester index fits in u32");
        for selected in self.selected {
            let target = selected.custody.key().clone();
            resolved.push(ResolvedDependency::new(
                selected.purpose,
                selected.dependency_index,
                selected.alias.clone(),
                target.clone(),
            ));
            let origin = CustodyOrigin::Dependency {
                requester_index: requester_u32,
                purpose: selected.purpose,
                dependency_index: selected.dependency_index,
                alias: selected.alias,
            };
            let target_u32 = match self.traversal.lookup_package_slot(&target) {
                Ok(order_index) => {
                    let existing_u32 = self.traversal.package_indices_by_key[order_index];
                    let package = &mut self.traversal.packages[existing_u32 as usize];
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
                    existing_u32
                }
                Err(insert_at) => {
                    if self.traversal.packages.len() >= self.traversal.limits.max_packages {
                        return Err(PackageSourceClosureResolutionError::LimitExceeded {
                            kind: PackageSourceClosureLimitKind::Packages,
                            limit: self.traversal.limits.max_packages,
                        });
                    }
                    let new_u32 = u32::try_from(self.traversal.packages.len())
                        .expect("source closure package index fits in u32");
                    self.traversal.package_indices_by_key.push(new_u32);
                    if insert_at + 1 < self.traversal.package_indices_by_key.len() {
                        self.traversal.package_indices_by_key[insert_at..].rotate_right(1);
                    }
                    self.traversal.packages.push(AcceptedPackage {
                        key: target,
                        custody: selected.custody,
                        depth: selected.depth,
                        dependencies: Vec::new(),
                        dependency_target_indices: std::sync::Arc::from([]),
                        primary_origins: vec![origin],
                        conflicting_custodies: Vec::new(),
                    });
                    self.traversal.pending.push_back(new_u32);
                    new_u32
                }
            };
            dependency_target_indices.push(target_u32);
        }
        let requester_package = &mut self.traversal.packages[self.requester_index];
        requester_package.dependencies = resolved;
        requester_package.dependency_target_indices = dependency_target_indices.into();
        Ok(self.traversal)
    }
}

// Cap conflict explanation path collection and exploration steps so a diamond
// dependency graph (with up to 2^depth simple paths) or a cyclic conflict graph
// cannot hang or exhaust memory while constructing `ConflictingCustody`.
const MAX_CONFLICT_REQUESTING_PATHS: usize = 64;
const MAX_CONFLICT_PATH_VISITS: usize = 4096;

fn collect_conflicts(
    root_index: usize,
    root: &PackageKey,
    packages: &[AcceptedPackage],
    package_indices_by_key: &[u32],
) -> Vec<PackageSourceClosureConflict> {
    let mut reverse_adjacency: Option<Vec<Vec<u32>>> = None;
    package_indices_by_key
        .iter()
        .filter_map(|&package_position| {
            let package = &packages[package_position as usize];
            if package.conflicting_custodies.is_empty() {
                return None;
            }
            let reverse =
                reverse_adjacency.get_or_insert_with(|| build_reverse_adjacency(packages));
            let graph = ConflictPathGraph {
                root_index,
                root,
                packages,
                reverse,
            };
            let key = &package.key;
            let candidates =
                std::iter::once((&package.custody, package.primary_origins.as_slice()))
                    .chain(
                        package
                            .conflicting_custodies
                            .iter()
                            .map(|candidate| (&candidate.custody, candidate.origins.as_slice())),
                    )
                    .map(|(custody, origins)| {
                        let mut requesting_paths = Vec::new();
                        for origin in origins {
                            if requesting_paths.len() >= MAX_CONFLICT_REQUESTING_PATHS {
                                break;
                            }
                            append_paths_for_origin(
                                graph,
                                origin,
                                key,
                                &mut requesting_paths,
                                MAX_CONFLICT_REQUESTING_PATHS,
                            );
                        }
                        PackageSourceClosureConflictCandidate {
                            custody: custody.clone(),
                            requesting_paths,
                        }
                    })
                    .collect();
            Some(PackageSourceClosureConflict {
                key: key.clone(),
                candidates,
            })
        })
        .collect()
}

fn build_reverse_adjacency(packages: &[AcceptedPackage]) -> Vec<Vec<u32>> {
    let mut reverse = vec![Vec::new(); packages.len()];
    for (requester_index, package) in packages.iter().enumerate() {
        let requester_u32 = requester_index as u32;
        for &target_u32 in package.dependency_target_indices.iter() {
            reverse[target_u32 as usize].push(requester_u32);
        }
    }
    reverse
}

fn reverse_reachable_from(target_index: usize, reverse: &[Vec<u32>]) -> Vec<bool> {
    let mut can_reach = vec![false; reverse.len()];
    let mut pending = Vec::new();
    can_reach[target_index] = true;
    pending.push(target_index);
    while let Some(node) = pending.pop() {
        for &predecessor in &reverse[node] {
            let predecessor_slot = predecessor as usize;
            if !can_reach[predecessor_slot] {
                can_reach[predecessor_slot] = true;
                pending.push(predecessor_slot);
            }
        }
    }
    can_reach
}

#[derive(Clone, Copy)]
struct ConflictPathGraph<'a> {
    root_index: usize,
    root: &'a PackageKey,
    packages: &'a [AcceptedPackage],
    reverse: &'a [Vec<u32>],
}

fn append_paths_for_origin(
    graph: ConflictPathGraph<'_>,
    origin: &CustodyOrigin,
    target: &PackageKey,
    paths: &mut Vec<DependencyRequestPath>,
    limit: usize,
) {
    if paths.len() >= limit {
        return;
    }
    match origin {
        CustodyOrigin::Root => paths.push(DependencyRequestPath {
            root: graph.root.clone(),
            steps: Vec::new(),
        }),
        CustodyOrigin::Dependency {
            requester_index,
            purpose,
            dependency_index,
            alias,
        } => {
            let requester_slot = *requester_index as usize;
            let requester = &graph.packages[requester_slot].key;
            let start_len = paths.len();
            collect_paths_to_package(
                graph.root_index,
                graph.root,
                requester_slot,
                graph.packages,
                graph.reverse,
                paths,
                limit,
            );
            for path in &mut paths[start_len..] {
                path.steps.push(DependencyRequestPathStep {
                    requester: requester.clone(),
                    purpose: *purpose,
                    dependency_index: *dependency_index,
                    alias: alias.clone(),
                    target: target.clone(),
                });
            }
        }
    }
}

fn collect_paths_to_package(
    root_index: usize,
    root: &PackageKey,
    target_index: usize,
    packages: &[AcceptedPackage],
    reverse: &[Vec<u32>],
    paths: &mut Vec<DependencyRequestPath>,
    limit: usize,
) {
    if paths.len() >= limit {
        return;
    }
    if root_index == target_index {
        paths.push(DependencyRequestPath {
            root: root.clone(),
            steps: Vec::new(),
        });
        return;
    }
    let can_reach_target = reverse_reachable_from(target_index, reverse);
    if !can_reach_target[root_index] {
        return;
    }
    let mut active = vec![false; packages.len()];
    let mut steps: Vec<DependencyRequestPathStep> = Vec::new();
    let mut frames: Vec<(usize, usize)> = Vec::new();
    let mut remaining_visits = MAX_CONFLICT_PATH_VISITS;
    active[root_index] = true;
    frames.push((root_index, 0));

    while let Some((current_index, next_edge)) = frames.last_mut() {
        if paths.len() >= limit || remaining_visits == 0 {
            break;
        }
        let current_slot = *current_index;
        let current = &packages[current_slot];
        debug_assert_eq!(
            current
                .custody
                .dependency_projections()
                .authored_request_count(),
            current.dependencies.len()
        );
        debug_assert_eq!(
            current.dependencies.len(),
            current.dependency_target_indices.len()
        );
        if *next_edge >= current.dependencies.len() {
            active[current_slot] = false;
            frames.pop();
            steps.pop();
            continue;
        }
        let edge_index = *next_edge;
        *next_edge += 1;
        let next_slot = current.dependency_target_indices[edge_index] as usize;
        if active[next_slot] || !can_reach_target[next_slot] {
            continue;
        }
        remaining_visits -= 1;
        let dependency = &current.dependencies[edge_index];
        let step = DependencyRequestPathStep {
            requester: current.key.clone(),
            purpose: dependency.purpose(),
            dependency_index: dependency.dependency_index(),
            alias: dependency.alias().clone(),
            target: dependency.target().clone(),
        };
        if next_slot == target_index {
            let mut completed_steps = Vec::with_capacity(steps.len() + 1);
            completed_steps.extend(steps.iter().cloned());
            completed_steps.push(step);
            paths.push(DependencyRequestPath {
                root: root.clone(),
                steps: completed_steps,
            });
            continue;
        }
        steps.push(step);
        active[next_slot] = true;
        frames.push((next_slot, 0));
    }
}
