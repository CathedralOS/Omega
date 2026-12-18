// Complete dependency-graph construction, validation, and canonical source-closure identity.
//
// `reconcile` drives bounded source-closure traversal and custody reconciliation into a
// `ResolvedPackageClosure`. `ResolvedPackageClosure::new` validates that the graph is
// finite, reachable from the root, acyclic, free of duplicate `(purpose, alias)` bindings
// per requester, and free of conflicting source resolutions for any `PackageKey`, pre-resolving
// all edges once into a flat CSR adjacency table (`edge_offsets` / `edge_targets`) shared by
// reachability DFS and cycle detection. Sibling submodules project validated closures into
// `CanonicalSourceClosureSubject` (`subject`), compare executed graphs against retained locks
// (`accepted`), and preserve unselected Git repository pins during selective updates (`git_pins`).

// This module validates and indexes graphs over already-acquired source declarations; it does
// not perform transport acquisition or Build execution itself.

mod accepted;
mod git_pins;
#[path = "reconcile/reconcile.rs"]
pub(crate) mod reconcile;
mod root_request;
pub(crate) mod subject;

use crate::declarations::BuildDeclarationKind;
use crate::declarations::dependencies::DependencyPurpose;
use crate::declarations::{AliasName, PackageKey};
pub(crate) use accepted::{
    admit_locked_build_activation, admit_locked_issued_source_request, admit_locked_source_request,
    mutable_local_graph_matches,
};
use build_consent::source_acquisition::{IdentityError, ImmutableSourceResolution};
pub(crate) use git_pins::{GitDependencyPins, GitResolutionOptions};
pub(crate) use reconcile::{
    DependencyRequestPath, ExactTargetPackageSourceClosure, ResolvedPackageSourceClosure,
};
pub(crate) use root_request::PackageRootSourceRequest;
pub(crate) use subject::{
    CanonicalDependencySourceRequest, CanonicalDependencySourceSelection,
    CanonicalRootSourceRequest, CanonicalSourceClosureSubject, CanonicalSourceClosureSubjectError,
    CanonicalSourceClosureSubjectFingerprint, CanonicalSourceClosureSubjectLimits,
};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct ResolvedSourceIdentity {
    key: PackageKey,
    resolution: ImmutableSourceResolution, // Invariant: `resolution.matches_lineage(key.source_lineage())`.
}

impl ResolvedSourceIdentity {
    pub fn new(
        key: PackageKey,
        resolution: ImmutableSourceResolution,
    ) -> Result<Self, IdentityError> {
        if !resolution.matches_lineage(key.source_lineage()) {
            return Err(IdentityError::ResolutionLineageMismatch);
        }

        Ok(Self { key, resolution })
    }

    pub(crate) fn from_validated_parts(
        key: PackageKey,
        resolution: ImmutableSourceResolution,
    ) -> Self {
        debug_assert!(resolution.matches_lineage(key.source_lineage()));
        Self { key, resolution }
    }

    pub(crate) fn index_in(packages: &[Self], key: &PackageKey) -> Option<usize> {
        let first = packages.first()?;
        match first.key().cmp(key) {
            std::cmp::Ordering::Equal => return Some(0),
            std::cmp::Ordering::Greater => return None,
            std::cmp::Ordering::Less => {}
        }
        let last_index = packages.len() - 1;
        if last_index == 0 {
            return None;
        }
        match packages[last_index].key().cmp(key) {
            std::cmp::Ordering::Equal => return Some(last_index),
            std::cmp::Ordering::Less => return None,
            std::cmp::Ordering::Greater => {}
        }
        if last_index == 1 {
            return None;
        }
        packages[1..last_index]
            .binary_search_by(|source| source.key().cmp(key))
            .ok()
            .map(|offset| offset + 1)
    }

    pub(crate) fn exact_index_in(packages: &[Self], identity: &Self) -> Option<usize> {
        Self::index_in(packages, identity.key()).filter(|position| &packages[*position] == identity)
    }

    pub fn key(&self) -> &PackageKey {
        &self.key
    }

    pub fn resolution(&self) -> &ImmutableSourceResolution {
        &self.resolution
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ResolvedDependency {
    purpose: DependencyPurpose,
    dependency_index: usize, // zero-based position in the requester's authored rows for this purpose scope
    alias: AliasName,
    target: PackageKey,
}

impl ResolvedDependency {
    pub fn new(
        purpose: DependencyPurpose,
        dependency_index: usize,
        alias: AliasName,
        target: PackageKey,
    ) -> Self {
        Self {
            purpose,
            dependency_index,
            alias,
            target,
        }
    }

    pub const fn purpose(&self) -> DependencyPurpose {
        self.purpose
    }

    pub const fn dependency_index(&self) -> usize {
        self.dependency_index
    }

    pub fn alias(&self) -> &AliasName {
        &self.alias
    }

    pub fn target(&self) -> &PackageKey {
        &self.target
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ResolvedPackageNode {
    source: ResolvedSourceIdentity,
    dependencies: Vec<ResolvedDependency>,
}

impl ResolvedPackageNode {
    pub fn new(source: ResolvedSourceIdentity, dependencies: Vec<ResolvedDependency>) -> Self {
        Self {
            source,
            dependencies,
        }
    }

    pub fn source(&self) -> &ResolvedSourceIdentity {
        &self.source
    }

    pub fn dependencies(&self) -> &[ResolvedDependency] {
        &self.dependencies
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ResolvedPackageClosure {
    root: PackageKey,
    root_role: BuildDeclarationKind,
    packages: Vec<ResolvedPackageNode>,
    // Empty when `packages` is already strictly sorted by `source.key()` (identity order);
    // otherwise sorted indices into `packages` ordered by `packages[index].source.key()`.
    package_indices: Vec<u32>,
}

// Binary-searches `packages` directly when already strictly sorted (`package_indices` empty),
// or through the indirection table otherwise, checking endpoints first to skip search on small graphs.
fn lookup_package_position(
    packages: &[ResolvedPackageNode],
    package_indices: &[u32],
    key: &PackageKey,
) -> Option<usize> {
    if package_indices.is_empty() {
        let first = packages.first()?;
        match first.source.key().cmp(key) {
            std::cmp::Ordering::Equal => return Some(0),
            std::cmp::Ordering::Greater => return None,
            std::cmp::Ordering::Less => {}
        }
        let last_index = packages.len() - 1;
        if last_index == 0 {
            return None;
        }
        match packages[last_index].source.key().cmp(key) {
            std::cmp::Ordering::Equal => return Some(last_index),
            std::cmp::Ordering::Less => return None,
            std::cmp::Ordering::Greater => {}
        }
        if last_index == 1 {
            return None;
        }
        packages[1..last_index]
            .binary_search_by(|node| node.source.key().cmp(key))
            .ok()
            .map(|offset| offset + 1)
    } else {
        let first_slot = package_indices[0] as usize;
        match packages[first_slot].source.key().cmp(key) {
            std::cmp::Ordering::Equal => return Some(first_slot),
            std::cmp::Ordering::Greater => return None,
            std::cmp::Ordering::Less => {}
        }
        let last_index = package_indices.len() - 1;
        if last_index == 0 {
            return None;
        }
        let last_slot = package_indices[last_index] as usize;
        match packages[last_slot].source.key().cmp(key) {
            std::cmp::Ordering::Equal => return Some(last_slot),
            std::cmp::Ordering::Less => return None,
            std::cmp::Ordering::Greater => {}
        }
        if last_index == 1 {
            return None;
        }
        package_indices[1..last_index]
            .binary_search_by(|&index| packages[index as usize].source.key().cmp(key))
            .ok()
            .map(|offset| package_indices[offset + 1] as usize)
    }
}

impl ResolvedPackageClosure {
    pub fn new(
        root: PackageKey,
        root_role: BuildDeclarationKind,
        packages: Vec<ResolvedPackageNode>,
    ) -> Result<Self, Vec<PackageClosureValidationError>> {
        let mut errors = Vec::new();
        let package_count =
            u32::try_from(packages.len()).expect("package closure node count fits in u32");
        let strictly_sorted = packages
            .windows(2)
            .all(|pair| pair[0].source.key() < pair[1].source.key());

        let (package_indices, first_by_authored) = if strictly_sorted {
            (Vec::new(), None)
        } else {
            let mut sorted_order: Vec<u32> = (0..package_count).collect();
            sorted_order.sort_unstable_by(|&left, &right| {
                packages[left as usize]
                    .source
                    .key()
                    .cmp(packages[right as usize].source.key())
                    .then_with(|| left.cmp(&right))
            });
            let mut indices: Vec<u32> = Vec::with_capacity(packages.len());
            let mut first_by_authored: Vec<u32> = (0..package_count).collect();
            for index in sorted_order {
                if let Some(&previous_index) = indices.last()
                    && packages[previous_index as usize].source.key()
                        == packages[index as usize].source.key()
                {
                    first_by_authored[index as usize] = previous_index;
                } else {
                    indices.push(index);
                }
            }
            (indices, Some(first_by_authored))
        };

        let mut seen_aliases: Vec<(DependencyPurpose, &AliasName)> = Vec::new();
        for (index, package) in packages.iter().enumerate() {
            let key = package.source.key();
            if let Some(first_map) = &first_by_authored {
                let previous_index = first_map[index] as usize;
                if previous_index != index {
                    let previous = &packages[previous_index];
                    if previous.source.resolution() == package.source.resolution() {
                        errors.push(PackageClosureValidationError::DuplicatePackage {
                            key: key.clone(),
                        });
                    } else {
                        errors.push(PackageClosureValidationError::ConflictingResolution {
                            key: key.clone(),
                            first: previous.source.resolution().clone(),
                            conflicting: package.source.resolution().clone(),
                        });
                    }
                }
            }

            let dependencies = package.dependencies();
            if dependencies.len() == 2 {
                if dependencies[0].purpose() == dependencies[1].purpose()
                    && dependencies[0].alias() == dependencies[1].alias()
                {
                    errors.push(PackageClosureValidationError::DuplicateAlias {
                        requester: key.clone(),
                        purpose: dependencies[1].purpose(),
                        alias: dependencies[1].alias().clone(),
                    });
                }
            } else if dependencies.len() > 2 {
                let mut using_sorted_vec = false;
                let mut previous_entry: Option<(DependencyPurpose, &AliasName)> = None;
                for (dependency_index, dependency) in dependencies.iter().enumerate() {
                    let entry = (dependency.purpose(), dependency.alias());
                    if using_sorted_vec {
                        if !insert_sorted_unique(&mut seen_aliases, entry) {
                            errors.push(PackageClosureValidationError::DuplicateAlias {
                                requester: key.clone(),
                                purpose: dependency.purpose(),
                                alias: dependency.alias().clone(),
                            });
                        }
                    } else if let Some(previous) = previous_entry {
                        match previous.cmp(&entry) {
                            std::cmp::Ordering::Less => previous_entry = Some(entry),
                            std::cmp::Ordering::Equal => {
                                errors.push(PackageClosureValidationError::DuplicateAlias {
                                    requester: key.clone(),
                                    purpose: dependency.purpose(),
                                    alias: dependency.alias().clone(),
                                });
                            }
                            std::cmp::Ordering::Greater => {
                                seen_aliases.clear();
                                seen_aliases.reserve(dependencies.len());
                                // Prior entries were validated non-decreasing, so a single
                                // linear extend + dedup seeds a strictly sorted table.
                                seen_aliases.extend(
                                    dependencies[..dependency_index]
                                        .iter()
                                        .map(|prior| (prior.purpose(), prior.alias())),
                                );
                                seen_aliases.dedup();
                                if !insert_sorted_unique(&mut seen_aliases, entry) {
                                    errors.push(PackageClosureValidationError::DuplicateAlias {
                                        requester: key.clone(),
                                        purpose: dependency.purpose(),
                                        alias: dependency.alias().clone(),
                                    });
                                }
                                using_sorted_vec = true;
                            }
                        }
                    } else {
                        previous_entry = Some(entry);
                    }
                }
            }
        }

        if root_role == BuildDeclarationKind::Workspace {
            errors.push(PackageClosureValidationError::InvalidRootRole { role: root_role });
        }

        let root_index = lookup_package_position(&packages, &package_indices, &root);
        if root_index.is_none() {
            errors.push(PackageClosureValidationError::MissingRoot { root: root.clone() });
        }

        // Pre-resolve every dependency target once into a flat CSR adjacency table
        // shared by missing-target validation, reachability DFS, and cycle detection.
        let total_edges: usize = packages.iter().map(|node| node.dependencies().len()).sum();
        let _ = u32::try_from(total_edges).expect("package closure edge count fits in u32");
        let mut edge_offsets: Vec<u32> = Vec::with_capacity(packages.len() + 1);
        let mut edge_targets: Vec<u32> = Vec::with_capacity(total_edges);
        for package in &packages {
            edge_offsets.push(edge_targets.len() as u32);
            for dependency in package.dependencies() {
                if let Some(target_index) =
                    lookup_package_position(&packages, &package_indices, dependency.target())
                {
                    edge_targets.push(target_index as u32);
                } else {
                    errors.push(PackageClosureValidationError::MissingDependencyTarget {
                        requester: package.source.key().clone(),
                        purpose: dependency.purpose(),
                        alias: dependency.alias().clone(),
                        target: dependency.target().clone(),
                    });
                }
            }
        }
        edge_offsets.push(edge_targets.len() as u32);

        if let Some(root_index) = root_index {
            let unique_package_count = if package_indices.is_empty() {
                packages.len()
            } else {
                package_indices.len()
            };
            let mut reachable = vec![false; packages.len()];
            let mut pending: Vec<u32> = Vec::with_capacity(unique_package_count);
            reachable[root_index] = true;
            pending.push(root_index as u32);
            while let Some(index) = pending.pop() {
                let index = index as usize;
                let start = edge_offsets[index] as usize;
                let end = edge_offsets[index + 1] as usize;
                for &target_index in edge_targets[start..end].iter().rev() {
                    let target = target_index as usize;
                    if !reachable[target] {
                        reachable[target] = true;
                        pending.push(target_index);
                    }
                }
            }
            if package_indices.is_empty() {
                for (index, package) in packages.iter().enumerate() {
                    if !reachable[index] {
                        errors.push(PackageClosureValidationError::UnreachablePackage {
                            key: package.source.key().clone(),
                        });
                    }
                }
            } else {
                for &index in &package_indices {
                    let index = index as usize;
                    if !reachable[index] {
                        errors.push(PackageClosureValidationError::UnreachablePackage {
                            key: packages[index].source.key().clone(),
                        });
                    }
                }
            }
        }

        if let Some(cycle) =
            find_dependency_cycle(&packages, &package_indices, &edge_offsets, &edge_targets)
        {
            errors.push(PackageClosureValidationError::DependencyCycle { cycle });
        }

        if errors.is_empty() {
            Ok(Self {
                root,
                root_role,
                packages,
                package_indices,
            })
        } else {
            Err(errors)
        }
    }

    pub fn root(&self) -> &PackageKey {
        &self.root
    }

    pub const fn root_role(&self) -> BuildDeclarationKind {
        self.root_role
    }

    pub fn packages(&self) -> &[ResolvedPackageNode] {
        &self.packages
    }

    pub fn package(&self, key: &PackageKey) -> Option<&ResolvedPackageNode> {
        self.package_position(key)
            .map(|position| &self.packages[position])
    }

    pub(crate) fn package_position(&self, key: &PackageKey) -> Option<usize> {
        lookup_package_position(&self.packages, &self.package_indices, key)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum PackageClosureValidationError {
    InvalidRootRole {
        role: BuildDeclarationKind,
    },
    MissingRoot {
        root: PackageKey,
    },
    DuplicatePackage {
        key: PackageKey,
    },
    ConflictingResolution {
        key: PackageKey,
        first: ImmutableSourceResolution,
        conflicting: ImmutableSourceResolution,
    },
    DuplicateAlias {
        requester: PackageKey,
        purpose: DependencyPurpose,
        alias: AliasName,
    },
    MissingDependencyTarget {
        requester: PackageKey,
        purpose: DependencyPurpose,
        alias: AliasName,
        target: PackageKey,
    },
    UnreachablePackage {
        key: PackageKey,
    },
    DependencyCycle {
        cycle: Vec<PackageKey>, // first and last entries are the same package
    },
}

fn lookup_sorted<T: Ord>(sorted: &[T], value: &T) -> Result<usize, usize> {
    let Some(last) = sorted.last() else {
        return Err(0);
    };
    let last_index = sorted.len() - 1;
    match last.cmp(value) {
        std::cmp::Ordering::Less => return Err(sorted.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        return Err(0);
    }
    match sorted[0].cmp(value) {
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Less => {}
    }
    if last_index == 1 {
        return Err(1);
    }
    match sorted[1..last_index].binary_search(value) {
        Ok(offset) => Ok(offset + 1),
        Err(offset) => Err(offset + 1),
    }
}

fn insert_sorted_unique<T: Ord>(sorted: &mut Vec<T>, value: T) -> bool {
    match lookup_sorted(sorted, &value) {
        Ok(_) => false,
        Err(insert_at) => {
            sorted.insert(insert_at, value);
            true
        }
    }
}

/// Packages reachable from `root` by depth-first search over the edges `follow`
/// admits. Edges are visited in authored order; a key with no node is still
/// reachable but has no outgoing edges.
pub(crate) fn reachable_packages<'node>(
    root: &PackageKey,
    node: impl Fn(&PackageKey) -> Option<&'node ResolvedPackageNode>,
    follow: impl Fn(&PackageKey, &ResolvedDependency) -> bool,
) -> Vec<PackageKey> {
    let mut visited: Vec<PackageKey> = Vec::new();
    let mut pending = vec![root.clone()];
    while let Some(key) = pending.pop() {
        let insert_at = match lookup_sorted(&visited, &key) {
            Ok(_) => continue,
            Err(insert_at) => insert_at,
        };
        if let Some(package_node) = node(&key) {
            for dependency in package_node.dependencies().iter().rev() {
                let target = dependency.target();
                if follow(&key, dependency)
                    && target != &key
                    && lookup_sorted(&visited, target).is_err()
                {
                    pending.push(target.clone());
                }
            }
        }
        visited.insert(insert_at, key);
    }
    visited
}

fn find_dependency_cycle(
    packages: &[ResolvedPackageNode],
    package_indices: &[u32],
    edge_offsets: &[u32],
    edge_targets: &[u32],
) -> Option<Vec<PackageKey>> {
    let unique_package_count = if package_indices.is_empty() {
        packages.len()
    } else {
        package_indices.len()
    };
    let mut states = vec![0u8; packages.len()];
    let mut stack: Vec<u32> = Vec::with_capacity(unique_package_count);

    if package_indices.is_empty() {
        for index in 0..packages.len() {
            if states[index] == 0
                && let Some(cycle) = visit_for_cycle(
                    index as u32,
                    packages,
                    edge_offsets,
                    edge_targets,
                    &mut states,
                    &mut stack,
                )
            {
                return Some(cycle);
            }
        }
    } else {
        for &index in package_indices {
            if states[index as usize] == 0
                && let Some(cycle) = visit_for_cycle(
                    index,
                    packages,
                    edge_offsets,
                    edge_targets,
                    &mut states,
                    &mut stack,
                )
            {
                return Some(cycle);
            }
        }
    }

    None
}

// Three-color DFS cycle detector: `states` uses 0 = unvisited, 1 = on active `stack`, 2 = finished.
fn visit_for_cycle(
    index: u32,
    packages: &[ResolvedPackageNode],
    edge_offsets: &[u32],
    edge_targets: &[u32],
    states: &mut [u8],
    stack: &mut Vec<u32>,
) -> Option<Vec<PackageKey>> {
    let slot = index as usize;
    states[slot] = 1;
    stack.push(index);

    let start = edge_offsets[slot] as usize;
    let end = edge_offsets[slot + 1] as usize;
    for &target_index in &edge_targets[start..end] {
        let target_slot = target_index as usize;
        match states[target_slot] {
            1 => {
                let cycle_start = stack
                    .iter()
                    .position(|&candidate| candidate == target_index)
                    .expect("a visiting package is present in the DFS stack");
                let mut cycle = Vec::with_capacity(stack.len() - cycle_start + 1);
                for &member in &stack[cycle_start..] {
                    cycle.push(packages[member as usize].source.key().clone());
                }
                cycle.push(packages[target_slot].source.key().clone());
                return Some(cycle);
            }
            2 => {}
            _ => {
                if let Some(cycle) = visit_for_cycle(
                    target_index,
                    packages,
                    edge_offsets,
                    edge_targets,
                    states,
                    stack,
                ) {
                    return Some(cycle);
                }
            }
        }
    }

    let removed = stack.pop();
    debug_assert_eq!(removed, Some(index));
    states[slot] = 2;
    None
}
