// Computes the first canonical breadth-first dependency path (`PackagePolicyDependencyPath`) from a source closure subject's root to each package.

use super::{
    PackagePolicyChangeError as Error, PackagePolicyDependencyPath,
    PackagePolicyDependencyPathStep, limits::Budget,
};
use crate::declarations::PackageKey;
use crate::resolution::graph::CanonicalSourceClosureSubject;
use semantic_vocabulary::PackageKeyIdentity;

#[derive(Clone, Copy)]
struct ParentLink {
    requester: u32, // Index into `subject.packages()`.
    edge: u32,      // Index into `subject.dependency_requests()`, or `u32::MAX` for unvisited/root.
}

impl ParentLink {
    const NONE: Self = Self {
        requester: u32::MAX,
        edge: u32::MAX,
    };

    const fn is_none(self) -> bool {
        self.edge == u32::MAX
    }
}

fn lookup_package_index<T>(
    packages: &[T],
    target: &PackageKey,
    key_of: impl Fn(&T) -> &PackageKey,
) -> Option<usize> {
    let first = packages.first()?;
    match key_of(first).cmp(target) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = packages.len() - 1;
    if last_index == 0 {
        return None;
    }
    match key_of(&packages[last_index]).cmp(target) {
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return None;
    }
    packages[1..last_index]
        .binary_search_by(|package| key_of(package).cmp(target))
        .ok()
        .map(|offset| offset + 1)
}

fn first_requester_edge<T>(
    edges: &[T],
    requester: &PackageKey,
    requester_of: impl Fn(&T) -> &PackageKey,
) -> usize {
    let Some(first) = edges.first() else {
        return 0;
    };
    if requester_of(first) >= requester {
        return 0;
    }
    let last_index = edges.len() - 1;
    if requester_of(&edges[last_index]) < requester {
        return edges.len();
    }
    if last_index <= 1 {
        return 1;
    }
    1 + edges[1..last_index].partition_point(|edge| requester_of(edge) < requester)
}

pub(super) struct Paths<'a> {
    subject: &'a CanonicalSourceClosureSubject,
    root: u32, // Root package index in `subject.packages()`.
    root_identity: PackageKeyIdentity,
    identities: Vec<PackageKeyIdentity>, // Precomputed `PackageKeyIdentity` per package index.
    parents: Vec<ParentLink>, // BFS parent link per package index; diamond edges stay bound by `subject`.
}
impl<'a> Paths<'a> {
    pub(super) fn new(
        subject: &'a CanonicalSourceClosureSubject,
        budget: &mut Budget,
    ) -> Result<Self, Error> {
        let packages = subject.packages();
        let edges = subject.dependency_requests();
        if packages.len() >= u32::MAX as usize || edges.len() >= u32::MAX as usize {
            return Err(Error::AllocationFailed);
        }
        let root_key = subject.root().selected().key();
        let root =
            lookup_package_index(packages, root_key, |package| package.key()).ok_or_else(|| {
                Error::InvalidSourcePath {
                    package: Box::new(root_key.clone()),
                }
            })?;
        let root_u32 = root as u32;
        budget.slots::<PackageKeyIdentity>(packages.len())?;
        let mut identities = Vec::new();
        super::limits::reserve(&mut identities, packages.len())?;
        for package in packages {
            identities.push(package.key().identity());
        }
        let root_identity = identities[root];
        budget.slots::<ParentLink>(packages.len())?;
        let mut parents = Vec::new();
        super::limits::reserve(&mut parents, packages.len())?;
        parents.resize(packages.len(), ParentLink::NONE);
        if !edges.is_empty() {
            budget.slots::<u32>(packages.len())?;
            let mut queue = Vec::new();
            super::limits::reserve(&mut queue, packages.len())?;
            queue.push(root_u32);
            let mut position = 0;
            while position < queue.len() {
                let requester_index = queue[position];
                let requester = packages[requester_index as usize].key();
                position += 1;
                let first = first_requester_edge(edges, requester, |edge| edge.requester());
                for (offset, edge) in edges[first..]
                    .iter()
                    .enumerate()
                    .take_while(|(_, edge)| edge.requester() == requester)
                {
                    let selected_key = edge.selected().key();
                    if selected_key == root_key || selected_key == requester {
                        continue;
                    }
                    let selected =
                        lookup_package_index(packages, selected_key, |package| package.key())
                            .ok_or_else(|| Error::InvalidSourcePath {
                                package: Box::new(selected_key.clone()),
                            })?;
                    if parents[selected].is_none() {
                        parents[selected] = ParentLink {
                            requester: requester_index,
                            edge: (first + offset) as u32,
                        };
                        queue.push(selected as u32);
                    }
                }
            }
        }
        Ok(Self {
            subject,
            root: root_u32,
            root_identity,
            identities,
            parents,
        })
    }

    pub(super) fn identity_at(&self, package_index: usize) -> PackageKeyIdentity {
        self.identities[package_index]
    }

    pub(super) fn path_at(
        &self,
        start: usize,
        key: &PackageKey,
        budget: &mut Budget,
    ) -> Result<PackagePolicyDependencyPath, Error> {
        let packages = self.subject.packages();
        let root = self.root as usize;
        let mut current = if packages
            .get(start)
            .is_some_and(|package| package.key() == key)
        {
            start
        } else {
            lookup_package_index(packages, key, |package| package.key()).ok_or_else(|| {
                Error::InvalidSourcePath {
                    package: Box::new(key.clone()),
                }
            })?
        };
        if current == root {
            return Ok(PackagePolicyDependencyPath {
                root: self.root_identity,
                steps: Vec::new(),
            });
        }
        let start = current;
        let mut count = 0;
        while current != root {
            count += 1;
            if count > budget.limits.maximum_dependency_path_steps {
                return Err(Error::LimitExceeded {
                    resource: "dependency path steps",
                    maximum: budget.limits.maximum_dependency_path_steps,
                });
            }
            if count > packages.len() {
                return Err(Error::InvalidSourcePath {
                    package: Box::new(key.clone()),
                });
            }
            let (requester_index, edge) = self.parent(current, key)?;
            budget.context(edge.alias().as_str().len())?;
            current = requester_index;
        }
        budget.slots::<PackagePolicyDependencyPathStep>(count)?;
        let mut steps = Vec::new();
        super::limits::reserve(&mut steps, count)?;
        current = start;
        let mut target_identity = self.identities[start];
        while current != root {
            let (requester_index, edge) = self.parent(current, key)?;
            let requester_identity = self.identities[requester_index];
            let mut alias = String::new();
            crate::reserve!(alias, edge.alias().as_str().len(), Error);
            alias.push_str(edge.alias().as_str());
            steps.push(PackagePolicyDependencyPathStep {
                requester: requester_identity,
                purpose: edge.purpose(),
                dependency_index: edge.dependency_index(),
                alias,
                target: target_identity,
            });
            target_identity = requester_identity;
            current = requester_index;
        }
        steps.reverse();
        Ok(PackagePolicyDependencyPath {
            root: self.root_identity,
            steps,
        })
    }

    pub(super) fn charge_cloned_path(
        path: &PackagePolicyDependencyPath,
        budget: &mut Budget,
    ) -> Result<(), Error> {
        for step in &path.steps {
            budget.context(step.alias.len())?;
        }
        budget.slots::<PackagePolicyDependencyPathStep>(path.steps.len())
    }

    #[inline]
    fn parent(
        &self,
        index: usize,
        key: &PackageKey,
    ) -> Result<
        (
            usize,
            &crate::resolution::graph::CanonicalDependencySourceSelection,
        ),
        Error,
    > {
        let link = self.parents[index];
        if link.is_none() {
            return Err(Error::InvalidSourcePath {
                package: Box::new(key.clone()),
            });
        }
        self.subject
            .dependency_requests()
            .get(link.edge as usize)
            .map(|edge| (link.requester as usize, edge))
            .ok_or_else(|| Error::InvalidSourcePath {
                package: Box::new(key.clone()),
            })
    }
}
