// We expose validated closure custody and zero-copy source-selection views.
// Source acquisition and dependency reconciliation happen once in
// `ResolvedPackageSourceClosure`; target-conditioned build activation,
// checking, review, and production consume `ExactTargetPackageSourceClosure` so
// source custody cannot be confused with target identity. Dependency request
// views borrow the requester's authored request without copying locator strings
// or choosing a single primary request in a diamond graph, and `dependency_path`
// computes a deterministic shortest root-to-package explanation path via BFS.

use super::super::{ResolvedPackageClosure, ResolvedSourceIdentity};
use super::DependencyRequestPath;
use super::DependencyRequestPaths;
use crate::declarations::BuildDeclarationKind;
use crate::declarations::dependencies::read::{DependencyPurpose, DependencySourceRequest};
use crate::declarations::{AliasName, PackageKey};
use crate::resolution::graph::PackageRootSourceRequest;
use crate::resolution::source::PackageSourceCustody;
use target::TargetProfile;

use std::path::Path;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ResolvedPackageSourceClosure {
    pub(super) root_request: PackageRootSourceRequest,
    pub(super) graph: ResolvedPackageClosure,
    pub(super) custodies: Vec<PackageSourceCustody>,
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct ExactTargetPackageSourceClosure<'a> {
    source_closure: &'a ResolvedPackageSourceClosure,
    target_profile: TargetProfile,
}

impl<'a> ExactTargetPackageSourceClosure<'a> {
    pub const fn source_closure(&self) -> &'a ResolvedPackageSourceClosure {
        self.source_closure
    }

    pub const fn target_profile(&self) -> TargetProfile {
        self.target_profile
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct ResolvedRootPackageSourceRequest<'a> {
    request: &'a PackageRootSourceRequest,
    selected: &'a ResolvedSourceIdentity,
}

impl<'a> ResolvedRootPackageSourceRequest<'a> {
    pub fn request(&self) -> &'a PackageRootSourceRequest {
        self.request
    }

    pub fn selected(&self) -> &'a ResolvedSourceIdentity {
        self.selected
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct ResolvedDependencySourceRequest<'a> {
    requester: &'a PackageKey,
    purpose: DependencyPurpose,
    dependency_index: usize,
    request: &'a DependencySourceRequest,
    alias: &'a AliasName,
    selected: &'a ResolvedSourceIdentity,
}

impl<'a> ResolvedDependencySourceRequest<'a> {
    pub fn requester(&self) -> &'a PackageKey {
        self.requester
    }

    pub const fn purpose(&self) -> DependencyPurpose {
        self.purpose
    }

    pub const fn dependency_index(&self) -> usize {
        self.dependency_index
    }

    pub fn request(&self) -> &'a DependencySourceRequest {
        self.request
    }

    pub fn alias(&self) -> &'a AliasName {
        self.alias
    }

    pub fn selected(&self) -> &'a ResolvedSourceIdentity {
        self.selected
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct ResolvedPackageSourceRequestSet<'a> {
    closure: &'a ResolvedPackageSourceClosure,
}

impl<'a> ResolvedPackageSourceRequestSet<'a> {
    pub fn root(&self) -> ResolvedRootPackageSourceRequest<'a> {
        let selected = self
            .closure
            .graph
            .package(self.closure.graph.root())
            .expect("validated closure contains its root package")
            .source();
        ResolvedRootPackageSourceRequest {
            request: &self.closure.root_request,
            selected,
        }
    }

    pub fn dependencies(&self) -> impl Iterator<Item = ResolvedDependencySourceRequest<'a>> + 'a {
        let closure = self.closure;
        debug_assert_eq!(closure.graph.packages().len(), closure.custodies.len());
        closure
            .graph
            .packages()
            .iter()
            .zip(&closure.custodies)
            .flat_map(move |(requester, custody)| {
                let requester_key = requester.source().key();
                debug_assert_eq!(requester_key, custody.key());
                debug_assert_eq!(
                    requester.dependencies().len(),
                    custody.dependency_projections().authored_request_count()
                );
                requester.dependencies().iter().map(move |dependency| {
                    let request = &custody.dependency_requests(dependency.purpose())
                        [dependency.dependency_index()]
                    .source;
                    let selected = closure
                        .graph
                        .package(dependency.target())
                        .expect("validated dependency edge has a target package")
                        .source();
                    ResolvedDependencySourceRequest {
                        requester: requester_key,
                        purpose: dependency.purpose(),
                        dependency_index: dependency.dependency_index(),
                        request,
                        alias: dependency.alias(),
                        selected,
                    }
                })
            })
    }
}

impl ResolvedPackageSourceClosure {
    pub(crate) fn source_requests(&self) -> ResolvedPackageSourceRequestSet<'_> {
        ResolvedPackageSourceRequestSet { closure: self }
    }

    pub const fn for_exact_target(
        &self,
        target_profile: TargetProfile,
    ) -> ExactTargetPackageSourceClosure<'_> {
        ExactTargetPackageSourceClosure {
            source_closure: self,
            target_profile,
        }
    }

    pub fn graph(&self) -> &ResolvedPackageClosure {
        &self.graph
    }

    pub const fn root_role(&self) -> BuildDeclarationKind {
        self.graph.root_role()
    }

    pub fn custodies(&self) -> &[PackageSourceCustody] {
        &self.custodies
    }

    pub fn custody(&self, key: &PackageKey) -> Option<&PackageSourceCustody> {
        let first = self.custodies.first()?;
        match first.key().cmp(key) {
            std::cmp::Ordering::Equal => return Some(first),
            std::cmp::Ordering::Greater => return None,
            std::cmp::Ordering::Less => {}
        }
        let last_index = self.custodies.len() - 1;
        if last_index == 0 {
            return None;
        }
        match self.custodies[last_index].key().cmp(key) {
            std::cmp::Ordering::Equal => return Some(&self.custodies[last_index]),
            std::cmp::Ordering::Less => return None,
            std::cmp::Ordering::Greater => {}
        }
        if last_index == 1 {
            return None;
        }
        self.custodies[1..last_index]
            .binary_search_by(|custody| custody.key().cmp(key))
            .ok()
            .map(|offset| &self.custodies[offset + 1])
    }

    pub fn source_root(&self, key: &PackageKey) -> Option<&Path> {
        self.custody(key).map(PackageSourceCustody::snapshot_root)
    }

    pub(crate) fn dependency_path(&self, target: &PackageKey) -> Option<DependencyRequestPath> {
        let target_position = self.graph.package_position(target)?;
        if target == self.graph.root() {
            return Some(DependencyRequestPath {
                root: target.clone(),
                steps: Vec::new(),
            });
        }
        DependencyRequestPaths::new_with_stop_position(self, Some(target_position))?
            .path_at(target_position)
    }
}
