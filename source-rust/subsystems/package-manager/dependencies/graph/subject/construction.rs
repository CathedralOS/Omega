// We construct and finalize `CanonicalSourceClosureSubject` from resolved
// target closures and recheck caller recovery limits over retained typed fields.

use super::{
    CanonicalDependencySourceSelection, CanonicalRootSourceSelection,
    CanonicalSourceClosureSubject, CanonicalSourceClosureSubjectError,
    CanonicalSourceClosureSubjectLimits,
};
use crate::declarations::dependencies::read::DependencyProjections;
use crate::resolution::graph::{ExactTargetPackageSourceClosure, ResolvedSourceIdentity};
use crate::resolution::source::PackageSourceNavigation;
use target::TargetProfile;

use super::encoding::{encode_subject, fingerprint};
use super::usage::Budget;
use super::validation::{canonical_root_request, validate_subject};

impl CanonicalSourceClosureSubject {
    pub(crate) fn validate_recovery_limits(
        &self,
        limits: CanonicalSourceClosureSubjectLimits,
    ) -> Result<(), CanonicalSourceClosureSubjectError> {
        let limits = limits.compiler_bounded();
        if self.canonical_bytes.len() > limits.maximum_record_bytes {
            return Err(CanonicalSourceClosureSubjectError::new(
                "source-closure subject exceeds its record-byte limit",
            ));
        }
        let mut budget = Budget::new(usize::MAX);
        validate_subject(
            &self.root,
            &self.packages,
            &self.package_navigations,
            &self.package_dependency_projections,
            &self.dependency_requests,
            limits,
            &mut budget,
        )?;
        super::catalog::validate(self, &self.catalog_dependencies, limits, &mut budget)
    }

    pub(crate) fn from_resolved(
        target_closure: &ExactTargetPackageSourceClosure<'_>,
        limits: CanonicalSourceClosureSubjectLimits,
    ) -> Result<Self, CanonicalSourceClosureSubjectError> {
        let limits = limits.compiler_bounded();
        let (
            root,
            packages,
            package_navigations,
            package_dependency_projections,
            dependency_requests,
        ) = Self::collect_resolved_fields(target_closure);
        let mut budget = Budget::new(usize::MAX);
        validate_subject(
            &root,
            &packages,
            &package_navigations,
            &package_dependency_projections,
            &dependency_requests,
            limits,
            &mut budget,
        )?;
        let dependencies = super::catalog::project(target_closure, limits)?;
        // :DeferredCanonicalEncode — We assemble the subject with empty catalog
        // and byte fields first because `catalog::validate` checks catalog
        // dependencies against the subject's own packages and navigations;
        // canonical bytes and fingerprint are computed only after that passes.
        let mut subject = Self {
            target_profile: target_closure.target_profile(),
            root,
            packages,
            package_navigations,
            package_dependency_projections,
            dependency_requests,
            catalog_dependencies: Vec::new(),
            canonical_bytes: Vec::new(),
            fingerprint: super::CanonicalSourceClosureSubjectFingerprint([0u8; 32]),
        };
        if !dependencies.is_empty() {
            super::catalog::validate(&subject, &dependencies, limits, &mut budget)?;
            subject.catalog_dependencies = dependencies;
        }
        let canonical_bytes = encode_subject(
            subject.target_profile,
            &subject.root,
            &subject.packages,
            &subject.package_navigations,
            &subject.package_dependency_projections,
            &subject.dependency_requests,
            &subject.catalog_dependencies,
            limits,
            &mut budget,
        )?;
        subject.fingerprint = fingerprint(&canonical_bytes);
        subject.canonical_bytes = canonical_bytes;
        Ok(subject)
    }

    pub(super) fn from_resolved_without_catalog(
        target_closure: &ExactTargetPackageSourceClosure<'_>,
        limits: CanonicalSourceClosureSubjectLimits,
    ) -> Result<Self, CanonicalSourceClosureSubjectError> {
        let (
            root,
            packages,
            package_navigations,
            package_dependency_projections,
            dependency_requests,
        ) = Self::collect_resolved_fields(target_closure);
        Self::finish(
            target_closure.target_profile(),
            root,
            packages,
            package_navigations,
            package_dependency_projections,
            dependency_requests,
            limits,
            &mut Budget::new(usize::MAX),
        )
    }

    fn collect_resolved_fields(
        target_closure: &ExactTargetPackageSourceClosure<'_>,
    ) -> (
        CanonicalRootSourceSelection,
        Vec<ResolvedSourceIdentity>,
        Vec<PackageSourceNavigation>,
        Vec<DependencyProjections>,
        Vec<CanonicalDependencySourceSelection>,
    ) {
        let closure = target_closure.source_closure();
        let root_view = closure.source_requests().root();
        let root = CanonicalRootSourceSelection {
            request: canonical_root_request(root_view.request()),
            role: closure.root_role(),
            selected: root_view.selected().clone(),
        };
        let mut packages = closure
            .graph()
            .packages()
            .iter()
            .map(|package| package.source().clone())
            .collect::<Vec<_>>();
        if packages.len() > 1 && !packages.is_sorted_by(|left, right| left.key() <= right.key()) {
            packages.sort_unstable_by(|left, right| left.key().cmp(right.key()));
        }
        let mut package_navigations = Vec::with_capacity(packages.len());
        let mut package_dependency_projections = Vec::with_capacity(packages.len());
        for package in &packages {
            let custody = closure
                .custody(package.key())
                .expect("validated closure retains every package custody");
            package_navigations.push(custody.navigation().clone());
            package_dependency_projections.push(custody.dependency_projections().clone());
        }
        let mut dependency_requests = closure
            .source_requests()
            .dependencies()
            .map(|selection| CanonicalDependencySourceSelection {
                requester: selection.requester().clone(),
                purpose: selection.purpose(),
                dependency_index: selection.dependency_index(),
                request: selection.request().clone(),
                alias: selection.alias().clone(),
                selected: selection.selected().clone(),
            })
            .collect::<Vec<_>>();
        if dependency_requests.len() > 1
            && !dependency_requests.is_sorted_by(|left, right| {
                (&left.requester, left.purpose, left.dependency_index)
                    <= (&right.requester, right.purpose, right.dependency_index)
            })
        {
            dependency_requests.sort_unstable_by(|left, right| {
                left.requester
                    .cmp(&right.requester)
                    .then(left.purpose.cmp(&right.purpose))
                    .then(left.dependency_index.cmp(&right.dependency_index))
            });
        }
        (
            root,
            packages,
            package_navigations,
            package_dependency_projections,
            dependency_requests,
        )
    }

    pub(super) fn finish(
        target_profile: TargetProfile,
        root: CanonicalRootSourceSelection,
        packages: Vec<ResolvedSourceIdentity>,
        package_navigations: Vec<PackageSourceNavigation>,
        package_dependency_projections: Vec<DependencyProjections>,
        dependency_requests: Vec<CanonicalDependencySourceSelection>,
        limits: CanonicalSourceClosureSubjectLimits,
        budget: &mut Budget,
    ) -> Result<Self, CanonicalSourceClosureSubjectError> {
        Self::finish_with_catalog(
            target_profile,
            root,
            packages,
            package_navigations,
            package_dependency_projections,
            dependency_requests,
            Vec::new(),
            limits,
            budget,
        )
    }

    pub(super) fn finish_with_catalog(
        target_profile: TargetProfile,
        root: CanonicalRootSourceSelection,
        packages: Vec<ResolvedSourceIdentity>,
        package_navigations: Vec<PackageSourceNavigation>,
        package_dependency_projections: Vec<DependencyProjections>,
        dependency_requests: Vec<CanonicalDependencySourceSelection>,
        catalog_dependencies: Vec<super::CanonicalCatalogDependency>,
        limits: CanonicalSourceClosureSubjectLimits,
        budget: &mut Budget,
    ) -> Result<Self, CanonicalSourceClosureSubjectError> {
        let limits = limits.compiler_bounded();
        validate_subject(
            &root,
            &packages,
            &package_navigations,
            &package_dependency_projections,
            &dependency_requests,
            limits,
            budget,
        )?;
        // :DeferredCanonicalEncode
        let mut subject = Self {
            target_profile,
            root,
            packages,
            package_navigations,
            package_dependency_projections,
            dependency_requests,
            catalog_dependencies: Vec::new(),
            canonical_bytes: Vec::new(),
            fingerprint: super::CanonicalSourceClosureSubjectFingerprint([0u8; 32]),
        };
        if !catalog_dependencies.is_empty() {
            super::catalog::validate(&subject, &catalog_dependencies, limits, budget)?;
            subject.catalog_dependencies = catalog_dependencies;
        }
        let canonical_bytes = encode_subject(
            subject.target_profile,
            &subject.root,
            &subject.packages,
            &subject.package_navigations,
            &subject.package_dependency_projections,
            &subject.dependency_requests,
            &subject.catalog_dependencies,
            limits,
            budget,
        )?;
        subject.fingerprint = fingerprint(&canonical_bytes);
        subject.canonical_bytes = canonical_bytes;
        Ok(subject)
    }

    #[cfg(test)]
    pub(super) fn with_catalog_dependencies(
        mut self,
        dependencies: Vec<super::CanonicalCatalogDependency>,
        limits: CanonicalSourceClosureSubjectLimits,
        budget: &mut Budget,
    ) -> Result<Self, CanonicalSourceClosureSubjectError> {
        super::catalog::validate(&self, &dependencies, limits, budget)?;
        if dependencies.is_empty() {
            return Ok(self);
        }
        let bytes = encode_subject(
            self.target_profile,
            &self.root,
            &self.packages,
            &self.package_navigations,
            &self.package_dependency_projections,
            &self.dependency_requests,
            &dependencies,
            limits,
            budget,
        )?;
        self.fingerprint = fingerprint(&bytes);
        self.canonical_bytes = bytes;
        self.catalog_dependencies = dependencies;
        Ok(self)
    }
}
