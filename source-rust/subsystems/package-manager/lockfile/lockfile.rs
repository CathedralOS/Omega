/*
Persistent project consent and its exact accepted compilation inputs.

Each target section in `PackageLock` (`PackageLockTarget`) retains the immutable
source graph, compact exact acceptance rows, occurrence-scoped semantic bindings,
compiler identity, and historical policy decisions. Recovery validates these records
without source acquisition or compiler execution; ordinary compilation must verify
source and compiler identity before admitting the retained inputs.
*/

mod acceptance;
mod compilation;
pub(crate) use acceptance::{
    PackageAcceptanceRow, PackagePolicyAcceptance, PackagePolicyOccurrence,
};
pub(crate) use compilation::AcceptedPackageCompilation;
mod decisions;
mod error;
mod limits;
pub(crate) mod occurrences;
mod text;
mod validation;

use self::PackageLockError as Error;
use crate::declarations::dependencies::DependencyPurpose;
use crate::resolution::graph::CanonicalSourceClosureSubject;
pub(crate) use decisions::{
    HistoricalPackagePolicyDecisions, HistoricalPackagePolicyError, HistoricalPackagePolicyLimits,
};
pub(crate) use error::PackageLockError;
pub(crate) use limits::PackageLockRecoveryLimits;
pub(crate) use occurrences::{
    PackageCheckedContext, PackageOccurrenceRoster, PackageOccurrenceRosterError,
};
use target::TargetProfile;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PackageLockTarget {
    source: CanonicalSourceClosureSubject,
    occurrences: Vec<PackagePolicyOccurrence>,
    decisions: HistoricalPackagePolicyDecisions,
}

impl PackageLockTarget {
    pub(crate) fn from_accepted_reviews(
        source: CanonicalSourceClosureSubject,
        reviews: &crate::review::CompilerIssuedPackageReviewSet,
        compiler_identity: [u8; 32],
        decisions: HistoricalPackagePolicyDecisions,
    ) -> Result<Self, Error> {
        let mut occurrences = Vec::new();
        let mut associations = Vec::new();
        crate::reserve!(occurrences, reviews.reviews().len(), Error);
        crate::reserve!(associations, reviews.reviews().len(), Error);
        let review_list = reviews.reviews();
        if review_list.len() > 8 {
            let mut indexed = Vec::new();
            crate::reserve!(indexed, review_list.len(), Error);
            for (index, review) in review_list.iter().enumerate() {
                indexed.push(((review.key(), review.checked_context().purpose()), index));
            }
            indexed.sort_unstable_by_key(|&(key, _)| key);
            for package in source.packages() {
                for purpose in DependencyPurpose::ALL {
                    if let Ok(pos) =
                        indexed.binary_search_by_key(&(package.key(), purpose), |&(key, _)| key)
                    {
                        let review = &review_list[indexed[pos].1];
                        occurrences.push(PackagePolicyOccurrence::from_review(
                            review,
                            compiler_identity,
                        )?);
                        associations.push((review.checked_context(), review.policy()));
                    }
                }
            }
        } else {
            for package in source.packages() {
                for purpose in DependencyPurpose::ALL {
                    if let Some(review) = reviews.review_occurrence(package.key(), purpose) {
                        occurrences.push(PackagePolicyOccurrence::from_review(
                            review,
                            compiler_identity,
                        )?);
                        associations.push((review.checked_context(), review.policy()));
                    }
                }
            }
        }
        let value = Self::from_occurrences(source, occurrences, decisions)?;
        let limits = PackageLockRecoveryLimits::default();
        self::validation::policy_source_membership(
            &value.source,
            &associations,
            limits.maximum_owned_bytes,
            limits.maximum_identity_nodes,
        )?;
        Ok(value)
    }

    pub(crate) fn from_occurrences(
        source: CanonicalSourceClosureSubject,
        occurrences: Vec<PackagePolicyOccurrence>,
        decisions: HistoricalPackagePolicyDecisions,
    ) -> Result<Self, Error> {
        let value = Self {
            source,
            occurrences,
            decisions,
        };
        value.validate()?;
        Ok(value)
    }

    pub fn source(&self) -> &CanonicalSourceClosureSubject {
        &self.source
    }
    pub fn occurrences(&self) -> &[PackagePolicyOccurrence] {
        &self.occurrences
    }
    pub fn target(&self) -> TargetProfile {
        self.source.target_profile()
    }

    pub fn execution_profile(&self) -> Option<TargetProfile> {
        self.occurrences
            .first()
            .and_then(|occurrence| occurrence.context().build_execution_profile())
    }

    fn validate(&self) -> Result<(), Error> {
        let mut has_preparation = false;
        for dependency in self.source.catalog_dependencies() {
            if dependency.observer.member().is_none() {
                return Err(Error::WorkspaceRootInput);
            }
            has_preparation |= dependency.preparation.is_some();
        }
        if has_preparation {
            return Err(Error::MultipleBuildEntries);
        }
        let roster =
            PackageOccurrenceRoster::derive(&self.source).map_err(|error| match error {
                self::PackageOccurrenceRosterError::AllocationFailed => Error::AllocationFailed,
                _ => Error::OccurrenceCoverage,
            })?;
        if self.occurrences.len() != roster.occurrence_count() {
            return Err(Error::OccurrenceCoverage);
        }
        let expected_execution_profile = self.execution_profile();
        let target_profile = self.target();
        let mut source_identities: Option<Vec<semantic_vocabulary::PackageKeyIdentity>> = None;
        let mut occurrences = self.occurrences.iter();
        for coverage in roster.coverages() {
            for purpose in coverage.purposes() {
                let occurrence = occurrences.next().ok_or(Error::OccurrenceCoverage)?;
                let context = occurrence.context();
                if occurrence.acceptance().package() != coverage.package().identity()
                    || context.purpose() != *purpose
                {
                    return Err(Error::OccurrenceCoverage);
                }
                occurrence.validate()?;
                let semantic_bindings = occurrence.compilation().semantic_bindings();
                if !semantic_bindings.is_empty() {
                    let identities = match source_identities.as_ref() {
                        Some(identities) => identities,
                        None => {
                            let mut ids = Vec::new();
                            crate::reserve!(ids, self.source.packages().len(), Error);
                            ids.extend(
                                self.source
                                    .packages()
                                    .iter()
                                    .map(|package| package.key().identity()),
                            );
                            if ids.len() > 1 {
                                ids.sort_unstable();
                            }
                            source_identities.insert(ids)
                        }
                    };
                    if semantic_bindings
                        .iter()
                        .any(|binding| identities.binary_search(&binding.package()).is_err())
                    {
                        return Err(Error::SourceCoverage);
                    }
                }
                if context.build_execution_profile() != expected_execution_profile {
                    return Err(Error::ExecutionProfileMismatch);
                }
                if *purpose == DependencyPurpose::Product && context.target() != target_profile {
                    return Err(Error::TargetMismatch);
                }
            }
        }
        if self.decisions.source_subject() != self.source.fingerprint() {
            return Err(Error::DecisionSourceMismatch);
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PackageLock {
    targets: Vec<PackageLockTarget>,
}

impl PackageLock {
    pub(crate) fn from_targets(targets: Vec<PackageLockTarget>) -> Result<Self, Error> {
        let value = Self { targets };
        value.validate(PackageLockRecoveryLimits::default())?;
        Ok(value)
    }

    pub fn targets(&self) -> &[PackageLockTarget] {
        &self.targets
    }

    pub fn target(&self, profile: TargetProfile) -> Option<&PackageLockTarget> {
        self.targets
            .binary_search_by(|target| {
                target
                    .target()
                    .identity()
                    .as_str()
                    .cmp(profile.identity().as_str())
            })
            .ok()
            .map(|index| &self.targets[index])
    }

    fn validate(&self, limits: PackageLockRecoveryLimits) -> Result<(), Error> {
        let Some(first) = self.targets.first() else {
            return Err(Error::EmptyTargets);
        };
        if self.targets.len() > limits.maximum_targets {
            return Err(Error::CountLimitExceeded);
        }
        if self.targets.len() > 1
            && self.targets.windows(2).any(|pair| {
                pair[0].target().identity().as_str() >= pair[1].target().identity().as_str()
            })
        {
            return Err(Error::TargetOrder);
        }
        let mut packages = 0usize;
        let mut requests = 0usize;
        let mut decisions = 0usize;
        let mut per_target_requests = 0usize;
        for (index, target) in self.targets.iter().enumerate() {
            target.validate()?;
            if index > 0 && !first.source.same_source_graph(&target.source) {
                return Err(Error::SourceGraphMismatch);
            }
            packages = packages
                .checked_add(target.source.packages().len())
                .ok_or(Error::CountLimitExceeded)?;
            decisions = decisions
                .checked_add(target.decisions.decisions().len())
                .ok_or(Error::CountLimitExceeded)?;
            if index == 0 {
                per_target_requests = target.source.dependency_requests().len();
                for package in target.source.packages() {
                    let projection = target
                        .source
                        .package_dependency_projection(package.key())
                        .ok_or(Error::SourceCoverage)?;
                    per_target_requests = per_target_requests
                        .checked_add(projection.authored_request_count())
                        .ok_or(Error::CountLimitExceeded)?;
                }
            }
            requests = requests
                .checked_add(per_target_requests)
                .ok_or(Error::CountLimitExceeded)?;
        }
        if packages > limits.maximum_packages
            || requests > limits.maximum_dependency_requests
            || decisions > limits.maximum_decisions
        {
            return Err(Error::CountLimitExceeded);
        }
        Ok(())
    }
}

pub(crate) mod hex;
#[path = "publication/publication.rs"]
pub(crate) mod publication;
