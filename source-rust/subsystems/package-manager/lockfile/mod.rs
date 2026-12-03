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
        if self
            .source
            .catalog_dependencies()
            .iter()
            .any(|input| input.observer.member().is_none())
        {
            return Err(Error::WorkspaceRootInput);
        }
        if self
            .source
            .catalog_dependencies()
            .iter()
            .any(|dependency| dependency.preparation.is_some())
        {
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
                if occurrence
                    .compilation()
                    .semantic_bindings()
                    .iter()
                    .any(|binding| {
                        !self
                            .source
                            .packages()
                            .iter()
                            .any(|package| package.key().identity() == binding.package())
                    })
                {
                    return Err(Error::SourceCoverage);
                }
                if context.build_execution_profile() != self.execution_profile() {
                    return Err(Error::ExecutionProfileMismatch);
                }
                if *purpose == DependencyPurpose::Product && context.target() != self.target() {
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
        if self.targets.windows(2).any(|pair| {
            pair[0].target().identity().as_str() >= pair[1].target().identity().as_str()
        }) {
            return Err(Error::TargetOrder);
        }
        let mut packages = 0usize;
        let mut requests = 0usize;
        let mut decisions = 0usize;
        for target in &self.targets {
            target.validate()?;
            if !first.source.same_source_graph(&target.source) {
                return Err(Error::SourceGraphMismatch);
            }
            packages = packages
                .checked_add(target.source.packages().len())
                .ok_or(Error::CountLimitExceeded)?;
            decisions = decisions
                .checked_add(target.decisions.decisions().len())
                .ok_or(Error::CountLimitExceeded)?;
            requests = requests
                .checked_add(target.source.dependency_requests().len())
                .ok_or(Error::CountLimitExceeded)?;
            for package in target.source.packages() {
                let projection = target
                    .source
                    .package_dependency_projection(package.key())
                    .ok_or(Error::SourceCoverage)?;
                requests = requests
                    .checked_add(projection.authored_request_count())
                    .ok_or(Error::CountLimitExceeded)?;
            }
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
