// We own `PackageLock`, the persistent project consent record (`omega.lock`)
// and its accepted compilation inputs. Each `PackageLockTarget` section retains
// one immutable source closure, compact occurrence acceptance rows,
// occurrence-scoped semantic and native bindings, compiler identity, and
// historical policy decisions. Validation enforces strict canonical target
// ordering, identical source graphs across every target section, exact
// occurrence coverage derived from the source closure, and aggregate resource
// ceilings across all sections.
//
// Submodules split the work into acceptance rows (`acceptance.rs`), accepted
// compilation inputs (`compilation.rs`), historical decisions (`decisions/`),
// closure-derived occurrence rosters (`occurrences.rs`), text framing
// (`text/`), structural validation (`validation.rs`), and journaled on-disk
// publication (`publication/`).

// Scope boundary: recovery validates structural integrity and cross-target
// agreement without acquiring sources or running the compiler. Ordinary
// compilation must still verify live source custody and compiler identity
// before admitting any retained inputs from a recovered lock.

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
            if !indexed.is_sorted_by_key(|&(key, _)| key) {
                indexed.sort_unstable_by_key(|&(key, _)| key);
            }
            for package in source.packages() {
                for purpose in DependencyPurpose::ALL {
                    if let Some(position) =
                        find_sorted_by_key(&indexed, &(package.key(), purpose), |&(key, _)| key)
                    {
                        let review = &review_list[indexed[position].1];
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
        let purpose_masks = occurrences::derive_purpose_masks(&self.source).map_err(|error| {
            if matches!(error, self::PackageOccurrenceRosterError::AllocationFailed) {
                Error::AllocationFailed
            } else {
                Error::OccurrenceCoverage
            }
        })?;
        let expected_occurrence_count: usize = purpose_masks
            .iter()
            .map(|mask| mask.count_ones() as usize)
            .sum();
        if self.occurrences.len() != expected_occurrence_count {
            return Err(Error::OccurrenceCoverage);
        }
        let expected_execution_profile = self.execution_profile();
        let target_profile = self.target();
        let packages = self.source.packages();
        let has_semantic_bindings = self
            .occurrences
            .iter()
            .any(|occurrence| !occurrence.compilation().semantic_bindings().is_empty());
        let single_package_identity = (packages.len() == 1).then(|| packages[0].key().identity());
        let (package_identities, sorted_identities) =
            if has_semantic_bindings && single_package_identity.is_none() {
                let mut identities = Vec::new();
                crate::reserve!(identities, packages.len(), Error);
                identities.extend(packages.iter().map(|package| package.key().identity()));
                let sorted = if identities.len() > 1 && !identities.is_sorted() {
                    let mut sorted = Vec::new();
                    crate::reserve!(sorted, identities.len(), Error);
                    sorted.extend_from_slice(&identities);
                    sorted.sort_unstable();
                    Some(sorted)
                } else {
                    None
                };
                (Some(identities), sorted)
            } else {
                (None, None)
            };
        let mut occurrences = self.occurrences.iter();
        for (package_index, (package, &mask)) in
            packages.iter().zip(purpose_masks.iter()).enumerate()
        {
            let package_identity = match (single_package_identity, package_identities.as_ref()) {
                (Some(only), _) => only,
                (None, Some(identities)) => identities[package_index],
                (None, None) => package.key().identity(),
            };
            for purpose in occurrences::purposes_for_mask(mask) {
                let occurrence = occurrences.next().ok_or(Error::OccurrenceCoverage)?;
                let context = occurrence.context();
                if occurrence.acceptance().package() != package_identity
                    || context.purpose() != *purpose
                {
                    return Err(Error::OccurrenceCoverage);
                }
                occurrence.validate()?;
                let semantic_bindings = occurrence.compilation().semantic_bindings();
                if !semantic_bindings.is_empty() {
                    if let Some(only) = single_package_identity {
                        if semantic_bindings
                            .iter()
                            .any(|binding| binding.package() != only)
                        {
                            return Err(Error::SourceCoverage);
                        }
                    } else {
                        let identities = sorted_identities
                            .as_deref()
                            .or(package_identities.as_deref())
                            .expect("sorted identities are populated when semantic bindings exist");
                        if semantic_bindings.iter().any(|binding| {
                            find_sorted_by_key(identities, &binding.package(), |&id| id).is_none()
                        }) {
                            return Err(Error::SourceCoverage);
                        }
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
    targets: Vec<PackageLockTarget>, // Nonempty, strictly ascending by target identity, sharing one source graph.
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
        let needle = profile.identity().as_str();
        let first = self.targets.first()?;
        match first.target().identity().as_str().cmp(needle) {
            std::cmp::Ordering::Equal => return Some(first),
            std::cmp::Ordering::Greater => return None,
            std::cmp::Ordering::Less => {}
        }
        let last_index = self.targets.len() - 1;
        if last_index == 0 {
            return None;
        }
        let last = &self.targets[last_index];
        match last.target().identity().as_str().cmp(needle) {
            std::cmp::Ordering::Equal => return Some(last),
            std::cmp::Ordering::Less => return None,
            std::cmp::Ordering::Greater => {}
        }
        if last_index <= 1 {
            return None;
        }
        self.targets[1..last_index]
            .binary_search_by(|target| target.target().identity().as_str().cmp(needle))
            .ok()
            .map(|offset| &self.targets[offset + 1])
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
        for (index, target) in self.targets.iter().enumerate() {
            target.validate()?;
            if index > 0 && !first.source.same_source_graph(&target.source) {
                return Err(Error::SourceGraphMismatch);
            }
        }
        self.validate_aggregate_limits(limits)
    }

    pub(super) fn validate_aggregate_limits(
        &self,
        limits: PackageLockRecoveryLimits,
    ) -> Result<(), Error> {
        let mut packages = 0usize;
        let mut requests = 0usize;
        let mut decisions = 0usize;
        let mut per_target_requests = 0usize;
        for (index, target) in self.targets.iter().enumerate() {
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

// Check endpoints first so 1-2 element slices and out-of-range keys return
// immediately without entering `binary_search_by`.
fn find_sorted_by_key<T, K: Ord>(
    entries: &[T],
    target: &K,
    key_of: impl Fn(&T) -> K,
) -> Option<usize> {
    let first = key_of(entries.first()?);
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = entries.len() - 1;
    if last_index == 0 {
        return None;
    }
    match key_of(&entries[last_index]).cmp(target) {
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return None;
    }
    entries[1..last_index]
        .binary_search_by(|entry| key_of(entry).cmp(target))
        .ok()
        .map(|offset| offset + 1)
}

pub(crate) mod hex;
#[path = "publication/publication.rs"]
pub(crate) mod publication;
