// Validates that a candidate review set covers its source closure's exact occurrence roster and projects each `PackagePolicyBaseline` into `PackageAcceptanceRow`s.

use super::{PackagePolicyChangeError as Error, limits::Budget};
use crate::declarations::PackageKey;
use crate::lock::PackagePolicyAcceptance;
use crate::lock::{PackageAcceptanceRow, PackageOccurrenceRoster};
use crate::resolution::graph::{CanonicalSourceClosureSubject, ExactTargetPackageSourceClosure};
use crate::resolution::source::PackageSourceCustody;
use crate::review::{CompilerIssuedPackageReview, CompilerIssuedPackageReviewSet};
use review_evidence::record::PackagePolicyBaseline;

pub(super) fn candidate<'a>(
    candidate: &'a CompilerIssuedPackageReviewSet,
    sources: &ExactTargetPackageSourceClosure<'_>,
    source: &CanonicalSourceClosureSubject,
    budget: &mut Budget,
) -> Result<
    (
        Vec<&'a CompilerIssuedPackageReview>,
        PackageOccurrenceRoster,
    ),
    Error,
> {
    let count = candidate.reviews().len();
    if count
        > budget
            .limits
            .maximum_packages
            .saturating_mul(crate::declarations::DependencyPurpose::ALL.len())
        || sources.source_closure().custodies().len() > budget.limits.maximum_packages
    {
        return Err(Error::LimitExceeded {
            resource: "candidate packages",
            maximum: budget.limits.maximum_packages,
        });
    }
    budget.slots::<&CompilerIssuedPackageReview>(count)?;
    let mut reviews = Vec::new();
    super::limits::reserve(&mut reviews, count)?;
    reviews.extend(candidate.reviews());
    if reviews.len() > 1
        && !reviews.is_sorted_by(|left, right| {
            (left.key(), left.checked_context().purpose())
                <= (right.key(), right.checked_context().purpose())
        })
    {
        reviews.sort_unstable_by(|left, right| {
            (left.key(), left.checked_context().purpose())
                .cmp(&(right.key(), right.checked_context().purpose()))
        });
    }
    let raw_custodies = sources.source_closure().custodies();
    let sorted_custodies_storage;
    let custodies_sorted = raw_custodies.len() <= 1
        || raw_custodies.is_sorted_by(|left, right| left.key() <= right.key());
    let sorted_custodies: Option<&[&PackageSourceCustody]> = if custodies_sorted {
        None
    } else {
        budget.slots::<&PackageSourceCustody>(raw_custodies.len())?;
        let mut sorted = Vec::new();
        super::limits::reserve(&mut sorted, raw_custodies.len())?;
        sorted.extend(raw_custodies);
        sorted.sort_unstable_by(|left, right| left.key().cmp(right.key()));
        sorted_custodies_storage = sorted;
        Some(&sorted_custodies_storage)
    };
    if let Some(pair) = reviews.windows(2).find(|pair| {
        pair[0].key() == pair[1].key()
            && pair[0].checked_context().purpose() == pair[1].checked_context().purpose()
    }) {
        return Err(invalid(
            pair[0].key(),
            "duplicate checked occurrence review",
        ));
    }
    let roster = PackageOccurrenceRoster::derive(source)?;
    if count != roster.occurrence_count() {
        return Err(Error::CandidateReview {
            package: None,
            reason: "checked review occurrences do not cover the source graph",
        });
    }
    let execution_profile = reviews
        .first()
        .and_then(|review| review.checked_context().build_execution_profile());
    let coverages = roster.coverages();
    let mut coverage_index = 0usize;
    // Reviews are sorted by `(key, purpose)`, so caching the last computed
    // `PackageKeyIdentity` avoids rehashing the same key across its Product and Build rows.
    let mut last_identity_key: Option<&PackageKey> = None;
    let mut last_identity = None;
    for review in &reviews {
        budget.context(review.selected_build_machine_identity().len())?;
        let key_identity = if last_identity_key == Some(review.key()) {
            last_identity.expect("matching key implies computed identity")
        } else {
            let computed = review.key().identity();
            last_identity_key = Some(review.key());
            last_identity = Some(computed);
            computed
        };
        if review.policy().package() != key_identity {
            return Err(Error::CandidateReview {
                package: Some(Box::new(review.key().clone())),
                reason: "normalized policy owner differs",
            });
        }
        let context = review.checked_context();
        while coverage_index < coverages.len() && coverages[coverage_index].package() < review.key()
        {
            coverage_index += 1;
        }
        let in_roster = coverages.get(coverage_index).is_some_and(|coverage| {
            coverage.package() == review.key() && coverage.purposes().contains(&context.purpose())
        });
        if !in_roster {
            return Err(invalid(
                review.key(),
                "checked review purpose differs from its source occurrence",
            ));
        }
        let expected_target = if context.purpose().is_product() {
            Some(sources.target_profile())
        } else {
            execution_profile
        };
        if Some(context.target()) != expected_target || review.policy().target() != context.target()
        {
            return Err(Error::TargetMismatch);
        }
        if context.build_execution_profile() != execution_profile {
            return Err(invalid(
                review.key(),
                "checked reviews use different build execution profiles",
            ));
        }
    }
    let mut review_index = 0usize;
    let mut first_unexpected: Option<&PackageKey> = None;
    let custody_count = raw_custodies.len();
    for custody_index in 0..custody_count {
        let custody = match sorted_custodies {
            Some(sorted) => sorted[custody_index],
            None => &raw_custodies[custody_index],
        };
        while review_index < reviews.len() && reviews[review_index].key() < custody.key() {
            first_unexpected.get_or_insert_with(|| reviews[review_index].key());
            review_index += 1;
        }
        let start = review_index;
        while review_index < reviews.len() && reviews[review_index].key() == custody.key() {
            if reviews[review_index].resolution() != custody.resolution() {
                return Err(invalid(
                    custody.key(),
                    "immutable source resolution differs",
                ));
            }
            review_index += 1;
        }
        if review_index == start {
            return Err(invalid(custody.key(), "missing review"));
        }
    }
    if let Some(unexpected) = first_unexpected {
        return Err(invalid(unexpected, "unexpected review"));
    }
    if let Some(unexpected) = reviews.get(review_index) {
        return Err(invalid(unexpected.key(), "unexpected review"));
    }
    Ok((reviews, roster))
}

pub(super) fn rows(
    package: &PackageKey,
    policy: &PackagePolicyBaseline,
    budget: &mut Budget,
) -> Result<Vec<PackageAcceptanceRow>, Error> {
    let (acceptance, usage) = PackagePolicyAcceptance::project(policy, budget.row_limits())
        .map_err(|error| Error::Projection {
            package: Box::new(package.clone()),
            error,
        })?;
    budget.projected(usage)?;
    Ok(acceptance.into_rows())
}

fn invalid(package: &PackageKey, reason: &'static str) -> Error {
    Error::CandidateReview {
        package: Some(Box::new(package.clone())),
        reason,
    }
}
