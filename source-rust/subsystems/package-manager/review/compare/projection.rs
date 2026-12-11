// We validate that a `CompilerIssuedPackageReviewSet` covers the exact
// occurrence roster of its `CanonicalSourceClosureSubject` with matching
// immutable source resolutions, targets, and build execution profiles, and
// project each review's `PackagePolicyBaseline` into `PackageAcceptanceRow`s.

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
    budget.slots::<&PackageSourceCustody>(sources.source_closure().custodies().len())?;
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
    let mut custodies = Vec::new();
    super::limits::reserve(&mut custodies, sources.source_closure().custodies().len())?;
    custodies.extend(sources.source_closure().custodies());
    if custodies.len() > 1 && !custodies.is_sorted_by(|left, right| left.key() <= right.key()) {
        custodies.sort_unstable_by(|left, right| left.key().cmp(right.key()));
    }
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
    for review in &reviews {
        budget.context(review.selected_build_machine_identity().len())?;
        if review.policy().package() != review.key().identity() {
            return Err(Error::CandidateReview {
                package: Some(Box::new(review.key().clone())),
                reason: "normalized policy owner differs",
            });
        }
        let context = review.checked_context();
        if !roster.is_occurrence(review.key(), context.purpose()) {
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
    for custody in &custodies {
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
