// We assemble per-package policy change records (`PackagePolicyPackageChange`)
// across the sorted union of baseline and candidate packages, joining each side
// to its source-graph occurrence roster and comparing each purpose (`Product`
// and `Build`) independently so adding a build role neither reuses nor
// invalidates product consent.

use super::{
    PackagePolicyChangeError, PackagePolicyChangeFingerprint, PackagePolicyPackageChange,
    fingerprints, limits::Budget, merge, paths, projection,
};
use crate::declarations::DependencyPurpose;
use crate::lock::{PackageLockTarget, PackageOccurrenceRoster};
use crate::resolution::graph::CanonicalSourceClosureSubject;
use crate::review::CompilerIssuedPackageReview;
use semantic_vocabulary::PackageKeyIdentity;

pub(super) fn packages(
    accepted: Option<&PackageLockTarget>,
    source: &CanonicalSourceClosureSubject,
    new_roster: &PackageOccurrenceRoster,
    reviews: &[&CompilerIssuedPackageReview],
    budget: &mut Budget,
    context: &mut wire::crypto::blake3::Hasher,
) -> Result<(Vec<PackagePolicyPackageChange>, Vec<PackageKeyIdentity>), PackagePolicyChangeError> {
    let same_source_subject =
        accepted.is_some_and(|old| old.source().fingerprint() == source.fingerprint());
    let old_paths = if same_source_subject {
        None
    } else {
        accepted
            .map(|old| paths::Paths::new(old.source(), budget))
            .transpose()?
    };
    let new_paths = paths::Paths::new(source, budget)?;
    let derived_old_roster = if same_source_subject {
        None
    } else {
        accepted
            .map(|old| PackageOccurrenceRoster::derive(old.source()))
            .transpose()?
    };
    let old_roster = if same_source_subject {
        Some(new_roster)
    } else {
        derived_old_roster.as_ref()
    };
    let old_sources = accepted.map_or(&[][..], |old| old.source().packages());
    let new_sources = source.packages();
    let count = if same_source_subject {
        new_sources.len()
    } else {
        let mut shared_count = 0usize;
        let (mut old_scan, mut new_scan) = (0usize, 0usize);
        while old_scan < old_sources.len() && new_scan < new_sources.len() {
            match old_sources[old_scan].key().cmp(new_sources[new_scan].key()) {
                std::cmp::Ordering::Less => old_scan += 1,
                std::cmp::Ordering::Greater => new_scan += 1,
                std::cmp::Ordering::Equal => {
                    shared_count += 1;
                    old_scan += 1;
                    new_scan += 1;
                }
            }
        }
        old_sources
            .len()
            .checked_add(new_sources.len())
            .and_then(|count| count.checked_sub(shared_count))
            .ok_or(PackagePolicyChangeError::AllocationFailed)?
    };
    budget.package_slots(count)?;
    let mut packages = Vec::new();
    super::limits::reserve(&mut packages, count)?;
    let mut package_identities = Vec::new();
    super::limits::reserve(&mut package_identities, count)?;
    let old_coverages = old_roster.map(PackageOccurrenceRoster::coverages);
    let new_coverages = new_roster.coverages();
    let (mut old_index, mut new_index) = (0, 0);
    let (mut old_occurrence_index, mut new_occurrence_index) = (0, 0);
    while old_index < old_sources.len() || new_index < new_sources.len() {
        let old = old_sources.get(old_index);
        let new = new_sources.get(new_index);
        let ordering = if same_source_subject {
            std::cmp::Ordering::Equal
        } else {
            match (old, new) {
                (Some(old), Some(new)) => old.key().cmp(new.key()),
                (Some(_), None) => std::cmp::Ordering::Less,
                (None, Some(_)) => std::cmp::Ordering::Greater,
                (None, None) => break,
            }
        };
        let old = if ordering.is_gt() { None } else { old };
        let new = if ordering.is_lt() { None } else { new };
        let key = old.or(new).expect("package union has one side").key();
        let key_identity = if new.is_some() {
            new_paths.identity_at(new_index)
        } else {
            old_paths
                .as_ref()
                .expect("old package has paths")
                .identity_at(old_index)
        };
        let old_count = old.map_or(0, |_| {
            let roster = old_roster.expect("old package implies baseline roster");
            old_coverages
                .and_then(|coverages| coverages.get(old_index))
                .filter(|coverage| coverage.package() == key)
                .map(|coverage| coverage.purposes())
                .or_else(|| roster.purposes(key))
                .map_or(0, <[_]>::len)
        });
        let new_count = new.map_or(0, |_| {
            new_coverages
                .get(new_index)
                .filter(|coverage| coverage.package() == key)
                .map(|coverage| coverage.purposes())
                .or_else(|| new_roster.purposes(key))
                .map_or(0, <[_]>::len)
        });
        let baselines = accepted.map_or(&[][..], |accepted| {
            &accepted.occurrences()[old_occurrence_index..old_occurrence_index + old_count]
        });
        let candidate_reviews = &reviews[new_occurrence_index..new_occurrence_index + new_count];
        old_occurrence_index += old_count;
        new_occurrence_index += new_count;
        budget.slots::<crate::lock::PackageCheckedContext>(old_count + new_count)?;
        let mut baseline_occurrence_contexts = Vec::new();
        super::limits::reserve(&mut baseline_occurrence_contexts, old_count)?;
        baseline_occurrence_contexts.extend(baselines.iter().map(|value| value.context()));
        let mut candidate_occurrence_contexts = Vec::new();
        super::limits::reserve(&mut candidate_occurrence_contexts, new_count)?;
        candidate_occurrence_contexts.extend(
            candidate_reviews
                .iter()
                .map(|value| value.checked_context()),
        );
        let occurrence_contexts_changed =
            baseline_occurrence_contexts != candidate_occurrence_contexts;
        let mut rows = Vec::new();
        let mut audit_present = false;
        for purpose in DependencyPurpose::ALL {
            let baseline = baselines
                .iter()
                .find(|value| value.context().purpose() == purpose);
            let review = candidate_reviews
                .iter()
                .copied()
                .find(|value| value.checked_context().purpose() == purpose);
            if baseline.is_none() && review.is_none() {
                continue;
            }
            let retained = baseline.map_or(&[][..], |value| value.acceptance().rows());
            budget.slots::<crate::lock::PackageAcceptanceRow>(retained.len())?;
            for row in retained {
                budget.context(row.canonical_text().len())?;
            }
            let new_rows = review
                .map(|value| projection::rows(key, value.policy(), budget))
                .transpose()?
                .unwrap_or_default();
            let baseline_context = baseline.map(|value| value.context());
            let candidate_context = review.map(CompilerIssuedPackageReview::checked_context);
            fingerprints::package_context(
                context,
                key,
                key_identity,
                baseline_context,
                retained,
                review,
                &new_rows,
            );
            audit_present |= new_rows
                .iter()
                .any(crate::lock::PackageAcceptanceRow::audit_recommended_when_present)
                || review.is_some_and(|review| {
                    !review.policy().slack_uses().is_empty()
                        || !review.policy().representation().demands().is_empty()
                });
            merge::append_rows(
                retained,
                new_rows,
                old.is_some(),
                baseline_context,
                candidate_context,
                budget,
                &mut rows,
            )?;
        }
        let (baseline_path, candidate_path, source_changed, source_association_changed) =
            if same_source_subject {
                let candidate_path = new_paths.path_at(new_index, key, budget)?;
                paths::Paths::charge_cloned_path(&candidate_path, budget)?;
                let baseline_path = candidate_path.clone();
                (Some(baseline_path), Some(candidate_path), false, false)
            } else {
                let baseline_path = old
                    .map(|_| {
                        old_paths
                            .as_ref()
                            .expect("old package has paths")
                            .path_at(old_index, key, budget)
                    })
                    .transpose()?;
                let candidate_path = new
                    .map(|_| new_paths.path_at(new_index, key, budget))
                    .transpose()?;
                let source_changed =
                    old.map(|value| value.resolution()) != new.map(|value| value.resolution());
                let source_association_changed = baseline_path != candidate_path
                    || accepted.is_some_and(|old| {
                        old.source().package_navigation(key) != source.package_navigation(key)
                            || old.source().package_dependency_projection(key)
                                != source.package_dependency_projection(key)
                    });
                (
                    baseline_path,
                    candidate_path,
                    source_changed,
                    source_association_changed,
                )
            };
        budget.key(key)?;
        let audit_recommended = audit_present
            || rows.iter().any(|row| row.audit_recommended)
            || (accepted.is_some()
                && (source_changed || source_association_changed || occurrence_contexts_changed));
        packages.push(PackagePolicyPackageChange {
            key: key.clone(),
            baseline_resolution: old.map(|value| value.resolution().clone()),
            candidate_resolution: new.map(|value| value.resolution().clone()),
            baseline_path,
            candidate_path,
            restricted_build_requests: candidate_reviews
                .iter()
                .flat_map(|review| review.restricted_build_requests().iter().cloned())
                .collect(),
            baseline_occurrence_contexts,
            candidate_occurrence_contexts,
            source_changed,
            source_association_changed,
            audit_recommended,
            rows,
            fingerprint: PackagePolicyChangeFingerprint([0; 32]),
        });
        package_identities.push(key_identity);
        if old.is_some() {
            old_index += 1;
        }
        if new.is_some() {
            new_index += 1;
        }
    }
    Ok((packages, package_identities))
}
