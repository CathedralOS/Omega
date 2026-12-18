// Detects canonical source-identity replacements (`PackagePolicySourceReplacement`) at the root or at shared `(requester, purpose, alias)` bindings.

use super::{PackagePolicyChangeError as Error, PackagePolicyChangeFingerprint, limits::Budget};
use crate::declarations::dependencies::DependencyPurpose;
use crate::declarations::{AliasName, PackageKey};
use crate::resolution::graph::{CanonicalDependencySourceSelection, CanonicalSourceClosureSubject};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum PackagePolicyReplacementSite {
    Root,
    Dependency {
        requester: PackageKey,
        purpose: DependencyPurpose,
        alias: AliasName,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PackagePolicySourceReplacement {
    site: PackagePolicyReplacementSite,
    baseline: PackageKey,
    candidate: PackageKey,
    fingerprint: PackagePolicyChangeFingerprint,
}

impl PackagePolicySourceReplacement {
    pub const fn site(&self) -> &PackagePolicyReplacementSite {
        &self.site
    }

    pub const fn baseline(&self) -> &PackageKey {
        &self.baseline
    }

    pub const fn candidate(&self) -> &PackageKey {
        &self.candidate
    }

    pub const fn fingerprint(&self) -> PackagePolicyChangeFingerprint {
        self.fingerprint
    }
}

pub(super) fn compare(
    baseline: Option<&CanonicalSourceClosureSubject>,
    candidate: &CanonicalSourceClosureSubject,
    comparison: PackagePolicyChangeFingerprint,
    budget: &mut Budget,
) -> Result<Vec<PackagePolicySourceReplacement>, Error> {
    let Some(baseline) = baseline else {
        return Ok(Vec::new());
    };
    if baseline.fingerprint() == candidate.fingerprint() {
        return Ok(Vec::new());
    }
    let old_root = baseline.root().selected().key();
    let new_root = candidate.root().selected().key();
    let has_shared_edge_candidates =
        !baseline.dependency_requests().is_empty() && !candidate.dependency_requests().is_empty();
    if old_root == new_root && !has_shared_edge_candidates {
        return Ok(Vec::new());
    }
    let (old, new) = if has_shared_edge_candidates {
        (
            ordered_bindings(baseline, budget)?,
            ordered_bindings(candidate, budget)?,
        )
    } else {
        (
            OrderedBindings::Borrowed(&[]),
            OrderedBindings::Borrowed(&[]),
        )
    };
    let mut count = usize::from(old_root != new_root);
    if has_shared_edge_candidates {
        visit_replacements(&old, &new, |_, _| {
            count = count.checked_add(1).ok_or(Error::AllocationFailed)?;
            Ok(())
        })?;
    }
    if count == 0 {
        return Ok(Vec::new());
    }
    budget.source_replacements(count)?;
    budget.slots::<PackagePolicySourceReplacement>(count)?;
    let mut replacements = Vec::new();
    super::limits::reserve(&mut replacements, count)?;
    if old_root != new_root {
        push(
            &mut replacements,
            PackagePolicyReplacementSite::Root,
            old_root,
            new_root,
            comparison,
            budget,
        )?;
    }

    if has_shared_edge_candidates {
        visit_replacements(&old, &new, |previous, current| {
            budget.key(previous.requester())?;
            budget.context(previous.alias().as_str().len())?;
            push(
                &mut replacements,
                PackagePolicyReplacementSite::Dependency {
                    requester: previous.requester().clone(),
                    purpose: previous.purpose(),
                    alias: previous.alias().clone(),
                },
                previous.selected().key(),
                current.selected().key(),
                comparison,
                budget,
            )
        })?;
    }
    Ok(replacements)
}

enum OrderedBindings<'source> {
    Borrowed(&'source [CanonicalDependencySourceSelection]), // Fast path when `dependency_requests()` is already sorted by `(requester, purpose, alias)`.
    Sorted {
        selections: &'source [CanonicalDependencySourceSelection],
        indices: Vec<u32>, // Permutation of `0..selections.len()` sorted by `(requester, purpose, alias)`.
    },
}

impl<'source> OrderedBindings<'source> {
    #[inline]
    fn len(&self) -> usize {
        match self {
            Self::Borrowed(slice) => slice.len(),
            Self::Sorted { indices, .. } => indices.len(),
        }
    }

    #[inline]
    fn get_unchecked_bounds(&self, index: usize) -> &'source CanonicalDependencySourceSelection {
        match self {
            Self::Borrowed(slice) => &slice[index],
            Self::Sorted {
                selections,
                indices,
            } => &selections[indices[index] as usize],
        }
    }
}

fn visit_replacements(
    old: &OrderedBindings<'_>,
    new: &OrderedBindings<'_>,
    mut visit: impl FnMut(
        &CanonicalDependencySourceSelection,
        &CanonicalDependencySourceSelection,
    ) -> Result<(), Error>,
) -> Result<(), Error> {
    let (mut old_index, mut new_index) = (0, 0);
    let (old_len, new_len) = (old.len(), new.len());
    while old_index < old_len && new_index < new_len {
        let previous = old.get_unchecked_bounds(old_index);
        let current = new.get_unchecked_bounds(new_index);
        match binding(previous).cmp(&binding(current)) {
            std::cmp::Ordering::Less => old_index += 1,
            std::cmp::Ordering::Greater => new_index += 1,
            std::cmp::Ordering::Equal => {
                if previous.selected().key() != current.selected().key() {
                    visit(previous, current)?;
                }
                old_index += 1;
                new_index += 1;
            }
        }
    }
    Ok(())
}

#[inline]
fn binding(
    selection: &CanonicalDependencySourceSelection,
) -> (&PackageKey, DependencyPurpose, &str) {
    (
        selection.requester(),
        selection.purpose(),
        selection.alias().as_str(),
    )
}

fn ordered_bindings<'source>(
    source: &'source CanonicalSourceClosureSubject,
    budget: &mut Budget,
) -> Result<OrderedBindings<'source>, Error> {
    let selections = source.dependency_requests();
    if selections.len() <= 1
        || selections.is_sorted_by(|left, right| binding(left) <= binding(right))
    {
        return Ok(OrderedBindings::Borrowed(selections));
    }
    let count = u32::try_from(selections.len()).map_err(|_| Error::AllocationFailed)?;
    budget.slots::<u32>(selections.len())?;
    let mut indices = Vec::new();
    super::limits::reserve(&mut indices, selections.len())?;
    indices.extend(0..count);
    indices.sort_unstable_by(|&left, &right| {
        binding(&selections[left as usize]).cmp(&binding(&selections[right as usize]))
    });
    Ok(OrderedBindings::Sorted {
        selections,
        indices,
    })
}

fn push(
    replacements: &mut Vec<PackagePolicySourceReplacement>,
    site: PackagePolicyReplacementSite,
    baseline: &PackageKey,
    candidate: &PackageKey,
    comparison: PackagePolicyChangeFingerprint,
    budget: &mut Budget,
) -> Result<(), Error> {
    budget.key(baseline)?;
    budget.key(candidate)?;
    let fingerprint =
        super::fingerprints::source_replacement(comparison, &site, baseline, candidate);
    replacements.push(PackagePolicySourceReplacement {
        site,
        baseline: baseline.clone(),
        candidate: candidate.clone(),
        fingerprint,
    });
    Ok(())
}
