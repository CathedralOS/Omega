// Merges sorted baseline and candidate acceptance rows into `PackagePolicyRowChange` deltas, preserving both sides whenever the occurrence context changed.

use super::{
    PackagePolicyChangeError as Error, PackagePolicyChangeFingerprint, PackagePolicyChangeKind,
    PackagePolicyRowChange,
    limits::{Budget, row_bytes},
};
use crate::lock::{PackageAcceptanceRow, PackageCheckedContext};
use std::cmp::Ordering;

pub(super) fn append_rows(
    baseline: &[PackageAcceptanceRow],
    candidate: Vec<PackageAcceptanceRow>,
    existing_package: bool,
    baseline_context: Option<PackageCheckedContext>,
    candidate_context: Option<PackageCheckedContext>,
    budget: &mut Budget,
    result: &mut Vec<PackagePolicyRowChange>,
) -> Result<(), Error> {
    let occurrence_changed = baseline_context != candidate_context;
    if !occurrence_changed && baseline == candidate.as_slice() {
        return Ok(());
    }
    // Count changed rows and their exact byte cost before reserving so budget
    // failures abort prior to any allocation.
    let mut count = 0usize;
    let mut bytes = 0usize;
    walk(baseline, &candidate, |old, new| {
        if old == new && !occurrence_changed {
            return Ok(());
        }
        count = count.checked_add(1).ok_or(Error::AllocationFailed)?;
        if let Some(row) = old {
            bytes = bytes
                .checked_add(row_bytes(row)?)
                .ok_or(Error::AllocationFailed)?;
        }
        if let Some(row) = new {
            bytes = bytes
                .checked_add(row_bytes(row)?)
                .ok_or(Error::AllocationFailed)?;
        }
        Ok(())
    })?;
    if count == 0 {
        return Ok(());
    }
    budget.changed(count, bytes)?;
    super::limits::reserve(&mut *result, count)?;
    let mut old = baseline.iter().peekable();
    let mut new = candidate.into_iter().peekable();
    while let (Some(&left), Some(right)) = (old.peek(), new.peek()) {
        let (previous, current) = match compare_rows(left, right) {
            Ordering::Less => (old.next(), None),
            Ordering::Greater => (None, new.next()),
            Ordering::Equal => (old.next(), new.next()),
        };
        if previous == current.as_ref() && !occurrence_changed {
            continue;
        }
        push_row_change(
            previous,
            current,
            existing_package,
            baseline_context,
            candidate_context,
            result,
        );
    }
    for previous in old {
        push_row_change(
            Some(previous),
            None,
            existing_package,
            baseline_context,
            candidate_context,
            result,
        );
    }
    for current in new {
        push_row_change(
            None,
            Some(current),
            existing_package,
            baseline_context,
            candidate_context,
            result,
        );
    }
    Ok(())
}

#[inline]
fn push_row_change(
    previous: Option<&PackageAcceptanceRow>,
    current: Option<PackageAcceptanceRow>,
    existing_package: bool,
    baseline_context: Option<PackageCheckedContext>,
    candidate_context: Option<PackageCheckedContext>,
    result: &mut Vec<PackagePolicyRowChange>,
) {
    let change = match (previous, &current) {
        (None, Some(_)) => PackagePolicyChangeKind::Added,
        (Some(_), None) => PackagePolicyChangeKind::Removed,
        (Some(_), Some(_)) => PackagePolicyChangeKind::Changed,
        (None, None) => unreachable!("row union contains one side"),
    };
    let requires_decision = if existing_package {
        previous.is_some_and(PackageAcceptanceRow::update_requires_decision)
            || current
                .as_ref()
                .is_some_and(PackageAcceptanceRow::update_requires_decision)
    } else {
        current
            .as_ref()
            .is_some_and(PackageAcceptanceRow::initial_requires_decision)
    };
    let audit_recommended = previous.is_some_and(PackageAcceptanceRow::audit_recommended_on_change)
        || current
            .as_ref()
            .is_some_and(PackageAcceptanceRow::audit_recommended_on_change);
    result.push(PackagePolicyRowChange {
        baseline_context: previous.and(baseline_context),
        candidate_context: current.as_ref().and(candidate_context),
        baseline: previous.cloned(),
        candidate: current,
        change,
        requires_decision,
        audit_recommended,
        fingerprint: PackagePolicyChangeFingerprint([0; 32]),
    });
}

#[inline]
fn compare_rows(old: &PackageAcceptanceRow, new: &PackageAcceptanceRow) -> Ordering {
    (old.kind(), old.key_bytes()).cmp(&(new.kind(), new.key_bytes()))
}

fn walk(
    old: &[PackageAcceptanceRow],
    new: &[PackageAcceptanceRow],
    mut visit: impl FnMut(
        Option<&PackageAcceptanceRow>,
        Option<&PackageAcceptanceRow>,
    ) -> Result<(), Error>,
) -> Result<(), Error> {
    let (mut left, mut right) = (0, 0);
    while left < old.len() && right < new.len() {
        match compare_rows(&old[left], &new[right]) {
            Ordering::Less => {
                visit(Some(&old[left]), None)?;
                left += 1;
            }
            Ordering::Greater => {
                visit(None, Some(&new[right]))?;
                right += 1;
            }
            Ordering::Equal => {
                visit(Some(&old[left]), Some(&new[right]))?;
                left += 1;
                right += 1;
            }
        }
    }
    for row in &old[left..] {
        visit(Some(row), None)?;
    }
    for row in &new[right..] {
        visit(None, Some(row))?;
    }
    Ok(())
}
