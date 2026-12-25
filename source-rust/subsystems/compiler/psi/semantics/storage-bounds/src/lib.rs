// Static composition laws for activation storage bounds, shared by checker
// proofs and live ledger admission.
//
// Each claim lives on an `ActivationClaimBranch` path from the trunk (`[]`).
// Prefix paths cover their descendants, while incomparable paths are mutually
// exclusive. `aligned_claim_bound` rounds each claim up to a nonzero
// power-of-two alignment with checked arithmetic, and `compose_claim_bounds`
// computes the exact worst-case root-to-leaf stack demand across all branches:
// all-trunk and single-branch inputs stay allocation-free, while multi-branch
// inputs sort lexicographically and sweep once with an ancestor stack in
// O(N log N) time.
//
// Scope boundary: pure arithmetic and tree-composition laws only. This crate
// holds no mutable ledger, source program, provider grant, or host execution
// state.

#![forbid(unsafe_code)]
use access_vocabulary::extent_contracts::ExtentDiagnostic;
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ActivationClaimBranch(Vec<u32>);

impl ActivationClaimBranch {
    pub fn trunk() -> Self {
        Self(Vec::new())
    }

    pub fn extend(&self, branch: u32) -> Self {
        let mut path = Vec::with_capacity(self.0.len() + 1);
        path.extend_from_slice(&self.0);
        path.push(branch);
        Self(path)
    }

    pub fn covers(&self, other: &Self) -> bool {
        other.0.starts_with(&self.0)
    }

    pub fn mutually_exclusive(&self, other: &Self) -> bool {
        !self.covers(other) && !other.covers(self)
    }
}

#[derive(Debug, Clone, Copy)]
pub struct ClaimBoundRow<'a> {
    pub bound: Option<u64>, // `None` marks an unbounded claim, which composition refuses.
    pub alignment: u64,     // Must be a nonzero power of two; validated by `aligned_claim_bound`.
    pub branch: &'a ActivationClaimBranch,
}

pub fn aligned_claim_bound(value: u64, alignment: u64) -> Result<u64, ExtentDiagnostic> {
    if alignment == 0 || !alignment.is_power_of_two() {
        return Err(ExtentDiagnostic(
            "activation claim alignment must be a nonzero power of two".into(),
        ));
    }
    value
        .checked_add(alignment - 1)
        .map(|sum| sum & !(alignment - 1))
        .ok_or_else(|| ExtentDiagnostic("aligned activation claim bound overflows".into()))
}

pub fn compose_claim_bounds<'a>(
    rows: impl IntoIterator<Item = ClaimBoundRow<'a>>,
) -> Result<u64, ExtentDiagnostic> {
    let iter = rows.into_iter();
    let lower_hint = iter.size_hint().0;
    let mut trunk_sum = 0u64;
    let mut trunk_overflow = false;
    let mut first_non_trunk: Option<(&'a [u32], u64)> = None;
    let mut entries: Vec<(&'a [u32], u64)> = Vec::new();
    for row in iter {
        let Some(bound) = row.bound else {
            return Err(ExtentDiagnostic(
                "an unbounded activation claim leaves the activation's stack demand open".into(),
            ));
        };
        let aligned = aligned_claim_bound(bound, row.alignment)?;
        let branch = row.branch.0.as_slice();
        if branch.is_empty() {
            // Defer reporting trunk overflow until after scanning all rows so
            // any later unbounded claim still takes diagnostic precedence.
            match trunk_sum.checked_add(aligned) {
                Some(sum) => trunk_sum = sum,
                None => trunk_overflow = true,
            }
        } else if entries.is_empty() {
            match first_non_trunk {
                None => first_non_trunk = Some((branch, aligned)),
                Some((prev_branch, prev_sum)) => {
                    if prev_branch == branch
                        && let Some(sum) = prev_sum.checked_add(aligned)
                    {
                        first_non_trunk = Some((prev_branch, sum));
                    } else {
                        entries.reserve(lower_hint.max(2));
                        entries.push((prev_branch, prev_sum));
                        entries.push((branch, aligned));
                    }
                }
            }
        } else {
            entries.push((branch, aligned));
        }
    }
    if trunk_overflow {
        return Err(ExtentDiagnostic(
            "activation claim bound composition overflows".into(),
        ));
    }
    if entries.is_empty() {
        return if let Some((_, branch_sum)) = first_non_trunk {
            trunk_sum.checked_add(branch_sum).ok_or_else(|| {
                ExtentDiagnostic("activation claim bound composition overflows".into())
            })
        } else {
            Ok(trunk_sum)
        };
    }
    // Lexicographical order groups every prefix immediately before all branches it covers,
    // so a single ancestor stack computes the exact worst-case root-to-leaf sum in O(N log N).
    if entries.len() > 1 && !entries.is_sorted_by(|left, right| left.0 <= right.0) {
        entries.sort_unstable_by(|left, right| left.0.cmp(right.0));
    }
    let mut stack: Vec<(&'a [u32], u64)> = Vec::new();
    let mut worst = trunk_sum;
    for (branch, contribution) in entries {
        while let Some((top_branch, _)) = stack.last() {
            if branch.starts_with(top_branch) {
                break;
            }
            stack.pop();
        }
        if let Some((top_branch, top_sum)) = stack.last_mut()
            && *top_branch == branch
        {
            *top_sum = top_sum.checked_add(contribution).ok_or_else(|| {
                ExtentDiagnostic("activation claim bound composition overflows".into())
            })?;
            worst = worst.max(*top_sum);
        } else {
            let base = stack.last().map_or(trunk_sum, |(_, sum)| *sum);
            let total = base.checked_add(contribution).ok_or_else(|| {
                ExtentDiagnostic("activation claim bound composition overflows".into())
            })?;
            worst = worst.max(total);
            stack.push((branch, total));
        }
    }
    Ok(worst)
}

pub fn validate_committed_within_bound(bound: u64, committed: u64) -> Result<(), ExtentDiagnostic> {
    if committed > bound {
        return Err(ExtentDiagnostic(
            format!("committed extent {committed} exceeds the claim's authored bound {bound}")
                .into(),
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn aligned_claim_bound_validates_power_of_two_and_overflow() {
        assert!(aligned_claim_bound(8, 0).is_err());
        assert!(aligned_claim_bound(8, 3).is_err());
        assert_eq!(aligned_claim_bound(0, 8), Ok(0));
        assert_eq!(aligned_claim_bound(1, 8), Ok(8));
        assert_eq!(aligned_claim_bound(16, 8), Ok(16));
        assert!(aligned_claim_bound(u64::MAX, 2).is_err());
        assert_eq!(aligned_claim_bound(u64::MAX, 1), Ok(u64::MAX));
    }

    #[test]
    fn compose_claim_bounds_handles_trunk_siblings_duplicates_and_overflow() {
        let trunk = ActivationClaimBranch::trunk();
        let left = trunk.extend(1);
        let left_nested = left.extend(0);
        let right = trunk.extend(2);
        assert!(trunk.covers(&left));
        assert!(left.mutually_exclusive(&right));

        let rows = [
            ClaimBoundRow {
                bound: Some(5),
                alignment: 8,
                branch: &trunk,
            },
            ClaimBoundRow {
                bound: Some(10),
                alignment: 8,
                branch: &left,
            },
            ClaimBoundRow {
                bound: Some(12),
                alignment: 8,
                branch: &left,
            },
            ClaimBoundRow {
                bound: Some(1),
                alignment: 4,
                branch: &left_nested,
            },
            ClaimBoundRow {
                bound: Some(30),
                alignment: 16,
                branch: &right,
            },
        ];
        // Trunk = 8; Left = 8 + 16 + 16 + 4 = 44; Right = 8 + 32 = 40 -> worst = 44.
        assert_eq!(compose_claim_bounds(rows), Ok(44));

        // Unbounded row is refused.
        assert!(
            compose_claim_bounds([ClaimBoundRow {
                bound: None,
                alignment: 8,
                branch: &trunk,
            }])
            .is_err()
        );

        // Overflow on a covered path is refused even when another sibling is smaller.
        assert!(
            compose_claim_bounds([
                ClaimBoundRow {
                    bound: Some(u64::MAX),
                    alignment: 1,
                    branch: &left,
                },
                ClaimBoundRow {
                    bound: Some(1),
                    alignment: 1,
                    branch: &left_nested,
                },
                ClaimBoundRow {
                    bound: Some(10),
                    alignment: 1,
                    branch: &right,
                },
            ])
            .is_err()
        );

        // Empty, all-trunk, and single-branch fast paths preserve exact totals and overflow precedence.
        assert_eq!(compose_claim_bounds([]), Ok(0));
        assert_eq!(
            compose_claim_bounds([
                ClaimBoundRow {
                    bound: Some(5),
                    alignment: 8,
                    branch: &trunk,
                },
                ClaimBoundRow {
                    bound: Some(17),
                    alignment: 16,
                    branch: &trunk,
                },
            ]),
            Ok(40)
        );
        assert_eq!(
            compose_claim_bounds([
                ClaimBoundRow {
                    bound: Some(5),
                    alignment: 8,
                    branch: &trunk,
                },
                ClaimBoundRow {
                    bound: Some(10),
                    alignment: 8,
                    branch: &left,
                },
                ClaimBoundRow {
                    bound: Some(12),
                    alignment: 8,
                    branch: &left,
                },
            ]),
            Ok(40)
        );
        let unbounded_after_overflow = compose_claim_bounds([
            ClaimBoundRow {
                bound: Some(u64::MAX),
                alignment: 1,
                branch: &trunk,
            },
            ClaimBoundRow {
                bound: Some(1),
                alignment: 1,
                branch: &trunk,
            },
            ClaimBoundRow {
                bound: None,
                alignment: 8,
                branch: &trunk,
            },
        ])
        .unwrap_err();
        assert!(unbounded_after_overflow.0.contains("unbounded"));
    }

    #[test]
    fn validate_committed_within_bound_enforces_exact_limit() {
        assert_eq!(validate_committed_within_bound(64, 64), Ok(()));
        assert_eq!(validate_committed_within_bound(64, 0), Ok(()));
        assert!(validate_committed_within_bound(64, 65).is_err());
    }
}
