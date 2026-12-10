//! Static composition laws for activation storage bounds.
//! The same laws govern checker proofs and live ledger admission. This owner
//! has no mutable ledger, source program, provider grant or host execution.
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
    pub bound: Option<u64>,
    pub alignment: u64,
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
    let mut entries: Vec<(&'a [u32], u64)> = Vec::with_capacity(iter.size_hint().0);
    for row in iter {
        let Some(bound) = row.bound else {
            return Err(ExtentDiagnostic(
                "an unbounded activation claim leaves the activation's stack demand open".into(),
            ));
        };
        entries.push((
            row.branch.0.as_slice(),
            aligned_claim_bound(bound, row.alignment)?,
        ));
    }
    if entries.is_empty() {
        return Ok(0);
    }
    // Lexicographical order groups every prefix immediately before all branches it covers,
    // so a single ancestor stack computes the exact worst-case root-to-leaf sum in O(N log N).
    entries.sort_unstable_by(|a, b| a.0.cmp(b.0));
    let mut stack: Vec<(&'a [u32], u64)> = Vec::new();
    let mut worst = 0u64;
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
            let base = stack.last().map_or(0u64, |(_, sum)| *sum);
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
        return Err(ExtentDiagnostic(format!(
            "committed extent {committed} exceeds the claim's authored bound {bound}"
        )));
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
    }

    #[test]
    fn validate_committed_within_bound_enforces_exact_limit() {
        assert_eq!(validate_committed_within_bound(64, 64), Ok(()));
        assert_eq!(validate_committed_within_bound(64, 0), Ok(()));
        assert!(validate_committed_within_bound(64, 65).is_err());
    }
}
