//! Bounded Tier-3 driver-level whole-function register-allocation comparison
//! hook for target-adaptive loop optimization.
//!
//! Lives strictly at the `psi-to-code/driver` boundary (no reverse dependency
//! from `01_select` into `02_allocate`). Compares actual post-allocation spill,
//! reload, and register-copy counts between a baseline selected body and a
//! loop-optimized candidate so borderline high-value functions never suffer an
//! unexpected steady-state spill regression.

pub(crate) use allocation::AllocationTrafficMetrics as Tier3AllocationMetrics;
use allocation::FramedNativeBody;

/// Bounded budget policy governing Tier-3 allocation comparison trials.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Tier3TrialPolicy {
    /// Maximum number of borderline functions per program allowed to run a
    /// Tier-3 dual-allocation comparison.
    pub(crate) max_functions_per_program: usize,
    /// Minimum instruction count in a candidate function to justify a trial.
    pub(crate) min_function_instructions: u64,
    /// Maximum tolerated increase in spill/reload instructions (`0` enforces
    /// zero unexpected steady-state spill regressions).
    pub(crate) max_spill_regression: u32,
}

impl Default for Tier3TrialPolicy {
    fn default() -> Self {
        Self {
            max_functions_per_program: 4,
            min_function_instructions: 16,
            max_spill_regression: 0,
        }
    }
}

/// Verdict comparing a loop-optimized allocation against its baseline.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Tier3ComparisonVerdict {
    KeepOptimized,
    RevertToBaseline { spill_delta: i64, copy_delta: i64 },
}

/// Decide whether a function is eligible for a bounded Tier-3 allocation trial.
pub(crate) const fn should_run_tier3_trial(
    trials_used: usize,
    function_instructions: u64,
    policy: Tier3TrialPolicy,
) -> bool {
    trials_used < policy.max_functions_per_program
        && function_instructions >= policy.min_function_instructions
}

/// Measure actual spill stores, spill reloads, register copies, and total
/// instructions from an allocated `FramedNativeBody`.
pub(crate) fn measure_framed_allocation_metrics(body: &FramedNativeBody) -> Tier3AllocationMetrics {
    body.allocation_traffic_metrics()
}

/// Compare actual post-allocation metrics between a baseline and loop-optimized
/// build. Enforces zero unexpected spill regressions beyond
/// `policy.max_spill_regression`.
pub(crate) fn compare_allocation_metrics(
    baseline: Tier3AllocationMetrics,
    optimized: Tier3AllocationMetrics,
    policy: Tier3TrialPolicy,
) -> Tier3ComparisonVerdict {
    let baseline_spills = baseline.total_spills();
    let optimized_spills = optimized.total_spills();
    let spill_delta = i64::from(optimized_spills) - i64::from(baseline_spills);
    let copy_delta = i64::from(optimized.register_copies) - i64::from(baseline.register_copies);

    if optimized_spills > baseline_spills.saturating_add(policy.max_spill_regression) {
        return Tier3ComparisonVerdict::RevertToBaseline {
            spill_delta,
            copy_delta,
        };
    }

    Tier3ComparisonVerdict::KeepOptimized
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tier3_reverts_on_spill_regression_and_keeps_clean_widened_allocation() {
        let policy = Tier3TrialPolicy::default();
        let baseline = Tier3AllocationMetrics {
            spill_stores: 1,
            spill_reloads: 1,
            register_copies: 4,
            total_instructions: 40,
        };

        // Zero additional spills -> keep optimized.
        let clean_optimized = Tier3AllocationMetrics {
            spill_stores: 1,
            spill_reloads: 1,
            register_copies: 3,
            total_instructions: 28,
        };
        assert_eq!(
            compare_allocation_metrics(baseline, clean_optimized, policy),
            Tier3ComparisonVerdict::KeepOptimized
        );

        // Even a single unexpected steady-state spill regression -> revert to baseline.
        let spilling_optimized = Tier3AllocationMetrics {
            spill_stores: 2,
            spill_reloads: 1,
            register_copies: 2,
            total_instructions: 30,
        };
        assert_eq!(
            compare_allocation_metrics(baseline, spilling_optimized, policy),
            Tier3ComparisonVerdict::RevertToBaseline {
                spill_delta: 1,
                copy_delta: -2,
            }
        );
    }

    #[test]
    fn tier3_trial_budget_caps_function_count_and_tiny_functions() {
        let policy = Tier3TrialPolicy::default();
        assert!(!should_run_tier3_trial(0, 8, policy));
        assert!(should_run_tier3_trial(0, 16, policy));
        assert!(should_run_tier3_trial(3, 64, policy));
        assert!(!should_run_tier3_trial(4, 64, policy));
    }
}
