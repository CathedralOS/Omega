// Anchor for block-local live-range, constraint, copy-affinity, edge-transfer, and
// interference analysis (`analyze_live_ranges`, `ValidatedLiveRanges`, and
// `StagedOptimizedLiveRanges`).
//
// `analyze_live_ranges` verifies that the supplied `ValidatedLiveness` belongs to the
// same `SelectedInstructionPlan` (`validate::require_liveness_of`), builds a
// `LiveRangePlan` across all functions (`compute::compute_terminal_live_ranges`), and
// seals it with a `LiveRangeValidationReceipt` plus per-function counts (`validate::admit`).
// Rewrite recovery (`UnsealedRecoveryFacts` and `reanalyze_rewritten_functions` in
// `lib.rs`) reuses unchanged function rows and counts while recomputing only edited
// functions through `compute::compute_function`.
//
// `staging` carries validated live ranges forward alongside `StagedOptimizedLiveness`
// with a custody receipt so downstream passes do not recompute live ranges for an
// already-staged program.

use crate::{SelectedProgramView, ValidatedLiveness};

#[path = "compute/compute.rs"]
pub mod compute;
#[path = "validate/validate.rs"]
pub(crate) mod validate;

use crate::LivenessError;
use selected_instructions::LiveRangePlan;

pub fn analyze_live_ranges<S: SelectedProgramView>(
    selected: &S,
    liveness: &ValidatedLiveness,
) -> Result<ValidatedLiveRanges, LiveRangeError> {
    validate::require_liveness_of(selected, liveness)?;
    let plan = compute::compute_terminal_live_ranges(selected, liveness)?;
    Ok(validate::admit(plan, &[], &[]))
}

#[path = "staging/staging.rs"]
mod staging;
pub use staging::StagedOptimizedLiveRanges;
pub use staging::{
    CompactLiveRangeStageError, OptimizedLiveRangeCustodyError,
    StagedOptimizedLiveRangeCustodyReceipt, admit_optimized_live_ranges,
    stage_optimized_live_ranges, stage_optimized_live_ranges_compact,
};

pub use selected_analysis_facts::LiveRangeValidationReceipt;

/// Retained per-function validation counts from an anchor `ValidatedLiveRanges`,
/// allowing callers to release the anchor's full live-range tables early while
/// preserving O(1) count carry-forward for untouched functions during sealing.
#[derive(Debug, Clone)]
pub struct LiveRangeAnchorCounts(pub(crate) std::sync::Arc<[validate::FunctionCounts]>);

shared_plan_carrier!(ValidatedLiveRanges: LiveRangePlan, LiveRangeValidationReceipt {
    pub(crate) function_counts: std::sync::Arc<[validate::FunctionCounts]>,
});

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LiveRangeError {
    LivenessRevalidation(LivenessError),
    RootMismatch,
    UnsupportedUseDef {
        function: usize,
        instruction: u32,
        operand: u16,
    },
    UnsupportedTiedOperand {
        function: usize,
        instruction: u32,
        operand: u16,
    },
    UnsupportedEarlyClobber {
        function: usize,
        instruction: u32,
        operand: u16,
    },
    PointOverflow {
        function: usize,
    },
    FunctionMismatch {
        function: usize,
    },
    BlockDomainMismatch {
        function: usize,
        block: u32,
    },
    VirtualRegisterMismatch {
        function: usize,
        register: u32,
    },
    NonCanonicalRows {
        function: usize,
    },
}

failed_display!(LiveRangeError, "Terminal live-range derivation failed");

impl ValidatedLiveRanges {
    /// Drop the underlying per-function live-range rows in parallel when this
    /// handle is the sole owner and multiple workers are available.
    /// Extract uniquely-owned per-function live ranges and release the plan's
    /// selected-program reference immediately for concurrent teardown.
    pub fn into_drop_functions(
        self,
    ) -> Option<Vec<std::sync::Arc<selected_instructions::FunctionLiveRanges>>> {
        std::sync::Arc::try_unwrap(self.plan)
            .ok()
            .map(|plan| plan.functions)
    }

    pub fn parallel_drop(self) {
        if worker_budget::current_workers() > 1
            && let Some(functions) = self.into_drop_functions()
        {
            use worker_budget::prelude::*;
            functions.into_par_iter().for_each(drop);
        }
    }
    pub fn shared_plan(&self) -> std::sync::Arc<LiveRangePlan> {
        std::sync::Arc::clone(&self.plan)
    }

    pub fn anchor_counts(&self) -> LiveRangeAnchorCounts {
        LiveRangeAnchorCounts(std::sync::Arc::clone(&self.function_counts))
    }
}
