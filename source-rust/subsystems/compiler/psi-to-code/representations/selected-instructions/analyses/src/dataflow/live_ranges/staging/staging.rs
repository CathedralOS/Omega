// Anchor for staging validated live ranges onto an optimized selected program.
//
// `StagedOptimizedLiveRanges` binds a `StagedOptimizedLiveness` carrier, its
// `ValidatedLiveRanges`, and a `StagedOptimizedLiveRangeCustodyReceipt` derived from
// the liveness custody core. Callers either compute fresh ranges with
// `stage_optimized_live_ranges` or reuse ranges already validated by a rewrite pass
// via `admit_optimized_live_ranges`, which checks `Arc::ptr_eq` (falling back to value
// equality) on both `ranges` and `liveness` against the staged `SelectedInstructionPlan`
// before issuing the receipt.

mod compute;

use crate::{LiveRangeError, StagedOptimizedLiveness, ValidatedLiveRanges, ValidatedLiveness};
use optimization_core::{
    OptimizationSelectionIdentity, OptimizationSelections, OptimizationUnitIdentity,
    OptimizationWorkBudget,
};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::SelectedProgram;
use selected_instructions::StagedOptimizedCustodyCore;
use semantic_vocabulary::{MachineId, WorkScheduleIdentity};
use terminal_psi::TerminalPsiIdentity;

/// Stage live ranges a rewrite already validated for `liveness`' program,
/// without computing them again. They must name that program; liveness is
/// a function of the program alone, so naming it names the liveness too.
pub fn admit_optimized_live_ranges(
    liveness: StagedOptimizedLiveness,
    ranges: ValidatedLiveRanges,
) -> Result<StagedOptimizedLiveRanges, OptimizedLiveRangeCustodyError> {
    let selected_plan = &liveness.selected().plan;
    if (!std::sync::Arc::ptr_eq(&ranges.plan().selected, selected_plan)
        && *ranges.plan().selected != **selected_plan)
        || (!std::sync::Arc::ptr_eq(&liveness.liveness().plan().selected, selected_plan)
            && *liveness.liveness().plan().selected != **selected_plan)
    {
        return Err(OptimizedLiveRangeCustodyError::AnalysisMismatch);
    }
    let custody = StagedOptimizedLiveRangeCustodyReceipt {
        core: liveness.custody().core(),
    };
    Ok(StagedOptimizedLiveRanges {
        liveness,
        ranges,
        custody,
    })
}

pub fn stage_optimized_live_ranges(
    liveness: StagedOptimizedLiveness,
) -> Result<StagedOptimizedLiveRanges, OptimizedLiveRangeCustodyError> {
    let ranges = compute::compute_live_ranges(&liveness)?;
    let custody = StagedOptimizedLiveRangeCustodyReceipt {
        core: liveness.custody().core(),
    };
    Ok(StagedOptimizedLiveRanges {
        liveness,
        ranges,
        custody,
    })
}

#[derive(Debug)]
pub struct StagedOptimizedLiveRanges {
    liveness: StagedOptimizedLiveness,
    ranges: ValidatedLiveRanges,
    custody: StagedOptimizedLiveRangeCustodyReceipt,
}

impl StagedOptimizedLiveRanges {
    /// Drop retained live ranges and upstream liveness in parallel.
    pub fn parallel_drop(self) {
        let Self {
            liveness, ranges, ..
        } = self;
        if worker_budget::current_workers() <= 1 {
            drop(ranges);
            drop(liveness);
            return;
        }
        use worker_budget::prelude::*;
        let range_functions = ranges.into_drop_functions();
        let (selected, liveness) = liveness.into_parts();
        let liveness_functions = liveness.into_drop_functions();
        let selected_entries = std::sync::Arc::try_unwrap(selected.program.plan)
            .ok()
            .map(|mut plan| plan.functions.take_owned_entries());
        worker_budget::join(
            || {
                worker_budget::join(
                    || {
                        if let Some(functions) = range_functions {
                            functions.into_par_iter().for_each(drop);
                        }
                    },
                    || {
                        if let Some(functions) = liveness_functions {
                            functions.into_par_iter().for_each(drop);
                        }
                    },
                );
            },
            || {
                worker_budget::join(
                    || {
                        if let Some(entries) = selected_entries {
                            entries.into_par_iter().for_each(drop);
                        }
                    },
                    || {
                        drop(selected.register_environment);
                        drop(selected.record);
                    },
                );
            },
        );
    }

    pub(crate) fn into_parts(self) -> (StagedOptimizedLiveness, ValidatedLiveRanges) {
        (self.liveness, self.ranges)
    }
    pub(crate) fn from_published(
        liveness: StagedOptimizedLiveness,
        ranges: ValidatedLiveRanges,
    ) -> Self {
        let custody = StagedOptimizedLiveRangeCustodyReceipt {
            core: liveness.custody().core(),
        };
        Self {
            liveness,
            ranges,
            custody,
        }
    }
    staged_producer_accessors!(
        liveness; liveness, selected, record, register_environment, selections, budget_per_pass
    );

    pub const fn ranges(&self) -> &ValidatedLiveRanges {
        &self.ranges
    }

    receipt_accessor_rows!(ref StagedOptimizedLiveRanges {
        custody: StagedOptimizedLiveRangeCustodyReceipt,
    });
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StagedOptimizedLiveRangeCustodyReceipt {
    core: StagedOptimizedCustodyCore,
}

impl StagedOptimizedLiveRangeCustodyReceipt {
    selected_instructions::staging_custody_core_accessors!();
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizedLiveRangeCustodyError {
    Analysis(LiveRangeError),
    /// Admitted live ranges or liveness name another program.
    AnalysisMismatch,
}

failed_display!(
    OptimizedLiveRangeCustodyError,
    "optimized live-range staging failed"
);
