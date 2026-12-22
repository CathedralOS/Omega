// Custody staging for selected-instruction liveness (`stage_optimized_liveness`,
// `admit_optimized_liveness`, `StagedOptimizedLiveness`).
//
// Pairs a `SelectedOptimizationInput` with its `ValidatedLiveness` and stamps a
// `StagedOptimizedLivenessCustodyReceipt` from the input's custody core. Callers
// either compute liveness on demand (`stage_optimized_liveness`) or admit a
// `ValidatedLiveness` that a rewrite pass already produced
// (`admit_optimized_liveness`), which verifies that the liveness plan names the
// exact selected program before sealing custody.

// Scope boundary: this module only manages custody and program-identity pairing
// around `ValidatedLiveness`. Liveness computation itself lives in
// `dataflow::liveness::compute`.

mod compute;

use crate::SelectedOptimizationInput;
use crate::{LivenessError, ValidatedLiveness};
use optimization_core::{
    OptimizationSelectionIdentity, OptimizationSelections, OptimizationUnitIdentity,
    OptimizationWorkBudget,
};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::SelectedProgram;
use selected_instructions::StagedOptimizedCustodyCore;
use semantic_vocabulary::{MachineId, WorkScheduleIdentity};
use terminal_psi::TerminalPsiIdentity;

/// Stage liveness a rewrite already validated for `selected`'s program,
/// without computing it again. The analysis must name that exact program.
pub fn admit_optimized_liveness(
    selected: SelectedOptimizationInput,
    liveness: ValidatedLiveness,
) -> Result<StagedOptimizedLiveness, OptimizedLivenessCustodyError> {
    // Pointer equality handles the common rewrite-handoff path in O(1); we fall
    // back to structural comparison only when the caller cloned the plan `Arc`.
    if !std::sync::Arc::ptr_eq(&liveness.plan().selected, &selected.program.plan)
        && *liveness.plan().selected != *selected.program.plan
    {
        return Err(OptimizedLivenessCustodyError::ProgramMismatch);
    }
    let custody = StagedOptimizedLivenessCustodyReceipt {
        core: selected.custody,
    };
    Ok(StagedOptimizedLiveness {
        selected,
        liveness,
        custody,
    })
}

pub fn stage_optimized_liveness(
    selected: SelectedOptimizationInput,
) -> Result<StagedOptimizedLiveness, OptimizedLivenessCustodyError> {
    let liveness = compute::compute_liveness(&selected)?;
    let custody = StagedOptimizedLivenessCustodyReceipt {
        core: selected.custody,
    };
    Ok(StagedOptimizedLiveness {
        selected,
        liveness,
        custody,
    })
}

#[derive(Debug)]
pub struct StagedOptimizedLiveness {
    selected: SelectedOptimizationInput,
    liveness: ValidatedLiveness, // Guaranteed to analyze `selected.program.plan`.
    custody: StagedOptimizedLivenessCustodyReceipt, // Derived from `selected.custody` at admission or staging time.
}

impl StagedOptimizedLiveness {
    /// Drop retained liveness and uniquely-owned selected functions in parallel.
    pub fn parallel_drop(self) {
        let Self {
            selected, liveness, ..
        } = self;
        if worker_budget::current_workers() <= 1 {
            drop(liveness);
            drop(selected);
            return;
        }
        use worker_budget::prelude::*;
        let liveness_functions = liveness.into_drop_functions();
        let selected_entries = std::sync::Arc::try_unwrap(selected.program.plan)
            .ok()
            .map(|mut plan| plan.functions.take_owned_entries());
        worker_budget::join(
            || {
                if let Some(functions) = liveness_functions {
                    functions.into_par_iter().for_each(drop);
                }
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

    pub(crate) fn into_parts(self) -> (SelectedOptimizationInput, ValidatedLiveness) {
        (self.selected, self.liveness)
    }
    pub(crate) fn from_published(
        selected: SelectedOptimizationInput,
        liveness: ValidatedLiveness,
    ) -> Self {
        let custody = StagedOptimizedLivenessCustodyReceipt {
            core: selected.custody,
        };
        Self {
            selected,
            liveness,
            custody,
        }
    }
    staged_producer_accessors!(selected; selected, record, register_environment, selections, budget_per_pass);

    pub const fn liveness(&self) -> &ValidatedLiveness {
        &self.liveness
    }

    receipt_accessor_rows!(ref StagedOptimizedLiveness {
        custody: StagedOptimizedLivenessCustodyReceipt,
    });
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StagedOptimizedLivenessCustodyReceipt {
    core: StagedOptimizedCustodyCore,
}

impl StagedOptimizedLivenessCustodyReceipt {
    selected_instructions::staging_custody_core_accessors!();
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizedLivenessCustodyError {
    Analysis(LivenessError),
    /// An admitted liveness analysis names another program.
    ProgramMismatch,
}

failed_display!(
    OptimizedLivenessCustodyError,
    "optimized liveness staging failed"
);
