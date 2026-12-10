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
    liveness: ValidatedLiveness,
    custody: StagedOptimizedLivenessCustodyReceipt,
}

impl StagedOptimizedLiveness {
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
