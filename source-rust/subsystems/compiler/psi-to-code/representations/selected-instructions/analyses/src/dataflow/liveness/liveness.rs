// Selected-CFG backward liveness analysis (`analyze_liveness`,
// `ValidatedLiveness`, `StagedOptimizedLiveness`).
//
// `analyze_liveness` runs `compute::compute_terminal_liveness` over virtual
// registers and physical architectural units across `SelectedInstructionPlan`
// control flow, edge bindings, and structural case payloads, then seals the
// resulting `LivenessPlan` with a `LivenessValidationReceipt` via `validate`.
// `staging` pairs that sealed liveness with `SelectedOptimizationInput` custody
// so downstream stages can either compute fresh liveness or admit a plan that
// an earlier rewrite already validated.

// Scope boundary: this module proves liveness sets and edge-value transport
// legality on selected instructions. It does not build live-range intervals or
// interference graphs (that lives in `dataflow::live_ranges`) and does not
// rewrite instructions.

use crate::SelectedProgramView;
#[path = "compute/compute.rs"]
pub mod compute;
#[path = "edge_values/edge_values.rs"]
pub(crate) mod edge_values;
pub(crate) mod validate;

use selected_instructions::LivenessPlan;

pub fn analyze_liveness<S: SelectedProgramView>(
    selected: &S,
) -> Result<ValidatedLiveness, LivenessError> {
    let plan = compute::compute_terminal_liveness(selected)?;
    Ok(validate::admit_validated_liveness(plan))
}

#[path = "staging/staging.rs"]
mod staging;
pub use staging::{
    OptimizedLivenessCustodyError, StagedOptimizedLiveness, StagedOptimizedLivenessCustodyReceipt,
    admit_optimized_liveness, stage_optimized_liveness,
};

pub use selected_analysis_facts::LivenessValidationReceipt;

shared_plan_carrier!(ValidatedLiveness: LivenessPlan, LivenessValidationReceipt {});

impl ValidatedLiveness {
    /// Drop the underlying per-function liveness rows in parallel when this
    /// handle is the sole owner and multiple workers are available.
    pub fn parallel_drop(self) {
        if worker_budget::current_workers() > 1
            && let Ok(plan) = std::sync::Arc::try_unwrap(self.plan)
        {
            use worker_budget::prelude::*;
            plan.functions.into_par_iter().for_each(drop);
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LivenessError {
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
    FunctionMismatch {
        function: usize,
    },
    BlockMismatch {
        function: usize,
        block: u32,
    },
    InstructionMismatch {
        function: usize,
        instruction: u32,
    },
    NonDensePositions {
        function: usize,
    },
}

failed_display!(LivenessError, "Terminal selected liveness failed");
