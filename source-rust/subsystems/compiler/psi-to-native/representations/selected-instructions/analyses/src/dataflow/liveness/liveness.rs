/*
  Selected-CFG dataflow liveness analysis (`analyze_liveness`,
  `ValidatedLiveness`, `StagedOptimizedLiveness`).

  Computes bounded backward liveness over virtual registers and physical
  architectural units across `SelectedInstructionPlan` control flow, edge
  bindings, and structural case payloads.
*/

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
    SuccessorMismatch {
        function: usize,
        block: u32,
        ordinal: u8,
    },
    NonCanonicalSet {
        function: usize,
        instruction: Option<u32>,
    },
    NonDensePositions {
        function: usize,
    },
    TransferMismatch {
        function: usize,
        instruction: u32,
    },
    FixedConstraintMismatch {
        function: usize,
    },
}

failed_display!(LivenessError, "Terminal selected liveness failed");
