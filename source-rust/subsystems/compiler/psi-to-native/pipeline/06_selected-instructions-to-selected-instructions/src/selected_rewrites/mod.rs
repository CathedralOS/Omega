/*
We optimize selected machine instructions between target instruction selection
and physical register home assignment. Our entry point,
`optimize_selected_instructions` in `selected_optimization/selected_optimization.rs`, stages liveness
and live-range facts over the incoming selected control-flow graph (`CFG`).
When no executed optimization rule is selected that is the whole result; when
one is, it stages allocation legality and runs the selected catalog slice from
`rewrites/rewrites.rs` (`run_selected_lowering_optimizations` or
`run_pre_allocation_optimizations`). Either way register allocation receives one
`SelectedBody` (the current program, its analyses and its
`SelectedOptimizationRecord`). The driver retains the optional replay output separately.
*/

/*
Running selected-CFG rewrites before register assignment simplifies operand
chains, eliminates redundant copies and extensions, folds displacements and
constants, and forwards stored loads while virtual registers and explicit flag
publications are still intact. We seal `ValidatedSelectedAnalysis` to
instruction selection's output and our own validated rewrite outputs so an
unchecked `SelectedInstructionPlan` can never enter the shared selected-program
analyses. Every rewrite reconstructs and validates the analyses it invalidates
before handing custody to the next step. The default compile does not replay
the finished run; `SelectedOptimizationReplay::validate` does that for tests
and explicitly requested validators.
*/

/*
- Native stage 05 (`target-operations-to-selected-instructions`) supplies `SelectedOptimizationInput`.
- Native stage 07 (`selected-instructions-to-register-homes`) consumes `SelectedBody`. The driver forwards `SelectedOptimizationReplay` only to requested verification.
- Flat module layout:
  - `selected_optimization/selected_optimization.rs`: stage admission, catalog phase dispatch, restaging the rewritten program for allocation, `SelectedInstructionOptimizationOutput` and the opt-in `SelectedOptimizationReplay` validator.
  - `rewrites/rewrites.rs`: stage rule catalog, shared condition-state/place-storage/window-hazard helpers, and the pre-allocation fixed-point driver.
  - `address_and_load_rewrites.rs`: displacement address folding and byte-exact stored-load forwarding.
  - `copy_and_extension_rewrites.rs`: direct-call copied operand folding, same-block copy removal, and redundant carrier-extension removal.
  - `branch_and_compare_rewrites.rs`: compile-time constant boolean materialization, constant branch folding, and dead/redundant/equivalent compare elimination.
  - `literal_fold_rewrites.rs`: selected-lowering rule catalog and incoming literal folding.
  - `structural_rewrites.rs`: the selected-lowering whole-program rewrites that run before the
    pair rules, their kept run and its validator.
  - `call_inlining.rs`: `SelectedAcyclicCallInlining`, acyclic internal-call inlining.
  - `vector_promotion/vector_promotion.rs`: `SelectedPackedVectorPromotion`, packed register promotion.
*/

use selected_instruction_analyses as analyses;
use selected_instruction_analyses::work_accounting;

mod selected_input;
pub use selected_instruction_analyses::SelectedProgramView;
pub use selected_instruction_analyses::ValidatedSelectedAnalysis;
#[macro_use]
#[path = "rewrites/rewrites.rs"]
mod rewrites;
mod address_and_load_rewrites;
mod branch_and_compare_rewrites;
mod call_inlining;
mod copy_and_extension_rewrites;
mod literal_fold_rewrites;
#[path = "selected_optimization/selected_optimization.rs"]
mod selected_optimization;
mod structural_rewrites;
#[path = "vector_promotion/vector_promotion.rs"]
mod vector_promotion;

pub use structural_rewrites::{StructuralRewriteError, StructuralRewriteValidationError};

pub use selected_optimization::optimization_output::{
    SelectedInstructionOptimizationError, SelectedInstructionOptimizationOutput,
    SelectedOptimizationReplay,
};

pub use selected_instruction_analyses::SelectedOptimizationInput;
pub use selected_optimization::optimize_selected_instructions;

pub use analyses::{
    AllocationLegalityError, LiveRangeError, LivenessError, MachineEffectStageError,
    OptimizedAllocationLegalityCustodyError, SelectedProgramRef, StagedOptimizedAllocationLegality,
    StagedOptimizedAllocationLegalityCustodyReceipt, ValidatedAllocationLegality,
    ValidatedAllocatorAvailability, ValidatedLiveRanges, ValidatedLiveness,
};
pub(crate) use analyses::{
    OptimizedLiveRangeCustodyError, OptimizedLivenessCustodyError, stage_optimized_live_ranges,
    stage_optimized_liveness,
};

pub(crate) use rewrites::{
    AddressFoldError, ConstantBooleanError, ConstantBranchError, CopiedCallOperandError,
    CopyRemovalError, DeadCompareError, EquivalentCompareError, LiteralFoldPolicy,
    PairResultDisposition, PairUnitDefRelation, PreAllocationPolicy, RedundantCompareError,
    RedundantExtensionError, SELECTED_STAGE_RULE_CATALOG, SelectedInstructionPairRule,
    SelectedLoweringRuleCatalogError, SelectedStageRuleRows, resolve_pre_allocation_rules,
    resolve_selected_lowering_rules, run_pre_allocation_optimizations,
    run_selected_lowering_optimizations, validate_pre_allocation_optimization_custody,
    validate_selected_lowering_optimization_custody,
};
pub(crate) use rewrites::{
    FunctionLiteralFold, LiteralFoldAction, LiteralFoldError, LiteralFoldPlan,
    LiteralFoldValidationReceipt, StagedOptimizedLiteralFoldAttempt,
    StagedOptimizedLiteralFoldAttemptReceipt, StagedOptimizedLiteralFoldIterationReceipt,
    StagedOptimizedLiteralFoldStep, StagedOptimizedPreAllocationAttempt,
    StagedOptimizedPreAllocationAttemptReceipt, StagedOptimizedPreAllocationIterationReceipt,
    StagedOptimizedPreAllocationStep, ValidatedAddressFold, ValidatedConstantBoolean,
    ValidatedConstantBranch, ValidatedCopiedCallOperand, ValidatedCopyRemoval,
    ValidatedDeadCompare, ValidatedEquivalentCompare, ValidatedPreAllocationTransformation,
    ValidatedRedundantCompare, ValidatedRedundantExtension,
};
pub use rewrites::{
    OptimizedLiteralFoldCustodyError, OptimizedPreAllocationCustodyError,
    StagedPreAllocationOptimizationCustodyReceipt, StagedPreAllocationOptimizationRun,
    StagedSelectedLoweringOptimizationCustodyReceipt, StagedSelectedLoweringOptimizationRun,
    ValidatedLiteralFold,
};

pub(crate) use rewrites::{
    StoredLoadForwardingError, ValidatedStoredLoadForwarding, forward_selected_stored_load,
};
