// We optimize selected machine instructions between target instruction selection and
// physical register home assignment. Our entry point, `optimize_selected_instructions` in
// `../../optimize_selected_instructions.rs`, stages liveness and live-range facts over the
// incoming selected control-flow graph (`CFG`). When no executed optimization rule is
// selected that is the whole result; when one is, it stages allocation legality and runs
// the selected catalog slice from `rewrites/rewrites.rs`
// (`run_selected_lowering_optimizations` or `run_pre_allocation_optimizations`). Either way
// register allocation receives one `SelectedBody` (the current program, its analyses, and
// its `SelectedOptimizationRecord`).

// Running selected-CFG rewrites before register assignment simplifies operand chains,
// eliminates redundant copies and extensions, folds displacements and constants, and
// forwards stored loads while virtual registers and explicit flag publications are still
// intact. We seal `ValidatedSelectedAnalysis` to instruction selection's output and our own
// validated rewrite outputs so an unchecked `SelectedInstructionPlan` can never enter the
// shared selected-program analyses. Every rewrite reconstructs and validates the analyses
// it invalidates before handing custody to the next step.

// Stage boundaries and module map:
// - Native stage 05 (`target-operations-to-selected-instructions`) supplies `SelectedOptimizationInput`.
// - Native stage 07 (`selected-instructions-to-bound-framed-machine`) consumes `SelectedBody`.
// - `../../optimize_selected_instructions.rs`: stage admission, catalog phase dispatch, and restaging the rewritten program for allocation.
// - `rewrites/rewrites.rs`: stage rule catalog, shared condition-state/place-storage/window-hazard helpers, and the pre-allocation fixed-point driver.
// - `address_and_load_rewrites/mod.rs`: displacement address folding and byte-exact stored-load forwarding.
// - `copy_and_extension_rewrites/mod.rs`: direct-call copied operand folding, same-block copy removal, and redundant carrier-extension removal.
// - `branch_and_compare_rewrites/mod.rs`: compile-time constant boolean materialization, constant branch folding, and dead/redundant/equivalent compare elimination.
// - `literal_fold_rewrites/mod.rs`: selected-lowering rule catalog and incoming literal folding.
// - `structural_rewrites/structural_rewrites.rs`: selected-lowering whole-program rewrites that run before the pair rules.
// - `cfg_cleanup.rs`: CFG cleanup helpers (edge-transfer folding, trivial jump threading, block merging).
// - `vector_promotion/vector_promotion.rs`: `SelectedPackedVectorPromotion`, packed register promotion.

use selected_instruction_analyses as analyses;
use selected_instruction_analyses::work_accounting;
use selected_instructions::control_flow as successors;

mod selected_input;
pub use selected_instruction_analyses::SelectedProgramView;
pub use selected_instruction_analyses::ValidatedSelectedAnalysis;
#[macro_use]
#[path = "rewrites/rewrites.rs"]
mod rewrites;
mod address_and_load_rewrites;
mod branch_and_compare_rewrites;
pub(crate) mod cfg_cleanup;
#[cfg(test)]
pub(crate) mod test_support;
#[cfg(test)]
pub(crate) use test_support::{CallerAndCallee, caller_and_callee};
mod copy_and_extension_rewrites;
mod literal_fold_rewrites;
mod machine_contexts;
pub(crate) use machine_contexts::MachineContexts;
#[path = "loop_optimization/loop_optimization.rs"]
pub(crate) mod loop_optimization;
#[path = "structural_rewrites/structural_rewrites.rs"]
pub(crate) mod structural_rewrites;
#[path = "vector_promotion/vector_promotion.rs"]
pub(crate) mod vector_promotion;

pub use structural_rewrites::StructuralRewriteError;

pub use selected_instruction_analyses::SelectedOptimizationInput;

pub use analyses::{
    AllocationLegalityError, LiveRangeError, LivenessError, MachineEffectStageError,
    OptimizedAllocationLegalityCustodyError, SelectedProgramRef, StagedOptimizedAllocationLegality,
    StagedOptimizedAllocationLegalityCustodyReceipt, ValidatedAllocationLegality,
    ValidatedAllocatorAvailability, ValidatedLiveRanges, ValidatedLiveness,
};
pub(crate) use analyses::{
    CompactLiveRangeStageError, OptimizedLiveRangeCustodyError, OptimizedLivenessCustodyError,
    stage_optimized_live_ranges_compact,
};

pub(crate) use rewrites::{
    AddressFoldError, ConstantBooleanError, ConstantBranchError, CopiedCallOperandError,
    CopyRemovalError, DeadCompareError, EquivalentCompareError, LiteralFoldPolicy,
    PairResultDisposition, PairUnitDefRelation, PreAllocationPolicy, RedundantCompareError,
    RedundantExtensionError, SELECTED_STAGE_RULE_CATALOG, SelectedInstructionPairRule,
    SelectedLoweringRuleCatalogError, SelectedStageRuleRows, invalidate_reassociated_partials,
    resolve_selected_lowering_rules, run_pre_allocation_optimizations,
    run_selected_lowering_optimizations,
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
    ForwardingScratch, StoredLoadForwardingError, ValidatedStoredLoadForwarding,
    forward_selected_stored_load,
};

/// Exact arithmetic tokens bind the operation to its original operand identities.
/// The BMI2 form carries the same token as the corresponding scalar shift.
const fn carries_exact_token(kind: &selected_instructions::SelectedInstructionKind) -> bool {
    use selected_instructions::SelectedInstructionKind as Kind;
    matches!(
        kind,
        Kind::ExactAddI64 { .. }
            | Kind::ExactSubtractI64 { .. }
            | Kind::ExactMultiplyI64 { .. }
            | Kind::ExactAddI64Immediate { .. }
            | Kind::ExactSubtractI64Immediate { .. }
            | Kind::ExactMultiplyI64Immediate { .. }
            | Kind::ExactDivideU64 { .. }
            | Kind::ExactDivideI64 { .. }
            | Kind::ExactRemainderU64 { .. }
            | Kind::ExactRemainderI64 { .. }
            | Kind::ExactShiftLeftI64 { .. }
            | Kind::ExactShiftRightI64 { .. }
            | Kind::ExactShiftRightU64 { .. }
            | Kind::Bmi2ExactShiftI64 { .. }
    )
}

#[test]
fn only_exact_bmi2_shifts_require_operand_identity() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    use selected_instructions::SelectedInstructionKind as Kind;
    use selected_instructions::instructions::Bmi2ShiftDirection;
    for direction in [
        Bmi2ShiftDirection::Left,
        Bmi2ShiftDirection::RightLogical,
        Bmi2ShiftDirection::RightArithmetic,
    ] {
        let exact = Kind::Bmi2ExactShiftI64 {
            direction,
            obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
            accepted_fact: facts
                .exact_facts
                .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([2; 32])),
        };
        let wrapping = Kind::Bmi2WrappingShiftI64 { direction };
        assert!(carries_exact_token(&exact));
        assert!(!carries_exact_token(&wrapping));
    }
}
