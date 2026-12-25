// We coordinate the selected-CFG rewrite catalog (`catalog`), shared condition-flag
// reachability (`condition_state`), stack-slot and projected place-storage tracking
// (`place_storage`), instruction-window hazard checks (`window_hazards`), and the joint
// pre-allocation fixed-point loop (`pre_allocation`). Individual rewrite families live in
// sibling modules and are re-exported here so callers and tests share one stage-rewrite
// namespace.

// Shared rewrite helpers live here alongside the re-exports: `required_stage_phase`
// enforces phase-scoped catalog membership, `invalidate_selected_value_ranges` drops stale
// Stage-05 value ranges only for mutated machines, and `belongs_to_normalized_foreign_call`
// protects foreign-call transport and scalar-argument producers that Stage 09 validates.

macro_rules! declared_kind_matchers {
    ($name:ident) => {
        impl $name {
            pub(crate) fn matches_consumer(&self, kind: SelectedInstructionKind) -> bool {
                machine_semantic_kind(kind) == self.consumer
            }

            pub(crate) fn matches_producer(&self, kind: SelectedInstructionKind) -> bool {
                machine_semantic_kind(kind) == self.producer
            }
        }
    };
}

macro_rules! declared_pair_lookup {
    ($lookup:ident, $table:ident, $rule:ty) => {
        pub(crate) fn $lookup(
            producer: MachineSemanticKind,
            consumer: MachineSemanticKind,
        ) -> Option<&'static $rule> {
            let mut matches = $table
                .iter()
                .filter(|rule| rule.producer() == producer && rule.consumer() == consumer);
            let rule = matches.next()?;
            if matches.next().is_some() {
                return None;
            }
            Some(rule)
        }
    };
}

pub(crate) use crate::selected_rewrites::address_and_load_rewrites::address_fold;
pub(crate) mod catalog;
pub(crate) mod condition_state;
pub(crate) use crate::selected_rewrites::address_and_load_rewrites::load_forwarding;
pub(crate) use crate::selected_rewrites::branch_and_compare_rewrites::constant_boolean;
pub(crate) use crate::selected_rewrites::branch_and_compare_rewrites::constant_branch;
pub(crate) use crate::selected_rewrites::branch_and_compare_rewrites::dead_compare;
pub(crate) use crate::selected_rewrites::copy_and_extension_rewrites::copied_call_operand;
pub(crate) use crate::selected_rewrites::copy_and_extension_rewrites::copy_removal;
pub(crate) use crate::selected_rewrites::literal_fold_rewrites::literal_folds;
pub(crate) mod place_storage;
#[path = "pre_allocation/pre_allocation.rs"]
pub(crate) mod pre_allocation;
pub(crate) use crate::selected_rewrites::copy_and_extension_rewrites::redundant_extension;
pub(crate) use crate::selected_rewrites::literal_fold_rewrites::selected_lowering;

pub(crate) mod window_hazards;

pub(crate) use address_fold::{AddressFoldError, ValidatedAddressFold};
pub(crate) use address_fold::{
    fold_selected_address, measured_steps as address_fold_measured_steps,
};
pub(crate) use catalog::{SELECTED_STAGE_RULE_CATALOG, SelectedStageRuleRows};
pub(crate) use constant_boolean::{
    ConstantBooleanError, ValidatedConstantBoolean, fold_selected_constant_boolean,
};
pub(crate) use constant_branch::{
    ConstantBranchError, ValidatedConstantBranch, fold_selected_constant_branch,
};
pub(crate) use copied_call_operand::{
    CopiedCallOperandError, ValidatedCopiedCallOperand, copied_call_operand_measured_steps,
    fold_selected_copied_call_operand,
};
pub(crate) use copy_removal::{CopyRemovalError, ValidatedCopyRemoval};
pub(crate) use copy_removal::{
    measured_steps as copy_removal_measured_steps, remove_selected_copy,
};
pub(crate) use dead_compare::{
    DeadCompareError, EquivalentCompareError, RedundantCompareError, ValidatedDeadCompare,
    ValidatedEquivalentCompare, ValidatedRedundantCompare,
};
pub(crate) use dead_compare::{
    measured_steps as dead_compare_measured_steps, remove_dead_compare, remove_equivalent_compare,
    remove_redundant_compare,
};

/// Drop stale Stage-05 `SelectedValueRanges` for every machine mutated by a
/// selected-instruction rewrite while preserving untouched functions' ranges.
pub(crate) fn invalidate_selected_value_ranges(
    plan: &mut selected_instructions::SelectedInstructionPlan,
    changed_machines: &[semantic_vocabulary::MachineId],
) {
    if changed_machines.is_empty() || plan.contracts.all_selected_value_ranges().is_empty() {
        return;
    }
    if changed_machines.len() <= 1 || changed_machines.windows(2).all(|pair| pair[0] < pair[1]) {
        plan.contracts = std::sync::Arc::new(
            plan.contracts
                .without_selected_value_ranges_for(changed_machines),
        );
        return;
    }
    let mut sorted = changed_machines.to_vec();
    if !sorted.is_sorted() {
        sorted.sort_unstable();
    }
    sorted.dedup();
    plan.contracts = std::sync::Arc::new(plan.contracts.without_selected_value_ranges_for(&sorted));
}
pub use literal_folds::{
    OptimizedLiteralFoldCustodyError, StagedSelectedLoweringOptimizationCustodyReceipt,
    StagedSelectedLoweringOptimizationRun,
};
pub(crate) use literal_folds::{
    StagedOptimizedLiteralFoldAttempt, StagedOptimizedLiteralFoldAttemptReceipt,
    StagedOptimizedLiteralFoldIterationReceipt, StagedOptimizedLiteralFoldStep,
    run_selected_lowering_optimizations,
};
pub use pre_allocation::{
    OptimizedPreAllocationCustodyError, StagedPreAllocationOptimizationCustodyReceipt,
    StagedPreAllocationOptimizationRun,
};
pub(crate) use pre_allocation::{
    PRE_ALLOCATION_RULE_CATALOG, PreAllocationPolicy, PreAllocationRuleCatalogEntry,
    StagedOptimizedPreAllocationAttempt, StagedOptimizedPreAllocationAttemptReceipt,
    StagedOptimizedPreAllocationIterationReceipt, StagedOptimizedPreAllocationStep,
    ValidatedPreAllocationTransformation, run_pre_allocation_optimizations,
};
pub(crate) use redundant_extension::{RedundantExtensionError, ValidatedRedundantExtension};
pub(crate) use redundant_extension::{
    measured_steps as redundant_extension_measured_steps, remove_selected_redundant_extension,
};

pub use selected_lowering::ValidatedLiteralFold;
pub(crate) use selected_lowering::{
    FunctionLiteralFold, LiteralFoldAction, LiteralFoldError, LiteralFoldPlan, LiteralFoldPolicy,
    LiteralFoldValidationReceipt, PairResultDisposition, PairUnitDefRelation,
    SELECTED_LOWERING_RULE_CATALOG, SelectedInstructionPairRule, SelectedLoweringRuleCatalogEntry,
    SelectedLoweringRuleCatalogError, resolve_selected_lowering_rules,
};
pub(crate) use selected_lowering::{
    enabled_pair_rules_by_optimization, fold_selected_incoming_literal,
};

pub(crate) use selected_instruction_analyses::rewriting::*;
pub(crate) use selected_instruction_analyses::sealed;

pub(crate) use load_forwarding::{
    ForwardingIndex, StoredLoadForwardingError, ValidatedStoredLoadForwarding,
    forward_selected_stored_load,
};

use crate::selected_rewrites::rewrites::catalog::selected_stage_catalog_contains;
use optimization_core::{
    Optimization, OptimizationExecutionPhase, OptimizationPhaseMismatch,
    OptimizationPhaseSelections, OptimizationSelections,
};
use selected_instructions::SelectedFunction;

pub(crate) fn required_stage_phase<E>(
    selections: &OptimizationPhaseSelections,
    phase_kind: OptimizationExecutionPhase,
    wrong_phase: impl FnOnce(OptimizationPhaseMismatch) -> E,
    missing_selection: impl FnOnce() -> E,
    unsupported: impl FnOnce(Optimization) -> E,
) -> Result<OptimizationSelections, E> {
    let phase = selections.require_phase(phase_kind).map_err(wrong_phase)?;
    if phase.is_empty() {
        return Err(missing_selection());
    }
    if let Some(unsupported_selection) = phase
        .as_slice()
        .iter()
        .find(|selected| !selected_stage_catalog_contains(phase_kind, **selected))
    {
        return Err(unsupported(*unsupported_selection));
    }
    Ok(phase.clone())
}

/// Whether `instruction` carries provenance for any `NormalizedForeignCall` in
/// `function`, either the foreign call itself (return transport /
/// normalization) or a scalar argument producer (`defining_operation`) whose
/// exact instruction Stage 09 (`foreign_call_plans`) validates.
pub(crate) fn belongs_to_normalized_foreign_call(
    function: &SelectedFunction,
    instruction: &selected_instructions::SelectedInstruction,
) -> bool {
    use target_vocabulary::TargetUnitScalarArgumentSource as Src;
    !function.normalized_foreign_calls.is_empty()
        && function.normalized_foreign_calls.iter().any(|record| {
            record
                .invocation_site
                .operation()
                .is_some_and(|operation| instruction.provenance.operations.contains(&operation))
                || record.call.scalar_arguments.iter().any(|arg| {
                    let defining_operation = match arg.source {
                        Src::Home(home) => Some(home.defining_operation),
                        Src::IntegerImmediate {
                            defining_operation, ..
                        }
                        | Src::BooleanImmediate {
                            defining_operation, ..
                        }
                        | Src::IeeeFloatImmediate {
                            defining_operation, ..
                        } => Some(defining_operation),
                        Src::BlockParameter(_) | Src::Parameter { .. } => None,
                    };
                    defining_operation.is_some_and(|operation| {
                        instruction.provenance.operations.contains(&operation)
                    })
                })
        })
}
