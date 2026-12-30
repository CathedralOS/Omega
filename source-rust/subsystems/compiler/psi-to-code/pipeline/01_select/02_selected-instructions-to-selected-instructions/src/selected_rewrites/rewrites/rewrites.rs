// We coordinate the selected-CFG rewrite catalog (`catalog`), shared condition-flag
// reachability (`condition_state`), stack-slot and projected place-storage tracking
// (`place_storage`), instruction-window hazard checks (`window_hazards`), and the joint
// pre-allocation fixed-point loop (`pre_allocation`). Individual rewrite families live in
// sibling modules and are re-exported here so callers and tests share one stage-rewrite
// namespace.

// Shared rewrite helpers live here alongside the re-exports: `required_stage_phase`
// enforces phase-scoped catalog membership, `publish_range_updates` remaps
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

use selected_instructions::{SelectedProgramContracts, SelectedValueRanges};
use std::sync::Arc;

pub(crate) type RangeUpdate = (semantic_vocabulary::MachineId, Arc<SelectedValueRanges>);

/// Merge one update per rewritten body. An empty range table retires just that
/// machine's entry. No pass can republish facts for an untracked machine.
pub(crate) fn publish_range_updates(
    contracts: &mut Arc<SelectedProgramContracts>,
    updates: impl IntoIterator<Item = RangeUpdate>,
) {
    let mut entries = None;
    for (machine, ranges) in updates {
        let original = contracts.all_selected_value_ranges();
        let index = original
            .binary_search_by_key(&machine, |entry| entry.0)
            .expect("range update must belong to the original plan");
        if ranges != original[index].1 {
            entries.get_or_insert_with(|| original.to_vec())[index].1 = ranges;
        }
    }
    if let Some(entries) = entries {
        *contracts = Arc::new((**contracts).clone().with_selected_value_ranges(entries));
    }
}

/// Pair rules that remove declarations lower the IDs above each victim.
pub(crate) fn remove_register_ranges(
    contracts: &SelectedProgramContracts,
    machine: semantic_vocabulary::MachineId,
    removed: &mut [selected_instructions::VirtualRegisterId],
) -> Option<RangeUpdate> {
    let mut ranges = contracts.shared_selected_value_ranges(machine)?;
    removed.sort_unstable();
    Arc::make_mut(&mut ranges).remap_registers(|register| match removed.binary_search(&register) {
        Ok(_) => None,
        Err(before) => Some(selected_instructions::VirtualRegisterId(
            register.0 - before as u32,
        )),
    });
    Some((machine, ranges))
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
    ForwardingScratch, StoredLoadForwardingError, ValidatedStoredLoadForwarding,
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
            record.invocation_site.operation().is_some_and(|operation| {
                instruction
                    .provenance
                    .operations_slice()
                    .contains(&operation)
            }) || record.call.scalar_arguments.iter().any(|arg| {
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
                    instruction
                        .provenance
                        .operations_slice()
                        .contains(&operation)
                })
            })
        })
}

/// Reassociation without scheduling preserves the row order and each definition
/// ID. Its certificate permits only permutations of inputs to one homogeneous
/// fold (with a fixed minuend for subtraction), or a leaf exchange along an XOR
/// chain. Compare leaf multiplicities at every partial, so an unchanged prefix
/// and the certified root keep their facts. An unchanged instruction inside a
/// changed prefix still depends on the preceding partial.
pub(crate) fn invalidate_reassociated_partials(
    before: &selected_instructions::SelectedBlocks,
    function: &SelectedFunction,
    ranges: &mut SelectedValueRanges,
) {
    let mut differences = vec![0i32; function.virtual_registers.len()];
    let mut invalid = vec![false; function.virtual_registers.len()];
    debug_assert_eq!(before.len(), function.blocks.len());
    for (original, rewritten) in before.iter().zip(&function.blocks) {
        if std::ptr::eq(original, rewritten) {
            continue;
        }
        debug_assert_eq!(original.instructions.len(), rewritten.instructions.len());
        let mut fold_kind = None;
        let mut different_inputs = 0usize;
        for (old, new) in original.instructions.iter().zip(&rewritten.instructions) {
            if old.operands != new.operands {
                fold_kind = Some(new.kind);
                let removed = old.vreg_uses().map(|register| (register, -1));
                let added = new.vreg_uses().map(|register| (register, 1));
                for (register, delta) in removed.chain(added) {
                    let count = &mut differences[register.0 as usize];
                    different_inputs += usize::from(*count == 0);
                    *count += delta;
                    different_inputs -= usize::from(*count == 0);
                }
            }
            // Copies and shifts interleaved with a feedback XOR chain do
            // not consume its private intermediates.
            if different_inputs != 0 && fold_kind == Some(new.kind) {
                for result in new.vreg_defs() {
                    invalid[result.0 as usize] = true;
                }
            }
        }
        debug_assert_eq!(different_inputs, 0);
    }
    ranges.remap_registers(|register| (!invalid[register.0 as usize]).then_some(register));
}

#[test]
fn reassociation_retires_changed_partials_but_keeps_the_fold_result() {
    use crate::pressure_order::{Mode, apply_with_capacity, tests::example};
    use operation_evidence::value_ranges::ValueRange;
    use selected_instructions::{
        SelectedBlockId, VirtualRegisterId, verify_selected_function_value_ranges,
    };

    let leaf = VirtualRegisterId(1);
    let first = VirtualRegisterId(8);
    let middle = VirtualRegisterId(9);
    let root = VirtualRegisterId(10);
    let interval = ValueRange::new(0, 63).unwrap();
    let refined = ValueRange::new(0, 7).unwrap();
    for (order, expected_middle) in [([0, 3, 2, 1], None), ([0, 2, 1, 3], Some(refined))] {
        let mut function = example(target::NativeTarget::linux_x64(), order);
        let before = function.blocks.clone();
        let mut ranges = SelectedValueRanges {
            register_ranges: Arc::from(
                [leaf, first, middle, root].map(|register| (register, interval)),
            ),
            block_offsets: Arc::from([0, 2]),
            block_entries: Arc::from([(middle, refined), (root, refined)]),
        };
        let changed = apply_with_capacity(
            std::slice::from_mut(&mut function),
            Mode {
                schedule: false,
                reassociate: true,
            },
            optimization_core::OptimizationWorkBudget::new(4096, 8, 4096, 8, 1).unwrap(),
            |_| None,
        );
        assert_eq!(changed, [function.machine]);
        invalidate_reassociated_partials(&before, &function, &mut ranges);
        verify_selected_function_value_ranges(&function, &ranges).unwrap();
        assert_eq!(ranges.register_range(leaf), Some(interval));
        assert_eq!(ranges.register_range(first), None);
        assert_eq!(
            ranges.range_at_block(middle, SelectedBlockId(0)),
            expected_middle
        );
        assert_eq!(
            ranges.range_at_block(root, SelectedBlockId(0)),
            Some(refined)
        );
        assert_eq!(ranges.register_range(root), Some(interval));
    }
}
