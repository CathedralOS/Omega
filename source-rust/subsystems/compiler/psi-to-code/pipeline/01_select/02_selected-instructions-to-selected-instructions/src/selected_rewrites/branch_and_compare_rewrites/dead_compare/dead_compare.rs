// Removal of dead, redundant, and value-equivalent scalar compare instructions
// (`CompareI64`, `CompareI64Immediate`, `CompareI64Zero`).
// `remove_dead_compare` deletes a canonical compare after `admission::admit`
// proves via forward CFG reachability (`audit_dead_unit`) that every flag unit
// it defines or clobbers is killed before any implicit use, shifts any
// following `boundary_settlements` indices in the block, invalidates selected
// value ranges for that machine, and seals a `ValidatedDeadCompare` receipt.
// The `redundant` and `equivalent` submodules share `admission::admit_shadowed_compare`
// and `admission::remove_compare` to delete compares whose flags are already
// established by reaching earlier compares along unmodified register paths.
//
// Scope boundary: only removes pure flag-writing scalar compares with no
// explicit `Def` operands, call contracts, memory accesses, or register origins
// referencing the compare instruction.

pub(crate) mod admission;
#[path = "equivalent/equivalent.rs"]
pub(crate) mod equivalent;
#[path = "redundant/redundant.rs"]
pub(crate) mod redundant;
pub(crate) fn remove_dead_compare(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    compare: SelectedInstructionId,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
) -> Result<ValidatedDeadCompare, DeadCompareError> {
    let admitted = admission::admit(source, function_index, compare, environment, budget)?;
    let mut proposed = source.selected_plan().clone();
    admission::apply(
        &admitted,
        &mut proposed.functions[function_index],
        |error| error,
    )?;
    let changed_machine = proposed.functions[function_index].machine;
    crate::selected_rewrites::rewrites::invalidate_selected_value_ranges(
        &mut proposed,
        &[changed_machine],
    );
    Ok(
        sealed!(ValidatedDeadCompare, DeadCompareReceipt, source, proposed, function_index: function_index, compare: compare),
    )
}

pub(crate) fn measured_steps(
    plan: &SelectedInstructionPlan,
    function: &SelectedFunction,
    units: usize,
) -> Result<u64, DeadCompareError> {
    let function_scan = crate::selected_rewrites::rewrites::function_scan(function)
        .ok_or(DeadCompareError::IdentityOverflow)?;
    let edge_count = function
        .blocks
        .iter()
        .map(|block| terminator_successors(&block.terminator).len())
        .sum::<usize>();
    let dead_audit = units
        .checked_mul(
            function_scan
                .checked_mul(2)
                .and_then(|scan| scan.checked_add(edge_count))
                .ok_or(DeadCompareError::IdentityOverflow)?,
        )
        .ok_or(DeadCompareError::IdentityOverflow)?;
    let steps = crate::selected_rewrites::rewrites::rewrite_scan(plan, function)
        .and_then(|total| {
            total
                .checked_add(function_scan)?
                .checked_add(function.virtual_registers.len())?
                .checked_add(function.calls.len())?
                .checked_add(function.memory_accesses.len())
        })
        .and_then(|total| total.checked_add(dead_audit))
        .ok_or(DeadCompareError::IdentityOverflow)?;
    u64::try_from(steps).map_err(|_| DeadCompareError::IdentityOverflow)
}

use std::sync::Arc;

use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::{SelectedFunction, SelectedInstructionId, SelectedInstructionPlan};
use semantic_vocabulary::WorkScheduleIdentity;

use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::rewrites::block_edges::terminator_successors;
use crate::selected_rewrites::rewrites::sealed;

pub(crate) use equivalent::{
    EquivalentCompareError, ValidatedEquivalentCompare, remove_equivalent_compare,
};
pub(crate) use redundant::{
    RedundantCompareError, ValidatedRedundantCompare, remove_redundant_compare,
};

validated_transformed_receipt!(ValidatedDeadCompare, DeadCompareReceipt);

rewrite_receipt!(DeadCompareReceipt {
    function_index: usize,
    compare: SelectedInstructionId,
});

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DeadCompareError {
    SourceMismatch,
    UnsupportedInstruction,
    UnsupportedUse,
    ConstraintMismatch,
    WorkBudgetExceeded,
    IdentityOverflow,
    ReplayMismatch,
}

failed_display!(DeadCompareError, "invalid dead-compare removal");
