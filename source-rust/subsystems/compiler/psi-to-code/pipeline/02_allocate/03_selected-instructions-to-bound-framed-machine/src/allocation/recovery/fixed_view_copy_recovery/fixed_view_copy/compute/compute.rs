// We drive fixed-view copy materialization across all functions in a
// `SelectedProgram`. After validating that all upstream analysis roots agree
// (`preflight::validate_roots`), we derive canonical boundary evidence from
// split requirements and segment homes, check combined work usage against the
// pass budget, and then rewrite each function via either shared source-exit
// copies (`source_exit::build_source_exit_copies`) or per-site copies
// (`site::build_site_copies`) according to `FixedViewCopyPolicy`.

pub(crate) mod apply;
pub(crate) mod preflight;
pub(crate) mod site;
pub(crate) mod source_exit;

use optimization_core::{OptimizationWorkBudget, OptimizationWorkUsage};
use register_model::{
    PreparedRegisterConstraintCatalog, RegisterInstructionConstraint, RegisterOperandAccess,
    TargetRegisterEnvironmentConstraintKeys, TargetRegisterEnvironmentIdentity,
    ValidatedPhysicalRegisterModel, ValidatedRegisterReservationProfile,
    target_register_environment_identity,
};
use selected_instructions::SelectedProgram;
use selected_instructions::{
    SelectedInstructionId, SelectedTerminator, VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::ScalarType;

use crate::allocation::{
    FixedViewCopy, FixedViewCopyDestination, FixedViewCopyError, FixedViewCopyPlan,
    FixedViewCopyPolicy, ValidatedAllocationLegality, ValidatedFixedPrecoloredSegmentHomes,
    ValidatedFixedPrecoloredSplitRequirements, ValidatedLiveRanges,
};
use selected_instructions::VirtualFixedConstraintSite;

use preflight::{copy_row, next_instruction_id, next_register_id, validate_roots, work_usage};
use site::build_site_copies;
use source_exit::build_source_exit_copies;

pub(super) fn insert_unique_sorted<T: Ord>(values: &mut Vec<T>, value: T) -> bool {
    if values.last().is_none_or(|last| *last < value) {
        values.push(value);
        return true;
    }
    match values.binary_search(&value) {
        Ok(_) => false,
        Err(index) => {
            values.insert(index, value);
            true
        }
    }
}

pub(crate) fn compute_terminal_fixed_view_copies(
    selected: &SelectedProgram,
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    requirements: &ValidatedFixedPrecoloredSplitRequirements,
    homes: &ValidatedFixedPrecoloredSegmentHomes,
    register_environment: TargetRegisterEnvironmentIdentity,
    physical: &ValidatedPhysicalRegisterModel,
    constraints: &PreparedRegisterConstraintCatalog,
    reservations: &ValidatedRegisterReservationProfile,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
    policy: FixedViewCopyPolicy,
    budget: OptimizationWorkBudget,
) -> Result<FixedViewCopyPlan, FixedViewCopyError> {
    validate_roots(
        selected,
        ranges,
        legality,
        register_environment,
        physical,
        constraints,
        reservations,
        selected_keys,
    )?;
    let evidence = super::evidence::derive_positionally(ranges, legality, requirements, homes)?;
    let copy_row = copy_row(constraints, selected_keys)?;
    let usage = super::work::combined_usage(
        evidence.usage,
        work_usage(selected, &evidence.boundaries, policy)?,
    )?;
    crate::allocation::work_accounting::admit(usage, budget, |required, budget| {
        FixedViewCopyError::BudgetExceeded { required, budget }
    })?;

    let mut transformed = selected.plan().clone();
    let mut copies = Vec::new();
    let mut boundary_cursor = 0usize;
    let mut boundaries = Vec::new();
    // `evidence.boundaries` is sorted by `(function, virtual_register, block, destination_segment)`,
    // so a single forward cursor partitions each function's slice in O(n) total time.
    for (function_index, source_function) in selected.plan().functions.iter().enumerate() {
        while boundary_cursor < evidence.boundaries.len()
            && evidence.boundaries[boundary_cursor].function < function_index
        {
            boundary_cursor += 1;
        }
        let start = boundary_cursor;
        while boundary_cursor < evidence.boundaries.len()
            && evidence.boundaries[boundary_cursor].function == function_index
        {
            boundary_cursor += 1;
        }
        let next_instruction = next_instruction_id(function_index, source_function)?;
        let next_register = next_register_id(function_index, source_function)?;
        if start == boundary_cursor {
            continue;
        }
        boundaries.clear();
        boundaries.extend(evidence.boundaries[start..boundary_cursor].iter());
        if matches!(
            policy,
            FixedViewCopyPolicy::SharedEntryAfterCompareBeforeBranchV1
                | FixedViewCopyPolicy::SharedSourceExitBeforeFixedUseV1
        ) {
            copies.extend(build_source_exit_copies(
                function_index,
                source_function,
                &boundaries,
                &mut transformed.functions[function_index],
                copy_row,
                selected_keys.copy_i64,
                policy,
                next_instruction,
                next_register,
            )?);
            continue;
        }
        let leaf_local = policy == FixedViewCopyPolicy::LeafLocalBeforeFixedUseV1;
        copies.extend(build_site_copies(
            function_index,
            source_function,
            &boundaries,
            &mut transformed.functions[function_index],
            copy_row,
            selected_keys.copy_i64,
            leaf_local,
            next_instruction,
            next_register,
        )?);
    }

    Ok(FixedViewCopyPlan {
        source_selected: selected.shared_plan(),
        register_environment,
        allocator_availability: legality.receipt().allocator_availability(),
        policy,
        budget,
        usage,
        copies,
        transformed: transformed.into(),
    })
}
