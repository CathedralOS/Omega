mod architectural_units;
mod constraints;
mod copy_affinities;
mod edge_transfers;
mod fragments;
mod from_flow;
mod function;
mod interference;

#[cfg(test)]
use std::collections::BTreeSet;
use std::sync::Arc;

use crate::{LiveRangeError, ValidatedLiveness};
use register_model::{RegisterOperandAccess, RegisterUnitId};
use selected_instructions::SelectedBlockId;
use selected_instructions::{
    ArchitecturalUnitAction, ArchitecturalUnitActionKind, ArchitecturalUnitLiveRange,
    BlockLiveness, BlockPointDomain, DistinctUseDefTie, EarlyClobberConstraint, EarlyClobberUse,
    FunctionLiveRanges, LiveRangeEdgeConnector, LiveRangeFragment, LiveRangePlan, LiveRangePoint,
    LivenessPosition, VirtualFixedConstraint, VirtualFixedConstraintSite, VirtualInterference,
    VirtualInterferences, VirtualLiveRange, VirtualOccurrence,
};

use architectural_units::architectural_units;
pub(crate) use constraints::{derive_early_clobbers, derive_tied_pairs};
use fragments::{
    after_point, before_point, block_domain, connector, operand_point, register_fragments,
};
pub(crate) use from_flow::compute_function_from_flow;
pub(crate) use function::compute_function;
use interference::interference_with_domains;

pub(crate) fn compute_terminal_live_ranges(
    selected: &impl crate::SelectedProgramView,
    liveness: &ValidatedLiveness,
) -> Result<LiveRangePlan, LiveRangeError> {
    let selected_plan = selected.selected_plan();
    let live_functions = &liveness.plan().functions;
    let count = selected_plan.functions.len().min(live_functions.len());
    let compute_one = |index: usize| {
        let function = &selected_plan.functions[index];
        let live = &live_functions[index];
        let abi = selected_plan.contracts.function_abi(function.machine);
        compute_function(index, function, live, abi).map(Arc::new)
    };
    let functions = if worker_budget::current_workers() > 1 && count >= 2 {
        use worker_budget::prelude::*;
        (0..count)
            .into_par_iter()
            .map(compute_one)
            .collect::<Result<Vec<_>, _>>()?
    } else {
        (0..count).map(compute_one).collect::<Result<Vec<_>, _>>()?
    };
    Ok(LiveRangePlan {
        selected: selected.shared_selected_plan(),
        optimization_unit: selected.optimization_unit_identity(),
        work_schedule: selected.work_schedule_identity(),
        target: selected.selected_plan().target,
        functions,
    })
}
