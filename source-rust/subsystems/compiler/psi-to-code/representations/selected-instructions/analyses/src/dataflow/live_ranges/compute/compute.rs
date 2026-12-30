// Entry point for building a `LiveRangePlan` from validated liveness and selected instructions.
//
// Each function is compiled independently: `compute_function` pairs a `SelectedFunction`,
// its `FunctionLiveness`, and its `FunctionAbiContract` to derive block point domains
// (`fragments`), virtual-register intervals and occurrences (`function`, `fragments`),
// architectural-unit intervals (`architectural_units`), early-clobber and tied-operand
// constraints (`constraints`), copy affinities and consecutive-register tuples
// (`copy_affinities`), edge register transfers (`edge_transfers`), and the virtual
// interference graph (`interference`). Functions are computed sequentially to keep
// single-core locality and zero thread-pool overhead.
//
// `from_flow` and `scalar` provide sibling fast paths that construct live ranges directly
// from compact dataflow state without materializing full `FunctionLiveness` first.

mod architectural_units;
mod constraints;
mod copy_affinities;
mod edge_transfers;
mod fragments;
mod from_flow;
mod function;
mod interference;
pub mod scalar;

use std::sync::Arc;

use crate::{LiveRangeError, ValidatedLiveness};
use register_model::{RegisterOperandAccess, RegisterUnitId};
use selected_instructions::SelectedBlockId;
use selected_instructions::{
    ArchitecturalUnitAction, ArchitecturalUnitActionKind, ArchitecturalUnitLiveRange,
    BlockLiveness, BlockPointDomain, DistinctUseDefTie, EarlyClobberConstraint, EarlyClobberUse,
    FunctionLiveRanges, LiveRangeEdgeConnector, LiveRangeFragment, LiveRangePlan, LiveRangePoint,
    LiveRangeSlice, LivenessPosition, VirtualFixedConstraint, VirtualFixedConstraintSite,
    VirtualInterference, VirtualInterferences, VirtualLiveRange, VirtualOccurrence,
};

use architectural_units::architectural_units;
pub(crate) use constraints::{derive_early_clobbers, derive_tied_pairs};
use fragments::{
    after_point, before_point, block_domain, connector, operand_point, register_fragments,
};
pub use from_flow::FromFlowScratch;
#[cfg(test)]
pub(crate) use from_flow::compute_function_from_flow;
pub(crate) use function::{LiveRangesScratch, compute_function};
pub use interference::InterferenceView;
use interference::{CopyEquivalenceInputs, InterferenceScratch};

pub(crate) fn compute_terminal_live_ranges(
    selected: &impl crate::SelectedProgramView,
    liveness: &ValidatedLiveness,
) -> Result<LiveRangePlan, LiveRangeError> {
    let selected_plan = selected.selected_plan();
    let live_functions = &liveness.plan().functions;
    let count = selected_plan.functions.len().min(live_functions.len());
    let mut scratch = LiveRangesScratch::default();
    let mut functions = Vec::with_capacity(count);
    for index in 0..count {
        let function = &selected_plan.functions[index];
        let live = &live_functions[index];
        let abi = selected_plan.contracts.function_abi(function.machine);
        functions.push(Arc::new(compute_function(
            index,
            function,
            live,
            abi,
            &mut scratch,
        )?));
    }
    Ok(LiveRangePlan {
        selected: selected.shared_selected_plan(),
        optimization_unit: selected.optimization_unit_identity(),
        work_schedule: selected.work_schedule_identity(),
        target: selected.selected_plan().target,
        functions,
    })
}
