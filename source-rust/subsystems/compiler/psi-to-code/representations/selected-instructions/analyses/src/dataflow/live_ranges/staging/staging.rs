// Anchor for staging validated live ranges onto an optimized selected program.
//
// `StagedOptimizedLiveRanges` binds a `StagedOptimizedLiveness` carrier, its
// `ValidatedLiveRanges`, and a `StagedOptimizedLiveRangeCustodyReceipt` derived from
// the liveness custody core. Callers either compute fresh ranges with
// `stage_optimized_live_ranges` or reuse ranges already validated by a rewrite pass
// via `admit_optimized_live_ranges`, which checks `Arc::ptr_eq` (falling back to value
// equality) on both `ranges` and `liveness` against the staged `SelectedInstructionPlan`
// before issuing the receipt.

mod compute;

use crate::{
    LiveRangeError, LivenessError, OptimizedLivenessCustodyError, SelectedOptimizationInput,
    SelectedProgramView, StagedOptimizedLiveness, ValidatedLiveRanges, ValidatedLiveness,
    admit_optimized_liveness,
};
use optimization_core::{
    OptimizationSelectionIdentity, OptimizationSelections, OptimizationUnitIdentity,
    OptimizationWorkBudget,
};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::SelectedProgram;
use selected_instructions::StagedOptimizedCustodyCore;
use semantic_vocabulary::{MachineId, WorkScheduleIdentity};
use terminal_psi::TerminalPsiIdentity;

/// Stage live ranges a rewrite already validated for `liveness`' program,
/// without computing them again. They must name that program; liveness is
/// a function of the program alone, so naming it names the liveness too.
pub fn admit_optimized_live_ranges(
    liveness: StagedOptimizedLiveness,
    ranges: ValidatedLiveRanges,
) -> Result<StagedOptimizedLiveRanges, OptimizedLiveRangeCustodyError> {
    let selected_plan = &liveness.selected().plan;
    if (!std::sync::Arc::ptr_eq(&ranges.plan().selected, selected_plan)
        && *ranges.plan().selected != **selected_plan)
        || (!std::sync::Arc::ptr_eq(&liveness.liveness().plan().selected, selected_plan)
            && *liveness.liveness().plan().selected != **selected_plan)
    {
        return Err(OptimizedLiveRangeCustodyError::AnalysisMismatch);
    }
    let custody = StagedOptimizedLiveRangeCustodyReceipt {
        core: liveness.custody().core(),
    };
    Ok(StagedOptimizedLiveRanges {
        liveness,
        ranges,
        custody,
        compact_flows: None,
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompactLiveRangeStageError {
    Liveness(OptimizedLivenessCustodyError),
    LiveRanges(OptimizedLiveRangeCustodyError),
}

failed_display!(
    CompactLiveRangeStageError,
    "compact optimized live-range staging failed"
);

pub fn stage_optimized_live_ranges(
    liveness: StagedOptimizedLiveness,
) -> Result<StagedOptimizedLiveRanges, OptimizedLiveRangeCustodyError> {
    let ranges = compute::compute_live_ranges(&liveness)?;
    let custody = StagedOptimizedLiveRangeCustodyReceipt {
        core: liveness.custody().core(),
    };
    Ok(StagedOptimizedLiveRanges {
        liveness,
        ranges,
        custody,
        compact_flows: None,
    })
}

/// Retained compact `FunctionFlow` snapshots produced by
/// `stage_optimized_live_ranges_compact` so downstream fixed-occurrence
/// materialization can reuse block-boundary liveness without re-running dataflow.
#[derive(Clone)]
pub struct CompactFlows(std::sync::Arc<[std::sync::Arc<crate::liveness::compute::FunctionFlow>]>);

impl std::fmt::Debug for CompactFlows {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("CompactFlows")
            .field("functions", &self.0.len())
            .finish()
    }
}

impl CompactFlows {
    #[inline]
    pub(crate) fn get(&self, index: usize) -> Option<&crate::liveness::compute::FunctionFlow> {
        self.0.get(index).map(std::sync::Arc::as_ref)
    }

    pub(crate) fn into_snapshot(self) -> selected_analysis_facts::CompactFlowSnapshot {
        selected_analysis_facts::CompactFlowSnapshot::new(std::sync::Arc::new(self.0))
    }

    pub(crate) fn from_snapshot(
        snapshot: selected_analysis_facts::CompactFlowSnapshot,
    ) -> Option<Self> {
        snapshot
            .downcast::<std::sync::Arc<[std::sync::Arc<crate::liveness::compute::FunctionFlow>]>>()
            .map(|flows| Self(std::sync::Arc::clone(&flows)))
    }
}

/// Compute and stage validated live ranges directly from compact bitset
/// liveness flow, skipping full per-block `FunctionLiveness` materialization
/// when downstream stages do not need retained liveness replay evidence.
pub fn stage_optimized_live_ranges_compact<
    Workers: optimization_core::function_ranges::FunctionRanges,
>(
    selected: SelectedOptimizationInput,
) -> Result<StagedOptimizedLiveRanges, CompactLiveRangeStageError> {
    let selected_view = selected.selected();
    let plan = selected_view.selected_plan();
    if plan.work_schedule != selected_view.work_schedule_identity() {
        return Err(CompactLiveRangeStageError::Liveness(
            OptimizedLivenessCustodyError::Analysis(LivenessError::RootMismatch),
        ));
    }
    let function_count = plan.functions.len();
    let compute_one = |scratches: &mut (
        crate::liveness::compute::FlowScratch,
        crate::live_ranges::compute::FromFlowScratch,
    ),
                       function_index: usize|
     -> Result<
        (
            std::sync::Arc<selected_instructions::FunctionLiveness>,
            std::sync::Arc<selected_instructions::FunctionLiveRanges>,
            std::sync::Arc<crate::liveness::compute::FunctionFlow>,
        ),
        CompactLiveRangeStageError,
    > {
        let function = &plan.functions[function_index];
        let abi = plan.contracts.function_abi(function.machine);
        let (flow_scratch, from_flow_scratch) = scratches;
        let mut flow = flow_scratch.take_flow();
        crate::liveness::compute::compute_function_flow_compact_into(
            &mut flow,
            function_index,
            function,
            None,
            flow_scratch,
        )
        .map_err(|error| {
            CompactLiveRangeStageError::Liveness(OptimizedLivenessCustodyError::Analysis(error))
        })?;
        let ranges = from_flow_scratch
            .compute_function(function_index, function, &flow, abi)
            .map_err(|error| {
                CompactLiveRangeStageError::LiveRanges(OptimizedLiveRangeCustodyError::Analysis(
                    error,
                ))
            })?;
        let placeholder = selected_instructions::FunctionLiveness {
            machine: function.machine,
            entry_definitions: Vec::new(),
            operand_positions: arena::Arena::new(),
            blocks: Vec::new(),
        };
        Ok((
            std::sync::Arc::new(placeholder),
            std::sync::Arc::new(ranges),
            std::sync::Arc::new(flow),
        ))
    };
    let computed =
        optimization_core::function_ranges::map_ranges::<Workers, _>(function_count, |range| {
            let mut scratches = (
                crate::liveness::compute::FlowScratch::default(),
                crate::live_ranges::compute::FromFlowScratch::default(),
            );
            range
                .map(|index| compute_one(&mut scratches, index))
                .collect::<Result<Vec<_>, _>>()
        });
    let mut liveness_functions = Vec::with_capacity(function_count);
    let mut range_functions = Vec::with_capacity(function_count);
    let mut flow_functions = Vec::with_capacity(function_count);
    for part in computed {
        for (function_liveness, function_ranges, function_flow) in part? {
            liveness_functions.push(function_liveness);
            range_functions.push(function_ranges);
            flow_functions.push(function_flow);
        }
    }
    let shared_plan = selected_view.shared_selected_plan();
    let optimization_unit = selected_view.optimization_unit_identity();
    let work_schedule = selected_view.work_schedule_identity();
    let target = plan.target;
    let liveness =
        crate::liveness::validate::admit_validated_liveness(selected_instructions::LivenessPlan {
            selected: std::sync::Arc::clone(&shared_plan),
            optimization_unit,
            work_schedule,
            target,
            functions: liveness_functions,
        });
    let ranges = crate::live_ranges::validate::admit(
        selected_instructions::LiveRangePlan {
            selected: shared_plan,
            optimization_unit,
            work_schedule,
            target,
            functions: range_functions,
        },
        &[],
        &[],
    );
    let staged_liveness = admit_optimized_liveness(selected, liveness)
        .map_err(CompactLiveRangeStageError::Liveness)?;
    let mut staged = admit_optimized_live_ranges(staged_liveness, ranges)
        .map_err(CompactLiveRangeStageError::LiveRanges)?;
    staged.compact_flows = Some(CompactFlows(flow_functions.into()));
    Ok(staged)
}

#[derive(Debug)]
pub struct StagedOptimizedLiveRanges {
    liveness: StagedOptimizedLiveness,
    ranges: ValidatedLiveRanges,
    custody: StagedOptimizedLiveRangeCustodyReceipt,
    compact_flows: Option<CompactFlows>,
}

impl StagedOptimizedLiveRanges {
    /// Drop retained live ranges and upstream liveness.
    pub fn parallel_drop(self) {
        let Self {
            liveness,
            ranges,
            compact_flows,
            ..
        } = self;
        drop(compact_flows);
        drop(ranges);
        drop(liveness);
    }

    pub(crate) fn into_parts_with_flows(
        self,
    ) -> (
        StagedOptimizedLiveness,
        ValidatedLiveRanges,
        Option<CompactFlows>,
    ) {
        (self.liveness, self.ranges, self.compact_flows)
    }
    pub(crate) fn from_published_with_flows(
        liveness: StagedOptimizedLiveness,
        ranges: ValidatedLiveRanges,
        compact_flows: Option<CompactFlows>,
    ) -> Self {
        let custody = StagedOptimizedLiveRangeCustodyReceipt {
            core: liveness.custody().core(),
        };
        Self {
            liveness,
            ranges,
            custody,
            compact_flows,
        }
    }
    staged_producer_accessors!(
        liveness; liveness, selected, record, register_environment, selections, budget_per_pass
    );

    pub const fn ranges(&self) -> &ValidatedLiveRanges {
        &self.ranges
    }

    pub fn compact_flows(&self) -> Option<&CompactFlows> {
        self.compact_flows.as_ref()
    }

    receipt_accessor_rows!(ref StagedOptimizedLiveRanges {
        custody: StagedOptimizedLiveRangeCustodyReceipt,
    });
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StagedOptimizedLiveRangeCustodyReceipt {
    core: StagedOptimizedCustodyCore,
}

impl StagedOptimizedLiveRangeCustodyReceipt {
    selected_instructions::staging_custody_core_accessors!();
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizedLiveRangeCustodyError {
    Analysis(LiveRangeError),
    /// Admitted live ranges or liveness name another program.
    AnalysisMismatch,
}

failed_display!(
    OptimizedLiveRangeCustodyError,
    "optimized live-range staging failed"
);
