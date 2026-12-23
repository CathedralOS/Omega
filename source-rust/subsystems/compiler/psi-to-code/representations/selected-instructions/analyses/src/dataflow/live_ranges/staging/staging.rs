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
    })
}

/// Compute and stage validated live ranges directly from compact bitset
/// liveness flow, skipping full per-block `FunctionLiveness` materialization
/// when downstream stages do not need retained liveness replay evidence.
pub fn stage_optimized_live_ranges_compact(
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
        ),
        CompactLiveRangeStageError,
    > {
        let function = &plan.functions[function_index];
        let abi = plan.contracts.function_abi(function.machine);
        let (flow_scratch, from_flow_scratch) = scratches;
        let flow = crate::liveness::compute::compute_function_flow_compact_with_scratch(
            function_index,
            function,
            flow_scratch,
        )
        .map_err(|error| {
            CompactLiveRangeStageError::Liveness(OptimizedLivenessCustodyError::Analysis(error))
        })?;
        let ranges = crate::live_ranges::compute::compute_function_from_flow_with_scratch(
            function_index,
            function,
            &flow,
            abi,
            from_flow_scratch,
        )
        .map_err(|error| {
            CompactLiveRangeStageError::LiveRanges(OptimizedLiveRangeCustodyError::Analysis(error))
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
        ))
    };
    let computed: Vec<_> = if function_count > 1 && worker_budget::current_workers() > 1 {
        use worker_budget::prelude::*;
        let mut order: Vec<usize> = (0..function_count).collect();
        order.sort_unstable_by(|&left, &right| {
            let left_function = &plan.functions[left];
            let right_function = &plan.functions[right];
            (
                right_function.virtual_registers.len(),
                right_function.blocks.len(),
                left,
            )
                .cmp(&(
                    left_function.virtual_registers.len(),
                    left_function.blocks.len(),
                    right,
                ))
        });
        let mut indexed: Vec<_> = order
            .into_par_iter()
            .with_max_len(1)
            .map_init(
                || {
                    (
                        crate::liveness::compute::FlowScratch::default(),
                        crate::live_ranges::compute::FromFlowScratch::default(),
                    )
                },
                |scratches, function_index| {
                    (function_index, compute_one(scratches, function_index))
                },
            )
            .collect();
        indexed.sort_unstable_by_key(|(function_index, _)| *function_index);
        indexed.into_iter().map(|(_, result)| result).collect()
    } else {
        let mut scratches = (
            crate::liveness::compute::FlowScratch::default(),
            crate::live_ranges::compute::FromFlowScratch::default(),
        );
        (0..function_count)
            .map(|function_index| compute_one(&mut scratches, function_index))
            .collect()
    };
    let mut liveness_functions = Vec::with_capacity(function_count);
    let mut range_functions = Vec::with_capacity(function_count);
    for result in computed {
        let (function_liveness, function_ranges) = result?;
        liveness_functions.push(function_liveness);
        range_functions.push(function_ranges);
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
    admit_optimized_live_ranges(staged_liveness, ranges)
        .map_err(CompactLiveRangeStageError::LiveRanges)
}

#[derive(Debug)]
pub struct StagedOptimizedLiveRanges {
    liveness: StagedOptimizedLiveness,
    ranges: ValidatedLiveRanges,
    custody: StagedOptimizedLiveRangeCustodyReceipt,
}

impl StagedOptimizedLiveRanges {
    /// Drop retained live ranges and upstream liveness in parallel.
    pub fn parallel_drop(self) {
        let Self {
            liveness, ranges, ..
        } = self;
        if worker_budget::current_workers() <= 1 {
            drop(ranges);
            drop(liveness);
            return;
        }
        use worker_budget::prelude::*;
        let range_functions = ranges.into_drop_functions();
        let (selected, liveness) = liveness.into_parts();
        let liveness_functions = liveness.into_drop_functions();
        let selected_entries = std::sync::Arc::try_unwrap(selected.program.plan)
            .ok()
            .map(|mut plan| plan.functions.take_owned_entries());
        worker_budget::join(
            || {
                worker_budget::join(
                    || {
                        if let Some(functions) = range_functions {
                            functions.into_par_iter().for_each(drop);
                        }
                    },
                    || {
                        if let Some(functions) = liveness_functions {
                            functions.into_par_iter().for_each(drop);
                        }
                    },
                );
            },
            || {
                worker_budget::join(
                    || {
                        if let Some(entries) = selected_entries {
                            entries.into_par_iter().for_each(drop);
                        }
                    },
                    || {
                        drop(selected.register_environment);
                        drop(selected.record);
                    },
                );
            },
        );
    }

    pub(crate) fn into_parts(self) -> (StagedOptimizedLiveness, ValidatedLiveRanges) {
        (self.liveness, self.ranges)
    }
    pub(crate) fn from_published(
        liveness: StagedOptimizedLiveness,
        ranges: ValidatedLiveRanges,
    ) -> Self {
        let custody = StagedOptimizedLiveRangeCustodyReceipt {
            core: liveness.custody().core(),
        };
        Self {
            liveness,
            ranges,
            custody,
        }
    }
    staged_producer_accessors!(
        liveness; liveness, selected, record, register_environment, selections, budget_per_pass
    );

    pub const fn ranges(&self) -> &ValidatedLiveRanges {
        &self.ranges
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
