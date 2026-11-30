/*
Selected optimization runs the requested structural rewrites and catalog slice,
then publishes the current instructions and completed analyses as `SelectedBody`.
An identity run publishes liveness and live ranges; a catalog slice also publishes
its allocation legality. The native driver keeps optional `SelectedOptimizationReplay`
evidence separately. Its validator re-executes the producer to check determinism
and checks that the allocation history names this run; it does not independently
establish the correctness of every rewrite.
*/

pub(crate) mod optimization_output;

use crate::selected_rewrites::structural_rewrites::{is_structural, run_structural_rewrites};
use crate::selected_rewrites::{
    SELECTED_STAGE_RULE_CATALOG, SelectedInstructionOptimizationError,
    SelectedInstructionOptimizationOutput, SelectedOptimizationInput, SelectedProgramView,
    SelectedStageRuleRows, run_pre_allocation_optimizations, run_selected_lowering_optimizations,
    stage_optimized_live_ranges, stage_optimized_liveness,
};
use optimization_core::{OptimizationExecutionPhase, OptimizationSelections};
use optimization_output::CompletedRun;
use selected_instruction_analyses::{
    AllocatorAvailabilityRequirement, SelectedOptimizationRecord, SelectedProgramRef,
    StagedOptimizedAllocationLegality, ValidatedAllocationLegality, ValidatedLiveRanges,
    ValidatedLiveness, admit_optimized_allocation_legality, admit_optimized_live_ranges,
    admit_optimized_liveness, publish_legality, publish_live_ranges,
    stage_optimized_allocation_legality,
};
use selected_instructions::SelectedProgram;

/// A caller must supply the result issued by instruction selection.
///
/// ```compile_fail,E0308
/// fn bypass(bare: selected_instruction_analyses::SelectedOptimizationInput) {
///     let _ = selected_instructions_to_selected_instructions::optimize_selected_instructions(bare);
/// }
/// ```
///
/// ```compile_fail,E0308
/// fn bypass_parts(parts: selected_instruction_body::SelectedInstructionParts) {
///     let _ = selected_instructions_to_selected_instructions::optimize_selected_instructions(parts);
/// }
/// ```
pub fn optimize_selected_instructions(
    selected: selected_instruction_body::SelectedInstructionBody,
) -> Result<SelectedInstructionOptimizationOutput, SelectedInstructionOptimizationError> {
    let selected_instruction_body::SelectedInstructionParts {
        body,
        program,
        custody,
        register_environment,
        selections,
        budget_per_pass,
    } = selected.into_parts();
    let structural = run_structural_rewrites(&program, custody, &register_environment, &selections)
        .map_err(SelectedInstructionOptimizationError::StructuralRewrite)?;
    let (program, record) = match &structural {
        Some(run) => (
            run.output_program(&program),
            SelectedOptimizationRecord {
                selected_lowering_output: Some(std::sync::Arc::clone(run.output())),
                ..SelectedOptimizationRecord::default()
            },
        ),
        None => (program, SelectedOptimizationRecord::default()),
    };
    let input = SelectedOptimizationInput {
        program,
        custody,
        register_environment,
        selections,
        budget_per_pass,
        record,
    };
    let liveness =
        stage_optimized_liveness(input).map_err(SelectedInstructionOptimizationError::Liveness)?;
    let ranges = stage_optimized_live_ranges(liveness)
        .map_err(SelectedInstructionOptimizationError::LiveRanges)?;
    let selections = ranges.selections();
    if !has_executed_selections(selections) {
        return Ok(SelectedInstructionOptimizationOutput::new(
            body,
            publish_live_ranges(ranges),
            None,
            structural,
        ));
    }
    if unexecutable_catalog_composition(selections).is_some() {
        return Err(SelectedInstructionOptimizationError::UnsupportedComposition);
    }
    let mut executed = executed_slice_phases().filter(|phase| slice_selected(selections, *phase));
    let phase = executed
        .next()
        .expect("executed selections exist past the identity check");
    if executed.next().is_some() {
        return Err(SelectedInstructionOptimizationError::UnsupportedComposition);
    }
    let availability = match phase {
        OptimizationExecutionPhase::PreAllocation => {
            AllocatorAvailabilityRequirement::AllEnvironmentAllocatableViews
        }
        OptimizationExecutionPhase::SelectedLowering => {
            AllocatorAvailabilityRequirement::FramelessLeafCallerSavedViews
        }
        _ => return Err(SelectedInstructionOptimizationError::UnsupportedComposition),
    };
    let legality = stage_optimized_allocation_legality(ranges, availability)
        .map_err(SelectedInstructionOptimizationError::Legality)?;
    let run = match phase {
        OptimizationExecutionPhase::SelectedLowering => CompletedRun::SelectedLowering(
            run_selected_lowering_optimizations(legality)
                .map_err(SelectedInstructionOptimizationError::Rewrite)?,
        ),
        OptimizationExecutionPhase::PreAllocation => CompletedRun::PreAllocation(
            run_pre_allocation_optimizations(legality)
                .map_err(SelectedInstructionOptimizationError::PreAllocation)?,
        ),
        _ => return Err(SelectedInstructionOptimizationError::UnsupportedComposition),
    };
    let current = match &run {
        CompletedRun::SelectedLowering(run) => run
            .current()
            .restage(run.source_legality_stage(), run.record())?,
        CompletedRun::PreAllocation(run) => run
            .rewritten()
            .restage(run.source_legality_stage(), run.record())?,
    };
    Ok(SelectedInstructionOptimizationOutput::new(
        body,
        publish_legality(current),
        Some(run),
        structural,
    ))
}

/// The program a rewrite run ended with and the analyses the run validated
/// for it.
pub(crate) struct RewrittenProgram<'run> {
    pub(crate) selected: SelectedProgramRef<'run>,
    pub(crate) liveness: &'run ValidatedLiveness,
    pub(crate) ranges: &'run ValidatedLiveRanges,
    pub(crate) legality: &'run ValidatedAllocationLegality,
}

impl RewrittenProgram<'_> {
    /// Stage the rewritten program for allocation under the run's own
    /// custody, registers, selections and allocator availability, reusing the
    /// run's analyses. Each analysis must name the exact program and analysis
    /// before it, so nothing is recomputed and nothing unrelated is admitted.
    fn restage(
        &self,
        source: &StagedOptimizedAllocationLegality,
        record: SelectedOptimizationRecord,
    ) -> Result<StagedOptimizedAllocationLegality, SelectedInstructionOptimizationError> {
        let input = SelectedOptimizationInput {
            program: SelectedProgram {
                plan: self.selected.shared_selected_plan(),
                optimization_unit: self.selected.optimization_unit_identity(),
                work_schedule: self.selected.work_schedule_identity(),
            },
            custody: source.custody().core(),
            register_environment: source.register_environment().clone(),
            selections: source.selections().clone(),
            budget_per_pass: source.budget_per_pass(),
            record,
        };
        let liveness = admit_optimized_liveness(input, self.liveness.clone())
            .map_err(SelectedInstructionOptimizationError::Liveness)?;
        let ranges = admit_optimized_live_ranges(liveness, self.ranges.clone())
            .map_err(SelectedInstructionOptimizationError::LiveRanges)?;
        admit_optimized_allocation_legality(
            ranges,
            source.allocator_availability().clone(),
            self.legality.clone(),
        )
        .map_err(SelectedInstructionOptimizationError::Legality)
    }
}

fn slice_executes_at_stage(rows: SelectedStageRuleRows) -> bool {
    matches!(
        rows,
        SelectedStageRuleRows::SelectedLowering(_) | SelectedStageRuleRows::PreAllocation(_)
    )
}

pub(crate) fn executed_slice_phases() -> impl Iterator<Item = OptimizationExecutionPhase> {
    SELECTED_STAGE_RULE_CATALOG
        .iter()
        .filter(|slice| slice_executes_at_stage(slice.rows()))
        .map(|slice| slice.phase())
}

/// Whether the selection names a rule of this catalog slice. The structural
/// rewrites ran already and do not start the `SelectedLowering` fixed point.
fn slice_selected(selections: &OptimizationSelections, phase: OptimizationExecutionPhase) -> bool {
    selections
        .for_phase(phase)
        .as_slice()
        .iter()
        .any(|optimization| !is_structural(*optimization))
}

fn has_executed_selections(selections: &OptimizationSelections) -> bool {
    executed_slice_phases().any(|phase| slice_selected(selections, phase))
}

fn unexecutable_catalog_composition(
    selections: &OptimizationSelections,
) -> Option<OptimizationExecutionPhase> {
    if !has_executed_selections(selections) {
        return None;
    }
    SELECTED_STAGE_RULE_CATALOG
        .iter()
        .filter(|slice| !slice_executes_at_stage(slice.rows()))
        .map(|slice| slice.phase())
        .find(|phase| !selections.for_phase(*phase).is_empty())
}
