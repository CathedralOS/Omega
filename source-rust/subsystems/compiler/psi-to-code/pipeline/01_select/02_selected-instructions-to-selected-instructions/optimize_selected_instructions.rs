// We drive selected-instruction optimization (`optimize_selected_instructions`)
// and publish the resulting `SelectedBody` (plus an optional `RetainedSelection`
// snapshot when the caller requests replay inputs). Execution runs in three
// ordered phases:
// 1. Baseline normalization (`normalize_baseline_simd`,
//    `normalize_baseline_addressing`) followed by structural rewrites
//    (`run_structural_rewrites`, including `aegraph` region optimization and
//    inlining), after which `verify_selected_plan_invariants` checks the whole
//    plan once.
// 2. Mandatory liveness (`stage_optimized_liveness`) and live-range
//    (`stage_optimized_live_ranges`) analysis. If no catalog slice is selected,
//    we publish immediately with zero extra passes.
// 3. Single-phase catalog fixed point (`SelectedLowering` or `PreAllocation`),
//    which stages allocation legality, runs the selected rewrite slice, restages
//    the run's validated analyses without recomputing them (`RewrittenProgram::restage`),
//    and checks only the delta invariants against the pre-slice plan.

// We allow at most one executable catalog phase per invocation and leave
// compatible runtime recovery to register allocation. Specialized recovery
// requires its own staging. Whenever a rewrite mutates a function
// body, `rewritten_plan_with_inlined_callees` invalidates that machine's
// `VirtualRegisterId`-keyed `selected_value_ranges` while leaving untouched
// machines' ranges intact so stale register IDs can never be misread downstream.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[macro_use]
extern crate selected_instruction_analyses;

#[path = "src/aegraph/mod.rs"]
pub(crate) mod aegraph;
#[cfg(test)]
#[path = "src/machine_fixture.rs"]
mod machine_fixture;
mod optimization_output;
#[path = "src/pressure_order.rs"]
mod pressure_order;
#[path = "src/selected_rewrites/mod.rs"]
mod selected_rewrites;

#[cfg(feature = "dag-trial")]
pub use aegraph::trial::{GraphComparison, GraphReuse, GraphScreen, begin_graph_trial};
pub use optimization_output::SelectedInstructionOptimizationError;
pub use selected_rewrites::StructuralRewriteError;
pub use selected_rewrites::vector_promotion::simd_lowering_verifier;
use simd_lowering_verifier::SimdLoweringRequest;

#[cfg(test)]
use crate::selected_rewrites::structural_rewrites::run_structural_rewrites;
use crate::selected_rewrites::structural_rewrites::{
    is_structural, run_structural_rewrites_in_place,
};
use crate::selected_rewrites::{
    CompactLiveRangeStageError, SELECTED_STAGE_RULE_CATALOG, SelectedOptimizationInput,
    SelectedProgramView, SelectedStageRuleRows, run_pre_allocation_optimizations,
    run_selected_lowering_optimizations, stage_optimized_live_ranges,
    stage_optimized_live_ranges_compact, stage_optimized_liveness,
};
use optimization_core::{OptimizationExecutionPhase, OptimizationSelections};
pub use selected_instruction_analyses::loop_optimization::probe_diagnostics::LoopFeatureProbeDiagnostic;
use selected_instruction_analyses::loop_optimization::probe_diagnostics::diagnose_loop_feature_probes;
use selected_instruction_analyses::{
    AllocatorAvailabilityRequirement, PreparedAllocationLegality, SelectedOptimizationRecord,
    SelectedProgramRef, StagedOptimizedAllocationLegality, ValidatedAllocationLegality,
    ValidatedLiveRanges, ValidatedLiveness, admit_optimized_allocation_legality,
    admit_optimized_live_ranges, admit_optimized_liveness, publish_legality, publish_live_ranges,
    stage_optimized_allocation_legality_for_recovery,
};
pub use selected_instructions::RetainedSelection;
use selected_instructions::SelectedProgram;

/// The allocation handoff and, on explicit request, the inputs for independent replay.
pub struct OptimizedSelection {
    pub program: selected_body::SelectedBody,
    pub replay: Option<Box<RetainedSelection>>, // Populated only when `body.retains_stage_inputs()` is true.
    /// Runtime feature probes that survive optimization inside loops. Populated only on the
    /// same explicit request as `replay` (`body.retains_stage_inputs()`); empty otherwise.
    pub loop_feature_probe_diagnostics: Vec<LoopFeatureProbeDiagnostic>,
}

/// Report runtime `CpuFeatureProbe` instructions that remain inside reachable loops of an
/// optimized plan, after target-policy folding. Folded probes and probes outside loops
/// (function-entry or preheader dispatch) are not reported. Never changes the plan.
pub fn loop_feature_probe_diagnostics(
    plan: &selected_instructions::SelectedInstructionPlan,
) -> Vec<LoopFeatureProbeDiagnostic> {
    diagnose_loop_feature_probes(plan)
}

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
/// Verifies all plan invariants across worker threads with recycled per-thread
/// scratch storage, matching `selected_instructions::verify_selected_plan_invariants`
/// check for check.
fn verify_selected_plan_invariants_parallel(
    plan: &selected_instructions::SelectedInstructionPlan,
) -> Result<(), selected_instructions::SelectedFunctionInvariantError> {
    if worker_budget::current_workers() <= 1 || plan.functions.len() < 2 {
        return selected_instructions::verify_selected_plan_invariants(plan);
    }
    use worker_budget::prelude::*;
    let range_entries = plan.contracts.all_selected_value_ranges();
    if let Some(pair) = range_entries
        .windows(2)
        .find(|window| window[0].0 >= window[1].0)
    {
        return Err(
            selected_instructions::SelectedFunctionInvariantError::InvalidSelectedValueRanges {
                machine: pair[1].0,
                reason: "selected value range entries are unordered or duplicated by machine",
            },
        );
    }
    let function_refs: Vec<_> = plan.functions.iter().collect();
    let verify_functions = || {
        function_refs
            .par_iter()
            .map_init(
                selected_instructions::SelectedInvariantScratch::new,
                |scratch, &function| {
                    selected_instructions::verify_selected_function_invariants_with_scratch(
                        function, scratch,
                    )?;
                    if let Some(ranges) = plan.contracts.selected_value_ranges(function.machine) {
                        selected_instructions::verify_selected_function_value_ranges(
                            function, ranges,
                        )?;
                    }
                    Ok(())
                },
            )
            .collect::<Result<Vec<()>, _>>()
            .map(|_| ())
    };
    let verify_ranges = || {
        range_entries.par_iter().try_for_each(|(machine, ranges)| {
            ranges.verify_invariants().map_err(|reason| {
                selected_instructions::SelectedFunctionInvariantError::InvalidSelectedValueRanges {
                    machine: *machine,
                    reason,
                }
            })
        })
    };
    let (functions_result, ranges_result) = if range_entries.is_empty() {
        (verify_functions(), Ok(()))
    } else {
        worker_budget::join(verify_functions, verify_ranges)
    };
    functions_result?;
    ranges_result
}

pub fn optimize_selected_instructions(
    selected: selected_instruction_body::SelectedInstructionBody,
) -> Result<OptimizedSelection, SelectedInstructionOptimizationError> {
    optimize_selected_instructions_strict(selected, &[])
}

/// Validate requested SIMD machines on every publication path, including identity runs.
pub fn optimize_selected_instructions_strict(
    selected: selected_instruction_body::SelectedInstructionBody,
    requests: &[SimdLoweringRequest],
) -> Result<OptimizedSelection, SelectedInstructionOptimizationError> {
    let selected_instruction_body::SelectedInstructionParts {
        body,
        mut program,
        custody,
        register_environment,
        selections,
        budget_per_pass,
    } = selected.into_parts();
    #[cfg(feature = "dag-bytes")]
    let census = aegraph::byte_sites::Stage::begin(&program.plan);
    let initial_plan = body
        .retains_stage_inputs()
        .then(|| std::sync::Arc::clone(&program.plan));
    let after_simd = initial_plan.map(|initial| (initial, std::sync::Arc::clone(&program.plan)));
    crate::selected_rewrites::vector_promotion::normalize_baseline_addressing(
        &mut program,
        &register_environment,
        &selections,
    )
    .map_err(SelectedInstructionOptimizationError::StructuralRewrite)?;
    let retained =
        after_simd.map(|(initial, simd)| (initial, simd, std::sync::Arc::clone(&program.plan)));
    let mut record = SelectedOptimizationRecord::default();
    if run_structural_rewrites_in_place(
        &mut program.plan,
        custody,
        &register_environment,
        &selections,
    )
    .map_err(SelectedInstructionOptimizationError::StructuralRewrite)?
    {
        record.selected_lowering_output = Some(
            selected_instructions::SelectedInstructionPlanHandle::of(&program.plan),
        );
    }
    verify_selected_plan_invariants_parallel(&program.plan)
        .map_err(SelectedInstructionOptimizationError::InvariantViolation)?;
    let verified_input_plan = std::sync::Arc::clone(&program.plan);
    let input = SelectedOptimizationInput {
        program,
        custody,
        register_environment,
        selections,
        budget_per_pass,
        record,
    };
    let retains_inputs = retained.is_some();
    let ranges = if retains_inputs {
        let liveness = stage_optimized_liveness(input)
            .map_err(SelectedInstructionOptimizationError::Liveness)?;
        stage_optimized_live_ranges(liveness)
            .map_err(SelectedInstructionOptimizationError::LiveRanges)?
    } else {
        stage_optimized_live_ranges_compact(input).map_err(|error| match error {
            CompactLiveRangeStageError::Liveness(error) => {
                SelectedInstructionOptimizationError::Liveness(error)
            }
            CompactLiveRangeStageError::LiveRanges(error) => {
                SelectedInstructionOptimizationError::LiveRanges(error)
            }
        })?
    };
    let publish = |facts: selected_body::SelectedFactsParts| {
        simd_lowering_verifier::verify_plan(&facts.selected.plan, requests)
            .map_err(SelectedInstructionOptimizationError::SimdLowering)?;
        let loop_feature_probe_diagnostics = if retains_inputs {
            diagnose_loop_feature_probes(&facts.selected.plan)
        } else {
            Vec::new()
        };
        let replay = retained.map(|(initial_plan, after_simd, post_baseline_plan)| {
            Box::new(RetainedSelection {
                selected: initial_plan,
                after_simd,
                after_addressing: post_baseline_plan,
                after_structural: std::sync::Arc::clone(&verified_input_plan),
                optimized: std::sync::Arc::clone(&facts.selected.plan),
            })
        });
        Ok(OptimizedSelection {
            loop_feature_probe_diagnostics,
            program: selected_body::SelectedBody::new(
                selected_body::issuer::SELECTED_BODY,
                body,
                facts,
            ),
            replay,
        })
    };
    let selections = ranges.selections();
    if !has_executed_selections(selections) {
        #[cfg(feature = "dag-bytes")]
        census.finish(&verified_input_plan);
        return publish(publish_live_ranges(ranges));
    }
    if !compatible_allocation_recovery(selections) {
        return Err(SelectedInstructionOptimizationError::UnsupportedComposition);
    }
    let mut executed = executed_slice_phases().filter(|phase| slice_selected(selections, *phase));
    let phase = executed
        .next()
        .expect("executed selections exist past the identity check");
    if executed.next().is_some() {
        return Err(SelectedInstructionOptimizationError::UnsupportedComposition);
    }
    let availability = availability_for_phase(phase)?;
    let legality = match stage_optimized_allocation_legality_for_recovery(ranges, availability)
        .map_err(SelectedInstructionOptimizationError::Legality)?
    {
        PreparedAllocationLegality::Ready(legality) => legality,
        PreparedAllocationLegality::NoCandidateViews { ranges, .. } => {
            // These rewrites require legal views. Preserve the unmodified live ranges
            // so allocation must split or spill the conflicting range before emission.
            #[cfg(feature = "dag-bytes")]
            census.finish(&verified_input_plan);
            let mut facts = publish_live_ranges(ranges);
            // A phase with no admissible rewrite ends at its input plan. Record the
            // exact handle without claiming a transformation or issuing legality.
            let output =
                selected_instructions::SelectedInstructionPlanHandle::of(&facts.selected.plan);
            match phase {
                OptimizationExecutionPhase::SelectedLowering => {
                    facts.history.selected_lowering_output = Some(output)
                }
                OptimizationExecutionPhase::PreAllocation => {
                    facts.history.pre_allocation_output = Some(output)
                }
                OptimizationExecutionPhase::Psi
                | OptimizationExecutionPhase::TargetOperations
                | OptimizationExecutionPhase::AllocationRecovery
                | OptimizationExecutionPhase::PostAllocationMachine
                | OptimizationExecutionPhase::FunctionRelativeLayout => {
                    return Err(SelectedInstructionOptimizationError::UnsupportedComposition);
                }
            }
            return publish(facts);
        }
    };
    let current = match phase {
        OptimizationExecutionPhase::SelectedLowering => {
            let run = run_selected_lowering_optimizations(legality)
                .map_err(SelectedInstructionOptimizationError::Rewrite)?;
            run.current()
                .restage(run.source_legality_stage(), run.record())?
        }
        OptimizationExecutionPhase::PreAllocation => {
            let run = run_pre_allocation_optimizations(legality)
                .map_err(SelectedInstructionOptimizationError::PreAllocation)?;
            run.rewritten()
                .restage(run.source_legality_stage(), run.record())?
        }
        OptimizationExecutionPhase::Psi
        | OptimizationExecutionPhase::TargetOperations
        | OptimizationExecutionPhase::AllocationRecovery
        | OptimizationExecutionPhase::PostAllocationMachine
        | OptimizationExecutionPhase::FunctionRelativeLayout => {
            return Err(SelectedInstructionOptimizationError::UnsupportedComposition);
        }
    };
    selected_instructions::verify_selected_plan_invariants_delta(
        current.selected().selected_plan(),
        &verified_input_plan,
    )
    .map_err(SelectedInstructionOptimizationError::InvariantViolation)?;
    #[cfg(feature = "dag-bytes")]
    census.finish(current.selected().selected_plan());
    publish(publish_legality(current))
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

/// Rebuilding the function list detaches even untouched bodies. Register and
/// block IDs belong to the machine's contents, not its allocation address.
/// Compare against the immediately preceding plan so a later rewrite cannot
/// resurrect facts that an earlier rewrite invalidated.
fn rewritten_plan(
    input: &selected_instructions::SelectedInstructionPlan,
    functions: Vec<selected_instructions::SelectedFunction>,
) -> selected_instructions::SelectedInstructionPlan {
    rewritten_plan_with_inlined_callees(input, functions, Vec::new())
}

fn rewritten_plan_with_inlined_callees(
    input: &selected_instructions::SelectedInstructionPlan,
    functions: Vec<selected_instructions::SelectedFunction>,
    inlined_callees: Vec<selected_instructions::InlinedCalleeRecord>,
) -> selected_instructions::SelectedInstructionPlan {
    rewritten_plan_with_call_rewrites(input, functions, inlined_callees, Vec::new())
        .expect("plan without specialized clones cannot fail contract update")
}

fn rewritten_plan_with_call_rewrites(
    input: &selected_instructions::SelectedInstructionPlan,
    functions: Vec<selected_instructions::SelectedFunction>,
    inlined_callees: Vec<selected_instructions::InlinedCalleeRecord>,
    specialized_clones: Vec<selected_instructions::SpecializedCalleeRecord>,
) -> Result<selected_instructions::SelectedInstructionPlan, StructuralRewriteError> {
    use std::sync::Arc;

    let mut contracts = Arc::clone(&input.contracts);
    if !contracts.all_selected_value_ranges().is_empty() {
        let mut changed = Vec::new();
        for (position, before) in input.functions.iter().enumerate() {
            // Only machines with register facts can lose them. Avoid walking
            // entire instruction streams for every other function.
            if contracts.selected_value_ranges(before.machine).is_none() {
                continue;
            }
            // Baseline rewrites preserve positions. Inlining may remove
            // bodies and publishes the remaining functions in machine order.
            let after = functions
                .get(position)
                .filter(|after| after.machine == before.machine)
                .or_else(|| {
                    functions
                        .binary_search_by_key(&before.machine, |body| body.machine)
                        .ok()
                        .map(|index| &functions[index])
                });
            if after != Some(before) {
                changed.push(before.machine);
            }
        }
        if !changed.is_empty() {
            changed.sort_unstable();
            contracts = Arc::new(contracts.without_selected_value_ranges_for(&changed));
        }
    }
    if !inlined_callees.is_empty() {
        contracts = Arc::new(contracts.with_inlined_callees(inlined_callees));
    }
    if !specialized_clones.is_empty() {
        contracts = Arc::new(
            contracts
                .with_specialized_clones(specialized_clones)
                .map_err(StructuralRewriteError::custody_because)?,
        );
    }
    Ok(selected_instructions::SelectedInstructionPlan {
        contracts,
        psi: input.psi,
        work_schedule: input.work_schedule,
        target: input.target,
        entry: input.entry,
        functions: functions.into(),
    })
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

fn availability_for_phase(
    phase: OptimizationExecutionPhase,
) -> Result<AllocatorAvailabilityRequirement, SelectedInstructionOptimizationError> {
    match phase {
        OptimizationExecutionPhase::PreAllocation
        | OptimizationExecutionPhase::SelectedLowering => {
            Ok(AllocatorAvailabilityRequirement::AllEnvironmentAllocatableViews)
        }
        OptimizationExecutionPhase::Psi
        | OptimizationExecutionPhase::TargetOperations
        | OptimizationExecutionPhase::AllocationRecovery
        | OptimizationExecutionPhase::PostAllocationMachine
        | OptimizationExecutionPhase::FunctionRelativeLayout => {
            Err(SelectedInstructionOptimizationError::UnsupportedComposition)
        }
    }
}

fn compatible_allocation_recovery(selections: &OptimizationSelections) -> bool {
    use selected_instruction_analyses::{AllocationRecoveryRule, selected_allocation_recovery};

    // The allocator consumes the original selections after the fixed point.
    // Runtime search uses the same allocatable views as both rewrite slices.
    let phase = selections.project_phase(OptimizationExecutionPhase::AllocationRecovery);
    match selected_allocation_recovery(&phase) {
        Ok(None) => true,
        Ok(Some(recovery)) => {
            matches!(recovery.rule(), AllocationRecoveryRule::RuntimeSearch(_))
                && recovery.availability()
                    == AllocatorAvailabilityRequirement::AllEnvironmentAllocatableViews
        }
        Err(_) => false,
    }
}

/// Resolve a chain of side-effect-free jumps, stopping on a cycle. The caller
/// supplies its block index and an initially empty set of visited blocks.
pub fn follow_trivial_jumps<Id: Copy>(
    mut current: Id,
    mut successor: impl FnMut(Id) -> Option<Id>,
    mut visit: impl FnMut(Id) -> bool,
) -> Id {
    while let Some(next) = successor(current) {
        if !visit(current) {
            break;
        }
        current = next;
    }
    current
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::selected_rewrites::{CallerAndCallee, caller_and_callee};
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use optimization_core::{
        AcceptedObligationFactIdentity, Optimization, OptimizationSelectionIdentity,
        OptimizationWorkBudget,
    };
    use register_environment::baseline_target_register_environment;
    use selected_instruction_analyses::rewriting::selected_operands::selected_operand;
    use selected_instruction_analyses::stage_optimized_allocation_legality;
    use selected_instructions::{
        SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
        SelectedInstructionProvenance, StagedOptimizedCustodyCore, VirtualRegister,
        VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{IntegerValue, ObligationId, OperationId, ScalarType, ValueId};
    use std::sync::Arc;
    use target::NativeTarget;

    #[test]
    fn fixed_point_accepts_runtime_search_but_keeps_specialized_recovery_separate() {
        use Optimization::*;
        let compatible = |rules: &[Optimization]| {
            let selections = OptimizationSelections::new(rules.iter().copied()).unwrap();
            assert!(has_executed_selections(&selections));
            compatible_allocation_recovery(&selections)
        };
        assert!(compatible(&[
            SelectedIncomingU12ExactAddImmediate,
            ColdCallLiveRangeSplitting,
            PostColoringCoalescing,
        ]));
        assert!(!compatible(&[
            SelectedIncomingU12ExactAddImmediate,
            SharedEntryFixedViewCopyAfterCompareBeforeBranch,
        ]));
        assert!(!compatible(&[
            SelectedIncomingU12ExactAddImmediate,
            ActiveResidentImmediateU64MultiUseRematerialization,
            ColdCallLiveRangeSplitting,
        ]));
    }

    /// A `SelectedIncoming*` fold must work on a non-leaf function that keeps a
    /// virtual register live across a call (requiring callee-saved availability)
    /// and must fold `MaterializeI64` + `ExactAddI64` on x86-64 even though
    /// x86-64 `MaterializeI64` has a flags-clobbering zero alternative.
    #[test]
    fn selected_lowering_handles_call_crossing_live_register_and_folds_x86_immediate() {
        let environment =
            baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
        let keys = environment.selected_keys();
        let CallerAndCallee {
            mut caller,
            mut callee,
            ..
        } = caller_and_callee(&environment);
        Arc::make_mut(&mut callee.contracts).virtual_registers[0].entry_fixed_view = None;

        let lit_row = environment.constraint(keys.materialize_i64).unwrap();
        let add_row = environment.constraint(keys.add_i64).unwrap();
        let gp_class = add_row.operands[0].class;
        let u64_type = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        );
        let caller_arg = VirtualRegisterId(0);
        let lit_reg = VirtualRegisterId(2);
        let sum_reg = VirtualRegisterId(3);
        let lit_id = SelectedInstructionId(3);
        let add_id = SelectedInstructionId(4);
        let lit_op = OperationId::new(30).unwrap();
        let add_op = OperationId::new(31).unwrap();
        let lit_val = ValueId::new(30).unwrap();
        let sum_val = ValueId::new(31).unwrap();

        let contracts = Arc::make_mut(&mut caller.contracts);
        contracts.provenance.operations.extend([lit_op, add_op]);
        contracts.virtual_registers.extend([
            VirtualRegister {
                id: lit_reg,
                scalar_type: u64_type,
                class: gp_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: lit_id,
                    source_value: lit_val,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: sum_reg,
                scalar_type: u64_type,
                class: gp_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: add_id,
                    source_value: sum_val,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ]);

        // Place `MaterializeI64(5)` and `ExactAddI64(caller_arg, lit_reg)` in
        // block 1 after the call in block 0, so `caller_arg` is live across the
        // call and `sum_reg` is returned.
        let lit_inst = SelectedInstruction {
            id: lit_id,
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(5),
            },
            constraint: lit_row.key,
            operands: vec![selected_operand(&lit_row.operands[0], lit_reg)],
            implicit_uses: lit_row.implicit_uses.clone(),
            implicit_defs: lit_row.implicit_defs.clone(),
            clobbers: lit_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![lit_op],
                    values: vec![lit_val],
                    edges: Vec::new(),
                    obligations: Vec::new(),
                    work: vec![WorkSettlement {
                        site: PsiProvenance::Operation(lit_op),
                        units: 1,
                    }],
                },
            ),
        };
        let add_inst = SelectedInstruction {
            id: add_id,
            kind: SelectedInstructionKind::ExactAddI64 {
                obligation: ObligationId::new(1).unwrap(),
                accepted_fact: AcceptedObligationFactIdentity::from_bytes([1; 32]),
            },
            constraint: add_row.key,
            operands: vec![
                selected_operand(&add_row.operands[0], caller_arg),
                selected_operand(&add_row.operands[1], lit_reg),
                selected_operand(&add_row.operands[2], sum_reg),
            ],
            implicit_uses: add_row.implicit_uses.clone(),
            implicit_defs: add_row.implicit_defs.clone(),
            clobbers: add_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![add_op],
                    values: vec![sum_val],
                    edges: Vec::new(),
                    obligations: Vec::new(),
                    work: vec![WorkSettlement {
                        site: PsiProvenance::Operation(add_op),
                        units: 1,
                    }],
                },
            ),
        };
        caller.blocks[1].instructions.extend([lit_inst, add_inst]);
        // Renumber caller instructions densely: block 0 has call (0), branch (1);
        // block 1 has lit (2), add (3), return (4).
        caller.blocks[1].instructions[0].id = SelectedInstructionId(2);
        caller.blocks[1].instructions[1].id = SelectedInstructionId(3);
        if let selected_instructions::SelectedTerminator::Return { instruction, .. } =
            &mut caller.blocks[1].terminator
        {
            instruction.operands[0].virtual_register = sum_reg;
            instruction.id = SelectedInstructionId(4);
        }
        let contracts = Arc::make_mut(&mut caller.contracts);
        contracts.virtual_registers[2].origin = VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(2),
            source_value: lit_val,
        };
        contracts.virtual_registers[3].origin = VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(3),
            source_value: sum_val,
        };

        let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
        plan.target = NativeTarget::windows_x64();
        plan.entry = caller.machine;
        plan.functions = vec![caller, callee].into();
        let program = SelectedProgram {
            work_schedule: plan.work_schedule,
            plan: Arc::new(plan),
            optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([2; 32]),
        };
        let selections =
            OptimizationSelections::new([Optimization::SelectedIncomingU12ExactAddImmediate])
                .unwrap();
        let budget = OptimizationWorkBudget::new(1000, 1000, 10000, 1000, 1000).unwrap();
        let custody = StagedOptimizedCustodyCore {
            psi: program.plan.psi,
            target: program.plan.target,
            entry: program.plan.entry,
            selection: OptimizationSelectionIdentity::from_bytes([3; 32]),
            budget_per_pass: budget,
            optimization_unit: program.optimization_unit,
            work_schedule: program.work_schedule,
            register_environment: environment.identity(),
        };
        let input = SelectedOptimizationInput {
            program,
            custody,
            register_environment: environment,
            selections,
            budget_per_pass: budget,
            record: SelectedOptimizationRecord::default(),
        };
        let liveness = stage_optimized_liveness(input).unwrap();
        let ranges = stage_optimized_live_ranges(liveness).unwrap();
        let availability =
            availability_for_phase(OptimizationExecutionPhase::SelectedLowering).unwrap();
        let legality = stage_optimized_allocation_legality(ranges, availability).unwrap();
        let run = run_selected_lowering_optimizations(legality).unwrap();
        let current = run.current();
        let rewritten_plan = current.selected.selected_plan();
        assert!(
            rewritten_plan.functions[0].blocks[1]
                .instructions
                .iter()
                .any(|inst| matches!(
                    inst.kind,
                    SelectedInstructionKind::ExactAddI64Immediate {
                        immediate: IntegerValue::Unsigned(5),
                        ..
                    }
                )),
            "expected MaterializeI64(5) + ExactAddI64 to fold into ExactAddI64Immediate(5)"
        );
    }

    fn value_ranges_for_vreg(
        register: VirtualRegisterId,
    ) -> Arc<selected_instructions::SelectedValueRanges> {
        Arc::new(selected_instructions::SelectedValueRanges {
            register_ranges: Arc::from([(
                register,
                operation_evidence::value_ranges::ValueRange { min: 0, max: 100 },
            )]),
            block_offsets: Arc::from([]),
            block_entries: Arc::from([]),
        })
    }

    #[test]
    fn selected_lowering_and_x86_literal_extension_invalidate_ranges_and_fold() {
        let environment =
            baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
        let keys = environment.selected_keys();
        let CallerAndCallee {
            mut caller,
            mut callee,
            ..
        } = caller_and_callee(&environment);
        Arc::make_mut(&mut callee.contracts).virtual_registers[0].entry_fixed_view = None;

        let lit_row = environment.constraint(keys.materialize_i64).unwrap();
        let zext_row = environment
            .constraint(
                keys.for_semantic(selected_instructions::MachineSemanticKind::ZeroExtendU8)
                    .unwrap(),
            )
            .unwrap();
        let gp_class = zext_row.operands[0].class;
        let u64_type = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        );
        let lit_reg = VirtualRegisterId(2);
        let ext_reg = VirtualRegisterId(3);
        let lit_id = SelectedInstructionId(2);
        let ext_id = SelectedInstructionId(3);
        let lit_op = OperationId::new(30).unwrap();
        let ext_op = OperationId::new(31).unwrap();
        let lit_val = ValueId::new(30).unwrap();
        let ext_val = ValueId::new(31).unwrap();

        let contracts = Arc::make_mut(&mut caller.contracts);
        contracts.provenance.operations.extend([lit_op, ext_op]);
        contracts.virtual_registers.extend([
            VirtualRegister {
                id: lit_reg,
                scalar_type: u64_type,
                class: gp_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: lit_id,
                    source_value: lit_val,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: ext_reg,
                scalar_type: u64_type,
                class: gp_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: ext_id,
                    source_value: ext_val,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ]);

        let lit_inst = SelectedInstruction {
            id: lit_id,
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0x1234),
            },
            constraint: lit_row.key,
            operands: vec![selected_operand(&lit_row.operands[0], lit_reg)],
            implicit_uses: lit_row.implicit_uses.clone(),
            implicit_defs: lit_row.implicit_defs.clone(),
            clobbers: lit_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![lit_op],
                    values: vec![lit_val],
                    edges: Vec::new(),
                    obligations: Vec::new(),
                    work: vec![WorkSettlement {
                        site: PsiProvenance::Operation(lit_op),
                        units: 1,
                    }],
                },
            ),
        };
        let ext_inst = SelectedInstruction {
            id: ext_id,
            kind: SelectedInstructionKind::ZeroExtendU8,
            constraint: zext_row.key,
            operands: vec![
                selected_operand(&zext_row.operands[0], lit_reg),
                selected_operand(&zext_row.operands[1], ext_reg),
            ],
            implicit_uses: zext_row.implicit_uses.clone(),
            implicit_defs: zext_row.implicit_defs.clone(),
            clobbers: zext_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![ext_op],
                    values: vec![ext_val],
                    edges: Vec::new(),
                    obligations: Vec::new(),
                    work: vec![WorkSettlement {
                        site: PsiProvenance::Operation(ext_op),
                        units: 1,
                    }],
                },
            ),
        };
        caller.blocks[1].instructions.extend([lit_inst, ext_inst]);
        if let selected_instructions::SelectedTerminator::Return { instruction, .. } =
            &mut caller.blocks[1].terminator
        {
            instruction.operands[0].virtual_register = ext_reg;
            instruction.id = SelectedInstructionId(4);
        }

        let caller_machine = caller.machine;
        let callee_machine = callee.machine;
        let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
        plan.target = NativeTarget::windows_x64();
        plan.entry = caller_machine;
        plan.functions = vec![caller, callee].into();
        let mut range_entries = vec![
            (caller_machine, value_ranges_for_vreg(ext_reg)),
            (callee_machine, value_ranges_for_vreg(VirtualRegisterId(0))),
        ];
        range_entries.sort_by_key(|(machine, _)| *machine);
        plan.contracts = Arc::new(
            (*plan.contracts)
                .clone()
                .with_selected_value_ranges(range_entries),
        );
        let baseline_plan = Arc::new(plan);
        selected_instructions::verify_selected_plan_invariants(&baseline_plan).unwrap();

        let program = SelectedProgram {
            work_schedule: baseline_plan.work_schedule,
            plan: Arc::clone(&baseline_plan),
            optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([2; 32]),
        };
        let selections = OptimizationSelections::new([
            Optimization::SelectedIncomingLiteralExtensionElimination,
        ])
        .unwrap();
        let budget = OptimizationWorkBudget::new(1000, 1000, 10000, 1000, 1000).unwrap();
        let custody = StagedOptimizedCustodyCore {
            psi: program.plan.psi,
            target: program.plan.target,
            entry: program.plan.entry,
            selection: OptimizationSelectionIdentity::from_bytes([3; 32]),
            budget_per_pass: budget,
            optimization_unit: program.optimization_unit,
            work_schedule: program.work_schedule,
            register_environment: environment.identity(),
        };
        let input = SelectedOptimizationInput {
            program,
            custody,
            register_environment: environment,
            selections,
            budget_per_pass: budget,
            record: SelectedOptimizationRecord::default(),
        };
        let liveness = stage_optimized_liveness(input).unwrap();
        let ranges = stage_optimized_live_ranges(liveness).unwrap();
        let availability =
            availability_for_phase(OptimizationExecutionPhase::SelectedLowering).unwrap();
        let legality = stage_optimized_allocation_legality(ranges, availability).unwrap();
        let run = run_selected_lowering_optimizations(legality).unwrap();
        let current = run.current();
        let rewritten_plan = current.selected.selected_plan();
        assert!(
            rewritten_plan.functions[0].blocks[1]
                .instructions
                .iter()
                .any(|inst| matches!(
                    inst.kind,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(0x34),
                    }
                )),
            "expected MaterializeI64(0x1234) + ZeroExtendU8 to fold into MaterializeI64(0x34) on x86_64"
        );
        assert!(
            rewritten_plan
                .contracts
                .selected_value_ranges(caller_machine)
                .is_none(),
            "mutated function must have stale selected_value_ranges invalidated"
        );
        assert!(
            rewritten_plan
                .contracts
                .selected_value_ranges(callee_machine)
                .is_some(),
            "untouched function must retain its selected_value_ranges"
        );
        selected_instructions::verify_selected_plan_invariants_delta(
            rewritten_plan,
            &baseline_plan,
        )
        .unwrap();
    }

    #[test]
    fn pre_allocation_copy_removal_invalidates_changed_function_value_ranges() {
        let environment =
            baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
        let keys = environment.selected_keys();
        let CallerAndCallee {
            mut caller,
            mut callee,
            ..
        } = caller_and_callee(&environment);
        Arc::make_mut(&mut callee.contracts).virtual_registers[0].entry_fixed_view = None;

        let copy_row = environment.constraint(keys.copy_i64).unwrap();
        let gp_class = copy_row.operands[0].class;
        let source_reg = VirtualRegisterId(1);
        let u64_type = caller.contracts.virtual_registers[1].scalar_type;
        let copy_reg = VirtualRegisterId(2);
        let ret_reg = VirtualRegisterId(3);
        let copy_id = SelectedInstructionId(2);
        let copy2_id = SelectedInstructionId(3);
        let copy_op = OperationId::new(40).unwrap();
        let copy2_op = OperationId::new(41).unwrap();
        let copy_val = ValueId::new(40).unwrap();
        let copy2_val = ValueId::new(41).unwrap();

        let contracts = Arc::make_mut(&mut caller.contracts);
        contracts.provenance.operations.extend([copy_op, copy2_op]);
        contracts.virtual_registers.extend([
            VirtualRegister {
                id: copy_reg,
                scalar_type: u64_type,
                class: gp_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: copy_id,
                    source_value: copy_val,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: ret_reg,
                scalar_type: u64_type,
                class: gp_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: copy2_id,
                    source_value: copy2_val,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ]);
        let copy_inst = SelectedInstruction {
            id: copy_id,
            kind: SelectedInstructionKind::CopyI64,
            constraint: copy_row.key,
            operands: vec![
                selected_operand(&copy_row.operands[0], source_reg),
                selected_operand(&copy_row.operands[1], copy_reg),
            ],
            implicit_uses: copy_row.implicit_uses.clone(),
            implicit_defs: copy_row.implicit_defs.clone(),
            clobbers: copy_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![copy_op],
                    values: vec![copy_val],
                    edges: Vec::new(),
                    obligations: Vec::new(),
                    work: vec![WorkSettlement {
                        site: PsiProvenance::Operation(copy_op),
                        units: 1,
                    }],
                },
            ),
        };
        let copy2_inst = SelectedInstruction {
            id: copy2_id,
            kind: SelectedInstructionKind::CopyI64,
            constraint: copy_row.key,
            operands: vec![
                selected_operand(&copy_row.operands[0], copy_reg),
                selected_operand(&copy_row.operands[1], ret_reg),
            ],
            implicit_uses: copy_row.implicit_uses.clone(),
            implicit_defs: copy_row.implicit_defs.clone(),
            clobbers: copy_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![copy2_op],
                    values: vec![copy2_val],
                    edges: Vec::new(),
                    obligations: Vec::new(),
                    work: vec![WorkSettlement {
                        site: PsiProvenance::Operation(copy2_op),
                        units: 1,
                    }],
                },
            ),
        };
        caller.blocks[1]
            .instructions
            .extend([copy_inst, copy2_inst]);
        if let selected_instructions::SelectedTerminator::Return { instruction, .. } =
            &mut caller.blocks[1].terminator
        {
            instruction.operands[0].virtual_register = ret_reg;
            instruction.id = SelectedInstructionId(4);
        }

        let caller_machine = caller.machine;
        let callee_machine = callee.machine;
        let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
        plan.target = NativeTarget::windows_x64();
        plan.entry = caller_machine;
        plan.functions = vec![caller, callee].into();
        let mut range_entries = vec![
            (caller_machine, value_ranges_for_vreg(copy_reg)),
            (callee_machine, value_ranges_for_vreg(VirtualRegisterId(0))),
        ];
        range_entries.sort_by_key(|(machine, _)| *machine);
        plan.contracts = Arc::new(
            (*plan.contracts)
                .clone()
                .with_selected_value_ranges(range_entries),
        );
        let baseline_plan = Arc::new(plan);
        selected_instructions::verify_selected_plan_invariants(&baseline_plan).unwrap();

        let program = SelectedProgram {
            work_schedule: baseline_plan.work_schedule,
            plan: Arc::clone(&baseline_plan),
            optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([4; 32]),
        };
        let selections =
            OptimizationSelections::new([Optimization::SelectedSameBlockCopyI64Removal]).unwrap();
        let budget = OptimizationWorkBudget::new(1000, 1000, 10000, 1000, 1000).unwrap();
        let custody = StagedOptimizedCustodyCore {
            psi: program.plan.psi,
            target: program.plan.target,
            entry: program.plan.entry,
            selection: OptimizationSelectionIdentity::from_bytes([5; 32]),
            budget_per_pass: budget,
            optimization_unit: program.optimization_unit,
            work_schedule: program.work_schedule,
            register_environment: environment.identity(),
        };
        let input = SelectedOptimizationInput {
            program,
            custody,
            register_environment: environment,
            selections,
            budget_per_pass: budget,
            record: SelectedOptimizationRecord::default(),
        };
        let liveness = stage_optimized_liveness(input).unwrap();
        let ranges = stage_optimized_live_ranges(liveness).unwrap();
        let availability =
            availability_for_phase(OptimizationExecutionPhase::PreAllocation).unwrap();
        let legality = stage_optimized_allocation_legality(ranges, availability).unwrap();
        let run = run_pre_allocation_optimizations(legality).unwrap();
        let rewritten = run.rewritten();
        let rewritten_plan = rewritten.selected.selected_plan();
        assert_eq!(
            run.custody.removal_count(),
            1,
            "expected CopyI64 to be removed by pre-allocation"
        );
        assert!(
            rewritten_plan
                .contracts
                .selected_value_ranges(caller_machine)
                .is_none(),
            "mutated function must have stale selected_value_ranges invalidated"
        );
        assert!(
            rewritten_plan
                .contracts
                .selected_value_ranges(callee_machine)
                .is_some(),
            "untouched function must retain its selected_value_ranges"
        );
        selected_instructions::verify_selected_plan_invariants_delta(
            rewritten_plan,
            &baseline_plan,
        )
        .unwrap();
    }

    #[test]
    fn aarch64_pre_allocation_many_blocks_does_not_exhaust_validation_budget() {
        use selected_instructions::{
            MachineSemanticKind, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
            SelectedBlocks, SelectedFunction, SelectedFunctionContracts, SelectedSuccessor,
            SelectedSuccessorRole, SelectedTerminator,
        };
        use semantic_vocabulary::{BlockId, EdgeId, MachineId};

        let environment =
            baseline_target_register_environment(NativeTarget::macos_arm64()).unwrap();
        let keys = environment.selected_keys();
        let cmp_row = environment.constraint(keys.compare_i64_zero).unwrap();
        let branch_row = environment
            .constraint(
                keys.for_semantic(MachineSemanticKind::ConditionalBranchNonZero)
                    .unwrap(),
            )
            .unwrap();
        let ret_row = environment
            .constraint(
                keys.for_semantic(MachineSemanticKind::ReturnScalar)
                    .unwrap(),
            )
            .unwrap();
        let gp_class = cmp_row.operands[0].class;
        let u64_type = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        );
        let arg_reg = VirtualRegisterId(0);
        let block_count = 80usize;
        let mut blocks = Vec::with_capacity(block_count);
        let mut next_inst = 0u32;
        for block_idx in 0..block_count {
            let block_id = SelectedBlockId(block_idx as u32);
            let source_block = BlockId::new((block_idx + 1) as u64).unwrap();
            if block_idx + 1 < block_count {
                let cmp_id = SelectedInstructionId(next_inst);
                next_inst += 1;
                let branch_id = SelectedInstructionId(next_inst);
                next_inst += 1;
                let next_block = SelectedBlockId((block_idx + 1) as u32);
                let exit_block = SelectedBlockId((block_count - 1) as u32);
                let cmp_inst = SelectedInstruction {
                    id: cmp_id,
                    kind: SelectedInstructionKind::CompareI64Zero,
                    constraint: cmp_row.key,
                    operands: vec![selected_operand(&cmp_row.operands[0], arg_reg)],
                    implicit_uses: cmp_row.implicit_uses.clone(),
                    implicit_defs: cmp_row.implicit_defs.clone(),
                    clobbers: cmp_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                };
                let branch_inst = SelectedInstruction {
                    id: branch_id,
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: branch_row.key,
                    operands: Vec::new(),
                    implicit_uses: branch_row.implicit_uses.clone(),
                    implicit_defs: branch_row.implicit_defs.clone(),
                    clobbers: branch_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                };
                blocks.push(SelectedBlock {
                    id: block_id,
                    origin: SelectedBlockOrigin::Source(source_block),
                    instructions: vec![cmp_inst],
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: branch_inst,
                        when_nonzero: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            block: next_block,
                            source_target: BlockId::new((block_idx + 2) as u64).unwrap(),
                            psi_edge: Some(EdgeId::new((block_idx * 2 + 1) as u64).unwrap()),
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: Vec::new(),
                        },
                        when_zero: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            block: exit_block,
                            source_target: BlockId::new(block_count as u64).unwrap(),
                            psi_edge: Some(EdgeId::new((block_idx * 2 + 2) as u64).unwrap()),
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: Vec::new(),
                        },
                    },
                });
            } else {
                let ret_id = SelectedInstructionId(next_inst);
                next_inst += 1;
                let ret_inst = SelectedInstruction {
                    id: ret_id,
                    kind: SelectedInstructionKind::ReturnScalar,
                    constraint: ret_row.key,
                    operands: vec![selected_operand(&ret_row.operands[0], arg_reg)],
                    implicit_uses: ret_row.implicit_uses.clone(),
                    implicit_defs: ret_row.implicit_defs.clone(),
                    clobbers: ret_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                };
                blocks.push(SelectedBlock {
                    id: block_id,
                    origin: SelectedBlockOrigin::Source(source_block),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: ret_inst,
                        psi_return_edge: EdgeId::new((block_idx * 2 + 1) as u64).unwrap(),
                    },
                });
            }
        }
        let machine = MachineId::new(1).unwrap();
        let function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine,
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![VirtualRegister {
                    id: arg_reg,
                    scalar_type: u64_type,
                    class: gp_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                }],
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(blocks),
        };
        let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
        plan.target = NativeTarget::macos_arm64();
        plan.entry = machine;
        plan.functions = vec![function].into();
        let baseline_plan = Arc::new(plan);
        selected_instructions::verify_selected_plan_invariants(&baseline_plan).unwrap();

        let all_pre_alloc = OptimizationSelections::new([
            Optimization::SelectedSameBlockCopyI64Removal,
            Optimization::SelectedRedundantExtensionRemoval,
            Optimization::SelectedAddressOffsetFold,
            Optimization::SelectedConstantBooleanFold,
            Optimization::SelectedConstantBranchFold,
            Optimization::SelectedDeadCompareRemoval,
            Optimization::SelectedRedundantCompareRemoval,
            Optimization::SelectedEquivalentCompareRemoval,
            Optimization::SelectedCopiedCallOperandFold,
            Optimization::SelectedStoredLoadForwarding,
        ])
        .unwrap();

        let run_with_budget = |budget: OptimizationWorkBudget| {
            let program = SelectedProgram {
                work_schedule: baseline_plan.work_schedule,
                plan: Arc::clone(&baseline_plan),
                optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([6; 32]),
            };
            let custody = StagedOptimizedCustodyCore {
                psi: program.plan.psi,
                target: program.plan.target,
                entry: program.plan.entry,
                selection: OptimizationSelectionIdentity::from_bytes([7; 32]),
                budget_per_pass: budget,
                optimization_unit: program.optimization_unit,
                work_schedule: program.work_schedule,
                register_environment: environment.identity(),
            };
            let input = SelectedOptimizationInput {
                program,
                custody,
                register_environment: environment.clone(),
                selections: all_pre_alloc.clone(),
                budget_per_pass: budget,
                record: SelectedOptimizationRecord::default(),
            };
            let liveness = stage_optimized_liveness(input).unwrap();
            let ranges = stage_optimized_live_ranges(liveness).unwrap();
            let availability =
                availability_for_phase(OptimizationExecutionPhase::PreAllocation).unwrap();
            let legality = stage_optimized_allocation_legality(ranges, availability).unwrap();
            run_pre_allocation_optimizations(legality)
        };

        // Default 64M validation budget must succeed even across 80 blocks with 78
        // redundant-compare removals (where the old O(B^3 * U) formula exceeded 64M).
        let default_budget =
            OptimizationWorkBudget::new(1_000_000, 100_000, 64_000_000, 100_000, 1_000_000)
                .unwrap();
        let run = run_with_budget(default_budget).unwrap();
        assert!(
            run.custody.usage().validation_steps < 10_000_000,
            "expected actual validation steps < 10_000_000, got {}",
            run.custody.usage().validation_steps
        );

        // Negative twin: a 1-step budget must still fail closed with a budget error.
        let tiny_budget =
            OptimizationWorkBudget::new(1_000_000, 100_000, 1, 100_000, 1_000_000).unwrap();
        assert!(
            run_with_budget(tiny_budget).is_err(),
            "tiny validation budget must still fail closed"
        );
    }

    #[test]
    fn empty_selections_makes_stage_06_literal_identity() {
        let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = environment.selected_keys();
        let CallerAndCallee {
            mut caller,
            mut callee,
            ..
        } = caller_and_callee(&environment);
        Arc::make_mut(&mut callee.contracts).virtual_registers[0].entry_fixed_view = None;

        // Add a foldable FrameAddress + Load64 in caller and a packed SIMD op in callee
        // so both `normalize_baseline_simd` and `normalize_baseline_addressing` would
        // fire if they were not gated on explicit selections.
        let fa_row = environment.constraint(keys.frame_address.unwrap()).unwrap();
        let load64_row = environment.constraint(keys.load64.unwrap()).unwrap();
        let add_row = environment
            .constraint(keys.packed_add_i16x8.unwrap())
            .unwrap();
        let gp_class = fa_row.operands[0].class;
        let u64_type = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        );
        let slot = selected_instructions::LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };
        let slot_ptr = VirtualRegisterId(caller.contracts.virtual_registers.len() as u32);
        let loaded_reg = VirtualRegisterId(slot_ptr.0 + 1);
        let fa_id = SelectedInstructionId(2);
        let load_id = SelectedInstructionId(3);
        {
            let contracts = Arc::make_mut(&mut caller.contracts);
            contracts
                .local_storage_slots
                .push(selected_instructions::SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 16,
                    alignment: 16,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot),
                });
            contracts.virtual_registers.extend([
                VirtualRegister {
                    id: slot_ptr,
                    scalar_type: u64_type,
                    class: gp_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: fa_id,
                        operand: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: loaded_reg,
                    scalar_type: u64_type,
                    class: gp_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: load_id,
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ]);
        }
        caller.blocks[1].instructions.extend([
            SelectedInstruction {
                id: fa_id,
                kind: SelectedInstructionKind::FrameAddress {
                    slot: selected_instructions::FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                constraint: fa_row.key,
                operands: vec![selected_operand(&fa_row.operands[0], slot_ptr)],
                implicit_uses: fa_row.implicit_uses.clone(),
                implicit_defs: fa_row.implicit_defs.clone(),
                clobbers: fa_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: load_id,
                kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                constraint: load64_row.key,
                operands: vec![
                    selected_operand(&load64_row.operands[0], slot_ptr),
                    selected_operand(&load64_row.operands[1], loaded_reg),
                ],
                implicit_uses: load64_row.implicit_uses.clone(),
                implicit_defs: load64_row.implicit_defs.clone(),
                clobbers: load64_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ]);
        if let selected_instructions::SelectedTerminator::Return { instruction, .. } =
            &mut caller.blocks[1].terminator
        {
            instruction.operands[0].virtual_register = loaded_reg;
        }
        selected_instructions::compaction::renumber_function(&mut caller);

        let arg_reg = VirtualRegisterId(0);
        callee.blocks[0].instructions.push(SelectedInstruction {
            id: SelectedInstructionId(10),
            kind: SelectedInstructionKind::PackedAddI16x8,
            constraint: add_row.key,
            operands: vec![
                selected_operand(&add_row.operands[0], arg_reg),
                selected_operand(&add_row.operands[1], arg_reg),
                selected_operand(&add_row.operands[2], arg_reg),
            ],
            implicit_uses: add_row.implicit_uses.clone(),
            implicit_defs: add_row.implicit_defs.clone(),
            clobbers: add_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        });
        selected_instructions::compaction::renumber_function(&mut callee);

        let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
        plan.target = NativeTarget::linux_x64();
        plan.entry = caller.machine;
        plan.functions = vec![caller, callee].into();
        let initial_plan = Arc::new(plan);

        let mut program = SelectedProgram {
            work_schedule: initial_plan.work_schedule,
            plan: Arc::clone(&initial_plan),
            optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([8; 32]),
        };
        let empty = OptimizationSelections::default();
        let budget = OptimizationWorkBudget::new(1000, 1000, 10000, 1000, 1000).unwrap();
        let custody = StagedOptimizedCustodyCore {
            psi: program.plan.psi,
            target: program.plan.target,
            entry: program.plan.entry,
            selection: empty.identity(),
            budget_per_pass: budget,
            optimization_unit: program.optimization_unit,
            work_schedule: program.work_schedule,
            register_environment: environment.identity(),
        };

        let after_simd = Arc::clone(&program.plan);
        crate::selected_rewrites::vector_promotion::normalize_baseline_addressing(
            &mut program,
            &environment,
            &empty,
        )
        .unwrap();
        let after_addressing = Arc::clone(&program.plan);
        let structural = run_structural_rewrites(&program, custody, &environment, &empty).unwrap();
        assert!(structural.is_none());
        assert!(!has_executed_selections(&empty));
        assert!(Arc::ptr_eq(&initial_plan, &after_simd));
        assert!(Arc::ptr_eq(&initial_plan, &after_addressing));
        assert!(Arc::ptr_eq(&initial_plan, &program.plan));
        assert_eq!(*initial_plan, *program.plan);

        // Positive twin: explicit SelectedScalarCleanup folds FrameAddress + Load64.
        let scalar_sel =
            OptimizationSelections::new([Optimization::SelectedScalarCleanup]).unwrap();
        assert!(is_structural(Optimization::SelectedScalarCleanup));
        assert!(!has_executed_selections(&scalar_sel));
        crate::selected_rewrites::vector_promotion::normalize_baseline_addressing(
            &mut program,
            &environment,
            &scalar_sel,
        )
        .unwrap();
        assert!(
            program.plan.functions[0].blocks[1]
                .instructions
                .iter()
                .any(|inst| matches!(inst.kind, SelectedInstructionKind::Load64Frame { .. })),
            "SelectedScalarCleanup must fold FrameAddress + Load64 into Load64Frame"
        );
    }

    mod probe_diagnostics {
        use super::*;
        use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
        use selected_instructions::{
            RegisterOperation, SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks,
            SelectedFunction, SelectedFunctionContracts, SelectedOperand, SelectedSuccessor,
            SelectedSuccessorRole, SelectedTerminator,
        };
        use semantic_vocabulary::{BlockId, EdgeId, IntegerSign, IntegerType, MachineId};
        use target::{CpuFeature, X86TargetFeature};
        use target_vocabulary::TerminalPsiProvenance;

        const AVX2: CpuFeature = CpuFeature::X86_64(X86TargetFeature::Avx2);

        fn instruction(
            id: u32,
            kind: SelectedInstructionKind,
            operands: Vec<SelectedOperand>,
        ) -> SelectedInstruction {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: RegisterConstraintKey::instruction(0),
                operands,
                implicit_uses: Vec::new(),
                implicit_defs: Vec::new(),
                clobbers: Vec::new(),
                provenance: SelectedInstructionProvenance::from_data(
                    selected_instructions::SelectedInstructionProvenanceData {
                        operations: Vec::new(),
                        edges: Vec::new(),
                        work: Vec::new(),
                        obligations: Vec::new(),
                        values: Vec::new(),
                    },
                ),
            }
        }

        fn probe(id: u32) -> SelectedInstruction {
            instruction(
                id,
                SelectedInstructionKind::RegisterAccess {
                    operation: RegisterOperation::CpuFeatureProbe(AVX2),
                },
                vec![SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(0),
                    access: RegisterOperandAccess::Def,
                    class: RegisterClassId(0),
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }],
            )
        }

        fn successor(target: u32) -> SelectedSuccessor {
            SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(EdgeId::new(u64::from(target) + 1).unwrap()),
                block: SelectedBlockId(target),
                source_target: BlockId::new(u64::from(target) + 1).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            }
        }

        fn block(
            id: u32,
            instructions: Vec<SelectedInstruction>,
            terminator: SelectedTerminator,
        ) -> SelectedBlock {
            SelectedBlock {
                id: SelectedBlockId(id),
                origin: SelectedBlockOrigin::Source(BlockId::new(u64::from(id) + 1).unwrap()),
                instructions,
                terminator,
            }
        }

        fn jump(id: u32, target: u32) -> SelectedTerminator {
            SelectedTerminator::Jump {
                instruction: instruction(id, SelectedInstructionKind::Jump, Vec::new()),
                successor: successor(target),
            }
        }

        /// bb0 (entry probe) -> bb1 (header) -> bb2 (body) -> bb1 | bb3 (return),
        /// with the body probe present only when `probe_in_loop` is set.
        fn plan_with_loop(probe_in_loop: bool) -> selected_instructions::SelectedInstructionPlan {
            let body_probes = if probe_in_loop {
                vec![probe(4)]
            } else {
                Vec::new()
            };
            let blocks = vec![
                block(0, vec![probe(0)], jump(1, 1)),
                block(
                    1,
                    Vec::new(),
                    SelectedTerminator::ConditionalBranch {
                        instruction: instruction(
                            2,
                            SelectedInstructionKind::ConditionalBranchNonZero,
                            Vec::new(),
                        ),
                        when_nonzero: successor(2),
                        when_zero: successor(3),
                    },
                ),
                block(2, body_probes, jump(5, 1)),
                block(
                    3,
                    Vec::new(),
                    SelectedTerminator::Return {
                        instruction: instruction(
                            6,
                            SelectedInstructionKind::ReturnUnit,
                            Vec::new(),
                        ),
                        psi_return_edge: EdgeId::new(99).unwrap(),
                    },
                ),
            ];
            let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
            let function = SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: TerminalPsiProvenance {
                        operations: Vec::new(),
                        edges: Vec::new(),
                    },
                    structural: None,
                    structural_block_parameters: Vec::new(),
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: vec![VirtualRegister {
                        id: VirtualRegisterId(0),
                        scalar_type: scalar,
                        class: RegisterClassId(0),
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(0),
                            source_value: ValueId::new(1).unwrap(),
                        },
                        entry_fixed_view: None,
                        definition_site: None,
                    }],
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(blocks),
            };
            let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
            plan.functions = vec![function].into();
            plan
        }

        #[test]
        fn reports_the_loop_probe_but_not_the_entry_dispatch_probe() {
            let diagnostics = loop_feature_probe_diagnostics(&plan_with_loop(true));
            assert_eq!(diagnostics.len(), 1);
            let diagnostic = diagnostics[0];
            assert_eq!(diagnostic.function, MachineId::new(1).unwrap());
            assert_eq!(diagnostic.loop_header, SelectedBlockId(1));
            assert_eq!(diagnostic.block, SelectedBlockId(2));
            assert_eq!(diagnostic.feature, AVX2);
            assert_eq!(diagnostic.instruction, SelectedInstructionId(4));
        }

        #[test]
        fn is_silent_once_the_loop_probe_is_folded_away() {
            assert!(loop_feature_probe_diagnostics(&plan_with_loop(false)).is_empty());
        }
    }
}
