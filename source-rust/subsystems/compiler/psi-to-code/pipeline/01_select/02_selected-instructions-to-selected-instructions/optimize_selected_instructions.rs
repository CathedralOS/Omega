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
// body, the rewrite invalidates that machine's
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
#[path = "src/streaming.rs"]
pub mod streaming;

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
    pub replay: Option<std::sync::Arc<RetainedSelection>>, // Populated only when `body.retains_stage_inputs()` is true.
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
    selected_instructions::verify_selected_plan_invariants(plan)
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
    optimize_selected_instructions_in::<optimization_core::function_ranges::SingleRange>(
        selected, requests,
    )
}

pub fn optimize_selected_instructions_in<
    Workers: optimization_core::function_ranges::FunctionRanges,
>(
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
    // Only retain the pre-rewrite plan when an explicit stage replay or dag-bytes
    // census needs it; ordinary builds verify the rewritten plan directly so
    // pre-optimization `SelectedInstructionPlan` pages are not pinned during rewrites.
    let retain_verified_input = retained.is_some() || cfg!(feature = "dag-bytes");
    let verified_input_plan = retain_verified_input.then(|| std::sync::Arc::clone(&program.plan));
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
        stage_optimized_live_ranges_compact::<Workers>(input).map_err(|error| match error {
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
            std::sync::Arc::new(RetainedSelection {
                selected: initial_plan,
                after_simd,
                after_addressing: post_baseline_plan,
                after_structural: std::sync::Arc::clone(
                    verified_input_plan
                        .as_ref()
                        .expect("retained selection keeps verified input plan"),
                ),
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
        census.finish(
            verified_input_plan
                .as_ref()
                .expect("dag-bytes keeps verified input plan"),
        );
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
    let legality =
        match stage_optimized_allocation_legality_for_recovery::<Workers>(ranges, availability)
            .map_err(SelectedInstructionOptimizationError::Legality)?
        {
            PreparedAllocationLegality::Ready(legality) => legality,
            PreparedAllocationLegality::NoCandidateViews { ranges, .. } => {
                // These rewrites require legal views. Preserve the unmodified live ranges
                // so allocation must split or spill the conflicting range before emission.
                #[cfg(feature = "dag-bytes")]
                census.finish(
                    verified_input_plan
                        .as_ref()
                        .expect("dag-bytes keeps verified input plan"),
                );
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
    if let Some(baseline) = verified_input_plan.as_ref() {
        selected_instructions::verify_selected_plan_invariants_delta(
            current.selected().selected_plan(),
            baseline,
        )
        .map_err(SelectedInstructionOptimizationError::InvariantViolation)?;
    } else {
        verify_selected_plan_invariants_parallel(current.selected().selected_plan())
            .map_err(SelectedInstructionOptimizationError::InvariantViolation)?;
    }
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

/// Compare independent test rewrites with their immediately preceding plan.
#[cfg(test)]
fn rewritten_plan_with_call_rewrites(
    input: &selected_instructions::SelectedInstructionPlan,
    functions: Vec<selected_instructions::SelectedFunction>,
    inlined_callees: Vec<selected_instructions::InlinedCalleeRecord>,
    specialized_clones: Vec<selected_instructions::SpecializedCalleeRecord>,
) -> Result<selected_instructions::SelectedInstructionPlan, StructuralRewriteError> {
    use std::sync::Arc;

    let mut contracts = Arc::clone(&input.contracts);
    if !contracts.all_selected_value_ranges().is_empty() {
        let retained: Vec<_> = contracts
            .all_selected_value_ranges()
            .iter()
            .filter(|(machine, _)| functions.iter().any(|body| body.machine == *machine))
            .cloned()
            .collect();
        contracts = Arc::new((*contracts).clone().with_selected_value_ranges(retained));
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
        let caller_argument = VirtualRegisterId(0);
        let literal_register = VirtualRegisterId(2);
        let sum_register = VirtualRegisterId(3);
        let lit_id = SelectedInstructionId(3);
        let add_id = SelectedInstructionId(4);
        let lit_op = OperationId::new(30).unwrap();
        let add_op = OperationId::new(31).unwrap();
        let lit_val = ValueId::new(30).unwrap();
        let sum_val = ValueId::new(31).unwrap();

        let contracts = Arc::make_mut(&mut caller.contracts);
        let mut ops = contracts.provenance.operations.to_vec();
        ops.extend([lit_op, add_op]);
        contracts.provenance.operations = ops.into();
        contracts.virtual_registers.extend([
            VirtualRegister {
                id: literal_register,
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
                id: sum_register,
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
        let literal_instruction = SelectedInstruction {
            id: lit_id,
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(5),
            },
            constraint: lit_row.key,
            operands: (vec![selected_operand(&lit_row.operands[0], literal_register)]).into(),
            implicit_uses: (lit_row.implicit_uses.as_slice()).into(),
            implicit_defs: (lit_row.implicit_defs.as_slice()).into(),
            clobbers: (lit_row.clobbers.as_slice()).into(),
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
        let add_instruction = SelectedInstruction {
            id: add_id,
            kind: SelectedInstructionKind::ExactAddI64 {
                obligation: ObligationId::new(1).unwrap(),
                accepted_fact: AcceptedObligationFactIdentity::from_bytes([1; 32]),
            },
            constraint: add_row.key,
            operands: (vec![
                selected_operand(&add_row.operands[0], caller_argument),
                selected_operand(&add_row.operands[1], literal_register),
                selected_operand(&add_row.operands[2], sum_register),
            ])
            .into(),
            implicit_uses: (add_row.implicit_uses.as_slice()).into(),
            implicit_defs: (add_row.implicit_defs.as_slice()).into(),
            clobbers: (add_row.clobbers.as_slice()).into(),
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
        caller.blocks[1]
            .instructions
            .extend([literal_instruction, add_instruction]);
        // Renumber caller instructions densely: block 0 has call (0), branch (1);
        // block 1 has lit (2), add (3), return (4).
        caller.blocks[1].instructions[0].id = SelectedInstructionId(2);
        caller.blocks[1].instructions[1].id = SelectedInstructionId(3);
        if let selected_instructions::SelectedTerminator::Return { instruction, .. } =
            &mut caller.blocks[1].terminator
        {
            instruction.operands[0].virtual_register = sum_register;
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
    fn selected_lowering_and_x86_literal_extension_preserves_result_range() {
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
        let literal_register = VirtualRegisterId(2);
        let ext_register = VirtualRegisterId(3);
        let lit_id = SelectedInstructionId(2);
        let ext_id = SelectedInstructionId(3);
        let lit_op = OperationId::new(30).unwrap();
        let ext_op = OperationId::new(31).unwrap();
        let lit_val = ValueId::new(30).unwrap();
        let ext_val = ValueId::new(31).unwrap();

        let contracts = Arc::make_mut(&mut caller.contracts);
        let mut ops = contracts.provenance.operations.to_vec();
        ops.extend([lit_op, ext_op]);
        contracts.provenance.operations = ops.into();
        contracts.virtual_registers.extend([
            VirtualRegister {
                id: literal_register,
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
                id: ext_register,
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

        let literal_instruction = SelectedInstruction {
            id: lit_id,
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0x1234),
            },
            constraint: lit_row.key,
            operands: (vec![selected_operand(&lit_row.operands[0], literal_register)]).into(),
            implicit_uses: (lit_row.implicit_uses.as_slice()).into(),
            implicit_defs: (lit_row.implicit_defs.as_slice()).into(),
            clobbers: (lit_row.clobbers.as_slice()).into(),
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
        let ext_instruction = SelectedInstruction {
            id: ext_id,
            kind: SelectedInstructionKind::ZeroExtendU8,
            constraint: zext_row.key,
            operands: (vec![
                selected_operand(&zext_row.operands[0], literal_register),
                selected_operand(&zext_row.operands[1], ext_register),
            ])
            .into(),
            implicit_uses: (zext_row.implicit_uses.as_slice()).into(),
            implicit_defs: (zext_row.implicit_defs.as_slice()).into(),
            clobbers: (zext_row.clobbers.as_slice()).into(),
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
        caller.blocks[1]
            .instructions
            .extend([literal_instruction, ext_instruction]);
        if let selected_instructions::SelectedTerminator::Return { instruction, .. } =
            &mut caller.blocks[1].terminator
        {
            instruction.operands[0].virtual_register = ext_register;
            instruction.id = SelectedInstructionId(4);
        }

        let caller_machine = caller.machine;
        let callee_machine = callee.machine;
        let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
        plan.target = NativeTarget::windows_x64();
        plan.entry = caller_machine;
        plan.functions = vec![caller, callee].into();
        let mut range_entries = vec![
            (caller_machine, value_ranges_for_vreg(ext_register)),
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
        // Reuse the same two-machine input on the streamed path. The plan
        // supplied by allocation no longer has the pre-allocation proof IDs.
        let mut allocation_input = (*baseline_plan).clone();
        allocation_input.contracts = Arc::new(
            (*baseline_plan.contracts)
                .clone()
                .with_selected_value_ranges(Vec::new()),
        );
        let session = streaming::PreparedSelectedOptimization::prepare(
            program.plan.target,
            program.plan.psi,
            program.plan.entry,
            program.work_schedule,
            program.optimization_unit,
            custody,
            environment.clone(),
            selections.clone(),
            budget,
            Arc::clone(&allocation_input.contracts),
            vec![caller_machine, callee_machine],
            false,
        )
        .unwrap();
        let mut scratch = session.new_worker_scratch();
        let mut snapshots = Vec::new();
        for (index, function) in baseline_plan.functions.iter().enumerate() {
            let output = session
                .optimize_function(
                    index,
                    function.clone(),
                    baseline_plan
                        .contracts
                        .shared_selected_value_ranges(function.machine),
                    true,
                    &mut scratch,
                )
                .unwrap();
            snapshots.push(output.snapshots.unwrap());
        }
        let retained = session.assemble_retained_selection(snapshots, Arc::new(allocation_input));
        selected_instructions::verify_selected_plan_invariants(&retained.optimized).unwrap();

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
        let folded = rewritten_plan.functions[0].blocks[1]
            .instructions
            .iter()
            .find(|instruction| {
                matches!(
                    instruction.kind,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(0x34),
                    }
                )
            })
            .expect("expected MaterializeI64(0x1234) + ZeroExtendU8 to fold on x86_64");
        // Removing the literal compacts the live extension result into its slot.
        let result = folded.operands[0].virtual_register;
        assert_eq!(result, literal_register);
        let ranges = rewritten_plan
            .contracts
            .selected_value_ranges(caller_machine)
            .unwrap();
        assert_eq!(ranges.register_range(ext_register), None);
        assert_eq!(
            ranges.register_range(result),
            baseline_plan
                .contracts
                .selected_value_ranges(caller_machine)
                .unwrap()
                .register_range(ext_register)
        );
        assert!(
            rewritten_plan
                .contracts
                .selected_value_ranges(callee_machine)
                .is_some(),
            "untouched function must retain its selected_value_ranges"
        );
        assert_eq!(
            retained
                .after_structural
                .contracts
                .selected_value_ranges(caller_machine),
            baseline_plan
                .contracts
                .selected_value_ranges(caller_machine)
        );
        assert_eq!(retained.optimized.functions[0], rewritten_plan.functions[0]);
        assert_eq!(
            retained.optimized.contracts.all_selected_value_ranges(),
            rewritten_plan.contracts.all_selected_value_ranges()
        );
        selected_instructions::verify_selected_plan_invariants_delta(
            rewritten_plan,
            &baseline_plan,
        )
        .unwrap();
    }

    #[test]
    fn pre_allocation_copy_removal_retires_removed_register_range() {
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
        let source_register = VirtualRegisterId(1);
        let u64_type = caller.contracts.virtual_registers[1].scalar_type;
        let copy_register = VirtualRegisterId(2);
        let return_register = VirtualRegisterId(3);
        let copy_id = SelectedInstructionId(2);
        let copy2_id = SelectedInstructionId(3);
        let copy_op = OperationId::new(40).unwrap();
        let copy2_op = OperationId::new(41).unwrap();
        let copy_val = ValueId::new(40).unwrap();
        let copy2_val = ValueId::new(41).unwrap();

        let contracts = Arc::make_mut(&mut caller.contracts);
        let mut ops = contracts.provenance.operations.to_vec();
        ops.extend([copy_op, copy2_op]);
        contracts.provenance.operations = ops.into();
        contracts.virtual_registers.extend([
            VirtualRegister {
                id: copy_register,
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
                id: return_register,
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
        let copy_instruction = SelectedInstruction {
            id: copy_id,
            kind: SelectedInstructionKind::CopyI64,
            constraint: copy_row.key,
            operands: (vec![
                selected_operand(&copy_row.operands[0], source_register),
                selected_operand(&copy_row.operands[1], copy_register),
            ])
            .into(),
            implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
            implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
            clobbers: (copy_row.clobbers.as_slice()).into(),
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
            operands: (vec![
                selected_operand(&copy_row.operands[0], copy_register),
                selected_operand(&copy_row.operands[1], return_register),
            ])
            .into(),
            implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
            implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
            clobbers: (copy_row.clobbers.as_slice()).into(),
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
            .extend([copy_instruction, copy2_inst]);
        if let selected_instructions::SelectedTerminator::Return { instruction, .. } =
            &mut caller.blocks[1].terminator
        {
            instruction.operands[0].virtual_register = return_register;
            instruction.id = SelectedInstructionId(4);
        }

        let caller_machine = caller.machine;
        let callee_machine = callee.machine;
        let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
        plan.target = NativeTarget::windows_x64();
        plan.entry = caller_machine;
        plan.functions = vec![caller, callee].into();
        let mut range_entries = vec![
            (caller_machine, value_ranges_for_vreg(copy_register)),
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
        let argument_register = VirtualRegisterId(0);
        let block_count = 80usize;
        let mut blocks = Vec::with_capacity(block_count);
        let mut next_instruction = 0u32;
        for block_index in 0..block_count {
            let block_id = SelectedBlockId(block_index as u32);
            let source_block = BlockId::new((block_index + 1) as u64).unwrap();
            if block_index + 1 < block_count {
                let cmp_id = SelectedInstructionId(next_instruction);
                next_instruction += 1;
                let branch_id = SelectedInstructionId(next_instruction);
                next_instruction += 1;
                let next_block = SelectedBlockId((block_index + 1) as u32);
                let exit_block = SelectedBlockId((block_count - 1) as u32);
                let comparison_instruction = SelectedInstruction {
                    id: cmp_id,
                    kind: SelectedInstructionKind::CompareI64Zero,
                    constraint: cmp_row.key,
                    operands: (vec![selected_operand(&cmp_row.operands[0], argument_register)])
                        .into(),
                    implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                    clobbers: (cmp_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                };
                let branch_instruction = SelectedInstruction {
                    id: branch_id,
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: branch_row.key,
                    operands: Default::default(),
                    implicit_uses: (branch_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (branch_row.implicit_defs.as_slice()).into(),
                    clobbers: (branch_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                };
                blocks.push(SelectedBlock {
                    id: block_id,
                    origin: SelectedBlockOrigin::Source(source_block),
                    instructions: vec![comparison_instruction],
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: branch_instruction,
                        when_nonzero: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            block: next_block,
                            source_target: BlockId::new((block_index + 2) as u64).unwrap(),
                            psi_edge: Some(EdgeId::new((block_index * 2 + 1) as u64).unwrap()),
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: Vec::new(),
                        },
                        when_zero: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            block: exit_block,
                            source_target: BlockId::new(block_count as u64).unwrap(),
                            psi_edge: Some(EdgeId::new((block_index * 2 + 2) as u64).unwrap()),
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: Vec::new(),
                        },
                    },
                });
            } else {
                let ret_id = SelectedInstructionId(next_instruction);
                next_instruction += 1;
                let return_instruction = SelectedInstruction {
                    id: ret_id,
                    kind: SelectedInstructionKind::ReturnScalar,
                    constraint: ret_row.key,
                    operands: (vec![selected_operand(&ret_row.operands[0], argument_register)])
                        .into(),
                    implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                    clobbers: (ret_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                };
                blocks.push(SelectedBlock {
                    id: block_id,
                    origin: SelectedBlockOrigin::Source(source_block),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: return_instruction,
                        psi_return_edge: EdgeId::new((block_index * 2 + 1) as u64).unwrap(),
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
                    id: argument_register,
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

    // Model the load/load/add/store selected for two addressable inputs.
    pub(crate) fn packed_add_in_place(
        environment: &register_environment::ValidatedTargetRegisterEnvironment,
        registers: &mut Vec<VirtualRegister>,
        next_register: &mut u32,
        next_instruction: &mut u32,
        destination: VirtualRegisterId,
        source: VirtualRegisterId,
    ) -> [SelectedInstruction; 4] {
        use selected_instruction_analyses::rewriting::instruction;
        let keys = environment.selected_keys();
        let load = environment
            .constraint(keys.packed_load_128.unwrap())
            .unwrap();
        let add = environment
            .constraint(keys.packed_add_i16x8_reg.unwrap())
            .unwrap();
        let store = environment
            .constraint(keys.packed_store_128.unwrap())
            .unwrap();
        let mut vector = |offset, operand| {
            let id = VirtualRegisterId(*next_register);
            *next_register += 1;
            registers.push(VirtualRegister {
                id,
                scalar_type: ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        128,
                    )
                    .unwrap(),
                ),
                class: load.operands[1].class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(*next_instruction + offset),
                    operand,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            id
        };
        let left = vector(0, 1);
        let right = vector(1, 1);
        let sum = vector(2, 2);
        let first = *next_instruction;
        *next_instruction += 4;
        let read = SelectedInstructionKind::PackedLoad128 { byte_offset: 0 };
        [
            instruction(
                SelectedInstructionId(first),
                read,
                load,
                &[destination, left],
            ),
            instruction(
                SelectedInstructionId(first + 1),
                read,
                load,
                &[source, right],
            ),
            instruction(
                SelectedInstructionId(first + 2),
                SelectedInstructionKind::PackedAddI16x8Reg,
                add,
                &[left, right, sum],
            ),
            instruction(
                SelectedInstructionId(first + 3),
                SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                store,
                &[destination, sum],
            ),
        ]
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
        let gp_class = fa_row.operands[0].class;
        let u64_type = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        );
        let slot = selected_instructions::LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };
        let slot_pointer = VirtualRegisterId(caller.contracts.virtual_registers.len() as u32);
        let loaded_register = VirtualRegisterId(slot_pointer.0 + 1);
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
                    id: slot_pointer,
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
                    id: loaded_register,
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
                operands: (vec![selected_operand(&fa_row.operands[0], slot_pointer)]).into(),
                implicit_uses: (fa_row.implicit_uses.as_slice()).into(),
                implicit_defs: (fa_row.implicit_defs.as_slice()).into(),
                clobbers: (fa_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: load_id,
                kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                constraint: load64_row.key,
                operands: (vec![
                    selected_operand(&load64_row.operands[0], slot_pointer),
                    selected_operand(&load64_row.operands[1], loaded_register),
                ])
                .into(),
                implicit_uses: (load64_row.implicit_uses.as_slice()).into(),
                implicit_defs: (load64_row.implicit_defs.as_slice()).into(),
                clobbers: (load64_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ]);
        if let selected_instructions::SelectedTerminator::Return { instruction, .. } =
            &mut caller.blocks[1].terminator
        {
            instruction.operands[0].virtual_register = loaded_register;
        }
        selected_instructions::compaction::renumber_function(&mut caller);

        let argument_register = VirtualRegisterId(0);
        let registers = &mut Arc::make_mut(&mut callee.contracts).virtual_registers;
        let mut next_register = registers.len() as u32;
        let mut next_instruction = 10;
        callee.blocks[0].instructions.extend(packed_add_in_place(
            &environment,
            registers,
            &mut next_register,
            &mut next_instruction,
            argument_register,
            argument_register,
        ));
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
                operands: operands.into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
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
                        operations: std::sync::Arc::from([]),
                        edges: std::sync::Arc::from([]),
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

pub use selected_rewrites::vector_promotion::{OptScratch, promote_selected_slab};
