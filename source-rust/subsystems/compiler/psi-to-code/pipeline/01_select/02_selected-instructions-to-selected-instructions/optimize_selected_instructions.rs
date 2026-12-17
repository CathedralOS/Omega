/*
Selected optimization runs the requested structural rewrites and catalog slice,
then publishes the current instructions and completed analyses as `SelectedBody`.
An identity run publishes liveness and live ranges; a catalog slice also publishes
its allocation legality.
*/

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[macro_use]
extern crate selected_instruction_analyses;

#[path = "src/aegraph/mod.rs"]
pub(crate) mod aegraph;
mod optimization_output;
#[path = "src/pressure_order.rs"]
mod pressure_order;
#[path = "src/selected_rewrites/mod.rs"]
mod selected_rewrites;

#[cfg(feature = "dag-trial")]
pub use aegraph::trial::{GraphComparison, GraphReuse, GraphScreen, begin_graph_trial};
pub use optimization_output::SelectedInstructionOptimizationError;
pub use selected_rewrites::StructuralRewriteError;

use crate::selected_rewrites::structural_rewrites::{is_structural, run_structural_rewrites};
use crate::selected_rewrites::{
    SELECTED_STAGE_RULE_CATALOG, SelectedOptimizationInput, SelectedProgramView,
    SelectedStageRuleRows, run_pre_allocation_optimizations, run_selected_lowering_optimizations,
    stage_optimized_live_ranges, stage_optimized_liveness,
};
use optimization_core::{OptimizationExecutionPhase, OptimizationSelections};
use selected_instruction_analyses::{
    AllocatorAvailabilityRequirement, SelectedOptimizationRecord, SelectedProgramRef,
    StagedOptimizedAllocationLegality, ValidatedAllocationLegality, ValidatedLiveRanges,
    ValidatedLiveness, admit_optimized_allocation_legality, admit_optimized_live_ranges,
    admit_optimized_liveness, publish_legality, publish_live_ranges,
    stage_optimized_allocation_legality,
};
pub use selected_instructions::RetainedSelection;
use selected_instructions::SelectedProgram;

/// The allocation handoff and, on explicit request, the inputs for independent replay.
pub struct OptimizedSelection {
    pub program: selected_body::SelectedBody,
    pub replay: Option<Box<RetainedSelection>>,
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
pub fn optimize_selected_instructions(
    selected: selected_instruction_body::SelectedInstructionBody,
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
    let initial_plan = std::sync::Arc::clone(&program.plan);
    crate::selected_rewrites::call_inlining::normalize_baseline_simd(
        &mut program,
        &register_environment,
        &selections,
    )
    .map_err(SelectedInstructionOptimizationError::StructuralRewrite)?;
    let after_simd = body
        .retains_stage_inputs()
        .then(|| std::sync::Arc::clone(&program.plan));
    crate::selected_rewrites::vector_promotion::normalize_baseline_addressing(
        &mut program,
        &register_environment,
        &selections,
    )
    .map_err(SelectedInstructionOptimizationError::StructuralRewrite)?;
    let post_baseline_plan = std::sync::Arc::clone(&program.plan);
    let mut record = SelectedOptimizationRecord::default();
    if let Some(plan) =
        run_structural_rewrites(&program, custody, &register_environment, &selections)
            .map_err(SelectedInstructionOptimizationError::StructuralRewrite)?
    {
        record.selected_lowering_output = Some(
            selected_instructions::SelectedInstructionPlanHandle::of(&plan),
        );
        program.plan = plan;
    }
    selected_instructions::verify_selected_plan_invariants(&program.plan)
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
    let liveness =
        stage_optimized_liveness(input).map_err(SelectedInstructionOptimizationError::Liveness)?;
    let ranges = stage_optimized_live_ranges(liveness)
        .map_err(SelectedInstructionOptimizationError::LiveRanges)?;
    let publish = |facts: selected_body::SelectedFactsParts| {
        let replay = after_simd.map(|after_simd| {
            Box::new(RetainedSelection {
                selected: initial_plan,
                after_simd,
                after_addressing: post_baseline_plan,
                after_structural: std::sync::Arc::clone(&verified_input_plan),
                optimized: std::sync::Arc::clone(&facts.selected.plan),
            })
        });
        OptimizedSelection {
            program: selected_body::SelectedBody::new(
                selected_body::issuer::SELECTED_BODY,
                body,
                facts,
            ),
            replay,
        }
    };
    let selections = ranges.selections();
    if !has_executed_selections(selections) {
        #[cfg(feature = "dag-bytes")]
        census.finish(&verified_input_plan);
        return Ok(publish(publish_live_ranges(ranges)));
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
    let availability = availability_for_phase(phase)?;
    let legality = stage_optimized_allocation_legality(ranges, availability)
        .map_err(SelectedInstructionOptimizationError::Legality)?;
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
    Ok(publish(publish_legality(current)))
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
    use std::sync::Arc;

    let mut contracts = Arc::clone(&input.contracts);
    if !contracts.all_selected_value_ranges().is_empty() {
        let mut changed = Vec::new();
        for (position, before) in input.functions.iter().enumerate() {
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
    selected_instructions::SelectedInstructionPlan {
        contracts,
        psi: input.psi,
        work_schedule: input.work_schedule,
        target: input.target,
        entry: input.entry,
        functions: functions.into(),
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
    use selected_instructions::{
        SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
        SelectedInstructionProvenance, StagedOptimizedCustodyCore, VirtualRegister,
        VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{IntegerValue, ObligationId, OperationId, ScalarType, ValueId};
    use std::sync::Arc;
    use target::NativeTarget;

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
}
