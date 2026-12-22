// Interprocedural constant-argument specialization for private internal callees.
//
// When direct internal call sites pass compile-time constant integer or boolean
// arguments (`MaterializeI64`, optionally copied via `CopyI64`) into an acyclic
// private internal callee, and those parameters control branches, comparisons,
// selects, shifts, multiplies, divides, or remainders inside the callee, we
// clone the callee once per distinct `(callee, paying_constant_arguments)`
// tuple, materialize the constant(s) at the clone's entry, simplify dead
// branches/CFG immediately, and redirect matching direct call sites to the
// specialized clone.
//
// Strict fail-closed eligibility and code-size budgets bound cloning:
// - Exported entries, callbacks, boundary owners, checked-assembly bodies,
//   indirect-callable bodies, foreign-call bodies, and recursive SCCs are never
//   cloned.
// - Callees larger than `MAX_SPECIALIZABLE_CALLEE_INSTRUCTIONS` or
//   `MAX_SPECIALIZABLE_CALLEE_BLOCKS` are skipped.
// - At most `MAX_CLONES_PER_CALLEE` distinct constant tuples per callee and
//   `MAX_TOTAL_CLONES_PER_MODULE` clones across the whole module are emitted.

use super::baseline_simd::{
    MachineIndex, build_inline_env, compute_bottom_up_order, total_instructions,
};
use super::{
    EdgeCopyRows, fold_edge_transfer_chains, merge_single_predecessor_blocks,
    thread_trivial_jump_blocks,
};
use crate::selected_rewrites::structural_rewrites::{StructuralRewriteError, instruction_from_row};
use crate::selected_rewrites::vector_promotion::fold_constant_branches_in_function;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterClassId, RegisterOperandAccess, RegisterViewId};
use selected_instructions::compaction::{prune_dead_metadata, renumber_function};
use selected_instructions::{
    SelectedBlockId, SelectedCallTarget, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance, SelectedOperand,
    SelectedTerminator, SelectedValueTransport, SpecializedCalleeRecord, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction, terminator_instruction_mut,
    terminator_successors, terminator_successors_mut,
};
use semantic_vocabulary::{IntegerValue, MachineId, ScalarType};
use target_vocabulary::{NativeCallOrigin, NativeCallTarget};

pub(crate) const MAX_SPECIALIZABLE_CALLEE_INSTRUCTIONS: usize = 256;
pub(crate) const MAX_SPECIALIZABLE_CALLEE_BLOCKS: usize = 64;
pub(crate) const MAX_CLONES_PER_CALLEE: usize = 4;
pub(crate) const MAX_TOTAL_CLONES_PER_MODULE: usize = 32;
const MAX_PAYOFF_PROPAGATION_PASSES: usize = 4;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct ConstantParameterBinding {
    parameter_register: VirtualRegisterId,
    constant_value: u64,
    signed: bool,
}

impl ConstantParameterBinding {
    fn integer_value(self) -> IntegerValue {
        if self.signed {
            IntegerValue::Signed(self.constant_value as i64 as i128)
        } else {
            IntegerValue::Unsigned(u128::from(self.constant_value))
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct SpecializationKey {
    callee: MachineId,
    bindings: Vec<ConstantParameterBinding>,
}

struct PlannedClone {
    key: SpecializationKey,
    clone_machine: MachineId,
}

struct CallSiteRewrite {
    caller_index: usize,
    block_index: usize,
    instruction_index: Option<usize>, // `None` for terminator `TailCall`.
    instruction_id: SelectedInstructionId,
    clone_machine: MachineId,
}

/// Runs bounded interprocedural constant-argument specialization over
/// `functions`, appending newly created specialized clones and redirecting
/// eligible direct internal call sites to them.
pub(crate) fn specialize_constant_arguments(
    functions: &mut Vec<SelectedFunction>,
    existing_max_machine: MachineId,
    environment: &ValidatedTargetRegisterEnvironment,
    is_internal_callee: impl Fn(MachineId) -> bool + Sync,
    is_checked_assembly: impl Fn(MachineId) -> bool + Sync,
) -> Result<Vec<SpecializedCalleeRecord>, StructuralRewriteError> {
    if functions.len() < 2 {
        return Ok(Vec::new());
    }
    let keys = environment.selected_keys();
    let Some(materialize_row) = environment.constraint(keys.materialize_i64) else {
        return Ok(Vec::new());
    };
    let Some(materialize_operand) = materialize_row.operands.first() else {
        return Ok(Vec::new());
    };
    let materialize_class = materialize_operand.class;
    let inline_env = build_inline_env(environment)?;
    let edge_copy_rows = EdgeCopyRows {
        copy_i64_row: inline_env.copy_row,
        copy_i64_class: inline_env.copy_class,
        copy_128: inline_env.copy_128,
        copy_256: inline_env.copy_256,
        copy_512: inline_env.copy_512,
    };

    let machines = MachineIndex::new(functions);
    let schedule = compute_bottom_up_order(functions, &machines);
    let parallel = functions.len() > 1 && worker_budget::current_workers() > 1;

    // Precompute per-callee eligibility and paying scalar entry parameters in parallel.
    let inspect_callee = |(callee_index, callee): (usize, &SelectedFunction)| {
        if schedule.in_cycle[callee_index]
            || !is_internal_callee(callee.machine)
            || is_checked_assembly(callee.machine)
            || !callee_is_specializable(callee)
        {
            return None;
        }
        let params = collect_paying_scalar_entry_parameters(callee, materialize_class);
        (!params.is_empty()).then_some(params)
    };
    let callee_entry_params: Vec<Option<Vec<(RegisterViewId, VirtualRegisterId)>>> = if parallel {
        use worker_budget::prelude::*;
        functions
            .par_iter()
            .enumerate()
            .map(inspect_callee)
            .collect()
    } else {
        functions.iter().enumerate().map(inspect_callee).collect()
    };

    if callee_entry_params.iter().all(Option::is_none) {
        return Ok(Vec::new());
    }

    struct CandidateCallSite {
        caller_index: usize,
        block_index: usize,
        instruction_index: Option<usize>,
        instruction_id: SelectedInstructionId,
        callee_index: usize,
        key: SpecializationKey,
    }

    let collect_caller_candidates = |(caller_index, caller): (usize, &SelectedFunction)| {
        let mut candidates = Vec::new();
        if is_checked_assembly(caller.machine) {
            return candidates;
        }
        let caller_constants = collect_single_def_constants(caller);
        if caller_constants.is_empty() {
            return candidates;
        }
        for (block_index, block) in caller.blocks.iter().enumerate() {
            for (inst_pos, instruction) in block.instructions.iter().enumerate() {
                if let Some(callee_machine) = direct_internal_call_target(instruction)
                    && let Some((callee_index, key)) = match_call_site_specialization(
                        caller,
                        caller_index,
                        instruction,
                        callee_machine,
                        &caller_constants,
                        &machines,
                        &callee_entry_params,
                    )
                {
                    candidates.push(CandidateCallSite {
                        caller_index,
                        block_index,
                        instruction_index: Some(inst_pos),
                        instruction_id: instruction.id,
                        callee_index,
                        key,
                    });
                }
            }
            let term_inst = terminator_instruction(&block.terminator);
            if matches!(block.terminator, SelectedTerminator::TailCall { .. })
                && let Some(callee_machine) = direct_internal_call_target(term_inst)
                && let Some((callee_index, key)) = match_call_site_specialization(
                    caller,
                    caller_index,
                    term_inst,
                    callee_machine,
                    &caller_constants,
                    &machines,
                    &callee_entry_params,
                )
            {
                candidates.push(CandidateCallSite {
                    caller_index,
                    block_index,
                    instruction_index: None,
                    instruction_id: term_inst.id,
                    callee_index,
                    key,
                });
            }
        }
        candidates
    };
    let caller_candidate_lists: Vec<Vec<CandidateCallSite>> = if parallel {
        use worker_budget::prelude::*;
        functions
            .par_iter()
            .enumerate()
            .map(collect_caller_candidates)
            .collect()
    } else {
        functions
            .iter()
            .enumerate()
            .map(collect_caller_candidates)
            .collect()
    };

    let mut next_machine_raw = functions
        .iter()
        .map(|function| function.machine.get())
        .max()
        .unwrap_or(0)
        .max(existing_max_machine.get());
    let mut clones_per_callee = vec![0usize; functions.len()];
    let mut planned_clones: Vec<PlannedClone> = Vec::new();
    let mut rewrites: Vec<CallSiteRewrite> = Vec::new();

    // Assign clone IDs deterministically in caller / block / instruction order.
    for candidate in caller_candidate_lists.into_iter().flatten() {
        let clone_machine =
            if let Some(existing) = planned_clones.iter().find(|plan| plan.key == candidate.key) {
                existing.clone_machine
            } else {
                if clones_per_callee[candidate.callee_index] >= MAX_CLONES_PER_CALLEE
                    || planned_clones.len() >= MAX_TOTAL_CLONES_PER_MODULE
                {
                    continue;
                }
                let Some(next_raw) = next_machine_raw.checked_add(1) else {
                    continue;
                };
                let Some(fresh_machine) = MachineId::new(next_raw) else {
                    continue;
                };
                next_machine_raw = next_raw;
                clones_per_callee[candidate.callee_index] += 1;
                planned_clones.push(PlannedClone {
                    key: candidate.key,
                    clone_machine: fresh_machine,
                });
                fresh_machine
            };
        rewrites.push(CallSiteRewrite {
            caller_index: candidate.caller_index,
            block_index: candidate.block_index,
            instruction_index: candidate.instruction_index,
            instruction_id: candidate.instruction_id,
            clone_machine,
        });
    }

    if planned_clones.is_empty() {
        return Ok(Vec::new());
    }

    // Materialize every planned clone and simplify its CFG / dead branches in parallel.
    let build_and_simplify = |planned: &PlannedClone| {
        let Some(callee_index) = machines.function(planned.key.callee) else {
            return Err(StructuralRewriteError::custody_because(
                "planned specialized callee missing from function roster",
            ));
        };
        let mut specialized = build_specialized_clone(
            &functions[callee_index],
            planned.clone_machine,
            &planned.key.bindings,
            materialize_row,
            materialize_class,
        )?;
        simplify_specialized_clone(&mut specialized, environment, &edge_copy_rows)?;
        Ok((
            specialized,
            SpecializedCalleeRecord {
                clone: planned.clone_machine,
                original: planned.key.callee,
            },
        ))
    };
    let built: Vec<(SelectedFunction, SpecializedCalleeRecord)> =
        if planned_clones.len() > 1 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            planned_clones
                .par_iter()
                .map(build_and_simplify)
                .collect::<Result<Vec<_>, _>>()?
        } else {
            planned_clones
                .iter()
                .map(build_and_simplify)
                .collect::<Result<Vec<_>, _>>()?
        };
    let mut specialized_functions = Vec::with_capacity(built.len());
    let mut records = Vec::with_capacity(built.len());
    for (specialized, record) in built {
        specialized_functions.push(specialized);
        records.push(record);
    }

    // Redirect all planned direct call sites in callers.
    for rewrite in rewrites {
        let caller = &mut functions[rewrite.caller_index];
        let instruction = match rewrite.instruction_index {
            Some(inst_pos) => &mut caller.blocks[rewrite.block_index].instructions[inst_pos],
            None => terminator_instruction_mut(&mut caller.blocks[rewrite.block_index].terminator),
        };
        redirect_direct_call_instruction(instruction, rewrite.clone_machine)?;
        for contract in &mut caller.calls {
            if contract.instruction == rewrite.instruction_id {
                contract.call.target = NativeCallTarget::Machine(rewrite.clone_machine);
            }
        }
    }

    functions.extend(specialized_functions);
    Ok(records)
}

#[allow(clippy::too_many_arguments)]
fn match_call_site_specialization(
    caller: &SelectedFunction,
    caller_index: usize,
    instruction: &SelectedInstruction,
    callee_machine: MachineId,
    caller_constants: &[Option<IntegerValue>],
    machines: &MachineIndex,
    callee_entry_params: &[Option<Vec<(RegisterViewId, VirtualRegisterId)>>],
) -> Option<(usize, SpecializationKey)> {
    let callee_index = machines.function(callee_machine)?;
    if callee_index == caller_index {
        return None;
    }
    let paying_params = callee_entry_params[callee_index].as_deref()?;
    if !call_contract_allows_specialization(caller, instruction.id, callee_machine) {
        return None;
    }

    let mut bindings = Vec::new();
    for operand in &instruction.operands {
        if operand.access != RegisterOperandAccess::Use {
            continue;
        }
        let Some(view) = operand.fixed_view else {
            continue;
        };
        let Some(&(_, param_register)) = paying_params
            .iter()
            .find(|&&(param_view, _)| param_view == view)
        else {
            continue;
        };
        let Some(constant) = caller_constants
            .get(operand.virtual_register.0 as usize)
            .copied()
            .flatten()
        else {
            continue;
        };
        let Some((constant_value, signed)) = integer_value_to_u64(constant) else {
            continue;
        };
        bindings.push(ConstantParameterBinding {
            parameter_register: param_register,
            constant_value,
            signed,
        });
    }

    if bindings.is_empty() {
        return None;
    }
    bindings.sort_unstable();
    bindings.dedup();

    Some((
        callee_index,
        SpecializationKey {
            callee: callee_machine,
            bindings,
        },
    ))
}

fn callee_is_specializable(callee: &SelectedFunction) -> bool {
    if !callee.normalized_foreign_calls.is_empty() || !callee.boundary_settlements.is_empty() {
        return false;
    }
    if callee.blocks.is_empty()
        || callee.blocks.len() > MAX_SPECIALIZABLE_CALLEE_BLOCKS
        || total_instructions(callee) > MAX_SPECIALIZABLE_CALLEE_INSTRUCTIONS
    {
        return false;
    }
    if callee
        .virtual_registers
        .iter()
        .any(|register| matches!(register.origin, VirtualRegisterOrigin::ActivationOwner))
    {
        return false;
    }
    // Refuse callees containing indirect callable invocations because Stage 14
    // `callable_invocations` indexes sites by original `MachineId`.
    if callee
        .calls
        .iter()
        .any(|contract| matches!(contract.call.target, NativeCallTarget::Callable { .. }))
    {
        return false;
    }
    true
}

fn call_contract_allows_specialization(
    caller: &SelectedFunction,
    instruction_id: SelectedInstructionId,
    callee_machine: MachineId,
) -> bool {
    let mut matching = caller
        .calls
        .iter()
        .filter(|contract| contract.instruction == instruction_id);
    let Some(contract) = matching.next() else {
        return false;
    };
    if matching.next().is_some() {
        return false;
    }
    matches!(contract.call.source, NativeCallOrigin::Authored)
        && contract.call.suspension_crossing.is_none()
        && contract.call.target == NativeCallTarget::Machine(callee_machine)
}

fn direct_internal_call_target(instruction: &SelectedInstruction) -> Option<MachineId> {
    let SelectedCallTarget::Machine(callee) = instruction.kind.call_target()? else {
        return None;
    };
    if matches!(
        instruction.kind,
        SelectedInstructionKind::CallUnit { .. }
            | SelectedInstructionKind::CallScalar { .. }
            | SelectedInstructionKind::CallAggregate { .. }
            | SelectedInstructionKind::TailCall { .. }
    ) {
        Some(callee)
    } else {
        None
    }
}

fn redirect_direct_call_instruction(
    instruction: &mut SelectedInstruction,
    clone_machine: MachineId,
) -> Result<(), StructuralRewriteError> {
    if let SelectedInstructionKind::CallUnit { target }
    | SelectedInstructionKind::CallScalar { target }
    | SelectedInstructionKind::CallAggregate { target }
    | SelectedInstructionKind::TailCall { target } = &mut instruction.kind
    {
        *target = SelectedCallTarget::Machine(clone_machine);
        Ok(())
    } else {
        Err(StructuralRewriteError::custody_because(
            "expected direct internal call instruction during constant specialization",
        ))
    }
}

fn integer_value_to_u64(value: IntegerValue) -> Option<(u64, bool)> {
    match value {
        IntegerValue::Unsigned(raw) => u64::try_from(raw).ok().map(|narrow| (narrow, false)),
        IntegerValue::Signed(raw) => i64::try_from(raw).ok().map(|narrow| (narrow as u64, true)),
    }
}

/// Computes single-definition compile-time integer/boolean constants in `caller`
/// by tracking `MaterializeI64` and `CopyI64` over non-redefined virtual registers.
fn collect_single_def_constants(caller: &SelectedFunction) -> Vec<Option<IntegerValue>> {
    let max_vreg = caller
        .virtual_registers
        .iter()
        .map(|register| register.id.0 as usize)
        .max()
        .map_or(0, |max_id| max_id + 1);
    if max_vreg == 0 {
        return Vec::new();
    }

    let mut def_counts = vec![0u32; max_vreg];
    for register in &caller.virtual_registers {
        if register.origin.is_entry_defined() || register.entry_fixed_view.is_some() {
            def_counts[register.id.0 as usize] =
                def_counts[register.id.0 as usize].saturating_add(1);
        }
    }
    for block in &caller.blocks {
        for instruction in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            for defined in instruction.vreg_defs() {
                if let Some(count) = def_counts.get_mut(defined.0 as usize) {
                    *count = count.saturating_add(1);
                }
            }
        }
        for successor in terminator_successors(&block.terminator) {
            for binding in &successor.bindings {
                if let SelectedValueTransport::Registers { parameter, .. } = binding.transport
                    && let Some(count) = def_counts.get_mut(parameter.0 as usize)
                {
                    *count = count.saturating_add(1);
                }
            }
        }
    }

    let mut constants: Vec<Option<IntegerValue>> = vec![None; max_vreg];
    let mut found_any = false;
    for block in &caller.blocks {
        for instruction in &block.instructions {
            if let SelectedInstructionKind::MaterializeI64 { value } = instruction.kind
                && instruction.operands.len() == 1
                && instruction.operands[0].access == RegisterOperandAccess::Def
            {
                let defined = instruction.operands[0].virtual_register.0 as usize;
                if def_counts.get(defined).copied() == Some(1) {
                    constants[defined] = Some(value);
                    found_any = true;
                }
            }
        }
    }
    if !found_any {
        return Vec::new();
    }

    // Propagate through single-def `CopyI64` chains.
    for _ in 0..MAX_PAYOFF_PROPAGATION_PASSES {
        let mut changed = false;
        for block in &caller.blocks {
            for instruction in &block.instructions {
                if instruction.kind == SelectedInstructionKind::CopyI64
                    && instruction.operands.len() == 2
                    && instruction.operands[0].access == RegisterOperandAccess::Def
                    && instruction.operands[1].access == RegisterOperandAccess::Use
                {
                    let destination = instruction.operands[0].virtual_register.0 as usize;
                    let source = instruction.operands[1].virtual_register.0 as usize;
                    if def_counts.get(destination).copied() == Some(1)
                        && constants[destination].is_none()
                        && let Some(value) = constants.get(source).copied().flatten()
                    {
                        constants[destination] = Some(value);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    constants
}

/// Returns `(entry_fixed_view, parameter_vreg)` for every scalar integer/bool
/// entry parameter of `callee` that actually pays off inside `callee` (controls
/// a branch, compare, select, multiply, divide, remainder, shift, or rotate).
fn collect_paying_scalar_entry_parameters(
    callee: &SelectedFunction,
    materialize_class: RegisterClassId,
) -> Vec<(RegisterViewId, VirtualRegisterId)> {
    let mut candidates = Vec::new();
    for register in &callee.virtual_registers {
        let VirtualRegisterOrigin::EntryParameter { .. } = register.origin else {
            continue;
        };
        let Some(view) = register.entry_fixed_view else {
            continue;
        };
        if register.class != materialize_class {
            continue;
        }
        let is_integer_or_bool = matches!(
            register.scalar_type,
            ScalarType::Boolean | ScalarType::Integer(_)
        );
        if !is_integer_or_bool {
            continue;
        }
        candidates.push((view, register.id));
    }
    if candidates.is_empty() {
        return Vec::new();
    }

    let max_vreg = callee
        .virtual_registers
        .iter()
        .map(|register| register.id.0 as usize)
        .max()
        .map_or(0, |max_id| max_id + 1);

    let mut paying = Vec::new();
    let mut tainted = vec![false; max_vreg];
    for &(view, param_vreg) in &candidates {
        tainted.fill(false);
        if (param_vreg.0 as usize) < max_vreg {
            tainted[param_vreg.0 as usize] = true;
        }
        if parameter_pays_off_in_callee(callee, &mut tainted) {
            paying.push((view, param_vreg));
        }
    }
    paying
}

fn parameter_pays_off_in_callee(callee: &SelectedFunction, tainted: &mut [bool]) -> bool {
    for _ in 0..MAX_PAYOFF_PROPAGATION_PASSES {
        let mut newly_tainted = false;
        for block in &callee.blocks {
            for instruction in &block.instructions {
                let uses_tainted = instruction
                    .vreg_uses()
                    .any(|register| tainted.get(register.0 as usize).copied().unwrap_or(false));
                if !uses_tainted {
                    continue;
                }
                if instruction_kind_pays_off(instruction.kind) {
                    return true;
                }
                if instruction_kind_propagates_payoff(instruction.kind) {
                    for defined in instruction.vreg_defs() {
                        if let Some(slot) = tainted.get_mut(defined.0 as usize)
                            && !*slot
                        {
                            *slot = true;
                            newly_tainted = true;
                        }
                    }
                }
            }
            let term_inst = terminator_instruction(&block.terminator);
            let term_uses_tainted = term_inst
                .vreg_uses()
                .any(|register| tainted.get(register.0 as usize).copied().unwrap_or(false));
            if term_uses_tainted && instruction_kind_pays_off(term_inst.kind) {
                return true;
            }
            for successor in terminator_successors(&block.terminator) {
                for binding in &successor.bindings {
                    if let SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = binding.transport
                        && tainted.get(argument.0 as usize).copied().unwrap_or(false)
                        && let Some(slot) = tainted.get_mut(parameter.0 as usize)
                        && !*slot
                    {
                        *slot = true;
                        newly_tainted = true;
                    }
                }
            }
        }
        if !newly_tainted {
            break;
        }
    }
    false
}

/// High-payoff operations where a compile-time constant operand enables dead
/// branch elimination, loop-bound folding, constant division/modulo magic
/// strength reduction, or shift/multiply folding.
fn instruction_kind_pays_off(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CompareI64Zero
            | SelectedInstructionKind::CompareI64
            | SelectedInstructionKind::CompareI64Immediate { .. }
            | SelectedInstructionKind::CompareShiftedI64 { .. }
            | SelectedInstructionKind::CompareShiftedI32 { .. }
            | SelectedInstructionKind::TestShiftedI64 { .. }
            | SelectedInstructionKind::TestShiftedI32 { .. }
            | SelectedInstructionKind::ConditionalCompareI64 { .. }
            | SelectedInstructionKind::ConditionalCompareI64Immediate { .. }
            | SelectedInstructionKind::BranchIfNonZeroI64
            | SelectedInstructionKind::BranchIfZeroI64
            | SelectedInstructionKind::SelectI64 { .. }
            | SelectedInstructionKind::SelectTransformedI64 { .. }
            | SelectedInstructionKind::WrappingMultiplyI64
            | SelectedInstructionKind::ExactMultiplyI64 { .. }
            | SelectedInstructionKind::SaturatingMultiply { .. }
            | SelectedInstructionKind::MultiplyHighU64
            | SelectedInstructionKind::MultiplyHighI64
            | SelectedInstructionKind::WrappingMultiplyI64Immediate { .. }
            | SelectedInstructionKind::ExactMultiplyI64Immediate { .. }
            | SelectedInstructionKind::ExactDivideU64 { .. }
            | SelectedInstructionKind::ExactRemainderU64 { .. }
            | SelectedInstructionKind::WrappingDivideI64 { .. }
            | SelectedInstructionKind::WrappingRemainderI64 { .. }
            | SelectedInstructionKind::ExactDivideI64 { .. }
            | SelectedInstructionKind::ExactRemainderI64 { .. }
            | SelectedInstructionKind::SaturatingDivide { .. }
            | SelectedInstructionKind::SaturatingRemainder { .. }
            | SelectedInstructionKind::WrappingShiftLeftI64
            | SelectedInstructionKind::WrappingShiftRightI64
            | SelectedInstructionKind::WrappingShiftRightU64
            | SelectedInstructionKind::Bmi2WrappingShiftI64 { .. }
            | SelectedInstructionKind::Bmi2ExactShiftI64 { .. }
            | SelectedInstructionKind::ExactShiftLeftI64 { .. }
            | SelectedInstructionKind::ExactShiftRightI64 { .. }
            | SelectedInstructionKind::ExactShiftRightU64 { .. }
            | SelectedInstructionKind::ShiftLeftI64Immediate { .. }
            | SelectedInstructionKind::ShiftRightU64Immediate { .. }
            | SelectedInstructionKind::ShiftRightI64Immediate { .. }
            | SelectedInstructionKind::RotateRightI64Immediate { .. }
            | SelectedInstructionKind::RotateRightI32Immediate { .. }
    )
}

/// Pure scalar operations that preserve constant-specialization payoff toward a
/// downstream compare/branch/loop-bound/shift/multiply/divide. Stores, calls,
/// and returns intentionally do NOT propagate payoff.
fn instruction_kind_propagates_payoff(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::ZeroExtendU8
            | SelectedInstructionKind::ZeroExtendU16
            | SelectedInstructionKind::ZeroExtendU32
            | SelectedInstructionKind::SignExtendI8
            | SelectedInstructionKind::SignExtendI16
            | SelectedInstructionKind::SignExtendI32
            | SelectedInstructionKind::ExtendIntegerWord(_)
            | SelectedInstructionKind::WrappingAddI64
            | SelectedInstructionKind::WrappingSubtractI64
            | SelectedInstructionKind::WrappingAddI64Immediate { .. }
            | SelectedInstructionKind::WrappingSubtractI64Immediate { .. }
            | SelectedInstructionKind::ExactAddI64 { .. }
            | SelectedInstructionKind::ExactSubtractI64 { .. }
            | SelectedInstructionKind::ExactAddI64Immediate { .. }
            | SelectedInstructionKind::ExactSubtractI64Immediate { .. }
            | SelectedInstructionKind::BitwiseAndI64
            | SelectedInstructionKind::BitwiseOrI64
            | SelectedInstructionKind::BitwiseXorI64
            | SelectedInstructionKind::BitwiseNotI64
            | SelectedInstructionKind::BitwiseAndI64Immediate { .. }
            | SelectedInstructionKind::BitwiseOrI64Immediate { .. }
            | SelectedInstructionKind::BitwiseXorI64Immediate { .. }
            | SelectedInstructionKind::BitwiseAndI64Mask { .. }
            | SelectedInstructionKind::ExtractBitsU64 { .. }
    )
}

fn build_specialized_clone(
    callee: &SelectedFunction,
    clone_machine: MachineId,
    bindings: &[ConstantParameterBinding],
    materialize_row: &register_model::RegisterInstructionConstraint,
    materialize_class: RegisterClassId,
) -> Result<SelectedFunction, StructuralRewriteError> {
    let mut specialized = callee.clone();
    specialized.machine = clone_machine;

    let entry_block_index = specialized
        .block_index(specialized.entry_block)
        .ok_or_else(|| {
            StructuralRewriteError::custody_because("specialized callee has no valid entry block")
        })?;

    let base_vreg_id = specialized
        .virtual_registers
        .iter()
        .map(|register| register.id.0)
        .max()
        .map_or(0, |max_id| max_id + 1);
    let base_inst_id = specialized
        .instructions_and_terminators()
        .map(|instruction| instruction.id.0)
        .max()
        .map_or(0, |max_id| max_id + 1);

    let entry_provenance = entry_materialization_provenance(&specialized, specialized.entry_block);
    let mut substitutions: Vec<(VirtualRegisterId, VirtualRegisterId)> =
        Vec::with_capacity(bindings.len());
    let mut inserted_instructions: Vec<SelectedInstruction> = Vec::with_capacity(bindings.len());

    for (binding_offset, binding) in bindings.iter().enumerate() {
        let param_register = specialized
            .virtual_registers
            .iter()
            .find(|register| register.id == binding.parameter_register)
            .cloned()
            .ok_or_else(|| {
                StructuralRewriteError::custody_because(
                    "specialized parameter register missing in cloned callee",
                )
            })?;
        let VirtualRegisterOrigin::EntryParameter { source_value, .. } = param_register.origin
        else {
            return Err(StructuralRewriteError::custody_because(
                "specialized parameter register is not an EntryParameter",
            ));
        };
        let constant_vreg = VirtualRegisterId(base_vreg_id + binding_offset as u32);
        let mat_inst_id = SelectedInstructionId(base_inst_id + binding_offset as u32);

        specialized.virtual_registers.push(VirtualRegister {
            id: constant_vreg,
            scalar_type: param_register.scalar_type,
            class: materialize_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: mat_inst_id,
                source_value,
            },
            definition_site: param_register.definition_site,
            entry_fixed_view: None,
        });

        let mat_instruction = instruction_from_row(
            mat_inst_id,
            SelectedInstructionKind::MaterializeI64 {
                value: binding.integer_value(),
            },
            &[constant_vreg],
            entry_provenance.clone(),
            materialize_row,
        )?;
        inserted_instructions.push(mat_instruction);
        substitutions.push((binding.parameter_register, constant_vreg));
    }

    // Rewrite every use of each specialized entry parameter to its materialized
    // constant register across all blocks, terminators, and successor edges.
    for block in specialized.blocks.iter_mut() {
        for instruction in &mut block.instructions {
            substitute_uses_in_operands(&mut instruction.operands, &substitutions);
        }
        let term_inst = terminator_instruction_mut(&mut block.terminator);
        substitute_uses_in_operands(&mut term_inst.operands, &substitutions);
        for successor in terminator_successors_mut(&mut block.terminator) {
            for binding in &mut successor.bindings {
                if let SelectedValueTransport::Registers { argument, .. } = &mut binding.transport
                    && let Some(&(_, replacement)) = substitutions
                        .iter()
                        .find(|&&(original, _)| original == *argument)
                {
                    *argument = replacement;
                }
            }
        }
    }

    // Prepend the constant materializations at entry_block start.
    let entry_block = &mut specialized.blocks[entry_block_index];
    inserted_instructions.append(&mut entry_block.instructions);
    entry_block.instructions = inserted_instructions;

    Ok(specialized)
}

fn entry_materialization_provenance(
    function: &SelectedFunction,
    entry_block: SelectedBlockId,
) -> SelectedInstructionProvenance {
    let block = function
        .block(entry_block)
        .expect("entry block exists in cloned callee");
    let source_provenance = block
        .instructions
        .first()
        .map(|instruction| &instruction.provenance)
        .unwrap_or_else(|| &terminator_instruction(&block.terminator).provenance);
    SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: source_provenance.operations.clone(),
            values: Vec::new(),
            edges: Vec::new(),
            obligations: Vec::new(),
            work: Vec::new(),
        },
    )
}

fn substitute_uses_in_operands(
    operands: &mut [SelectedOperand],
    substitutions: &[(VirtualRegisterId, VirtualRegisterId)],
) {
    for operand in operands {
        if operand.access != RegisterOperandAccess::Use {
            continue;
        }
        if let Some(&(_, replacement)) = substitutions
            .iter()
            .find(|&&(original, _)| original == operand.virtual_register)
        {
            operand.virtual_register = replacement;
        }
    }
}

fn simplify_specialized_clone(
    specialized: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    edge_copy_rows: &EdgeCopyRows<'_>,
) -> Result<(), StructuralRewriteError> {
    if fold_constant_branches_in_function(specialized, environment, false) {
        thread_trivial_jump_blocks(specialized);
        fold_edge_transfer_chains(specialized, edge_copy_rows)?;
        merge_single_predecessor_blocks(specialized);
        thread_trivial_jump_blocks(specialized);
    } else {
        fold_edge_transfer_chains(specialized, edge_copy_rows)?;
        merge_single_predecessor_blocks(specialized);
    }
    prune_dead_metadata(specialized);
    renumber_function(specialized);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
    use operation_evidence::provenance::EffectLink;
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedCallContract, SelectedFunctionContracts,
        SelectedSuccessor, SelectedSuccessorRole, verify_selected_function_invariants,
    };
    use semantic_vocabulary::{BlockId, EdgeId, IntegerSign, IntegerType, OperationId, ValueId};
    use std::sync::Arc;
    use target::NativeTarget;
    use target_vocabulary::{CallSiteOwner, LegalizedScalarCall, TerminalPsiProvenance};

    fn test_environment() -> ValidatedTargetRegisterEnvironment {
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap()
    }

    fn i64_type() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap())
    }

    fn find_call_scalar_row(
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> (
        &register_model::RegisterInstructionConstraint,
        RegisterViewId,
        RegisterViewId,
    ) {
        let keys = environment.selected_keys();
        let call_row = keys
            .call_scalar
            .iter()
            .filter_map(|key| environment.constraint(*key))
            .find(|row| {
                row.operands
                    .iter()
                    .filter(|operand| operand.access == RegisterOperandAccess::Use)
                    .count()
                    == 1
                    && row
                        .operands
                        .iter()
                        .filter(|operand| operand.access == RegisterOperandAccess::Def)
                        .count()
                        == 1
            })
            .expect("target has 1-arg 1-ret CallScalar row");
        let arg_view = call_row
            .operands
            .iter()
            .find(|operand| operand.access == RegisterOperandAccess::Use)
            .unwrap()
            .fixed_view
            .unwrap();
        let ret_view = call_row
            .operands
            .iter()
            .find(|operand| operand.access == RegisterOperandAccess::Def)
            .unwrap()
            .fixed_view
            .unwrap();
        (call_row, arg_view, ret_view)
    }

    /// Builds a private callee that branches on `param == 16`, returning 111 on
    /// the equal arm and 222 on the non-equal arm.
    fn build_branching_callee(
        environment: &ValidatedTargetRegisterEnvironment,
        machine: MachineId,
        arg_view: RegisterViewId,
        ret_view: RegisterViewId,
    ) -> SelectedFunction {
        let keys = environment.selected_keys();
        let mat_row = environment.constraint(keys.materialize_i64).unwrap();
        let cmp_imm_row = environment.constraint(keys.compare_i64_immediate).unwrap();
        let branch_zero_row = environment.constraint(keys.conditional_branch).unwrap();
        let ret_row = environment.constraint(keys.return_i64).unwrap();
        let gpr_class = mat_row.operands[0].class;

        let param_vreg = VirtualRegisterId(0);
        let fast_vreg = VirtualRegisterId(1);
        let slow_vreg = VirtualRegisterId(2);

        let op_cmp = OperationId::new(20).unwrap();
        let op_fast = OperationId::new(21).unwrap();
        let op_slow = OperationId::new(22).unwrap();
        let edge_eq = EdgeId::new(201).unwrap();
        let edge_ne = EdgeId::new(202).unwrap();
        let edge_ret_fast = EdgeId::new(203).unwrap();
        let edge_ret_slow = EdgeId::new(204).unwrap();

        let prov = |operation: OperationId| {
            SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![operation],
                    values: Vec::new(),
                    edges: Vec::new(),
                    obligations: Vec::new(),
                    work: Vec::new(),
                },
            )
        };

        let cmp_inst = instruction_from_row(
            SelectedInstructionId(0),
            SelectedInstructionKind::CompareI64Immediate {
                immediate: IntegerValue::Signed(16),
            },
            &[param_vreg],
            prov(op_cmp),
            cmp_imm_row,
        )
        .unwrap();
        let br_inst = instruction_from_row(
            SelectedInstructionId(1),
            SelectedInstructionKind::ConditionalBranchZero,
            &[],
            prov(op_cmp),
            branch_zero_row,
        )
        .unwrap();
        let fast_mat = instruction_from_row(
            SelectedInstructionId(2),
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Signed(111),
            },
            &[fast_vreg],
            prov(op_fast),
            mat_row,
        )
        .unwrap();
        let mut fast_ret = instruction_from_row(
            SelectedInstructionId(3),
            SelectedInstructionKind::ReturnScalar,
            &[fast_vreg],
            prov(op_fast),
            ret_row,
        )
        .unwrap();
        fast_ret.operands[0].fixed_view = Some(ret_view);

        let slow_mat = instruction_from_row(
            SelectedInstructionId(4),
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Signed(222),
            },
            &[slow_vreg],
            prov(op_slow),
            mat_row,
        )
        .unwrap();
        let mut slow_ret = instruction_from_row(
            SelectedInstructionId(5),
            SelectedInstructionKind::ReturnScalar,
            &[slow_vreg],
            prov(op_slow),
            ret_row,
        )
        .unwrap();
        slow_ret.operands[0].fixed_view = Some(ret_view);

        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine,
                attachment: None,
                provenance: TerminalPsiProvenance {
                    operations: vec![op_cmp, op_fast, op_slow],
                    edges: vec![edge_eq, edge_ne, edge_ret_fast, edge_ret_slow],
                },
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    VirtualRegister {
                        id: param_vreg,
                        scalar_type: i64_type(),
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: Some(arg_view),
                    },
                    VirtualRegister {
                        id: fast_vreg,
                        scalar_type: i64_type(),
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(2),
                            source_value: ValueId::new(2).unwrap(),
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: slow_vreg,
                        scalar_type: i64_type(),
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(4),
                            source_value: ValueId::new(3).unwrap(),
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![cmp_inst],
                    terminator: SelectedTerminator::ConditionalBranchZero {
                        instruction: br_inst,
                        when_zero: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(edge_eq),
                            block: SelectedBlockId(1),
                            source_target: BlockId::new(2).unwrap(),
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: Vec::new(),
                        },
                        when_nonzero: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(edge_ne),
                            block: SelectedBlockId(2),
                            source_target: BlockId::new(3).unwrap(),
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: Vec::new(),
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![fast_mat],
                    terminator: SelectedTerminator::Return {
                        instruction: fast_ret,
                        psi_return_edge: edge_ret_fast,
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![slow_mat],
                    terminator: SelectedTerminator::Return {
                        instruction: slow_ret,
                        psi_return_edge: edge_ret_slow,
                    },
                },
            ]
            .into(),
        }
    }

    /// Builds a caller that calls `callee` once per element of `call_args`:
    /// `Some(constant)` passes `MaterializeI64 { value: constant }`, while
    /// `None` passes the caller's own entry parameter.
    fn build_caller_with_calls(
        environment: &ValidatedTargetRegisterEnvironment,
        caller_machine: MachineId,
        callee_machine: MachineId,
        call_args: &[Option<i64>],
    ) -> SelectedFunction {
        let keys = environment.selected_keys();
        let mat_row = environment.constraint(keys.materialize_i64).unwrap();
        let ret_row = environment.constraint(keys.return_i64).unwrap();
        let (call_row, arg_view, ret_view) = find_call_scalar_row(environment);
        let gpr_class = mat_row.operands[0].class;

        let entry_param = VirtualRegisterId(0);
        let mut virtual_registers = vec![VirtualRegister {
            id: entry_param,
            scalar_type: i64_type(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: Some(arg_view),
        }];
        let mut next_vreg = 1u32;
        let mut next_inst = 0u32;
        let mut next_val = 2u64;
        let mut operations = Vec::new();
        let mut instructions = Vec::new();
        let mut calls = Vec::new();
        let mut last_result = entry_param;

        for (call_offset, arg) in call_args.iter().enumerate() {
            let op_id = OperationId::new(10 + call_offset as u64).unwrap();
            operations.push(op_id);
            let prov = SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![op_id],
                    values: Vec::new(),
                    edges: Vec::new(),
                    obligations: Vec::new(),
                    work: Vec::new(),
                },
            );
            let arg_vreg = match *arg {
                Some(constant) => {
                    let vreg = VirtualRegisterId(next_vreg);
                    next_vreg += 1;
                    let inst_id = SelectedInstructionId(next_inst);
                    next_inst += 1;
                    let value_id = ValueId::new(next_val).unwrap();
                    next_val += 1;
                    virtual_registers.push(VirtualRegister {
                        id: vreg,
                        scalar_type: i64_type(),
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: inst_id,
                            source_value: value_id,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    });
                    instructions.push(
                        instruction_from_row(
                            inst_id,
                            SelectedInstructionKind::MaterializeI64 {
                                value: IntegerValue::Signed(i128::from(constant)),
                            },
                            &[vreg],
                            prov.clone(),
                            mat_row,
                        )
                        .unwrap(),
                    );
                    vreg
                }
                None => entry_param,
            };

            let ret_vreg = VirtualRegisterId(next_vreg);
            next_vreg += 1;
            let call_id = SelectedInstructionId(next_inst);
            next_inst += 1;
            let ret_val = ValueId::new(next_val).unwrap();
            next_val += 1;
            virtual_registers.push(VirtualRegister {
                id: ret_vreg,
                scalar_type: i64_type(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: call_id,
                    source_value: ret_val,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            let call_registers: Vec<VirtualRegisterId> = call_row
                .operands
                .iter()
                .map(|operand| match operand.access {
                    RegisterOperandAccess::Use => arg_vreg,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef => ret_vreg,
                })
                .collect();
            let call_inst = instruction_from_row(
                call_id,
                SelectedInstructionKind::CallScalar {
                    target: SelectedCallTarget::Machine(callee_machine),
                },
                &call_registers,
                prov,
                call_row,
            )
            .unwrap();
            instructions.push(call_inst);
            calls.push(SelectedCallContract {
                instruction: call_id,
                owner: CallSiteOwner::Operation(op_id),
                call: LegalizedScalarCall {
                    suspension_crossing: None,
                    source: NativeCallOrigin::Authored,
                    target: NativeCallTarget::Machine(callee_machine),
                    arguments: Vec::new(),
                    result_placement: None,
                    structural_result: None,
                    call_plan: evaluate_call_plan(
                        CallingPolicy::MicrosoftX64,
                        &CallSignature {
                            parameters: Vec::new(),
                            result: None,
                        },
                    )
                    .unwrap(),
                    descriptor_origins: Vec::new(),
                    access_bindings: Vec::new(),
                    claim_transfers: Vec::new(),
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
                effect: EffectLink {
                    input: 0,
                    output: 1,
                },
                ownership: Vec::new(),
                inline_path: Default::default(),
            });
            last_result = ret_vreg;
        }

        let ret_id = SelectedInstructionId(next_inst);
        let ret_edge = EdgeId::new(100).unwrap();
        let mut ret_inst = instruction_from_row(
            ret_id,
            SelectedInstructionKind::ReturnScalar,
            &[last_result],
            SelectedInstructionProvenance::default(),
            ret_row,
        )
        .unwrap();
        ret_inst.operands[0].fixed_view = Some(ret_view);

        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: caller_machine,
                attachment: None,
                provenance: TerminalPsiProvenance {
                    operations,
                    edges: vec![ret_edge],
                },
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls,
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: ret_inst,
                    psi_return_edge: ret_edge,
                },
            }]
            .into(),
        }
    }

    #[test]
    fn specializes_private_callee_on_constant_branch_argument_and_eliminates_dead_branch() {
        let environment = test_environment();
        let (_, arg_view, ret_view) = find_call_scalar_row(&environment);
        let caller_machine = MachineId::new(1).unwrap();
        let callee_machine = MachineId::new(2).unwrap();

        let caller =
            build_caller_with_calls(&environment, caller_machine, callee_machine, &[Some(16)]);
        let callee = build_branching_callee(&environment, callee_machine, arg_view, ret_view);
        verify_selected_function_invariants(&caller).unwrap();
        verify_selected_function_invariants(&callee).unwrap();

        let mut functions = vec![caller, callee];
        let records = specialize_constant_arguments(
            &mut functions,
            callee_machine,
            &environment,
            |machine| machine == callee_machine,
            |_| false,
        )
        .unwrap();

        assert_eq!(records.len(), 1);
        let clone_machine = records[0].clone;
        assert_eq!(records[0].original, callee_machine);
        assert_ne!(clone_machine, callee_machine);
        assert_eq!(functions.len(), 3);

        // Caller's call instruction and call contract both target the specialized clone.
        let rewritten_caller = &functions[0];
        let call_targets: Vec<MachineId> = rewritten_caller
            .instructions()
            .filter_map(direct_internal_call_target)
            .collect();
        assert_eq!(call_targets, vec![clone_machine]);
        assert_eq!(
            rewritten_caller.calls[0].call.target,
            NativeCallTarget::Machine(clone_machine)
        );
        verify_selected_function_invariants(rewritten_caller).unwrap();

        // Specialized clone folded the `width == 16` branch into a single block returning 111.
        let clone = functions
            .iter()
            .find(|function| function.machine == clone_machine)
            .expect("specialized clone present");
        verify_selected_function_invariants(clone).unwrap();
        assert_eq!(
            clone.blocks.len(),
            1,
            "dead branch should be eliminated and blocks merged"
        );
        assert!(clone.instructions().any(|instruction| {
            matches!(
                instruction.kind,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Signed(111)
                }
            )
        }));
        assert!(!clone.instructions().any(|instruction| {
            matches!(
                instruction.kind,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Signed(222)
                }
            )
        }));
    }

    #[test]
    fn deduplicates_identical_constant_argument_tuples_into_one_clone() {
        let environment = test_environment();
        let (_, arg_view, ret_view) = find_call_scalar_row(&environment);
        let caller_machine = MachineId::new(1).unwrap();
        let callee_machine = MachineId::new(2).unwrap();

        let caller = build_caller_with_calls(
            &environment,
            caller_machine,
            callee_machine,
            &[Some(16), Some(16), Some(32)],
        );
        let callee = build_branching_callee(&environment, callee_machine, arg_view, ret_view);
        let mut functions = vec![caller, callee];

        let records = specialize_constant_arguments(
            &mut functions,
            callee_machine,
            &environment,
            |machine| machine == callee_machine,
            |_| false,
        )
        .unwrap();

        assert_eq!(
            records.len(),
            2,
            "two calls with 16 share one clone, plus one clone for 32"
        );
        let call_targets: Vec<MachineId> = functions[0]
            .instructions()
            .filter_map(direct_internal_call_target)
            .collect();
        assert_eq!(call_targets.len(), 3);
        assert_eq!(call_targets[0], call_targets[1]);
        assert_ne!(call_targets[0], call_targets[2]);
        assert_eq!(call_targets[0], records[0].clone);
        assert_eq!(call_targets[2], records[1].clone);
        for function in &functions {
            verify_selected_function_invariants(function).unwrap();
        }
    }

    #[test]
    fn does_not_clone_for_non_constant_argument() {
        let environment = test_environment();
        let (_, arg_view, ret_view) = find_call_scalar_row(&environment);
        let caller_machine = MachineId::new(1).unwrap();
        let callee_machine = MachineId::new(2).unwrap();

        let caller = build_caller_with_calls(&environment, caller_machine, callee_machine, &[None]);
        let callee = build_branching_callee(&environment, callee_machine, arg_view, ret_view);
        let mut functions = vec![caller, callee];

        let records = specialize_constant_arguments(
            &mut functions,
            callee_machine,
            &environment,
            |machine| machine == callee_machine,
            |_| false,
        )
        .unwrap();

        assert!(records.is_empty());
        assert_eq!(functions.len(), 2);
        let call_targets: Vec<MachineId> = functions[0]
            .instructions()
            .filter_map(direct_internal_call_target)
            .collect();
        assert_eq!(call_targets, vec![callee_machine]);
    }

    #[test]
    fn does_not_clone_for_unused_constant_argument() {
        let environment = test_environment();
        let keys = environment.selected_keys();
        let mat_row = environment.constraint(keys.materialize_i64).unwrap();
        let ret_row = environment.constraint(keys.return_i64).unwrap();
        let (_, arg_view, ret_view) = find_call_scalar_row(&environment);
        let gpr_class = mat_row.operands[0].class;

        let caller_machine = MachineId::new(1).unwrap();
        let callee_machine = MachineId::new(2).unwrap();
        let caller =
            build_caller_with_calls(&environment, caller_machine, callee_machine, &[Some(16)]);

        // Callee accepts an entry parameter but never uses it.
        let param_vreg = VirtualRegisterId(0);
        let ret_vreg = VirtualRegisterId(1);
        let mat_inst = instruction_from_row(
            SelectedInstructionId(0),
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Signed(42),
            },
            &[ret_vreg],
            SelectedInstructionProvenance::default(),
            mat_row,
        )
        .unwrap();
        let mut ret_inst = instruction_from_row(
            SelectedInstructionId(1),
            SelectedInstructionKind::ReturnScalar,
            &[ret_vreg],
            SelectedInstructionProvenance::default(),
            ret_row,
        )
        .unwrap();
        ret_inst.operands[0].fixed_view = Some(ret_view);
        let callee = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: callee_machine,
                attachment: None,
                provenance: TerminalPsiProvenance {
                    operations: Vec::new(),
                    edges: vec![EdgeId::new(200).unwrap()],
                },
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    VirtualRegister {
                        id: param_vreg,
                        scalar_type: i64_type(),
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: Some(arg_view),
                    },
                    VirtualRegister {
                        id: ret_vreg,
                        scalar_type: i64_type(),
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(0),
                            source_value: ValueId::new(2).unwrap(),
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![mat_inst],
                terminator: SelectedTerminator::Return {
                    instruction: ret_inst,
                    psi_return_edge: EdgeId::new(200).unwrap(),
                },
            }]
            .into(),
        };

        let mut functions = vec![caller, callee];
        let records = specialize_constant_arguments(
            &mut functions,
            callee_machine,
            &environment,
            |machine| machine == callee_machine,
            |_| false,
        )
        .unwrap();

        assert!(records.is_empty());
        assert_eq!(functions.len(), 2);
    }

    #[test]
    fn does_not_clone_recursive_callee() {
        let environment = test_environment();
        let (call_row, arg_view, ret_view) = find_call_scalar_row(&environment);
        let caller_machine = MachineId::new(1).unwrap();
        let callee_machine = MachineId::new(2).unwrap();

        let caller =
            build_caller_with_calls(&environment, caller_machine, callee_machine, &[Some(16)]);
        let mut callee = build_branching_callee(&environment, callee_machine, arg_view, ret_view);
        // Add a self-recursive call to block 2 so the callee is in a cyclic SCC.
        let self_call_ret = VirtualRegisterId(3);
        let self_call_id = SelectedInstructionId(6);
        let gpr_class = callee.virtual_registers[0].class;
        callee.virtual_registers.push(VirtualRegister {
            id: self_call_ret,
            scalar_type: i64_type(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: self_call_id,
                source_value: ValueId::new(4).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        let call_registers: Vec<VirtualRegisterId> = call_row
            .operands
            .iter()
            .map(|operand| match operand.access {
                RegisterOperandAccess::Use => VirtualRegisterId(0),
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef => self_call_ret,
            })
            .collect();
        let self_call = instruction_from_row(
            self_call_id,
            SelectedInstructionKind::CallScalar {
                target: SelectedCallTarget::Machine(callee_machine),
            },
            &call_registers,
            SelectedInstructionProvenance::default(),
            call_row,
        )
        .unwrap();
        callee.blocks[2].instructions.insert(0, self_call);

        let mut functions = vec![caller, callee];
        let records = specialize_constant_arguments(
            &mut functions,
            callee_machine,
            &environment,
            |machine| machine == callee_machine,
            |_| false,
        )
        .unwrap();

        assert!(records.is_empty());
        assert_eq!(functions.len(), 2);
    }

    #[test]
    fn enforces_callee_size_and_clone_count_budgets_and_protects_exported_entries() {
        let environment = test_environment();
        let keys = environment.selected_keys();
        let mat_row = environment.constraint(keys.materialize_i64).unwrap();
        let (_, arg_view, ret_view) = find_call_scalar_row(&environment);
        let caller_machine = MachineId::new(1).unwrap();
        let callee_machine = MachineId::new(2).unwrap();

        // 1. Exported / non-internal callee is never cloned.
        let caller =
            build_caller_with_calls(&environment, caller_machine, callee_machine, &[Some(16)]);
        let callee = build_branching_callee(&environment, callee_machine, arg_view, ret_view);
        let mut functions = vec![caller, callee.clone()];
        let records = specialize_constant_arguments(
            &mut functions,
            callee_machine,
            &environment,
            |_| false,
            |_| false,
        )
        .unwrap();
        assert!(records.is_empty());

        // 2. Over-budget callee (> MAX_SPECIALIZABLE_CALLEE_INSTRUCTIONS) is never cloned.
        let mut oversized = callee.clone();
        let gpr_class = oversized.virtual_registers[0].class;
        for extra_index in 0..(MAX_SPECIALIZABLE_CALLEE_INSTRUCTIONS + 4) {
            let vreg = VirtualRegisterId(10 + extra_index as u32);
            let inst_id = SelectedInstructionId(10 + extra_index as u32);
            oversized.virtual_registers.push(VirtualRegister {
                id: vreg,
                scalar_type: i64_type(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: inst_id,
                    source_value: ValueId::new(10 + extra_index as u64).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            oversized.blocks[1].instructions.push(
                instruction_from_row(
                    inst_id,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Signed(0),
                    },
                    &[vreg],
                    SelectedInstructionProvenance::default(),
                    mat_row,
                )
                .unwrap(),
            );
        }
        let caller =
            build_caller_with_calls(&environment, caller_machine, callee_machine, &[Some(16)]);
        let mut functions = vec![caller, oversized];
        let records = specialize_constant_arguments(
            &mut functions,
            callee_machine,
            &environment,
            |machine| machine == callee_machine,
            |_| false,
        )
        .unwrap();
        assert!(records.is_empty());

        // 3. Per-callee clone cap (MAX_CLONES_PER_CALLEE = 4): 6 distinct constants produce 4 clones.
        let many_caller = build_caller_with_calls(
            &environment,
            caller_machine,
            callee_machine,
            &[Some(1), Some(2), Some(3), Some(4), Some(5), Some(6)],
        );
        let mut functions = vec![many_caller, callee];
        let records = specialize_constant_arguments(
            &mut functions,
            callee_machine,
            &environment,
            |machine| machine == callee_machine,
            |_| false,
        )
        .unwrap();
        assert_eq!(records.len(), MAX_CLONES_PER_CALLEE);
        let call_targets: Vec<MachineId> = functions[0]
            .instructions()
            .filter_map(direct_internal_call_target)
            .collect();
        assert_eq!(call_targets.len(), 6);
        assert_eq!(call_targets[4], callee_machine);
        assert_eq!(call_targets[5], callee_machine);
    }
}
