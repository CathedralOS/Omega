/*
We promote direct internal `CallUnit` / `CallScalar` instructions in strict
tail position into sibling `SelectedTerminator::TailCall` terminators right
after `jump_contraction::contract` inside Stage 05.

Running after jump contraction catches tail calls that originally ended with
erased `ReleaseReference` no-ops and a trivial `Jump` to a single-predecessor
`Return` block, while keeping block ordering and fallthrough layout intact.
*/

use super::super::{SelectedFunction, SelectedInstructionKind, ValueLocation, row};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::scalar_call_abi::tail_call_key;
use calling_conventions::{CallingPolicy, IndirectPointerLocation, ValuePlacement};
use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedCallTarget, SelectedInstruction, SelectedInstructionProvenance, SelectedTerminator,
    VirtualRegisterId, terminator_instruction, terminator_successors,
};
use target_vocabulary::CallSiteOwner;

fn placement_uses_registers_only(placement: &ValuePlacement) -> bool {
    placement.locations.iter().all(|location| {
        matches!(
            location,
            ValueLocation::Register { .. }
                | ValueLocation::Indirect {
                    pointer: IndirectPointerLocation::Register(_),
                    copy_stack_byte_offset: None,
                    ..
                }
        )
    })
}

fn count_vreg_uses(function: &SelectedFunction) -> Vec<u32> {
    let mut counts = vec![0u32; function.virtual_registers.len()];
    let mut bump = |reg: VirtualRegisterId| {
        if let Some(slot) = counts.get_mut(reg.0 as usize) {
            *slot = slot.saturating_add(1);
        }
    };
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if op.access != RegisterOperandAccess::Def {
                    bump(op.virtual_register);
                }
            }
        }
        let term = terminator_instruction(&block.terminator);
        for op in &term.operands {
            if op.access != RegisterOperandAccess::Def {
                bump(op.virtual_register);
            }
        }
        for succ in terminator_successors(&block.terminator) {
            for binding in &succ.bindings {
                if let selected_instructions::SelectedValueTransport::Registers {
                    argument, ..
                } = binding.transport
                {
                    bump(argument);
                }
            }
            for sb in &succ.structural_bindings {
                match sb.transport {
                    selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Register(r),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Register(r),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::WholeValue {
                        argument: r,
                        ..
                    } => bump(r),
                    _ => {}
                }
            }
            if let Some(case) = &succ.structural_case {
                if let selected_instructions::SelectedCaseDispatchSource::Borrowed {
                    pointer, ..
                } = case.source
                {
                    bump(pointer);
                }
                for payload in &case.payloads {
                    if let selected_instructions::SelectedCasePayloadTransport::Registers {
                        argument,
                        ..
                    } = payload.transport
                    {
                        bump(argument);
                    }
                }
            }
        }
    }
    counts
}

fn is_pure_identity_copy(inst: &SelectedInstruction) -> bool {
    matches!(
        inst.kind,
        SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::CopyFloat64
            | SelectedInstructionKind::Float64ToVector128
            | SelectedInstructionKind::Vector128ToFloat64
    ) && inst.operands.len() == 2
        && inst.operands[0].access == RegisterOperandAccess::Use
        && inst.operands[1].access == RegisterOperandAccess::Def
}

fn merge_tail_provenance(
    target: &mut SelectedInstructionProvenance,
    extra: &SelectedInstructionProvenance,
) {
    let mut data = target.clone().into_data();
    let extra_data = extra.clone().into_data();
    data.values.extend(extra_data.values);
    data.edges.extend(extra_data.edges);
    data.obligations.extend(extra_data.obligations);
    data.work.extend(extra_data.work);
    *target = SelectedInstructionProvenance::from_data(data);
}

pub(crate) fn promote(
    function: &mut SelectedFunction,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    hardware_entry: Option<terminal_psi::AssemblyHardwareEntry>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> Result<(), SelectedInstructionError> {
    if hardware_entry.is_some()
        || !function.local_storage_slots.is_empty()
        || source
            .structural
            .as_ref()
            .and_then(|signature| signature.result.as_ref())
            .is_some()
    {
        return Ok(());
    }
    let native_policy = CallingPolicy::native_for_target(environment.target());
    if source.call_plan.policy != native_policy
        || !source
            .call_plan
            .parameters
            .iter()
            .all(placement_uses_registers_only)
    {
        return Ok(());
    }

    let catalog = environment.constraints();
    let physical = environment.physical();
    let use_counts = count_vreg_uses(function);
    let max_inst_id = function
        .instructions_and_terminators()
        .map(|inst| inst.id.0 as usize)
        .max()
        .unwrap_or(0);
    let mut has_mem_access = vec![false; max_inst_id + 1];
    for access in &function.memory_accesses {
        if let Some(flag) = has_mem_access.get_mut(access.instruction.0 as usize) {
            *flag = true;
        }
    }

    let mut any_changed = false;
    for block_index in 0..function.blocks.len() {
        let (ret_inst, psi_return_edge) = match &function.blocks[block_index].terminator {
            SelectedTerminator::Return {
                instruction,
                psi_return_edge,
            } => (instruction.clone(), *psi_return_edge),
            _ => continue,
        };
        if has_mem_access
            .get(ret_inst.id.0 as usize)
            .copied()
            .unwrap_or(false)
        {
            continue;
        }

        let block_id = function.blocks[block_index].id;
        let insts = &function.blocks[block_index].instructions;
        if insts.is_empty() {
            continue;
        }

        // Locate the candidate `CallUnit` or `CallScalar` at the tail of the block,
        // skipping only pure single-use identity copies of the scalar call result.
        let (call_idx, is_scalar) = match ret_inst.kind {
            SelectedInstructionKind::ReturnUnit => {
                let idx = insts.len() - 1;
                if !matches!(
                    insts[idx].kind,
                    SelectedInstructionKind::CallUnit {
                        target: SelectedCallTarget::Machine(_)
                    }
                ) {
                    continue;
                }
                (idx, false)
            }
            SelectedInstructionKind::ReturnScalar => {
                let [ret_op] = ret_inst.operands.as_slice() else {
                    continue;
                };
                let mut cur_reg = ret_op.virtual_register;
                let mut cursor = insts.len();
                let mut single_use_ok = true;
                while cursor > 0 {
                    let prev = &insts[cursor - 1];
                    if is_pure_identity_copy(prev)
                        && prev.operands[1].virtual_register == cur_reg
                        && !has_mem_access
                            .get(prev.id.0 as usize)
                            .copied()
                            .unwrap_or(false)
                    {
                        if use_counts.get(cur_reg.0 as usize).copied().unwrap_or(2) != 1 {
                            single_use_ok = false;
                            break;
                        }
                        cur_reg = prev.operands[0].virtual_register;
                        cursor -= 1;
                    } else {
                        break;
                    }
                }
                if !single_use_ok || cursor == 0 {
                    continue;
                }
                let call_idx = cursor - 1;
                let call_inst = &insts[call_idx];
                if !matches!(
                    call_inst.kind,
                    SelectedInstructionKind::CallScalar {
                        target: SelectedCallTarget::Machine(_)
                    }
                ) || call_inst.operands.last().is_none_or(|op| {
                    op.access != RegisterOperandAccess::Def || op.virtual_register != cur_reg
                }) || use_counts.get(cur_reg.0 as usize).copied().unwrap_or(2) != 1
                {
                    continue;
                }
                (call_idx, true)
            }
            _ => continue,
        };

        // Do not drop or reorder any boundary settlement at or after the call.
        if function.boundary_settlements.iter().any(|settlement| {
            settlement.block == block_id && (settlement.instruction_index as usize) >= call_idx
        }) {
            continue;
        }

        let call_inst = &insts[call_idx];
        let Some(callee) = call_inst.kind.machine_callee() else {
            continue;
        };
        let Some(contract) = function
            .calls
            .iter()
            .find(|contract| contract.instruction == call_inst.id)
        else {
            continue;
        };
        let CallSiteOwner::Operation(owner_op) = contract.owner else {
            continue;
        };
        if call_inst.provenance.operations.as_slice() != [owner_op] {
            continue;
        }
        // Collect any dead merged operations from removed trailing copies or `ret_inst`
        // (e.g. from jump contraction); we can only relocate them onto an immediately
        // preceding non-call instruction.
        let mut relocated_ops: Vec<semantic_vocabulary::OperationId> = Vec::new();
        for copy in &insts[call_idx + 1..] {
            relocated_ops.extend(copy.provenance.operations.iter().copied());
        }
        relocated_ops.extend(ret_inst.provenance.operations.iter().copied());
        if !relocated_ops.is_empty()
            && (call_idx == 0
                || insts[call_idx - 1].kind.call_target().is_some()
                || matches!(
                    insts[call_idx - 1].kind,
                    SelectedInstructionKind::NormalizedForeignCall { .. }
                ))
        {
            continue;
        }

        let call = &contract.call;
        if call.call_plan.policy != native_policy
            || !matches!(call.source, target_vocabulary::NativeCallOrigin::Authored)
            || call.target.machine() != Some(callee)
            || call.suspension_crossing.is_some()
            || !call.crash_continuations.is_empty()
            || call.structural_result.is_some()
            || !call
                .call_plan
                .parameters
                .iter()
                .all(placement_uses_registers_only)
        {
            continue;
        }
        let return_matches = if is_scalar {
            call.result_placement.is_some()
                && call.result_placement == source.call_plan.result
                && call.result_placement.as_ref().is_some_and(|placement| {
                    matches!(
                        placement.locations.as_slice(),
                        [ValueLocation::Register {
                            value_byte_offset: 0,
                            byte_size,
                            ..
                        }] if *byte_size == placement.shape.byte_size
                    )
                })
        } else {
            call.result_placement.is_none() && source.call_plan.result.is_none()
        };
        if !return_matches {
            continue;
        }

        let Some(tail_key) = tail_call_key(call, environment) else {
            continue;
        };
        let Ok(base_row) = row(catalog, tail_key) else {
            continue;
        };
        let Some(tail_constraint) =
            selected_instructions::calls::tail_call::instantiate_constraint(base_row, physical)
        else {
            continue;
        };
        let expected_inputs = tail_constraint.operands.len();
        let expected_call_ops = expected_inputs + usize::from(is_scalar);
        if call_inst.operands.len() != expected_call_ops
            || !call_inst.operands[..expected_inputs]
                .iter()
                .zip(&tail_constraint.operands)
                .all(|(actual, expected)| {
                    actual.access == RegisterOperandAccess::Use
                        && expected.access == RegisterOperandAccess::Use
                        && actual.class == expected.class
                        && actual.fixed_view == expected.fixed_view
                })
        {
            continue;
        }

        // All invariants verified — rewrite this block's tail call in place.
        let mut tail_inst = call_inst.clone();
        tail_inst.kind = SelectedInstructionKind::TailCall {
            target: SelectedCallTarget::Machine(callee),
        };
        tail_inst.constraint = tail_key;
        tail_inst.operands.truncate(expected_inputs);
        tail_inst.implicit_uses = tail_constraint.implicit_uses;
        tail_inst.implicit_defs = tail_constraint.implicit_defs;
        tail_inst.clobbers = tail_constraint.clobbers;
        for copy in &insts[call_idx + 1..] {
            merge_tail_provenance(&mut tail_inst.provenance, &copy.provenance);
        }
        merge_tail_provenance(&mut tail_inst.provenance, &ret_inst.provenance);

        let block = &mut function.blocks[block_index];
        block.instructions.truncate(call_idx);
        if !relocated_ops.is_empty() {
            let prev = block
                .instructions
                .last_mut()
                .ok_or_else(SelectedInstructionError::custody)?;
            let mut prev_data = prev.provenance.clone().into_data();
            prev_data.operations.extend(relocated_ops);
            prev.provenance = SelectedInstructionProvenance::from_data(prev_data);
        }
        block.terminator = SelectedTerminator::TailCall {
            instruction: tail_inst,
            psi_return_edge,
        };
        any_changed = true;
    }

    if any_changed {
        selected_instructions::compaction::prune_dead_metadata(function);
        selected_instructions::compaction::renumber_function(function);
    }
    Ok(())
}
