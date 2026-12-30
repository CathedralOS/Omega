// Post-contraction promotion of strict-tail internal `CallUnit` / `CallScalar` calls into `SelectedTerminator::TailCall`.
//
// Running after `jump_contraction::contract` catches tail calls that originally ended with
// erased `ReleaseReference` no-ops and a trivial `Jump` to a single-predecessor `Return`
// block, while keeping block ordering and fallthrough layout intact.

use super::super::{SelectedFunction, SelectedInstructionKind, ValueLocation, row};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::scalar_call_abi::tail_call_key_indexed;
use calling_conventions::{IndirectPointerLocation, ValuePlacement};
use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedCallTarget, SelectedInstruction, SelectedInstructionProvenance, SelectedTerminator,
    VirtualRegisterId, terminator_instruction, terminator_successors,
};
use semantic_vocabulary::OperationId;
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
            for operand in &inst.operands {
                if operand.access != RegisterOperandAccess::Def {
                    bump(operand.virtual_register);
                }
            }
        }
        let term = terminator_instruction(&block.terminator);
        for operand in &term.operands {
            if operand.access != RegisterOperandAccess::Def {
                bump(operand.virtual_register);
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
                        base: selected_instructions::SelectedAddressBase::Register(pointer_reg),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Register(pointer_reg),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::WholeValue {
                        argument: pointer_reg,
                        ..
                    } => bump(pointer_reg),
                    selected_instructions::SelectedStructuralTransport::Unused
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::Address { .. } => {}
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

fn is_pure_identity_copy(instruction: &SelectedInstruction) -> bool {
    matches!(
        instruction.kind,
        SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::CopyFloat64
            | SelectedInstructionKind::PackedCopy128Reg
            | SelectedInstructionKind::Float64ToVector128
            | SelectedInstructionKind::Vector128ToFloat64
    ) && instruction.operands.len() == 2
        && instruction.operands[0].access == RegisterOperandAccess::Use
        && instruction.operands[1].access == RegisterOperandAccess::Def
        && instruction.implicit_uses.is_empty()
        && instruction.implicit_defs.is_empty()
        && instruction.clobbers.is_empty()
}

fn can_host_relocated_provenance(previous_selected_instruction: &SelectedInstruction) -> bool {
    previous_selected_instruction.kind.call_target().is_none()
        && !previous_selected_instruction.kind.is_call_or_barrier()
        && !previous_selected_instruction.kind.effect().may_trap
        && !previous_selected_instruction
            .provenance
            .has_any_obligations()
        && !matches!(
            previous_selected_instruction.kind,
            SelectedInstructionKind::NormalizedForeignCall { .. }
                | SelectedInstructionKind::SaveFloatingControl { .. }
                | SelectedInstructionKind::RestoreFloatingControl { .. }
        )
}

struct PartitionedTailProvenance {
    tail: SelectedInstructionProvenance,
    relocated_ops: Vec<OperationId>,
    relocated_work: Vec<WorkSettlement>,
}

fn partition_tail_provenance<'a>(
    call_provenance: &SelectedInstructionProvenance,
    owner_op: OperationId,
    extras: impl IntoIterator<Item = &'a SelectedInstructionProvenance>,
) -> Option<PartitionedTailProvenance> {
    let mut tail = call_provenance.clone();
    let mut relocated_ops = Vec::new();
    let mut relocated_work = Vec::new();
    for extra in extras {
        tail.extend_values(extra.values_slice().iter().copied());
        tail.extend_edges(extra.edges_slice().iter().copied());
        tail.extend_obligations(extra.obligations_slice().iter().copied());
        tail.extend_inlined_obligations(extra.inlined_obligations().iter().copied());
        for &operation in extra.operations_slice() {
            if operation != owner_op {
                relocated_ops.push(operation);
            }
        }
        for settlement in extra.work_slice() {
            match settlement.site {
                PsiProvenance::Operation(operation) if operation != owner_op => {
                    relocated_work.push(*settlement);
                }
                PsiProvenance::Operation(_) | PsiProvenance::Edge(_) => tail.push_work(*settlement),
            }
        }
    }
    if !tail.work_settles_only_claimed_sites() {
        return None;
    }
    Some(PartitionedTailProvenance {
        tail,
        relocated_ops,
        relocated_work,
    })
}

fn attach_relocated_provenance(
    target: &SelectedInstructionProvenance,
    relocated_ops: Vec<OperationId>,
    relocated_work: Vec<WorkSettlement>,
) -> Option<SelectedInstructionProvenance> {
    let mut updated = target.clone();
    updated.extend_operations(relocated_ops);
    updated.extend_work(relocated_work);
    updated.work_settles_only_claimed_sites().then_some(updated)
}

fn has_candidate_tail_call(function: &SelectedFunction) -> bool {
    for block in &function.blocks {
        let SelectedTerminator::Return { instruction, .. } = &block.terminator else {
            continue;
        };
        let instructions = &block.instructions;
        if instructions.is_empty() {
            continue;
        }
        match instruction.kind {
            SelectedInstructionKind::ReturnUnit => {
                if matches!(
                    instructions[instructions.len() - 1].kind,
                    SelectedInstructionKind::CallUnit {
                        target: SelectedCallTarget::Machine(_)
                    }
                ) {
                    return true;
                }
            }
            SelectedInstructionKind::ReturnScalar => {
                let [ret_op] = instruction.operands.as_slice() else {
                    continue;
                };
                let mut current_register = ret_op.virtual_register;
                let mut cursor = instructions.len();
                while cursor > 0 {
                    let previous_cursor = &instructions[cursor - 1];
                    if is_pure_identity_copy(previous_cursor)
                        && previous_cursor.operands[1].virtual_register == current_register
                    {
                        current_register = previous_cursor.operands[0].virtual_register;
                        cursor -= 1;
                    } else {
                        break;
                    }
                }
                if cursor > 0 {
                    let call_instruction = &instructions[cursor - 1];
                    if matches!(
                        call_instruction.kind,
                        SelectedInstructionKind::CallScalar {
                            target: SelectedCallTarget::Machine(_)
                        }
                    ) && call_instruction.operands.last().is_some_and(|operand| {
                        operand.access == RegisterOperandAccess::Def
                            && operand.virtual_register == current_register
                    }) {
                        return true;
                    }
                }
            }
            SelectedInstructionKind::InvokeNoNormal { .. }
            | SelectedInstructionKind::TailCall { .. }
            | SelectedInstructionKind::HostedExitProcessI32
            | SelectedInstructionKind::HostedWriteByteI32 { .. }
            | SelectedInstructionKind::CallUnit { .. }
            | SelectedInstructionKind::MaterializeI64 { .. }
            | SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::ReturnAggregate { .. }
            | SelectedInstructionKind::CallScalar { .. }
            | SelectedInstructionKind::NormalizedForeignCall { .. }
            | SelectedInstructionKind::CallAggregate { .. }
            | selected_instructions::selected_instruction_family!(packed_memory)
            | selected_instructions::selected_instruction_family!(packed_float)
            | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
            | selected_instructions::selected_instruction_family!(packed_shifts)
            | selected_instructions::selected_instruction_family!(packed_width_changes)
            | selected_instructions::selected_instruction_family!(packed_permutation)
            | selected_instructions::selected_instruction_family!(packed_bitwise)
            | selected_instructions::selected_instruction_family!(packed_register)
            | selected_instructions::selected_instruction_family!(scalar_float)
            | selected_instructions::selected_instruction_family!(system)
            | selected_instructions::selected_instruction_family!(byte_sequence)
            | selected_instructions::selected_instruction_family!(frame_access)
            | selected_instructions::selected_instruction_family!(memory)
            | selected_instructions::selected_instruction_family!(branch)
            | selected_instructions::selected_instruction_family!(comparison)
            | selected_instructions::selected_instruction_family!(bit_count)
            | selected_instructions::selected_instruction_family!(shift)
            | selected_instructions::selected_instruction_family!(extension)
            | selected_instructions::selected_instruction_family!(bitwise)
            | selected_instructions::selected_instruction_family!(division)
            | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
        }
    }
    false
}

fn collect_sorted_foreign_call_ops(function: &SelectedFunction) -> Vec<OperationId> {
    let mut foreign_call_ops = Vec::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            if matches!(
                inst.kind,
                SelectedInstructionKind::NormalizedForeignCall { .. }
            ) {
                foreign_call_ops.extend(inst.provenance.operations_slice().iter().copied());
            }
        }
    }
    if foreign_call_ops.len() > 1 {
        if !foreign_call_ops.is_sorted() {
            foreign_call_ops.sort_unstable();
        }
        foreign_call_ops.dedup();
    }
    foreign_call_ops
}

pub(crate) fn promote(
    function: &mut SelectedFunction,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    hardware_entry: Option<terminal_psi::AssemblyHardwareEntry>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    call_key_index: &crate::instruction_selection::selection::call_abi::key_index::CallKeyIndex,
    register_flags: &mut Vec<bool>,
) -> Result<(), SelectedInstructionError> {
    if hardware_entry.is_some()
        || !function.local_storage_slots.is_empty()
        || function.calls.is_empty()
        || source
            .structural
            .as_ref()
            .and_then(|signature| signature.result.as_ref())
            .is_some()
    {
        return Ok(());
    }
    let caller_policy = source.call_plan.policy;
    if environment.call_keys(caller_policy, true).is_none()
        || !source
            .call_plan
            .parameters
            .iter()
            .all(placement_uses_registers_only)
    {
        return Ok(());
    }
    if !has_candidate_tail_call(function) {
        return Ok(());
    }

    let catalog = environment.constraints();
    let physical = environment.physical();
    let mut use_counts = None;
    let mut origin_index = None;
    let has_mem_access = if function.memory_accesses.is_empty() {
        Vec::new()
    } else {
        let max_inst_id = function
            .instructions_and_terminators()
            .map(|inst| inst.id.0 as usize)
            .max()
            .unwrap_or(0);
        let mut flags = vec![false; max_inst_id + 1];
        for access in &function.memory_accesses {
            if let Some(flag) = flags.get_mut(access.instruction.0 as usize) {
                *flag = true;
            }
        }
        flags
    };
    let mut foreign_call_ops: Option<Vec<OperationId>> = None;

    let mut any_changed = false;
    for block_index in 0..function.blocks.len() {
        let (return_instruction, psi_return_edge) = match &function.blocks[block_index].terminator {
            SelectedTerminator::Return {
                instruction,
                psi_return_edge,
            } => (instruction, *psi_return_edge),
            SelectedTerminator::EliminateEmpty { .. }
            | SelectedTerminator::InvokeNoNormal { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::Crash { .. }
            | SelectedTerminator::PrivilegeExit { .. }
            | SelectedTerminator::HostedExitProcess { .. }
            | SelectedTerminator::Jump { .. }
            | SelectedTerminator::ConditionalBranch { .. }
            | SelectedTerminator::ConditionalBranchZero { .. }
            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            | SelectedTerminator::TailCall { .. } => continue,
        };
        if has_mem_access
            .get(return_instruction.id.0 as usize)
            .copied()
            .unwrap_or(false)
        {
            continue;
        }

        let block_id = function.blocks[block_index].id;
        let instructions = &function.blocks[block_index].instructions;
        if instructions.is_empty() {
            continue;
        }

        // Locate the candidate `CallUnit` or `CallScalar` at the tail of the block,
        // skipping only pure single-use identity copies of the scalar call result.
        let (call_idx, is_scalar) = match return_instruction.kind {
            SelectedInstructionKind::ReturnUnit => {
                let last_index = instructions.len() - 1;
                if !matches!(
                    instructions[last_index].kind,
                    SelectedInstructionKind::CallUnit {
                        target: SelectedCallTarget::Machine(_)
                    }
                ) {
                    continue;
                }
                (last_index, false)
            }
            SelectedInstructionKind::ReturnScalar => {
                let [ret_op] = return_instruction.operands.as_slice() else {
                    continue;
                };
                let use_counts = use_counts.get_or_insert_with(|| count_vreg_uses(function));
                let origin_index = origin_index.get_or_insert_with(|| {
                    selected_instructions::compaction::OriginInstructionIndex::from_function(
                        function,
                    )
                });
                let mut current_register = ret_op.virtual_register;
                let mut cursor = instructions.len();
                let mut single_use_ok = true;
                while cursor > 0 {
                    let prev = &instructions[cursor - 1];
                    if is_pure_identity_copy(prev)
                        && prev.operands[1].virtual_register == current_register
                        && !origin_index.has_other(prev.id, current_register)
                        && !has_mem_access
                            .get(prev.id.0 as usize)
                            .copied()
                            .unwrap_or(false)
                    {
                        if use_counts
                            .get(current_register.0 as usize)
                            .copied()
                            .unwrap_or(2)
                            != 1
                        {
                            single_use_ok = false;
                            break;
                        }
                        current_register = prev.operands[0].virtual_register;
                        cursor -= 1;
                    } else {
                        break;
                    }
                }
                if !single_use_ok || cursor == 0 {
                    continue;
                }
                let call_idx = cursor - 1;
                let call_instruction = &instructions[call_idx];
                if !matches!(
                    call_instruction.kind,
                    SelectedInstructionKind::CallScalar {
                        target: SelectedCallTarget::Machine(_)
                    }
                ) || call_instruction.operands.last().is_none_or(|operand| {
                    operand.access != RegisterOperandAccess::Def
                        || operand.virtual_register != current_register
                }) || use_counts
                    .get(current_register.0 as usize)
                    .copied()
                    .unwrap_or(2)
                    != 1
                {
                    continue;
                }
                (call_idx, true)
            }
            SelectedInstructionKind::InvokeNoNormal { .. }
            | SelectedInstructionKind::TailCall { .. }
            | SelectedInstructionKind::HostedExitProcessI32
            | SelectedInstructionKind::HostedWriteByteI32 { .. }
            | SelectedInstructionKind::CallUnit { .. }
            | SelectedInstructionKind::MaterializeI64 { .. }
            | SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::ReturnAggregate { .. }
            | SelectedInstructionKind::CallScalar { .. }
            | SelectedInstructionKind::NormalizedForeignCall { .. }
            | SelectedInstructionKind::CallAggregate { .. }
            | selected_instructions::selected_instruction_family!(packed_memory)
            | selected_instructions::selected_instruction_family!(packed_float)
            | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
            | selected_instructions::selected_instruction_family!(packed_shifts)
            | selected_instructions::selected_instruction_family!(packed_width_changes)
            | selected_instructions::selected_instruction_family!(packed_permutation)
            | selected_instructions::selected_instruction_family!(packed_bitwise)
            | selected_instructions::selected_instruction_family!(packed_register)
            | selected_instructions::selected_instruction_family!(scalar_float)
            | selected_instructions::selected_instruction_family!(system)
            | selected_instructions::selected_instruction_family!(byte_sequence)
            | selected_instructions::selected_instruction_family!(frame_access)
            | selected_instructions::selected_instruction_family!(memory)
            | selected_instructions::selected_instruction_family!(branch)
            | selected_instructions::selected_instruction_family!(comparison)
            | selected_instructions::selected_instruction_family!(bit_count)
            | selected_instructions::selected_instruction_family!(shift)
            | selected_instructions::selected_instruction_family!(extension)
            | selected_instructions::selected_instruction_family!(bitwise)
            | selected_instructions::selected_instruction_family!(division)
            | selected_instructions::selected_instruction_family!(integer_arithmetic) => continue,
        };

        // Do not drop or reorder any boundary settlement at or after the call.
        if function.boundary_settlements.iter().any(|settlement| {
            settlement.block == block_id && (settlement.instruction_index as usize) >= call_idx
        }) {
            continue;
        }

        let call_instruction = &instructions[call_idx];
        let Some(callee) = call_instruction.kind.machine_callee() else {
            continue;
        };
        let Some(contract) = function
            .calls
            .iter()
            .find(|contract| contract.instruction == call_instruction.id)
        else {
            continue;
        };
        let CallSiteOwner::Operation(owner_op) = contract.owner else {
            continue;
        };
        if call_instruction.provenance.operations_slice() != [owner_op] {
            continue;
        }
        // Partition dead merged operations and their matching operation work
        // settlements from removed trailing copies and `ret_inst` (for example,
        // from jump contraction). Non-owner operations and their work move
        // together onto the immediately preceding safe instruction so every
        // `WorkSettlement` stays attached to the instruction claiming its site.
        let Some(partitioned) = partition_tail_provenance(
            &call_instruction.provenance,
            owner_op,
            instructions[call_idx + 1..]
                .iter()
                .map(|copy| &copy.provenance)
                .chain(std::iter::once(&return_instruction.provenance)),
        ) else {
            continue;
        };
        let relocated_prev_provenance =
            if !partitioned.relocated_ops.is_empty() || !partitioned.relocated_work.is_empty() {
                if call_idx == 0 {
                    continue;
                }
                let prev = &instructions[call_idx - 1];
                if !can_host_relocated_provenance(prev) {
                    continue;
                }
                if !prev.provenance.operations_slice().is_empty() {
                    let sorted_foreign_call_ops = foreign_call_ops
                        .get_or_insert_with(|| collect_sorted_foreign_call_ops(function));
                    if prev
                        .provenance
                        .operations_slice()
                        .iter()
                        .any(|operation| sorted_foreign_call_ops.binary_search(operation).is_ok())
                    {
                        continue;
                    }
                }
                let Some(updated) = attach_relocated_provenance(
                    &prev.provenance,
                    partitioned.relocated_ops,
                    partitioned.relocated_work,
                ) else {
                    continue;
                };
                Some(updated)
            } else {
                None
            };

        let call = &contract.call;
        if call.call_plan.policy != caller_policy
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

        let Some(tail_key) = tail_call_key_indexed(call, environment, call_key_index) else {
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
        if call_instruction.operands.len() != expected_call_ops
            || !call_instruction.operands[..expected_inputs]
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

        // For a self jump the destination is this exact entry ABI. Keep all
        // sources live at one instruction so fixed-use allocation sees a
        // parallel copy (including permutations and repeated arguments).
        // Sequential writes here could destroy a source in an argument swap.
        if callee == function.machine
            && (call.call_plan.parameters != source.call_plan.parameters
                || !parallel_inputs(
                    &call_instruction.operands[..expected_inputs],
                    physical.model(),
                ))
        {
            continue;
        }

        // Retain the original instruction identity and argument vector. The
        // tail terminator owns the jump and still settles the return edge.
        let block = &mut function.blocks[block_index];
        block.instructions.truncate(call_idx + 1);
        let mut tail_instruction = block
            .instructions
            .pop()
            .ok_or_else(SelectedInstructionError::custody)?;
        tail_instruction.kind = SelectedInstructionKind::TailCall {
            target: SelectedCallTarget::Machine(callee),
        };
        tail_instruction.constraint = tail_key;
        tail_instruction.operands.truncate(expected_inputs);
        tail_instruction.implicit_uses = (tail_constraint.implicit_uses).into();
        tail_instruction.implicit_defs = (tail_constraint.implicit_defs).into();
        tail_instruction.clobbers = (tail_constraint.clobbers).into();
        tail_instruction.provenance = partitioned.tail;

        if let Some(updated_prev) = relocated_prev_provenance {
            let prev = block
                .instructions
                .last_mut()
                .ok_or_else(SelectedInstructionError::custody)?;
            prev.provenance = updated_prev;
        }
        block.terminator = SelectedTerminator::TailCall {
            instruction: tail_instruction,
            psi_return_edge,
        };
        any_changed = true;
    }

    if any_changed {
        selected_instructions::compaction::prune_dead_metadata_with_register_flags(
            function,
            register_flags,
        );
        selected_instructions::compaction::renumber_function(function);
    }
    Ok(())
}

fn parallel_inputs(
    inputs: &[selected_instructions::SelectedOperand],
    model: &register_model::PhysicalRegisterModel,
) -> bool {
    inputs.iter().enumerate().all(|(index, input)| {
        let Some(view) = input.fixed_view.and_then(|id| model.view(id)) else {
            return false;
        };
        view.class == input.class
            && input.tied_to.is_none()
            && !input.early_clobber
            && inputs[..index].iter().all(|previous| {
                previous
                    .fixed_view
                    .and_then(|id| model.view(id))
                    .is_some_and(|other| !view.footprints_overlap(other))
            })
    })
}

#[cfg(test)]
mod tests {
    use super::{attach_relocated_provenance, partition_tail_provenance};
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use selected_instructions::{SelectedInstructionProvenance, SelectedInstructionProvenanceData};
    use semantic_vocabulary::{EdgeId, OperationId};

    #[test]
    fn relocated_operation_work_moves_with_operation_to_preceding_instruction() {
        let owner_op = OperationId::new(1).expect("nonzero op");
        let relocated_op = OperationId::new(2).expect("nonzero op");
        let prev_op = OperationId::new(3).expect("nonzero op");
        let edge = EdgeId::new(7).expect("nonzero edge");

        let call_prov =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![owner_op],
                work: vec![WorkSettlement {
                    site: PsiProvenance::Operation(owner_op),
                    units: 1,
                }],
                ..Default::default()
            });
        let ret_prov =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![relocated_op],
                edges: vec![edge],
                work: vec![
                    WorkSettlement {
                        site: PsiProvenance::Operation(relocated_op),
                        units: 1,
                    },
                    WorkSettlement {
                        site: PsiProvenance::Edge(edge),
                        units: 1,
                    },
                ],
                ..Default::default()
            });
        let prev_prov =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![prev_op],
                work: vec![WorkSettlement {
                    site: PsiProvenance::Operation(prev_op),
                    units: 1,
                }],
                ..Default::default()
            });

        let partitioned =
            partition_tail_provenance(&call_prov, owner_op, std::iter::once(&ret_prov))
                .expect("partition should succeed");
        assert_eq!(partitioned.tail.operations_slice(), &[owner_op]);
        assert_eq!(partitioned.tail.edges_slice(), &[edge]);
        assert!(partitioned.tail.work_settles_only_claimed_sites());
        assert_eq!(partitioned.relocated_ops, vec![relocated_op]);
        assert_eq!(
            partitioned.relocated_work,
            vec![WorkSettlement {
                site: PsiProvenance::Operation(relocated_op),
                units: 1,
            }]
        );

        let updated_prev = attach_relocated_provenance(
            &prev_prov,
            partitioned.relocated_ops,
            partitioned.relocated_work,
        )
        .expect("preceding instruction should accept relocated operation and work");
        assert_eq!(updated_prev.operations_slice(), vec![prev_op, relocated_op]);
        assert!(updated_prev.work_settles_only_claimed_sites());
    }

    #[test]
    fn duplicate_edge_work_settlement_is_rejected() {
        let owner_op = OperationId::new(1).expect("nonzero op");
        let edge = EdgeId::new(5).expect("nonzero edge");
        let call_prov =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![owner_op],
                edges: vec![edge],
                work: vec![WorkSettlement {
                    site: PsiProvenance::Edge(edge),
                    units: 1,
                }],
                ..Default::default()
            });
        let ret_prov =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                edges: vec![edge],
                work: vec![WorkSettlement {
                    site: PsiProvenance::Edge(edge),
                    units: 1,
                }],
                ..Default::default()
            });

        assert!(
            partition_tail_provenance(&call_prov, owner_op, std::iter::once(&ret_prov)).is_none()
        );
    }
    #[test]
    fn self_jump_accepts_swapped_inputs_but_refuses_overlapping_destinations() {
        let environment = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let model = environment.physical().model();
        let argument = |operand, source, name| {
            let view = model.view_named(name).unwrap();
            selected_instructions::SelectedOperand {
                operand,
                virtual_register: super::VirtualRegisterId(source),
                access: super::RegisterOperandAccess::Use,
                class: view.class,
                fixed_view: Some(view.id),
                tied_to: None,
                early_clobber: false,
            }
        };
        let mut inputs = [argument(0, 1, "rdi"), argument(1, 0, "rsi")];
        assert!(super::parallel_inputs(&inputs, model));
        inputs[1].fixed_view = inputs[0].fixed_view;
        assert!(!super::parallel_inputs(&inputs, model));
        inputs[1].fixed_view = None;
        assert!(!super::parallel_inputs(&inputs, model));
    }

    #[test]
    fn partition_and_attach_preserve_inlined_provenance_metadata() {
        let owner_op = OperationId::new(1).expect("nonzero op");
        let relocated_op = OperationId::new(2).expect("nonzero op");
        let prev_op = OperationId::new(3).expect("nonzero op");
        let machine_a = semantic_vocabulary::MachineId::new(11).expect("nonzero machine");
        let machine_b = semantic_vocabulary::MachineId::new(12).expect("nonzero machine");
        let ob_a = semantic_vocabulary::ObligationId::new(21).expect("nonzero obligation");
        let ob_b = semantic_vocabulary::ObligationId::new(22).expect("nonzero obligation");
        let ob_prev = semantic_vocabulary::ObligationId::new(23).expect("nonzero obligation");

        let mut call_prov =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![owner_op],
                work: vec![WorkSettlement {
                    site: PsiProvenance::Operation(owner_op),
                    units: 1,
                }],
                ..Default::default()
            });
        call_prov.set_inlined_machine(machine_a);
        call_prov.push_inlined_obligation(machine_a, ob_a);

        let mut ret_prov =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![relocated_op],
                work: vec![WorkSettlement {
                    site: PsiProvenance::Operation(relocated_op),
                    units: 1,
                }],
                ..Default::default()
            });
        ret_prov.push_inlined_obligation(machine_b, ob_b);

        let partitioned =
            partition_tail_provenance(&call_prov, owner_op, std::iter::once(&ret_prov))
                .expect("partition should succeed");
        assert_eq!(partitioned.tail.inlined_machine(), Some(machine_a));
        assert_eq!(
            partitioned.tail.inlined_obligations(),
            &[(machine_a, ob_a), (machine_b, ob_b)]
        );

        let mut prev_prov =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![prev_op],
                work: vec![WorkSettlement {
                    site: PsiProvenance::Operation(prev_op),
                    units: 1,
                }],
                ..Default::default()
            });
        prev_prov.set_inlined_machine(machine_b);
        prev_prov.push_inlined_obligation(machine_b, ob_prev);

        let updated_prev = attach_relocated_provenance(
            &prev_prov,
            partitioned.relocated_ops,
            partitioned.relocated_work,
        )
        .expect("attach should succeed");
        assert_eq!(updated_prev.inlined_machine(), Some(machine_b));
        assert_eq!(updated_prev.inlined_obligations(), &[(machine_b, ob_prev)]);
    }

    #[test]
    fn relocated_provenance_host_rejects_trapping_barrier_and_obligation_instructions() {
        let make_inst = |kind, provenance| super::SelectedInstruction {
            id: selected_instructions::SelectedInstructionId(0),
            kind,
            constraint: register_model::RegisterConstraintKey::instruction(0),
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance,
        };

        let plain = make_inst(
            super::SelectedInstructionKind::CopyI64,
            SelectedInstructionProvenance::default(),
        );
        assert!(super::can_host_relocated_provenance(&plain));

        let trapping = make_inst(
            super::SelectedInstructionKind::ExactDivideI64 {
                obligation: semantic_vocabulary::ObligationId::new(1).expect("nonzero obligation"),
                accepted_fact: selected_instructions::SelectedPayloads::default()
                    .exact_facts
                    .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32])),
            },
            SelectedInstructionProvenance::default(),
        );
        assert!(!super::can_host_relocated_provenance(&trapping));

        let barrier = make_inst(
            super::SelectedInstructionKind::AtomicFence,
            SelectedInstructionProvenance::default(),
        );
        assert!(!super::can_host_relocated_provenance(&barrier));

        let mut inlined_ob_prov = SelectedInstructionProvenance::default();
        inlined_ob_prov.push_inlined_obligation(
            semantic_vocabulary::MachineId::new(1).expect("nonzero machine"),
            semantic_vocabulary::ObligationId::new(1).expect("nonzero obligation"),
        );
        let with_inlined_ob = make_inst(super::SelectedInstructionKind::CopyI64, inlined_ob_prov);
        assert!(!super::can_host_relocated_provenance(&with_inlined_ob));
    }
}
