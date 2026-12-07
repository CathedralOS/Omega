use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterOperandAccess, RegisterViewId};
use selected_instructions::{
    SelectedCasePayloadTransport, SelectedInstruction, SelectedOperand, SelectedValueTransport,
    VirtualRegisterId,
};

use super::{
    RuntimeRematerializationError, RuntimeRematerializationReceipt,
    ValidatedRuntimeRematerialization, admission,
};
use crate::allocation::ValidatedSelectedAnalysis;
use crate::allocation::rewrites::runtime_spill::{
    BlockDominance, control_mut, control_successors_mut,
};
use crate::allocation::rewrites::settlement_gaps::{gap_tables, push_position, remap};

pub fn rematerialize_selected_runtime_value(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    register: VirtualRegisterId,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
    dominance: &BlockDominance,
) -> Result<ValidatedRuntimeRematerialization, RuntimeRematerializationError> {
    let admitted = admission::admit(
        source,
        function_index,
        register,
        environment,
        budget,
        dominance,
    )?;
    let mut transformed = source.selected_plan().clone();
    transformed.functions.function_parts_mut(
        function_index,
        |_local_storage_slots,
         virtual_registers,
         boundary_settlements,
         blocks|
         -> Result<(), RuntimeRematerializationError> {
            let mut next_instruction = admitted.first_instruction;
            let mut next_register = admitted.first_register;
            let rematerialize = |operands: &mut [SelectedOperand],
                                 instructions: &mut Vec<SelectedInstruction>,
                                 virtual_registers: &mut Vec<
                selected_instructions::VirtualRegister,
            >,
                                 next_instruction: &mut u32,
                                 next_register: &mut u32|
             -> Result<(), RuntimeRematerializationError> {
                let mut fixed_view_reuses: Vec<(RegisterViewId, VirtualRegisterId)> = Vec::new();
                for operand in operands {
                    if operand.virtual_register != register
                        || operand.access != RegisterOperandAccess::Use
                    {
                        continue;
                    }
                    if let Some(view) = operand.fixed_view
                        && let Some(&(_, existing)) =
                            fixed_view_reuses.iter().find(|&&(v, _)| v == view)
                    {
                        operand.virtual_register = existing;
                        continue;
                    }
                    let materialization =
                        admission::materialization(&admitted, next_instruction, next_register)?;
                    let regenerated = materialization.register.id;
                    virtual_registers.push(materialization.register);
                    instructions.push(materialization.instruction);
                    if let Some(view) = operand.fixed_view {
                        fixed_view_reuses.push((view, regenerated));
                    }
                    operand.virtual_register = regenerated;
                }
                Ok(())
            };
            for (block_index, block) in admitted.function.blocks.iter().enumerate() {
                if admitted.use_blocks.binary_search(&block_index).is_err() {
                    continue;
                }
                let has_settlements = boundary_settlements
                    .iter()
                    .any(|settlement| settlement.block == block.id);
                let mut instructions = Vec::with_capacity(block.instructions.len() + 8);
                let (mut boundaries, mut positions) = gap_tables(has_settlements, block);
                let active_window = if has_settlements || block.instructions.is_empty() {
                    if block.instructions.is_empty() {
                        None
                    } else {
                        Some((0usize, block.instructions.len() - 1))
                    }
                } else {
                    admitted
                        .function
                        .blocks
                        .block_register_instruction_span(block_index, register)
                };
                if let Some((active_start, active_end)) = active_window {
                    if active_start > 0 {
                        instructions.extend_from_slice(&block.instructions[..active_start]);
                    }
                    for original in &block.instructions[active_start..=active_end] {
                        push_position(&mut boundaries, has_settlements, instructions.len())
                            .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
                        let mut rewritten = original.clone();
                        rematerialize(
                            &mut rewritten.operands,
                            &mut instructions,
                            virtual_registers,
                            &mut next_instruction,
                            &mut next_register,
                        )?;
                        push_position(&mut positions, has_settlements, instructions.len())
                            .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
                        instructions.push(rewritten);
                    }
                    if active_end + 1 < block.instructions.len() {
                        instructions.extend_from_slice(&block.instructions[active_end + 1..]);
                    }
                } else if !block.instructions.is_empty() {
                    instructions.extend_from_slice(&block.instructions);
                }
                let mut terminator = block.terminator.clone();
                rematerialize(
                    &mut control_mut(&mut terminator).operands,
                    &mut instructions,
                    virtual_registers,
                    &mut next_instruction,
                    &mut next_register,
                )?;
                for successor in control_successors_mut(&mut terminator)
                    .into_iter()
                    .flatten()
                {
                    for binding in &mut successor.bindings {
                        let SelectedValueTransport::Registers { argument, .. } =
                            &mut binding.transport
                        else {
                            continue;
                        };
                        if *argument != register {
                            continue;
                        }
                        let materialization = admission::materialization(
                            &admitted,
                            &mut next_instruction,
                            &mut next_register,
                        )?;
                        let regenerated = materialization.register.id;
                        virtual_registers.push(materialization.register);
                        instructions.push(materialization.instruction);
                        *argument = regenerated;
                    }
                    if let Some(case) = &mut successor.structural_case {
                        for payload in &mut case.payloads {
                            let SelectedCasePayloadTransport::Registers { argument, .. } =
                                &mut payload.transport
                            else {
                                continue;
                            };
                            if *argument != register {
                                continue;
                            }
                            let materialization = admission::materialization(
                                &admitted,
                                &mut next_instruction,
                                &mut next_register,
                            )?;
                            let regenerated = materialization.register.id;
                            virtual_registers.push(materialization.register);
                            instructions.push(materialization.instruction);
                            *argument = regenerated;
                        }
                    }
                }
                push_position(&mut boundaries, has_settlements, instructions.len())
                    .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
                push_position(&mut positions, has_settlements, instructions.len())
                    .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
                if has_settlements {
                    remap(boundary_settlements, &boundaries, &positions, block.id)
                        .ok_or(RuntimeRematerializationError::SourceMismatch)?;
                }
                blocks.replace_block_contents(block_index, instructions, terminator);
            }
            Ok(())
        },
    )?;
    Ok(sealed!(
        ValidatedRuntimeRematerialization,
        RuntimeRematerializationReceipt,
        source,
        transformed
    ))
}
