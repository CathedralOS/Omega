// Implements the pre-use live-range split that inserts a register copy directly
// before a single fixed-view use operand.

use super::{RuntimeSplitError, RuntimeSplitReceipt, ValidatedRuntimeSplit, admission};
use crate::allocation::ValidatedSelectedAnalysis;
use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedBlockOrigin, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::ScalarType;

impl ValidatedRuntimeSplit {
    pub fn before_fixed_use(
        source: &impl ValidatedSelectedAnalysis,
        function_index: usize,
        register: VirtualRegisterId,
        environment: &ValidatedTargetRegisterEnvironment,
        budget: OptimizationWorkBudget,
    ) -> Result<Self, RuntimeSplitError> {
        let (plan, function) = crate::allocation::rewrites::plan_function(
            source,
            function_index,
            environment,
            || RuntimeSplitError::SourceMismatch,
        )?;
        let victim = function
            .virtual_register(register)
            .ok_or(RuntimeSplitError::UnsupportedValue)?;
        let supported = match victim.scalar_type {
            ScalarType::IeeeFloat(_) => admission::supports_float64_copy(environment, victim.class),
            ScalarType::Integer(integer) => {
                !integer.is_address() && matches!(integer.bits(), Some(1..=64))
            }
            ScalarType::Boolean | ScalarType::Callable(_) => false,
        };
        if !supported {
            return Err(RuntimeSplitError::UnsupportedValue);
        }
        let source_value = match victim.origin {
            VirtualRegisterOrigin::InstructionResult { source_value, .. }
            | VirtualRegisterOrigin::BlockParameter { source_value, .. }
            | VirtualRegisterOrigin::EntryParameter { source_value, .. } => source_value,
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::AbiTransport { .. } => {
                return Err(RuntimeSplitError::UnsupportedValue);
            }
        };
        if victim.definition_site.is_none()
            && !matches!(
                victim.origin,
                VirtualRegisterOrigin::InstructionResult { .. }
            )
        {
            return Err(RuntimeSplitError::UnsupportedValue);
        }
        let (block_index, instruction_index, operand_index) = function
            .blocks
            .iter()
            .enumerate()
            .filter(|(_, block)| {
                matches!(
                    block.origin,
                    SelectedBlockOrigin::Source(_) | SelectedBlockOrigin::Operation { .. }
                )
            })
            .find_map(|(block_index, block)| {
                block.instructions.iter().enumerate().find_map(
                    |(instruction_index, instruction)| {
                        instruction
                            .operands
                            .iter()
                            .position(|operand| {
                                operand.virtual_register == register
                                    && operand.fixed_view.is_some()
                                    && admission::rebindable_use(operand, victim)
                            })
                            .map(|operand| (block_index, instruction_index, operand))
                    },
                )
            })
            .ok_or(RuntimeSplitError::UnsupportedUse)?;
        let consumer = &function.blocks[block_index].instructions[instruction_index];
        let chosen = &consumer.operands[operand_index];
        // Reject if another operand on the consumer is tied to `chosen`:
        // rebinding only the Use operand would silently sever the tie.
        if chosen.access != RegisterOperandAccess::Use
            || consumer
                .operands
                .iter()
                .any(|operand| operand.tied_to == Some(chosen.operand))
        {
            return Err(RuntimeSplitError::UnsupportedUse);
        }
        let (kind, row) = admission::copy_row(environment, victim)?;
        admission::charge(plan, function, 1, budget)?;
        let instruction =
            selected_instructions::SelectedInstructionId(admission::next_instruction(function)?);
        let fresh = VirtualRegisterId(admission::next_register(function)?);
        let copy =
            admission::copy_instruction(kind, row, instruction, register, fresh, source_value);
        let result = VirtualRegister {
            id: fresh,
            scalar_type: victim.scalar_type,
            class: victim.class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction,
                source_value,
            },
            definition_site: victim.definition_site,
            entry_fixed_view: None,
        };
        let mut transformed = plan.clone();
        let body = &mut transformed.functions[function_index];
        let block_id = body.blocks[block_index].id;
        body.blocks[block_index].instructions[instruction_index].operands[operand_index]
            .virtual_register = fresh;
        body.blocks[block_index]
            .instructions
            .insert(instruction_index, copy);
        body.virtual_registers.push(result);
        // Inserting `copy` at `instruction_index` shifts the consumer and every
        // later instruction in this block forward by one slot.
        let insertion =
            u32::try_from(instruction_index).map_err(|_| RuntimeSplitError::IdentityOverflow)?;
        for settlement in &mut body.boundary_settlements {
            if settlement.block == block_id && settlement.instruction_index >= insertion {
                settlement.instruction_index = settlement
                    .instruction_index
                    .checked_add(1)
                    .ok_or(RuntimeSplitError::IdentityOverflow)?;
            }
        }
        Ok(sealed!(
            ValidatedRuntimeSplit,
            RuntimeSplitReceipt,
            source,
            transformed
        ))
    }
}
