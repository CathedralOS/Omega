// Implements the pre-use live-range split that inserts a register copy directly
// before a single fixed-view use operand.

use super::{RuntimeSplitError, RuntimeSplitReceipt, ValidatedRuntimeSplit, admission};
use crate::allocation::ValidatedSelectedAnalysis;
use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;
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
            ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) | ScalarType::Callable(_) => {
                false
            }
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
        let (block_index, instruction_index, matching_operands) = function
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
                        instruction.operands.iter().find_map(|chosen| {
                            if chosen.virtual_register != register
                                || chosen.fixed_view.is_none()
                                || !admission::rebindable_use(chosen, victim)
                            {
                                return None;
                            }
                            let mut indices = Vec::new();
                            for (operand_index, operand) in instruction.operands.iter().enumerate()
                            {
                                if operand.virtual_register != register
                                    || operand.fixed_view != chosen.fixed_view
                                {
                                    continue;
                                }
                                // Reject if any operand sharing `(register, fixed_view)` is
                                // non-rebindable or has another operand tied to it, since
                                // splitting only a subset would leave `fresh` and `register`
                                // colliding on that physical view or sever the tie.
                                if !admission::rebindable_use(operand, victim)
                                    || instruction
                                        .operands
                                        .iter()
                                        .any(|other| other.tied_to == Some(operand.operand))
                                {
                                    return None;
                                }
                                indices.push(operand_index);
                            }
                            (!indices.is_empty()).then_some((
                                block_index,
                                instruction_index,
                                indices,
                            ))
                        })
                    },
                )
            })
            .ok_or(RuntimeSplitError::UnsupportedUse)?;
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
        let mut foreign_inputs = super::super::ForeignInputs::default();
        let consumer = &mut body.blocks[block_index].instructions[instruction_index];
        for operand_index in matching_operands {
            foreign_inputs.rebind(consumer.kind, &mut consumer.operands[operand_index], fresh);
        }
        body.blocks[block_index]
            .instructions
            .insert(instruction_index, copy);
        body.virtual_registers.push(result);
        foreign_inputs
            .apply(body)
            .ok_or(RuntimeSplitError::SourceMismatch)?;
        // Inserting `copy` at `instruction_index` shifts the consumer and every
        // later instruction forward by one slot; keep `ClaimCompletion` at the
        // pre-copy gap and advance instruction-anchored hosted settlements.
        let insertion =
            u32::try_from(instruction_index).map_err(|_| RuntimeSplitError::IdentityOverflow)?;
        crate::allocation::rewrites::settlement_gaps::shift_before_insertion(
            &mut body.boundary_settlements,
            block_id,
            insertion,
        )
        .ok_or(RuntimeSplitError::IdentityOverflow)?;
        Ok(sealed!(
            ValidatedRuntimeSplit,
            RuntimeSplitReceipt,
            source,
            transformed
        ))
    }
}
