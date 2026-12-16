use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedFunction, SelectedInstruction, SelectedInstructionId, SelectedInstructionProvenance,
    VirtualRegisterId, VirtualRegisterOrigin, terminator_successors_mut,
};

use crate::selected_rewrites::rewrites::selected_operands::selected_operand;
use crate::selected_rewrites::{LiteralFoldAction, LiteralFoldError};

use super::constraints::AdmittedPairs;

pub(crate) fn apply_actions(
    function_index: usize,
    function: &mut SelectedFunction,
    actions: &[LiteralFoldAction],
    rows: &AdmittedPairs<'_>,
) -> Result<(), LiteralFoldError> {
    let rewritten = actions
        .iter()
        .map(|action| rewritten_consumer(function_index, function, action, rows))
        .collect::<Result<Vec<_>, _>>()?;
    for (action, record) in actions.iter().zip(rewritten) {
        let consumer = function
            .blocks
            .iter_mut()
            .filter(|block| block.id == action.block)
            .flat_map(|block| block.instructions.iter_mut())
            .find(|instruction| instruction.id == action.consumer_instruction)
            .ok_or(LiteralFoldError::DecisionMismatch {
                function: function_index,
            })?;
        *consumer = record;
    }
    let mut removed_instructions = Vec::with_capacity(actions.len());
    let mut settlement_shifts = Vec::new();
    for block in &mut function.blocks {
        let mut positions = Vec::new();
        for action in actions.iter().filter(|action| action.block == block.id) {
            let position = block.instruction_index(action.literal_instruction).ok_or(
                LiteralFoldError::DecisionMismatch {
                    function: function_index,
                },
            )?;
            removed_instructions.push(action.literal_instruction);
            positions.push(u32::try_from(position).map_err(|_| LiteralFoldError::WorkOverflow)?);
        }
        if positions.is_empty() {
            continue;
        }
        positions.sort_unstable();
        let mut drop_cursor = 0usize;
        let mut current_pos = 0u32;
        block.instructions.retain(|_| {
            let keep = if drop_cursor < positions.len() && positions[drop_cursor] == current_pos {
                drop_cursor += 1;
                false
            } else {
                true
            };
            current_pos += 1;
            keep
        });
        settlement_shifts.push((block.id, positions));
    }
    for settlement in &mut function.boundary_settlements {
        let Some((_, positions)) = settlement_shifts
            .iter()
            .find(|(block, _)| *block == settlement.block)
        else {
            continue;
        };
        let shift = u32::try_from(
            positions.partition_point(|&position| position < settlement.instruction_index),
        )
        .map_err(|_| LiteralFoldError::WorkOverflow)?;
        settlement.instruction_index -= shift;
    }
    let mut removed_registers = Vec::with_capacity(actions.len());
    for action in actions {
        let victim_index = usize::try_from(action.victim.0).map_err(|_| {
            LiteralFoldError::IdentifierUnderflow {
                function: function_index,
            }
        })?;
        if function
            .virtual_registers
            .get(victim_index)
            .map(|register| register.id)
            != Some(action.victim)
        {
            return Err(LiteralFoldError::DecisionMismatch {
                function: function_index,
            });
        }
        removed_registers.push(action.victim);
    }
    removed_registers.sort_unstable();
    removed_instructions.sort_unstable();
    function
        .virtual_registers
        .retain(|register| removed_registers.binary_search(&register.id).is_err());
    redensify(
        function_index,
        function,
        &removed_instructions,
        &removed_registers,
    )
}

pub(crate) fn rewritten_consumer(
    function_index: usize,
    function: &SelectedFunction,
    action: &LiteralFoldAction,
    rows: &AdmittedPairs<'_>,
) -> Result<SelectedInstruction, LiteralFoldError> {
    let block = function
        .block(action.block)
        .ok_or(LiteralFoldError::DecisionMismatch {
            function: function_index,
        })?;
    let literal = block.instruction(action.literal_instruction).ok_or(
        LiteralFoldError::DecisionMismatch {
            function: function_index,
        },
    )?;
    let literal_provenance = literal.provenance.clone();
    let mut consumer = block
        .instruction(action.consumer_instruction)
        .ok_or(LiteralFoldError::DecisionMismatch {
            function: function_index,
        })?
        .clone();

    let pair = rows
        .for_consumer_row(consumer.kind, action.immediate_constraint)
        .ok_or(LiteralFoldError::ConsumerMismatch {
            function: function_index,
        })?;
    let result_scalar = action
        .result
        .and_then(|result| function.virtual_register(result))
        .map(|register| register.scalar_type);
    let rewritten_kind = pair
        .rule
        .rewrite_consumer(consumer.kind, action.immediate, result_scalar)
        .ok_or(LiteralFoldError::ConsumerMismatch {
            function: function_index,
        })?;
    let row = pair.row;

    let literal_provenance = literal_provenance.into_data();
    let consumer_provenance = consumer.provenance.clone().into_data();
    let mut operations = literal_provenance.operations;
    operations.extend(consumer_provenance.operations);
    let mut work = literal_provenance.work;
    work.extend(consumer_provenance.work);
    let operands = row
        .operands
        .iter()
        .map(|constraint| {
            let register = match constraint.access {
                RegisterOperandAccess::Use => Some(action.surviving),
                RegisterOperandAccess::Def => action.result,
                _ => None,
            }
            .ok_or(LiteralFoldError::ConsumerMismatch {
                function: function_index,
            })?;
            Ok(selected_operand(constraint, register))
        })
        .collect::<Result<Vec<_>, LiteralFoldError>>()?;
    if !pair.rule.unit_effects().admits_consumer(&consumer) {
        return Err(LiteralFoldError::ConsumerMismatch {
            function: function_index,
        });
    }
    consumer.kind = rewritten_kind;
    consumer.constraint = action.immediate_constraint;
    consumer.operands = operands;
    consumer.implicit_uses = row.implicit_uses.clone();
    consumer.implicit_defs = row.implicit_defs.clone();
    consumer.clobbers = row.clobbers.clone();
    consumer.provenance = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations,
            values: consumer_provenance.values,
            edges: consumer_provenance.edges,
            obligations: consumer_provenance.obligations,
            work,
        },
    );
    Ok(consumer)
}

fn redensify(
    function_index: usize,
    function: &mut SelectedFunction,
    removed_instructions: &[SelectedInstructionId],
    removed_registers: &[VirtualRegisterId],
) -> Result<(), LiteralFoldError> {
    for call in &mut function.calls {
        call.instruction =
            lower_instruction(function_index, call.instruction, removed_instructions)?;
    }
    for access in &mut function.memory_accesses {
        access.instruction =
            lower_instruction(function_index, access.instruction, removed_instructions)?;
    }
    for register in &mut function.virtual_registers {
        register.id = lower_register(function_index, register.id, removed_registers)?;
        match &mut register.origin {
            VirtualRegisterOrigin::InstructionResult { instruction, .. }
            | VirtualRegisterOrigin::SpillAddress { instruction, .. }
            | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
            | VirtualRegisterOrigin::InstructionScratch { instruction, .. }
            | VirtualRegisterOrigin::AbiTransport { instruction, .. } => {
                *instruction =
                    lower_instruction(function_index, *instruction, removed_instructions)?;
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::BlockParameter { .. } => {}
        }
    }
    for block in &mut function.blocks {
        for instruction in &mut block.instructions {
            lower_selected_instruction(
                function_index,
                instruction,
                removed_instructions,
                removed_registers,
            )?;
        }
        let successors = terminator_successors_mut(&mut block.terminator);
        for successor in successors {
            for binding in &mut successor.structural_bindings {
                if let selected_instructions::SelectedStructuralTransport::WholeValue {
                    argument,
                    ..
                }
                | selected_instructions::SelectedStructuralTransport::ScalarReference {
                    base: selected_instructions::SelectedAddressBase::Register(argument),
                    ..
                }
                | selected_instructions::SelectedStructuralTransport::Address {
                    base: selected_instructions::SelectedAddressBase::Register(argument),
                    ..
                } = &mut binding.transport
                {
                    *argument = lower_register(function_index, *argument, removed_registers)?;
                }
            }
            if let Some(case) = &mut successor.structural_case {
                if let selected_instructions::SelectedCaseDispatchSource::Borrowed {
                    pointer, ..
                } = &mut case.source
                {
                    *pointer = lower_register(function_index, *pointer, removed_registers)?;
                }
                for payload in &mut case.payloads {
                    match &mut payload.transport {
                        selected_instructions::SelectedCasePayloadTransport::Unused => {}
                        selected_instructions::SelectedCasePayloadTransport::Unmaterialized {
                            parameter,
                        } => {
                            *parameter =
                                lower_register(function_index, *parameter, removed_registers)?;
                        }
                        selected_instructions::SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } => {
                            *argument =
                                lower_register(function_index, *argument, removed_registers)?;
                            *parameter =
                                lower_register(function_index, *parameter, removed_registers)?;
                        }
                    }
                }
            }
            for binding in &mut successor.bindings {
                if let selected_instructions::SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = &mut binding.transport
                {
                    *argument = lower_register(function_index, *argument, removed_registers)?;
                    *parameter = lower_register(function_index, *parameter, removed_registers)?;
                }
            }
        }
        lower_selected_instruction(
            function_index,
            selected_instructions::terminator_instruction_mut(&mut block.terminator),
            removed_instructions,
            removed_registers,
        )?;
    }
    Ok(())
}

fn lower_selected_instruction(
    function_index: usize,
    instruction: &mut SelectedInstruction,
    removed_instructions: &[SelectedInstructionId],
    removed_registers: &[VirtualRegisterId],
) -> Result<(), LiteralFoldError> {
    instruction.id = lower_instruction(function_index, instruction.id, removed_instructions)?;
    for operand in &mut instruction.operands {
        operand.virtual_register =
            lower_register(function_index, operand.virtual_register, removed_registers)?;
    }
    Ok(())
}

fn lower_id<Id: Copy + PartialEq>(
    function_index: usize,
    id: Id,
    removed: &[Id],
    raw: impl Fn(Id) -> u32 + Copy,
) -> Result<u32, LiteralFoldError> {
    let key = raw(id);
    let Err(shift_count) = removed.binary_search_by_key(&key, |&item| raw(item)) else {
        return Err(LiteralFoldError::IdentifierUnderflow {
            function: function_index,
        });
    };
    key.checked_sub(u32::try_from(shift_count).map_err(|_| {
        LiteralFoldError::IdentifierUnderflow {
            function: function_index,
        }
    })?)
    .ok_or(LiteralFoldError::IdentifierUnderflow {
        function: function_index,
    })
}

fn lower_instruction(
    function_index: usize,
    id: SelectedInstructionId,
    removed: &[SelectedInstructionId],
) -> Result<SelectedInstructionId, LiteralFoldError> {
    Ok(SelectedInstructionId(lower_id(
        function_index,
        id,
        removed,
        |id| id.0,
    )?))
}

fn lower_register(
    function_index: usize,
    id: VirtualRegisterId,
    removed: &[VirtualRegisterId],
) -> Result<VirtualRegisterId, LiteralFoldError> {
    Ok(VirtualRegisterId(lower_id(
        function_index,
        id,
        removed,
        |id| id.0,
    )?))
}
