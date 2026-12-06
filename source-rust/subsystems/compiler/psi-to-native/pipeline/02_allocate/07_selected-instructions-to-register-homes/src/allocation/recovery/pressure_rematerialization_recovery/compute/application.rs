use register_model::{RegisterInstructionConstraint, RegisterOperandAccess};
use selected_instructions::{
    SelectedFunction, SelectedInstruction, SelectedInstructionKind, SelectedInstructionProvenance,
    VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
};

use crate::allocation::{
    PressureRematerializationAction, PressureRematerializationError,
    PressureRematerializationRewrite,
};

use super::selected_structure;

pub(crate) fn apply(
    function_index: usize,
    function: &mut SelectedFunction,
    action: &PressureRematerializationAction,
    row: &RegisterInstructionConstraint,
) -> Result<(), PressureRematerializationError> {
    let source = function.virtual_register(action.victim).cloned().ok_or(
        PressureRematerializationError::DecisionMismatch {
            function: function_index,
        },
    )?;
    function.virtual_registers.push(VirtualRegister {
        id: action.result_virtual_register,
        scalar_type: source.scalar_type,
        class: source.class,
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction: action.fresh_materialize,
            source_value: action.source_value,
        },
        definition_site: source.definition_site,
        entry_fixed_view: None,
    });
    let new_instruction = SelectedInstruction {
        id: action.fresh_materialize,
        kind: SelectedInstructionKind::MaterializeI64 {
            value: action.value,
        },
        constraint: action.materialize_constraint,
        operands: vec![selected_structure::operand(
            &row.operands[0],
            action.result_virtual_register,
        )],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: Vec::new(),
        provenance: SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                values: vec![action.source_value],
                ..Default::default()
            },
        ),
    };
    let contracts = std::sync::Arc::make_mut(&mut function.contracts);
    let block = function
        .blocks
        .iter_mut()
        .find(|block| block.id == action.block)
        .ok_or(PressureRematerializationError::DecisionMismatch {
            function: function_index,
        })?;
    for rewrite in &action.rewrites {
        rewrite_operand(
            function_index,
            block,
            action.victim,
            action.result_virtual_register,
            *rewrite,
        )?;
    }
    let first =
        action
            .rewrites
            .first()
            .ok_or(PressureRematerializationError::DecisionMismatch {
                function: function_index,
            })?;
    if let Some(index) = block.instruction_index(first.instruction) {
        let insertion_index =
            u32::try_from(index).map_err(|_| PressureRematerializationError::WorkOverflow)?;
        for settlement in &mut contracts.boundary_settlements {
            if settlement.block == block.id && settlement.instruction_index >= insertion_index {
                settlement.instruction_index = settlement
                    .instruction_index
                    .checked_add(1)
                    .ok_or(PressureRematerializationError::WorkOverflow)?;
            }
        }
        block.instructions.insert(index, new_instruction);
    } else {
        let terminator_id = selected_instructions::terminator_instruction(&block.terminator).id;
        if terminator_id != first.instruction {
            return Err(PressureRematerializationError::DecisionMismatch {
                function: function_index,
            });
        }
        let insertion_index = u32::try_from(block.instructions.len())
            .map_err(|_| PressureRematerializationError::WorkOverflow)?;
        for settlement in &mut contracts.boundary_settlements {
            if settlement.block == block.id && settlement.instruction_index >= insertion_index {
                settlement.instruction_index = settlement
                    .instruction_index
                    .checked_add(1)
                    .ok_or(PressureRematerializationError::WorkOverflow)?;
            }
        }
        block.instructions.push(new_instruction);
    }
    Ok(())
}

fn rewrite_operand(
    function: usize,
    block: &mut selected_instructions::SelectedBlock,
    victim: VirtualRegisterId,
    result: VirtualRegisterId,
    rewrite: PressureRematerializationRewrite,
) -> Result<(), PressureRematerializationError> {
    let instruction = block
        .instructions
        .iter_mut()
        .find(|instruction| instruction.id == rewrite.instruction)
        .or_else(|| {
            let terminator =
                selected_instructions::terminator_instruction_mut(&mut block.terminator);
            (terminator.id == rewrite.instruction).then_some(terminator)
        })
        .ok_or(PressureRematerializationError::DecisionMismatch { function })?;
    let operand = instruction
        .operands
        .iter_mut()
        .find(|operand| {
            operand.operand == rewrite.operand
                && operand.virtual_register == victim
                && operand.access == RegisterOperandAccess::Use
                && operand.fixed_view.is_none()
        })
        .ok_or(PressureRematerializationError::DecisionMismatch { function })?;
    operand.virtual_register = result;
    Ok(())
}
