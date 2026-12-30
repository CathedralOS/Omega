// Applies a derived `PressureRematerializationAction` to one `SelectedFunction` in place.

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
            value: selected_instructions::SelectedInt64Immediate::from_integer_value(action.value)
                .expect("selected immediate fits 64 bits"),
        },
        constraint: action.materialize_constraint,
        operands: (vec![selected_structure::operand(
            &row.operands[0],
            action.result_virtual_register,
        )])
        .into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                values: vec![action.source_value],
                ..Default::default()
            },
        ),
    };
    let contracts = std::sync::Arc::make_mut(&mut function.contracts);
    let block_pos = if function
        .blocks
        .get(action.block.0 as usize)
        .is_some_and(|block| block.id == action.block)
    {
        action.block.0 as usize
    } else {
        function
            .blocks
            .iter()
            .position(|block| block.id == action.block)
            .ok_or(PressureRematerializationError::DecisionMismatch {
                function: function_index,
            })?
    };
    let block = &mut function.blocks[block_pos];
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
    let (insert_at, append) = if let Some(index) = block.instruction_index(first.instruction) {
        (index, false)
    } else {
        let terminator_id = selected_instructions::terminator_instruction(&block.terminator).id;
        if terminator_id != first.instruction {
            return Err(PressureRematerializationError::DecisionMismatch {
                function: function_index,
            });
        }
        (block.instructions.len(), true)
    };
    let insertion_index =
        u32::try_from(insert_at).map_err(|_| PressureRematerializationError::WorkOverflow)?;
    // Inserting `new_instruction` shifts instructions at or after
    // `insertion_index` down by one; keep `ClaimCompletion` at the pre-insert
    // gap and advance instruction-anchored hosted settlements with the anchor.
    crate::allocation::rewrites::settlement_gaps::shift_before_insertion(
        &mut contracts.boundary_settlements,
        block.id,
        insertion_index,
    )
    .ok_or(PressureRematerializationError::WorkOverflow)?;
    if append {
        block.instructions.push(new_instruction);
    } else {
        block.instructions.insert(insert_at, new_instruction);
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
    let instruction = if let Some(index) = block.instruction_index(rewrite.instruction) {
        &mut block.instructions[index]
    } else {
        let terminator = selected_instructions::terminator_instruction_mut(&mut block.terminator);
        if terminator.id != rewrite.instruction {
            return Err(PressureRematerializationError::DecisionMismatch { function });
        }
        terminator
    };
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
