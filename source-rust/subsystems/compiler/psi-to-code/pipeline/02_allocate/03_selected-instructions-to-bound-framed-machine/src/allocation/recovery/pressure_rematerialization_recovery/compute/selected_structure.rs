// Structural lookup and dense-ID validation helpers for pressure rematerialization.

use selected_instructions::{
    SelectedFunction, SelectedInstruction, SelectedInstructionId, SelectedTerminator,
};

use crate::allocation::PressureRematerializationError;
use crate::allocation::rewrites::block_edges::block_instruction_ids;

pub(crate) use crate::allocation::rewrites::selected_operands::selected_operand as operand;

pub(crate) fn find_instruction(
    block: &selected_instructions::SelectedBlock,
    id: SelectedInstructionId,
) -> Option<&SelectedInstruction> {
    block.instruction(id).or_else(|| match &block.terminator {
        SelectedTerminator::ConditionalBranch { instruction, .. }
        | SelectedTerminator::ConditionalBranchZero { instruction, .. }
        | SelectedTerminator::Jump { instruction, .. }
        | selected_instructions::terminator_no_successor_pattern!(instruction, ..)
            if instruction.id == id =>
        {
            Some(instruction)
        }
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
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => None,
    })
}

pub(crate) fn validate_dense(
    function_index: usize,
    function: &SelectedFunction,
) -> Result<(), PressureRematerializationError> {
    if !function.ids_are_positions() {
        return Err(PressureRematerializationError::FunctionMismatch {
            function: function_index,
        });
    }
    // Verify that every instruction ID across all blocks forms a bijection with
    // `0..count` so fresh instruction IDs can be assigned directly at `count`.
    let count = instruction_count(function_index, function)?;
    let expected = count as usize;
    let mut seen = vec![0u64; expected.div_ceil(64)];
    let mut total = 0usize;
    for id in function.blocks.iter().flat_map(block_instruction_ids) {
        if id >= count {
            return Err(PressureRematerializationError::FunctionMismatch {
                function: function_index,
            });
        }
        let slot = id as usize;
        let bit = 1u64 << (slot & 63);
        let word = &mut seen[slot >> 6];
        if (*word & bit) != 0 {
            return Err(PressureRematerializationError::FunctionMismatch {
                function: function_index,
            });
        }
        *word |= bit;
        total += 1;
    }
    if total != expected {
        return Err(PressureRematerializationError::FunctionMismatch {
            function: function_index,
        });
    }
    Ok(())
}

pub(crate) fn instruction_count(
    function_index: usize,
    function: &SelectedFunction,
) -> Result<u32, PressureRematerializationError> {
    let count = crate::allocation::rewrites::function_scan(function).ok_or(
        PressureRematerializationError::IdentifierOverflow {
            function: function_index,
        },
    )?;
    u32::try_from(count).map_err(|_| PressureRematerializationError::IdentifierOverflow {
        function: function_index,
    })
}
