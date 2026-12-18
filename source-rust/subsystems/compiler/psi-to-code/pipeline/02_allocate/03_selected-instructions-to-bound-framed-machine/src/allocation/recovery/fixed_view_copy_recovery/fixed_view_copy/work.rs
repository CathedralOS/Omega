// Work-budget arithmetic and in-place CFG mutation (`apply_fixed_view_copy`) for `fixed_view_copy`.

use optimization_core::OptimizationWorkUsage;

use crate::allocation::FixedViewCopyError;

use selected_instructions::VirtualFixedConstraintSite;

use super::FixedViewCopy;
use crate::allocation::rewrites::selected_operands::selected_operand;

pub(crate) fn combined_usage(
    evidence: OptimizationWorkUsage,
    transformation: OptimizationWorkUsage,
) -> Result<OptimizationWorkUsage, FixedViewCopyError> {
    crate::allocation::work_accounting::combine(evidence, transformation)
        .map_err(|_| FixedViewCopyError::WorkOverflow)
}

pub(crate) fn add(left: u64, right: u64) -> Result<u64, FixedViewCopyError> {
    left.checked_add(right)
        .ok_or(FixedViewCopyError::WorkOverflow)
}

// Rewrite every destination operand to `copy.result_virtual_register`, insert
// the new `CopyI64` instruction before `copy.before_instruction` (or at the
// end of `block.instructions` when targeting the terminator), register the
// fresh virtual register, and shift boundary settlement indices at or after
// `insertion_index` by `+1`.
pub(crate) fn apply_fixed_view_copy(
    function_index: usize,
    function: &mut selected_instructions::SelectedFunction,
    copy: &FixedViewCopy,
    row: &register_model::RegisterInstructionConstraint,
    require_use_access: bool,
) -> Result<(), FixedViewCopyError> {
    let source = function
        .virtual_register(copy.source_virtual_register)
        .cloned()
        .ok_or(FixedViewCopyError::UnsupportedSourceRegister {
            function: function_index,
            register: copy.source_virtual_register.0,
        })?;
    for destination in &copy.destinations {
        let VirtualFixedConstraintSite::Operand {
            instruction,
            operand,
            access,
            ..
        } = destination.site
        else {
            return Err(FixedViewCopyError::UnsupportedTransitionSite {
                function: function_index,
                register: copy.source_virtual_register.0,
            });
        };
        if require_use_access && access != register_model::RegisterOperandAccess::Use {
            return Err(FixedViewCopyError::UnsupportedTransitionSite {
                function: function_index,
                register: copy.source_virtual_register.0,
            });
        }
        let dest_block_pos = if function
            .blocks
            .get(destination.block.0 as usize)
            .is_some_and(|block| block.id == destination.block)
        {
            destination.block.0 as usize
        } else {
            function
                .blocks
                .iter()
                .position(|block| block.id == destination.block)
                .ok_or(FixedViewCopyError::MissingDestination {
                    function: function_index,
                    instruction: instruction.0,
                })?
        };
        let destination_block = &mut function.blocks[dest_block_pos];
        let site_instruction =
            if selected_instructions::terminator_instruction(&destination_block.terminator).id
                == instruction
            {
                selected_instructions::terminator_instruction_mut(&mut destination_block.terminator)
            } else {
                let index = destination_block.instruction_index(instruction).ok_or(
                    FixedViewCopyError::MissingDestination {
                        function: function_index,
                        instruction: instruction.0,
                    },
                )?;
                &mut destination_block.instructions[index]
            };
        site_instruction
            .operands
            .iter_mut()
            .find(|candidate| candidate.operand == operand)
            .ok_or(FixedViewCopyError::MissingDestination {
                function: function_index,
                instruction: instruction.0,
            })?
            .virtual_register = copy.result_virtual_register;
    }
    let contracts = std::sync::Arc::make_mut(&mut function.contracts);
    let insert_block_pos = if function
        .blocks
        .get(copy.insertion_block.0 as usize)
        .is_some_and(|block| block.id == copy.insertion_block)
    {
        copy.insertion_block.0 as usize
    } else {
        function
            .blocks
            .iter()
            .position(|block| block.id == copy.insertion_block)
            .ok_or(FixedViewCopyError::MissingDestination {
                function: function_index,
                instruction: copy.before_instruction.0,
            })?
    };
    let block = &mut function.blocks[insert_block_pos];
    let insertion_index = if selected_instructions::terminator_instruction(&block.terminator).id
        == copy.before_instruction
    {
        block.instructions.len()
    } else {
        block.instruction_index(copy.before_instruction).ok_or(
            FixedViewCopyError::InvalidInsertionSite {
                function: function_index,
                instruction: copy.before_instruction.0,
            },
        )?
    };
    contracts
        .virtual_registers
        .push(selected_instructions::VirtualRegister {
            id: copy.result_virtual_register,
            scalar_type: source.scalar_type,
            class: source.class,
            origin: selected_instructions::VirtualRegisterOrigin::InstructionResult {
                instruction: copy.copy_instruction,
                source_value: copy.source_value,
            },
            definition_site: Some(copy.source_definition_site),
            entry_fixed_view: None,
        });
    let insertion_index =
        u32::try_from(insertion_index).map_err(|_| FixedViewCopyError::WorkOverflow)?;
    // Inserting one instruction at `insertion_index` shifts all subsequent
    // instructions in this block right by one, so keep settlement indices aligned.
    for settlement in &mut contracts.boundary_settlements {
        if settlement.block == block.id && settlement.instruction_index >= insertion_index {
            settlement.instruction_index = settlement
                .instruction_index
                .checked_add(1)
                .ok_or(FixedViewCopyError::WorkOverflow)?;
        }
    }
    block.instructions.insert(
        usize::try_from(insertion_index).map_err(|_| FixedViewCopyError::WorkOverflow)?,
        selected_instructions::SelectedInstruction {
            id: copy.copy_instruction,
            kind: selected_instructions::SelectedInstructionKind::CopyI64,
            constraint: copy.copy_constraint,
            operands: vec![
                selected_operand(&row.operands[0], copy.source_virtual_register),
                selected_operand(&row.operands[1], copy.result_virtual_register),
            ],
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance: selected_instructions::SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: Vec::new(),
                    values: vec![copy.source_value],
                    edges: Vec::new(),
                    obligations: Vec::new(),
                    work: Vec::new(),
                },
            ),
        },
    );
    Ok(())
}
