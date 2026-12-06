use register_model::RegisterUnitId;
use selected_instructions::SelectedFunction;

use super::{RuntimeSpillError, StorageDefinition, StoragePosition, slot::BlockUsePositions};

/// Refuse a rewrite whose inserted code would overwrite a live unit:
/// `reload_clobbers` are the units written by what goes before each use,
/// `store_clobbers` by what goes after each definition.
pub(crate) fn preserve_live_units(
    function_index: usize,
    function: &SelectedFunction,
    definitions: &[StorageDefinition],
    uses: &[BlockUsePositions],
    reload_clobbers: &[RegisterUnitId],
    store_clobbers: &[RegisterUnitId],
) -> Result<(), RuntimeSpillError> {
    let all_clobbers: Vec<_> = reload_clobbers
        .iter()
        .chain(store_clobbers)
        .copied()
        .collect();
    if all_clobbers.is_empty()
        || !(0..function.blocks.len()).any(|block_index| {
            function
                .blocks
                .block_implicit_units_and_fixed_views(block_index)
                .is_some_and(|(units, _)| units.iter().any(|unit| all_clobbers.contains(unit)))
        })
    {
        return Ok(());
    }
    let mut needed_blocks = vec![false; function.blocks.len()];
    for definition in definitions {
        if let Some(slot) = needed_blocks.get_mut(definition.block_index) {
            *slot = true;
        }
    }
    for (block_index, positions) in uses.iter().enumerate() {
        if (!positions.unpinned.is_empty()
            || !positions.pinned.is_empty()
            || !positions.dedicated.is_empty()
            || positions.end_of_block)
            && let Some(slot) = needed_blocks.get_mut(block_index)
        {
            *slot = true;
        }
    }
    let liveness = crate::allocation::analyses::liveness::compute::compute_function_units_filtered(
        function_index,
        function,
        &all_clobbers,
        &needed_blocks,
    )
    .map_err(|_| RuntimeSpillError::SourceMismatch)?;
    for definition in definitions {
        let block = liveness
            .blocks
            .get(definition.block_index)
            .ok_or(RuntimeSpillError::SourceMismatch)?;
        if block.instructions.is_empty() {
            match definition.position {
                StoragePosition::BlockStart => {}
                StoragePosition::AfterInstruction(instruction)
                | StoragePosition::AfterUseDef { instruction, .. } => {
                    let exists = function
                        .blocks
                        .instruction_index_in_block(definition.block_index, instruction)
                        .is_some()
                        || super::control(
                            &function
                                .blocks
                                .get(definition.block_index)
                                .ok_or(RuntimeSpillError::SourceMismatch)?
                                .terminator,
                        )
                        .0
                        .id == instruction;
                    if !exists {
                        return Err(RuntimeSpillError::SourceMismatch);
                    }
                }
            }
            continue;
        }
        let live = match definition.position {
            StoragePosition::BlockStart => &block.unit_live_in,
            StoragePosition::AfterInstruction(instruction)
            | StoragePosition::AfterUseDef { instruction, .. } => {
                &block
                    .instructions
                    .iter()
                    .find(|row| row.instruction == instruction)
                    .ok_or(RuntimeSpillError::SourceMismatch)?
                    .unit_live_out
            }
        };
        if store_clobbers.iter().any(|unit| live.contains(unit)) {
            return Err(RuntimeSpillError::UnsupportedUse);
        }
    }
    for (block_index, positions) in uses.iter().enumerate() {
        let block = liveness
            .blocks
            .get(block_index)
            .ok_or(RuntimeSpillError::SourceMismatch)?;
        if block.instructions.is_empty() {
            let max_pos = function
                .blocks
                .get(block_index)
                .ok_or(RuntimeSpillError::SourceMismatch)?
                .instructions
                .len();
            if positions
                .unpinned
                .iter()
                .chain(&positions.pinned)
                .chain(&positions.dedicated)
                .any(|&pos| pos > max_pos)
            {
                return Err(RuntimeSpillError::SourceMismatch);
            }
            continue;
        }
        for position in positions
            .unpinned
            .iter()
            .chain(&positions.pinned)
            .chain(&positions.dedicated)
        {
            let instruction = block
                .instructions
                .get(*position)
                .ok_or(RuntimeSpillError::SourceMismatch)?;
            if reload_clobbers
                .iter()
                .any(|unit| instruction.unit_live_in.contains(unit))
            {
                return Err(RuntimeSpillError::UnsupportedUse);
            }
        }
        if positions.end_of_block {
            let terminator = block
                .instructions
                .last()
                .ok_or(RuntimeSpillError::SourceMismatch)?;
            if reload_clobbers.iter().any(|unit| {
                terminator.unit_live_in.contains(unit) || terminator.unit_live_out.contains(unit)
            }) {
                return Err(RuntimeSpillError::UnsupportedUse);
            }
        }
    }
    Ok(())
}
