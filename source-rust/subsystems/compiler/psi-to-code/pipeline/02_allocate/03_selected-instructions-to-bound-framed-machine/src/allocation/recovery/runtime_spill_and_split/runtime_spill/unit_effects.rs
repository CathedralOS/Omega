// Verifies that inserted spill stores and reloads do not clobber live physical
// register units (such as condition flags), optionally deferring spill stores
// past a live-flag span.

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
    preserve_live_units_inner(
        function_index,
        function,
        definitions,
        None,
        uses,
        reload_clobbers,
        store_clobbers,
    )
}

/// Like [`preserve_live_units`], but when a definition falls inside a live
/// condition-flag span (such as a chain of `SelectI64` instructions fed by one
/// `Compare`), defers the spill store to after the first later instruction in
/// the same block where `store_clobbers` are no longer live, provided the
/// spilled register is not read or redefined in the intervening instructions.
pub(crate) fn preserve_or_defer_live_units(
    function_index: usize,
    function: &SelectedFunction,
    definitions: &mut [StorageDefinition],
    definition_anchors: &mut [u32],
    uses: &[BlockUsePositions],
    reload_clobbers: &[RegisterUnitId],
    store_clobbers: &[RegisterUnitId],
) -> Result<(), RuntimeSpillError> {
    let mut deferred_updates: Vec<(usize, selected_instructions::SelectedInstructionId, usize)> =
        Vec::new();
    preserve_live_units_inner(
        function_index,
        function,
        definitions,
        Some(&mut deferred_updates),
        uses,
        reload_clobbers,
        store_clobbers,
    )?;
    for (def_ordinal, inst_id, anchor_idx) in deferred_updates {
        definitions[def_ordinal].position = StoragePosition::AfterInstruction(inst_id);
        if let Some(anchor_slot) = definition_anchors.get_mut(def_ordinal) {
            *anchor_slot = super::derivation::encode_definition_anchor(Some(anchor_idx))?;
        }
    }
    Ok(())
}

fn preserve_live_units_inner(
    function_index: usize,
    function: &SelectedFunction,
    definitions: &[StorageDefinition],
    mut deferred_updates: Option<
        &mut Vec<(usize, selected_instructions::SelectedInstructionId, usize)>,
    >,
    uses: &[BlockUsePositions],
    reload_clobbers: &[RegisterUnitId],
    store_clobbers: &[RegisterUnitId],
) -> Result<(), RuntimeSpillError> {
    let all_clobbers: Vec<_> = reload_clobbers
        .iter()
        .chain(store_clobbers)
        .copied()
        .collect();
    if all_clobbers.is_empty() {
        return Ok(());
    }
    // Fast path: when all clobber units fit in a 128-bit mask and no block in
    // the function implicitly touches any of them, skip full unit liveness.
    let clobber_mask = all_clobbers.iter().all(|u| (u.0 as usize) < 128).then(|| {
        all_clobbers
            .iter()
            .fold(0u128, |mask, &u| mask | (1u128 << u.0))
    });
    let any_clobber_used = (0..function.blocks.len()).any(|block_index| {
        if let Some(mask) = clobber_mask
            && let Some((implicit_mask, _, _, _, has_high_units, _)) =
                function.blocks.block_unit_masks(block_index)
            && !has_high_units
        {
            return (implicit_mask & mask) != 0;
        }
        function
            .blocks
            .block_implicit_units_and_fixed_views(block_index)
            .is_some_and(|(units, _)| units.iter().any(|unit| all_clobbers.contains(unit)))
    });
    if !any_clobber_used {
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
    for (def_ordinal, definition) in definitions.iter().enumerate() {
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
                let row = function
                    .blocks
                    .instruction_index_in_block(definition.block_index, instruction)
                    .and_then(|idx| block.instructions.get(idx))
                    .filter(|row| row.instruction == instruction)
                    .or_else(|| {
                        block
                            .instructions
                            .last()
                            .filter(|row| row.instruction == instruction)
                    })
                    .or_else(|| {
                        block
                            .instructions
                            .iter()
                            .find(|row| row.instruction == instruction)
                    })
                    .ok_or(RuntimeSpillError::SourceMismatch)?;
                &row.unit_live_out
            }
        };
        if store_clobbers.iter().any(|unit| live.contains(unit)) {
            let mut deferred = false;
            if let Some(updates) = deferred_updates.as_deref_mut()
                && let StoragePosition::AfterInstruction(def_inst) = definition.position
                && let Some(def_idx) = function
                    .blocks
                    .instruction_index_in_block(definition.block_index, def_inst)
            {
                let func_insts = &function.blocks[definition.block_index].instructions;
                // Stop scanning as soon as any intervening instruction reads or
                // redefines the spilled register: deferring past a use would
                // leave the slot stale, and deferring past a redef would store
                // the wrong value.
                for (k, inst) in func_insts.iter().enumerate().skip(def_idx + 1) {
                    if inst
                        .operands
                        .iter()
                        .any(|op| op.virtual_register == definition.register)
                    {
                        break;
                    }
                    if let Some(row) = block.instructions.get(k)
                        && row.instruction == inst.id
                        && !store_clobbers
                            .iter()
                            .any(|unit| row.unit_live_out.contains(unit))
                    {
                        updates.push((def_ordinal, inst.id, k));
                        deferred = true;
                        break;
                    }
                }
            }
            if !deferred {
                return Err(RuntimeSpillError::UnsupportedUse);
            }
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
