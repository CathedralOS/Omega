// Resolves structural edge-transfer chunk loads and snapshot copies reading a spilled address carrier.

use super::super::{RuntimeSpillError, StructuralArgumentUse, next_chunk, slot, snapshot_copy};
use super::SparseBlockLists;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedFunction, SelectedInstructionKind, SelectedMemoryAccessOrigin,
    SelectedMemoryAccessRole, VirtualRegisterId,
};
use semantic_vocabulary::{EdgeId, PlaceId};

pub(super) fn resolve_structural_uses(
    function: &SelectedFunction,
    register: VirtualRegisterId,
    function_scan: usize,
    ceiling: u64,
    steps: &mut usize,
    structural_uses: &mut [StructuralArgumentUse],
    use_positions: &mut [slot::BlockUsePositions],
    shared_reload: &[bool],
    span_closes: &SparseBlockLists<usize>,
) -> Result<(), RuntimeSpillError> {
    let charged =
        |count: usize| u64::try_from(count).map_err(|_| RuntimeSpillError::IdentityOverflow);
    let mut steps_val = *steps;
    if !structural_uses.is_empty() {
        let mut chunk_loads: Vec<(
            (EdgeId, PlaceId),
            &selected_instructions::SelectedMemoryAccess,
        )> = Vec::new();
        for access in &function.memory_accesses {
            if let SelectedMemoryAccessOrigin::Edge(edge) = access.origin
                && matches!(
                    access.role,
                    SelectedMemoryAccessRole::ReadPlace
                        | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                )
            {
                chunk_loads.push(((edge, access.place), access));
            }
        }
        chunk_loads.sort_unstable_by_key(|&(key, access)| (key, access.byte_offset));
        let accesses_for = |edge: EdgeId, place: PlaceId| {
            let key = (edge, place);
            let start = chunk_loads.partition_point(|&(entry_key, _)| entry_key < key);
            let end = start
                + chunk_loads[start..]
                    .iter()
                    .take_while(|&&(entry_key, _)| entry_key == key)
                    .count();
            &chunk_loads[start..end]
        };
        steps_val = structural_uses
            .iter()
            .try_fold(function_scan, |total, pending| {
                total.checked_add(accesses_for(pending.edge, pending.place).len())
            })
            .and_then(|walks| steps_val.checked_add(walks))
            .ok_or(RuntimeSpillError::IdentityOverflow)?;
        if charged(steps_val)? > ceiling {
            return Err(RuntimeSpillError::WorkBudgetExceeded);
        }
        for pending in structural_uses {
            if pending.byte_size == 0 {
                pending.dedicated_reload = true;
                use_positions[pending.block].end_of_block = true;
                continue;
            }
            let accesses = accesses_for(pending.edge, pending.place);
            if accesses.is_empty() {
                return Err(RuntimeSpillError::UnsupportedUse);
            }
            let block = &function.blocks[pending.block];
            let mut positions = Vec::with_capacity(accesses.len());
            let mut read_instructions = Vec::with_capacity(accesses.len());
            let mut pinned = false;
            let mut offset = 0u32;
            for &(_, access) in accesses.iter().filter(|&&(_, access)| {
                access.byte_offset >= pending.source_byte_offset
                    && access.byte_offset - pending.source_byte_offset < pending.byte_size
                    && pending.source_read_roles.contains(&access.role)
            }) {
                let Some(index) = function
                    .blocks
                    .instruction_index_in_block(pending.block, access.instruction)
                else {
                    continue;
                };
                let instruction = &block.instructions[index];
                if super::is_byte_copy(instruction.kind) {
                    let Some(use_index) = snapshot_copy::source_use(
                        block,
                        index,
                        register,
                        pending.source_byte_offset,
                        pending.byte_size,
                        &mut steps_val,
                        ceiling,
                    )?
                    else {
                        continue;
                    };
                    let source_use = &block.instructions[use_index];
                    if read_instructions.contains(&access.instruction) {
                        continue;
                    }
                    if offset != 0
                        || access.byte_offset != pending.source_byte_offset
                        || access.byte_count != pending.byte_size
                    {
                        return Err(RuntimeSpillError::UnsupportedUse);
                    }
                    pinned |= source_use.operands[0].fixed_view.is_some();
                    positions.push(use_index);
                    pending.loads.push(source_use.id);
                    read_instructions.push(access.instruction);
                    offset = pending.byte_size;
                    continue;
                }
                if !instruction
                    .operands
                    .first()
                    .is_some_and(|operand| operand.virtual_register == register)
                {
                    continue;
                }
                if read_instructions.contains(&access.instruction) {
                    continue;
                }
                let Some(width) = next_chunk(pending.byte_size, offset) else {
                    return Err(RuntimeSpillError::UnsupportedUse);
                };
                let source_offset = pending
                    .source_byte_offset
                    .checked_add(offset)
                    .ok_or(RuntimeSpillError::UnsupportedUse)?;
                if access.byte_offset != source_offset || access.byte_count != u32::from(width) {
                    return Err(RuntimeSpillError::UnsupportedUse);
                }
                let expected_kind = match width {
                    8 => SelectedInstructionKind::Load64 {
                        byte_offset: source_offset,
                    },
                    4 => SelectedInstructionKind::Load32 {
                        byte_offset: source_offset,
                    },
                    2 => SelectedInstructionKind::Load16 {
                        byte_offset: source_offset,
                    },
                    _ => SelectedInstructionKind::Load8 {
                        byte_offset: source_offset,
                    },
                };
                let Some(address) = instruction.operands.first() else {
                    return Err(RuntimeSpillError::UnsupportedUse);
                };
                if instruction.kind != expected_kind
                    || address.virtual_register != register
                    || address.access != RegisterOperandAccess::Use
                {
                    return Err(RuntimeSpillError::UnsupportedUse);
                }
                pinned |= address.fixed_view.is_some();
                positions.push(index);
                pending.loads.push(access.instruction);
                read_instructions.push(access.instruction);
                offset += u32::from(width);
            }
            if offset != pending.byte_size {
                return Err(RuntimeSpillError::UnsupportedUse);
            }
            // A structural edge binding needs one address register at the
            // terminator; if a span close occurs at or after the first chunk
            // load (or multiple loads cannot share one unpinned reload), force
            // a dedicated end-of-block reload for the edge binding.
            let first = *positions.iter().min().unwrap();
            pending.dedicated_reload = span_closes
                .block_slice(pending.block)
                .last()
                .is_some_and(|&last| last >= first)
                || (pending.loads.len() > 1 && (!shared_reload[pending.block] || pinned));
            if pending.dedicated_reload {
                use_positions[pending.block].end_of_block = true;
            }
        }
    }
    *steps = steps_val;
    Ok(())
}
