// Records pre- and post-insertion instruction index maps so boundary
// settlements can be remapped accurately when rewrites insert instructions.

use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedBoundarySettlement, SelectedBoundarySettlementPayload,
};

pub(crate) fn gap_tables(carries: bool, block: &SelectedBlock) -> (Vec<u32>, Vec<u32>) {
    let capacity = usize::from(carries) * (block.instructions.len() + 1);
    (Vec::with_capacity(capacity), Vec::with_capacity(capacity))
}

pub(crate) fn push_position(table: &mut Vec<u32>, carries: bool, at: usize) -> Option<()> {
    if carries {
        table.push(u32::try_from(at).ok()?);
    }
    Some(())
}

pub(crate) fn remap(
    settlements: &mut [SelectedBoundarySettlement],
    boundaries: &[u32],
    positions: &[u32],
    block: SelectedBlockId,
) -> Option<()> {
    for settlement in settlements {
        if settlement.block != block {
            continue;
        }
        // `ClaimCompletion` settlements anchor at the gap before any inserted
        // pre-instruction code (`boundaries`), whereas other settlements track
        // the rewritten instruction's final index (`positions`).
        let table = match settlement.settlement {
            SelectedBoundarySettlementPayload::ClaimCompletion(_) => boundaries,
            SelectedBoundarySettlementPayload::HostedExitProcessI32 { .. }
            | SelectedBoundarySettlementPayload::HostedWriteByteI32 { .. } => positions,
        };
        settlement.instruction_index = *table.get(settlement.instruction_index as usize)?;
    }
    Some(())
}
