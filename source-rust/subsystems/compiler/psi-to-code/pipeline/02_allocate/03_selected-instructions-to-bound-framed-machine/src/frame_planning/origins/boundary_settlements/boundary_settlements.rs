// We close boundary source correspondence before encoding drops instruction
// columns, recording the concrete `SelectedInstructionId` anchor for every
// hosted boundary settlement so publication can later resolve those anchors and
// independently decode the emitted bytes.
//
// `capture_function` locates each settlement's block and instruction (or block
// terminator at `index == block.instructions.len()`) and checks that:
//   - `HostedWriteByteI32` sits in a block body with its matching boundary
//     scratch slot, single operand, and exact operation/value provenance.
//   - `HostedExitProcessI32` sits on a `HostedExitProcess` terminator with its
//     matching completion edge and exact value provenance.
//   - `ClaimCompletion` carries its anchor directly.

// Provenance: unit tests covering anchor preservation, source/slot substitution
// refusal, and duplicate/missing block handling live in `tests.rs`.

use machine_code::boundary_settlements::{
    PhysicalBoundarySettlement, PhysicalBoundarySettlementFunction, PhysicalBoundarySettlements,
};
use selected_instructions::{
    LocalStorageSlotId, SelectedBoundarySettlementPayload, SelectedFunction,
    SelectedInstructionKind, SelectedTerminator,
};

pub fn capture(
    program: &post_allocation_machine::PostAllocationMachineProgram,
) -> PhysicalBoundarySettlements {
    PhysicalBoundarySettlements {
        functions: program
            .functions
            .iter()
            .map(|function| PhysicalBoundarySettlementFunction {
                machine: function.machine,
                rows: capture_function(function),
            })
            .collect(),
    }
}

pub fn capture_function(
    function: &SelectedFunction,
) -> Result<Vec<PhysicalBoundarySettlement>, &'static str> {
    if function.boundary_settlements.is_empty() {
        return Ok(Vec::new());
    }
    // Only index directly by `block.id` when IDs densely match `0..len` (which
    // also guarantees uniqueness); otherwise scan to catch duplicate block IDs.
    let dense_blocks = function.boundary_settlements.len() > 1
        && function
            .blocks
            .iter()
            .enumerate()
            .all(|(index, block)| block.id.0 as usize == index);
    let mut rows = Vec::with_capacity(function.boundary_settlements.len());
    for located in &function.boundary_settlements {
        let block = if dense_blocks {
            function
                .blocks
                .get(located.block.0 as usize)
                .ok_or("settlement has no block")?
        } else {
            let mut blocks = function
                .blocks
                .iter()
                .filter(|block| block.id == located.block);
            let block = blocks.next().ok_or("settlement has no block")?;
            if blocks.next().is_some() {
                return Err("settlement has duplicate blocks");
            }
            block
        };
        let index =
            usize::try_from(located.instruction_index).map_err(|_| "settlement index overflow")?;
        let instruction = block
            .instructions
            .get(index)
            .or_else(|| {
                (index == block.instructions.len())
                    .then(|| selected_instructions::terminator_instruction(&block.terminator))
            })
            .ok_or("settlement position is outside block")?;
        match &located.settlement {
            SelectedBoundarySettlementPayload::HostedWriteByteI32 {
                operation, source, ..
            } => {
                let slot = LocalStorageSlotId::Boundary {
                    operation: *operation,
                };
                if index == block.instructions.len()
                    || instruction.kind
                        != (SelectedInstructionKind::HostedWriteByteI32 { slot: slot.into() })
                    || instruction.operands.len() != 1
                    || instruction.provenance.operations_slice().last() != Some(operation)
                    || instruction.provenance.values_slice() != [*source]
                {
                    return Err("byte output source or scratch substitution");
                }
            }
            SelectedBoundarySettlementPayload::HostedExitProcessI32 { edge, source, .. } => {
                let SelectedTerminator::HostedExitProcess {
                    completion_edge, ..
                } = &block.terminator
                else {
                    return Err("process exit terminal");
                };
                if index != block.instructions.len()
                    || edge != completion_edge
                    || instruction.kind != SelectedInstructionKind::HostedExitProcessI32
                    || instruction.operands.len() != 1
                    || instruction.provenance.edges_slice().last() != Some(edge)
                    || instruction.provenance.values_slice() != [*source]
                {
                    return Err("process exit source substitution");
                }
            }
            SelectedBoundarySettlementPayload::ClaimCompletion(_) => {}
        }
        rows.push(PhysicalBoundarySettlement {
            block: located.block,
            anchor: instruction.id,
            settlement: located.settlement.clone(),
        });
    }
    Ok(rows)
}

#[cfg(test)]
mod tests;
