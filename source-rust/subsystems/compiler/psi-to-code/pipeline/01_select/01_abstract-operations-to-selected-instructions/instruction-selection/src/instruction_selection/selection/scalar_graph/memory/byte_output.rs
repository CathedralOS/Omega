// Lowers `HostedWriteByteI32` operations by allocating a 1-byte boundary stack slot and recording the block-relative settlement.

use super::super::{
    Builder, IntegerSign, LegalizedScalarInstructionKind, SelectedBlockId, SelectedInstructionKind,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use selected_instructions::{
    LocalStorageSlotId, SelectedBoundarySettlement, SelectedBoundarySettlementPayload,
    SelectedLocalStorageSlot,
};

pub(crate) fn emit(
    row: &EmissionRow<'_>,
    block: SelectedBlockId,
    block_start: usize,
    builder: &mut Builder<'_>,
) -> Result<bool, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::HostedWriteByteI32 {
        boundary,
        execution,
        source,
    } = *row.payload()
    else {
        return Ok(false);
    };
    let (_, input, _, scalar_type) = builder
        .resolve(source)
        .ok_or_else(|| SelectedInstructionError::custody())?;
    if row.result.is_some()
        || !matches!(row.ownership, [operation_evidence::provenance::OwnershipEvent::ClaimCompletion(claims)] if claims.is_empty())
        || !matches!(scalar_type, semantic_vocabulary::ClosedScalarType::Integer(integer)
            if integer.bits() == 32 && integer.sign() == IntegerSign::Signed)
    {
        return Err(SelectedInstructionError::custody());
    }
    // Hosted byte writes pass a pointer to a 1-byte stack buffer to the OS
    // write syscall, so we reserve a dedicated boundary slot and record the
    // block-relative instruction index for settlement tracking.
    let slot = LocalStorageSlotId::Boundary {
        operation: row.operation,
    };
    builder
        .transport
        .local_slots
        .push(SelectedLocalStorageSlot {
            id: slot,
            byte_size: 1,
            alignment: 1,
            reason: selected_instructions::StackSlotReason::BoundaryStaging(row.operation),
        });
    let instruction_index = builder
        .instructions
        .len()
        .checked_sub(block_start)
        .and_then(|value| u32::try_from(value).ok())
        .ok_or_else(|| SelectedInstructionError::custody())?;
    builder
        .transport
        .settlements
        .push(SelectedBoundarySettlement {
            block,
            instruction_index,
            settlement: SelectedBoundarySettlementPayload::HostedWriteByteI32 {
                operation: row.operation,
                execution,
                boundary,
                source,
            },
        });
    builder.emit(
        SelectedInstructionKind::HostedWriteByteI32 { slot: slot.into() },
        builder
            .constraints
            .hosted_write_byte_i32
            .ok_or_else(|| SelectedInstructionError::custody())?,
        &[input],
        operation_provenance(row, [source]),
    )?;
    Ok(true)
}
