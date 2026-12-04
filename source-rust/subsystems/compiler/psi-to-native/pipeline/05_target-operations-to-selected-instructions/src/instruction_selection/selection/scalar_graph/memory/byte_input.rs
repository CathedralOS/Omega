use super::super::{
    Builder, LegalizedScalarInstructionKind, SelectedBlockId, SelectedInstructionKind,
    SelectedInstructionProvenance,
};
use crate::instruction_selection::SelectedInstructionError;
use legalized_operations::LegalizedScalarInstruction;
use selected_instructions::{
    SelectedBoundarySettlement, SelectedBoundarySettlementPayload, SelectedMemoryAccessOrigin,
    SelectedMemoryAccessRole,
};

pub(crate) fn emit(
    row: &LegalizedScalarInstruction,
    block: SelectedBlockId,
    block_start: usize,
    builder: &mut Builder<'_>,
) -> Result<bool, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::HostedReadByte {
        boundary,
        result,
        layout,
    } = &row.kind
    else {
        return Ok(false);
    };
    if !row.has_valid_hosted_read_byte_shape()
        || row.result.is_some()
        || !matches!(row.ownership.as_slice(), [operation_evidence::provenance::OwnershipEvent::ClaimCompletion(claims)] if claims.is_empty())
    {
        return Err(SelectedInstructionError::custody());
    }
    let slot = builder.transport.push_structural_local_slot(
        row.operation,
        result.place,
        layout.shape.byte_size,
        layout.shape.alignment,
    );
    let instruction_index = builder
        .instructions
        .len()
        .checked_sub(block_start)
        .ok_or_else(|| SelectedInstructionError::custody())?
        .try_into()
        .map_err(|_| SelectedInstructionError::custody())?;
    builder
        .transport
        .settlements
        .push(SelectedBoundarySettlement {
            block,
            instruction_index,
            settlement: SelectedBoundarySettlementPayload::HostedReadByte {
                operation: row.operation,
                boundary: *boundary,
                result: result.clone(),
                layout: layout.clone(),
            },
        });
    builder.emit(
        SelectedInstructionKind::HostedReadByte { slot },
        builder
            .constraints
            .keys
            .hosted_read_byte
            .ok_or_else(|| SelectedInstructionError::custody())?,
        &[],
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![row.operation],
                work: row.work.clone(),
                ..Default::default()
            },
        ),
    )?;
    let pointer = super::super::structural::transport_register(builder, result.place, 0)?;
    super::super::structural::memory_at_origin(
        builder,
        SelectedMemoryAccessOrigin::Operation(row.operation),
        result.place,
        0,
        layout.shape.byte_size,
        SelectedMemoryAccessRole::AddressLocal { slot },
    )?;
    builder.emit_local_frame_address(slot, pointer, Default::default())?;
    builder.transport.pointers.push((result.place, pointer));
    Ok(true)
}
