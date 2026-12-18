// Locates the floating-point control save/restore instructions and 8-byte
// `Boundary` stack slot around a foreign call, emitting span obligations.

use machine_code::FunctionTargetFrameLayout;
use machine_code::foreign_call_plans::{
    ForeignFloatingControlPlan, InstructionSpanObligation, InstructionSpanSequence,
};
use selected_instructions::{
    LocalStorageSlotId, SelectedBlock, SelectedFunction, SelectedNormalizedForeignCall,
};

pub(super) fn derive(
    function: &SelectedFunction,
    block: &SelectedBlock,
    frame: &FunctionTargetFrameLayout,
    record: &SelectedNormalizedForeignCall,
    rows: selected_instructions::calls::normalized_foreign::return_transport::SpillRows<'_>,
    spans: &mut Vec<InstructionSpanObligation>,
) -> Result<ForeignFloatingControlPlan, &'static str> {
    let operation = record
        .invocation_site
        .operation()
        .ok_or("floating controls have no source operation")?;
    let slot = LocalStorageSlotId::Boundary { operation };
    let transport = selected_instructions::calls::normalized_foreign::return_transport::resolve(
        function, block, record,
    )
    .ok_or("foreign result transport has no exact control restore")?;
    let call_position = transport.call_position;
    let restore_position = transport
        .restore_position
        .ok_or("foreign control restore is absent")?;
    let save_position =
        selected_instructions::calls::normalized_foreign::return_transport::save_position(
            function,
            block,
            record,
            call_position,
            rows,
        )
        .ok_or(
            "foreign control save envelope contains unrelated effects or invalid private transport",
        )?;
    let save = &block.instructions[save_position];
    let restore = block
        .instructions
        .get(restore_position)
        .ok_or("foreign control restore position is outside the block")?;
    let mut homes = function
        .local_storage_slots
        .iter()
        .filter(|home| home.id == slot);
    let home = homes.next().ok_or("foreign control slot is absent")?;
    let mut placements = frame
        .local_storage_slots
        .iter()
        .filter(|home| home.id == slot);
    let placement = placements
        .next()
        .ok_or("foreign control slot has no frame placement")?;
    if homes.next().is_some()
        || placements.next().is_some()
        || home.byte_size != 8
        || home.alignment != 8
        || placement.size_bytes != home.byte_size
        || placement.alignment_bytes != home.alignment
        || placement.frame_offset_bytes < frame.outgoing_abi_area.byte_size
        || !placement.frame_offset_bytes.is_multiple_of(8)
        || placement
            .frame_offset_bytes
            .checked_add(8)
            .ok_or("foreign control frame extent overflows")?
            > frame.frame_size_bytes
    {
        return Err("foreign control slot extent or alignment does not match the frame");
    }
    let saved_slot_byte_offset = u32::try_from(
        placement
            .frame_offset_bytes
            .checked_sub(frame.red_zone_resident_bytes)
            .ok_or("foreign control slot precedes committed frame")?,
    )
    .map_err(|_| "foreign control slot offset is not addressable")?;
    spans.push(InstructionSpanObligation::Before {
        first: save.id,
        second: record.instruction,
    });
    spans.push(InstructionSpanObligation::Contiguous(
        InstructionSpanSequence(
            block.instructions[call_position..=restore_position]
                .iter()
                .map(|instruction| instruction.id)
                .collect(),
        ),
    ));
    Ok(ForeignFloatingControlPlan {
        saved_slot_byte_offset,
        save: save.id,
        restore: restore.id,
    })
}
