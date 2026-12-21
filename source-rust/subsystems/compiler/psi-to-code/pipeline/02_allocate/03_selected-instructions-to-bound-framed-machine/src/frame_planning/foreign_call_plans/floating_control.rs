// Bind the selected floating-control pair to its 8-byte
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
    roster: &crate::SelectedInstructionRoster<'_>,
    spans: &mut Vec<InstructionSpanObligation>,
) -> Result<ForeignFloatingControlPlan, &'static str> {
    let operation = record
        .invocation_site
        .operation()
        .ok_or("floating controls have no source operation")?;
    let slot = LocalStorageSlotId::Boundary { operation };
    let [save, restore] = record
        .transport
        .controls
        .ok_or("foreign control pair is absent")?;
    let position = |id| {
        roster
            .position_in(block, id)
            .ok_or("foreign control instruction is absent or repeated")
    };
    let call_position = position(record.instruction)?;
    let restore_position = position(restore)?;
    if position(save)? >= call_position || call_position >= restore_position {
        return Err("foreign control instructions do not surround their call");
    }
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
        first: save,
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
        save,
        restore,
    })
}
