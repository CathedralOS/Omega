// Reserves local frame slots, builds call-argument descriptors, and emits provenance-tracked local slot addresses and stores.

use super::super::{Builder, PlaceId, SelectedMemoryAccessRole, VirtualRegisterId, memory};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::provenance_for;
use crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use selected_instructions::{FrameStorageSlotId, LocalStorageSlotId};

/// Reserve the operation's one `Boundary` local slot and return a pointer
/// to it. `duplicate` is the refusal when the slot is empty or already
/// reserved by this operation.
pub(crate) fn boundary_scratch(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    anchor: PlaceId,
    byte_size: u32,
    alignment: u16,
    duplicate: &'static str,
) -> Result<(LocalStorageSlotId, VirtualRegisterId), SelectedInstructionError> {
    let slot = LocalStorageSlotId::Boundary {
        operation: row.operation,
    };
    if byte_size == 0
        || builder
            .transport
            .local_slots
            .iter()
            .any(|item| item.id == slot)
    {
        return Err(SelectedInstructionError::custody_because(duplicate));
    }
    builder
        .transport
        .local_slots
        .push(selected_instructions::SelectedLocalStorageSlot {
            id: slot,
            byte_size,
            alignment,
            reason: selected_instructions::StackSlotReason::NonInlinedAbiCall(row.operation),
        });
    let pointer = transport_register(builder, anchor, 0)?;
    memory(
        builder,
        row,
        anchor,
        0,
        byte_size,
        SelectedMemoryAccessRole::AddressLocal { slot },
    )?;
    let address_provenance = builder.invocation_provenance(row.operation.into());
    builder.emit_frame_address(FrameStorageSlotId::Local(slot), pointer, address_provenance)?;
    Ok((slot, pointer))
}

// Recovers the place that owns `slot` so memory-access records stay tied to the
// caller's place even for call/invoke argument slots.
fn storage_origin_place(
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    slot: LocalStorageSlotId,
) -> Option<PlaceId> {
    let argument_index = match (slot, row.invocation_site()) {
        (
            LocalStorageSlotId::StructuralCallArgument {
                operation,
                argument_index,
            },
            semantic_vocabulary::InvocationSite::Operation(site),
        ) if operation == site => argument_index,
        (
            LocalStorageSlotId::InvocationArgument {
                edge,
                argument_index,
            },
            semantic_vocabulary::InvocationSite::InvokeNoNormal(site),
        ) if edge == site => argument_index,
        (
            LocalStorageSlotId::StructuralCallArgument { .. }
            | LocalStorageSlotId::InvocationArgument { .. },
            _,
        ) => return None,
        _ => return slot.structural_place(),
    };
    row.invocation_argument_place(usize::try_from(argument_index).ok()?)
}

pub(crate) enum PresentedDescriptor {
    Address(VirtualRegisterId), // Pointer to a stack-spilled 8-byte descriptor slot.
    Words([VirtualRegisterId; 2]), // Two-register (data_ptr, length) descriptor passed directly.
}

fn slot_reason_for_descriptor(
    slot: LocalStorageSlotId,
) -> Result<selected_instructions::StackSlotReason, SelectedInstructionError> {
    match slot {
        LocalStorageSlotId::StructuralCallArgument { operation, .. } => Ok(
            selected_instructions::StackSlotReason::NonInlinedAbiCall(operation),
        ),
        LocalStorageSlotId::InvocationArgument { edge, .. }
        | LocalStorageSlotId::InvocationResult { edge }
        | LocalStorageSlotId::EdgeSnapshot { edge, .. } => Ok(
            selected_instructions::StackSlotReason::EdgeTransferScratch(edge),
        ),
        LocalStorageSlotId::Boundary { operation }
        | LocalStorageSlotId::BoundaryResult { operation } => Ok(
            selected_instructions::StackSlotReason::BoundaryStaging(operation),
        ),
        LocalStorageSlotId::Structural { place, .. } => {
            Ok(selected_instructions::StackSlotReason::NonRegisterAggregate(place))
        }
        LocalStorageSlotId::StructuralParameter { place } => {
            Ok(selected_instructions::StackSlotReason::StructuralParameterHome(place))
        }
        LocalStorageSlotId::StructuralBlockParameter { place, .. } => {
            Ok(selected_instructions::StackSlotReason::StructuralBlockParameterHome(place))
        }
        LocalStorageSlotId::Spill { .. }
        | LocalStorageSlotId::Inlined { .. }
        | LocalStorageSlotId::WideScalar { .. }
        | LocalStorageSlotId::WideScratch { .. } => Err(SelectedInstructionError::custody()),
    }
}

pub(crate) fn descriptor(
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    slot: LocalStorageSlotId,
    first_word: VirtualRegisterId,
    second_word: VirtualRegisterId,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    builder
        .transport
        .local_slots
        .push(selected_instructions::SelectedLocalStorageSlot {
            id: slot,
            byte_size: 16,
            alignment: 8,
            reason: slot_reason_for_descriptor(slot)?,
        });
    store(builder, row, slot, 0, first_word)?;
    store(builder, row, slot, 8, second_word)?;
    address(builder, row, slot, 0, 16, false)
}

pub(crate) fn fixed_array_argument(
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: PlaceId,
    argument_index: u32,
    backing: VirtualRegisterId,
    length: u64,
    descriptor_byte_size: u32,
) -> Result<PresentedDescriptor, SelectedInstructionError> {
    if !matches!(descriptor_byte_size, 8 | 16) {
        return Err(SelectedInstructionError::custody());
    }
    // 16-byte descriptors travel as two register words (backing, length); 8-byte
    // pointer-only descriptors spill into a call-argument slot and pass its address.
    if descriptor_byte_size == 16 {
        let count = transport_register(builder, place, 8)?;
        let count_prov = provenance_for(builder, row);
        builder.emit_materialize_i64(
            semantic_vocabulary::IntegerValue::Unsigned(u128::from(length)),
            count,
            count_prov,
        )?;
        return Ok(PresentedDescriptor::Words([backing, count]));
    }
    let slot = crate::instruction_selection::selection::construction::scalar_graph::call_arguments::argument_slot(
        row,
        argument_index,
    )?;
    builder
        .transport
        .local_slots
        .push(selected_instructions::SelectedLocalStorageSlot {
            id: slot,
            byte_size: descriptor_byte_size,
            alignment: 8,
            reason: slot_reason_for_descriptor(slot)?,
        });
    store(builder, row, slot, 0, backing)?;
    Ok(PresentedDescriptor::Address(address(
        builder,
        row,
        slot,
        0,
        descriptor_byte_size,
        false,
    )?))
}

pub(crate) fn byte_field_argument(
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: PlaceId,
    field: VirtualRegisterId,
    field_offset: u32,
    indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
) -> Result<PresentedDescriptor, SelectedInstructionError> {
    let length = transport_register(builder, place, field_offset)?;
    super::super::runtime_address::footprint(
        builder,
        row,
        place,
        field_offset,
        8,
        indices,
        super::super::runtime_address::Written::None,
    )?;
    let row_provenance = builder.invocation_provenance(row.invocation_site());
    builder.emit_load64(0, field, length, row_provenance.clone())?;
    let data = transport_register(
        builder,
        place,
        field_offset.checked_add(8).ok_or_else(|| invalid())?,
    )?;
    builder.emit_address_offset(8, field, data, row_provenance)?;
    Ok(PresentedDescriptor::Words([data, length]))
}

pub(crate) fn store(
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    slot: LocalStorageSlotId,
    offset: u32,
    value: VirtualRegisterId,
) -> Result<(), SelectedInstructionError> {
    memory(
        builder,
        row,
        storage_origin_place(row, slot).ok_or_else(|| invalid())?,
        offset,
        8,
        SelectedMemoryAccessRole::WriteLocal { slot },
    )?;
    let store_prov = provenance_for(builder, row);
    builder.emit_store64(FrameStorageSlotId::Local(slot), offset, value, store_prov)
}

pub(crate) fn address(
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    slot: LocalStorageSlotId,
    offset: u32,
    byte_count: u32,
    settles_work: bool,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let place = storage_origin_place(row, slot).ok_or_else(invalid)?;
    let register = transport_register(builder, place, offset)?;
    memory(
        builder,
        row,
        place,
        offset,
        byte_count,
        SelectedMemoryAccessRole::AddressLocal { slot },
    )?;
    let mut provenance = provenance_for(builder, row);
    if settles_work {
        provenance.set_work(row.invocation_work().to_vec());
    }
    builder.emit_frame_address(FrameStorageSlotId::Local(slot), register, provenance)?;
    Ok(register)
}
