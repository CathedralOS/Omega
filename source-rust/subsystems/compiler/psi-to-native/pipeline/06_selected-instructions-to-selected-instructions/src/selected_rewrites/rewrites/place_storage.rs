use selected_instructions::{
    LocalStorageSlotId, SelectedCasePayloadTransport, SelectedFunction, SelectedMemoryAccess,
    SelectedMemoryAccessRole, SelectedValueTransport, VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{PlaceId, StructuralPlaceKind};
use terminal_psi::StructuralPlaceDeclaration;

use crate::selected_rewrites::rewrites::block_edges::terminator_successors;
use crate::selected_rewrites::rewrites::condition_state::materialized_bits;

pub(crate) fn structural_place_declarations(
    function: &SelectedFunction,
) -> &[StructuralPlaceDeclaration] {
    function
        .structural
        .as_ref()
        .map_or(&[], |contract| contract.structural_places.as_slice())
}

pub(crate) fn local_slot_is_place_storage(
    slot: LocalStorageSlotId,
    place: PlaceId,
    structural_places: &[StructuralPlaceDeclaration],
) -> bool {
    match slot {
        LocalStorageSlotId::StructuralParameter { place: slot_place }
        | LocalStorageSlotId::StructuralBlockParameter {
            place: slot_place, ..
        } => slot_place == place,
        LocalStorageSlotId::Structural {
            operation,
            place: slot_place,
        } => {
            slot_place == place
                && structural_places.iter().any(|declaration| {
                    declaration.id == place
                        && matches!(
                            declaration.kind,
                            StructuralPlaceKind::OperationResult { producer, .. }
                                if producer == operation
                        )
                })
        }
        LocalStorageSlotId::Spill { .. }
        | LocalStorageSlotId::Boundary { .. }
        | LocalStorageSlotId::EdgeSnapshot { .. }
        | LocalStorageSlotId::StructuralCallArgument { .. }
        | LocalStorageSlotId::InvocationArgument { .. }
        | LocalStorageSlotId::InvocationResult { .. }
        | LocalStorageSlotId::BoundaryResult { .. }
        | LocalStorageSlotId::Inlined { .. }
        | LocalStorageSlotId::WideScalar { .. }
        | LocalStorageSlotId::WideScratch { .. } => false,
    }
}
pub(crate) fn extent_intersects(
    byte_offset: u32,
    byte_count: u32,
    dynamic_reach: bool,
    access: &SelectedMemoryAccess,
) -> bool {
    if dynamic_reach {
        return u64::from(byte_offset)
            < u64::from(access.byte_offset) + u64::from(access.byte_count);
    }
    u64::from(access.byte_offset) < u64::from(byte_offset) + u64::from(byte_count)
        && u64::from(byte_offset) < u64::from(access.byte_offset) + u64::from(access.byte_count)
}

pub(crate) fn resolved_sequence_position(
    access: &SelectedMemoryAccess,
    function: &SelectedFunction,
) -> Option<u64> {
    match access.role {
        SelectedMemoryAccessRole::ReadByteSequence { index, .. }
        | SelectedMemoryAccessRole::WriteByteSequence { index, .. } => {
            return constant_index(function, index)
                .and_then(|landed| u64::from(access.byte_offset).checked_add(landed));
        }
        SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::WriteIndexedStructural { .. } => {
            return function
                .memory_accesses
                .iter()
                .filter(|element| {
                    element.instruction == access.instruction
                        && element.origin == access.origin
                        && element.place == access.place
                })
                .filter_map(|element| match element.role {
                    SelectedMemoryAccessRole::ReadIndexedPrimitive { index, stride, .. }
                    | SelectedMemoryAccessRole::WriteIndexedPrimitive { index, stride, .. }
                    | SelectedMemoryAccessRole::WriteIndexedStructural { index, stride, .. } => {
                        Some((index, stride))
                    }
                    _ => None,
                })
                .try_fold(u64::from(access.byte_offset), |landed, (index, stride)| {
                    landed.checked_add(
                        constant_index(function, index)?.checked_mul(u64::from(stride))?,
                    )
                });
        }
        _ => {}
    }
    None
}

pub(crate) fn extent_reached_by(
    byte_offset: u32,
    byte_count: u32,
    dynamic_reach: bool,
    access: &SelectedMemoryAccess,
    function: &SelectedFunction,
) -> bool {
    if let Some(position) = resolved_sequence_position(access, function) {
        let start = u64::from(byte_offset);
        return if dynamic_reach {
            position >= start
        } else {
            position >= start && position < start + u64::from(byte_count)
        };
    }
    if dynamic_reach {
        return true;
    }
    u64::from(access.byte_offset) < u64::from(byte_offset) + u64::from(byte_count)
}

pub(crate) fn constant_index(
    function: &SelectedFunction,
    index: semantic_vocabulary::ValueId,
) -> Option<u64> {
    let mut carriers = function.virtual_registers.iter().filter(|register| {
        matches!(
            register.origin,
            VirtualRegisterOrigin::InstructionResult { source_value, .. } if source_value == index
        )
    });
    let carrier = carriers.next()?;
    if carriers.next().is_some() {
        return None;
    }
    let landed = materialized_bits(function, carrier.id).ok()?;
    if transport_defines(function, carrier.id) {
        return None;
    }
    Some(landed)
}

pub(crate) fn transport_defines(function: &SelectedFunction, register: VirtualRegisterId) -> bool {
    for block in &function.blocks {
        for successor in terminator_successors(&block.terminator) {
            if successor.bindings.iter().any(|binding| {
                matches!(
                    binding.transport,
                    SelectedValueTransport::Registers { parameter, .. } if parameter == register
                )
            }) {
                return true;
            }
            if let Some(case) = &successor.structural_case
                && case.payloads.iter().any(|payload| {
                    matches!(
                        payload.transport,
                        SelectedCasePayloadTransport::Unmaterialized { parameter }
                            | SelectedCasePayloadTransport::Registers { parameter, .. }
                            if parameter == register
                    )
                })
            {
                return true;
            }
        }
    }
    false
}
