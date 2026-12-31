// Verifies that a primitive scalar local place is established by a single same-block `FrameAddress` + `Store` pair matching its producer provenance.

use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedFunction, SelectedInstructionKind,
    SelectedMemoryAccessOrigin, SelectedMemoryAccessRole, VirtualRegisterOrigin,
};
use semantic_vocabulary::{OperationId, PlaceId, ScalarType};
use terminal_psi::StructuralTypeShape;

pub(super) fn primitive_size(scalar: ScalarType) -> Option<u8> {
    match scalar {
        ScalarType::Integer(integer) => match integer.bits() {
            Some(bits @ (8 | 16 | 32 | 64)) => Some((bits / 8) as u8),
            _ => None,
        },
        ScalarType::UnsizedBoolean => None,
        ScalarType::BooleanBits(width) => u8::try_from(width.bytes()).ok(),
        ScalarType::Callable(_) => Some(8),
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32) => Some(4),
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64) => Some(8),
    }
}

pub(super) fn establishment(
    producer: Option<(
        OperationId,
        terminal_psi::StructuralOperationResult,
        operation_operands::values::AbstractResult,
    )>,
    selected: &SelectedFunction,
    place: PlaceId,
) -> Option<(OperationId, u8)> {
    let (operation, result, value) = producer?;
    let size = primitive_size(value.scalar_type)?;
    let contract = selected.structural.as_ref()?;
    if result.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
        || !result.projected_qualifications.is_empty()
        || !result.qualification_establishments.is_empty()
        || !result.claims.is_empty()
        || contract
            .structural_places
            .iter()
            .filter(|declaration| {
                declaration.id == place
                    && declaration.kind
                        == semantic_vocabulary::StructuralPlaceKind::OperationResult {
                            producer: operation,
                            structural_type: result.structural_type,
                        }
            })
            .count()
            != 1
        || contract
            .structural_types
            .iter()
            .filter(|declaration| {
                declaration.id == result.structural_type
                    && declaration.shape == StructuralTypeShape::PrimitiveScalar(value.scalar_type)
            })
            .count()
            != 1
    {
        return None;
    }
    let slot = LocalStorageSlotId::Structural { operation, place };
    let mut slots = selected
        .local_storage_slots
        .iter()
        .filter(|row| row.id == slot);
    let home = slots.next()?;
    if slots.next().is_some()
        || home.byte_size != u32::from(size)
        || home.alignment != u16::from(size)
    {
        return None;
    }
    let mut accesses = selected
        .memory_accesses
        .iter()
        .filter(|row| row.origin == SelectedMemoryAccessOrigin::Operation(operation));
    let address = accesses.next()?;
    let store = accesses.next()?;
    if accesses.next().is_some()
        || address.place != place
        || address.byte_offset != 0
        || address.byte_count != u32::from(size)
        || address.role != (SelectedMemoryAccessRole::AddressLocal { slot })
        || store.place != place
        || store.byte_offset != 0
        || store.byte_count != u32::from(size)
        || store.role != SelectedMemoryAccessRole::WritePlace
    {
        return None;
    }
    let block_index = selected.blocks.instruction_block(address.instruction)?;
    let address_position = selected
        .blocks
        .instruction_index_in_block(block_index, address.instruction)?;
    let store_position = selected
        .blocks
        .instruction_index_in_block(block_index, store.instruction)?;
    let block = &selected.blocks[block_index];
    let address_instruction = &block.instructions[address_position];
    let store_instruction = &block.instructions[store_position];
    let pointer = address_instruction.operands.first()?.virtual_register;
    // Both instructions must live in the same block with `FrameAddress` before
    // `Store` so the pointer register is defined prior to the initializing write.
    if address_position >= store_position
        || address_instruction.kind
            != (SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot).into(),
                byte_offset: 0,
            })
        || address_instruction.operands.len() != 1
        || store_instruction.kind
            != (SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: size,
            })
        || store_instruction.operands.len() != 2
        || store_instruction.operands[0].virtual_register != pointer
        || address_instruction.provenance.operations_slice().last() != Some(&operation)
        || store_instruction.provenance.operations_slice().last() != Some(&operation)
        || !store_instruction
            .provenance
            .values_slice()
            .contains(&value.value)
        || !selected
            .virtual_register(store_instruction.operands[1].virtual_register)
            .is_some_and(|register| {
                register.scalar_type == value.scalar_type
                    && matches!(register.origin,
                    VirtualRegisterOrigin::EntryParameter { source_value, .. }
                    | VirtualRegisterOrigin::BlockParameter { source_value, .. }
                    | VirtualRegisterOrigin::InstructionResult { source_value, .. }
                    if source_value == value.value)
            })
        || !selected.virtual_register(pointer).is_some_and(|register| {
            register.origin
                == (VirtualRegisterOrigin::AbiTransport {
                    instruction: address.instruction,
                    place,
                    byte_offset: 0,
                })
        })
    {
        return None;
    }
    Some((operation, size))
}
