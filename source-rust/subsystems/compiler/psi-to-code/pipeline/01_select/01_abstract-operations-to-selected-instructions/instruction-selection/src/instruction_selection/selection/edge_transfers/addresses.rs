// Emits address-bearing structural edge transfers into destination local storage slots.

use super::emission::Emission;
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::edge_transfers::invalid;
use selected_instructions::{
    SelectedAddressBase, SelectedInstructionKind, SelectedMemoryAccessRole,
    SelectedStructuralBinding, SelectedStructuralTransport,
};

type Address = (
    SelectedAddressBase,
    u32,
    u32,
    selected_instructions::LocalStorageSlotId,
);

fn address(transport: SelectedStructuralTransport) -> Option<Address> {
    match transport {
        SelectedStructuralTransport::Address {
            base,
            byte_offset,
            byte_count,
            destination,
        } => Some((base, byte_offset, byte_count, destination)),
        SelectedStructuralTransport::Unused
        | SelectedStructuralTransport::WholeValue { .. }
        | SelectedStructuralTransport::ScalarReference { .. } => None,
    }
}

// A local-slot base always needs `FrameAddress`, and a non-zero offset from a
// register base needs `AddressOffset`; a zero-offset register base can be
// stored directly without an intermediate address instruction.
fn computed(base: SelectedAddressBase, byte_offset: u32) -> bool {
    matches!(base, SelectedAddressBase::Local(_)) || byte_offset != 0
}

pub(crate) fn store(
    emission: &mut Emission<'_>,
    bindings: &[SelectedStructuralBinding],
) -> Result<(), SelectedInstructionError> {
    let function = emission.function;
    let error = || invalid(function);
    for binding in bindings {
        let Some((base, byte_offset, byte_count, destination)) = address(binding.transport) else {
            continue;
        };
        let place = binding.semantic.argument.place;
        let pointer = if computed(base, byte_offset) {
            match base {
                SelectedAddressBase::Local(slot) => emission.emit(
                    SelectedInstructionKind::FrameAddress {
                        slot: selected_instructions::FrameStorageSlotId::Local(slot),
                        byte_offset,
                    },
                    emission.constraints.keys.frame_address.ok_or_else(error)?,
                    &[],
                    place,
                    byte_offset,
                    Some((byte_count, SelectedMemoryAccessRole::AddressLocal { slot })),
                )?,
                SelectedAddressBase::Register(register) => emission.emit(
                    SelectedInstructionKind::AddressOffset { byte_offset },
                    emission.constraints.keys.address_offset.ok_or_else(error)?,
                    &[register],
                    place,
                    byte_offset,
                    None,
                )?,
            }
        } else {
            let SelectedAddressBase::Register(register) = base else {
                return Err(error());
            };
            register
        };
        emission.store_local_word(destination, 0, pointer, binding.semantic.parameter)?;
    }
    Ok(())
}
