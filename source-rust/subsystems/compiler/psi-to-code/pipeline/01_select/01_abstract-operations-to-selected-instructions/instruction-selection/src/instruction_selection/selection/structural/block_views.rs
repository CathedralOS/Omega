// Block-entry structural parameter materialization: allocates a local slot per block parameter
// and dereferences address-joined 8-byte carrier slots to recover the referent pointer.

use super::{Builder, SelectedInstructionProvenance, SelectedMemoryAccessRole};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register;
use selected_instructions::{
    LocalStorageSlotId, SelectedLocalStorageSlot, SelectedMemoryAccessOrigin,
};

pub(crate) fn block_entry(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    block: &legalized_operations::LegalizedScalarBlock,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    for parameter in block.structural_parameters.iter() {
        if let Some(promoted) = builder
            .transport
            .vector_ssa
            .block_parameter(block.id, parameter.place)
            .copied()
        {
            for chunk_idx in 0..usize::from(promoted.chunk_count) {
                let cursor = (chunk_idx as u32) * promoted.spec.chunk_bytes;
                builder.transport.push_packed_vector(
                    parameter.place,
                    cursor,
                    promoted.spec.chunk_bytes,
                    promoted.chunks[chunk_idx].1,
                );
            }
            continue;
        }
        let joined = crate::instruction_selection::selection::address_join_input::join(
            source,
            parameter.place,
        )
        .is_some();
        let shape = if joined {
            crate::instruction_selection::selection::address_join_input::carrier_shape(
                source, parameter,
            )
        } else {
            crate::instruction_selection::selection::aggregate_result_input::block_parameter_shape(
                source, parameter,
            )
            .ok_or(SelectedInstructionError::custody())?
        };
        let slot = LocalStorageSlotId::StructuralBlockParameter {
            block: block.id,
            place: parameter.place,
        };
        builder
            .transport
            .local_slots
            .push(SelectedLocalStorageSlot {
                id: slot,
                byte_size: shape.byte_size.max(1),
                alignment: shape.alignment,
                reason: selected_instructions::StackSlotReason::StructuralBlockParameterHome(
                    parameter.place,
                ),
            });
        let pointer = transport_register(builder, parameter.place, 0)?;
        super::memory_at_origin(
            builder,
            SelectedMemoryAccessOrigin::Block(block.id),
            parameter.place,
            0,
            shape.byte_size.max(1),
            SelectedMemoryAccessRole::AddressLocal { slot },
        )?;
        builder.emit_local_frame_address(
            slot,
            pointer,
            SelectedInstructionProvenance::default(),
        )?;
        // Address-joined block parameters carry an 8-byte pointer to the joined referent in their
        // slot rather than an inline copy of the aggregate, so we load that pointer once at entry.
        let pointer = if joined && shape.byte_size == 8 {
            let referent = transport_register(builder, parameter.place, 0)?;
            super::memory_at_origin(
                builder,
                SelectedMemoryAccessOrigin::Block(block.id),
                parameter.place,
                0,
                shape.byte_size,
                SelectedMemoryAccessRole::ReadPlace,
            )?;
            builder.emit_load64(
                0,
                pointer,
                referent,
                SelectedInstructionProvenance::default(),
            )?;
            referent
        } else {
            pointer
        };
        builder.transport.pointers.push((parameter.place, pointer));
    }
    Ok(())
}
