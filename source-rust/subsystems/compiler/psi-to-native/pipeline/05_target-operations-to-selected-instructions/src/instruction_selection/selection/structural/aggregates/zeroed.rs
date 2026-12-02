use super::super::{
    Builder, LegalizedScalarInstruction, SelectedInstructionKind, SelectedMemoryAccessRole, memory,
    transport_register,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::local_storage;
use crate::instruction_selection::selection::construction::scalar_graph::structural::provenance;
use selected_instructions::VirtualRegisterId;
use semantic_vocabulary::{IntegerValue, PlaceId};

pub(crate) fn establish(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (established, shape) =
        crate::instruction_selection::selection::zeroed_structural_input::home(source, row)
            .ok_or(SelectedInstructionError::custody())?;
    let leaf_stores = (shape.byte_size <= super::super::zero_fill::INLINE_HOME_MAX_BYTES)
        .then(|| {
            crate::instruction_selection::selection::zeroed_structural_input::storage(
                source,
                established,
            )
        })
        .flatten();
    let slot = builder.transport.push_structural_local_slot(
        row.operation,
        established.place,
        shape.byte_size.max(1),
        shape.alignment,
    );
    let pointer = local_storage::address(builder, row, slot, 0, shape.byte_size.max(1), true)?;
    if shape.byte_size != 0 {
        match leaf_stores {
            Some(stores) => store_each_leaf(builder, row, established.place, pointer, &stores)?,
            None => super::super::zero_fill::whole_home(
                builder,
                row,
                established.place,
                pointer,
                shape.byte_size,
                SelectedMemoryAccessRole::WritePlace,
            )?,
        }
    }
    builder
        .transport
        .pointers
        .push((established.place, pointer));
    Ok(())
}

fn store_each_leaf(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    place: PlaceId,
    pointer: VirtualRegisterId,
    stores: &[(u32, u8)],
) -> Result<(), SelectedInstructionError> {
    let mut scalar_zero = None;
    let mut vector_zero = None;
    for &(offset, width) in stores {
        let (pointer, displacement) =
            super::super::memory_pointer(builder, row, place, pointer, offset, u32::from(width))?;
        let (value, kind, key) = if width == 16 {
            let key = builder
                .constraints
                .keys
                .packed_materialize_zero
                .ok_or_else(SelectedInstructionError::custody)?;
            let value = match vector_zero {
                Some(value) => value,
                None => {
                    let value =
                        crate::instruction_selection::selection::extent_copy::vector_result(
                            builder, key, 0,
                        )?;
                    builder.emit(
                        SelectedInstructionKind::PackedMaterializeZero,
                        key,
                        &[value],
                        provenance(row),
                    )?;
                    vector_zero = Some(value);
                    value
                }
            };
            (
                value,
                SelectedInstructionKind::PackedStore128 {
                    byte_offset: displacement,
                },
                builder.constraints.keys.packed_store_128,
            )
        } else {
            let value = match scalar_zero {
                Some(value) => value,
                None => {
                    let value = transport_register(builder, place, 0)?;
                    builder.emit_materialize_i64(
                        IntegerValue::Unsigned(0),
                        value,
                        provenance(row),
                    )?;
                    scalar_zero = Some(value);
                    value
                }
            };
            (
                value,
                SelectedInstructionKind::Store {
                    byte_offset: displacement,
                    byte_size: width,
                },
                builder.constraints.keys.store,
            )
        };
        memory(
            builder,
            row,
            place,
            offset,
            u32::from(width),
            SelectedMemoryAccessRole::WritePlace,
        )?;
        builder.emit(
            kind,
            key.ok_or_else(SelectedInstructionError::custody)?,
            &[pointer, value],
            provenance(row),
        )?;
    }
    Ok(())
}
