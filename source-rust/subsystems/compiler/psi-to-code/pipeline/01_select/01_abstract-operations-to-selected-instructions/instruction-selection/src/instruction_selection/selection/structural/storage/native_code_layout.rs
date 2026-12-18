// Materializes a 24-byte NativeCodeLayout descriptor from its read-only image address into a local storage slot.

use super::super::local_storage::{address, store};
use super::super::{
    Builder, LegalizedScalarInstruction, LegalizedScalarInstructionKind, SelectedInstructionKind,
};
use super::super::{invalid, provenance, transport_register};
use crate::instruction_selection::SelectedInstructionError;

pub(crate) fn establish(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
) -> Result<(), SelectedInstructionError> {
    let LegalizedScalarInstructionKind::EstablishNativeCodeLayout {
        result, machine, ..
    } = &row.kind
    else {
        return Err(invalid());
    };
    if !crate::instruction_selection::selection::native_code_layout_input::valid(source, row)
        || row.result.is_some()
    {
        return Err(invalid());
    }
    let slot = builder
        .transport
        .push_structural_local_slot(row.operation, result.place, 24, 8);
    let image = transport_register(builder, result.place, 24)?;
    builder.emit(
        SelectedInstructionKind::ImageAddress {
            reference: selected_instructions::SelectedImageAddressReference::NativeCodeLayout {
                machine: *machine,
            },
        },
        builder
            .constraints
            .keys
            .byte_literal_image_address
            .ok_or_else(invalid)?,
        &[image],
        provenance(row),
    )?;
    // Copy the 3-word (24-byte) descriptor out of the read-only image into a local
    // slot so downstream field reads address it uniformly as a local place.
    let load64 = builder.constraints.keys.load64.ok_or_else(invalid)?;
    for offset in [0, 8, 16] {
        let word = transport_register(builder, result.place, offset)?;
        builder.emit(
            SelectedInstructionKind::Load64 {
                byte_offset: offset,
            },
            load64,
            &[image, word],
            provenance(row),
        )?;
        store(builder, row, slot, offset, word)?;
    }
    let descriptor = address(builder, row, slot, 0, 24, true)?;
    builder.transport.pointers.push((result.place, descriptor));
    Ok(())
}
