// Materializes a 16-byte `(image_address, byte_length)` borrowed byte-view descriptor for a static byte-sequence literal.

use super::super::local_storage::{address, store};
use super::super::{
    Builder, LegalizedScalarInstruction, LegalizedScalarInstructionKind, SelectedInstructionKind,
    VirtualRegisterId,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::provenance;
use crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register;
use semantic_vocabulary::{IntegerValue, StructuralPlaceKind};

pub(crate) fn establish(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
) -> Result<(), SelectedInstructionError> {
    let LegalizedScalarInstructionKind::EstablishByteSequenceLiteral {
        destination,
        structural_type,
        bytes,
    } = &row.kind
    else {
        return Err(invalid());
    };
    if row.result.is_some()
        || !matches!(destination.kind, StructuralPlaceKind::ByteSequenceLiteral { structural_type: identity, .. } if identity == structural_type.id)
        || !structural_type.shape.is_borrowed_byte_view()
        || builder
            .transport
            .pointers
            .iter()
            .any(|(place, _)| *place == destination.id)
    {
        return Err(invalid());
    }
    let length = u64::try_from(bytes.len()).map_err(|_| invalid())?;
    // Populate a 16-byte local descriptor `[rodata_ptr, byte_len]` so callers can
    // read or pass the literal through the same borrowed byte-view ABI as any slice.
    let slot = builder
        .transport
        .push_structural_local_slot(row.operation, destination.id, 16, 8);
    let backing = transport_register(builder, destination.id, 16)?;
    builder.emit(
        SelectedInstructionKind::ImageAddress {
            reference: selected_instructions::SelectedImageAddressReference::ByteLiteral {
                operation: row.operation,
                place: destination.id,
            },
        },
        builder
            .constraints
            .keys
            .byte_literal_image_address
            .ok_or_else(|| invalid())?,
        &[backing],
        provenance(row),
    )?;
    store(builder, row, slot, 0, backing)?;
    let length = constant(builder, row, destination.id, 8, length)?;
    store(builder, row, slot, 8, length)?;
    let descriptor = address(builder, row, slot, 0, 16, true)?;
    builder
        .transport
        .pointers
        .push((destination.id, descriptor));
    Ok(())
}

fn constant(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    place: semantic_vocabulary::PlaceId,
    offset: u32,
    value: u64,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let register = transport_register(builder, place, offset)?;
    builder.emit_materialize_i64(
        IntegerValue::Unsigned(u128::from(value)),
        register,
        provenance(row),
    )?;
    Ok(register)
}
