// Lowers non-canonical and odd-width (3/5/6/7-byte) scalar storage reads and writes via
// `LoadEncodedScalar` and `StoreEncodedScalar` using a materialized `ScalarStorageCodec`.

use super::super::{
    Builder, LegalizedScalarInstruction, SelectedInstructionKind, VirtualRegisterId, invalid,
    provenance, transport_register,
};
use crate::instruction_selection::SelectedInstructionError;
use semantic_vocabulary::PlaceId;

pub(crate) fn backing_address(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    place: PlaceId,
    pointer: VirtualRegisterId,
    byte_offset: u32,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if byte_offset == 0 {
        return Ok(pointer);
    }
    let address = transport_register(builder, place, byte_offset)?;
    super::super::transport_at_byte_offset(builder, pointer, address, byte_offset, provenance(row))
}

pub(crate) fn constant_codec(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    place: PlaceId,
    codec: runtime_abi::ScalarStorageCodec,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let output = transport_register(builder, place, 8)?;
    builder.emit_materialize_i64(
        semantic_vocabulary::IntegerValue::Unsigned(u128::from(codec.encode().ok_or(invalid())?)),
        output,
        provenance(row),
    )?;
    Ok(output)
}

pub(crate) fn read(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    place: PlaceId,
    address: VirtualRegisterId,
    codec: VirtualRegisterId,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let definition = row.result.ok_or(invalid())?;
    if !matches!(
        definition.scalar_type,
        semantic_vocabulary::ClosedScalarType::Callable(_)
            | semantic_vocabulary::ClosedScalarType::Integer(_)
            | semantic_vocabulary::ClosedScalarType::BooleanBits(_)
            | semantic_vocabulary::ClosedScalarType::IeeeFloat(_)
    ) {
        return Err(invalid());
    }
    let output = builder.register(
        definition.value,
        definition.definition_site,
        definition.scalar_type,
    )?;
    let cursor = transport_register(builder, place, 0)?;
    let count = transport_register(builder, place, 8)?;
    let byte = transport_register(builder, place, 0)?;
    builder.emit(
        SelectedInstructionKind::LoadEncodedScalar,
        builder
            .constraints
            .keys
            .load_encoded_scalar
            .ok_or(invalid())?,
        &[address, codec, cursor, count, byte, output],
        provenance(row),
    )?;
    super::super::primitive_locals::normalize_storage_load(builder, definition, output)
}

pub(crate) fn write(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    place: PlaceId,
    address: VirtualRegisterId,
    codec: VirtualRegisterId,
    value: operation_operands::values::AbstractResult,
) -> Result<(), SelectedInstructionError> {
    let (_, value_register, _, scalar) = builder
        .resolve_or_materialize_gpr(value.value)?
        .ok_or(invalid())?;
    if scalar.as_checking() != value.scalar_type
        || !matches!(
            scalar,
            semantic_vocabulary::ClosedScalarType::Callable(_)
                | semantic_vocabulary::ClosedScalarType::Integer(_)
                | semantic_vocabulary::ClosedScalarType::BooleanBits(_)
                | semantic_vocabulary::ClosedScalarType::IeeeFloat(_)
        )
    {
        return Err(invalid());
    }
    let mut operation_provenance = provenance(row);
    if !operation_provenance.values.contains(&value.value) {
        operation_provenance.values.push(value.value);
    }
    let cursor = transport_register(builder, place, 0)?;
    let count = transport_register(builder, place, 8)?;
    let payload = transport_register(builder, place, 0)?;
    builder.emit(
        SelectedInstructionKind::StoreEncodedScalar,
        builder
            .constraints
            .keys
            .store_encoded_scalar
            .ok_or(invalid())?,
        &[address, codec, value_register, cursor, count, payload],
        operation_provenance,
    )?;
    Ok(())
}
