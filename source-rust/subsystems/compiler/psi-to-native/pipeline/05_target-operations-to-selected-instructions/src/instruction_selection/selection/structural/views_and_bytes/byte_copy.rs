use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::runtime_address::{
    Written, footprint_at_origin,
};
use crate::instruction_selection::selection::construction::scalar_graph::structural::{
    Builder, SelectedInstructionKind, SelectedInstructionProvenance, transport_register,
};
use crate::instruction_selection::selection::extent_copy;
use crate::instruction_selection::selection::scalar_call_abi::load_transfer;
use selected_instructions::{SelectedMemoryAccessOrigin, VirtualRegisterId};
use semantic_vocabulary::{IntegerValue, PlaceId};

pub(crate) struct CopyEnd<'a> {
    pub(crate) place: PlaceId,
    pub(crate) pointer: VirtualRegisterId,
    pub(crate) byte_offset: u32,
    pub(crate) elements: &'a [legalized_operations::LegalizedRuntimeIndexOperand],
}

pub(crate) fn copy(
    builder: &mut Builder<'_>,
    origin: SelectedMemoryAccessOrigin,
    provenance: SelectedInstructionProvenance,
    from: CopyEnd<'_>,
    to: CopyEnd<'_>,
    byte_size: u32,
) -> Result<(), SelectedInstructionError> {
    copy_chunks(
        builder,
        origin,
        provenance,
        from,
        to,
        byte_size,
        extent_copy::chunks(byte_size),
    )
}

pub(crate) fn copy_to_fresh_home(
    builder: &mut Builder<'_>,
    origin: SelectedMemoryAccessOrigin,
    provenance: SelectedInstructionProvenance,
    from: CopyEnd<'_>,
    to: CopyEnd<'_>,
    byte_size: u32,
) -> Result<(), SelectedInstructionError> {
    // A fresh result slot cannot overlap the source, so one load can snapshot 16 bytes.
    copy_chunks(
        builder,
        origin,
        provenance,
        from,
        to,
        byte_size,
        extent_copy::packed_chunks(byte_size),
    )
}

fn copy_chunks(
    builder: &mut Builder<'_>,
    origin: SelectedMemoryAccessOrigin,
    provenance: SelectedInstructionProvenance,
    from: CopyEnd<'_>,
    to: CopyEnd<'_>,
    byte_size: u32,
    chunks: impl Iterator<Item = (u32, u8)>,
) -> Result<(), SelectedInstructionError> {
    if byte_size > extent_copy::INLINE_MAX_BYTES {
        let source = address(builder, &from, provenance.clone())?;
        let destination = address(builder, &to, provenance.clone())?;
        let count = transport_register(builder, to.place, 0)?;
        builder.emit_materialize_i64(
            IntegerValue::Unsigned(u128::from(byte_size)),
            count,
            provenance.clone(),
        )?;
        let key = builder.constraints.keys.copy_bytes.ok_or_else(|| {
            SelectedInstructionError::custody_because(
                "exact extent copy has no admitted byte-copy form",
            )
        })?;
        let instruction = selected_instructions::SelectedInstructionId(
            builder
                .instructions
                .len()
                .try_into()
                .map_err(|_| SelectedInstructionError::custody())?,
        );
        let operands = extent_copy::bulk_operands(
            instruction,
            [source, destination, count],
            key,
            builder.catalog,
            &mut builder.registers,
        )?;
        access(builder, origin, &from, 0, byte_size, Written::None)?;
        access(builder, origin, &to, 0, byte_size, Written::Structural)?;
        return builder.emit(
            SelectedInstructionKind::CopyBytes,
            key,
            &operands,
            provenance,
        );
    }
    for (cursor, width) in chunks {
        let offset = from
            .byte_offset
            .checked_add(cursor)
            .ok_or_else(SelectedInstructionError::custody)?;
        let (input, displacement) =
            crate::instruction_selection::selection::construction::scalar_graph::structural::displaced_memory_pointer(
                builder,
                from.place,
                from.pointer,
                offset,
                u32::from(width),
                provenance.clone(),
            )?;
        let (kind, key, value) = if width == 16 {
            let key = builder
                .constraints
                .keys
                .packed_load_128
                .ok_or_else(SelectedInstructionError::custody)?;
            (
                SelectedInstructionKind::PackedLoad128 {
                    byte_offset: displacement,
                },
                key,
                extent_copy::vector_result(builder, key, 1)?,
            )
        } else {
            let (kind, key) =
                load_transfer(&builder.constraints.keys, u32::from(width), displacement)
                    .ok_or_else(SelectedInstructionError::custody)?;
            (
                kind,
                key.ok_or_else(SelectedInstructionError::custody)?,
                transport_register(builder, from.place, offset)?,
            )
        };
        access(
            builder,
            origin,
            &from,
            cursor,
            u32::from(width),
            Written::None,
        )?;
        builder.emit(kind, key, &[input, value], provenance.clone())?;
        let offset = to
            .byte_offset
            .checked_add(cursor)
            .ok_or_else(SelectedInstructionError::custody)?;
        let (output, displacement) =
            crate::instruction_selection::selection::construction::scalar_graph::structural::displaced_memory_pointer(
                builder,
                to.place,
                to.pointer,
                offset,
                u32::from(width),
                provenance.clone(),
            )?;
        access(
            builder,
            origin,
            &to,
            cursor,
            u32::from(width),
            Written::Structural,
        )?;
        if width == 16 {
            builder.emit(
                SelectedInstructionKind::PackedStore128 {
                    byte_offset: displacement,
                },
                builder
                    .constraints
                    .keys
                    .packed_store_128
                    .ok_or_else(SelectedInstructionError::custody)?,
                &[output, value],
                provenance.clone(),
            )?;
        } else {
            builder.emit_store(displacement, width, output, value, provenance.clone())?;
        }
    }
    Ok(())
}

fn address(
    builder: &mut Builder<'_>,
    end: &CopyEnd<'_>,
    provenance: SelectedInstructionProvenance,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if end.byte_offset == 0 {
        return Ok(end.pointer);
    }
    let address = transport_register(builder, end.place, end.byte_offset)?;
    builder.emit_address_offset(end.byte_offset, end.pointer, address, provenance)?;
    Ok(address)
}

fn access(
    builder: &mut Builder<'_>,
    origin: SelectedMemoryAccessOrigin,
    end: &CopyEnd<'_>,
    cursor: u32,
    byte_size: u32,
    written: Written,
) -> Result<(), SelectedInstructionError> {
    let offset = end
        .byte_offset
        .checked_add(cursor)
        .ok_or_else(SelectedInstructionError::custody)?;
    footprint_at_origin(
        builder,
        origin,
        end.place,
        offset,
        byte_size,
        end.elements,
        written,
    )
}
