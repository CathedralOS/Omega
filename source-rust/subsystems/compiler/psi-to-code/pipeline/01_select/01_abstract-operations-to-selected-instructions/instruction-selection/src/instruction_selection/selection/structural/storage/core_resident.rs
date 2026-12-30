// Lowers `CoreResidentStore`, `CoreResidentLoad`, and `CoreResidentProject`
// into direct memory loads/stores, byte copies, and reference/handle
// descriptors (`core/memory/resident.omg`).

use super::super::byte_copy::{self, CopyEnd};
use super::super::{
    Builder, LegalizedScalarInstructionKind, SelectedMemoryAccessRole, VirtualRegisterId, invalid,
    invocation_memory_origin, memory, place_pointer, provenance, reference, transport_register,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use semantic_vocabulary::{IntegerValue, PlaceId};
use target_vocabulary::{CoreResidentAddressSource, CoreResidentValueSource};

fn load_u64(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    place: PlaceId,
    base_pointer: VirtualRegisterId,
    offset: u32,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let register = transport_register(builder, place, offset)?;
    memory(
        builder,
        row,
        place,
        offset,
        8,
        SelectedMemoryAccessRole::ReadPlace,
    )?;
    builder.emit_load64(offset, base_pointer, register, provenance(row))?;
    Ok(register)
}

fn follow_pointer_offsets(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    place: PlaceId,
    pointer_offsets: &[u32],
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let mut pointer_register = place_pointer(builder, row, place, 0)?;
    for &offset in pointer_offsets {
        pointer_register = load_u64(builder, row, place, pointer_register, offset)?;
    }
    Ok(pointer_register)
}

pub(crate) fn emit(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
) -> Result<(), SelectedInstructionError> {
    if row.result.is_some() {
        return Err(invalid());
    }
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match row.payload() {
        LegalizedScalarInstructionKind::CoreResidentStore {
            result,
            address,
            value,
            result_byte_size,
            result_alignment,
        } => {
            let (_, addr_reg, _, _) = builder.resolve(*address).ok_or_else(invalid)?;
            match value {
                CoreResidentValueSource::Scalar {
                    value: scalar_val,
                    scalar_type,
                    byte_size,
                } => {
                    if let Some((src_slot, integer)) = builder.resolve_wide(*scalar_val) {
                        if semantic_vocabulary::ClosedScalarType::Integer(integer).as_checking()
                            != *scalar_type
                        {
                            return Err(invalid());
                        }
                        crate::instruction_selection::selection::construction::scalar_graph::wide_integer::storage::store_wide_to_memory(
                            builder,
                            row,
                            src_slot,
                            integer,
                            addr_reg,
                            0,
                        )?;
                    } else {
                        let (_, val_reg, _, scalar) = builder
                            .resolve_or_materialize_gpr(*scalar_val)?
                            .ok_or_else(invalid)?;
                        if scalar.as_checking() != *scalar_type {
                            return Err(invalid());
                        }
                        let width = u8::try_from(*byte_size).map_err(|_| invalid())?;
                        memory(
                            builder,
                            row,
                            result.place,
                            0,
                            *byte_size,
                            SelectedMemoryAccessRole::WritePlace,
                        )?;
                        builder.emit_store(0, width, addr_reg, val_reg, provenance(row))?;
                    }
                }
                CoreResidentValueSource::Structural {
                    source,
                    pointer_offsets,
                    byte_offset,
                    byte_size,
                } => {
                    if *byte_size > 0 {
                        let source_pointer =
                            follow_pointer_offsets(builder, row, source.place, pointer_offsets)?;
                        byte_copy::copy(
                            builder,
                            invocation_memory_origin(row),
                            provenance(row),
                            CopyEnd {
                                place: source.place,
                                pointer: source_pointer,
                                byte_offset: *byte_offset,
                                elements: &[],
                            },
                            CopyEnd {
                                place: result.place,
                                pointer: addr_reg,
                                byte_offset: 0,
                                elements: &[],
                            },
                            *byte_size,
                        )?;
                    }
                }
                CoreResidentValueSource::ZeroBytes { byte_length } => {
                    let (_, byte_len_reg, _, _) =
                        builder.resolve(*byte_length).ok_or_else(invalid)?;
                    let cursor = transport_register(builder, result.place, 0)?;
                    builder.emit(
                        selected_instructions::SelectedInstructionKind::ZeroBytes,
                        builder.constraints.zero_bytes.ok_or_else(invalid)?,
                        &[addr_reg, byte_len_reg, cursor],
                        provenance(row),
                    )?;
                }
                CoreResidentValueSource::CopyBytes {
                    source_address,
                    byte_length,
                } => {
                    let (_, src_reg, _, _) =
                        builder.resolve(*source_address).ok_or_else(invalid)?;
                    let (_, byte_len_reg, _, _) =
                        builder.resolve(*byte_length).ok_or_else(invalid)?;
                    let cursor = transport_register(builder, result.place, 0)?;
                    let byte = transport_register(builder, result.place, 0)?;
                    builder.emit(
                        selected_instructions::SelectedInstructionKind::CopyBytes,
                        builder.constraints.copy_bytes.ok_or_else(invalid)?,
                        &[src_reg, addr_reg, byte_len_reg, cursor, byte],
                        provenance(row),
                    )?;
                }
            }
            let slot_size = (*result_byte_size).max(1);
            let slot_align = u16::try_from((*result_alignment).max(1)).map_err(|_| invalid())?;
            let slot = builder.transport.push_structural_local_slot(
                row.operation,
                result.place,
                slot_size,
                slot_align,
            );
            let home =
                super::super::local_storage::address(builder, row, slot, 0, slot_size, true)?;
            builder.transport.pointers.push((result.place, home));
            Ok(())
        }
        LegalizedScalarInstructionKind::CoreResidentLoad {
            result,
            address,
            value_offset,
            value_byte_size,
            result_byte_size,
            result_alignment,
        } => {
            let (_, addr_reg, _, _) = builder.resolve(*address).ok_or_else(invalid)?;
            let slot_size = (*result_byte_size).max(1);
            let slot_align = u16::try_from((*result_alignment).max(1)).map_err(|_| invalid())?;
            let slot = builder.transport.push_structural_local_slot(
                row.operation,
                result.place,
                slot_size,
                slot_align,
            );
            let home =
                super::super::local_storage::address(builder, row, slot, 0, slot_size, true)?;
            if *value_byte_size > 0 {
                byte_copy::copy(
                    builder,
                    invocation_memory_origin(row),
                    provenance(row),
                    CopyEnd {
                        place: result.place,
                        pointer: addr_reg,
                        byte_offset: 0,
                        elements: &[],
                    },
                    CopyEnd {
                        place: result.place,
                        pointer: home,
                        byte_offset: *value_offset,
                        elements: &[],
                    },
                    *value_byte_size,
                )?;
            }
            builder.transport.pointers.push((result.place, home));
            Ok(())
        }
        LegalizedScalarInstructionKind::CoreResidentProject {
            result,
            address_source,
            scalar_codec,
        } => {
            let (projected_address, slice_count) = match address_source {
                CoreResidentAddressSource::ScalarAddress(address) => {
                    let (_, addr_reg, _, _) = builder.resolve(*address).ok_or_else(invalid)?;
                    (addr_reg, None)
                }
                CoreResidentAddressSource::Slice { base, count } => {
                    let (_, base_reg, _, _) = builder.resolve(*base).ok_or_else(invalid)?;
                    let (_, count_reg, _, _) = builder.resolve(*count).ok_or_else(invalid)?;
                    (base_reg, Some(count_reg))
                }
                CoreResidentAddressSource::PinnedField {
                    source,
                    pointer_offsets,
                    addr_offset,
                    field_byte_offset,
                } => {
                    let pinned_pointer =
                        follow_pointer_offsets(builder, row, source.place, pointer_offsets)?;
                    let base_address =
                        load_u64(builder, row, source.place, pinned_pointer, *addr_offset)?;
                    let projected = if *field_byte_offset != 0 {
                        let out = transport_register(builder, result.place, *field_byte_offset)?;
                        builder.emit_address_offset(
                            *field_byte_offset,
                            base_address,
                            out,
                            provenance(row),
                        )?;
                        out
                    } else {
                        base_address
                    };
                    (projected, None)
                }
                CoreResidentAddressSource::PlaceAddress {
                    source,
                    pointer_offsets,
                    byte_offset,
                } => {
                    let base_pointer =
                        follow_pointer_offsets(builder, row, source.place, pointer_offsets)?;
                    let projected = if *byte_offset != 0 {
                        let out = transport_register(builder, result.place, *byte_offset)?;
                        builder.emit_address_offset(
                            *byte_offset,
                            base_pointer,
                            out,
                            provenance(row),
                        )?;
                        out
                    } else {
                        base_pointer
                    };
                    (projected, None)
                }
            };
            let second_word = match (slice_count, scalar_codec) {
                (Some(count_reg), None) => Some(count_reg),
                (None, Some(bits)) => {
                    let codec_reg = transport_register(builder, result.place, 8)?;
                    builder.emit_materialize_i64(
                        IntegerValue::Unsigned(u128::from(*bits)),
                        codec_reg,
                        provenance(row),
                    )?;
                    Some(codec_reg)
                }
                (None, None) => None,
                (Some(_), Some(_)) => return Err(invalid()),
            };
            reference::write_descriptor(builder, row, result, projected_address, second_word)
        }
        _ => Err(invalid()),
    }
}
