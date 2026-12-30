// Shared zero-fill lowering for structural homes: emits straight-line 256/128-bit vector or
// scalar zero stores up to the inline budget and falls back to `ZeroBytes` loops for larger extents.

use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use super::super::{
    Builder, SelectedInstructionKind, SelectedMemoryAccessRole, memory,
    transport_register,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::call_arguments::invocation_memory_origin;
use crate::instruction_selection::selection::construction::scalar_graph::structural::runtime_address::{
    Written, footprint_at_origin,
};
use crate::instruction_selection::selection::extent_copy;
use register_model::RegisterConstraintKey;
use selected_instructions::VirtualRegisterId;
use semantic_vocabulary::{IntegerValue, PlaceId};

// Upper bounds for straight-line vector zero-init before switching to a `ZeroBytes` loop;
// 256 bytes fits in 8 AVX2 or 16 NEON/SSE stores without bloating code size.
pub(crate) const INLINE_HOME_MAX_BYTES: u32 = 256;
pub(crate) const INLINE_VECTOR_MAX_STORES: usize = 16;

pub(crate) fn vector256_zero_keys(
    builder: &Builder<'_>,
) -> Option<(RegisterConstraintKey, RegisterConstraintKey)> {
    if !builder.allow_vector128_copy
        || !extent_copy::allows_vector256_zero_fill(
            builder.environment.target().architecture,
            builder.x86_deployment_features,
        )
    {
        return None;
    }
    Some((
        builder.constraints.packed_materialize_zero_256?,
        builder.constraints.packed_store_256?,
    ))
}

pub(crate) fn vector128_zero_keys(
    builder: &Builder<'_>,
) -> Option<(RegisterConstraintKey, RegisterConstraintKey)> {
    if !builder.allow_vector128_copy
        || !extent_copy::allows_vector128_zero_fill(
            builder.environment.target().architecture,
            builder.x86_deployment_features,
        )
    {
        return None;
    }
    Some((
        builder.constraints.packed_materialize_zero?,
        builder.constraints.packed_store_128?,
    ))
}

pub(crate) fn vector_zero_max_width(builder: &Builder<'_>) -> u32 {
    if vector256_zero_keys(builder).is_some() {
        32
    } else if vector128_zero_keys(builder).is_some() {
        16
    } else {
        8
    }
}

fn vector_zero_register(
    builder: &mut Builder<'_>,
    mat_zero_key: RegisterConstraintKey,
    bits: u16,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let instruction = selected_instructions::SelectedInstructionId(
        builder
            .instructions
            .len()
            .try_into()
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    let constraint_row = builder
        .catalog
        .catalog()
        .constraint(mat_zero_key)
        .ok_or(SelectedInstructionError::MissingConstraint(mat_zero_key))?;
    let class = constraint_row
        .operands
        .first()
        .ok_or_else(SelectedInstructionError::custody)?
        .class;
    let id = VirtualRegisterId(
        builder
            .registers
            .len()
            .try_into()
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    let scalar_type = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, bits)
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    builder
        .registers
        .push(selected_instructions::VirtualRegister {
            id,
            scalar_type,
            class,
            origin: selected_instructions::VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    Ok(id)
}

pub(crate) fn emit_zero_chunks(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    place: PlaceId,
    pointer: VirtualRegisterId,
    chunks: &[(u32, u8)],
    role: SelectedMemoryAccessRole,
) -> Result<(), SelectedInstructionError> {
    if chunks.is_empty() {
        return Ok(());
    }
    let (mut needs_vec256, mut needs_vec128, mut needs_gpr) = (false, false, false);
    for &(_, width) in chunks {
        match width {
            32 => needs_vec256 = true,
            16 => needs_vec128 = true,
            _ => needs_gpr = true,
        }
    }
    let row_provenance = super::super::provenance_for(builder, row);
    let zero_vec256 = if needs_vec256 {
        let (mat_zero_key, store_256_key) =
            vector256_zero_keys(builder).ok_or_else(SelectedInstructionError::custody)?;
        let reg = vector_zero_register(builder, mat_zero_key, 256)?;
        builder.emit(
            SelectedInstructionKind::PackedMaterializeZero256,
            mat_zero_key,
            &[reg],
            row_provenance.clone(),
        )?;
        Some((reg, store_256_key))
    } else {
        None
    };
    let zero_vec128 = if needs_vec128 {
        let (mat_zero_key, store_128_key) =
            vector128_zero_keys(builder).ok_or_else(SelectedInstructionError::custody)?;
        let reg = vector_zero_register(builder, mat_zero_key, 128)?;
        builder.emit(
            SelectedInstructionKind::PackedMaterializeZero,
            mat_zero_key,
            &[reg],
            row_provenance.clone(),
        )?;
        Some((reg, store_128_key))
    } else {
        None
    };
    let zero_gpr = if needs_gpr {
        let reg = transport_register(builder, place, 0)?;
        builder.emit_materialize_i64(IntegerValue::Unsigned(0), reg, row_provenance.clone())?;
        Some(reg)
    } else {
        None
    };
    for &(offset, width) in chunks {
        let (pointer_register, displacement) =
            super::super::memory_pointer(builder, row, place, pointer, offset, u32::from(width))?;
        memory(builder, row, place, offset, u32::from(width), role)?;
        if width == 32 {
            let (reg, store_256_key) = zero_vec256.ok_or_else(SelectedInstructionError::custody)?;
            builder.emit(
                SelectedInstructionKind::PackedStore256 {
                    byte_offset: displacement,
                },
                store_256_key,
                &[pointer_register, reg],
                row_provenance.clone(),
            )?;
        } else if width == 16 {
            let (reg, store_128_key) = zero_vec128.ok_or_else(SelectedInstructionError::custody)?;
            builder.emit(
                SelectedInstructionKind::PackedStore128 {
                    byte_offset: displacement,
                },
                store_128_key,
                &[pointer_register, reg],
                row_provenance.clone(),
            )?;
        } else {
            let reg = zero_gpr.ok_or_else(SelectedInstructionError::custody)?;
            builder.emit_store(
                displacement,
                width,
                pointer_register,
                reg,
                row_provenance.clone(),
            )?;
        }
    }
    Ok(())
}

pub(crate) fn whole_home(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    place: PlaceId,
    pointer: VirtualRegisterId,
    byte_size: u32,
    role: SelectedMemoryAccessRole,
) -> Result<(), SelectedInstructionError> {
    if byte_size == 0 {
        return Ok(());
    }
    let max_width = vector_zero_max_width(builder);
    let inline_max_width = if max_width >= 16 && byte_size <= INLINE_HOME_MAX_BYTES {
        Some(max_width)
    } else if byte_size <= extent_copy::INLINE_MAX_BYTES {
        Some(8)
    } else {
        None
    };
    if let Some(chunk_max_width) = inline_max_width {
        // Max inline chunks: 255B with 16B max => 15*16 + 8 + 4 + 2 + 1 = 19 chunks.
        let mut chunks = [(0u32, 0u8); 20];
        let mut len = 0usize;
        for chunk in extent_copy::chunks_with_max(byte_size, chunk_max_width) {
            chunks[len] = chunk;
            len += 1;
        }
        return emit_zero_chunks(builder, row, place, pointer, &chunks[..len], role);
    }
    let row_provenance = super::super::provenance_for(builder, row);
    let count = transport_register(builder, place, 0)?;
    builder.emit_materialize_i64(
        IntegerValue::Unsigned(u128::from(byte_size)),
        count,
        row_provenance.clone(),
    )?;
    let cursor = super::super::byte_field_store::scratch(builder, 2)?;
    memory(builder, row, place, 0, byte_size, role)?;
    builder.emit(
        SelectedInstructionKind::ZeroBytes,
        builder
            .constraints
            .zero_bytes
            .ok_or(SelectedInstructionError::custody())?,
        &[pointer, count, cursor],
        row_provenance,
    )
}

/// Zeroes a projected `CopyEnd` destination directly in place, recording the exact
/// `Written::Structural` memory-access provenance (including any runtime indices)
/// without staging through a temporary stack home.
pub(crate) fn zero_copy_end(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    destination: super::super::byte_copy::CopyEnd<'_>,
    byte_size: u32,
) -> Result<(), SelectedInstructionError> {
    if byte_size == 0 {
        return Ok(());
    }
    let origin = invocation_memory_origin(row);
    let row_provenance = super::super::provenance_for(builder, row);
    let max_width = vector_zero_max_width(builder);
    let inline_max_width = if max_width >= 16 && byte_size <= INLINE_HOME_MAX_BYTES {
        Some(max_width)
    } else if byte_size <= extent_copy::INLINE_MAX_BYTES {
        Some(8)
    } else {
        None
    };
    if let Some(chunk_max_width) = inline_max_width {
        let mut chunks = [(0u32, 0u8); 20];
        let mut chunk_count = 0usize;
        for chunk in extent_copy::chunks_with_max(byte_size, chunk_max_width) {
            chunks[chunk_count] = chunk;
            chunk_count += 1;
        }
        let chunks = &chunks[..chunk_count];
        let (mut needs_vec256, mut needs_vec128, mut needs_gpr) = (false, false, false);
        for &(_, width) in chunks {
            match width {
                32 => needs_vec256 = true,
                16 => needs_vec128 = true,
                _ => needs_gpr = true,
            }
        }
        let zero_vec256 = if needs_vec256 {
            let (mat_zero_key, store_256_key) =
                vector256_zero_keys(builder).ok_or_else(SelectedInstructionError::custody)?;
            let reg = vector_zero_register(builder, mat_zero_key, 256)?;
            builder.emit(
                SelectedInstructionKind::PackedMaterializeZero256,
                mat_zero_key,
                &[reg],
                row_provenance.clone(),
            )?;
            Some((reg, store_256_key))
        } else {
            None
        };
        let zero_vec128 = if needs_vec128 {
            let (mat_zero_key, store_128_key) =
                vector128_zero_keys(builder).ok_or_else(SelectedInstructionError::custody)?;
            let reg = vector_zero_register(builder, mat_zero_key, 128)?;
            builder.emit(
                SelectedInstructionKind::PackedMaterializeZero,
                mat_zero_key,
                &[reg],
                row_provenance.clone(),
            )?;
            Some((reg, store_128_key))
        } else {
            None
        };
        let zero_gpr = if needs_gpr {
            let reg = transport_register(builder, destination.place, 0)?;
            builder.emit_materialize_i64(IntegerValue::Unsigned(0), reg, row_provenance.clone())?;
            Some(reg)
        } else {
            None
        };
        for &(cursor, width) in chunks {
            let offset = destination
                .byte_offset
                .checked_add(cursor)
                .ok_or_else(SelectedInstructionError::custody)?;
            let (pointer_register, displacement) = super::super::memory_pointer(
                builder,
                row,
                destination.place,
                destination.pointer,
                offset,
                u32::from(width),
            )?;
            footprint_at_origin(
                builder,
                origin,
                destination.place,
                offset,
                u32::from(width),
                destination.elements,
                Written::Structural,
            )?;
            if width == 32 {
                let (reg, store_256_key) =
                    zero_vec256.ok_or_else(SelectedInstructionError::custody)?;
                builder.emit(
                    SelectedInstructionKind::PackedStore256 {
                        byte_offset: displacement,
                    },
                    store_256_key,
                    &[pointer_register, reg],
                    row_provenance.clone(),
                )?;
            } else if width == 16 {
                let (reg, store_128_key) =
                    zero_vec128.ok_or_else(SelectedInstructionError::custody)?;
                builder.emit(
                    SelectedInstructionKind::PackedStore128 {
                        byte_offset: displacement,
                    },
                    store_128_key,
                    &[pointer_register, reg],
                    row_provenance.clone(),
                )?;
            } else {
                let reg = zero_gpr.ok_or_else(SelectedInstructionError::custody)?;
                builder.emit_store(
                    displacement,
                    width,
                    pointer_register,
                    reg,
                    row_provenance.clone(),
                )?;
            }
        }
        return Ok(());
    }
    let destination_pointer = if destination.byte_offset == 0 {
        destination.pointer
    } else {
        let displaced = transport_register(builder, destination.place, destination.byte_offset)?;
        builder.emit_address_offset(
            destination.byte_offset,
            destination.pointer,
            displaced,
            row_provenance.clone(),
        )?;
        displaced
    };
    let count = transport_register(builder, destination.place, 0)?;
    builder.emit_materialize_i64(
        IntegerValue::Unsigned(u128::from(byte_size)),
        count,
        row_provenance.clone(),
    )?;
    let cursor = super::super::byte_field_store::scratch(builder, 2)?;
    footprint_at_origin(
        builder,
        origin,
        destination.place,
        destination.byte_offset,
        byte_size,
        destination.elements,
        Written::Structural,
    )?;
    builder.emit(
        SelectedInstructionKind::ZeroBytes,
        builder
            .constraints
            .zero_bytes
            .ok_or(SelectedInstructionError::custody())?,
        &[destination_pointer, count, cursor],
        row_provenance,
    )
}
