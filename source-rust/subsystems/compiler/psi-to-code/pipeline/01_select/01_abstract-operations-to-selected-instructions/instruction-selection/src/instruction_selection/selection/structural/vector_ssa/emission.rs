// Direct packed vector register emission helpers for loads, stores, splats, zeroes, and GPR pairs.

use super::super::runtime_address::{Written, footprint_at_origin};
use super::super::views_and_bytes::byte_copy::CopyEnd;
use super::super::{
    Builder, IntegerSign, IntegerType, LegalizedScalarInstructionKind, PlaceId, ScalarType,
    SelectedInstructionKind, SelectedInstructionProvenance, SelectedMemoryAccessRole, ValueId,
    VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin, admits_memory_displacement,
    displaced_memory_pointer, invalid, provenance,
};
use super::{MAX_VECTOR_CHUNKS, PackedVectorChunk, VectorSsaSpec};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use register_model::RegisterConstraintKey;
use selected_instructions::{MachineSemanticKind, SelectedMemoryAccessOrigin};
use target::Architecture;

pub(crate) fn vector_scalar_type(chunk_bytes: u32) -> Result<ScalarType, SelectedInstructionError> {
    let bits = u16::try_from(chunk_bytes.saturating_mul(8))
        .map_err(|_| SelectedInstructionError::custody())?;
    let integer_type = IntegerType::new(IntegerSign::Unsigned, bits)
        .map_err(|_| SelectedInstructionError::custody())?;
    Ok(ScalarType::Integer(integer_type))
}

pub(crate) fn alloc_vector_register(
    builder: &mut Builder<'_>,
    key: RegisterConstraintKey,
    operand_index: usize,
    width_bits: u16,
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
        .constraint(key)
        .ok_or(SelectedInstructionError::MissingConstraint(key))?;
    let class = constraint_row
        .operands
        .get(operand_index)
        .ok_or_else(SelectedInstructionError::custody)?
        .class;
    let id = VirtualRegisterId(
        builder
            .registers
            .len()
            .try_into()
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    let scalar_type = ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, width_bits)
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    let operand = u16::try_from(operand_index).map_err(|_| SelectedInstructionError::custody())?;
    builder.registers.push(VirtualRegister {
        id,
        scalar_type,
        class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    Ok(id)
}

pub(crate) fn emit_load_into_packed_vectors(
    builder: &mut Builder<'_>,
    origin: SelectedMemoryAccessOrigin,
    prov: SelectedInstructionProvenance,
    from: CopyEnd<'_>,
    dest_place: PlaceId,
    spec: VectorSsaSpec,
) -> Result<(), SelectedInstructionError> {
    let (load_key, width_bits) = match spec.chunk_bytes {
        16 => (
            builder.constraints.packed_load_128.ok_or_else(invalid)?,
            128u16,
        ),
        32 => (
            builder.constraints.packed_load_256.ok_or_else(invalid)?,
            256u16,
        ),
        64 => (
            builder.constraints.packed_load_512.ok_or_else(invalid)?,
            512u16,
        ),
        _ => return Err(invalid()),
    };
    for chunk_index in 0..spec.chunk_count() {
        let cursor = (chunk_index as u32) * spec.chunk_bytes;
        let offset = from
            .byte_offset
            .checked_add(cursor)
            .ok_or_else(SelectedInstructionError::custody)?;
        let (input, displacement) = if admits_memory_displacement(builder, offset, spec.chunk_bytes)
        {
            (from.pointer, offset)
        } else {
            displaced_memory_pointer(
                builder,
                from.place,
                from.pointer,
                offset,
                spec.chunk_bytes,
                prov.clone(),
            )?
        };
        let value = alloc_vector_register(builder, load_key, 1, width_bits)?;
        record_copy_end_memory(builder, origin, &from, cursor, spec.chunk_bytes, false)?;
        let load_kind = match spec.chunk_bytes {
            16 => SelectedInstructionKind::PackedLoad128 {
                byte_offset: displacement,
            },
            32 => SelectedInstructionKind::PackedLoad256 {
                byte_offset: displacement,
            },
            64 => SelectedInstructionKind::PackedLoad512 {
                byte_offset: displacement,
            },
            _ => return Err(invalid()),
        };
        builder.emit(load_kind, load_key, &[input, value], prov.clone())?;
        builder
            .transport
            .push_packed_vector(dest_place, cursor, spec.chunk_bytes, value);
    }
    Ok(())
}

pub(crate) fn emit_store_from_packed_vectors(
    builder: &mut Builder<'_>,
    origin: SelectedMemoryAccessOrigin,
    prov: SelectedInstructionProvenance,
    source_place: PlaceId,
    to: &CopyEnd<'_>,
    byte_size: u32,
) -> Result<bool, SelectedInstructionError> {
    let mut chunks = [PackedVectorChunk {
        place: source_place,
        byte_offset: 0,
        byte_width: 0,
        register: VirtualRegisterId(0),
    }; MAX_VECTOR_CHUNKS];
    let mut chunk_len = 0usize;
    for &chunk in &builder.transport.packed_vectors {
        if chunk.place == source_place {
            if chunk_len >= MAX_VECTOR_CHUNKS {
                return Err(invalid());
            }
            chunks[chunk_len] = chunk;
            chunk_len += 1;
        }
    }
    if chunk_len == 0 {
        return Ok(false);
    }
    chunks[..chunk_len].sort_unstable_by_key(|c| c.byte_offset);
    let mut covered = 0u32;
    for chunk in &chunks[..chunk_len] {
        if chunk.byte_offset != covered {
            return Err(invalid());
        }
        covered = covered.checked_add(chunk.byte_width).ok_or_else(invalid)?;
    }
    if covered != byte_size {
        return Err(invalid());
    }
    for chunk in &chunks[..chunk_len] {
        let store_key = match chunk.byte_width {
            16 => builder.constraints.packed_store_128.ok_or_else(invalid)?,
            32 => builder.constraints.packed_store_256.ok_or_else(invalid)?,
            64 => builder.constraints.packed_store_512.ok_or_else(invalid)?,
            _ => return Err(invalid()),
        };
        let offset = to
            .byte_offset
            .checked_add(chunk.byte_offset)
            .ok_or_else(SelectedInstructionError::custody)?;
        let (output, displacement) =
            if admits_memory_displacement(builder, offset, chunk.byte_width) {
                (to.pointer, offset)
            } else {
                displaced_memory_pointer(
                    builder,
                    to.place,
                    to.pointer,
                    offset,
                    chunk.byte_width,
                    prov.clone(),
                )?
            };
        record_copy_end_memory(
            builder,
            origin,
            to,
            chunk.byte_offset,
            chunk.byte_width,
            true,
        )?;
        let store_kind = match chunk.byte_width {
            16 => SelectedInstructionKind::PackedStore128 {
                byte_offset: displacement,
            },
            32 => SelectedInstructionKind::PackedStore256 {
                byte_offset: displacement,
            },
            64 => SelectedInstructionKind::PackedStore512 {
                byte_offset: displacement,
            },
            _ => return Err(invalid()),
        };
        builder.emit(
            store_kind,
            store_key,
            &[output, chunk.register],
            prov.clone(),
        )?;
    }
    Ok(true)
}

pub(crate) fn emit_splat_into_packed_vectors(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    dest_place: PlaceId,
    spec: VectorSsaSpec,
    element_value: ValueId,
    expected_element: semantic_vocabulary::ClosedScalarType,
    lane_bytes: u8,
) -> Result<bool, SelectedInstructionError> {
    let Some((_, gpr_vreg, _, actual_element)) =
        builder.resolve_or_materialize_gpr(element_value)?
    else {
        return Ok(false);
    };
    if actual_element != expected_element {
        return Err(SelectedInstructionError::custody());
    }
    let (semantic, kind, width_bits) = match spec.chunk_bytes {
        16 => (
            MachineSemanticKind::PackedBroadcastGpr,
            SelectedInstructionKind::PackedBroadcastGpr {
                lane_bytes,
                half_width: false,
            },
            128u16,
        ),
        32 => (
            MachineSemanticKind::PackedBroadcastGpr256,
            SelectedInstructionKind::PackedBroadcastGpr256 { lane_bytes },
            256u16,
        ),
        64 => (
            MachineSemanticKind::PackedBroadcastGpr512,
            SelectedInstructionKind::PackedBroadcastGpr512 { lane_bytes },
            512u16,
        ),
        _ => return Err(invalid()),
    };
    let Some(bcast_key) = builder.constraints.for_semantic(semantic) else {
        return Ok(false);
    };
    let value = alloc_vector_register(builder, bcast_key, 1, width_bits)?;
    builder.emit(kind, bcast_key, &[gpr_vreg, value], provenance(row))?;
    for chunk_index in 0..spec.chunk_count() {
        let cursor = (chunk_index as u32) * spec.chunk_bytes;
        builder
            .transport
            .push_packed_vector(dest_place, cursor, spec.chunk_bytes, value);
    }
    Ok(true)
}

pub(crate) fn emit_splat_into_stack_slot(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    destination_place: PlaceId,
    destination_pointer: VirtualRegisterId,
    storage: calling_conventions::terminal_layout::ScalarArrayStorage,
    elements: &[ValueId],
) -> Result<bool, SelectedInstructionError> {
    if !builder.allow_vector128_copy
        || !matches!(
            builder.environment.target().architecture,
            Architecture::Aarch64 | Architecture::X86_64
        )
    {
        return Ok(false);
    }
    let shape = storage.shape();
    if elements.len() < 2 || !elements.iter().all(|&element| element == elements[0]) {
        return Ok(false);
    }
    let Some((0, lane_bytes)) = storage.element_offset(0) else {
        return Ok(false);
    };
    let Some(half_width) = (match (shape.byte_size, lane_bytes) {
        (8, 1 | 2) => Some(true),
        (16 | 32 | 64, 1 | 2 | 4 | 8) => Some(false),
        _ => None,
    }) else {
        return Ok(false);
    };
    if u32::try_from(elements.len())
        .ok()
        .and_then(|count| count.checked_mul(u32::from(lane_bytes)))
        != Some(shape.byte_size)
        || !(0..elements.len()).all(|ordinal| {
            storage.element_offset(ordinal)
                == Some(((ordinal as u32) * u32::from(lane_bytes), lane_bytes))
        })
    {
        return Ok(false);
    }
    let element_value = elements[0];
    if builder.resolve_wide(element_value).is_some() {
        return Ok(false);
    }
    let Some(broadcast_key) = builder
        .constraints
        .for_semantic(MachineSemanticKind::PackedBroadcastGpr)
    else {
        return Ok(false);
    };
    let (chunk_bytes, store_key) = if half_width {
        let Some(store_key) = builder.constraints.packed_store_64 else {
            return Ok(false);
        };
        (8u32, store_key)
    } else {
        let Some(store_key) = builder.constraints.packed_store_128 else {
            return Ok(false);
        };
        (16u32, store_key)
    };
    let Some((_, gpr_register, _, actual_element)) =
        builder.resolve_or_materialize_gpr(element_value)?
    else {
        return Ok(false);
    };
    if actual_element != storage.element() {
        return Err(SelectedInstructionError::custody());
    }
    let broadcast_register = alloc_vector_register(builder, broadcast_key, 1, 128)?;
    builder.emit(
        SelectedInstructionKind::PackedBroadcastGpr {
            lane_bytes,
            half_width,
        },
        broadcast_key,
        &[gpr_register, broadcast_register],
        super::super::operation_provenance(row, [element_value]),
    )?;
    let mut chunk_offset = 0u32;
    while chunk_offset < shape.byte_size {
        let (store_pointer, displacement) =
            if admits_memory_displacement(builder, chunk_offset, chunk_bytes) {
                (destination_pointer, chunk_offset)
            } else {
                displaced_memory_pointer(
                    builder,
                    destination_place,
                    destination_pointer,
                    chunk_offset,
                    chunk_bytes,
                    SelectedInstructionProvenance::default(),
                )?
            };
        super::super::memory(
            builder,
            row,
            destination_place,
            chunk_offset,
            chunk_bytes,
            SelectedMemoryAccessRole::WritePlace,
        )?;
        let store_kind = if half_width {
            SelectedInstructionKind::PackedStore64 {
                byte_offset: displacement,
            }
        } else {
            SelectedInstructionKind::PackedStore128 {
                byte_offset: displacement,
            }
        };
        builder.emit(
            store_kind,
            store_key,
            &[store_pointer, broadcast_register],
            SelectedInstructionProvenance::default(),
        )?;
        chunk_offset += chunk_bytes;
    }
    Ok(true)
}

pub(crate) fn emit_gpr64_pair_into_packed_vectors(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    dest_place: PlaceId,
    spec: VectorSsaSpec,
    elements: &[ValueId],
) -> Result<bool, SelectedInstructionError> {
    let chunk_count = spec.chunk_count();
    if spec.chunk_bytes != 16 || elements.len() != chunk_count * 2 {
        return Ok(false);
    }
    let Some(pair_key) = builder.constraints.packed_from_gpr64_pair else {
        return Ok(false);
    };
    let zext_key = builder.constraints.packed_from_gpr64_zero_extend;
    let mut gpr_pairs = [(VirtualRegisterId(0), VirtualRegisterId(0)); MAX_VECTOR_CHUNKS];
    for (chunk_index, pair) in gpr_pairs.iter_mut().take(chunk_count).enumerate() {
        let Some((_, lo_vreg, _, _)) =
            builder.resolve_or_materialize_gpr(elements[chunk_index * 2])?
        else {
            return Ok(false);
        };
        let Some((_, hi_vreg, _, _)) =
            builder.resolve_or_materialize_gpr(elements[chunk_index * 2 + 1])?
        else {
            return Ok(false);
        };
        *pair = (lo_vreg, hi_vreg);
    }
    for (chunk_index, &(lo_vreg, hi_vreg)) in gpr_pairs.iter().take(chunk_count).enumerate() {
        let prov = if chunk_index == 0 {
            provenance(row)
        } else {
            SelectedInstructionProvenance::default()
        };
        let hi_is_const_zero = zext_key.is_some()
            && builder
                .registers
                .get(hi_vreg.0 as usize)
                .is_some_and(|reg| {
                    !reg.origin.is_entry_defined()
                        && !matches!(
                            reg.origin,
                            selected_instructions::VirtualRegisterOrigin::BlockParameter { .. }
                        )
                })
            && builder.instructions.iter().rev().any(|inst| {
                inst.operands.len() == 1
                    && inst.operands[0].virtual_register == hi_vreg
                    && matches!(
                        inst.kind,
                        SelectedInstructionKind::MaterializeI64 {
                            value: selected_instructions::SelectedInt64Immediate::UNSIGNED_ZERO
                                | selected_instructions::SelectedInt64Immediate::SIGNED_ZERO,
                        }
                    )
            });
        let value = if let Some(zkey) = zext_key
            && hi_is_const_zero
        {
            let dst = alloc_vector_register(builder, zkey, 1, 128)?;
            builder.emit(
                SelectedInstructionKind::PackedFromGpr64ZeroExtend,
                zkey,
                &[lo_vreg, dst],
                prov,
            )?;
            dst
        } else {
            let dst = alloc_vector_register(builder, pair_key, 2, 128)?;
            builder.emit(
                SelectedInstructionKind::PackedFromGpr64Pair,
                pair_key,
                &[lo_vreg, hi_vreg, dst],
                prov,
            )?;
            dst
        };
        let cursor = (chunk_index as u32) * 16;
        builder
            .transport
            .push_packed_vector(dest_place, cursor, 16, value);
    }
    Ok(true)
}

pub(crate) fn emit_zero_into_packed_vectors(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    dest_place: PlaceId,
    spec: VectorSsaSpec,
) -> Result<bool, SelectedInstructionError> {
    let (semantic, kind, width_bits) = match spec.chunk_bytes {
        16 => (
            MachineSemanticKind::PackedMaterializeZero,
            SelectedInstructionKind::PackedMaterializeZero,
            128u16,
        ),
        32 => (
            MachineSemanticKind::PackedMaterializeZero256,
            SelectedInstructionKind::PackedMaterializeZero256,
            256u16,
        ),
        64 => (
            MachineSemanticKind::PackedMaterializeZero512,
            SelectedInstructionKind::PackedMaterializeZero512,
            512u16,
        ),
        _ => return Err(invalid()),
    };
    let Some(zero_key) = builder.constraints.for_semantic(semantic) else {
        return Ok(false);
    };
    let value = alloc_vector_register(builder, zero_key, 0, width_bits)?;
    builder.emit(kind, zero_key, &[value], provenance(row))?;
    for chunk_index in 0..spec.chunk_count() {
        let cursor = (chunk_index as u32) * spec.chunk_bytes;
        builder
            .transport
            .push_packed_vector(dest_place, cursor, spec.chunk_bytes, value);
    }
    Ok(true)
}

pub(crate) fn load_chunks_from_memory(
    builder: &mut Builder<'_>,
    origin: SelectedMemoryAccessOrigin,
    prov: SelectedInstructionProvenance,
    source_place: PlaceId,
    pointer: VirtualRegisterId,
    base_offset: u32,
    spec: VectorSsaSpec,
) -> Result<[VirtualRegisterId; MAX_VECTOR_CHUNKS], SelectedInstructionError> {
    let (load_key, width_bits) = match spec.chunk_bytes {
        16 => (
            builder.constraints.packed_load_128.ok_or_else(invalid)?,
            128u16,
        ),
        32 => (
            builder.constraints.packed_load_256.ok_or_else(invalid)?,
            256u16,
        ),
        64 => (
            builder.constraints.packed_load_512.ok_or_else(invalid)?,
            512u16,
        ),
        _ => return Err(invalid()),
    };
    let mut registers = [VirtualRegisterId(0); MAX_VECTOR_CHUNKS];
    for (chunk_index, slot) in registers.iter_mut().take(spec.chunk_count()).enumerate() {
        let cursor = (chunk_index as u32) * spec.chunk_bytes;
        let offset = base_offset
            .checked_add(cursor)
            .ok_or_else(SelectedInstructionError::custody)?;
        let (input, displacement) = if admits_memory_displacement(builder, offset, spec.chunk_bytes)
        {
            (pointer, offset)
        } else {
            displaced_memory_pointer(
                builder,
                source_place,
                pointer,
                offset,
                spec.chunk_bytes,
                prov.clone(),
            )?
        };
        let value = alloc_vector_register(builder, load_key, 1, width_bits)?;
        super::super::memory_at_origin(
            builder,
            origin,
            source_place,
            offset,
            spec.chunk_bytes,
            SelectedMemoryAccessRole::ReadPlace,
        )?;
        let load_kind = match spec.chunk_bytes {
            16 => SelectedInstructionKind::PackedLoad128 {
                byte_offset: displacement,
            },
            32 => SelectedInstructionKind::PackedLoad256 {
                byte_offset: displacement,
            },
            64 => SelectedInstructionKind::PackedLoad512 {
                byte_offset: displacement,
            },
            _ => return Err(invalid()),
        };
        builder.emit(load_kind, load_key, &[input, value], prov.clone())?;
        *slot = value;
    }
    Ok(registers)
}

pub(super) fn avx2_packed_input_chunk_bytes(
    kind: &LegalizedScalarInstructionKind,
    has_movemask_u8x32_reg: bool,
) -> Option<u32> {
    use semantic_vocabulary::{
        PackedFloatBinaryOperation as FloatBinary, PackedFloatUnaryOperation as FloatUnary,
        PackedIntegerBinaryOperation as IntBinary, PackedIntegerUnaryOperation as IntUnary,
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "callers guard with is_int256_op or is_f32x8_op and None fails closed"
    )]
    match kind {
        LegalizedScalarInstructionKind::PackedIntegerBinary {
            operation: IntBinary::BroadcastPairI16x4ToI16x16,
            ..
        }
        | LegalizedScalarInstructionKind::PackedIntegerUnary {
            operation: IntUnary::WidenU8x8ToI32x8,
            ..
        }
        | LegalizedScalarInstructionKind::PackedFloatUnary {
            operation: FloatUnary::SplatF32x8,
            ..
        }
        | LegalizedScalarInstructionKind::PackedFloatBinary {
            operation: FloatBinary::ConcatPairF32x4ToF32x8,
            ..
        } => None,
        LegalizedScalarInstructionKind::PackedFloatUnary {
            operation: FloatUnary::ConvertF16x8ToF32x8,
            ..
        }
        | LegalizedScalarInstructionKind::PackedIntegerUnary {
            operation: IntUnary::WidenU8x16ToI16x16 | IntUnary::WidenI16x8ToI32x8,
            ..
        }
        | LegalizedScalarInstructionKind::PackedIntegerBinary {
            operation:
                IntBinary::ConcatPairI16x8ToI16x16
                | IntBinary::ConcatPairU8x16ToU8x32
                | IntBinary::ConcatPairI32x4ToI32x8,
            ..
        } => Some(16),
        LegalizedScalarInstructionKind::PackedIntegerUnary {
            operation: IntUnary::MovemaskU8x32,
            ..
        } => Some(if has_movemask_u8x32_reg { 32 } else { 16 }),
        LegalizedScalarInstructionKind::PackedIntegerBinary { .. }
        | LegalizedScalarInstructionKind::PackedIntegerUnary { .. }
        | LegalizedScalarInstructionKind::PackedIntegerTernary { .. }
        | LegalizedScalarInstructionKind::PackedFloatBinary { .. }
        | LegalizedScalarInstructionKind::PackedFloatUnary { .. }
        | LegalizedScalarInstructionKind::PackedFloatTernary { .. } => Some(32),
        _ => None,
    }
}

pub(super) fn record_copy_end_memory(
    builder: &mut Builder<'_>,
    origin: SelectedMemoryAccessOrigin,
    end: &CopyEnd<'_>,
    cursor: u32,
    width: u32,
    write: bool,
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
        width,
        end.elements,
        if write {
            Written::Structural
        } else {
            Written::None
        },
    )
}
