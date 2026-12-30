// Lowers memory loads and stores for `65..=4096`-bit wide integers between `ceil(W / 8)`-byte memory layouts and `ceil(W / 64) * 8`-byte stack slots.

use super::{WideEmitter, ensure_wide_slot, limbs, mem_bytes};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::{
    Builder, LegalizedScalarInstructionKind, LocalStorageSlotId, SelectedInstructionKind,
    VirtualRegisterId, structural,
};
use crate::instruction_selection::selection::primitive_local_input::read_geometry_parts;
use crate::instruction_selection::selection::scalar_call_abi::load_transfer;
use legalized_operations::LegalizedScalarInstruction;
use semantic_vocabulary::ClosedIntegerType;

// Load strictly `ceil(W / 8)` bytes from `mem_ptr + base_byte_offset` into
// `dst_slot` (using 4/2/1-byte tail loads so adjacent fields or array elements
// are never read out-of-bounds), then canonicalize the top 64-bit limb.
pub(crate) fn load_wide_from_memory(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    destination_slot: LocalStorageSlotId,
    integer: ClosedIntegerType,
    memory_pointer: VirtualRegisterId,
    base_byte_offset: u32,
) -> Result<(), SelectedInstructionError> {
    let mut emitter = WideEmitter::new(
        builder,
        row,
        row.result
            .map(|result_info| result_info.value)
            .into_iter()
            .collect(),
    );
    let destination_pointer = emitter.slot_addr(destination_slot)?;
    let source_pointer = if base_byte_offset == 0 {
        memory_pointer
    } else {
        let offset_reg = emitter.const_u64(u64::from(base_byte_offset))?;
        emitter.bin(
            SelectedInstructionKind::WrappingAddI64,
            memory_pointer,
            offset_reg,
        )?
    };
    let total_bytes = mem_bytes(integer);
    let full_limbs = total_bytes / 8;
    let tail_bytes = total_bytes % 8;

    if full_limbs > 0 {
        emitter.copy_limbs(source_pointer, destination_pointer, full_limbs)?;
    }
    if tail_bytes > 0 {
        let tail_base = full_limbs * 8;
        let mut accumulator: Option<VirtualRegisterId> = None;
        let mut byte_position = 0u32;
        while byte_position < tail_bytes {
            let remaining_bytes = tail_bytes - byte_position;
            let chunk = if remaining_bytes >= 4 {
                4
            } else if remaining_bytes >= 2 {
                2
            } else {
                1
            };
            let loaded = emitter.reg()?;
            let prov = emitter.take_provenance();
            let (kind, key) = load_transfer(
                emitter.builder.constraints,
                chunk,
                tail_base + byte_position,
            )
            .ok_or_else(SelectedInstructionError::custody)?;
            emitter.builder.emit(
                kind,
                key.ok_or_else(SelectedInstructionError::custody)?,
                &[source_pointer, loaded],
                prov,
            )?;
            let shifted = if byte_position == 0 {
                loaded
            } else {
                let sh = emitter.const_u64(u64::from(byte_position * 8))?;
                emitter.bin(SelectedInstructionKind::WrappingShiftLeftI64, loaded, sh)?
            };
            accumulator = Some(match accumulator {
                None => shifted,
                Some(prev) => emitter.bin(SelectedInstructionKind::BitwiseOrI64, prev, shifted)?,
            });
            byte_position += chunk;
        }
        let value_register = accumulator.ok_or_else(SelectedInstructionError::custody)?;
        emitter.store_u64(destination_pointer, tail_base, value_register)?;
    }
    emitter.canonicalize_top_limb(destination_pointer, integer)
}

// Store strictly `ceil(W / 8)` bytes from `src_slot` into `mem_ptr + base_byte_offset`
// using 4/2/1-byte tail stores so adjacent fields or array elements are never clobbered.
pub(crate) fn store_wide_to_memory(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    source_slot: LocalStorageSlotId,
    integer: ClosedIntegerType,
    memory_pointer: VirtualRegisterId,
    base_byte_offset: u32,
) -> Result<(), SelectedInstructionError> {
    let mut emitter = WideEmitter::new(builder, row, Vec::new());
    let source_pointer = emitter.slot_addr(source_slot)?;
    let destination_pointer = if base_byte_offset == 0 {
        memory_pointer
    } else {
        let offset_reg = emitter.const_u64(u64::from(base_byte_offset))?;
        emitter.bin(
            SelectedInstructionKind::WrappingAddI64,
            memory_pointer,
            offset_reg,
        )?
    };
    let total_bytes = mem_bytes(integer);
    let full_limbs = total_bytes / 8;
    let tail_bytes = total_bytes % 8;

    if full_limbs > 0 {
        emitter.copy_limbs(source_pointer, destination_pointer, full_limbs)?;
    }
    if tail_bytes > 0 {
        let tail_base = full_limbs * 8;
        let top = emitter.load_u64(source_pointer, tail_base)?;
        let mut byte_position = 0u32;
        while byte_position < tail_bytes {
            let remaining_bytes = tail_bytes - byte_position;
            let chunk = if remaining_bytes >= 4 {
                4u8
            } else if remaining_bytes >= 2 {
                2u8
            } else {
                1u8
            };
            let shifted = if byte_position == 0 {
                top
            } else {
                let sh = emitter.const_u64(u64::from(byte_position * 8))?;
                emitter.bin(SelectedInstructionKind::WrappingShiftRightU64, top, sh)?
            };
            let prov = emitter.take_provenance();
            emitter.builder.emit_store(
                tail_base + byte_position,
                chunk,
                destination_pointer,
                shifted,
                prov,
            )?;
            byte_position += u32::from(chunk);
        }
    }
    Ok(())
}

/// Emit a `PrimitiveScalarRead` or `StructuralScalarFieldRead` whose result is a wide integer.
pub(crate) fn emit_wide_read(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    integer: ClosedIntegerType,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let invalid = SelectedInstructionError::custody;
    let definition = row.result.ok_or_else(invalid)?;
    let (place, byte_offset, pointer_slots) =
        read_geometry_parts(source, &row.kind, row.result).ok_or_else(invalid)?;
    let (pointer, pointer_slots) = structural::runtime_address::projection_origin(
        source,
        builder,
        row,
        place,
        byte_offset,
        &pointer_slots,
    )?;
    let pointer = pointer.ok_or_else(invalid)?;
    let pointer = if matches!(
        &row.kind,
        LegalizedScalarInstructionKind::StructuralScalarFieldRead { source, .. }
            if matches!(source.path.first(), Some(terminal_psi::StructuralPathSegment::Referent))
    ) {
        structural::reference::load(builder, row, place, pointer)?
    } else {
        pointer
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let indices: &[legalized_operations::LegalizedRuntimeIndexOperand] = match &row.kind {
        LegalizedScalarInstructionKind::PrimitiveScalarRead { indices, .. } => indices,
        _ => &[],
    };
    let (pointer, leaf_index) = structural::runtime_address::cross_references(
        builder,
        row,
        place,
        pointer,
        indices,
        pointer_slots,
    )?;
    let indices = &indices[leaf_index..];
    let pointer =
        structural::runtime_address::scale(builder, row, place, byte_offset, pointer, indices)?;
    let slot = ensure_wide_slot(builder, definition.value, integer);
    // Scaling adds the runtime strides. The field displacement is independent.
    load_wide_from_memory(builder, row, slot, integer, pointer, byte_offset)?;
    builder
        .wide_definitions
        .push((definition.value, slot, definition.definition_site, integer));
    let _ = limbs(integer);
    Ok(())
}

/// Emit an `ElementViewRead` whose result is a wide integer (`65..=4096`-bit).
pub(crate) fn emit_wide_element_read(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    integer: ClosedIntegerType,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let location = structural::element_views::element_view_read_location(source, builder, row)?;
    if location.byte_count != mem_bytes(integer) {
        return Err(SelectedInstructionError::custody());
    }
    structural::memory(
        builder,
        row,
        location.source,
        location.byte_offset,
        location.byte_count,
        structural::SelectedMemoryAccessRole::ReadElementView {
            index: location.index,
            length: location.length,
            obligation: location.obligation,
            accepted_fact: location.accepted_fact,
        },
    )?;
    let slot = ensure_wide_slot(builder, location.definition.value, integer);
    load_wide_from_memory(
        builder,
        row,
        slot,
        integer,
        location.address,
        location.byte_offset,
    )?;
    builder.wide_definitions.push((
        location.definition.value,
        slot,
        location.definition.definition_site,
        integer,
    ));
    let _ = limbs(integer);
    Ok(())
}
