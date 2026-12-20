// Lowers memory loads and stores for `65..=4096`-bit wide integers between `ceil(W / 8)`-byte memory layouts and `ceil(W / 64) * 8`-byte stack slots.

use super::{WideEmitter, ensure_wide_slot, mem_bytes};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::{
    Builder, LegalizedScalarInstructionKind, LocalStorageSlotId, SelectedInstructionKind,
    VirtualRegisterId, structural,
};
use crate::instruction_selection::selection::primitive_local_input::read_geometry;
use crate::instruction_selection::selection::scalar_call_abi::load_transfer;
use legalized_operations::LegalizedScalarInstruction;
use semantic_vocabulary::ClosedIntegerType;

// Load strictly `ceil(W / 8)` bytes from `mem_ptr + base_byte_offset` into
// `dst_slot` (using 4/2/1-byte tail loads so adjacent fields or array elements
// are never read out-of-bounds), then canonicalize the top 64-bit limb.
pub(crate) fn load_wide_from_memory(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    dst_slot: LocalStorageSlotId,
    integer: ClosedIntegerType,
    mem_ptr: VirtualRegisterId,
    base_byte_offset: u32,
) -> Result<(), SelectedInstructionError> {
    let mut e = WideEmitter::new(
        builder,
        row,
        row.result.map(|r| r.value).into_iter().collect(),
    );
    let dst_ptr = e.slot_addr(dst_slot)?;
    let src_ptr = if base_byte_offset == 0 {
        mem_ptr
    } else {
        let off = e.const_u64(u64::from(base_byte_offset))?;
        e.bin(SelectedInstructionKind::WrappingAddI64, mem_ptr, off)?
    };
    let total_bytes = mem_bytes(integer);
    let full_limbs = total_bytes / 8;
    let tail_bytes = total_bytes % 8;

    if full_limbs > 0 {
        e.copy_limbs(src_ptr, dst_ptr, full_limbs)?;
    }
    if tail_bytes > 0 {
        let tail_base = full_limbs * 8;
        let mut acc: Option<VirtualRegisterId> = None;
        let mut pos = 0u32;
        while pos < tail_bytes {
            let rem = tail_bytes - pos;
            let chunk = if rem >= 4 {
                4
            } else if rem >= 2 {
                2
            } else {
                1
            };
            let loaded = e.reg()?;
            let prov = e.take_provenance();
            let (kind, key) = load_transfer(&e.builder.constraints.keys, chunk, tail_base + pos)
                .ok_or_else(SelectedInstructionError::custody)?;
            e.builder.emit(
                kind,
                key.ok_or_else(SelectedInstructionError::custody)?,
                &[src_ptr, loaded],
                prov,
            )?;
            let shifted = if pos == 0 {
                loaded
            } else {
                let sh = e.const_u64(u64::from(pos * 8))?;
                e.bin(SelectedInstructionKind::WrappingShiftLeftI64, loaded, sh)?
            };
            acc = Some(match acc {
                None => shifted,
                Some(prev) => e.bin(SelectedInstructionKind::BitwiseOrI64, prev, shifted)?,
            });
            pos += chunk;
        }
        let val = acc.ok_or_else(SelectedInstructionError::custody)?;
        e.store_u64(dst_ptr, tail_base, val)?;
    }
    e.canonicalize_top_limb(dst_ptr, integer)
}

// Store strictly `ceil(W / 8)` bytes from `src_slot` into `mem_ptr + base_byte_offset`
// using 4/2/1-byte tail stores so adjacent fields or array elements are never clobbered.
pub(crate) fn store_wide_to_memory(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    src_slot: LocalStorageSlotId,
    integer: ClosedIntegerType,
    mem_ptr: VirtualRegisterId,
    base_byte_offset: u32,
) -> Result<(), SelectedInstructionError> {
    let mut e = WideEmitter::new(builder, row, Vec::new());
    let src_ptr = e.slot_addr(src_slot)?;
    let dst_ptr = if base_byte_offset == 0 {
        mem_ptr
    } else {
        let off = e.const_u64(u64::from(base_byte_offset))?;
        e.bin(SelectedInstructionKind::WrappingAddI64, mem_ptr, off)?
    };
    let total_bytes = mem_bytes(integer);
    let full_limbs = total_bytes / 8;
    let tail_bytes = total_bytes % 8;

    if full_limbs > 0 {
        e.copy_limbs(src_ptr, dst_ptr, full_limbs)?;
    }
    if tail_bytes > 0 {
        let tail_base = full_limbs * 8;
        let top = e.load_u64(src_ptr, tail_base)?;
        let mut pos = 0u32;
        while pos < tail_bytes {
            let rem = tail_bytes - pos;
            let chunk = if rem >= 4 {
                4u8
            } else if rem >= 2 {
                2u8
            } else {
                1u8
            };
            let shifted = if pos == 0 {
                top
            } else {
                let sh = e.const_u64(u64::from(pos * 8))?;
                e.bin(SelectedInstructionKind::WrappingShiftRightU64, top, sh)?
            };
            let prov = e.take_provenance();
            e.builder
                .emit_store(tail_base + pos, chunk, dst_ptr, shifted, prov)?;
            pos += u32::from(chunk);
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
    let (pointer, byte_offset) = if matches!(
        row.kind,
        LegalizedScalarInstructionKind::ElementViewRead { .. }
    ) {
        let (address, offset, bytes) =
            structural::element_views::element_read_address(source, builder, row)?;
        if bytes != mem_bytes(integer) {
            return Err(invalid());
        }
        (address, offset)
    } else {
        projected_read_address(source, row, builder)?
    };
    let slot = ensure_wide_slot(builder, definition.value, integer);
    load_wide_from_memory(builder, row, slot, integer, pointer, byte_offset)?;
    builder
        .wide_definitions
        .push((definition.value, slot, definition.definition_site, integer));
    Ok(())
}

fn projected_read_address(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<(VirtualRegisterId, u32), SelectedInstructionError> {
    let invalid = SelectedInstructionError::custody;
    let (place, byte_offset, pointer_slots) = read_geometry(source, row).ok_or_else(invalid)?;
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
    Ok((pointer, byte_offset))
}
