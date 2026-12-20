// Lowers branchless run-partition operations (SplitRun, MergeRun, InitializeByteRun, EstablishRunSlice) into local descriptor slots.

use super::super::{
    Builder, LegalizedScalarInstruction, LegalizedScalarInstructionKind, SelectedInstructionKind,
    VirtualRegisterId, provenance, transport_register,
};
use crate::instruction_selection::SelectedInstructionError;
use semantic_vocabulary::PlaceId;

fn is_zero_flag(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    place: PlaceId,
    value: VirtualRegisterId,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    builder.emit(
        SelectedInstructionKind::CompareI64Zero,
        builder.constraints.keys.compare_i64_zero,
        &[value],
        provenance(row),
    )?;
    let flag = transport_register(builder, place, 0)?;
    builder.emit(
        SelectedInstructionKind::MaterializeBooleanEqual,
        builder.constraints.keys.materialize_boolean,
        &[flag],
        provenance(row),
    )?;
    Ok(flag)
}

fn load_field(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    place: PlaceId,
    base_ptr: VirtualRegisterId,
    offset: u32,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let reg = transport_register(builder, place, 0)?;
    builder.emit_load64(offset, base_ptr, reg, provenance(row))?;
    Ok(reg)
}

pub(crate) fn emit(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
) -> Result<(), SelectedInstructionError> {
    let invalid = SelectedInstructionError::custody;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match &row.kind {
        LegalizedScalarInstructionKind::SplitRun {
            result,
            source,
            cut,
            source_base_offset,
            source_length_offset,
            source_count_offset,
            left_base_offset,
            left_length_offset,
            left_count_offset,
            right_base_offset,
            right_length_offset,
            right_count_offset,
            result_byte_size,
            result_alignment,
        } => {
            let (_, cut_reg, _, _) = builder.resolve(*cut).ok_or_else(invalid)?;
            let slot = builder.transport.push_structural_local_slot(
                row.operation,
                result.place,
                *result_byte_size,
                u16::try_from(*result_alignment).map_err(|_| invalid())?,
            );
            let pointer = super::super::local_storage::address(
                builder,
                row,
                slot,
                0,
                *result_byte_size,
                true,
            )?;
            let src_ptr = super::super::place_pointer(builder, row, source.place, 0)?;
            let base = load_field(builder, row, result.place, src_ptr, *source_base_offset)?;
            let length = load_field(builder, row, result.place, src_ptr, *source_length_offset)?;
            let count = load_field(builder, row, result.place, src_ptr, *source_count_offset)?;
            // ORing `is_count_zero` into `count` turns 0 into 1 so the trapping u64
            // divide cannot fault on an empty run (where `length` and `cut` are 0).
            let is_count_zero = is_zero_flag(builder, row, result.place, count)?;
            let safe_count = super::super::fragmented_scalar::binary(
                builder,
                row,
                result.place,
                SelectedInstructionKind::BitwiseOrI64,
                count,
                is_count_zero,
            )?;
            let div_form = legalized_operations::TrappingForm {
                operation: legalized_operations::TrappingOperation::Divide,
                carrier: legalized_operations::SaturatingCarrier::U64,
            };
            let div_key = builder
                .constraints
                .keys
                .for_semantic(selected_instructions::MachineSemanticKind::TrappingInteger(
                    div_form,
                ))
                .ok_or_else(invalid)?;
            let stride = transport_register(builder, result.place, 0)?;
            let scratch = transport_register(builder, result.place, 1)?;
            builder.emit_integer(
                SelectedInstructionKind::TrappingInteger { form: div_form },
                div_key,
                &[length, safe_count, stride, scratch],
                provenance(row),
            )?;
            let left_len = super::super::fragmented_scalar::binary(
                builder,
                row,
                result.place,
                SelectedInstructionKind::WrappingMultiplyI64,
                stride,
                cut_reg,
            )?;
            let right_len = super::super::fragmented_scalar::binary(
                builder,
                row,
                result.place,
                SelectedInstructionKind::WrappingSubtractI64,
                length,
                left_len,
            )?;
            let right_count = super::super::fragmented_scalar::binary(
                builder,
                row,
                result.place,
                SelectedInstructionKind::WrappingSubtractI64,
                count,
                cut_reg,
            )?;
            // When the right half is empty (`right_len == 0`), mask `left_len` to 0
            // so `right_base` stays at `base` instead of pointing past the run.
            let is_right_zero = is_zero_flag(builder, row, result.place, right_len)?;
            let one = super::super::fragmented_scalar::constant(builder, row, result.place, 1)?;
            let right_nonzero_mask = super::super::fragmented_scalar::binary(
                builder,
                row,
                result.place,
                SelectedInstructionKind::WrappingSubtractI64,
                is_right_zero,
                one,
            )?;
            let offset_add = super::super::fragmented_scalar::binary(
                builder,
                row,
                result.place,
                SelectedInstructionKind::BitwiseAndI64,
                left_len,
                right_nonzero_mask,
            )?;
            let right_base = super::super::fragmented_scalar::binary(
                builder,
                row,
                result.place,
                SelectedInstructionKind::WrappingAddI64,
                base,
                offset_add,
            )?;
            super::super::local_storage::store(builder, row, slot, *left_base_offset, base)?;
            super::super::local_storage::store(builder, row, slot, *left_length_offset, left_len)?;
            super::super::local_storage::store(builder, row, slot, *left_count_offset, cut_reg)?;
            super::super::local_storage::store(builder, row, slot, *right_base_offset, right_base)?;
            super::super::local_storage::store(
                builder,
                row,
                slot,
                *right_length_offset,
                right_len,
            )?;
            super::super::local_storage::store(
                builder,
                row,
                slot,
                *right_count_offset,
                right_count,
            )?;
            builder.transport.pointers.push((result.place, pointer));
            Ok(())
        }
        LegalizedScalarInstructionKind::MergeRun {
            result,
            left,
            right,
            left_base_offset,
            left_length_offset,
            left_count_offset,
            right_base_offset,
            right_length_offset,
            right_count_offset,
            result_base_offset,
            result_length_offset,
            result_count_offset,
            result_byte_size,
            result_alignment,
        } => {
            let slot = builder.transport.push_structural_local_slot(
                row.operation,
                result.place,
                *result_byte_size,
                u16::try_from(*result_alignment).map_err(|_| invalid())?,
            );
            let pointer = super::super::local_storage::address(
                builder,
                row,
                slot,
                0,
                *result_byte_size,
                true,
            )?;
            let left_ptr = super::super::place_pointer(builder, row, left.place, 0)?;
            let right_ptr = super::super::place_pointer(builder, row, right.place, 0)?;
            let left_base = load_field(builder, row, result.place, left_ptr, *left_base_offset)?;
            let left_len = load_field(builder, row, result.place, left_ptr, *left_length_offset)?;
            let left_count = load_field(builder, row, result.place, left_ptr, *left_count_offset)?;
            let right_base = load_field(builder, row, result.place, right_ptr, *right_base_offset)?;
            let right_len =
                load_field(builder, row, result.place, right_ptr, *right_length_offset)?;
            let right_count =
                load_field(builder, row, result.place, right_ptr, *right_count_offset)?;
            let total_count = super::super::fragmented_scalar::binary(
                builder,
                row,
                result.place,
                SelectedInstructionKind::WrappingAddI64,
                left_count,
                right_count,
            )?;
            let total_len = super::super::fragmented_scalar::binary(
                builder,
                row,
                result.place,
                SelectedInstructionKind::WrappingAddI64,
                left_len,
                right_len,
            )?;
            // Branchless select: use `right_base` when `left_len == 0`, else `left_base`,
            // so an empty left half does not pin the merged run to a stale pointer.
            let zero = super::super::fragmented_scalar::constant(builder, row, result.place, 0)?;
            let is_left_zero = is_zero_flag(builder, row, result.place, left_len)?;
            let mask = super::super::fragmented_scalar::binary(
                builder,
                row,
                result.place,
                SelectedInstructionKind::WrappingSubtractI64,
                zero,
                is_left_zero,
            )?;
            let diff = super::super::fragmented_scalar::binary(
                builder,
                row,
                result.place,
                SelectedInstructionKind::BitwiseXorI64,
                left_base,
                right_base,
            )?;
            let masked_diff = super::super::fragmented_scalar::binary(
                builder,
                row,
                result.place,
                SelectedInstructionKind::BitwiseAndI64,
                diff,
                mask,
            )?;
            let merged_base = super::super::fragmented_scalar::binary(
                builder,
                row,
                result.place,
                SelectedInstructionKind::BitwiseXorI64,
                left_base,
                masked_diff,
            )?;
            super::super::local_storage::store(
                builder,
                row,
                slot,
                *result_base_offset,
                merged_base,
            )?;
            super::super::local_storage::store(
                builder,
                row,
                slot,
                *result_length_offset,
                total_len,
            )?;
            super::super::local_storage::store(
                builder,
                row,
                slot,
                *result_count_offset,
                total_count,
            )?;
            builder.transport.pointers.push((result.place, pointer));
            Ok(())
        }
        LegalizedScalarInstructionKind::InitializeByteRun {
            result,
            source,
            source_base_offset,
            source_length_offset,
            result_base_offset,
            result_length_offset,
            result_count_offset,
            result_byte_size,
            result_alignment,
            element_layout,
        } => {
            let slot = builder.transport.push_structural_local_slot(
                row.operation,
                result.place,
                *result_byte_size,
                u16::try_from(*result_alignment).map_err(|_| invalid())?,
            );
            let pointer = super::super::local_storage::address(
                builder,
                row,
                slot,
                0,
                *result_byte_size,
                true,
            )?;
            let src_ptr = super::super::place_pointer(builder, row, source.place, 0)?;
            let base = load_field(builder, row, result.place, src_ptr, *source_base_offset)?;
            let length = load_field(builder, row, result.place, src_ptr, *source_length_offset)?;
            super::super::local_storage::store(builder, row, slot, *result_base_offset, base)?;
            super::super::local_storage::store(builder, row, slot, *result_length_offset, length)?;
            let count = if let Some((elem_size, elem_align)) = *element_layout {
                let size_reg = super::super::fragmented_scalar::constant(
                    builder,
                    row,
                    result.place,
                    elem_size,
                )?;
                builder.emit(
                    SelectedInstructionKind::CompareI64,
                    builder.constraints.keys.compare_i64,
                    &[size_reg, length],
                    provenance(row),
                )?;
                let size_ok = transport_register(builder, result.place, 0)?;
                builder.emit(
                    SelectedInstructionKind::MaterializeBooleanU64LessOrEqual,
                    builder.constraints.keys.materialize_boolean,
                    &[size_ok],
                    provenance(row),
                )?;
                let ok = if elem_align > 1 {
                    let align_mask = super::super::fragmented_scalar::constant(
                        builder,
                        row,
                        result.place,
                        u64::from(elem_align - 1),
                    )?;
                    let rem = super::super::fragmented_scalar::binary(
                        builder,
                        row,
                        result.place,
                        SelectedInstructionKind::BitwiseAndI64,
                        base,
                        align_mask,
                    )?;
                    let align_ok = is_zero_flag(builder, row, result.place, rem)?;
                    super::super::fragmented_scalar::binary(
                        builder,
                        row,
                        result.place,
                        SelectedInstructionKind::BitwiseAndI64,
                        size_ok,
                        align_ok,
                    )?
                } else {
                    size_ok
                };
                // Multiplying `elem_size` by `ok` (0 or 1) makes the zero-fill a
                // no-op when size or alignment fails, while storing `ok` as the count.
                if elem_size > 0 {
                    let zero_count = super::super::fragmented_scalar::binary(
                        builder,
                        row,
                        result.place,
                        SelectedInstructionKind::WrappingMultiplyI64,
                        size_reg,
                        ok,
                    )?;
                    let cursor = transport_register(builder, result.place, 0)?;
                    builder.emit(
                        SelectedInstructionKind::ZeroBytes,
                        builder.constraints.keys.zero_bytes.ok_or_else(invalid)?,
                        &[base, zero_count, cursor],
                        provenance(row),
                    )?;
                }
                ok
            } else {
                length
            };
            super::super::local_storage::store(builder, row, slot, *result_count_offset, count)?;
            builder.transport.pointers.push((result.place, pointer));
            Ok(())
        }
        LegalizedScalarInstructionKind::EstablishRunSlice {
            result,
            source,
            source_pointer_offsets,
            source_base_offset,
            source_count_offset,
            result_byte_size,
            result_alignment,
        } => {
            let slot = builder.transport.push_structural_local_slot(
                row.operation,
                result.place,
                *result_byte_size,
                u16::try_from(*result_alignment).map_err(|_| invalid())?,
            );
            let pointer = super::super::local_storage::address(
                builder,
                row,
                slot,
                0,
                *result_byte_size,
                true,
            )?;
            let mut owner = super::super::place_pointer(builder, row, source.place, 0)?;
            for &offset in source_pointer_offsets {
                owner = load_field(builder, row, source.place, owner, offset)?;
            }
            let base = load_field(builder, row, result.place, owner, *source_base_offset)?;
            let count = load_field(builder, row, result.place, owner, *source_count_offset)?;
            super::super::local_storage::store(builder, row, slot, 0, base)?;
            super::super::local_storage::store(builder, row, slot, 8, count)?;
            builder.transport.pointers.push((result.place, pointer));
            Ok(())
        }
        _ => Err(invalid()),
    }
}
