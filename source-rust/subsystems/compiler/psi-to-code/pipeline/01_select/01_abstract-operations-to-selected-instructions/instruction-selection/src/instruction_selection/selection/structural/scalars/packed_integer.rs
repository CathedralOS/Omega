// Selects 128-bit packed integer/float operations and hardware AES/SHA crypto rounds, routing wider ops to packed_f32x8 and packed_int256.

use super::super::*;
use super::packed_f32x8::{
    emit_f32x8, gpr_u64_scalar_type, is_f32x8_op, push_typed_scratch, vec_u128_scalar_type,
};
use super::packed_int256::{emit_int256, is_int256_op};
use super::packed_primitive_map::{
    packed_consumer_admits_vector, packed_float_reduce_op, packed_int_reduce_op,
    packed_reg_equivalent, packed_register_path_supported,
};
use crate::instruction_selection::native_geometry::NativeFunction;
use crate::instruction_selection::selection::reference_input;
use selected_instructions::PackedShuffleFastPattern;
use semantic_vocabulary::{PackedIntegerBinaryOperation, PackedIntegerUnaryOperation};
use terminal_psi::StructuralAccess;
use terminal_semantics::PackedArrayRole;

/// Select a hardware replacement for a direct, read-only call with an owned result.
pub(crate) fn emit_checked_crypto_round(
    source: &NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    call: &legalized_operations::LegalizedScalarCall,
    builder: &mut Builder<'_>,
) -> Result<bool, SelectedInstructionError> {
    use terminal_psi::CheckedCryptoRound as Round;

    let Some(machine) = call.target.machine() else {
        return Ok(false);
    };
    let Some((_, round)) = builder
        .crypto_rounds
        .iter()
        .find(|(candidate, _)| *candidate == machine)
    else {
        return Ok(false);
    };
    let (kind, key, enabled) = match round {
        Round::AesEncrypt => (
            SelectedInstructionKind::PackedAesEncryptRound,
            builder.constraints.keys.packed_aes_encrypt_round,
            builder.x86_aes_ni,
        ),
        Round::AesEncryptLast => (
            SelectedInstructionKind::PackedAesEncryptLastRound,
            builder.constraints.keys.packed_aes_encrypt_last_round,
            builder.x86_aes_ni,
        ),
        Round::AesDecrypt => (
            SelectedInstructionKind::PackedAesDecryptRound,
            builder.constraints.keys.packed_aes_decrypt_round,
            builder.x86_aes_ni,
        ),
        Round::AesDecryptLast => (
            SelectedInstructionKind::PackedAesDecryptLastRound,
            builder.constraints.keys.packed_aes_decrypt_last_round,
            builder.x86_aes_ni,
        ),
        Round::Sha256Rounds2 => (
            SelectedInstructionKind::PackedSha256Rounds2,
            builder.constraints.keys.packed_sha256_rounds2,
            builder.x86_sha_ni,
        ),
        Round::Sha256Message1 => (
            SelectedInstructionKind::PackedSha256Message1,
            builder.constraints.keys.packed_sha256_message1,
            builder.x86_sha_ni,
        ),
        Round::Sha256Message2 => (
            SelectedInstructionKind::PackedSha256Message2,
            builder.constraints.keys.packed_sha256_message2,
            builder.x86_sha_ni,
        ),
    };
    if !enabled {
        return Ok(false);
    }
    let Some(result) = &call.structural_result else {
        return Ok(false);
    };
    let lane_bits = if matches!(
        round,
        Round::AesEncrypt | Round::AesEncryptLast | Round::AesDecrypt | Round::AesDecryptLast
    ) {
        8
    } else {
        32
    };
    let input_count = if *round == Round::Sha256Rounds2 { 3 } else { 2 };
    // Only replace plain, side-effect-free authored calls; any suspension crossing,
    // claim transfer, obligation, crash continuation, or access binding requires
    // the full call boundary and cannot be collapsed into a single crypto round.
    if call.arguments.len() != input_count
        || !matches!(call.source, target_vocabulary::NativeCallOrigin::Authored)
        || call.suspension_crossing.is_some()
        || !call.claim_transfers.is_empty()
        || !call.requirement_obligations.is_empty()
        || !call.crash_continuations.is_empty()
        || !call.access_bindings.is_empty()
        || !crypto_lane_record(source, result.structural_type, lane_bits)
    {
        return Ok(false);
    }
    let mut inputs: [Option<(
        &terminal_psi::StructuralArgument,
        &[legalized_operations::LegalizedRuntimeIndexOperand],
    )>; 3] = [None; 3];
    let mut input_len = 0usize;
    for argument in &call.arguments {
        let legalized_operations::LegalizedScalarArgument::Structural {
            semantic,
            target,
            indices,
        } = argument
        else {
            return Ok(false);
        };
        if semantic.access != StructuralAccess::SharedBorrow
            || !indices.is_empty()
            || !crypto_lane_record(source, target.structural_type, lane_bits)
            || !builder
                .transport
                .pointers
                .iter()
                .any(|(place, _)| *place == semantic.place)
        {
            return Ok(false);
        }
        inputs[input_len] = Some((semantic, indices.as_slice()));
        input_len += 1;
    }
    let key = key.ok_or_else(invalid)?;
    let result_shape = source
        .geometry()
        .shape(result.structural_type)
        .map_err(|_| invalid())?;
    let mut operands = [VirtualRegisterId(0); 4];
    let mut operand_len = 0usize;
    for (argument, indices) in inputs[..input_len].iter().flatten().copied() {
        let projected = leaf_copy::project_operand(source, row, builder, argument, indices)?;
        let mut address = projected.pointer.ok_or_else(invalid)?;
        if projected.byte_offset != 0 {
            let adjusted = transport_register(builder, argument.place, projected.byte_offset)?;
            transport_at_byte_offset(
                builder,
                address,
                adjusted,
                projected.byte_offset,
                provenance(row),
            )?;
            address = adjusted;
        }
        memory(
            builder,
            row,
            argument.place,
            projected.byte_offset,
            16,
            SelectedMemoryAccessRole::ReadPlace,
        )?;
        operands[operand_len] = address;
        operand_len += 1;
    }
    let slot = builder.transport.push_structural_local_slot(
        row.operation,
        result.place,
        16,
        result_shape.alignment,
    );
    let destination = local_storage::address(builder, row, slot, 0, 16, false)?;
    operands[operand_len] = destination;
    operand_len += 1;
    memory(
        builder,
        row,
        result.place,
        0,
        16,
        SelectedMemoryAccessRole::WritePlace,
    )?;
    builder.emit(kind, key, &operands[..operand_len], provenance(row))?;
    builder.transport.pointers.push((result.place, destination));
    Ok(true)
}

fn crypto_lane_record(
    source: &NativeFunction<'_>,
    structural_type: semantic_vocabulary::StructuralTypeId,
    lane_bits: u16,
) -> bool {
    use terminal_psi::{ArrayExtent, StructuralFieldType, StructuralTypeShape as Shape};
    let geometry = source.geometry();
    let shape = || {
        let record = geometry.declaration(structural_type).ok()?;
        let Shape::Record { fields, .. } = &record.shape else {
            return None;
        };
        let [values] = fields.as_slice() else {
            return None;
        };
        let StructuralFieldType::Structural(array_type) = values.field_type else {
            return None;
        };
        let array = geometry.declaration(array_type).ok()?;
        let Shape::FixedArray {
            element,
            length: ArrayExtent::Literal(length),
        } = array.shape
        else {
            return None;
        };
        let lane = geometry.declaration(element).ok()?;
        Some(
            length == u64::from(128 / lane_bits)
                && matches!(
                    lane.shape,
                    Shape::PrimitiveScalar(semantic_vocabulary::ScalarType::Integer(integer))
                        if integer.sign() == IntegerSign::Unsigned && integer.bits() == Some(lane_bits)
                )
                && geometry.shape(structural_type).ok()?.byte_size == 16,
        )
    };
    shape() == Some(true)
}

pub(crate) fn emit(
    source: &NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    if is_f32x8_op(&row.kind) {
        return emit_f32x8(source, row, builder);
    }
    if is_int256_op(&row.kind) {
        return emit_int256(source, row, builder);
    }
    let geometry = source.geometry();
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let (result, input_specs, kind, key): (
        &terminal_psi::StructuralOperationResult,
        Vec<(&terminal_psi::StructuralArgument, u32)>,
        SelectedInstructionKind,
        register_model::RegisterConstraintKey,
    ) = match &row.kind {
        LegalizedScalarInstructionKind::PackedIntegerBinary {
            result,
            operation,
            left,
            right,
        } => {
            terminal_semantics::packed_integer_array_type(
                geometry.iter(),
                result.structural_type,
                *operation,
                PackedArrayRole::Result,
            )
            .ok_or_else(invalid)?;
            let (kind, key) = match operation {
                PackedIntegerBinaryOperation::WrappingAddI16x8 => (
                    SelectedInstructionKind::PackedAddI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_add_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::WrappingSubI16x8 => (
                    SelectedInstructionKind::PackedSubI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_sub_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::ShuffleI16x8 { lanes } => {
                    if PackedShuffleFastPattern::from_lanes(*lanes).is_some() {
                        (
                            SelectedInstructionKind::PackedShuffleI16x8 { lanes: *lanes },
                            builder
                                .constraints
                                .keys
                                .packed_shuffle_i16x8
                                .ok_or_else(invalid)?,
                        )
                    } else {
                        (
                            SelectedInstructionKind::PackedShuffleGeneralI16x8 { lanes: *lanes },
                            builder
                                .constraints
                                .keys
                                .packed_shuffle_general_i16x8
                                .ok_or_else(invalid)?,
                        )
                    }
                }
                PackedIntegerBinaryOperation::WrappingAddU8x16 => (
                    SelectedInstructionKind::PackedAddU8x16,
                    builder
                        .constraints
                        .keys
                        .packed_add_u8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::MinI16x8 => (
                    SelectedInstructionKind::PackedMinI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_min_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::CmpGtI16x8 => (
                    SelectedInstructionKind::PackedCmpGtI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_cmpgt_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::BitAndI16x8 => (
                    SelectedInstructionKind::PackedBitAndI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_bit_and_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::BitAndNotI16x8 => (
                    SelectedInstructionKind::PackedBitAndNotI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_bit_andnot_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::WrappingAddU32x4 => (
                    SelectedInstructionKind::PackedAddU32x4,
                    builder
                        .constraints
                        .keys
                        .packed_add_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::UdotU8x16ToU32x4 => (
                    SelectedInstructionKind::PackedUdotU8x16ToU32x4,
                    builder
                        .constraints
                        .keys
                        .packed_udot_u8x16_to_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::BitXorU64x2 => (
                    SelectedInstructionKind::PackedBitXorU64x2,
                    builder
                        .constraints
                        .keys
                        .packed_bit_xor_u64x2
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::ClmulStepU64x2 => (
                    SelectedInstructionKind::PackedClmulStepU64x2,
                    builder
                        .constraints
                        .keys
                        .packed_clmul_step_u64x2
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::AbsDiffI16x8 => (
                    SelectedInstructionKind::PackedAbsDiffI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_abs_diff_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::WrappingMulI16x8 => (
                    SelectedInstructionKind::PackedMulI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_mul_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::MulHighI16x8 => (
                    SelectedInstructionKind::PackedMulHighI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_mul_high_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::MulHighRoundScaleI16x8 => (
                    SelectedInstructionKind::PackedMulHighRoundScaleI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_mul_high_round_scale_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::WrappingAddU64x2 => (
                    SelectedInstructionKind::PackedAddU64x2,
                    builder
                        .constraints
                        .keys
                        .packed_add_u64x2
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::WrappingSubU64x2 => (
                    SelectedInstructionKind::PackedSubU64x2,
                    builder
                        .constraints
                        .keys
                        .packed_sub_u64x2
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::MaxI16x8 => (
                    SelectedInstructionKind::PackedMaxI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_max_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::CmpEqI16x8 => (
                    SelectedInstructionKind::PackedCmpEqI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_cmpeq_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::SaturatingAddU8x16 => (
                    SelectedInstructionKind::PackedSaturatingAddU8x16,
                    builder
                        .constraints
                        .keys
                        .packed_saturating_add_u8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::SaturatingSubU8x16 => (
                    SelectedInstructionKind::PackedSaturatingSubU8x16,
                    builder
                        .constraints
                        .keys
                        .packed_saturating_sub_u8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::SaturatingAddI8x16 => (
                    SelectedInstructionKind::PackedSaturatingAddI8x16,
                    builder
                        .constraints
                        .keys
                        .packed_saturating_add_i8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::SaturatingSubI8x16 => (
                    SelectedInstructionKind::PackedSaturatingSubI8x16,
                    builder
                        .constraints
                        .keys
                        .packed_saturating_sub_i8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::SaturatingAddI16x8 => (
                    SelectedInstructionKind::PackedSaturatingAddI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_saturating_add_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::SaturatingSubI16x8 => (
                    SelectedInstructionKind::PackedSaturatingSubI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_saturating_sub_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::SaturatingAddU16x8 => (
                    SelectedInstructionKind::PackedSaturatingAddU16x8,
                    builder
                        .constraints
                        .keys
                        .packed_saturating_add_u16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::SaturatingSubU16x8 => (
                    SelectedInstructionKind::PackedSaturatingSubU16x8,
                    builder
                        .constraints
                        .keys
                        .packed_saturating_sub_u16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::MinI8x16 => (
                    SelectedInstructionKind::PackedMinI8x16,
                    builder
                        .constraints
                        .keys
                        .packed_min_i8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::MaxI8x16 => (
                    SelectedInstructionKind::PackedMaxI8x16,
                    builder
                        .constraints
                        .keys
                        .packed_max_i8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::MinU16x8 => (
                    SelectedInstructionKind::PackedMinU16x8,
                    builder
                        .constraints
                        .keys
                        .packed_min_u16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::MaxU16x8 => (
                    SelectedInstructionKind::PackedMaxU16x8,
                    builder
                        .constraints
                        .keys
                        .packed_max_u16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::MinI32x4 => (
                    SelectedInstructionKind::PackedMinI32x4,
                    builder
                        .constraints
                        .keys
                        .packed_min_i32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::MaxI32x4 => (
                    SelectedInstructionKind::PackedMaxI32x4,
                    builder
                        .constraints
                        .keys
                        .packed_max_i32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::MinU32x4 => (
                    SelectedInstructionKind::PackedMinU32x4,
                    builder
                        .constraints
                        .keys
                        .packed_min_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::MaxU32x4 => (
                    SelectedInstructionKind::PackedMaxU32x4,
                    builder
                        .constraints
                        .keys
                        .packed_max_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::AvgU8x16 | PackedIntegerBinaryOperation::AvgU8x8 => (
                    SelectedInstructionKind::PackedAvgU8x16,
                    builder
                        .constraints
                        .keys
                        .packed_avg_u8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::AvgU16x8 => (
                    SelectedInstructionKind::PackedAvgU16x8,
                    builder
                        .constraints
                        .keys
                        .packed_avg_u16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::MulHighU16x8 => (
                    SelectedInstructionKind::PackedMulHighU16x8,
                    builder
                        .constraints
                        .keys
                        .packed_mul_high_u16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::MulAddWordsToI32x4 => (
                    SelectedInstructionKind::PackedMulAddWordsToI32x4,
                    builder
                        .constraints
                        .keys
                        .packed_mul_add_words_to_i32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::MulAddBytesU8x16I8x16SaturatingToI16x8 => (
                    SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_mul_add_words_to_i32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::CmpEqU64x2 => (
                    SelectedInstructionKind::PackedCmpEqU64x2,
                    builder
                        .constraints
                        .keys
                        .packed_cmpeq_u64x2
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::CmpGtI64x2 => (
                    SelectedInstructionKind::PackedCmpGtI64x2,
                    builder
                        .constraints
                        .keys
                        .packed_cmpgt_i64x2
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::ShuffleBytesU8x16 => (
                    SelectedInstructionKind::PackedTblU8x16,
                    builder
                        .constraints
                        .keys
                        .packed_tbl_u8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::AlignRightBytesU8x16 { count } => (
                    SelectedInstructionKind::PackedAlignRightBytesU8x16 { count: *count },
                    builder
                        .constraints
                        .keys
                        .packed_align_right_bytes_u8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::BitOrU8x16 => (
                    SelectedInstructionKind::PackedBitOrU8x16,
                    builder
                        .constraints
                        .keys
                        .packed_bit_or_u8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::CmpEqU8x16 => (
                    SelectedInstructionKind::PackedCmpEqU8x16,
                    builder
                        .constraints
                        .keys
                        .packed_cmpeq_u8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::CmpGtI8x16 => (
                    SelectedInstructionKind::PackedCmpGtI8x16,
                    builder
                        .constraints
                        .keys
                        .packed_cmpgt_i8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::BitAndU8x16 => (
                    SelectedInstructionKind::PackedBitAndU8x16,
                    builder
                        .constraints
                        .keys
                        .packed_bit_and_u8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::BitAndU32x4
                | PackedIntegerBinaryOperation::BitAndI32x4
                | PackedIntegerBinaryOperation::BitAndU16x8
                | PackedIntegerBinaryOperation::BitAndI8x16 => (
                    SelectedInstructionKind::PackedBitAndU32x4,
                    builder
                        .constraints
                        .keys
                        .packed_bit_and_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::BitAndNotU32x4
                | PackedIntegerBinaryOperation::BitAndNotI32x4
                | PackedIntegerBinaryOperation::BitAndNotU16x8
                | PackedIntegerBinaryOperation::BitAndNotI8x16
                | PackedIntegerBinaryOperation::BitAndNotU8x16 => (
                    SelectedInstructionKind::PackedBitAndNotU32x4,
                    builder
                        .constraints
                        .keys
                        .packed_bit_andnot_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::BitXorU32x4
                | PackedIntegerBinaryOperation::BitXorI32x4
                | PackedIntegerBinaryOperation::BitXorI16x8
                | PackedIntegerBinaryOperation::BitXorU16x8
                | PackedIntegerBinaryOperation::BitXorI8x16 => (
                    SelectedInstructionKind::PackedBitXorU32x4,
                    builder
                        .constraints
                        .keys
                        .packed_bit_xor_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::BitOrU32x4
                | PackedIntegerBinaryOperation::BitOrI32x4
                | PackedIntegerBinaryOperation::BitOrI16x8
                | PackedIntegerBinaryOperation::BitOrU16x8
                | PackedIntegerBinaryOperation::BitOrI8x16 => (
                    SelectedInstructionKind::PackedBitOrU32x4,
                    builder
                        .constraints
                        .keys
                        .packed_bit_or_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::WrappingSubU8x16 => (
                    SelectedInstructionKind::PackedSubU8x16,
                    builder
                        .constraints
                        .keys
                        .packed_sub_u8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::MinU8x16 => (
                    SelectedInstructionKind::PackedMinU8x16,
                    builder
                        .constraints
                        .keys
                        .packed_min_u8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::MaxU8x16 => (
                    SelectedInstructionKind::PackedMaxU8x16,
                    builder
                        .constraints
                        .keys
                        .packed_max_u8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::CmpEqU32x4 => (
                    SelectedInstructionKind::PackedCmpEqU32x4,
                    builder
                        .constraints
                        .keys
                        .packed_cmpeq_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::CmpGtI32x4 => (
                    SelectedInstructionKind::PackedCmpGtI32x4,
                    builder
                        .constraints
                        .keys
                        .packed_cmpgt_i32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::UnpackLowBytesU8x16 => (
                    SelectedInstructionKind::PackedUnpackLowBytesU8x16Reg,
                    builder
                        .constraints
                        .keys
                        .packed_add_u8x16_reg
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::UnpackHighBytesU8x16 => (
                    SelectedInstructionKind::PackedUnpackHighBytesU8x16Reg,
                    builder
                        .constraints
                        .keys
                        .packed_add_u8x16_reg
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::UnpackLowWordsU8x16 => (
                    SelectedInstructionKind::PackedShuffleI16x8 {
                        lanes: [0, 8, 1, 9, 2, 10, 3, 11],
                    },
                    builder
                        .constraints
                        .keys
                        .packed_shuffle_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::UnpackHighWordsU8x16 => (
                    SelectedInstructionKind::PackedShuffleI16x8 {
                        lanes: [4, 12, 5, 13, 6, 14, 7, 15],
                    },
                    builder
                        .constraints
                        .keys
                        .packed_shuffle_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4
                | PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4
                | PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16 => (
                    SelectedInstructionKind::PackedShuffleI16x8 {
                        lanes: [0, 1, 8, 9, 2, 3, 10, 11],
                    },
                    builder
                        .constraints
                        .keys
                        .packed_shuffle_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16 => (
                    SelectedInstructionKind::PackedShuffleI16x8 {
                        lanes: [4, 5, 12, 13, 6, 7, 14, 15],
                    },
                    builder
                        .constraints
                        .keys
                        .packed_shuffle_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4
                | PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4
                | PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16 => (
                    SelectedInstructionKind::PackedShuffleI16x8 {
                        lanes: [0, 1, 2, 3, 8, 9, 10, 11],
                    },
                    builder
                        .constraints
                        .keys
                        .packed_shuffle_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16 => (
                    SelectedInstructionKind::PackedShuffleI16x8 {
                        lanes: [4, 5, 6, 7, 12, 13, 14, 15],
                    },
                    builder
                        .constraints
                        .keys
                        .packed_shuffle_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::WrappingAddI32x4 => (
                    SelectedInstructionKind::PackedAddU32x4,
                    builder
                        .constraints
                        .keys
                        .packed_add_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::WrappingMulI32x4 => (
                    SelectedInstructionKind::PackedMulI32x4,
                    builder
                        .constraints
                        .keys
                        .packed_mul_i32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::WrappingSubI32x4
                | PackedIntegerBinaryOperation::WrappingSubU32x4 => (
                    SelectedInstructionKind::PackedSubI32x4,
                    builder
                        .constraints
                        .keys
                        .packed_sub_i32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating => (
                    SelectedInstructionKind::PackedPackI32x4PairToI16x8Saturating,
                    builder
                        .constraints
                        .keys
                        .packed_pack_i32x4_pair_to_i16x8_saturating
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::ConcatU8x8 => (
                    SelectedInstructionKind::PackedConcatU8x8,
                    builder
                        .constraints
                        .keys
                        .packed_concat_u8x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8 => (
                    SelectedInstructionKind::PackedWidenAddU8x8ToI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_concat_u8x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8 => (
                    SelectedInstructionKind::PackedWidenAddLowU8x16ToI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_concat_u8x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8 => (
                    SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_concat_u8x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8 => (
                    SelectedInstructionKind::PackedWidenMulU8x8ToU16x8Reg,
                    builder
                        .constraints
                        .keys
                        .packed_abs_diff_i16x8_reg
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::CmpGeU16x8 => (
                    SelectedInstructionKind::PackedCmpGeU16x8Reg,
                    builder
                        .constraints
                        .keys
                        .packed_abs_diff_i16x8_reg
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::CmpGtU16x8 => (
                    SelectedInstructionKind::PackedCmpGtU16x8Reg,
                    builder
                        .constraints
                        .keys
                        .packed_abs_diff_i16x8_reg
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::SubHalvingU16x8 => (
                    SelectedInstructionKind::PackedSubHalvingU16x8Reg,
                    builder
                        .constraints
                        .keys
                        .packed_abs_diff_i16x8_reg
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::ShiftLanesI16x8 => (
                    SelectedInstructionKind::PackedShiftLanesI16x8Reg,
                    builder
                        .constraints
                        .keys
                        .packed_shift_lanes_i16x8_reg
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::ShiftLanesU16x8 => (
                    SelectedInstructionKind::PackedShiftLanesU16x8Reg,
                    builder
                        .constraints
                        .keys
                        .packed_shift_lanes_i16x8_reg
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating => (
                    SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16Saturating,
                    builder
                        .constraints
                        .keys
                        .packed_narrow_pair_i16x8_to_u8x16_saturating
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::WrappingAddI16x16
                | PackedIntegerBinaryOperation::WrappingSubI16x16
                | PackedIntegerBinaryOperation::MulAddWordsI16x16ToI32x8
                | PackedIntegerBinaryOperation::WrappingAddI32x8
                | PackedIntegerBinaryOperation::WrappingSubI32x8
                | PackedIntegerBinaryOperation::WrappingMulI32x8
                | PackedIntegerBinaryOperation::PackI32x8PairToI16x16Saturating
                | PackedIntegerBinaryOperation::NarrowPairI16x16ToU8x32Saturating
                | PackedIntegerBinaryOperation::WrappingAddU8x32
                | PackedIntegerBinaryOperation::WrappingSubU8x32
                | PackedIntegerBinaryOperation::SaturatingAddU8x32
                | PackedIntegerBinaryOperation::SaturatingAddI8x32
                | PackedIntegerBinaryOperation::WrappingAddU16x16
                | PackedIntegerBinaryOperation::WrappingSubU16x16
                | PackedIntegerBinaryOperation::WrappingMulU16x16
                | PackedIntegerBinaryOperation::SaturatingAddU16x16
                | PackedIntegerBinaryOperation::SaturatingSubU16x16
                | PackedIntegerBinaryOperation::MinU16x16
                | PackedIntegerBinaryOperation::MaxU16x16
                | PackedIntegerBinaryOperation::CmpEqU16x16
                | PackedIntegerBinaryOperation::BitAndU16x16
                | PackedIntegerBinaryOperation::BitOrU16x16
                | PackedIntegerBinaryOperation::BitXorU16x16
                | PackedIntegerBinaryOperation::WrappingAddI64x4
                | PackedIntegerBinaryOperation::WrappingSubI64x4
                | PackedIntegerBinaryOperation::CmpEqI64x4
                | PackedIntegerBinaryOperation::CmpGtI64x4
                | PackedIntegerBinaryOperation::BitAndI64x4
                | PackedIntegerBinaryOperation::BitOrI64x4
                | PackedIntegerBinaryOperation::BitXorI64x4
                | PackedIntegerBinaryOperation::WrappingAddU16x32
                | PackedIntegerBinaryOperation::WrappingSubU16x32
                | PackedIntegerBinaryOperation::WrappingMulU16x32
                | PackedIntegerBinaryOperation::SaturatingAddU16x32
                | PackedIntegerBinaryOperation::SaturatingSubU16x32
                | PackedIntegerBinaryOperation::MinU16x32
                | PackedIntegerBinaryOperation::MaxU16x32
                | PackedIntegerBinaryOperation::BitAndU16x32
                | PackedIntegerBinaryOperation::BitOrU16x32
                | PackedIntegerBinaryOperation::BitXorU16x32
                | PackedIntegerBinaryOperation::WrappingAddI64x8
                | PackedIntegerBinaryOperation::WrappingSubI64x8
                | PackedIntegerBinaryOperation::BitAndI64x8
                | PackedIntegerBinaryOperation::BitOrI64x8
                | PackedIntegerBinaryOperation::BitXorI64x8
                | PackedIntegerBinaryOperation::WrappingAddI8x64
                | PackedIntegerBinaryOperation::WrappingSubI8x64
                | PackedIntegerBinaryOperation::SaturatingAddI8x64
                | PackedIntegerBinaryOperation::SaturatingSubI8x64
                | PackedIntegerBinaryOperation::MinI8x64
                | PackedIntegerBinaryOperation::MaxI8x64
                | PackedIntegerBinaryOperation::BitAndI8x64
                | PackedIntegerBinaryOperation::BitOrI8x64
                | PackedIntegerBinaryOperation::BitXorI8x64
                | PackedIntegerBinaryOperation::SaturatingSubI8x32
                | PackedIntegerBinaryOperation::MinI8x32
                | PackedIntegerBinaryOperation::MaxI8x32
                | PackedIntegerBinaryOperation::CmpGtI8x32
                | PackedIntegerBinaryOperation::BitAndNotU8x32
                | PackedIntegerBinaryOperation::SaturatingSubU8x32
                | PackedIntegerBinaryOperation::BitXorU8x32
                | PackedIntegerBinaryOperation::BitAndU8x32
                | PackedIntegerBinaryOperation::BitOrU8x32
                | PackedIntegerBinaryOperation::MinU8x32
                | PackedIntegerBinaryOperation::ShuffleBytesU8x32
                | PackedIntegerBinaryOperation::MaxU8x32
                | PackedIntegerBinaryOperation::EqualU8x32
                | PackedIntegerBinaryOperation::UnpackLowWordsInLanesI16x16
                | PackedIntegerBinaryOperation::UnpackHighWordsInLanesI16x16
                | PackedIntegerBinaryOperation::PackI32x8PairInLanesToI16x16Saturating
                | PackedIntegerBinaryOperation::UnpackLowDoublewordsInLanesI16x16
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsInLanesI16x16
                | PackedIntegerBinaryOperation::UnpackLowQuadwordsInLanesI16x16
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsInLanesI16x16
                | PackedIntegerBinaryOperation::NarrowPairInLanesI16x16ToU8x32Saturating
                | PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16
                | PackedIntegerBinaryOperation::ConcatPairU8x16ToU8x32
                | PackedIntegerBinaryOperation::ConcatPairI16x8ToI16x16
                | PackedIntegerBinaryOperation::ConcatPairI32x4ToI32x8
                | PackedIntegerBinaryOperation::WrappingMulI16x16
                | PackedIntegerBinaryOperation::MulHighI16x16
                | PackedIntegerBinaryOperation::MulHighRoundScaleI16x16
                | PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16
                | PackedIntegerBinaryOperation::AlignRightBytesU8x32 { .. }
                | PackedIntegerBinaryOperation::Permute2x128I16x16 { .. }
                | PackedIntegerBinaryOperation::UnpackLowDwordsInLanesI32x8
                | PackedIntegerBinaryOperation::UnpackHighDwordsInLanesI32x8
                | PackedIntegerBinaryOperation::UnpackLowBytesInLanesU8x32
                | PackedIntegerBinaryOperation::UnpackHighBytesInLanesU8x32
                | PackedIntegerBinaryOperation::UnpackLowWordsInLanesU8x32
                | PackedIntegerBinaryOperation::UnpackHighWordsInLanesU8x32
                | PackedIntegerBinaryOperation::MinI32x8
                | PackedIntegerBinaryOperation::MaxI32x8
                | PackedIntegerBinaryOperation::BitAndI32x8
                | PackedIntegerBinaryOperation::BitOrI32x8
                | PackedIntegerBinaryOperation::PermuteVarI32x8
                | PackedIntegerBinaryOperation::MinI16x16
                | PackedIntegerBinaryOperation::MaxI16x16
                | PackedIntegerBinaryOperation::BitOrI16x16
                | PackedIntegerBinaryOperation::CmpGtI16x16
                | PackedIntegerBinaryOperation::BitAndI16x16
                | PackedIntegerBinaryOperation::BitAndNotI16x16
                | PackedIntegerBinaryOperation::AbsDiffI16x16 => {
                    unreachable!("handled by emit_int256")
                }
            };
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
            )]
            let (left_bytes, right_bytes) = match operation {
                PackedIntegerBinaryOperation::ConcatU8x8
                | PackedIntegerBinaryOperation::AvgU8x8
                | PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8
                | PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8 => (8, 8),
                _ => (16, 16),
            };
            (
                result,
                vec![(left, left_bytes), (right, right_bytes)],
                kind,
                key,
            )
        }
        LegalizedScalarInstructionKind::PackedIntegerUnary {
            result,
            operation,
            source: arg,
        } => {
            terminal_semantics::packed_integer_unary_array_type(
                geometry.iter(),
                result.structural_type,
                *operation,
                PackedArrayRole::Result,
            )
            .ok_or_else(invalid)?;
            let (input_bytes, kind, key) = match operation {
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { count } => (
                    16,
                    SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { count: *count },
                    builder
                        .constraints
                        .keys
                        .packed_shift_right_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::WidenU8x8ToI16x8 => (
                    8,
                    SelectedInstructionKind::PackedWidenU8x8ToI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_widen_u8x8_to_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating => (
                    16,
                    SelectedInstructionKind::PackedNarrowI16x8ToU8x8Saturating,
                    builder
                        .constraints
                        .keys
                        .packed_narrow_i16x8_to_u8x8_saturating
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::LoadI16x4ZeroExtend => (
                    8,
                    SelectedInstructionKind::PackedLoadI16x4ZeroExtend,
                    builder
                        .constraints
                        .keys
                        .packed_load_i16x4_zero_extend
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::WidenU8x4ToI16x8 => (
                    4,
                    SelectedInstructionKind::PackedWidenU8x4ToI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_widen_u8x4_to_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating => (
                    16,
                    SelectedInstructionKind::PackedNarrowI16x8ToU8x4Saturating,
                    builder
                        .constraints
                        .keys
                        .packed_narrow_i16x8_to_u8x4_saturating
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::AbsI16x8 => (
                    16,
                    SelectedInstructionKind::PackedAbsI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_abs_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::AbsI8x16 => (
                    16,
                    SelectedInstructionKind::PackedAbsI8x16,
                    builder
                        .constraints
                        .keys
                        .packed_abs_i8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::AbsI32x4 => (
                    16,
                    SelectedInstructionKind::PackedAbsI32x4,
                    builder
                        .constraints
                        .keys
                        .packed_abs_i32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { count } => (
                    16,
                    SelectedInstructionKind::PackedShiftRightArithmeticI32x4 { count: *count },
                    builder
                        .constraints
                        .keys
                        .packed_shift_right_i32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::ShiftLeftU32x4 { count }
                | PackedIntegerUnaryOperation::ShiftLeftI32x4 { count } => (
                    16,
                    SelectedInstructionKind::PackedShiftLeftU32x4 { count: *count },
                    builder
                        .constraints
                        .keys
                        .packed_shift_left_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { count }
                | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { count } => (
                    16,
                    SelectedInstructionKind::PackedShiftRightLogicalU32x4 { count: *count },
                    builder
                        .constraints
                        .keys
                        .packed_shift_right_logical_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating {
                    count,
                } => (
                    16,
                    SelectedInstructionKind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg {
                        count: *count,
                    },
                    builder
                        .constraints
                        .keys
                        .packed_convert_f32x4_to_i32x4_saturating_reg
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating {
                    count,
                } => (
                    16,
                    SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                        count: *count,
                    },
                    builder
                        .constraints
                        .keys
                        .packed_convert_f32x4_to_i32x4_saturating_reg
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::ShiftLeftI16x8 { count } => (
                    16,
                    SelectedInstructionKind::PackedShiftLeftI16x8 { count: *count },
                    builder
                        .constraints
                        .keys
                        .packed_shift_left_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { count } => (
                    16,
                    SelectedInstructionKind::PackedShiftRightLogicalI16x8 { count: *count },
                    builder
                        .constraints
                        .keys
                        .packed_shift_right_logical_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::ShiftLeftU64x2 { count } => (
                    16,
                    SelectedInstructionKind::PackedShiftLeftU64x2 { count: *count },
                    builder
                        .constraints
                        .keys
                        .packed_shift_left_u64x2
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { count } => (
                    16,
                    SelectedInstructionKind::PackedShiftRightLogicalU64x2 { count: *count },
                    builder
                        .constraints
                        .keys
                        .packed_shift_right_logical_u64x2
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { count } => (
                    16,
                    SelectedInstructionKind::PackedShiftLeftBytesU8x16 { count: *count },
                    builder
                        .constraints
                        .keys
                        .packed_shift_left_bytes_u8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { count } => (
                    16,
                    SelectedInstructionKind::PackedShiftRightBytesU8x16 { count: *count },
                    builder
                        .constraints
                        .keys
                        .packed_shift_right_bytes_u8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::ShuffleU32x4 { control } => (
                    16,
                    SelectedInstructionKind::PackedShuffleU32x4 { control: *control },
                    builder
                        .constraints
                        .keys
                        .packed_shuffle_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::WidenI16x4ToI32x4 => (
                    8,
                    SelectedInstructionKind::PackedWidenI16x4ToI32x4,
                    builder
                        .constraints
                        .keys
                        .packed_widen_i16x4_to_i32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating => (
                    16,
                    SelectedInstructionKind::PackedNarrowI32x4ToI16x4Saturating,
                    builder
                        .constraints
                        .keys
                        .packed_narrow_i32x4_to_i16x4_saturating
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::Deinterleave3U8x16 => (
                    48,
                    SelectedInstructionKind::PackedDeinterleave3U8x16,
                    builder
                        .constraints
                        .keys
                        .packed_deinterleave3_u8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::Interleave3U8x16 => (
                    48,
                    SelectedInstructionKind::PackedInterleave3U8x16,
                    builder
                        .constraints
                        .keys
                        .packed_interleave3_u8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::Deinterleave4U8x16 => (
                    64,
                    SelectedInstructionKind::PackedDeinterleave4U8x16,
                    builder
                        .constraints
                        .keys
                        .packed_deinterleave4_u8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::Interleave4U8x16 => (
                    64,
                    SelectedInstructionKind::PackedInterleave4U8x16,
                    builder
                        .constraints
                        .keys
                        .packed_interleave4_u8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::Interleave4U8x8 => (
                    32,
                    SelectedInstructionKind::PackedInterleave4U8x8,
                    builder
                        .constraints
                        .keys
                        .packed_interleave4_u8x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 => (
                    4,
                    SelectedInstructionKind::PackedWidenDupU8x4ToI16x8,
                    builder
                        .constraints
                        .keys
                        .packed_widen_dup_u8x4_to_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { count } => (
                    16,
                    SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4 {
                        count: *count,
                    },
                    builder
                        .constraints
                        .keys
                        .packed_rounding_shift_right_i32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 => (
                    16,
                    SelectedInstructionKind::PackedWidenLowI16x8ToI32x4,
                    builder
                        .constraints
                        .keys
                        .packed_widen_low_i16x8_to_i32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 => (
                    16,
                    SelectedInstructionKind::PackedWidenHighI16x8ToI32x4,
                    builder
                        .constraints
                        .keys
                        .packed_widen_high_i16x8_to_i32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::MovemaskU8x16 => (
                    16,
                    SelectedInstructionKind::PackedMovemaskU8x16,
                    builder
                        .constraints
                        .keys
                        .packed_movemask_u8x16
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::MovemaskU32x4 => (
                    16,
                    SelectedInstructionKind::PackedMovemaskU32x4,
                    builder
                        .constraints
                        .keys
                        .packed_movemask_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::MovemaskU64x2 => (
                    16,
                    SelectedInstructionKind::PackedMovemaskU64x2,
                    builder
                        .constraints
                        .keys
                        .packed_movemask_u64x2
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::LoadLeU32x4 => (
                    16,
                    SelectedInstructionKind::PackedBitOrU32x4,
                    builder
                        .constraints
                        .keys
                        .packed_bit_or_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::LoadLeI16x8
                | PackedIntegerUnaryOperation::StoreLeI16x8
                | PackedIntegerUnaryOperation::LoadLeU16x8
                | PackedIntegerUnaryOperation::StoreLeU16x8
                | PackedIntegerUnaryOperation::LoadLeI32x4
                | PackedIntegerUnaryOperation::StoreLeI32x4
                | PackedIntegerUnaryOperation::StoreLeU32x4
                | PackedIntegerUnaryOperation::CastU16x8ToI16x8
                | PackedIntegerUnaryOperation::CastI16x8ToU16x8
                | PackedIntegerUnaryOperation::CastU32x4ToI32x4
                | PackedIntegerUnaryOperation::CastI32x4ToU32x4
                | PackedIntegerUnaryOperation::CastU64x2ToU8x16
                | PackedIntegerUnaryOperation::CastU8x16ToU64x2 => (
                    16,
                    SelectedInstructionKind::PackedCopy128Reg,
                    builder
                        .constraints
                        .keys
                        .packed_copy_128_reg
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::ReduceAddU8x16
                | PackedIntegerUnaryOperation::ReduceMinU8x16
                | PackedIntegerUnaryOperation::ReduceMaxU8x16
                | PackedIntegerUnaryOperation::ReduceAddI16x8
                | PackedIntegerUnaryOperation::ReduceMinI16x8
                | PackedIntegerUnaryOperation::ReduceMaxI16x8
                | PackedIntegerUnaryOperation::ReduceMinU16x8
                | PackedIntegerUnaryOperation::ReduceMaxU16x8
                | PackedIntegerUnaryOperation::ReduceAddI32x4
                | PackedIntegerUnaryOperation::ReduceMinI32x4
                | PackedIntegerUnaryOperation::ReduceMaxI32x4
                | PackedIntegerUnaryOperation::ReduceMinU32x4
                | PackedIntegerUnaryOperation::ReduceMaxU32x4 => (
                    16,
                    SelectedInstructionKind::PackedReduceIntReg {
                        op: packed_int_reduce_op(*operation).ok_or_else(invalid)?,
                    },
                    builder
                        .constraints
                        .keys
                        .packed_reduce_int_reg
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { .. }
                | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { .. }
                | PackedIntegerUnaryOperation::WidenU8x16ToI16x16
                | PackedIntegerUnaryOperation::WidenI16x8ToI32x8
                | PackedIntegerUnaryOperation::WidenU8x8ToI32x8
                | PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16
                | PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16
                | PackedIntegerUnaryOperation::LowHalfU8x32
                | PackedIntegerUnaryOperation::HighHalfU8x32
                | PackedIntegerUnaryOperation::LowHalfI16x16
                | PackedIntegerUnaryOperation::HighHalfI16x16
                | PackedIntegerUnaryOperation::LowHalfI32x8
                | PackedIntegerUnaryOperation::HighHalfI32x8
                | PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { .. }
                | PackedIntegerUnaryOperation::LoadLeI32x8
                | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32
                | PackedIntegerUnaryOperation::ShiftLeftI16x16 { .. }
                | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32
                | PackedIntegerUnaryOperation::AbsI8x32
                | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32
                | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 => {
                    unreachable!("handled by emit_int256")
                }
            };
            let inputs = if matches!(operation, PackedIntegerUnaryOperation::LoadLeU32x4) {
                vec![(arg, input_bytes), (arg, input_bytes)]
            } else {
                vec![(arg, input_bytes)]
            };
            (result, inputs, kind, key)
        }
        LegalizedScalarInstructionKind::PackedFloatBinary {
            result,
            operation,
            left,
            right,
        } => {
            terminal_semantics::packed_float_binary_operand_type(
                geometry.iter(),
                result.structural_type,
                *operation,
                terminal_semantics::PackedFloatRole::Result,
            )
            .ok_or_else(invalid)?;
            let (kind, key, (left_bytes, right_bytes)) = match operation {
                semantic_vocabulary::PackedFloatBinaryOperation::AddF32x4 => (
                    SelectedInstructionKind::PackedAddF32x4,
                    builder
                        .constraints
                        .keys
                        .packed_add_f32x4
                        .ok_or_else(invalid)?,
                    (16, 16),
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::SubF32x4 => (
                    SelectedInstructionKind::PackedSubF32x4,
                    builder
                        .constraints
                        .keys
                        .packed_sub_f32x4
                        .ok_or_else(invalid)?,
                    (16, 16),
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::MulF32x4 => (
                    SelectedInstructionKind::PackedMulF32x4,
                    builder
                        .constraints
                        .keys
                        .packed_mul_f32x4
                        .ok_or_else(invalid)?,
                    (16, 16),
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::DivF32x4 => (
                    SelectedInstructionKind::PackedDivF32x4,
                    builder
                        .constraints
                        .keys
                        .packed_div_f32x4
                        .ok_or_else(invalid)?,
                    (16, 16),
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::AddF64x2 => (
                    SelectedInstructionKind::PackedAddF64x2,
                    builder
                        .constraints
                        .keys
                        .packed_add_f64x2
                        .ok_or_else(invalid)?,
                    (16, 16),
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::SubF64x2 => (
                    SelectedInstructionKind::PackedSubF64x2,
                    builder
                        .constraints
                        .keys
                        .packed_sub_f64x2
                        .ok_or_else(invalid)?,
                    (16, 16),
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::MulF64x2 => (
                    SelectedInstructionKind::PackedMulF64x2,
                    builder
                        .constraints
                        .keys
                        .packed_mul_f64x2
                        .ok_or_else(invalid)?,
                    (16, 16),
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::DivF64x2 => (
                    SelectedInstructionKind::PackedDivF64x2,
                    builder
                        .constraints
                        .keys
                        .packed_div_f64x2
                        .ok_or_else(invalid)?,
                    (16, 16),
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::MinF32x4 => (
                    SelectedInstructionKind::PackedMinF32x4,
                    builder
                        .constraints
                        .keys
                        .packed_min_f32x4
                        .ok_or_else(invalid)?,
                    (16, 16),
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::MaxF32x4 => (
                    SelectedInstructionKind::PackedMaxF32x4,
                    builder
                        .constraints
                        .keys
                        .packed_max_f32x4
                        .ok_or_else(invalid)?,
                    (16, 16),
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::MinF64x2 => (
                    SelectedInstructionKind::PackedMinF64x2,
                    builder
                        .constraints
                        .keys
                        .packed_min_f64x2
                        .ok_or_else(invalid)?,
                    (16, 16),
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::MaxF64x2 => (
                    SelectedInstructionKind::PackedMaxF64x2,
                    builder
                        .constraints
                        .keys
                        .packed_max_f64x2
                        .ok_or_else(invalid)?,
                    (16, 16),
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::CmpEqF32x4 => (
                    SelectedInstructionKind::PackedCmpEqF32x4,
                    builder
                        .constraints
                        .keys
                        .packed_cmpeq_f32x4
                        .ok_or_else(invalid)?,
                    (16, 16),
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::CmpLtF32x4 => (
                    SelectedInstructionKind::PackedCmpLtF32x4,
                    builder
                        .constraints
                        .keys
                        .packed_cmplt_f32x4
                        .ok_or_else(invalid)?,
                    (16, 16),
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::CmpLeF32x4 => (
                    SelectedInstructionKind::PackedCmpLeF32x4,
                    builder
                        .constraints
                        .keys
                        .packed_cmple_f32x4
                        .ok_or_else(invalid)?,
                    (16, 16),
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::CmpEqF64x2 => (
                    SelectedInstructionKind::PackedCmpEqF64x2,
                    builder
                        .constraints
                        .keys
                        .packed_cmpeq_f64x2
                        .ok_or_else(invalid)?,
                    (16, 16),
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::CmpLtF64x2 => (
                    SelectedInstructionKind::PackedCmpLtF64x2,
                    builder
                        .constraints
                        .keys
                        .packed_cmplt_f64x2
                        .ok_or_else(invalid)?,
                    (16, 16),
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::CmpLeF64x2 => (
                    SelectedInstructionKind::PackedCmpLeF64x2,
                    builder
                        .constraints
                        .keys
                        .packed_cmple_f64x2
                        .ok_or_else(invalid)?,
                    (16, 16),
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::AddF32x16
                | semantic_vocabulary::PackedFloatBinaryOperation::MulF32x16
                | semantic_vocabulary::PackedFloatBinaryOperation::AddF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::SubF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::MulF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::MinF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::MaxF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::CmpEqF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::CmpLtF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::CmpLeF32x8 => {
                    unreachable!("handled by emit_f32x8")
                }
            };
            (
                result,
                vec![(left, left_bytes), (right, right_bytes)],
                kind,
                key,
            )
        }
        LegalizedScalarInstructionKind::PackedFloatUnary {
            result,
            operation,
            source: arg,
        } => {
            terminal_semantics::packed_float_unary_operand_type(
                geometry.iter(),
                result.structural_type,
                *operation,
                terminal_semantics::PackedFloatRole::Result,
            )
            .ok_or_else(invalid)?;
            let (kind, key) = match operation {
                semantic_vocabulary::PackedFloatUnaryOperation::SqrtF32x4 => (
                    SelectedInstructionKind::PackedSqrtF32x4,
                    builder
                        .constraints
                        .keys
                        .packed_sqrt_f32x4
                        .ok_or_else(invalid)?,
                ),
                semantic_vocabulary::PackedFloatUnaryOperation::NegF32x4 => (
                    SelectedInstructionKind::PackedNegF32x4,
                    builder
                        .constraints
                        .keys
                        .packed_neg_f32x4
                        .ok_or_else(invalid)?,
                ),
                semantic_vocabulary::PackedFloatUnaryOperation::ShuffleF32x4 { control } => (
                    SelectedInstructionKind::PackedShuffleU32x4 { control: *control },
                    builder
                        .constraints
                        .keys
                        .packed_shuffle_u32x4
                        .ok_or_else(invalid)?,
                ),
                semantic_vocabulary::PackedFloatUnaryOperation::SqrtF64x2 => (
                    SelectedInstructionKind::PackedSqrtF64x2,
                    builder
                        .constraints
                        .keys
                        .packed_sqrt_f64x2
                        .ok_or_else(invalid)?,
                ),
                semantic_vocabulary::PackedFloatUnaryOperation::ConvertI32x4ToF32x4 => (
                    SelectedInstructionKind::PackedConvertI32x4ToF32x4,
                    builder
                        .constraints
                        .keys
                        .packed_convert_i32x4_to_f32x4
                        .ok_or_else(invalid)?,
                ),
                semantic_vocabulary::PackedFloatUnaryOperation::ConvertF16x8ToF32x8
                | semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x8ToF16x8 => {
                    unreachable!("handled by emit_int256")
                }
                semantic_vocabulary::PackedFloatUnaryOperation::ConvertF16x4ToF32x4 => (
                    SelectedInstructionKind::PackedConvertF16x4ToF32x4Reg,
                    builder
                        .constraints
                        .keys
                        .packed_convert_f16x4_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x4ToF16x4 => (
                    SelectedInstructionKind::PackedConvertF32x4ToF16x4Reg,
                    builder
                        .constraints
                        .keys
                        .packed_convert_f16x4_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x4ToI32x4Saturating => (
                    SelectedInstructionKind::PackedConvertF32x4ToI32x4Saturating,
                    builder
                        .constraints
                        .keys
                        .packed_convert_f32x4_to_i32x4_saturating
                        .ok_or_else(invalid)?,
                ),
                semantic_vocabulary::PackedFloatUnaryOperation::AbsF32x4 => (
                    SelectedInstructionKind::PackedAbsF32x4Reg,
                    builder
                        .constraints
                        .keys
                        .packed_convert_f32x4_to_i32x4_saturating_reg
                        .ok_or_else(invalid)?,
                ),
                semantic_vocabulary::PackedFloatUnaryOperation::AbsF64x2 => (
                    SelectedInstructionKind::PackedAbsF64x2Reg,
                    builder
                        .constraints
                        .keys
                        .packed_convert_f32x4_to_i32x4_saturating_reg
                        .ok_or_else(invalid)?,
                ),
                semantic_vocabulary::PackedFloatUnaryOperation::NegF64x2 => (
                    SelectedInstructionKind::PackedNegF64x2Reg,
                    builder
                        .constraints
                        .keys
                        .packed_convert_f32x4_to_i32x4_saturating_reg
                        .ok_or_else(invalid)?,
                ),
                semantic_vocabulary::PackedFloatUnaryOperation::HsumF32x4
                | semantic_vocabulary::PackedFloatUnaryOperation::HminF32x4
                | semantic_vocabulary::PackedFloatUnaryOperation::HmaxF32x4
                | semantic_vocabulary::PackedFloatUnaryOperation::HsumF64x2
                | semantic_vocabulary::PackedFloatUnaryOperation::HminF64x2
                | semantic_vocabulary::PackedFloatUnaryOperation::HmaxF64x2 => (
                    SelectedInstructionKind::PackedReduceFloatReg {
                        op: packed_float_reduce_op(*operation).ok_or_else(invalid)?,
                    },
                    builder
                        .constraints
                        .keys
                        .packed_convert_f32x4_to_i32x4_saturating_reg
                        .ok_or_else(invalid)?,
                ),
                semantic_vocabulary::PackedFloatUnaryOperation::LoadLeF32x4
                | semantic_vocabulary::PackedFloatUnaryOperation::StoreLeF32x4
                | semantic_vocabulary::PackedFloatUnaryOperation::LoadLeF64x2
                | semantic_vocabulary::PackedFloatUnaryOperation::StoreLeF64x2 => (
                    SelectedInstructionKind::PackedCopy128Reg,
                    builder
                        .constraints
                        .keys
                        .packed_copy_128_reg
                        .ok_or_else(invalid)?,
                ),
                semantic_vocabulary::PackedFloatUnaryOperation::SplatF32x8
                | semantic_vocabulary::PackedFloatUnaryOperation::HsumF32x8
                | semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x8ToI32x8Saturating
                | semantic_vocabulary::PackedFloatUnaryOperation::ConvertI32x8ToF32x8
                | semantic_vocabulary::PackedFloatUnaryOperation::LowHalfF32x8
                | semantic_vocabulary::PackedFloatUnaryOperation::HighHalfF32x8
                | semantic_vocabulary::PackedFloatUnaryOperation::NegF32x8 => {
                    unreachable!("handled by emit_f32x8")
                }
            };
            let bytes = if *operation
                == semantic_vocabulary::PackedFloatUnaryOperation::ConvertF16x4ToF32x4
            {
                8
            } else {
                16
            };
            (result, vec![(arg, bytes)], kind, key)
        }
        LegalizedScalarInstructionKind::PackedIntegerTernary {
            result,
            operation,
            a,
            b,
            c,
        } => {
            terminal_semantics::packed_integer_ternary_array_type(
                geometry.iter(),
                result.structural_type,
                *operation,
                terminal_semantics::PackedArrayRole::Result,
            )
            .ok_or_else(invalid)?;
            let (kind, key, inputs) = match operation {
                semantic_vocabulary::PackedIntegerTernaryOperation::TableLookup2U8x16 => (
                    SelectedInstructionKind::PackedTableLookup2U8x16,
                    builder
                        .constraints
                        .keys
                        .packed_table_lookup_2_u8x16
                        .ok_or_else(invalid)?,
                    vec![(a, 16), (b, 16), (c, 16)],
                ),
                semantic_vocabulary::PackedIntegerTernaryOperation::MulAddI16x8 => (
                    SelectedInstructionKind::PackedMulAddI16x8Reg,
                    builder
                        .constraints
                        .keys
                        .packed_mul_add_i16x8_reg
                        .ok_or_else(invalid)?,
                    vec![(a, 16), (b, 16), (c, 16)],
                ),
                semantic_vocabulary::PackedIntegerTernaryOperation::MulSubI16x8 => (
                    SelectedInstructionKind::PackedMulSubI16x8Reg,
                    builder
                        .constraints
                        .keys
                        .packed_mul_add_i16x8_reg
                        .ok_or_else(invalid)?,
                    vec![(a, 16), (b, 16), (c, 16)],
                ),
                semantic_vocabulary::PackedIntegerTernaryOperation::WidenMulAddU8x8ToU16x8 => (
                    SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg,
                    builder
                        .constraints
                        .keys
                        .packed_mul_add_i16x8_reg
                        .ok_or_else(invalid)?,
                    vec![(a, 8), (b, 8), (c, 16)],
                ),
                semantic_vocabulary::PackedIntegerTernaryOperation::UdotAddU8x16ToU32x4 => (
                    SelectedInstructionKind::PackedUdotAddU8x16ToU32x4,
                    builder
                        .constraints
                        .keys
                        .packed_dot_add_u8x16_to_u32x4
                        .ok_or_else(invalid)?,
                    vec![(a, 16), (b, 16), (c, 16)],
                ),
                semantic_vocabulary::PackedIntegerTernaryOperation::SdotAddI8x16ToI32x4 => (
                    SelectedInstructionKind::PackedSdotAddI8x16ToI32x4,
                    builder
                        .constraints
                        .keys
                        .packed_dot_add_u8x16_to_u32x4
                        .ok_or_else(invalid)?,
                    vec![(a, 16), (b, 16), (c, 16)],
                ),
                semantic_vocabulary::PackedIntegerTernaryOperation::SdotAddI8x32ToI32x8
                | semantic_vocabulary::PackedIntegerTernaryOperation::UsdotAddU8I8x64ToI32x16
                | semantic_vocabulary::PackedIntegerTernaryOperation::UsdotAddU8I8x32ToI32x8 => {
                    unreachable!("handled by emit_int256")
                }
                semantic_vocabulary::PackedIntegerTernaryOperation::UsdotAddU8I8x16ToI32x4 => (
                    SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4,
                    builder
                        .constraints
                        .keys
                        .packed_usdot_add_u8_i8x16_to_i32x4
                        .ok_or_else(invalid)?,
                    vec![(a, 16), (b, 16), (c, 16)],
                ),
            };
            (result, inputs, kind, key)
        }
        LegalizedScalarInstructionKind::PackedFloatTernary {
            result,
            operation,
            a,
            b,
            c,
        } => {
            terminal_semantics::packed_float_ternary_operand_type(
                geometry.iter(),
                result.structural_type,
                *operation,
                terminal_semantics::PackedFloatRole::Result,
            )
            .ok_or_else(invalid)?;
            let (kind, key, inputs) = match operation {
                semantic_vocabulary::PackedFloatTernaryOperation::FmaF32x4 => (
                    SelectedInstructionKind::PackedFmaF32x4,
                    builder
                        .constraints
                        .keys
                        .packed_fma_f32x4
                        .ok_or_else(invalid)?,
                    vec![(a, 16), (b, 16), (c, 16)],
                ),
                semantic_vocabulary::PackedFloatTernaryOperation::FmaF64x2 => (
                    SelectedInstructionKind::PackedFmaF64x2,
                    builder
                        .constraints
                        .keys
                        .packed_fma_f64x2
                        .ok_or_else(invalid)?,
                    vec![(a, 16), (b, 16), (c, 16)],
                ),
                semantic_vocabulary::PackedFloatTernaryOperation::BitSelectF32x4 => (
                    SelectedInstructionKind::PackedBitSelectF32x4,
                    builder
                        .constraints
                        .keys
                        .packed_bit_select_f32x4
                        .ok_or_else(invalid)?,
                    vec![(a, 16), (b, 16), (c, 16)],
                ),
                semantic_vocabulary::PackedFloatTernaryOperation::FmaF32x16
                | semantic_vocabulary::PackedFloatTernaryOperation::FmaF32x8
                | semantic_vocabulary::PackedFloatTernaryOperation::BitSelectF32x8 => {
                    unreachable!("handled by emit_f32x8")
                }
            };
            (result, inputs, kind, key)
        }
        _ => return Err(invalid()),
    };

    enum PackedInput {
        Vector(VirtualRegisterId),
        Memory {
            pointer: VirtualRegisterId,
            place: semantic_vocabulary::PlaceId,
            offset: u32,
            bytes: u32,
        },
    }

    let result_shape = geometry
        .shape(result.structural_type)
        .map_err(|_| invalid())?;
    let mut inputs = Vec::with_capacity(input_specs.len());
    for (index, (argument, expected_bytes)) in input_specs.into_iter().enumerate() {
        if argument.access != StructuralAccess::SharedBorrow || argument.place == result.place {
            return Err(invalid());
        }
        let root = reference_input::root_type(source, argument.place).ok_or_else(invalid)?;
        let (_, selected) =
            terminal_semantics::canonical_static_projection(geometry.iter(), root, &argument.path)
                .ok_or_else(invalid)?;
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
        )]
        match &row.kind {
            LegalizedScalarInstructionKind::PackedIntegerBinary { operation, .. } => {
                let role = if index == 1 {
                    PackedArrayRole::RightInput
                } else {
                    PackedArrayRole::Input
                };
                if terminal_semantics::packed_integer_array_type(
                    geometry.iter(),
                    selected.id,
                    *operation,
                    role,
                )
                .is_none()
                {
                    return Err(invalid());
                }
            }
            LegalizedScalarInstructionKind::PackedIntegerUnary { operation, .. } => {
                if terminal_semantics::packed_integer_unary_array_type(
                    geometry.iter(),
                    selected.id,
                    *operation,
                    PackedArrayRole::Input,
                )
                .is_none()
                {
                    return Err(invalid());
                }
            }
            LegalizedScalarInstructionKind::PackedFloatBinary { operation, .. } => {
                let role = if index == 0 {
                    terminal_semantics::PackedFloatRole::FirstInput
                } else {
                    terminal_semantics::PackedFloatRole::SecondInput
                };
                if terminal_semantics::packed_float_binary_operand_type(
                    geometry.iter(),
                    selected.id,
                    *operation,
                    role,
                )
                .is_none()
                {
                    return Err(invalid());
                }
            }
            LegalizedScalarInstructionKind::PackedFloatUnary { operation, .. } => {
                if terminal_semantics::packed_float_unary_operand_type(
                    geometry.iter(),
                    selected.id,
                    *operation,
                    terminal_semantics::PackedFloatRole::FirstInput,
                )
                .is_none()
                {
                    return Err(invalid());
                }
            }
            LegalizedScalarInstructionKind::PackedIntegerTernary { operation, .. } => {
                let role = match index {
                    0 => terminal_semantics::PackedArrayRole::Input,
                    1 => terminal_semantics::PackedArrayRole::RightInput,
                    _ => terminal_semantics::PackedArrayRole::ThirdInput,
                };
                if terminal_semantics::packed_integer_ternary_array_type(
                    geometry.iter(),
                    selected.id,
                    *operation,
                    role,
                )
                .is_none()
                {
                    return Err(invalid());
                }
            }
            LegalizedScalarInstructionKind::PackedFloatTernary { operation, .. } => {
                let role = match index {
                    0 => terminal_semantics::PackedFloatRole::FirstInput,
                    1 => terminal_semantics::PackedFloatRole::SecondInput,
                    _ => terminal_semantics::PackedFloatRole::ThirdInput,
                };
                if terminal_semantics::packed_float_ternary_operand_type(
                    geometry.iter(),
                    selected.id,
                    *operation,
                    role,
                )
                .is_none()
                {
                    return Err(invalid());
                }
            }
            _ => unreachable!(),
        }
        let shape = geometry.shape(selected.id).map_err(|_| invalid())?;
        if shape.byte_size != expected_bytes {
            return Err(invalid());
        }
        if argument.path.is_empty()
            && let Some((_, vreg, vbytes)) = builder
                .transport
                .packed_vectors
                .iter()
                .copied()
                .find(|(place, _, _)| *place == argument.place)
        {
            if vbytes != expected_bytes {
                return Err(invalid());
            }
            inputs.push(PackedInput::Vector(vreg));
            continue;
        }
        let projected = leaf_copy::project_operand(source, row, builder, argument, &[])?;
        let pointer = projected.pointer.ok_or_else(invalid)?;
        let address = if projected.byte_offset == 0 {
            pointer
        } else {
            let address = transport_register(builder, argument.place, projected.byte_offset)?;
            transport_at_byte_offset(
                builder,
                pointer,
                address,
                projected.byte_offset,
                provenance(row),
            )?
        };
        inputs.push(PackedInput::Memory {
            pointer: address,
            place: argument.place,
            offset: projected.byte_offset,
            bytes: expected_bytes,
        });
    }

    // On AArch64, NEON `ldr q/d/s`, `str q/d/s`, `Packed*Reg`, `fmov x, d`,
    // and `umov x, v.d[1]` are baseline ARMv8-A instructions. On x86-64, admit
    // the register/GPR-pair path only for primitives satisfied by the baseline
    // SSE2 feature set enforced in `target::simd_features`.
    let any_vector_input = inputs
        .iter()
        .any(|input| matches!(input, PackedInput::Vector(_)));
    let all_inputs_loadable = inputs.iter().all(|input| match input {
        PackedInput::Vector(_) => true,
        PackedInput::Memory { bytes, .. } => matches!(bytes, 4 | 8 | 16),
    });
    let target_env = builder.environment.target();
    if packed_register_path_supported(target_env, &row.kind)
        && matches!(result_shape.byte_size, 4 | 8 | 16)
        && all_inputs_loadable
        && let Some((reg_kind, reg_key)) = packed_reg_equivalent(kind, &builder.constraints.keys)
    {
        let packed_load_128 = builder.constraints.keys.packed_load_128;
        let packed_load_64_zero_extend = builder.constraints.keys.packed_load_64_zero_extend;
        let packed_load_32_zero_extend = builder.constraints.keys.packed_load_32_zero_extend;
        let packed_store_128 = builder.constraints.keys.packed_store_128;
        let packed_store_64 = builder.constraints.keys.packed_store_64;
        let packed_store_32 = builder.constraints.keys.packed_store_32;
        let packed_to_gpr64 = builder.constraints.keys.packed_to_gpr64;
        let packed_high_to_gpr64 = builder.constraints.keys.packed_high_to_gpr64;
        let gpr_store = builder.constraints.keys.store;
        let copy_i64 = builder.constraints.keys.copy_i64;
        let can_load_all = inputs.iter().all(|input| match input {
            PackedInput::Vector(_) => true,
            PackedInput::Memory { bytes: 16, .. } => packed_load_128.is_some(),
            PackedInput::Memory { bytes: 8, .. } => packed_load_64_zero_extend.is_some(),
            PackedInput::Memory { bytes: 4, .. } => packed_load_32_zero_extend.is_some(),
            PackedInput::Memory { .. } => false,
        });
        let returns_in_gprs = can_load_all
            && packed_to_gpr64.is_some()
            && (result_shape.byte_size != 16 || packed_high_to_gpr64.is_some())
            && builder
                .transport
                .place_aliasing
                .packed_result_returns_in_gprs(
                    source,
                    row.operation,
                    result.place,
                    result_shape.byte_size,
                );
        let local_vector_only = !returns_in_gprs
            && can_load_all
            && result_shape.byte_size == 16
            && result.claims.is_empty()
            && result.qualification_establishments.is_empty()
            && packed_load_128.is_some()
            && packed_load_64_zero_extend.is_some()
            && packed_load_32_zero_extend.is_some()
            && packed_store_128.is_some()
            && packed_store_64.is_some()
            && packed_store_32.is_some()
            && builder
                .transport
                .place_aliasing
                .packed_result_is_local_vector_only(
                    source,
                    row.operation,
                    result.place,
                    |inst, target| {
                        packed_consumer_admits_vector(
                            inst,
                            target,
                            result_shape.byte_size,
                            &builder.constraints.keys,
                            target_env,
                        )
                    },
                );
        let store_key = match result_shape.byte_size {
            16 => packed_store_128,
            8 => packed_store_64,
            4 => packed_store_32,
            _ => None,
        };
        let force_register_path = matches!(
            row.kind,
            LegalizedScalarInstructionKind::PackedIntegerBinary {
                operation: PackedIntegerBinaryOperation::AvgU8x8
                    | PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8
                    | PackedIntegerBinaryOperation::CmpGeU16x8
                    | PackedIntegerBinaryOperation::CmpGtU16x8
                    | PackedIntegerBinaryOperation::SubHalvingU16x8
                    | PackedIntegerBinaryOperation::ShiftLanesI16x8
                    | PackedIntegerBinaryOperation::ShiftLanesU16x8
                    | PackedIntegerBinaryOperation::UnpackLowBytesU8x16
                    | PackedIntegerBinaryOperation::UnpackHighBytesU8x16,
                ..
            } | LegalizedScalarInstructionKind::PackedIntegerUnary {
                operation: PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. }
                    | PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. }
                    | PackedIntegerUnaryOperation::ReduceAddU8x16
                    | PackedIntegerUnaryOperation::ReduceMinU8x16
                    | PackedIntegerUnaryOperation::ReduceMaxU8x16
                    | PackedIntegerUnaryOperation::ReduceAddI16x8
                    | PackedIntegerUnaryOperation::ReduceMinI16x8
                    | PackedIntegerUnaryOperation::ReduceMaxI16x8
                    | PackedIntegerUnaryOperation::ReduceMinU16x8
                    | PackedIntegerUnaryOperation::ReduceMaxU16x8
                    | PackedIntegerUnaryOperation::ReduceAddI32x4
                    | PackedIntegerUnaryOperation::ReduceMinI32x4
                    | PackedIntegerUnaryOperation::ReduceMaxI32x4
                    | PackedIntegerUnaryOperation::ReduceMinU32x4
                    | PackedIntegerUnaryOperation::ReduceMaxU32x4
                    | PackedIntegerUnaryOperation::LoadLeI16x8
                    | PackedIntegerUnaryOperation::StoreLeI16x8
                    | PackedIntegerUnaryOperation::LoadLeU16x8
                    | PackedIntegerUnaryOperation::StoreLeU16x8
                    | PackedIntegerUnaryOperation::LoadLeI32x4
                    | PackedIntegerUnaryOperation::StoreLeI32x4
                    | PackedIntegerUnaryOperation::StoreLeU32x4
                    | PackedIntegerUnaryOperation::CastU16x8ToI16x8
                    | PackedIntegerUnaryOperation::CastI16x8ToU16x8
                    | PackedIntegerUnaryOperation::CastU32x4ToI32x4
                    | PackedIntegerUnaryOperation::CastI32x4ToU32x4
                    | PackedIntegerUnaryOperation::CastU64x2ToU8x16
                    | PackedIntegerUnaryOperation::CastU8x16ToU64x2,
                ..
            } | LegalizedScalarInstructionKind::PackedFloatUnary {
                operation: semantic_vocabulary::PackedFloatUnaryOperation::AbsF32x4
                    | semantic_vocabulary::PackedFloatUnaryOperation::AbsF64x2
                    | semantic_vocabulary::PackedFloatUnaryOperation::NegF64x2
                    | semantic_vocabulary::PackedFloatUnaryOperation::HsumF32x4
                    | semantic_vocabulary::PackedFloatUnaryOperation::HminF32x4
                    | semantic_vocabulary::PackedFloatUnaryOperation::HmaxF32x4
                    | semantic_vocabulary::PackedFloatUnaryOperation::HsumF64x2
                    | semantic_vocabulary::PackedFloatUnaryOperation::HminF64x2
                    | semantic_vocabulary::PackedFloatUnaryOperation::HmaxF64x2
                    | semantic_vocabulary::PackedFloatUnaryOperation::LoadLeF32x4
                    | semantic_vocabulary::PackedFloatUnaryOperation::StoreLeF32x4
                    | semantic_vocabulary::PackedFloatUnaryOperation::LoadLeF64x2
                    | semantic_vocabulary::PackedFloatUnaryOperation::StoreLeF64x2
                    | semantic_vocabulary::PackedFloatUnaryOperation::ConvertF16x4ToF32x4
                    | semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x4ToF16x4,
                ..
            } | LegalizedScalarInstructionKind::PackedIntegerTernary {
                operation: semantic_vocabulary::PackedIntegerTernaryOperation::MulAddI16x8
                    | semantic_vocabulary::PackedIntegerTernaryOperation::MulSubI16x8
                    | semantic_vocabulary::PackedIntegerTernaryOperation::WidenMulAddU8x8ToU16x8
                    | semantic_vocabulary::PackedIntegerTernaryOperation::UdotAddU8x16ToU32x4
                    | semantic_vocabulary::PackedIntegerTernaryOperation::SdotAddI8x16ToI32x4
                    | semantic_vocabulary::PackedIntegerTernaryOperation::UsdotAddU8I8x16ToI32x4,
                ..
            }
        );
        if returns_in_gprs
            || local_vector_only
            || ((any_vector_input || force_register_path) && can_load_all && store_key.is_some())
        {
            let vec_ty = vec_u128_scalar_type();
            let mut vec_operands = [VirtualRegisterId(0); 4];
            let mut vec_len = 0usize;
            for input in &inputs {
                match *input {
                    PackedInput::Vector(v) => {
                        vec_operands[vec_len] = v;
                        vec_len += 1;
                    }
                    PackedInput::Memory {
                        pointer,
                        place,
                        offset,
                        bytes,
                    } => {
                        let (load_kind, load_key) = match bytes {
                            16 => (
                                SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                                packed_load_128.ok_or_else(invalid)?,
                            ),
                            8 => (
                                SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset: 0 },
                                packed_load_64_zero_extend.ok_or_else(invalid)?,
                            ),
                            4 => (
                                SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset: 0 },
                                packed_load_32_zero_extend.ok_or_else(invalid)?,
                            ),
                            _ => return Err(invalid()),
                        };
                        let v = push_typed_scratch(builder, load_key, 1, vec_ty)?;
                        memory(
                            builder,
                            row,
                            place,
                            offset,
                            bytes,
                            SelectedMemoryAccessRole::ReadPlace,
                        )?;
                        builder.emit(load_kind, load_key, &[pointer, v], provenance(row))?;
                        vec_operands[vec_len] = v;
                        vec_len += 1;
                    }
                }
            }
            if matches!(reg_kind, SelectedInstructionKind::PackedReduceIntReg { .. }) {
                let gpr_ty = gpr_u64_scalar_type();
                let gpr_out = push_typed_scratch(builder, reg_key, vec_len, gpr_ty)?;
                vec_operands[vec_len] = gpr_out;
                vec_len += 1;
                builder.emit(reg_kind, reg_key, &vec_operands[..vec_len], provenance(row))?;
                if returns_in_gprs {
                    builder
                        .transport
                        .fragments
                        .push(super::super::TransportFragment {
                            place: result.place,
                            byte_offset: 0,
                            byte_size: 4,
                            register: gpr_out,
                        });
                    return Ok(());
                }
                let slot = builder.transport.push_structural_local_slot(
                    row.operation,
                    result.place,
                    4,
                    result_shape.alignment,
                );
                let destination = local_storage::address(builder, row, slot, 0, 4, false)?;
                let gpr_store_key = gpr_store.ok_or_else(invalid)?;
                memory(
                    builder,
                    row,
                    result.place,
                    0,
                    4,
                    SelectedMemoryAccessRole::WritePlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 4,
                    },
                    gpr_store_key,
                    &[destination, gpr_out],
                    provenance(row),
                )?;
                builder.transport.pointers.push((result.place, destination));
                return Ok(());
            }
            let vout = push_typed_scratch(builder, reg_key, vec_len, vec_ty)?;
            vec_operands[vec_len] = vout;
            vec_len += 1;
            builder.emit(reg_kind, reg_key, &vec_operands[..vec_len], provenance(row))?;
            if returns_in_gprs {
                let gpr_ty = gpr_u64_scalar_type();
                let to_gpr_lo = packed_to_gpr64.ok_or_else(invalid)?;
                let lo = push_typed_scratch(builder, to_gpr_lo, 1, gpr_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedToGpr64,
                    to_gpr_lo,
                    &[vout, lo],
                    provenance(row),
                )?;
                match result_shape.byte_size {
                    16 => {
                        let to_gpr_hi = packed_high_to_gpr64.ok_or_else(invalid)?;
                        let hi = push_typed_scratch(builder, to_gpr_hi, 1, gpr_ty)?;
                        builder.emit(
                            SelectedInstructionKind::PackedHighToGpr64,
                            to_gpr_hi,
                            &[vout, hi],
                            provenance(row),
                        )?;
                        builder
                            .transport
                            .fragments
                            .push(super::super::TransportFragment {
                                place: result.place,
                                byte_offset: 0,
                                byte_size: 8,
                                register: lo,
                            });
                        builder
                            .transport
                            .fragments
                            .push(super::super::TransportFragment {
                                place: result.place,
                                byte_offset: 8,
                                byte_size: 8,
                                register: hi,
                            });
                    }
                    8 => {
                        builder
                            .transport
                            .fragments
                            .push(super::super::TransportFragment {
                                place: result.place,
                                byte_offset: 0,
                                byte_size: 8,
                                register: lo,
                            });
                    }
                    4 => {
                        // `sqxtun.8b` writes 8 bytes into the low half of `vout`;
                        // zero-extending the extracted low 32 bits preserves exact
                        // parity with a 4-byte `str s / ldr w` return.
                        let lo32 = transport_register(builder, result.place, 0)?;
                        builder.emit(
                            SelectedInstructionKind::ZeroExtendU32,
                            copy_i64,
                            &[lo, lo32],
                            provenance(row),
                        )?;
                        builder
                            .transport
                            .fragments
                            .push(super::super::TransportFragment {
                                place: result.place,
                                byte_offset: 0,
                                byte_size: 4,
                                register: lo32,
                            });
                    }
                    _ => return Err(invalid()),
                }
                return Ok(());
            }
            // Local vector-only results stay in a virtual vector register without
            // allocating a stack slot; every consumer was verified to accept it directly.
            if local_vector_only {
                builder
                    .transport
                    .packed_vectors
                    .push((result.place, vout, result_shape.byte_size));
                return Ok(());
            }
            let slot = builder.transport.push_structural_local_slot(
                row.operation,
                result.place,
                result_shape.byte_size,
                result_shape.alignment,
            );
            let destination =
                local_storage::address(builder, row, slot, 0, result_shape.byte_size, false)?;
            let store_kind = match result_shape.byte_size {
                16 => SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                8 => SelectedInstructionKind::PackedStore64 { byte_offset: 0 },
                4 => SelectedInstructionKind::PackedStore32 { byte_offset: 0 },
                _ => return Err(invalid()),
            };
            let store_key = store_key.ok_or_else(invalid)?;
            memory(
                builder,
                row,
                result.place,
                0,
                result_shape.byte_size,
                SelectedMemoryAccessRole::WritePlace,
            )?;
            builder.emit(store_kind, store_key, &[destination, vout], provenance(row))?;
            builder.transport.pointers.push((result.place, destination));
            return Ok(());
        }
    }
    if any_vector_input
        || matches!(
            row.kind,
            LegalizedScalarInstructionKind::PackedIntegerBinary {
                operation: PackedIntegerBinaryOperation::AvgU8x8,
                ..
            } | LegalizedScalarInstructionKind::PackedIntegerTernary {
                operation: semantic_vocabulary::PackedIntegerTernaryOperation::MulAddI16x8
                    | semantic_vocabulary::PackedIntegerTernaryOperation::MulSubI16x8,
                ..
            }
        )
    {
        return Err(invalid());
    }
    let mut operands = [VirtualRegisterId(0); 5];
    let mut operand_count = 0usize;
    let mut reads = [(result.place, 0u32, 0u32); 3];
    let mut read_count = 0usize;
    for input in inputs {
        let PackedInput::Memory {
            pointer,
            place,
            offset,
            bytes,
        } = input
        else {
            return Err(invalid());
        };
        operands[operand_count] = pointer;
        operand_count += 1;
        reads[read_count] = (place, offset, bytes);
        read_count += 1;
    }

    let slot = builder.transport.push_structural_local_slot(
        row.operation,
        result.place,
        result_shape.byte_size,
        result_shape.alignment,
    );
    let destination = local_storage::address(builder, row, slot, 0, result_shape.byte_size, false)?;
    operands[operand_count] = destination;
    operand_count += 1;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    let scratch_count = match kind {
        SelectedInstructionKind::PackedShuffleGeneralI16x8 { .. }
        | SelectedInstructionKind::PackedMovemaskU8x16
        | SelectedInstructionKind::PackedMovemaskU32x4
        | SelectedInstructionKind::PackedMovemaskU64x2 => 1,
        _ => 0,
    };
    for _ in 0..scratch_count {
        let scratch_operand = operand_count;
        let instruction = SelectedInstructionId(
            builder
                .instructions
                .len()
                .try_into()
                .map_err(|_| invalid())?,
        );
        let constraint_row = builder
            .catalog
            .catalog()
            .constraint(key)
            .ok_or(SelectedInstructionError::MissingConstraint(key))?;
        let scratch =
            crate::instruction_selection::selection::construction::scalar_graph::push_scratch(
                &mut builder.registers,
                constraint_row.operands[scratch_operand].class,
                IntegerSign::Unsigned,
                instruction,
                scratch_operand as u16,
            )
            .ok_or_else(invalid)?;
        operands[operand_count] = scratch;
        operand_count += 1;
    }
    for &(place, offset, bytes) in &reads[..read_count] {
        memory(
            builder,
            row,
            place,
            offset,
            bytes,
            SelectedMemoryAccessRole::ReadPlace,
        )?;
    }
    memory(
        builder,
        row,
        result.place,
        0,
        result_shape.byte_size,
        SelectedMemoryAccessRole::WritePlace,
    )?;
    builder.emit(kind, key, &operands[..operand_count], provenance(row))?;
    builder.transport.pointers.push((result.place, destination));
    Ok(())
}
