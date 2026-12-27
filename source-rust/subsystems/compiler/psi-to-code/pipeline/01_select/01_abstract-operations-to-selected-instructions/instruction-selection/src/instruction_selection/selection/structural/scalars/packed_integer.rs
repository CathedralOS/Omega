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
            builder.constraints.packed_aes_encrypt_round,
            builder.x86_aes_ni,
        ),
        Round::AesEncryptLast => (
            SelectedInstructionKind::PackedAesEncryptLastRound,
            builder.constraints.packed_aes_encrypt_last_round,
            builder.x86_aes_ni,
        ),
        Round::AesDecrypt => (
            SelectedInstructionKind::PackedAesDecryptRound,
            builder.constraints.packed_aes_decrypt_round,
            builder.x86_aes_ni,
        ),
        Round::AesDecryptLast => (
            SelectedInstructionKind::PackedAesDecryptLastRound,
            builder.constraints.packed_aes_decrypt_last_round,
            builder.x86_aes_ni,
        ),
        Round::Sha256Rounds2 => (
            SelectedInstructionKind::PackedSha256Rounds2,
            builder.constraints.packed_sha256_rounds2,
            builder.x86_sha_ni,
        ),
        Round::Sha256Message1 => (
            SelectedInstructionKind::PackedSha256Message1,
            builder.constraints.packed_sha256_message1,
            builder.x86_sha_ni,
        ),
        Round::Sha256Message2 => (
            SelectedInstructionKind::PackedSha256Message2,
            builder.constraints.packed_sha256_message2,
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
    for argument in call.arguments.iter() {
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
        inputs[input_len] = Some((semantic, indices.as_ref()));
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
    use PackedIntegerBinaryOperation as IntegerBinary;
    use PackedIntegerUnaryOperation as IntegerUnary;
    use SelectedInstructionKind as Kind;
    use semantic_vocabulary::{
        PackedFloatBinaryOperation as FloatBinary, PackedFloatTernaryOperation as FloatTernary,
        PackedFloatUnaryOperation as FloatUnary, PackedIntegerTernaryOperation as IntegerTernary,
    };

    if is_f32x8_op(&row.kind) {
        return emit_f32x8(source, row, builder);
    }
    if is_int256_op(&row.kind) {
        return emit_int256(source, row, builder);
    }
    let geometry = source.geometry();
    let keys = &builder.constraints;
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
                IntegerBinary::WrappingAddI16x8 => (Kind::PackedAddI16x8, keys.packed_add_i16x8),
                IntegerBinary::WrappingSubI16x8 => (Kind::PackedSubI16x8, keys.packed_sub_i16x8),
                IntegerBinary::ShuffleI16x8 { lanes } => {
                    if PackedShuffleFastPattern::from_lanes(*lanes).is_some() {
                        (
                            Kind::PackedShuffleI16x8 { lanes: *lanes },
                            keys.packed_shuffle_i16x8,
                        )
                    } else {
                        (
                            Kind::PackedShuffleGeneralI16x8 { lanes: *lanes },
                            keys.packed_shuffle_general_i16x8,
                        )
                    }
                }
                IntegerBinary::WrappingAddU8x16 => (Kind::PackedAddU8x16, keys.packed_add_u8x16),
                IntegerBinary::MinI16x8 => (Kind::PackedMinI16x8, keys.packed_min_i16x8),
                IntegerBinary::CmpGtI16x8 => (Kind::PackedCmpGtI16x8, keys.packed_cmpgt_i16x8),
                IntegerBinary::BitAndI16x8 => (Kind::PackedBitAndI16x8, keys.packed_bit_and_i16x8),
                IntegerBinary::BitAndNotI16x8 => {
                    (Kind::PackedBitAndNotI16x8, keys.packed_bit_andnot_i16x8)
                }
                IntegerBinary::WrappingAddU32x4 => (Kind::PackedAddU32x4, keys.packed_add_u32x4),
                IntegerBinary::UdotU8x16ToU32x4 => (
                    Kind::PackedUdotU8x16ToU32x4,
                    keys.packed_udot_u8x16_to_u32x4,
                ),
                IntegerBinary::BitXorU64x2 => (Kind::PackedBitXorU64x2, keys.packed_bit_xor_u64x2),
                IntegerBinary::ClmulStepU64x2 => {
                    (Kind::PackedClmulStepU64x2, keys.packed_clmul_step_u64x2)
                }
                IntegerBinary::AbsDiffI16x8 => {
                    (Kind::PackedAbsDiffI16x8, keys.packed_abs_diff_i16x8)
                }
                IntegerBinary::WrappingMulI16x8 => (Kind::PackedMulI16x8, keys.packed_mul_i16x8),
                IntegerBinary::MulHighI16x8 => {
                    (Kind::PackedMulHighI16x8, keys.packed_mul_high_i16x8)
                }
                IntegerBinary::MulHighRoundScaleI16x8 => (
                    Kind::PackedMulHighRoundScaleI16x8,
                    keys.packed_mul_high_round_scale_i16x8,
                ),
                IntegerBinary::WrappingAddU64x2 => (Kind::PackedAddU64x2, keys.packed_add_u64x2),
                IntegerBinary::WrappingSubU64x2 => (Kind::PackedSubU64x2, keys.packed_sub_u64x2),
                IntegerBinary::MaxI16x8 => (Kind::PackedMaxI16x8, keys.packed_max_i16x8),
                IntegerBinary::CmpEqI16x8 => (Kind::PackedCmpEqI16x8, keys.packed_cmpeq_i16x8),
                IntegerBinary::SaturatingAddU8x16 => (
                    Kind::PackedSaturatingAddU8x16,
                    keys.packed_saturating_add_u8x16,
                ),
                IntegerBinary::SaturatingSubU8x16 => (
                    Kind::PackedSaturatingSubU8x16,
                    keys.packed_saturating_sub_u8x16,
                ),
                IntegerBinary::SaturatingAddI8x16 => (
                    Kind::PackedSaturatingAddI8x16,
                    keys.packed_saturating_add_i8x16,
                ),
                IntegerBinary::SaturatingSubI8x16 => (
                    Kind::PackedSaturatingSubI8x16,
                    keys.packed_saturating_sub_i8x16,
                ),
                IntegerBinary::SaturatingAddI16x8 => (
                    Kind::PackedSaturatingAddI16x8,
                    keys.packed_saturating_add_i16x8,
                ),
                IntegerBinary::SaturatingSubI16x8 => (
                    Kind::PackedSaturatingSubI16x8,
                    keys.packed_saturating_sub_i16x8,
                ),
                IntegerBinary::SaturatingAddU16x8 => (
                    Kind::PackedSaturatingAddU16x8,
                    keys.packed_saturating_add_u16x8,
                ),
                IntegerBinary::SaturatingSubU16x8 => (
                    Kind::PackedSaturatingSubU16x8,
                    keys.packed_saturating_sub_u16x8,
                ),
                IntegerBinary::MinI8x16 => (Kind::PackedMinI8x16, keys.packed_min_i8x16),
                IntegerBinary::MaxI8x16 => (Kind::PackedMaxI8x16, keys.packed_max_i8x16),
                IntegerBinary::MinU16x8 => (Kind::PackedMinU16x8, keys.packed_min_u16x8),
                IntegerBinary::MaxU16x8 => (Kind::PackedMaxU16x8, keys.packed_max_u16x8),
                IntegerBinary::MinI32x4 => (Kind::PackedMinI32x4, keys.packed_min_i32x4),
                IntegerBinary::MaxI32x4 => (Kind::PackedMaxI32x4, keys.packed_max_i32x4),
                IntegerBinary::MinU32x4 => (Kind::PackedMinU32x4, keys.packed_min_u32x4),
                IntegerBinary::MaxU32x4 => (Kind::PackedMaxU32x4, keys.packed_max_u32x4),
                IntegerBinary::AvgU8x16 | IntegerBinary::AvgU8x8 => {
                    (Kind::PackedAvgU8x16, keys.packed_avg_u8x16)
                }
                IntegerBinary::AvgU16x8 => (Kind::PackedAvgU16x8, keys.packed_avg_u16x8),
                IntegerBinary::MulHighU16x8 => {
                    (Kind::PackedMulHighU16x8, keys.packed_mul_high_u16x8)
                }
                IntegerBinary::MulAddWordsToI32x4 => (
                    Kind::PackedMulAddWordsToI32x4,
                    keys.packed_mul_add_words_to_i32x4,
                ),
                IntegerBinary::MulAddBytesU8x16I8x16SaturatingToI16x8 => (
                    Kind::PackedMulAddBytesU8I8SatToI16x8,
                    keys.packed_mul_add_words_to_i32x4,
                ),
                IntegerBinary::CmpEqU64x2 => (Kind::PackedCmpEqU64x2, keys.packed_cmpeq_u64x2),
                IntegerBinary::CmpGtI64x2 => (Kind::PackedCmpGtI64x2, keys.packed_cmpgt_i64x2),
                IntegerBinary::ShuffleBytesU8x16 => (Kind::PackedTblU8x16, keys.packed_tbl_u8x16),
                IntegerBinary::AlignRightBytesU8x16 { count } => (
                    Kind::PackedAlignRightBytesU8x16 { count: *count },
                    keys.packed_align_right_bytes_u8x16,
                ),
                IntegerBinary::BitOrU8x16 => (Kind::PackedBitOrU8x16, keys.packed_bit_or_u8x16),
                IntegerBinary::CmpEqU8x16 => (Kind::PackedCmpEqU8x16, keys.packed_cmpeq_u8x16),
                IntegerBinary::CmpGtI8x16 => (Kind::PackedCmpGtI8x16, keys.packed_cmpgt_i8x16),
                IntegerBinary::BitAndU8x16 => (Kind::PackedBitAndU8x16, keys.packed_bit_and_u8x16),
                IntegerBinary::BitAndU32x4
                | IntegerBinary::BitAndI32x4
                | IntegerBinary::BitAndU16x8
                | IntegerBinary::BitAndI8x16 => {
                    (Kind::PackedBitAndU32x4, keys.packed_bit_and_u32x4)
                }
                IntegerBinary::BitAndNotU32x4
                | IntegerBinary::BitAndNotI32x4
                | IntegerBinary::BitAndNotU16x8
                | IntegerBinary::BitAndNotI8x16
                | IntegerBinary::BitAndNotU8x16 => {
                    (Kind::PackedBitAndNotU32x4, keys.packed_bit_andnot_u32x4)
                }
                IntegerBinary::BitXorU32x4
                | IntegerBinary::BitXorI32x4
                | IntegerBinary::BitXorI16x8
                | IntegerBinary::BitXorU16x8
                | IntegerBinary::BitXorI8x16 => {
                    (Kind::PackedBitXorU32x4, keys.packed_bit_xor_u32x4)
                }
                IntegerBinary::BitOrU32x4
                | IntegerBinary::BitOrI32x4
                | IntegerBinary::BitOrI16x8
                | IntegerBinary::BitOrU16x8
                | IntegerBinary::BitOrI8x16 => (Kind::PackedBitOrU32x4, keys.packed_bit_or_u32x4),
                IntegerBinary::WrappingSubU8x16 => (Kind::PackedSubU8x16, keys.packed_sub_u8x16),
                IntegerBinary::MinU8x16 => (Kind::PackedMinU8x16, keys.packed_min_u8x16),
                IntegerBinary::MaxU8x16 => (Kind::PackedMaxU8x16, keys.packed_max_u8x16),
                IntegerBinary::CmpEqU32x4 => (Kind::PackedCmpEqU32x4, keys.packed_cmpeq_u32x4),
                IntegerBinary::CmpGtI32x4 => (Kind::PackedCmpGtI32x4, keys.packed_cmpgt_i32x4),
                IntegerBinary::UnpackLowBytesU8x16 => (
                    Kind::PackedUnpackLowBytesU8x16Reg,
                    keys.packed_add_u8x16_reg,
                ),
                IntegerBinary::UnpackHighBytesU8x16 => (
                    Kind::PackedUnpackHighBytesU8x16Reg,
                    keys.packed_add_u8x16_reg,
                ),
                IntegerBinary::UnpackLowWordsU8x16 => (
                    Kind::PackedShuffleI16x8 {
                        lanes: [0, 8, 1, 9, 2, 10, 3, 11],
                    },
                    keys.packed_shuffle_i16x8,
                ),
                IntegerBinary::UnpackHighWordsU8x16 => (
                    Kind::PackedShuffleI16x8 {
                        lanes: [4, 12, 5, 13, 6, 14, 7, 15],
                    },
                    keys.packed_shuffle_i16x8,
                ),
                IntegerBinary::UnpackLowDoublewordsU32x4
                | IntegerBinary::UnpackLowDoublewordsI32x4
                | IntegerBinary::UnpackLowDoublewordsU8x16 => (
                    Kind::PackedShuffleI16x8 {
                        lanes: [0, 1, 8, 9, 2, 3, 10, 11],
                    },
                    keys.packed_shuffle_i16x8,
                ),
                IntegerBinary::UnpackHighDoublewordsU32x4
                | IntegerBinary::UnpackHighDoublewordsI32x4
                | IntegerBinary::UnpackHighDoublewordsU8x16 => (
                    Kind::PackedShuffleI16x8 {
                        lanes: [4, 5, 12, 13, 6, 7, 14, 15],
                    },
                    keys.packed_shuffle_i16x8,
                ),
                IntegerBinary::UnpackLowQuadwordsU32x4
                | IntegerBinary::UnpackLowQuadwordsI32x4
                | IntegerBinary::UnpackLowQuadwordsU8x16 => (
                    Kind::PackedShuffleI16x8 {
                        lanes: [0, 1, 2, 3, 8, 9, 10, 11],
                    },
                    keys.packed_shuffle_i16x8,
                ),
                IntegerBinary::UnpackHighQuadwordsU32x4
                | IntegerBinary::UnpackHighQuadwordsI32x4
                | IntegerBinary::UnpackHighQuadwordsU8x16 => (
                    Kind::PackedShuffleI16x8 {
                        lanes: [4, 5, 6, 7, 12, 13, 14, 15],
                    },
                    keys.packed_shuffle_i16x8,
                ),
                IntegerBinary::WrappingAddI32x4 => (Kind::PackedAddU32x4, keys.packed_add_u32x4),
                IntegerBinary::WrappingMulI32x4 => (Kind::PackedMulI32x4, keys.packed_mul_i32x4),
                IntegerBinary::WrappingSubI32x4 | IntegerBinary::WrappingSubU32x4 => {
                    (Kind::PackedSubI32x4, keys.packed_sub_i32x4)
                }
                IntegerBinary::PackI32x4PairToI16x8Saturating => (
                    Kind::PackedPackI32x4PairToI16x8Saturating,
                    keys.packed_pack_i32x4_pair_to_i16x8_saturating,
                ),
                IntegerBinary::ConcatU8x8 => (Kind::PackedConcatU8x8, keys.packed_concat_u8x8),
                IntegerBinary::WidenAddU8x8ToI16x8 => {
                    (Kind::PackedWidenAddU8x8ToI16x8, keys.packed_concat_u8x8)
                }
                IntegerBinary::WidenAddLowU8x16ToI16x8 => {
                    (Kind::PackedWidenAddLowU8x16ToI16x8, keys.packed_concat_u8x8)
                }
                IntegerBinary::WidenAddHighU8x16ToI16x8 => (
                    Kind::PackedWidenAddHighU8x16ToI16x8,
                    keys.packed_concat_u8x8,
                ),
                IntegerBinary::WidenMulU8x8ToU16x8 => (
                    Kind::PackedWidenMulU8x8ToU16x8Reg,
                    keys.packed_abs_diff_i16x8_reg,
                ),
                IntegerBinary::CmpGeU16x8 => {
                    (Kind::PackedCmpGeU16x8Reg, keys.packed_abs_diff_i16x8_reg)
                }
                IntegerBinary::CmpGtU16x8 => {
                    (Kind::PackedCmpGtU16x8Reg, keys.packed_abs_diff_i16x8_reg)
                }
                IntegerBinary::SubHalvingU16x8 => (
                    Kind::PackedSubHalvingU16x8Reg,
                    keys.packed_abs_diff_i16x8_reg,
                ),
                IntegerBinary::ShiftLanesI16x8 => (
                    Kind::PackedShiftLanesI16x8Reg,
                    keys.packed_shift_lanes_i16x8_reg,
                ),
                IntegerBinary::ShiftLanesU16x8 => (
                    Kind::PackedShiftLanesU16x8Reg,
                    keys.packed_shift_lanes_i16x8_reg,
                ),
                IntegerBinary::NarrowPairI16x8ToU8x16Saturating => (
                    Kind::PackedNarrowPairI16x8ToU8x16Saturating,
                    keys.packed_narrow_pair_i16x8_to_u8x16_saturating,
                ),
                IntegerBinary::WrappingAddI16x16
                | IntegerBinary::WrappingSubI16x16
                | IntegerBinary::MulAddWordsI16x16ToI32x8
                | IntegerBinary::WrappingAddI32x8
                | IntegerBinary::WrappingSubI32x8
                | IntegerBinary::WrappingMulI32x8
                | IntegerBinary::PackI32x8PairToI16x16Saturating
                | IntegerBinary::NarrowPairI16x16ToU8x32Saturating
                | IntegerBinary::WrappingAddU8x32
                | IntegerBinary::WrappingSubU8x32
                | IntegerBinary::SaturatingAddU8x32
                | IntegerBinary::SaturatingAddI8x32
                | IntegerBinary::WrappingAddU16x16
                | IntegerBinary::WrappingSubU16x16
                | IntegerBinary::WrappingMulU16x16
                | IntegerBinary::SaturatingAddU16x16
                | IntegerBinary::SaturatingSubU16x16
                | IntegerBinary::MinU16x16
                | IntegerBinary::MaxU16x16
                | IntegerBinary::CmpEqU16x16
                | IntegerBinary::BitAndU16x16
                | IntegerBinary::BitOrU16x16
                | IntegerBinary::BitXorU16x16
                | IntegerBinary::WrappingAddI64x4
                | IntegerBinary::WrappingSubI64x4
                | IntegerBinary::CmpEqI64x4
                | IntegerBinary::CmpGtI64x4
                | IntegerBinary::BitAndI64x4
                | IntegerBinary::BitOrI64x4
                | IntegerBinary::BitXorI64x4
                | IntegerBinary::WrappingAddU16x32
                | IntegerBinary::WrappingSubU16x32
                | IntegerBinary::WrappingMulU16x32
                | IntegerBinary::SaturatingAddU16x32
                | IntegerBinary::SaturatingSubU16x32
                | IntegerBinary::MinU16x32
                | IntegerBinary::MaxU16x32
                | IntegerBinary::BitAndU16x32
                | IntegerBinary::BitOrU16x32
                | IntegerBinary::BitXorU16x32
                | IntegerBinary::WrappingAddI64x8
                | IntegerBinary::WrappingSubI64x8
                | IntegerBinary::BitAndI64x8
                | IntegerBinary::BitOrI64x8
                | IntegerBinary::BitXorI64x8
                | IntegerBinary::WrappingAddI8x64
                | IntegerBinary::WrappingSubI8x64
                | IntegerBinary::SaturatingAddI8x64
                | IntegerBinary::SaturatingSubI8x64
                | IntegerBinary::MinI8x64
                | IntegerBinary::MaxI8x64
                | IntegerBinary::BitAndI8x64
                | IntegerBinary::BitOrI8x64
                | IntegerBinary::BitXorI8x64
                | IntegerBinary::SaturatingSubI8x32
                | IntegerBinary::MinI8x32
                | IntegerBinary::MaxI8x32
                | IntegerBinary::CmpGtI8x32
                | IntegerBinary::BitAndNotU8x32
                | IntegerBinary::SaturatingSubU8x32
                | IntegerBinary::BitXorU8x32
                | IntegerBinary::BitAndU8x32
                | IntegerBinary::BitOrU8x32
                | IntegerBinary::MinU8x32
                | IntegerBinary::ShuffleBytesU8x32
                | IntegerBinary::MaxU8x32
                | IntegerBinary::EqualU8x32
                | IntegerBinary::UnpackLowWordsInLanesI16x16
                | IntegerBinary::UnpackHighWordsInLanesI16x16
                | IntegerBinary::PackI32x8PairInLanesToI16x16Saturating
                | IntegerBinary::UnpackLowDoublewordsInLanesI16x16
                | IntegerBinary::UnpackHighDoublewordsInLanesI16x16
                | IntegerBinary::UnpackLowQuadwordsInLanesI16x16
                | IntegerBinary::UnpackHighQuadwordsInLanesI16x16
                | IntegerBinary::NarrowPairInLanesI16x16ToU8x32Saturating
                | IntegerBinary::BroadcastPairI16x4ToI16x16
                | IntegerBinary::ConcatPairU8x16ToU8x32
                | IntegerBinary::ConcatPairI16x8ToI16x16
                | IntegerBinary::ConcatPairI32x4ToI32x8
                | IntegerBinary::WrappingMulI16x16
                | IntegerBinary::MulHighI16x16
                | IntegerBinary::MulHighRoundScaleI16x16
                | IntegerBinary::MulAddBytesU8x32I8x32SaturatingToI16x16
                | IntegerBinary::AlignRightBytesU8x32 { .. }
                | IntegerBinary::Permute2x128I16x16 { .. }
                | IntegerBinary::UnpackLowDwordsInLanesI32x8
                | IntegerBinary::UnpackHighDwordsInLanesI32x8
                | IntegerBinary::UnpackLowBytesInLanesU8x32
                | IntegerBinary::UnpackHighBytesInLanesU8x32
                | IntegerBinary::UnpackLowWordsInLanesU8x32
                | IntegerBinary::UnpackHighWordsInLanesU8x32
                | IntegerBinary::MinI32x8
                | IntegerBinary::MaxI32x8
                | IntegerBinary::BitAndI32x8
                | IntegerBinary::BitOrI32x8
                | IntegerBinary::PermuteVarI32x8
                | IntegerBinary::MinI16x16
                | IntegerBinary::MaxI16x16
                | IntegerBinary::BitOrI16x16
                | IntegerBinary::CmpGtI16x16
                | IntegerBinary::BitAndI16x16
                | IntegerBinary::BitAndNotI16x16
                | IntegerBinary::AbsDiffI16x16 => {
                    unreachable!("handled by emit_int256")
                }
            };
            let key = key.ok_or_else(invalid)?;
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
            )]
            let input_bytes = match operation {
                IntegerBinary::ConcatU8x8
                | IntegerBinary::AvgU8x8
                | IntegerBinary::WidenAddU8x8ToI16x8
                | IntegerBinary::WidenMulU8x8ToU16x8 => 8,
                _ => 16,
            };
            (
                result,
                vec![(left, input_bytes), (right, input_bytes)],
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
                IntegerUnary::ShiftRightArithmeticI16x8 { count } => (
                    16,
                    Kind::PackedShiftRightArithmeticI16x8 { count: *count },
                    keys.packed_shift_right_i16x8,
                ),
                IntegerUnary::WidenU8x8ToI16x8 => (
                    8,
                    Kind::PackedWidenU8x8ToI16x8,
                    keys.packed_widen_u8x8_to_i16x8,
                ),
                IntegerUnary::NarrowI16x8ToU8x8Saturating => (
                    16,
                    Kind::PackedNarrowI16x8ToU8x8Saturating,
                    keys.packed_narrow_i16x8_to_u8x8_saturating,
                ),
                IntegerUnary::LoadI16x4ZeroExtend => (
                    8,
                    Kind::PackedLoadI16x4ZeroExtend,
                    keys.packed_load_i16x4_zero_extend,
                ),
                IntegerUnary::WidenU8x4ToI16x8 => (
                    4,
                    Kind::PackedWidenU8x4ToI16x8,
                    keys.packed_widen_u8x4_to_i16x8,
                ),
                IntegerUnary::NarrowI16x8ToU8x4Saturating => (
                    16,
                    Kind::PackedNarrowI16x8ToU8x4Saturating,
                    keys.packed_narrow_i16x8_to_u8x4_saturating,
                ),
                IntegerUnary::AbsI16x8 => (16, Kind::PackedAbsI16x8, keys.packed_abs_i16x8),
                IntegerUnary::AbsI8x16 => (16, Kind::PackedAbsI8x16, keys.packed_abs_i8x16),
                IntegerUnary::AbsI32x4 => (16, Kind::PackedAbsI32x4, keys.packed_abs_i32x4),
                IntegerUnary::ShiftRightArithmeticI32x4 { count } => (
                    16,
                    Kind::PackedShiftRightArithmeticI32x4 { count: *count },
                    keys.packed_shift_right_i32x4,
                ),
                IntegerUnary::ShiftLeftU32x4 { count } | IntegerUnary::ShiftLeftI32x4 { count } => {
                    (
                        16,
                        Kind::PackedShiftLeftU32x4 { count: *count },
                        keys.packed_shift_left_u32x4,
                    )
                }
                IntegerUnary::ShiftRightLogicalU32x4 { count }
                | IntegerUnary::ShiftRightLogicalI32x4 { count } => (
                    16,
                    Kind::PackedShiftRightLogicalU32x4 { count: *count },
                    keys.packed_shift_right_logical_u32x4,
                ),
                IntegerUnary::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { count } => (
                    16,
                    Kind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg {
                        count: *count,
                    },
                    keys.packed_convert_f32x4_to_i32x4_saturating_reg,
                ),
                IntegerUnary::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { count } => (
                    16,
                    Kind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                        count: *count,
                    },
                    keys.packed_convert_f32x4_to_i32x4_saturating_reg,
                ),
                IntegerUnary::ShiftLeftI16x8 { count } => (
                    16,
                    Kind::PackedShiftLeftI16x8 { count: *count },
                    keys.packed_shift_left_i16x8,
                ),
                IntegerUnary::ShiftRightLogicalI16x8 { count } => (
                    16,
                    Kind::PackedShiftRightLogicalI16x8 { count: *count },
                    keys.packed_shift_right_logical_i16x8,
                ),
                IntegerUnary::ShiftLeftU64x2 { count } => (
                    16,
                    Kind::PackedShiftLeftU64x2 { count: *count },
                    keys.packed_shift_left_u64x2,
                ),
                IntegerUnary::ShiftRightLogicalU64x2 { count } => (
                    16,
                    Kind::PackedShiftRightLogicalU64x2 { count: *count },
                    keys.packed_shift_right_logical_u64x2,
                ),
                IntegerUnary::ShiftLeftBytesU8x16 { count } => (
                    16,
                    Kind::PackedShiftLeftBytesU8x16 { count: *count },
                    keys.packed_shift_left_bytes_u8x16,
                ),
                IntegerUnary::ShiftRightBytesU8x16 { count } => (
                    16,
                    Kind::PackedShiftRightBytesU8x16 { count: *count },
                    keys.packed_shift_right_bytes_u8x16,
                ),
                IntegerUnary::ShuffleU32x4 { control } => (
                    16,
                    Kind::PackedShuffleU32x4 { control: *control },
                    keys.packed_shuffle_u32x4,
                ),
                IntegerUnary::WidenI16x4ToI32x4 => (
                    8,
                    Kind::PackedWidenI16x4ToI32x4,
                    keys.packed_widen_i16x4_to_i32x4,
                ),
                IntegerUnary::NarrowI32x4ToI16x4Saturating => (
                    16,
                    Kind::PackedNarrowI32x4ToI16x4Saturating,
                    keys.packed_narrow_i32x4_to_i16x4_saturating,
                ),
                IntegerUnary::Deinterleave3U8x16 => (
                    48,
                    Kind::PackedDeinterleave3U8x16,
                    keys.packed_deinterleave3_u8x16,
                ),
                IntegerUnary::Interleave3U8x16 => (
                    48,
                    Kind::PackedInterleave3U8x16,
                    keys.packed_interleave3_u8x16,
                ),
                IntegerUnary::Deinterleave4U8x16 => (
                    64,
                    Kind::PackedDeinterleave4U8x16,
                    keys.packed_deinterleave4_u8x16,
                ),
                IntegerUnary::Interleave4U8x16 => (
                    64,
                    Kind::PackedInterleave4U8x16,
                    keys.packed_interleave4_u8x16,
                ),
                IntegerUnary::Interleave4U8x8 => (
                    32,
                    Kind::PackedInterleave4U8x8,
                    keys.packed_interleave4_u8x8,
                ),
                IntegerUnary::WidenDupU8x4ToI16x8 => (
                    4,
                    Kind::PackedWidenDupU8x4ToI16x8,
                    keys.packed_widen_dup_u8x4_to_i16x8,
                ),
                IntegerUnary::RoundingShiftRightArithmeticI32x4 { count } => (
                    16,
                    Kind::PackedRoundingShiftRightArithmeticI32x4 { count: *count },
                    keys.packed_rounding_shift_right_i32x4,
                ),
                IntegerUnary::WidenLowI16x8ToI32x4 => (
                    16,
                    Kind::PackedWidenLowI16x8ToI32x4,
                    keys.packed_widen_low_i16x8_to_i32x4,
                ),
                IntegerUnary::WidenHighI16x8ToI32x4 => (
                    16,
                    Kind::PackedWidenHighI16x8ToI32x4,
                    keys.packed_widen_high_i16x8_to_i32x4,
                ),
                IntegerUnary::MovemaskU8x16 => {
                    (16, Kind::PackedMovemaskU8x16, keys.packed_movemask_u8x16)
                }
                IntegerUnary::MovemaskU32x4 => {
                    (16, Kind::PackedMovemaskU32x4, keys.packed_movemask_u32x4)
                }
                IntegerUnary::MovemaskU64x2 => {
                    (16, Kind::PackedMovemaskU64x2, keys.packed_movemask_u64x2)
                }
                IntegerUnary::LoadLeU32x4 => (16, Kind::PackedBitOrU32x4, keys.packed_bit_or_u32x4),
                IntegerUnary::LoadLeI16x8
                | IntegerUnary::StoreLeI16x8
                | IntegerUnary::LoadLeU16x8
                | IntegerUnary::StoreLeU16x8
                | IntegerUnary::LoadLeI32x4
                | IntegerUnary::StoreLeI32x4
                | IntegerUnary::StoreLeU32x4
                | IntegerUnary::CastU16x8ToI16x8
                | IntegerUnary::CastI16x8ToU16x8
                | IntegerUnary::CastU32x4ToI32x4
                | IntegerUnary::CastI32x4ToU32x4
                | IntegerUnary::CastU64x2ToU8x16
                | IntegerUnary::CastU8x16ToU64x2 => {
                    (16, Kind::PackedCopy128Reg, keys.packed_copy_128_reg)
                }
                IntegerUnary::ReduceAddU8x16
                | IntegerUnary::ReduceMinU8x16
                | IntegerUnary::ReduceMaxU8x16
                | IntegerUnary::ReduceAddI16x8
                | IntegerUnary::ReduceMinI16x8
                | IntegerUnary::ReduceMaxI16x8
                | IntegerUnary::ReduceMinU16x8
                | IntegerUnary::ReduceMaxU16x8
                | IntegerUnary::ReduceAddI32x4
                | IntegerUnary::ReduceMinI32x4
                | IntegerUnary::ReduceMaxI32x4
                | IntegerUnary::ReduceMinU32x4
                | IntegerUnary::ReduceMaxU32x4 => (
                    16,
                    Kind::PackedReduceIntReg {
                        op: packed_int_reduce_op(*operation).ok_or_else(invalid)?,
                    },
                    keys.packed_reduce_int_reg,
                ),
                IntegerUnary::ShiftRightArithmeticI16x16 { .. }
                | IntegerUnary::ShiftRightArithmeticI32x8 { .. }
                | IntegerUnary::WidenU8x16ToI16x16
                | IntegerUnary::WidenI16x8ToI32x8
                | IntegerUnary::WidenU8x8ToI32x8
                | IntegerUnary::WidenLowInLanesU8x32ToI16x16
                | IntegerUnary::WidenHighInLanesU8x32ToI16x16
                | IntegerUnary::LowHalfU8x32
                | IntegerUnary::HighHalfU8x32
                | IntegerUnary::LowHalfI16x16
                | IntegerUnary::HighHalfI16x16
                | IntegerUnary::LowHalfI32x8
                | IntegerUnary::HighHalfI32x8
                | IntegerUnary::ShiftRightLogicalI32x8 { .. }
                | IntegerUnary::LoadLeI32x8
                | IntegerUnary::BitcastI32x8ToU8x32
                | IntegerUnary::ShiftLeftI16x16 { .. }
                | IntegerUnary::ShiftRightLogicalI16x16 { .. }
                | IntegerUnary::BitcastI16x16ToU8x32
                | IntegerUnary::BitcastU8x32ToI16x16
                | IntegerUnary::MovemaskU8x32
                | IntegerUnary::AbsI8x32
                | IntegerUnary::BitcastI8x32ToU8x32
                | IntegerUnary::BitcastU8x32ToI8x32 => {
                    unreachable!("handled by emit_int256")
                }
            };
            let key = key.ok_or_else(invalid)?;
            let inputs = if matches!(operation, IntegerUnary::LoadLeU32x4) {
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
            let (kind, key) = match operation {
                FloatBinary::AddF32x4 => (Kind::PackedAddF32x4, keys.packed_add_f32x4),
                FloatBinary::SubF32x4 => (Kind::PackedSubF32x4, keys.packed_sub_f32x4),
                FloatBinary::MulF32x4 => (Kind::PackedMulF32x4, keys.packed_mul_f32x4),
                FloatBinary::DivF32x4 => (Kind::PackedDivF32x4, keys.packed_div_f32x4),
                FloatBinary::AddF64x2 => (Kind::PackedAddF64x2, keys.packed_add_f64x2),
                FloatBinary::SubF64x2 => (Kind::PackedSubF64x2, keys.packed_sub_f64x2),
                FloatBinary::MulF64x2 => (Kind::PackedMulF64x2, keys.packed_mul_f64x2),
                FloatBinary::DivF64x2 => (Kind::PackedDivF64x2, keys.packed_div_f64x2),
                FloatBinary::MinF32x4 => (Kind::PackedMinF32x4, keys.packed_min_f32x4),
                FloatBinary::MaxF32x4 => (Kind::PackedMaxF32x4, keys.packed_max_f32x4),
                FloatBinary::MinF64x2 => (Kind::PackedMinF64x2, keys.packed_min_f64x2),
                FloatBinary::MaxF64x2 => (Kind::PackedMaxF64x2, keys.packed_max_f64x2),
                FloatBinary::CmpEqF32x4 => (Kind::PackedCmpEqF32x4, keys.packed_cmpeq_f32x4),
                FloatBinary::CmpLtF32x4 => (Kind::PackedCmpLtF32x4, keys.packed_cmplt_f32x4),
                FloatBinary::CmpLeF32x4 => (Kind::PackedCmpLeF32x4, keys.packed_cmple_f32x4),
                FloatBinary::CmpEqF64x2 => (Kind::PackedCmpEqF64x2, keys.packed_cmpeq_f64x2),
                FloatBinary::CmpLtF64x2 => (Kind::PackedCmpLtF64x2, keys.packed_cmplt_f64x2),
                FloatBinary::CmpLeF64x2 => (Kind::PackedCmpLeF64x2, keys.packed_cmple_f64x2),
                FloatBinary::AddF32x16
                | FloatBinary::MulF32x16
                | FloatBinary::AddF32x8
                | FloatBinary::SubF32x8
                | FloatBinary::MulF32x8
                | FloatBinary::MinF32x8
                | FloatBinary::MaxF32x8
                | FloatBinary::ConcatPairF32x4ToF32x8
                | FloatBinary::CmpEqF32x8
                | FloatBinary::CmpLtF32x8
                | FloatBinary::CmpLeF32x8 => {
                    unreachable!("handled by emit_f32x8")
                }
            };
            let key = key.ok_or_else(invalid)?;
            (result, vec![(left, 16), (right, 16)], kind, key)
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
                FloatUnary::SqrtF32x4 => (Kind::PackedSqrtF32x4, keys.packed_sqrt_f32x4),
                FloatUnary::NegF32x4 => (Kind::PackedNegF32x4, keys.packed_neg_f32x4),
                FloatUnary::ShuffleF32x4 { control } => (
                    Kind::PackedShuffleU32x4 { control: *control },
                    keys.packed_shuffle_u32x4,
                ),
                FloatUnary::SqrtF64x2 => (Kind::PackedSqrtF64x2, keys.packed_sqrt_f64x2),
                FloatUnary::ConvertI32x4ToF32x4 => (
                    Kind::PackedConvertI32x4ToF32x4,
                    keys.packed_convert_i32x4_to_f32x4,
                ),
                FloatUnary::ConvertF16x8ToF32x8 | FloatUnary::ConvertF32x8ToF16x8 => {
                    unreachable!("handled by emit_int256")
                }
                FloatUnary::ConvertF16x4ToF32x4 => (
                    Kind::PackedConvertF16x4ToF32x4Reg,
                    keys.packed_convert_f16x4_f32x4_reg,
                ),
                FloatUnary::ConvertF32x4ToF16x4 => (
                    Kind::PackedConvertF32x4ToF16x4Reg,
                    keys.packed_convert_f16x4_f32x4_reg,
                ),
                FloatUnary::ConvertF32x4ToI32x4Saturating => (
                    Kind::PackedConvertF32x4ToI32x4Saturating,
                    keys.packed_convert_f32x4_to_i32x4_saturating,
                ),
                FloatUnary::AbsF32x4 => (
                    Kind::PackedAbsF32x4Reg,
                    keys.packed_convert_f32x4_to_i32x4_saturating_reg,
                ),
                FloatUnary::AbsF64x2 => (
                    Kind::PackedAbsF64x2Reg,
                    keys.packed_convert_f32x4_to_i32x4_saturating_reg,
                ),
                FloatUnary::NegF64x2 => (
                    Kind::PackedNegF64x2Reg,
                    keys.packed_convert_f32x4_to_i32x4_saturating_reg,
                ),
                FloatUnary::HsumF32x4
                | FloatUnary::HminF32x4
                | FloatUnary::HmaxF32x4
                | FloatUnary::HsumF64x2
                | FloatUnary::HminF64x2
                | FloatUnary::HmaxF64x2 => (
                    Kind::PackedReduceFloatReg {
                        op: packed_float_reduce_op(*operation).ok_or_else(invalid)?,
                    },
                    keys.packed_convert_f32x4_to_i32x4_saturating_reg,
                ),
                FloatUnary::LoadLeF32x4
                | FloatUnary::StoreLeF32x4
                | FloatUnary::LoadLeF64x2
                | FloatUnary::StoreLeF64x2 => (Kind::PackedCopy128Reg, keys.packed_copy_128_reg),
                FloatUnary::SplatF32x8
                | FloatUnary::HsumF32x8
                | FloatUnary::ConvertF32x8ToI32x8Saturating
                | FloatUnary::ConvertI32x8ToF32x8
                | FloatUnary::LowHalfF32x8
                | FloatUnary::HighHalfF32x8
                | FloatUnary::NegF32x8 => {
                    unreachable!("handled by emit_f32x8")
                }
            };
            let key = key.ok_or_else(invalid)?;
            let bytes = if *operation == FloatUnary::ConvertF16x4ToF32x4 {
                8
            } else {
                16
            };
            (result, vec![(arg, bytes)], kind, key)
        }
        LegalizedScalarInstructionKind::PackedIntegerTernary {
            result,
            operation,
            a: first_operand,
            b: second_operand,
            c: third_operand,
        } => {
            terminal_semantics::packed_integer_ternary_array_type(
                geometry.iter(),
                result.structural_type,
                *operation,
                terminal_semantics::PackedArrayRole::Result,
            )
            .ok_or_else(invalid)?;
            let (kind, key, input_bytes) = match operation {
                IntegerTernary::TableLookup2U8x16 => (
                    Kind::PackedTableLookup2U8x16,
                    keys.packed_table_lookup_2_u8x16,
                    16,
                ),
                IntegerTernary::MulAddI16x8 => (
                    Kind::PackedMulAddI16x8Reg,
                    keys.packed_mul_add_i16x8_reg,
                    16,
                ),
                IntegerTernary::MulSubI16x8 => (
                    Kind::PackedMulSubI16x8Reg,
                    keys.packed_mul_add_i16x8_reg,
                    16,
                ),
                IntegerTernary::WidenMulAddU8x8ToU16x8 => (
                    Kind::PackedWidenMulAddU8x8ToU16x8Reg,
                    keys.packed_mul_add_i16x8_reg,
                    8,
                ),
                IntegerTernary::UdotAddU8x16ToU32x4 => (
                    Kind::PackedUdotAddU8x16ToU32x4,
                    keys.packed_dot_add_u8x16_to_u32x4,
                    16,
                ),
                IntegerTernary::SdotAddI8x16ToI32x4 => (
                    Kind::PackedSdotAddI8x16ToI32x4,
                    keys.packed_dot_add_u8x16_to_u32x4,
                    16,
                ),
                IntegerTernary::SdotAddI8x32ToI32x8
                | IntegerTernary::UsdotAddU8I8x64ToI32x16
                | IntegerTernary::UsdotAddU8I8x32ToI32x8 => {
                    unreachable!("handled by emit_int256")
                }
                IntegerTernary::UsdotAddU8I8x16ToI32x4 => (
                    Kind::PackedUsdotAddU8I8x16ToI32x4,
                    keys.packed_usdot_add_u8_i8x16_to_i32x4,
                    16,
                ),
            };
            let key = key.ok_or_else(invalid)?;
            let inputs = vec![
                (first_operand, input_bytes),
                (second_operand, input_bytes),
                (third_operand, 16),
            ];
            (result, inputs, kind, key)
        }
        LegalizedScalarInstructionKind::PackedFloatTernary {
            result,
            operation,
            a: first_operand,
            b: second_operand,
            c: third_operand,
        } => {
            terminal_semantics::packed_float_ternary_operand_type(
                geometry.iter(),
                result.structural_type,
                *operation,
                terminal_semantics::PackedFloatRole::Result,
            )
            .ok_or_else(invalid)?;
            let (kind, key) = match operation {
                FloatTernary::FmaF32x4 => (Kind::PackedFmaF32x4, keys.packed_fma_f32x4),
                FloatTernary::FmaF64x2 => (Kind::PackedFmaF64x2, keys.packed_fma_f64x2),
                FloatTernary::BitSelectF32x4 => {
                    (Kind::PackedBitSelectF32x4, keys.packed_bit_select_f32x4)
                }
                FloatTernary::FmaF32x16 | FloatTernary::FmaF32x8 | FloatTernary::BitSelectF32x8 => {
                    unreachable!("handled by emit_f32x8")
                }
            };
            let key = key.ok_or_else(invalid)?;
            let inputs = vec![
                (first_operand, 16),
                (second_operand, 16),
                (third_operand, 16),
            ];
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
        let selected_id = (!argument.path.iter().any(|segment| {
            matches!(
                segment,
                terminal_psi::StructuralPathSegment::RuntimeIndex { .. }
            )
        }))
        .then(|| {
            terminal_semantics::runtime_structural_copy_type(
                geometry.iter(),
                root,
                &argument.path,
                None,
            )
        })
        .flatten()
        .ok_or_else(invalid)?;
        let selected = geometry.declaration(selected_id).map_err(|_| invalid())?;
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
        let projected = leaf_copy::project_operand(source, row, builder, argument, &[])?;
        if projected.pointer.is_none()
            && projected.indices.is_empty()
            && let Some(vreg) = builder.transport.packed_vector_chunk(
                argument.place,
                projected.byte_offset,
                expected_bytes,
            )
        {
            inputs.push(PackedInput::Vector(vreg));
            continue;
        }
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

    if let LegalizedScalarInstructionKind::PackedIntegerUnary {
        operation:
            deinterleave_op @ (PackedIntegerUnaryOperation::Deinterleave3U8x16
            | PackedIntegerUnaryOperation::Deinterleave4U8x16),
        ..
    } = &row.kind
        && let Some(vec_spec) = builder.transport.vector_ssa.spec(result.place)
        && vec_spec.chunk_bytes == 16
        && vec_spec.total_bytes == result_shape.byte_size
        && let [
            PackedInput::Memory {
                pointer,
                place,
                offset,
                bytes,
            },
        ] = inputs.as_slice()
    {
        let (deinterleave_kind, deinterleave_semantic, plane_count) =
            if *deinterleave_op == PackedIntegerUnaryOperation::Deinterleave3U8x16 {
                (
                    SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs,
                    selected_instructions::MachineSemanticKind::PackedDeinterleave3U8x16MemToRegs,
                    3usize,
                )
            } else {
                (
                    SelectedInstructionKind::PackedDeinterleave4U8x16MemToRegs,
                    selected_instructions::MachineSemanticKind::PackedDeinterleave4U8x16MemToRegs,
                    4usize,
                )
            };
        let deinterleave_key = builder
            .constraints
            .for_semantic(deinterleave_semantic)
            .ok_or_else(invalid)?;
        let vector_type = vec_u128_scalar_type();
        let mut deinterleave_operands = [VirtualRegisterId(0); 5];
        deinterleave_operands[0] = *pointer;
        for plane_index in 0..plane_count {
            deinterleave_operands[1 + plane_index] =
                push_typed_scratch(builder, deinterleave_key, 1 + plane_index, vector_type)?;
        }
        memory(
            builder,
            row,
            *place,
            *offset,
            *bytes,
            SelectedMemoryAccessRole::ReadPlace,
        )?;
        builder.emit(
            deinterleave_kind,
            deinterleave_key,
            &deinterleave_operands[..1 + plane_count],
            provenance(row),
        )?;
        for plane_index in 0..plane_count {
            builder.transport.push_packed_vector(
                result.place,
                (plane_index as u32) * 16,
                16,
                deinterleave_operands[1 + plane_index],
            );
        }
        return Ok(());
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
    let x86_features = builder
        .wide_features
        .union(builder.x86_deployment_features.with_implied());
    if packed_register_path_supported(target_env, x86_features, &row.kind)
        && matches!(result_shape.byte_size, 4 | 8 | 16)
        && all_inputs_loadable
        && let Some((reg_kind, reg_key)) = packed_reg_equivalent(kind, builder.constraints)
    {
        let packed_load_128 = builder.constraints.packed_load_128;
        let packed_load_64_zero_extend = builder.constraints.packed_load_64_zero_extend;
        let packed_load_32_zero_extend = builder.constraints.packed_load_32_zero_extend;
        let packed_store_128 = builder.constraints.packed_store_128;
        let packed_store_64 = builder.constraints.packed_store_64;
        let packed_store_32 = builder.constraints.packed_store_32;
        let packed_to_gpr64 = builder.constraints.packed_to_gpr64;
        let packed_high_to_gpr64 = builder.constraints.packed_high_to_gpr64;
        let gpr_store = builder.constraints.store;
        let copy_i64 = builder.constraints.copy_i64;
        let can_load_all = inputs.iter().all(|input| match input {
            PackedInput::Vector(_) => true,
            PackedInput::Memory { bytes: 16, .. } => packed_load_128.is_some(),
            PackedInput::Memory { bytes: 8, .. } => packed_load_64_zero_extend.is_some(),
            PackedInput::Memory { bytes: 4, .. } => packed_load_32_zero_extend.is_some(),
            PackedInput::Memory { .. } => false,
        });
        let vector_ssa_owned = result_shape.byte_size == 16
            && builder
                .transport
                .vector_ssa
                .spec(result.place)
                .is_some_and(|spec| spec.total_bytes == 16 && spec.chunk_bytes == 16);
        let returns_in_gprs = !vector_ssa_owned
            && can_load_all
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
        let local_vector_only = vector_ssa_owned
            || (!returns_in_gprs
                && can_load_all
                && matches!(result_shape.byte_size, 8 | 16)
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
                                source,
                                inst,
                                target,
                                result_shape.byte_size,
                                builder.constraints,
                                target_env,
                                x86_features,
                            )
                        },
                    ));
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
                    | PackedIntegerUnaryOperation::MovemaskU8x16
                    | PackedIntegerUnaryOperation::MovemaskU32x4
                    | PackedIntegerUnaryOperation::MovemaskU64x2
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
                    PackedInput::Vector(vector_reg) => {
                        vec_operands[vec_len] = vector_reg;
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
                        let vector_reg = push_typed_scratch(builder, load_key, 1, vec_ty)?;
                        memory(
                            builder,
                            row,
                            place,
                            offset,
                            bytes,
                            SelectedMemoryAccessRole::ReadPlace,
                        )?;
                        builder.emit(
                            load_kind,
                            load_key,
                            &[pointer, vector_reg],
                            provenance(row),
                        )?;
                        vec_operands[vec_len] = vector_reg;
                        vec_len += 1;
                    }
                }
            }
            if matches!(
                reg_kind,
                SelectedInstructionKind::PackedReduceIntReg { .. }
                    | SelectedInstructionKind::PackedMovemaskU8x16Reg
                    | SelectedInstructionKind::PackedMovemaskU32x4Reg
                    | SelectedInstructionKind::PackedMovemaskU64x2Reg
            ) {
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
                let low_reg = push_typed_scratch(builder, to_gpr_lo, 1, gpr_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedToGpr64,
                    to_gpr_lo,
                    &[vout, low_reg],
                    provenance(row),
                )?;
                match result_shape.byte_size {
                    16 => {
                        let to_gpr_hi = packed_high_to_gpr64.ok_or_else(invalid)?;
                        let high_reg = push_typed_scratch(builder, to_gpr_hi, 1, gpr_ty)?;
                        builder.emit(
                            SelectedInstructionKind::PackedHighToGpr64,
                            to_gpr_hi,
                            &[vout, high_reg],
                            provenance(row),
                        )?;
                        builder
                            .transport
                            .fragments
                            .push(super::super::TransportFragment {
                                place: result.place,
                                byte_offset: 0,
                                byte_size: 8,
                                register: low_reg,
                            });
                        builder
                            .transport
                            .fragments
                            .push(super::super::TransportFragment {
                                place: result.place,
                                byte_offset: 8,
                                byte_size: 8,
                                register: high_reg,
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
                                register: low_reg,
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
                            &[low_reg, lo32],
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
                    .push_packed_vector(result.place, 0, result_shape.byte_size, vout);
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
