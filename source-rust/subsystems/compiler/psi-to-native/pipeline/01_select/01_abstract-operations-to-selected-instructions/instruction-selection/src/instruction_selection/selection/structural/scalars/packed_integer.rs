use super::super::*;
use super::packed_f32x8::{
    emit_f32x8, gpr_u64_scalar_type, is_f32x8_op, push_typed_scratch, vec_u128_scalar_type,
};
use crate::instruction_selection::native_geometry::NativeFunction;
use crate::instruction_selection::selection::reference_input;
use selected_instructions::PackedShuffleFastPattern;
use semantic_vocabulary::{PackedIntegerBinaryOperation, PackedIntegerUnaryOperation};
use terminal_psi::StructuralAccess;
use terminal_semantics::PackedArrayRole;

pub(crate) fn emit(
    source: &NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    if is_f32x8_op(&row.kind) {
        return emit_f32x8(source, row, builder);
    }
    let geometry = source.geometry();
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
                PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4
                | PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4 => (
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
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4 => (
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
                | PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4 => (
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
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4 => (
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
                PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating => (
                    SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16Saturating,
                    builder
                        .constraints
                        .keys
                        .packed_narrow_pair_i16x8_to_u8x16_saturating
                        .ok_or_else(invalid)?,
                ),
            };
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
                semantic_vocabulary::PackedFloatBinaryOperation::AddF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::SubF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::MulF32x8 => {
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
                semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x4ToI32x4Saturating => (
                    SelectedInstructionKind::PackedConvertF32x4ToI32x4Saturating,
                    builder
                        .constraints
                        .keys
                        .packed_convert_f32x4_to_i32x4_saturating
                        .ok_or_else(invalid)?,
                ),
                semantic_vocabulary::PackedFloatUnaryOperation::SplatF32x8
                | semantic_vocabulary::PackedFloatUnaryOperation::HsumF32x8 => {
                    unreachable!("handled by emit_f32x8")
                }
            };
            (result, vec![(arg, 16)], kind, key)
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
                semantic_vocabulary::PackedFloatTernaryOperation::FmaF32x8 => {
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
        let root = reference_input::root_type(source, argument.place).ok_or_else(invalid)?;
        let (_, selected) =
            terminal_semantics::canonical_static_projection(geometry.iter(), root, &argument.path)
                .ok_or_else(invalid)?;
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
        if argument.access != StructuralAccess::SharedBorrow
            || argument.place == result.place
            || shape.byte_size != expected_bytes
        {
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
        let keys = builder.constraints.keys.clone();
        let can_load_all = inputs.iter().all(|input| match input {
            PackedInput::Vector(_) => true,
            PackedInput::Memory { bytes: 16, .. } => keys.packed_load_128.is_some(),
            PackedInput::Memory { bytes: 8, .. } => keys.packed_load_64_zero_extend.is_some(),
            PackedInput::Memory { bytes: 4, .. } => keys.packed_load_32_zero_extend.is_some(),
            PackedInput::Memory { .. } => false,
        });
        let returns_in_gprs = can_load_all
            && keys.packed_to_gpr64.is_some()
            && (result_shape.byte_size != 16 || keys.packed_high_to_gpr64.is_some())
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
            && keys.packed_load_128.is_some()
            && keys.packed_load_64_zero_extend.is_some()
            && keys.packed_load_32_zero_extend.is_some()
            && keys.packed_store_128.is_some()
            && keys.packed_store_64.is_some()
            && keys.packed_store_32.is_some()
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
                            &keys,
                            target_env,
                        )
                    },
                );
        let store_key = match result_shape.byte_size {
            16 => keys.packed_store_128,
            8 => keys.packed_store_64,
            4 => keys.packed_store_32,
            _ => None,
        };
        let force_register_path = matches!(
            row.kind,
            LegalizedScalarInstructionKind::PackedIntegerBinary {
                operation: PackedIntegerBinaryOperation::AvgU8x8
                    | PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8,
                ..
            } | LegalizedScalarInstructionKind::PackedIntegerUnary {
                operation: PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. },
                ..
            } | LegalizedScalarInstructionKind::PackedIntegerTernary {
                operation: semantic_vocabulary::PackedIntegerTernaryOperation::MulAddI16x8
                    | semantic_vocabulary::PackedIntegerTernaryOperation::MulSubI16x8
                    | semantic_vocabulary::PackedIntegerTernaryOperation::WidenMulAddU8x8ToU16x8,
                ..
            }
        );
        if returns_in_gprs
            || local_vector_only
            || ((any_vector_input || force_register_path) && can_load_all && store_key.is_some())
        {
            let vec_ty = vec_u128_scalar_type();
            let mut vec_operands = Vec::with_capacity(inputs.len() + 1);
            for input in &inputs {
                match *input {
                    PackedInput::Vector(v) => vec_operands.push(v),
                    PackedInput::Memory {
                        pointer,
                        place,
                        offset,
                        bytes,
                    } => {
                        let (load_kind, load_key) = match bytes {
                            16 => (
                                SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                                keys.packed_load_128.ok_or_else(invalid)?,
                            ),
                            8 => (
                                SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset: 0 },
                                keys.packed_load_64_zero_extend.ok_or_else(invalid)?,
                            ),
                            4 => (
                                SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset: 0 },
                                keys.packed_load_32_zero_extend.ok_or_else(invalid)?,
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
                        vec_operands.push(v);
                    }
                }
            }
            let vout = push_typed_scratch(builder, reg_key, vec_operands.len(), vec_ty)?;
            vec_operands.push(vout);
            builder.emit(reg_kind, reg_key, &vec_operands, provenance(row))?;
            if returns_in_gprs {
                let gpr_ty = gpr_u64_scalar_type();
                let to_gpr_lo = keys.packed_to_gpr64.ok_or_else(invalid)?;
                let lo = push_typed_scratch(builder, to_gpr_lo, 1, gpr_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedToGpr64,
                    to_gpr_lo,
                    &[vout, lo],
                    provenance(row),
                )?;
                match result_shape.byte_size {
                    16 => {
                        let to_gpr_hi = keys.packed_high_to_gpr64.ok_or_else(invalid)?;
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
                            keys.copy_i64,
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
    let mut operands = Vec::with_capacity(inputs.len() + 2);
    let mut reads = Vec::with_capacity(inputs.len());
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
        operands.push(pointer);
        reads.push((place, offset, bytes));
    }

    let slot = builder.transport.push_structural_local_slot(
        row.operation,
        result.place,
        result_shape.byte_size,
        result_shape.alignment,
    );
    let destination = local_storage::address(builder, row, slot, 0, result_shape.byte_size, false)?;
    operands.push(destination);
    let scratch_count = match kind {
        SelectedInstructionKind::PackedShuffleGeneralI16x8 { .. }
        | SelectedInstructionKind::PackedMovemaskU8x16
        | SelectedInstructionKind::PackedMovemaskU32x4
        | SelectedInstructionKind::PackedMovemaskU64x2 => 1,
        _ => 0,
    };
    for _ in 0..scratch_count {
        let scratch_operand = operands.len();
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
        operands.push(scratch);
    }
    for (place, offset, bytes) in reads {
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
    builder.emit(kind, key, &operands, provenance(row))?;
    builder.transport.pointers.push((result.place, destination));
    Ok(())
}

fn packed_reg_equivalent(
    kind: SelectedInstructionKind,
    keys: &selected_instructions::SelectedConstraintKeys,
) -> Option<(
    SelectedInstructionKind,
    register_model::RegisterConstraintKey,
)> {
    use SelectedInstructionKind as K;
    match kind {
        K::PackedAddI16x8 => Some((K::PackedAddI16x8Reg, keys.packed_add_i16x8_reg?)),
        K::PackedSubI16x8 => Some((K::PackedSubI16x8Reg, keys.packed_sub_i16x8_reg?)),
        K::PackedMulI16x8 => Some((K::PackedMulI16x8Reg, keys.packed_mul_i16x8_reg?)),
        K::PackedShuffleI16x8 { lanes } => Some((
            K::PackedShuffleI16x8Reg { lanes },
            keys.packed_shuffle_i16x8_reg?,
        )),
        K::PackedShuffleGeneralI16x8 { lanes } => Some((
            K::PackedShuffleGeneralI16x8Reg { lanes },
            keys.packed_shuffle_general_i16x8_reg?,
        )),
        K::PackedWidenU8x8ToI16x8 | K::PackedWidenU8x4ToI16x8 => Some((
            K::PackedWidenU8x8ToI16x8Reg,
            keys.packed_widen_u8x8_to_i16x8_reg?,
        )),
        K::PackedWidenI16x4ToI32x4 => Some((
            K::PackedWidenI16x4ToI32x4Reg,
            keys.packed_widen_i16x4_to_i32x4_reg?,
        )),
        K::PackedWidenLowI16x8ToI32x4 => Some((
            K::PackedWidenLowI16x8ToI32x4Reg,
            keys.packed_widen_low_i16x8_to_i32x4_reg?,
        )),
        K::PackedWidenHighI16x8ToI32x4 => Some((
            K::PackedWidenHighI16x8ToI32x4Reg,
            keys.packed_widen_high_i16x8_to_i32x4_reg?,
        )),
        K::PackedWidenDupU8x4ToI16x8 => Some((
            K::PackedWidenDupU8x4ToI16x8Reg,
            keys.packed_widen_dup_u8x4_to_i16x8_reg?,
        )),
        K::PackedNarrowI16x8ToU8x8Saturating | K::PackedNarrowI16x8ToU8x4Saturating => Some((
            K::PackedNarrowI16x8ToU8x8SaturatingReg,
            keys.packed_narrow_i16x8_to_u8x8_saturating_reg?,
        )),
        K::PackedNarrowI32x4ToI16x4Saturating => Some((
            K::PackedNarrowI32x4ToI16x4SaturatingReg,
            keys.packed_narrow_i32x4_to_i16x4_saturating_reg?,
        )),
        K::PackedPackI32x4PairToI16x8Saturating => Some((
            K::PackedPackI32x4PairToI16x8SaturatingReg,
            keys.packed_pack_i32x4_pair_to_i16x8_saturating_reg?,
        )),
        K::PackedNarrowPairI16x8ToU8x16Saturating => Some((
            K::PackedNarrowPairI16x8ToU8x16SaturatingReg,
            keys.packed_narrow_pair_i16x8_to_u8x16_saturating_reg?,
        )),
        K::PackedConcatU8x8 => Some((K::PackedConcatU8x8Reg, keys.packed_concat_u8x8_reg?)),
        K::PackedWidenAddU8x8ToI16x8 | K::PackedWidenAddLowU8x16ToI16x8 => Some((
            K::PackedWidenAddU8x8ToI16x8Reg,
            keys.packed_abs_diff_i16x8_reg?,
        )),
        K::PackedWidenAddHighU8x16ToI16x8 => Some((
            K::PackedWidenAddHighU8x16ToI16x8Reg,
            keys.packed_abs_diff_i16x8_reg?,
        )),
        K::PackedMulAddI16x8Reg => Some((K::PackedMulAddI16x8Reg, keys.packed_mul_add_i16x8_reg?)),
        K::PackedMulSubI16x8Reg => Some((K::PackedMulSubI16x8Reg, keys.packed_mul_add_i16x8_reg?)),
        K::PackedWidenMulU8x8ToU16x8Reg => Some((
            K::PackedWidenMulU8x8ToU16x8Reg,
            keys.packed_abs_diff_i16x8_reg?,
        )),
        K::PackedWidenMulAddU8x8ToU16x8Reg => Some((
            K::PackedWidenMulAddU8x8ToU16x8Reg,
            keys.packed_mul_add_i16x8_reg?,
        )),
        K::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { count } => Some((
            K::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { count },
            keys.packed_convert_f32x4_to_i32x4_saturating_reg?,
        )),
        K::PackedMulHighI16x8 => Some((K::PackedMulHighI16x8Reg, keys.packed_mul_high_i16x8_reg?)),
        K::PackedMulHighRoundScaleI16x8 => Some((
            K::PackedMulHighRoundScaleI16x8Reg,
            keys.packed_mul_high_round_scale_i16x8_reg?,
        )),
        K::PackedAddU64x2 => Some((K::PackedAddU64x2Reg, keys.packed_add_u64x2_reg?)),
        K::PackedSubU64x2 => Some((K::PackedSubU64x2Reg, keys.packed_sub_u64x2_reg?)),
        K::PackedMaxI16x8 => Some((K::PackedMaxI16x8Reg, keys.packed_max_i16x8_reg?)),
        K::PackedCmpEqI16x8 => Some((K::PackedCmpEqI16x8Reg, keys.packed_cmpeq_i16x8_reg?)),
        K::PackedShiftRightArithmeticI16x8 { count } => Some((
            K::PackedShiftRightArithmeticI16x8Reg { count },
            keys.packed_shift_right_i16x8_reg?,
        )),
        K::PackedAddU8x16 => Some((K::PackedAddU8x16Reg, keys.packed_add_u8x16_reg?)),
        K::PackedSubU8x16 => Some((K::PackedSubU8x16Reg, keys.packed_sub_u8x16_reg?)),
        K::PackedMinU8x16 => Some((K::PackedMinU8x16Reg, keys.packed_min_u8x16_reg?)),
        K::PackedMaxU8x16 => Some((K::PackedMaxU8x16Reg, keys.packed_max_u8x16_reg?)),
        K::PackedCmpEqU8x16 => Some((K::PackedCmpEqU8x16Reg, keys.packed_cmpeq_u8x16_reg?)),
        K::PackedCmpGtI8x16 => Some((K::PackedCmpGtI8x16Reg, keys.packed_cmpgt_i8x16_reg?)),
        K::PackedBitAndU8x16 => Some((K::PackedBitAndU8x16Reg, keys.packed_bit_and_u8x16_reg?)),
        K::PackedBitOrU8x16 => Some((K::PackedBitOrU8x16Reg, keys.packed_bit_or_u8x16_reg?)),
        K::PackedTblU8x16 => Some((K::PackedTblU8x16Reg, keys.packed_tbl_u8x16_reg?)),
        K::PackedAlignRightBytesU8x16 { count } => Some((
            K::PackedAlignRightBytesU8x16Reg { count },
            keys.packed_align_right_bytes_u8x16_reg?,
        )),
        K::PackedMinI16x8 => Some((K::PackedMinI16x8Reg, keys.packed_min_i16x8_reg?)),
        K::PackedCmpGtI16x8 => Some((K::PackedCmpGtI16x8Reg, keys.packed_cmpgt_i16x8_reg?)),
        K::PackedBitAndI16x8 => Some((K::PackedBitAndI16x8Reg, keys.packed_bit_and_i16x8_reg?)),
        K::PackedBitAndNotI16x8 => Some((
            K::PackedBitAndNotI16x8Reg,
            keys.packed_bit_andnot_i16x8_reg?,
        )),
        K::PackedAbsDiffI16x8 => Some((K::PackedAbsDiffI16x8Reg, keys.packed_abs_diff_i16x8_reg?)),
        K::PackedAbsI16x8 => Some((K::PackedAbsI16x8Reg, keys.packed_abs_i16x8_reg?)),
        K::PackedSqrtF32x4 => Some((K::PackedSqrtF32x4Reg, keys.packed_sqrt_f32x4_reg?)),
        K::PackedNegF32x4 => Some((K::PackedNegF32x4Reg, keys.packed_neg_f32x4_reg?)),
        K::PackedSqrtF64x2 => Some((K::PackedSqrtF64x2Reg, keys.packed_sqrt_f64x2_reg?)),
        K::PackedConvertI32x4ToF32x4 => Some((
            K::PackedConvertI32x4ToF32x4Reg,
            keys.packed_convert_i32x4_to_f32x4_reg?,
        )),
        K::PackedConvertF32x4ToI32x4Saturating => Some((
            K::PackedConvertF32x4ToI32x4SaturatingReg,
            keys.packed_convert_f32x4_to_i32x4_saturating_reg?,
        )),
        K::PackedAddU32x4 => Some((K::PackedAddU32x4Reg, keys.packed_add_u32x4_reg?)),
        K::PackedSubI32x4 => Some((K::PackedSubI32x4Reg, keys.packed_sub_i32x4_reg?)),
        K::PackedMulI32x4 => Some((K::PackedMulI32x4Reg, keys.packed_mul_i32x4_reg?)),
        K::PackedShiftLeftU32x4 { count } => Some((
            K::PackedShiftLeftU32x4Reg { count },
            keys.packed_shift_left_u32x4_reg?,
        )),
        K::PackedShiftRightLogicalU32x4 { count } => Some((
            K::PackedShiftRightLogicalU32x4Reg { count },
            keys.packed_shift_right_logical_u32x4_reg?,
        )),
        K::PackedShiftLeftI16x8 { count } => Some((
            K::PackedShiftLeftI16x8Reg { count },
            keys.packed_shift_left_i16x8_reg?,
        )),
        K::PackedShiftRightLogicalI16x8 { count } => Some((
            K::PackedShiftRightLogicalI16x8Reg { count },
            keys.packed_shift_right_logical_i16x8_reg?,
        )),
        K::PackedShiftLeftU64x2 { count } => Some((
            K::PackedShiftLeftU64x2Reg { count },
            keys.packed_shift_left_u64x2_reg?,
        )),
        K::PackedShiftRightLogicalU64x2 { count } => Some((
            K::PackedShiftRightLogicalU64x2Reg { count },
            keys.packed_shift_right_logical_u64x2_reg?,
        )),
        K::PackedShiftLeftBytesU8x16 { count } => Some((
            K::PackedShiftLeftBytesU8x16Reg { count },
            keys.packed_shift_left_bytes_u8x16_reg?,
        )),
        K::PackedShiftRightBytesU8x16 { count } => Some((
            K::PackedShiftRightBytesU8x16Reg { count },
            keys.packed_shift_right_bytes_u8x16_reg?,
        )),
        K::PackedShuffleU32x4 { control } => Some((
            K::PackedShuffleU32x4Reg { control },
            keys.packed_shuffle_u32x4_reg?,
        )),
        K::PackedShiftRightArithmeticI32x4 { count } => Some((
            K::PackedShiftRightArithmeticI32x4Reg { count },
            keys.packed_shift_right_i32x4_reg?,
        )),
        K::PackedRoundingShiftRightArithmeticI32x4 { count } => Some((
            K::PackedRoundingShiftRightArithmeticI32x4Reg { count },
            keys.packed_rounding_shift_right_i32x4_reg?,
        )),
        K::PackedBitAndU32x4 => Some((K::PackedBitAndU32x4Reg, keys.packed_bit_and_u32x4_reg?)),
        K::PackedBitAndNotU32x4 => Some((
            K::PackedBitAndNotU32x4Reg,
            keys.packed_bit_andnot_u32x4_reg?,
        )),
        K::PackedBitXorU32x4 => Some((K::PackedBitXorU32x4Reg, keys.packed_bit_xor_u32x4_reg?)),
        K::PackedBitOrU32x4 => Some((K::PackedBitOrU32x4Reg, keys.packed_bit_or_u32x4_reg?)),
        K::PackedCmpEqU32x4 => Some((K::PackedCmpEqU32x4Reg, keys.packed_cmpeq_u32x4_reg?)),
        K::PackedCmpGtI32x4 => Some((K::PackedCmpGtI32x4Reg, keys.packed_cmpgt_i32x4_reg?)),
        K::PackedUdotU8x16ToU32x4 => Some((
            K::PackedUdotU8x16ToU32x4Reg,
            keys.packed_udot_u8x16_to_u32x4_reg?,
        )),
        K::PackedBitXorU64x2 => Some((K::PackedBitXorU64x2Reg, keys.packed_bit_xor_u64x2_reg?)),
        K::PackedClmulStepU64x2 => Some((
            K::PackedClmulStepU64x2Reg,
            keys.packed_clmul_step_u64x2_reg?,
        )),
        K::PackedAddF32x4 => Some((K::PackedAddF32x4Reg, keys.packed_add_f32x4_reg?)),
        K::PackedSubF32x4 => Some((K::PackedSubF32x4Reg, keys.packed_sub_f32x4_reg?)),
        K::PackedMulF32x4 => Some((K::PackedMulF32x4Reg, keys.packed_mul_f32x4_reg?)),
        K::PackedDivF32x4 => Some((K::PackedDivF32x4Reg, keys.packed_div_f32x4_reg?)),
        K::PackedFmaF32x4 => Some((K::PackedFmaF32x4Reg, keys.packed_fma_f32x4_reg?)),
        K::PackedBitSelectF32x4 => Some((
            K::PackedBitSelectF32x4Reg,
            keys.packed_bit_select_f32x4_reg?,
        )),
        K::PackedFmaF64x2 => Some((K::PackedFmaF64x2Reg, keys.packed_fma_f64x2_reg?)),
        K::PackedTableLookup2U8x16 => Some((
            K::PackedTableLookup2U8x16Reg,
            keys.packed_table_lookup_2_u8x16_reg?,
        )),
        K::PackedAbsI8x16 => Some((K::PackedAbsI8x16Reg, keys.packed_abs_i8x16_reg?)),
        K::PackedAbsI32x4 => Some((K::PackedAbsI32x4Reg, keys.packed_abs_i32x4_reg?)),
        K::PackedAddF64x2 => Some((K::PackedAddF64x2Reg, keys.packed_add_f64x2_reg?)),
        K::PackedSubF64x2 => Some((K::PackedSubF64x2Reg, keys.packed_sub_f64x2_reg?)),
        K::PackedMulF64x2 => Some((K::PackedMulF64x2Reg, keys.packed_mul_f64x2_reg?)),
        K::PackedDivF64x2 => Some((K::PackedDivF64x2Reg, keys.packed_div_f64x2_reg?)),
        K::PackedMinF32x4 => Some((K::PackedMinF32x4Reg, keys.packed_min_f32x4_reg?)),
        K::PackedMaxF32x4 => Some((K::PackedMaxF32x4Reg, keys.packed_max_f32x4_reg?)),
        K::PackedMinF64x2 => Some((K::PackedMinF64x2Reg, keys.packed_min_f64x2_reg?)),
        K::PackedMaxF64x2 => Some((K::PackedMaxF64x2Reg, keys.packed_max_f64x2_reg?)),
        K::PackedSaturatingAddU8x16 => Some((
            K::PackedSaturatingAddU8x16Reg,
            keys.packed_saturating_add_u8x16_reg?,
        )),
        K::PackedSaturatingSubU8x16 => Some((
            K::PackedSaturatingSubU8x16Reg,
            keys.packed_saturating_sub_u8x16_reg?,
        )),
        K::PackedSaturatingAddI8x16 => Some((
            K::PackedSaturatingAddI8x16Reg,
            keys.packed_saturating_add_i8x16_reg?,
        )),
        K::PackedSaturatingSubI8x16 => Some((
            K::PackedSaturatingSubI8x16Reg,
            keys.packed_saturating_sub_i8x16_reg?,
        )),
        K::PackedSaturatingAddI16x8 => Some((
            K::PackedSaturatingAddI16x8Reg,
            keys.packed_saturating_add_i16x8_reg?,
        )),
        K::PackedSaturatingSubI16x8 => Some((
            K::PackedSaturatingSubI16x8Reg,
            keys.packed_saturating_sub_i16x8_reg?,
        )),
        K::PackedSaturatingAddU16x8 => Some((
            K::PackedSaturatingAddU16x8Reg,
            keys.packed_saturating_add_u16x8_reg?,
        )),
        K::PackedSaturatingSubU16x8 => Some((
            K::PackedSaturatingSubU16x8Reg,
            keys.packed_saturating_sub_u16x8_reg?,
        )),
        K::PackedMinI8x16 => Some((K::PackedMinI8x16Reg, keys.packed_min_i8x16_reg?)),
        K::PackedMaxI8x16 => Some((K::PackedMaxI8x16Reg, keys.packed_max_i8x16_reg?)),
        K::PackedMinU16x8 => Some((K::PackedMinU16x8Reg, keys.packed_min_u16x8_reg?)),
        K::PackedMaxU16x8 => Some((K::PackedMaxU16x8Reg, keys.packed_max_u16x8_reg?)),
        K::PackedMinI32x4 => Some((K::PackedMinI32x4Reg, keys.packed_min_i32x4_reg?)),
        K::PackedMaxI32x4 => Some((K::PackedMaxI32x4Reg, keys.packed_max_i32x4_reg?)),
        K::PackedMinU32x4 => Some((K::PackedMinU32x4Reg, keys.packed_min_u32x4_reg?)),
        K::PackedMaxU32x4 => Some((K::PackedMaxU32x4Reg, keys.packed_max_u32x4_reg?)),
        K::PackedAvgU8x16 => Some((K::PackedAvgU8x16Reg, keys.packed_avg_u8x16_reg?)),
        K::PackedAvgU16x8 => Some((K::PackedAvgU16x8Reg, keys.packed_avg_u16x8_reg?)),
        K::PackedMulHighU16x8 => Some((K::PackedMulHighU16x8Reg, keys.packed_mul_high_u16x8_reg?)),
        K::PackedMulAddWordsToI32x4 => Some((
            K::PackedMulAddWordsToI32x4Reg,
            keys.packed_mul_add_words_to_i32x4_reg?,
        )),
        K::PackedCmpEqU64x2 => Some((K::PackedCmpEqU64x2Reg, keys.packed_cmpeq_u64x2_reg?)),
        K::PackedCmpGtI64x2 => Some((K::PackedCmpGtI64x2Reg, keys.packed_cmpgt_i64x2_reg?)),
        K::PackedCmpEqF32x4 => Some((K::PackedCmpEqF32x4Reg, keys.packed_cmpeq_f32x4_reg?)),
        K::PackedCmpLtF32x4 => Some((K::PackedCmpLtF32x4Reg, keys.packed_cmplt_f32x4_reg?)),
        K::PackedCmpLeF32x4 => Some((K::PackedCmpLeF32x4Reg, keys.packed_cmple_f32x4_reg?)),
        K::PackedCmpEqF64x2 => Some((K::PackedCmpEqF64x2Reg, keys.packed_cmpeq_f64x2_reg?)),
        K::PackedCmpLtF64x2 => Some((K::PackedCmpLtF64x2Reg, keys.packed_cmplt_f64x2_reg?)),
        K::PackedCmpLeF64x2 => Some((K::PackedCmpLeF64x2Reg, keys.packed_cmple_f64x2_reg?)),
        _ => None,
    }
}

fn packed_instruction_primitive(
    kind: &LegalizedScalarInstructionKind,
) -> Option<language_core::sealed_intrinsics::PackedIntegerPrimitive> {
    use language_core::sealed_intrinsics::PackedIntegerPrimitive as P;
    use semantic_vocabulary::{
        PackedFloatBinaryOperation as FB, PackedFloatTernaryOperation as FT,
        PackedFloatUnaryOperation as FU,
    };
    match kind {
        LegalizedScalarInstructionKind::PackedIntegerBinary { operation, .. } => {
            Some(match operation {
                PackedIntegerBinaryOperation::WrappingAddI16x8 => P::WrappingAddI16x8,
                PackedIntegerBinaryOperation::WrappingSubI16x8 => P::WrappingSubI16x8,
                PackedIntegerBinaryOperation::ShuffleI16x8 { .. } => P::UnpackLowWords,
                PackedIntegerBinaryOperation::WrappingAddU8x16 => P::WrappingAddU8x16,
                PackedIntegerBinaryOperation::MinI16x8 => P::MinI16x8,
                PackedIntegerBinaryOperation::CmpGtI16x8 => P::CmpGtI16x8,
                PackedIntegerBinaryOperation::BitAndI16x8 => P::BitAndI16x8,
                PackedIntegerBinaryOperation::BitAndNotI16x8 => P::BitAndNotI16x8,
                PackedIntegerBinaryOperation::WrappingAddU32x4 => P::WrappingAddU32x4,
                PackedIntegerBinaryOperation::WrappingAddI32x4 => P::WrappingAddI32x4,
                PackedIntegerBinaryOperation::UdotU8x16ToU32x4 => P::UdotU8x16ToU32x4,
                PackedIntegerBinaryOperation::BitXorU64x2 => P::BitXorU64x2,
                PackedIntegerBinaryOperation::ClmulStepU64x2 => P::ClmulStepU64x2,
                PackedIntegerBinaryOperation::AbsDiffI16x8 => P::AbsDiffI16x8,
                PackedIntegerBinaryOperation::WrappingMulI16x8 => P::WrappingMulI16x8,
                PackedIntegerBinaryOperation::MulHighI16x8 => P::MulHighI16x8,
                PackedIntegerBinaryOperation::MulHighRoundScaleI16x8 => P::MulHighRoundScaleI16x8,
                PackedIntegerBinaryOperation::WrappingAddU64x2 => P::WrappingAddU64x2,
                PackedIntegerBinaryOperation::WrappingSubU64x2 => P::WrappingSubU64x2,
                PackedIntegerBinaryOperation::MaxI16x8 => P::MaxI16x8,
                PackedIntegerBinaryOperation::CmpEqI16x8 => P::CmpEqI16x8,
                PackedIntegerBinaryOperation::ShuffleBytesU8x16 => P::ShuffleBytesU8x16,
                PackedIntegerBinaryOperation::AlignRightBytesU8x16 { .. } => {
                    P::AlignRightBytesU8x16
                }
                PackedIntegerBinaryOperation::BitOrU8x16 => P::BitOrU8x16,
                PackedIntegerBinaryOperation::CmpEqU8x16 => P::CmpEqU8x16,
                PackedIntegerBinaryOperation::CmpGtI8x16 => P::CmpGtI8x16,
                PackedIntegerBinaryOperation::BitAndU8x16 => P::BitAndU8x16,
                PackedIntegerBinaryOperation::BitAndU32x4 => P::BitAndU32x4,
                PackedIntegerBinaryOperation::BitAndNotU32x4 => P::BitAndNotU32x4,
                PackedIntegerBinaryOperation::BitXorU32x4 => P::BitXorU32x4,
                PackedIntegerBinaryOperation::BitOrU32x4 => P::BitOrU32x4,
                PackedIntegerBinaryOperation::BitAndI32x4 => P::BitAndI32x4,
                PackedIntegerBinaryOperation::BitAndNotI32x4 => P::BitAndNotI32x4,
                PackedIntegerBinaryOperation::BitOrI32x4 => P::BitOrI32x4,
                PackedIntegerBinaryOperation::BitXorI32x4 => P::BitXorI32x4,
                PackedIntegerBinaryOperation::BitOrI16x8 => P::BitOrI16x8,
                PackedIntegerBinaryOperation::BitXorI16x8 => P::BitXorI16x8,
                PackedIntegerBinaryOperation::BitAndU16x8 => P::BitAndU16x8,
                PackedIntegerBinaryOperation::BitAndNotU16x8 => P::BitAndNotU16x8,
                PackedIntegerBinaryOperation::BitOrU16x8 => P::BitOrU16x8,
                PackedIntegerBinaryOperation::BitXorU16x8 => P::BitXorU16x8,
                PackedIntegerBinaryOperation::BitAndI8x16 => P::BitAndI8x16,
                PackedIntegerBinaryOperation::BitAndNotI8x16 => P::BitAndNotI8x16,
                PackedIntegerBinaryOperation::BitOrI8x16 => P::BitOrI8x16,
                PackedIntegerBinaryOperation::BitXorI8x16 => P::BitXorI8x16,
                PackedIntegerBinaryOperation::BitAndNotU8x16 => P::BitAndNotU8x16,
                PackedIntegerBinaryOperation::WrappingSubU8x16 => P::WrappingSubU8x16,
                PackedIntegerBinaryOperation::MinU8x16 => P::MinU8x16,
                PackedIntegerBinaryOperation::MaxU8x16 => P::MaxU8x16,
                PackedIntegerBinaryOperation::CmpEqU32x4 => P::CmpEqU32x4,
                PackedIntegerBinaryOperation::CmpGtI32x4 => P::CmpGtI32x4,
                PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4 => {
                    P::UnpackLowDoublewordsU32x4
                }
                PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4 => {
                    P::UnpackHighDoublewordsU32x4
                }
                PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4 => P::UnpackLowQuadwordsU32x4,
                PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4 => {
                    P::UnpackHighQuadwordsU32x4
                }
                PackedIntegerBinaryOperation::WrappingMulI32x4 => P::WrappingMulI32x4,
                PackedIntegerBinaryOperation::WrappingSubI32x4 => P::WrappingSubI32x4,
                PackedIntegerBinaryOperation::WrappingSubU32x4 => P::WrappingSubU32x4,
                PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating => {
                    P::PackI32x4PairToI16x8Saturating
                }
                PackedIntegerBinaryOperation::ConcatU8x8 => P::ConcatU8x8,
                PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8 => P::WidenAddU8x8ToI16x8,
                PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8 => P::WidenAddLowU8x16ToI16x8,
                PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8 => {
                    P::WidenAddHighU8x16ToI16x8
                }
                PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8 => P::WidenMulU8x8ToU16x8,
                PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating => {
                    P::NarrowPairI16x8ToU8x16Saturating
                }
                PackedIntegerBinaryOperation::SaturatingAddU8x16 => P::SaturatingAddU8x16,
                PackedIntegerBinaryOperation::SaturatingSubU8x16 => P::SaturatingSubU8x16,
                PackedIntegerBinaryOperation::SaturatingAddI8x16 => P::SaturatingAddI8x16,
                PackedIntegerBinaryOperation::SaturatingSubI8x16 => P::SaturatingSubI8x16,
                PackedIntegerBinaryOperation::SaturatingAddI16x8 => P::SaturatingAddI16x8,
                PackedIntegerBinaryOperation::SaturatingSubI16x8 => P::SaturatingSubI16x8,
                PackedIntegerBinaryOperation::SaturatingAddU16x8 => P::SaturatingAddU16x8,
                PackedIntegerBinaryOperation::SaturatingSubU16x8 => P::SaturatingSubU16x8,
                PackedIntegerBinaryOperation::MinI8x16 => P::MinI8x16,
                PackedIntegerBinaryOperation::MaxI8x16 => P::MaxI8x16,
                PackedIntegerBinaryOperation::MinU16x8 => P::MinU16x8,
                PackedIntegerBinaryOperation::MaxU16x8 => P::MaxU16x8,
                PackedIntegerBinaryOperation::MinI32x4 => P::MinI32x4,
                PackedIntegerBinaryOperation::MaxI32x4 => P::MaxI32x4,
                PackedIntegerBinaryOperation::MinU32x4 => P::MinU32x4,
                PackedIntegerBinaryOperation::MaxU32x4 => P::MaxU32x4,
                PackedIntegerBinaryOperation::AvgU8x16 | PackedIntegerBinaryOperation::AvgU8x8 => {
                    P::AvgU8x16
                }
                PackedIntegerBinaryOperation::AvgU16x8 => P::AvgU16x8,
                PackedIntegerBinaryOperation::MulHighU16x8 => P::MulHighU16x8,
                PackedIntegerBinaryOperation::MulAddWordsToI32x4 => P::MulAddWordsToI32x4,
                PackedIntegerBinaryOperation::CmpEqU64x2 => P::CmpEqU64x2,
                PackedIntegerBinaryOperation::CmpGtI64x2 => P::CmpGtI64x2,
                PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4 => {
                    P::UnpackLowDoublewordsI32x4
                }
                PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4 => {
                    P::UnpackHighDoublewordsI32x4
                }
                PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4 => P::UnpackLowQuadwordsI32x4,
                PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4 => {
                    P::UnpackHighQuadwordsI32x4
                }
            })
        }
        LegalizedScalarInstructionKind::PackedIntegerUnary { operation, .. } => {
            Some(match operation {
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { .. } => P::ShiftRightI16x8,
                PackedIntegerUnaryOperation::WidenU8x8ToI16x8 => P::WidenU8x8ToI16x8,
                PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating => {
                    P::NarrowI16x8ToU8x8Saturating
                }
                PackedIntegerUnaryOperation::WidenU8x4ToI16x8 => P::WidenU8x4ToI16x8,
                PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating => {
                    P::NarrowI16x8ToU8x4Saturating
                }
                PackedIntegerUnaryOperation::AbsI16x8 => P::AbsI16x8,
                PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. } => P::ShiftRightI32x4,
                PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. } => P::ShiftLeftU32x4,
                PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. } => {
                    P::ShiftRightLogicalU32x4
                }
                PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. } => P::ShiftLeftI32x4,
                PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. } => {
                    P::ShiftRightLogicalI32x4
                }
                PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating {
                    ..
                } => P::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating,
                PackedIntegerUnaryOperation::ShiftLeftI16x8 { .. } => P::ShiftLeftI16x8,
                PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { .. } => {
                    P::ShiftRightLogicalI16x8
                }
                PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. } => P::ShiftLeftU64x2,
                PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. } => {
                    P::ShiftRightLogicalU64x2
                }
                PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. } => P::ShiftLeftBytesU8x16,
                PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. } => P::ShiftRightBytesU8x16,
                PackedIntegerUnaryOperation::ShuffleU32x4 { .. } => P::ShuffleU32x4,
                PackedIntegerUnaryOperation::WidenI16x4ToI32x4 => P::WidenI16x4ToI32x4,
                PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating => {
                    P::NarrowI32x4ToI16x4Saturating
                }
                PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 => P::WidenDupU8x4ToI16x8,
                PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { .. } => {
                    P::RoundingShiftRightI32x4
                }
                PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 => P::WidenLowI16x8ToI32x4,
                PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 => P::WidenHighI16x8ToI32x4,
                PackedIntegerUnaryOperation::AbsI8x16 => P::AbsI8x16,
                PackedIntegerUnaryOperation::AbsI32x4 => P::AbsI32x4,
                PackedIntegerUnaryOperation::LoadLeU32x4 => P::LoadLeU32x4,
                PackedIntegerUnaryOperation::LoadI16x4ZeroExtend => P::LoadI16x4ZeroExtend,
                PackedIntegerUnaryOperation::Deinterleave3U8x16 => P::Deinterleave3U8x16,
                PackedIntegerUnaryOperation::Interleave3U8x16 => P::Interleave3U8x16,
                PackedIntegerUnaryOperation::Deinterleave4U8x16 => P::Deinterleave4U8x16,
                PackedIntegerUnaryOperation::Interleave4U8x16 => P::Interleave4U8x16,
                PackedIntegerUnaryOperation::Interleave4U8x8 => P::Interleave4U8x8,
                PackedIntegerUnaryOperation::MovemaskU8x16 => P::MovemaskU8x16,
                PackedIntegerUnaryOperation::MovemaskU32x4 => P::MovemaskU32x4,
                PackedIntegerUnaryOperation::MovemaskU64x2 => P::MovemaskU64x2,
            })
        }
        LegalizedScalarInstructionKind::PackedIntegerTernary { operation, .. } => {
            Some(match operation {
                semantic_vocabulary::PackedIntegerTernaryOperation::TableLookup2U8x16 => {
                    P::TableLookup2U8x16
                }
                semantic_vocabulary::PackedIntegerTernaryOperation::MulAddI16x8 => P::MulAddI16x8,
                semantic_vocabulary::PackedIntegerTernaryOperation::MulSubI16x8 => P::MulSubI16x8,
                semantic_vocabulary::PackedIntegerTernaryOperation::WidenMulAddU8x8ToU16x8 => {
                    P::WidenMulAddU8x8ToU16x8
                }
            })
        }
        LegalizedScalarInstructionKind::PackedFloatBinary { operation, .. } => {
            Some(match operation {
                FB::AddF32x4 => P::AddF32x4,
                FB::SubF32x4 => P::SubF32x4,
                FB::MulF32x4 => P::MulF32x4,
                FB::DivF32x4 => P::DivF32x4,
                FB::AddF64x2 => P::AddF64x2,
                FB::SubF64x2 => P::SubF64x2,
                FB::MulF64x2 => P::MulF64x2,
                FB::DivF64x2 => P::DivF64x2,
                FB::CmpEqF32x4 => P::CmpEqF32x4,
                FB::CmpLtF32x4 => P::CmpLtF32x4,
                FB::CmpLeF32x4 => P::CmpLeF32x4,
                FB::CmpEqF64x2 => P::CmpEqF64x2,
                FB::CmpLtF64x2 => P::CmpLtF64x2,
                FB::CmpLeF64x2 => P::CmpLeF64x2,
                FB::MinF32x4 => P::MinF32x4,
                FB::MaxF32x4 => P::MaxF32x4,
                FB::MinF64x2 => P::MinF64x2,
                FB::MaxF64x2 => P::MaxF64x2,
                FB::AddF32x8 => P::AddF32x8,
                FB::SubF32x8 => P::SubF32x8,
                FB::MulF32x8 => P::MulF32x8,
            })
        }
        LegalizedScalarInstructionKind::PackedFloatUnary { operation, .. } => {
            Some(match operation {
                FU::SqrtF32x4 => P::SqrtF32x4,
                FU::NegF32x4 => P::NegF32x4,
                FU::ShuffleF32x4 { .. } => P::ShuffleF32x4,
                FU::SqrtF64x2 => P::SqrtF64x2,
                FU::ConvertI32x4ToF32x4 => P::ConvertI32x4ToF32x4,
                FU::ConvertF32x4ToI32x4Saturating => P::ConvertF32x4ToI32x4Saturating,
                FU::SplatF32x8 => P::SplatF32x8,
                FU::HsumF32x8 => P::HsumF32x8,
            })
        }
        LegalizedScalarInstructionKind::PackedFloatTernary { operation, .. } => {
            Some(match operation {
                FT::FmaF32x4 => P::FmaF32x4,
                FT::FmaF64x2 => P::FmaF64x2,
                FT::BitSelectF32x4 => P::BitSelectF32x4,
                FT::FmaF32x8 => P::FmaF32x8,
            })
        }
        _ => None,
    }
}

fn packed_register_path_supported(
    target_env: target::NativeTarget,
    kind: &LegalizedScalarInstructionKind,
) -> bool {
    match target_env.architecture {
        target::Architecture::Aarch64 => true,
        target::Architecture::X86_64 => {
            packed_instruction_primitive(kind).is_some_and(|primitive| {
                target::check_packed_primitive_for_x86(
                    primitive,
                    target::X86FeatureSet::BASELINE_X86_64,
                )
                .is_ok()
            })
        }
        target::Architecture::Wasm32 | target::Architecture::Wasm64 => false,
    }
}

fn packed_consumer_admits_vector(
    inst: &LegalizedScalarInstruction,
    target: semantic_vocabulary::PlaceId,
    target_bytes: u32,
    keys: &selected_instructions::SelectedConstraintKeys,
    target_env: target::NativeTarget,
) -> bool {
    if !packed_register_path_supported(target_env, &inst.kind) || is_f32x8_op(&inst.kind) {
        return false;
    }
    let check_arg = |arg: &terminal_psi::StructuralArgument, expected_bytes: u32| -> bool {
        if arg.place != target {
            return true;
        }
        arg.access == StructuralAccess::SharedBorrow
            && arg.path.is_empty()
            && expected_bytes == target_bytes
    };
    match &inst.kind {
        LegalizedScalarInstructionKind::PackedIntegerBinary {
            result,
            operation,
            left,
            right,
        } => {
            if result.place == target {
                return false;
            }
            let (sel_kind, lb, rb) = match operation {
                PackedIntegerBinaryOperation::WrappingAddI16x8 => {
                    (SelectedInstructionKind::PackedAddI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::WrappingSubI16x8 => {
                    (SelectedInstructionKind::PackedSubI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::ShuffleI16x8 { lanes } => {
                    if PackedShuffleFastPattern::from_lanes(*lanes).is_some() {
                        (
                            SelectedInstructionKind::PackedShuffleI16x8 { lanes: *lanes },
                            16,
                            16,
                        )
                    } else {
                        (
                            SelectedInstructionKind::PackedShuffleGeneralI16x8 { lanes: *lanes },
                            16,
                            16,
                        )
                    }
                }
                PackedIntegerBinaryOperation::WrappingAddU8x16 => {
                    (SelectedInstructionKind::PackedAddU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::MinI16x8 => {
                    (SelectedInstructionKind::PackedMinI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::CmpGtI16x8 => {
                    (SelectedInstructionKind::PackedCmpGtI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::BitAndI16x8 => {
                    (SelectedInstructionKind::PackedBitAndI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::BitAndNotI16x8 => {
                    (SelectedInstructionKind::PackedBitAndNotI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::WrappingAddU32x4
                | PackedIntegerBinaryOperation::WrappingAddI32x4 => {
                    (SelectedInstructionKind::PackedAddU32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::UdotU8x16ToU32x4 => {
                    (SelectedInstructionKind::PackedUdotU8x16ToU32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::BitXorU64x2 => {
                    (SelectedInstructionKind::PackedBitXorU64x2, 16, 16)
                }
                PackedIntegerBinaryOperation::ClmulStepU64x2 => {
                    (SelectedInstructionKind::PackedClmulStepU64x2, 16, 16)
                }
                PackedIntegerBinaryOperation::AbsDiffI16x8 => {
                    (SelectedInstructionKind::PackedAbsDiffI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::WrappingMulI16x8 => {
                    (SelectedInstructionKind::PackedMulI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::MulHighI16x8 => {
                    (SelectedInstructionKind::PackedMulHighI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::MulHighRoundScaleI16x8 => (
                    SelectedInstructionKind::PackedMulHighRoundScaleI16x8,
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::WrappingAddU64x2 => {
                    (SelectedInstructionKind::PackedAddU64x2, 16, 16)
                }
                PackedIntegerBinaryOperation::WrappingSubU64x2 => {
                    (SelectedInstructionKind::PackedSubU64x2, 16, 16)
                }
                PackedIntegerBinaryOperation::MaxI16x8 => {
                    (SelectedInstructionKind::PackedMaxI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::CmpEqI16x8 => {
                    (SelectedInstructionKind::PackedCmpEqI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::ShuffleBytesU8x16 => {
                    (SelectedInstructionKind::PackedTblU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::AlignRightBytesU8x16 { count } => (
                    SelectedInstructionKind::PackedAlignRightBytesU8x16 { count: *count },
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::BitOrU8x16 => {
                    (SelectedInstructionKind::PackedBitOrU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::CmpEqU8x16 => {
                    (SelectedInstructionKind::PackedCmpEqU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::CmpGtI8x16 => {
                    (SelectedInstructionKind::PackedCmpGtI8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::BitAndU8x16 => {
                    (SelectedInstructionKind::PackedBitAndU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::BitAndU32x4
                | PackedIntegerBinaryOperation::BitAndI32x4
                | PackedIntegerBinaryOperation::BitAndU16x8
                | PackedIntegerBinaryOperation::BitAndI8x16 => {
                    (SelectedInstructionKind::PackedBitAndU32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::BitAndNotU32x4
                | PackedIntegerBinaryOperation::BitAndNotI32x4
                | PackedIntegerBinaryOperation::BitAndNotU16x8
                | PackedIntegerBinaryOperation::BitAndNotI8x16
                | PackedIntegerBinaryOperation::BitAndNotU8x16 => {
                    (SelectedInstructionKind::PackedBitAndNotU32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::BitXorU32x4
                | PackedIntegerBinaryOperation::BitXorI32x4
                | PackedIntegerBinaryOperation::BitXorI16x8
                | PackedIntegerBinaryOperation::BitXorU16x8
                | PackedIntegerBinaryOperation::BitXorI8x16 => {
                    (SelectedInstructionKind::PackedBitXorU32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::BitOrU32x4
                | PackedIntegerBinaryOperation::BitOrI32x4
                | PackedIntegerBinaryOperation::BitOrI16x8
                | PackedIntegerBinaryOperation::BitOrU16x8
                | PackedIntegerBinaryOperation::BitOrI8x16 => {
                    (SelectedInstructionKind::PackedBitOrU32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::WrappingSubU8x16 => {
                    (SelectedInstructionKind::PackedSubU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::MinU8x16 => {
                    (SelectedInstructionKind::PackedMinU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::MaxU8x16 => {
                    (SelectedInstructionKind::PackedMaxU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::CmpEqU32x4 => {
                    (SelectedInstructionKind::PackedCmpEqU32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::CmpGtI32x4 => {
                    (SelectedInstructionKind::PackedCmpGtI32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4
                | PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4 => (
                    SelectedInstructionKind::PackedShuffleI16x8 {
                        lanes: [0, 1, 8, 9, 2, 3, 10, 11],
                    },
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4 => (
                    SelectedInstructionKind::PackedShuffleI16x8 {
                        lanes: [4, 5, 12, 13, 6, 7, 14, 15],
                    },
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4
                | PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4 => (
                    SelectedInstructionKind::PackedShuffleI16x8 {
                        lanes: [0, 1, 2, 3, 8, 9, 10, 11],
                    },
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4 => (
                    SelectedInstructionKind::PackedShuffleI16x8 {
                        lanes: [4, 5, 6, 7, 12, 13, 14, 15],
                    },
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::WrappingMulI32x4 => {
                    (SelectedInstructionKind::PackedMulI32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::WrappingSubI32x4
                | PackedIntegerBinaryOperation::WrappingSubU32x4 => {
                    (SelectedInstructionKind::PackedSubI32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating => (
                    SelectedInstructionKind::PackedPackI32x4PairToI16x8Saturating,
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::ConcatU8x8 => {
                    (SelectedInstructionKind::PackedConcatU8x8, 8, 8)
                }
                PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8 => {
                    (SelectedInstructionKind::PackedWidenAddU8x8ToI16x8, 8, 8)
                }
                PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8 => (
                    SelectedInstructionKind::PackedWidenAddLowU8x16ToI16x8,
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8 => (
                    SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8,
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8 => {
                    (SelectedInstructionKind::PackedWidenMulU8x8ToU16x8Reg, 8, 8)
                }
                PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating => (
                    SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16Saturating,
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::SaturatingAddU8x16 => {
                    (SelectedInstructionKind::PackedSaturatingAddU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::SaturatingSubU8x16 => {
                    (SelectedInstructionKind::PackedSaturatingSubU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::SaturatingAddI8x16 => {
                    (SelectedInstructionKind::PackedSaturatingAddI8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::SaturatingSubI8x16 => {
                    (SelectedInstructionKind::PackedSaturatingSubI8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::SaturatingAddI16x8 => {
                    (SelectedInstructionKind::PackedSaturatingAddI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::SaturatingSubI16x8 => {
                    (SelectedInstructionKind::PackedSaturatingSubI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::SaturatingAddU16x8 => {
                    (SelectedInstructionKind::PackedSaturatingAddU16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::SaturatingSubU16x8 => {
                    (SelectedInstructionKind::PackedSaturatingSubU16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::MinI8x16 => {
                    (SelectedInstructionKind::PackedMinI8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::MaxI8x16 => {
                    (SelectedInstructionKind::PackedMaxI8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::MinU16x8 => {
                    (SelectedInstructionKind::PackedMinU16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::MaxU16x8 => {
                    (SelectedInstructionKind::PackedMaxU16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::MinI32x4 => {
                    (SelectedInstructionKind::PackedMinI32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::MaxI32x4 => {
                    (SelectedInstructionKind::PackedMaxI32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::MinU32x4 => {
                    (SelectedInstructionKind::PackedMinU32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::MaxU32x4 => {
                    (SelectedInstructionKind::PackedMaxU32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::AvgU8x16 => {
                    (SelectedInstructionKind::PackedAvgU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::AvgU8x8 => {
                    (SelectedInstructionKind::PackedAvgU8x16, 8, 8)
                }
                PackedIntegerBinaryOperation::AvgU16x8 => {
                    (SelectedInstructionKind::PackedAvgU16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::MulHighU16x8 => {
                    (SelectedInstructionKind::PackedMulHighU16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::MulAddWordsToI32x4 => {
                    (SelectedInstructionKind::PackedMulAddWordsToI32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::CmpEqU64x2 => {
                    (SelectedInstructionKind::PackedCmpEqU64x2, 16, 16)
                }
                PackedIntegerBinaryOperation::CmpGtI64x2 => {
                    (SelectedInstructionKind::PackedCmpGtI64x2, 16, 16)
                }
            };
            packed_reg_equivalent(sel_kind, keys).is_some()
                && check_arg(left, lb)
                && check_arg(right, rb)
        }
        LegalizedScalarInstructionKind::PackedIntegerUnary {
            result,
            operation,
            source,
        } => {
            if result.place == target {
                return false;
            }
            let (sel_kind, ib) = match operation {
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { count } => (
                    SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::WidenU8x8ToI16x8 => {
                    (SelectedInstructionKind::PackedWidenU8x8ToI16x8, 8)
                }
                PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating => (
                    SelectedInstructionKind::PackedNarrowI16x8ToU8x8Saturating,
                    16,
                ),
                PackedIntegerUnaryOperation::WidenU8x4ToI16x8 => {
                    (SelectedInstructionKind::PackedWidenU8x4ToI16x8, 4)
                }
                PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating => (
                    SelectedInstructionKind::PackedNarrowI16x8ToU8x4Saturating,
                    16,
                ),
                PackedIntegerUnaryOperation::AbsI16x8 => {
                    (SelectedInstructionKind::PackedAbsI16x8, 16)
                }
                PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { count } => (
                    SelectedInstructionKind::PackedShiftRightArithmeticI32x4 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::ShiftLeftU32x4 { count }
                | PackedIntegerUnaryOperation::ShiftLeftI32x4 { count } => (
                    SelectedInstructionKind::PackedShiftLeftU32x4 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { count }
                | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { count } => (
                    SelectedInstructionKind::PackedShiftRightLogicalU32x4 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating {
                    count,
                } => (
                    SelectedInstructionKind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg {
                        count: *count,
                    },
                    16,
                ),
                PackedIntegerUnaryOperation::ShiftLeftI16x8 { count } => (
                    SelectedInstructionKind::PackedShiftLeftI16x8 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { count } => (
                    SelectedInstructionKind::PackedShiftRightLogicalI16x8 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::ShiftLeftU64x2 { count } => (
                    SelectedInstructionKind::PackedShiftLeftU64x2 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { count } => (
                    SelectedInstructionKind::PackedShiftRightLogicalU64x2 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { count } => (
                    SelectedInstructionKind::PackedShiftLeftBytesU8x16 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { count } => (
                    SelectedInstructionKind::PackedShiftRightBytesU8x16 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::ShuffleU32x4 { control } => (
                    SelectedInstructionKind::PackedShuffleU32x4 { control: *control },
                    16,
                ),
                PackedIntegerUnaryOperation::WidenI16x4ToI32x4 => {
                    (SelectedInstructionKind::PackedWidenI16x4ToI32x4, 8)
                }
                PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating => (
                    SelectedInstructionKind::PackedNarrowI32x4ToI16x4Saturating,
                    16,
                ),
                PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 => {
                    (SelectedInstructionKind::PackedWidenDupU8x4ToI16x8, 4)
                }
                PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { count } => (
                    SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4 {
                        count: *count,
                    },
                    16,
                ),
                PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 => {
                    (SelectedInstructionKind::PackedWidenLowI16x8ToI32x4, 16)
                }
                PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 => {
                    (SelectedInstructionKind::PackedWidenHighI16x8ToI32x4, 16)
                }
                PackedIntegerUnaryOperation::AbsI8x16 => {
                    (SelectedInstructionKind::PackedAbsI8x16, 16)
                }
                PackedIntegerUnaryOperation::AbsI32x4 => {
                    (SelectedInstructionKind::PackedAbsI32x4, 16)
                }
                PackedIntegerUnaryOperation::LoadLeU32x4 => {
                    (SelectedInstructionKind::PackedBitOrU32x4, 16)
                }
                PackedIntegerUnaryOperation::LoadI16x4ZeroExtend
                | PackedIntegerUnaryOperation::Deinterleave3U8x16
                | PackedIntegerUnaryOperation::Interleave3U8x16
                | PackedIntegerUnaryOperation::Deinterleave4U8x16
                | PackedIntegerUnaryOperation::Interleave4U8x16
                | PackedIntegerUnaryOperation::Interleave4U8x8
                | PackedIntegerUnaryOperation::MovemaskU8x16
                | PackedIntegerUnaryOperation::MovemaskU32x4
                | PackedIntegerUnaryOperation::MovemaskU64x2 => return false,
            };
            packed_reg_equivalent(sel_kind, keys).is_some() && check_arg(source, ib)
        }
        LegalizedScalarInstructionKind::PackedFloatBinary {
            result,
            operation,
            left,
            right,
        } => {
            if result.place == target {
                return false;
            }
            let sel_kind = match operation {
                semantic_vocabulary::PackedFloatBinaryOperation::AddF32x4 => {
                    SelectedInstructionKind::PackedAddF32x4
                }
                semantic_vocabulary::PackedFloatBinaryOperation::SubF32x4 => {
                    SelectedInstructionKind::PackedSubF32x4
                }
                semantic_vocabulary::PackedFloatBinaryOperation::MulF32x4 => {
                    SelectedInstructionKind::PackedMulF32x4
                }
                semantic_vocabulary::PackedFloatBinaryOperation::DivF32x4 => {
                    SelectedInstructionKind::PackedDivF32x4
                }
                semantic_vocabulary::PackedFloatBinaryOperation::AddF64x2 => {
                    SelectedInstructionKind::PackedAddF64x2
                }
                semantic_vocabulary::PackedFloatBinaryOperation::SubF64x2 => {
                    SelectedInstructionKind::PackedSubF64x2
                }
                semantic_vocabulary::PackedFloatBinaryOperation::MulF64x2 => {
                    SelectedInstructionKind::PackedMulF64x2
                }
                semantic_vocabulary::PackedFloatBinaryOperation::DivF64x2 => {
                    SelectedInstructionKind::PackedDivF64x2
                }
                semantic_vocabulary::PackedFloatBinaryOperation::MinF32x4 => {
                    SelectedInstructionKind::PackedMinF32x4
                }
                semantic_vocabulary::PackedFloatBinaryOperation::MaxF32x4 => {
                    SelectedInstructionKind::PackedMaxF32x4
                }
                semantic_vocabulary::PackedFloatBinaryOperation::MinF64x2 => {
                    SelectedInstructionKind::PackedMinF64x2
                }
                semantic_vocabulary::PackedFloatBinaryOperation::MaxF64x2 => {
                    SelectedInstructionKind::PackedMaxF64x2
                }
                semantic_vocabulary::PackedFloatBinaryOperation::CmpEqF32x4 => {
                    SelectedInstructionKind::PackedCmpEqF32x4
                }
                semantic_vocabulary::PackedFloatBinaryOperation::CmpLtF32x4 => {
                    SelectedInstructionKind::PackedCmpLtF32x4
                }
                semantic_vocabulary::PackedFloatBinaryOperation::CmpLeF32x4 => {
                    SelectedInstructionKind::PackedCmpLeF32x4
                }
                semantic_vocabulary::PackedFloatBinaryOperation::CmpEqF64x2 => {
                    SelectedInstructionKind::PackedCmpEqF64x2
                }
                semantic_vocabulary::PackedFloatBinaryOperation::CmpLtF64x2 => {
                    SelectedInstructionKind::PackedCmpLtF64x2
                }
                semantic_vocabulary::PackedFloatBinaryOperation::CmpLeF64x2 => {
                    SelectedInstructionKind::PackedCmpLeF64x2
                }
                semantic_vocabulary::PackedFloatBinaryOperation::AddF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::SubF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::MulF32x8 => return false,
            };
            packed_reg_equivalent(sel_kind, keys).is_some()
                && check_arg(left, 16)
                && check_arg(right, 16)
        }
        LegalizedScalarInstructionKind::PackedFloatUnary {
            result,
            operation,
            source,
        } => {
            if result.place == target {
                return false;
            }
            let sel_kind = match operation {
                semantic_vocabulary::PackedFloatUnaryOperation::SqrtF32x4 => {
                    SelectedInstructionKind::PackedSqrtF32x4
                }
                semantic_vocabulary::PackedFloatUnaryOperation::NegF32x4 => {
                    SelectedInstructionKind::PackedNegF32x4
                }
                semantic_vocabulary::PackedFloatUnaryOperation::ShuffleF32x4 { control } => {
                    SelectedInstructionKind::PackedShuffleU32x4 { control: *control }
                }
                semantic_vocabulary::PackedFloatUnaryOperation::SqrtF64x2 => {
                    SelectedInstructionKind::PackedSqrtF64x2
                }
                semantic_vocabulary::PackedFloatUnaryOperation::ConvertI32x4ToF32x4 => {
                    SelectedInstructionKind::PackedConvertI32x4ToF32x4
                }
                semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x4ToI32x4Saturating => {
                    SelectedInstructionKind::PackedConvertF32x4ToI32x4Saturating
                }
                semantic_vocabulary::PackedFloatUnaryOperation::SplatF32x8
                | semantic_vocabulary::PackedFloatUnaryOperation::HsumF32x8 => return false,
            };
            packed_reg_equivalent(sel_kind, keys).is_some() && check_arg(source, 16)
        }
        LegalizedScalarInstructionKind::PackedIntegerTernary {
            result,
            operation,
            a,
            b,
            c,
        } => {
            if result.place == target {
                return false;
            }
            let (sel_kind, a_bytes, b_bytes, c_bytes) = match operation {
                semantic_vocabulary::PackedIntegerTernaryOperation::TableLookup2U8x16 => {
                    (SelectedInstructionKind::PackedTableLookup2U8x16, 16, 16, 16)
                }
                semantic_vocabulary::PackedIntegerTernaryOperation::MulAddI16x8 => {
                    (SelectedInstructionKind::PackedMulAddI16x8Reg, 16, 16, 16)
                }
                semantic_vocabulary::PackedIntegerTernaryOperation::MulSubI16x8 => {
                    (SelectedInstructionKind::PackedMulSubI16x8Reg, 16, 16, 16)
                }
                semantic_vocabulary::PackedIntegerTernaryOperation::WidenMulAddU8x8ToU16x8 => (
                    SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg,
                    8,
                    8,
                    16,
                ),
            };
            packed_reg_equivalent(sel_kind, keys).is_some()
                && check_arg(a, a_bytes)
                && check_arg(b, b_bytes)
                && check_arg(c, c_bytes)
        }
        LegalizedScalarInstructionKind::PackedFloatTernary {
            result,
            operation,
            a,
            b,
            c,
        } => {
            if result.place == target {
                return false;
            }
            let sel_kind = match operation {
                semantic_vocabulary::PackedFloatTernaryOperation::FmaF32x4 => {
                    SelectedInstructionKind::PackedFmaF32x4
                }
                semantic_vocabulary::PackedFloatTernaryOperation::FmaF64x2 => {
                    SelectedInstructionKind::PackedFmaF64x2
                }
                semantic_vocabulary::PackedFloatTernaryOperation::BitSelectF32x4 => {
                    SelectedInstructionKind::PackedBitSelectF32x4
                }
                semantic_vocabulary::PackedFloatTernaryOperation::FmaF32x8 => return false,
            };
            packed_reg_equivalent(sel_kind, keys).is_some()
                && check_arg(a, 16)
                && check_arg(b, 16)
                && check_arg(c, 16)
        }
        _ => false,
    }
}
