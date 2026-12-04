use super::super::*;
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
                PackedIntegerBinaryOperation::ShuffleBytesU8x16 => (
                    SelectedInstructionKind::PackedTblU8x16,
                    builder
                        .constraints
                        .keys
                        .packed_tbl_u8x16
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
                PackedIntegerBinaryOperation::BitAndU32x4 => (
                    SelectedInstructionKind::PackedBitAndU32x4,
                    builder
                        .constraints
                        .keys
                        .packed_bit_and_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::BitAndNotU32x4 => (
                    SelectedInstructionKind::PackedBitAndNotU32x4,
                    builder
                        .constraints
                        .keys
                        .packed_bit_andnot_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::BitXorU32x4 => (
                    SelectedInstructionKind::PackedBitXorU32x4,
                    builder
                        .constraints
                        .keys
                        .packed_bit_xor_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::BitOrU32x4 => (
                    SelectedInstructionKind::PackedBitOrU32x4,
                    builder
                        .constraints
                        .keys
                        .packed_bit_or_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4 => (
                    SelectedInstructionKind::PackedShuffleI16x8 {
                        lanes: [0, 1, 8, 9, 2, 3, 10, 11],
                    },
                    builder
                        .constraints
                        .keys
                        .packed_shuffle_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4 => (
                    SelectedInstructionKind::PackedShuffleI16x8 {
                        lanes: [4, 5, 12, 13, 6, 7, 14, 15],
                    },
                    builder
                        .constraints
                        .keys
                        .packed_shuffle_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4 => (
                    SelectedInstructionKind::PackedShuffleI16x8 {
                        lanes: [0, 1, 2, 3, 8, 9, 10, 11],
                    },
                    builder
                        .constraints
                        .keys
                        .packed_shuffle_i16x8
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4 => (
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
                PackedIntegerBinaryOperation::WrappingSubI32x4 => (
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
                PackedIntegerBinaryOperation::ConcatU8x8 => (8, 8),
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
                PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { count } => (
                    16,
                    SelectedInstructionKind::PackedShiftRightArithmeticI32x4 { count: *count },
                    builder
                        .constraints
                        .keys
                        .packed_shift_right_i32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::ShiftLeftU32x4 { count } => (
                    16,
                    SelectedInstructionKind::PackedShiftLeftU32x4 { count: *count },
                    builder
                        .constraints
                        .keys
                        .packed_shift_left_u32x4
                        .ok_or_else(invalid)?,
                ),
                PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { count } => (
                    16,
                    SelectedInstructionKind::PackedShiftRightLogicalU32x4 { count: *count },
                    builder
                        .constraints
                        .keys
                        .packed_shift_right_logical_u32x4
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
            let (kind, key, input_bytes) = match operation {
                semantic_vocabulary::PackedFloatBinaryOperation::AddF32x4 => (
                    SelectedInstructionKind::PackedAddF32x4,
                    builder
                        .constraints
                        .keys
                        .packed_add_f32x4
                        .ok_or_else(invalid)?,
                    16,
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::SubF32x4 => (
                    SelectedInstructionKind::PackedSubF32x4,
                    builder
                        .constraints
                        .keys
                        .packed_sub_f32x4
                        .ok_or_else(invalid)?,
                    16,
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::MulF32x4 => (
                    SelectedInstructionKind::PackedMulF32x4,
                    builder
                        .constraints
                        .keys
                        .packed_mul_f32x4
                        .ok_or_else(invalid)?,
                    16,
                ),
                semantic_vocabulary::PackedFloatBinaryOperation::Dot1F32x8 => (
                    SelectedInstructionKind::PackedDot1F32x8,
                    builder
                        .constraints
                        .keys
                        .packed_dot1_f32x8
                        .ok_or_else(invalid)?,
                    32,
                ),
            };
            (result, vec![(left, input_bytes), (right, input_bytes)], kind, key)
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
                semantic_vocabulary::PackedFloatTernaryOperation::Dot1F32x64 => (
                    SelectedInstructionKind::PackedDot1F32x64,
                    builder
                        .constraints
                        .keys
                        .packed_dot1_f32x64
                        .ok_or_else(invalid)?,
                    vec![(a, 256), (b, 512), (c, 8)],
                ),
                semantic_vocabulary::PackedFloatTernaryOperation::Dot4F32x1024x2048 => (
                    SelectedInstructionKind::PackedDot4F32x1024x2048,
                    builder
                        .constraints
                        .keys
                        .packed_dot4_f32x1024x2048
                        .ok_or_else(invalid)?,
                    vec![(a, 4096), (b, 8192), (c, 16)],
                ),
            };
            (result, inputs, kind, key)
        }
        _ => return Err(invalid()),
    };

    let result_shape = geometry
        .shape(result.structural_type)
        .map_err(|_| invalid())?;
    let mut operands = Vec::with_capacity(4);
    let mut reads = Vec::with_capacity(2);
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
        operands.push(address);
        reads.push((argument.place, projected.byte_offset, expected_bytes));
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
        | SelectedInstructionKind::PackedDot1F32x64 => 1,
        SelectedInstructionKind::PackedDot4F32x1024x2048 => 3,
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
