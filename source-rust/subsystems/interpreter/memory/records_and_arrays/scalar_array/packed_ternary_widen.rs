// Executes packed ternary, widening, 256-bit integer, and extended float/integer
// SIMD operations plus deterministic IEEE 754 `minNum`/`maxNum` and binary16 codecs.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalScalarValue;
use crate::engine::execution::TerminalExecution;
use semantic_vocabulary::{
    IntegerValue, PackedIntegerBinaryOperation, PackedIntegerTernaryOperation,
};
use terminal_psi::{StructuralArgument, StructuralOperationResult};
use terminal_semantics::PackedArrayRole;

impl TerminalExecution<'_> {
    pub(super) fn execute_packed_integer_ternary(
        &mut self,
        result: &StructuralOperationResult,
        ternary_operation: PackedIntegerTernaryOperation,
        first: &StructuralArgument,
        second: &StructuralArgument,
        third: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        let types = self.structural_types();
        let result_int = terminal_semantics::packed_integer_ternary_array_type(
            types,
            result.structural_type,
            ternary_operation,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_integer_ternary_array_type(
                types,
                ty,
                ternary_operation,
                PackedArrayRole::Input,
            )
        };
        match ternary_operation {
            PackedIntegerTernaryOperation::TableLookup2U8x16 => {
                let first_table: [u64; 16] = self.packed_input_u64_lanes(first, input_check)?;
                let second_table: [u64; 16] = self.packed_input_u64_lanes(second, input_check)?;
                let lookup_indices: [u64; 16] = self.packed_input_u64_lanes(third, input_check)?;
                let elements = (0..16).map(|lane_index| {
                    let table_index = (lookup_indices[lane_index] & 0xff) as usize;
                    let lane_value = if table_index < 16 {
                        first_table[table_index] & 0xff
                    } else if table_index < 32 {
                        second_table[table_index - 16] & 0xff
                    } else {
                        0
                    };
                    Ok(TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(lane_value)),
                    })
                });
                self.publish_packed_scalar_array(result.place, result.structural_type, 16, elements)
            }
            PackedIntegerTernaryOperation::MulAddI16x8
            | PackedIntegerTernaryOperation::MulSubI16x8 => {
                let first_lanes: [i64; 8] = self.packed_input_i64_lanes(first, input_check)?;
                let second_lanes: [i64; 8] = self.packed_input_i64_lanes(second, input_check)?;
                let third_lanes: [i64; 8] = self.packed_input_i64_lanes(third, input_check)?;
                let is_sub = matches!(
                    ternary_operation,
                    PackedIntegerTernaryOperation::MulSubI16x8
                );
                let elements = (0..8).map(|lane_index| {
                    let product = (first_lanes[lane_index] as i16)
                        .wrapping_mul(second_lanes[lane_index] as i16);
                    let accumulator = third_lanes[lane_index] as i16;
                    let lane_value = if is_sub {
                        accumulator.wrapping_sub(product)
                    } else {
                        accumulator.wrapping_add(product)
                    };
                    Ok(TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(lane_value)),
                    })
                });
                self.publish_packed_scalar_array(result.place, result.structural_type, 8, elements)
            }
            PackedIntegerTernaryOperation::WidenMulAddU8x8ToU16x8 => {
                let third_check = |ty| {
                    terminal_semantics::packed_integer_ternary_array_type(
                        types,
                        ty,
                        ternary_operation,
                        PackedArrayRole::ThirdInput,
                    )
                };
                let first_lanes: [u64; 8] = self.packed_input_u64_lanes(first, input_check)?;
                let second_lanes: [u64; 8] = self.packed_input_u64_lanes(second, input_check)?;
                let third_lanes: [u64; 8] = self.packed_input_u64_lanes(third, third_check)?;
                let elements = (0..8).map(|lane_index| {
                    let product = ((first_lanes[lane_index] & 0xff) as u16)
                        * ((second_lanes[lane_index] & 0xff) as u16);
                    let accumulator = (third_lanes[lane_index] & 0xffff) as u16;
                    let lane_value = accumulator.wrapping_add(product);
                    Ok(TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(lane_value)),
                    })
                });
                self.publish_packed_scalar_array(result.place, result.structural_type, 8, elements)
            }
            PackedIntegerTernaryOperation::UdotAddU8x16ToU32x4 => {
                let third_check = |ty| {
                    terminal_semantics::packed_integer_ternary_array_type(
                        types,
                        ty,
                        ternary_operation,
                        PackedArrayRole::ThirdInput,
                    )
                };
                let first_lanes: [u64; 16] = self.packed_input_u64_lanes(first, input_check)?;
                let second_lanes: [u64; 16] = self.packed_input_u64_lanes(second, input_check)?;
                let third_lanes: [u64; 4] = self.packed_input_u64_lanes(third, third_check)?;
                let elements = (0..4).map(|lane| {
                    let base = lane * 4;
                    let mut sum = (third_lanes[lane] & 0xffff_ffff) as u32;
                    for inner_index in 0..4 {
                        let product = ((first_lanes[base + inner_index] & 0xff) as u32)
                            * ((second_lanes[base + inner_index] & 0xff) as u32);
                        sum = sum.wrapping_add(product);
                    }
                    Ok(TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(sum)),
                    })
                });
                self.publish_packed_scalar_array(result.place, result.structural_type, 4, elements)
            }
            PackedIntegerTernaryOperation::SdotAddI8x16ToI32x4
            | PackedIntegerTernaryOperation::UsdotAddU8I8x16ToI32x4 => {
                let third_check = |ty| {
                    terminal_semantics::packed_integer_ternary_array_type(
                        types,
                        ty,
                        ternary_operation,
                        PackedArrayRole::ThirdInput,
                    )
                };
                let right_check = |ty| {
                    terminal_semantics::packed_integer_ternary_array_type(
                        types,
                        ty,
                        ternary_operation,
                        PackedArrayRole::RightInput,
                    )
                };
                let first_lanes =
                    if ternary_operation == PackedIntegerTernaryOperation::UsdotAddU8I8x16ToI32x4 {
                        self.packed_input_u64_lanes::<16>(first, input_check)?
                            .map(|lane| i32::from(lane as u8))
                    } else {
                        self.packed_input_i64_lanes::<16>(first, input_check)?
                            .map(|lane| i32::from(lane as i8))
                    };
                let second_lanes = self
                    .packed_input_i64_lanes::<16>(second, right_check)?
                    .map(|lane| i32::from(lane as i8));
                let third_lanes: [i64; 4] = self.packed_input_i64_lanes(third, third_check)?;
                let elements = (0..4).map(|lane| {
                    let base = lane * 4;
                    let mut sum = third_lanes[lane] as i32;
                    for inner_index in 0..4 {
                        let product =
                            first_lanes[base + inner_index] * second_lanes[base + inner_index];
                        sum = sum.wrapping_add(product);
                    }
                    Ok(TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(sum)),
                    })
                });
                self.publish_packed_scalar_array(result.place, result.structural_type, 4, elements)
            }
            PackedIntegerTernaryOperation::UsdotAddU8I8x64ToI32x16 => {
                let unsigned_bytes = self.packed_input_u64_lanes::<64>(first, input_check)?;
                let operand_type = |root, role| {
                    terminal_semantics::packed_integer_ternary_array_type(
                        types,
                        root,
                        ternary_operation,
                        role,
                    )
                };
                let signed_bytes = self.packed_input_i64_lanes::<64>(second, |root| {
                    operand_type(root, PackedArrayRole::RightInput)
                })?;
                let accumulator = self.packed_input_i64_lanes::<16>(third, |root| {
                    operand_type(root, PackedArrayRole::ThirdInput)
                })?;
                let elements = accumulator
                    .into_iter()
                    .zip(unsigned_bytes.as_chunks::<4>().0)
                    .zip(signed_bytes.as_chunks::<4>().0)
                    .map(|((initial, unsigned_group), signed_group)| {
                        let value = unsigned_group.iter().zip(signed_group).fold(
                            initial as i32,
                            |sum, (&unsigned, &signed)| {
                                sum.wrapping_add(
                                    i32::from(unsigned as u8) * i32::from(signed as i8),
                                )
                            },
                        );
                        Ok(TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(value)),
                        })
                    });
                self.publish_packed_scalar_array(result.place, result.structural_type, 16, elements)
            }
            PackedIntegerTernaryOperation::SdotAddI8x32ToI32x8
            | PackedIntegerTernaryOperation::UsdotAddU8I8x32ToI32x8 => {
                let third_check = |ty| {
                    terminal_semantics::packed_integer_ternary_array_type(
                        types,
                        ty,
                        ternary_operation,
                        PackedArrayRole::ThirdInput,
                    )
                };
                let right_check = |ty| {
                    terminal_semantics::packed_integer_ternary_array_type(
                        types,
                        ty,
                        ternary_operation,
                        PackedArrayRole::RightInput,
                    )
                };
                let first_lanes =
                    if ternary_operation == PackedIntegerTernaryOperation::UsdotAddU8I8x32ToI32x8 {
                        self.packed_input_u64_lanes::<32>(first, input_check)?
                            .map(|lane| i32::from(lane as u8))
                    } else {
                        self.packed_input_i64_lanes::<32>(first, input_check)?
                            .map(|lane| i32::from(lane as i8))
                    };
                let second_lanes = self
                    .packed_input_i64_lanes::<32>(second, right_check)?
                    .map(|lane| i32::from(lane as i8));
                let third_lanes: [i64; 8] = self.packed_input_i64_lanes(third, third_check)?;
                let elements = (0..8).map(|lane| {
                    let base = lane * 4;
                    let mut sum = third_lanes[lane] as i32;
                    for inner_index in 0..4 {
                        let product =
                            first_lanes[base + inner_index] * second_lanes[base + inner_index];
                        sum = sum.wrapping_add(product);
                    }
                    Ok(TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(sum)),
                    })
                });
                self.publish_packed_scalar_array(result.place, result.structural_type, 8, elements)
            }
        }
    }

    pub(super) fn execute_packed_widen_add_u8_to_i16x8(
        &mut self,
        result: &StructuralOperationResult,
        binary_operation: PackedIntegerBinaryOperation,
        left: &StructuralArgument,
        right: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        let types = self.structural_types();
        let result_int = terminal_semantics::packed_integer_array_type(
            types,
            result.structural_type,
            binary_operation,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_integer_array_type(
                types,
                ty,
                binary_operation,
                PackedArrayRole::Input,
            )
        };
        let output_lanes: [i16; 8] = match binary_operation {
            PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8 => {
                let left_lanes: [u64; 8] = self.packed_input_u64_lanes(left, input_check)?;
                let right_lanes: [u64; 8] = self.packed_input_u64_lanes(right, input_check)?;
                std::array::from_fn(|lane_index| {
                    ((left_lanes[lane_index] & 0xff) as i16)
                        + ((right_lanes[lane_index] & 0xff) as i16)
                })
            }
            PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8 => {
                let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                std::array::from_fn(|lane_index| {
                    ((left_lanes[lane_index] & 0xff) as i16)
                        + ((right_lanes[lane_index] & 0xff) as i16)
                })
            }
            PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8 => {
                let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                std::array::from_fn(|lane_index| {
                    ((left_lanes[lane_index + 8] & 0xff) as i16)
                        + ((right_lanes[lane_index + 8] & 0xff) as i16)
                })
            }
            PackedIntegerBinaryOperation::WrappingAddI16x8
            | PackedIntegerBinaryOperation::WrappingSubI16x8
            | PackedIntegerBinaryOperation::ShuffleI16x8 { .. }
            | PackedIntegerBinaryOperation::WrappingAddU8x16
            | PackedIntegerBinaryOperation::MinI16x8
            | PackedIntegerBinaryOperation::CmpGtI16x8
            | PackedIntegerBinaryOperation::BitAndI16x8
            | PackedIntegerBinaryOperation::BitAndNotI16x8
            | PackedIntegerBinaryOperation::WrappingAddU32x4
            | PackedIntegerBinaryOperation::UdotU8x16ToU32x4
            | PackedIntegerBinaryOperation::BitXorU64x2
            | PackedIntegerBinaryOperation::ClmulStepU64x2
            | PackedIntegerBinaryOperation::AbsDiffI16x8
            | PackedIntegerBinaryOperation::WrappingMulI16x8
            | PackedIntegerBinaryOperation::ShuffleBytesU8x16
            | PackedIntegerBinaryOperation::BitOrU8x16
            | PackedIntegerBinaryOperation::WrappingAddI32x4
            | PackedIntegerBinaryOperation::WrappingMulI32x4
            | PackedIntegerBinaryOperation::WrappingSubI32x4
            | PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating
            | PackedIntegerBinaryOperation::ConcatU8x8
            | PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating
            | PackedIntegerBinaryOperation::CmpEqU8x16
            | PackedIntegerBinaryOperation::CmpGtI8x16
            | PackedIntegerBinaryOperation::BitAndU8x16
            | PackedIntegerBinaryOperation::BitAndU32x4
            | PackedIntegerBinaryOperation::BitAndNotU32x4
            | PackedIntegerBinaryOperation::BitXorU32x4
            | PackedIntegerBinaryOperation::BitOrU32x4
            | PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4
            | PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4
            | PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4
            | PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4
            | PackedIntegerBinaryOperation::WrappingSubU8x16
            | PackedIntegerBinaryOperation::MinU8x16
            | PackedIntegerBinaryOperation::MaxU8x16
            | PackedIntegerBinaryOperation::CmpEqU32x4
            | PackedIntegerBinaryOperation::CmpGtI32x4
            | PackedIntegerBinaryOperation::MulHighI16x8
            | PackedIntegerBinaryOperation::MulHighRoundScaleI16x8
            | PackedIntegerBinaryOperation::WrappingAddU64x2
            | PackedIntegerBinaryOperation::WrappingSubU64x2
            | PackedIntegerBinaryOperation::MaxI16x8
            | PackedIntegerBinaryOperation::CmpEqI16x8
            | PackedIntegerBinaryOperation::WrappingSubU32x4
            | PackedIntegerBinaryOperation::SaturatingAddU8x16
            | PackedIntegerBinaryOperation::SaturatingSubU8x16
            | PackedIntegerBinaryOperation::SaturatingAddI8x16
            | PackedIntegerBinaryOperation::SaturatingSubI8x16
            | PackedIntegerBinaryOperation::SaturatingAddI16x8
            | PackedIntegerBinaryOperation::SaturatingSubI16x8
            | PackedIntegerBinaryOperation::SaturatingAddU16x8
            | PackedIntegerBinaryOperation::SaturatingSubU16x8
            | PackedIntegerBinaryOperation::MinI8x16
            | PackedIntegerBinaryOperation::MaxI8x16
            | PackedIntegerBinaryOperation::MinU16x8
            | PackedIntegerBinaryOperation::MaxU16x8
            | PackedIntegerBinaryOperation::MinI32x4
            | PackedIntegerBinaryOperation::MaxI32x4
            | PackedIntegerBinaryOperation::MinU32x4
            | PackedIntegerBinaryOperation::MaxU32x4
            | PackedIntegerBinaryOperation::AvgU8x16
            | PackedIntegerBinaryOperation::AvgU8x8
            | PackedIntegerBinaryOperation::AvgU16x8
            | PackedIntegerBinaryOperation::MulHighU16x8
            | PackedIntegerBinaryOperation::MulAddWordsToI32x4
            | PackedIntegerBinaryOperation::CmpEqU64x2
            | PackedIntegerBinaryOperation::CmpGtI64x2
            | PackedIntegerBinaryOperation::AlignRightBytesU8x16 { .. }
            | PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4
            | PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4
            | PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4
            | PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4
            | PackedIntegerBinaryOperation::BitAndI32x4
            | PackedIntegerBinaryOperation::BitAndNotI32x4
            | PackedIntegerBinaryOperation::BitOrI32x4
            | PackedIntegerBinaryOperation::BitXorI32x4
            | PackedIntegerBinaryOperation::BitOrI16x8
            | PackedIntegerBinaryOperation::BitXorI16x8
            | PackedIntegerBinaryOperation::BitAndU16x8
            | PackedIntegerBinaryOperation::BitAndNotU16x8
            | PackedIntegerBinaryOperation::BitOrU16x8
            | PackedIntegerBinaryOperation::BitXorU16x8
            | PackedIntegerBinaryOperation::BitAndI8x16
            | PackedIntegerBinaryOperation::BitAndNotI8x16
            | PackedIntegerBinaryOperation::BitOrI8x16
            | PackedIntegerBinaryOperation::BitXorI8x16
            | PackedIntegerBinaryOperation::BitAndNotU8x16
            | PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8
            | PackedIntegerBinaryOperation::WrappingAddI16x16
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
            | PackedIntegerBinaryOperation::CmpGeU16x8
            | PackedIntegerBinaryOperation::CmpGtU16x8
            | PackedIntegerBinaryOperation::SubHalvingU16x8
            | PackedIntegerBinaryOperation::ShiftLanesI16x8
            | PackedIntegerBinaryOperation::ShiftLanesU16x8
            | PackedIntegerBinaryOperation::WrappingMulI16x16
            | PackedIntegerBinaryOperation::MulHighRoundScaleI16x16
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
            | PackedIntegerBinaryOperation::AbsDiffI16x16
            | PackedIntegerBinaryOperation::ConcatPairI16x8ToI16x16
            | PackedIntegerBinaryOperation::ConcatPairI32x4ToI32x8
            | PackedIntegerBinaryOperation::MulHighI16x16
            | PackedIntegerBinaryOperation::MulAddBytesU8x16I8x16SaturatingToI16x8
            | PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16
            | PackedIntegerBinaryOperation::AlignRightBytesU8x32 { .. }
            | PackedIntegerBinaryOperation::Permute2x128I16x16 { .. }
            | PackedIntegerBinaryOperation::UnpackLowBytesU8x16
            | PackedIntegerBinaryOperation::UnpackHighBytesU8x16
            | PackedIntegerBinaryOperation::UnpackLowWordsU8x16
            | PackedIntegerBinaryOperation::UnpackHighWordsU8x16
            | PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16
            | PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16
            | PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16
            | PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16 => return Err(malformed()),
        };
        let elements = output_lanes.into_iter().map(|lane_value| {
            Ok(TerminalScalarValue::Integer {
                scalar_type: result_int,
                value: IntegerValue::Signed(i128::from(lane_value)),
            })
        });
        self.publish_packed_scalar_array(result.place, result.structural_type, 8, elements)
    }

    pub(super) fn execute_packed_widen_mul_u8x8_to_u16x8(
        &mut self,
        result: &StructuralOperationResult,
        left: &StructuralArgument,
        right: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        let binary_operation = PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8;
        let types = self.structural_types();
        let result_int = terminal_semantics::packed_integer_array_type(
            types,
            result.structural_type,
            binary_operation,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_integer_array_type(
                types,
                ty,
                binary_operation,
                PackedArrayRole::Input,
            )
        };
        let left_lanes: [u64; 8] = self.packed_input_u64_lanes(left, input_check)?;
        let right_lanes: [u64; 8] = self.packed_input_u64_lanes(right, input_check)?;
        let elements = (0..8).map(|lane_index| {
            let lane_value = ((left_lanes[lane_index] & 0xff) as u16)
                * ((right_lanes[lane_index] & 0xff) as u16);
            Ok(TerminalScalarValue::Integer {
                scalar_type: result_int,
                value: IntegerValue::Unsigned(u128::from(lane_value)),
            })
        });
        self.publish_packed_scalar_array(result.place, result.structural_type, 8, elements)
    }

    pub(super) fn execute_packed_uqrshrn_u16x8_to_u8x8(
        &mut self,
        result: &StructuralOperationResult,
        count: u8,
        source: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        if count > 8 {
            return Err(malformed());
        }
        let unary_operation = semantic_vocabulary::PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { count };
        let types = self.structural_types();
        let result_int = terminal_semantics::packed_integer_unary_array_type(
            types,
            result.structural_type,
            unary_operation,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_integer_unary_array_type(
                types,
                ty,
                unary_operation,
                PackedArrayRole::Input,
            )
        };
        let lanes: [u64; 8] = self.packed_input_u64_lanes(source, input_check)?;
        let elements = (0..8).map(|lane_index| {
            let lane_value = (lanes[lane_index] & 0xffff) as u32;
            let shifted = if count == 0 {
                lane_value
            } else {
                (lane_value + (1u32 << (count - 1))) >> count
            };
            let rounded_value = shifted.min(255) as u8;
            Ok(TerminalScalarValue::Integer {
                scalar_type: result_int,
                value: IntegerValue::Unsigned(u128::from(rounded_value)),
            })
        });
        self.publish_packed_scalar_array(result.place, result.structural_type, 8, elements)
    }
}

/// IEEE 754 `minNum` with deterministic signed-zero ordering (`-0.0 < +0.0`),
/// matching AArch64 `fminnm.4s` and the x86-64 `vminps` + NaN/zero fixup.
pub(super) fn ieee_min_num_f32(left: f32, right: f32) -> f32 {
    if left.is_nan() {
        right
    } else if right.is_nan() {
        left
    } else if left == 0.0 && right == 0.0 {
        if left.is_sign_negative() || right.is_sign_negative() {
            -0.0_f32
        } else {
            0.0_f32
        }
    } else if left < right {
        left
    } else {
        right
    }
}

/// IEEE 754 `maxNum` with deterministic signed-zero ordering (`+0.0 > -0.0`),
/// matching AArch64 `fmaxnm.4s` and the x86-64 `vmaxps` + NaN/zero fixup.
pub(super) fn ieee_max_num_f32(left: f32, right: f32) -> f32 {
    if left.is_nan() {
        right
    } else if right.is_nan() {
        left
    } else if left == 0.0 && right == 0.0 {
        if left.is_sign_positive() || right.is_sign_positive() {
            0.0_f32
        } else {
            -0.0_f32
        }
    } else if left > right {
        left
    } else {
        right
    }
}

/// IEEE 754 `minNum` with deterministic signed-zero ordering (`-0.0 < +0.0`),
/// matching AArch64 `fminnm.2d` and the x86-64 `vminpd` + NaN/zero fixup.
pub(super) fn ieee_min_num_f64(left: f64, right: f64) -> f64 {
    if left.is_nan() {
        right
    } else if right.is_nan() {
        left
    } else if left == 0.0 && right == 0.0 {
        if left.is_sign_negative() || right.is_sign_negative() {
            -0.0_f64
        } else {
            0.0_f64
        }
    } else if left < right {
        left
    } else {
        right
    }
}

/// IEEE 754 `maxNum` with deterministic signed-zero ordering (`+0.0 > -0.0`),
/// matching AArch64 `fmaxnm.2d` and the x86-64 `vmaxpd` + NaN/zero fixup.
pub(super) fn ieee_max_num_f64(left: f64, right: f64) -> f64 {
    if left.is_nan() {
        right
    } else if right.is_nan() {
        left
    } else if left == 0.0 && right == 0.0 {
        if left.is_sign_positive() || right.is_sign_positive() {
            0.0_f64
        } else {
            -0.0_f64
        }
    } else if left > right {
        left
    } else {
        right
    }
}

// Convert IEEE encodings directly so the result is independent of host rounding and denormal modes.
pub(super) fn half_to_single(bits: u16) -> u32 {
    let sign = u32::from(bits & 0x8000) << 16;
    let exponent = u32::from((bits >> 10) & 31);
    let fraction = u32::from(bits & 1023);
    match (exponent, fraction) {
        (0, 0) => sign,
        (0, fraction) => {
            let top = 31 - fraction.leading_zeros();
            sign | ((103 + top) << 23) | ((fraction << (23 - top)) & 0x7f_ffff)
        }
        (31, 0) => sign | 0x7f80_0000,
        (31, fraction) => sign | 0x7fc0_0000 | (fraction << 13),
        _ => sign | ((exponent + 112) << 23) | (fraction << 13),
    }
}

pub(super) fn single_to_half(bits: u32) -> u16 {
    let sign = ((bits >> 16) as u16) & 0x8000;
    let exponent = ((bits >> 23) & 255) as i32 - 127;
    let fraction = bits & 0x7f_ffff;
    let round_even = |value: u32, shift: u32| {
        let halfway = 1 << (shift - 1);
        let retained = value >> shift;
        (value + halfway - 1 + (retained & 1)) >> shift
    };
    let magnitude = match exponent {
        128 if fraction != 0 => 0x7e00 | (fraction >> 13),
        16.. => 0x7c00,
        -14..=15 => (((exponent + 15) as u32) << 10) + round_even(fraction, 13),
        -25..=-15 => round_even(0x80_0000 | fraction, (-exponent - 1) as u32),
        _ => 0,
    };
    sign | magnitude as u16
}

#[cfg(test)]
mod half_tests {
    use super::{half_to_single, single_to_half};

    #[test]
    fn binary16_round_trip_preserves_values_and_quiets_nan() {
        for bits in 0..=u16::MAX {
            let expected = if bits & 0x7fff > 0x7c00 {
                bits | 0x0200
            } else {
                bits
            };
            assert_eq!(single_to_half(half_to_single(bits)), expected, "{bits:04x}");
        }
    }

    #[test]
    fn binary16_nearest_even_at_subnormal_normal_and_overflow_boundaries() {
        for (input, expected) in [
            (0x3300_0000, 0x0000),
            (0x3300_0001, 0x0001),
            (0xb300_0000, 0x8000),
            (0x3380_0000, 0x0001),
            (0x387f_e000, 0x0400),
            (0x3f80_1000, 0x3c00),
            (0x3f80_3000, 0x3c02),
            (0x477f_efff, 0x7bff),
            (0x477f_f000, 0x7c00),
            (0xff80_0000, 0xfc00),
            (0xff80_2000, 0xfe01),
        ] {
            assert_eq!(single_to_half(input), expected, "{input:08x}");
        }
        assert_eq!(half_to_single(0x0001), 0x3380_0000);
        assert_eq!(half_to_single(0x8000), 0x8000_0000);
        assert_eq!(half_to_single(0xfe01), 0xffc0_2000);
    }
}
