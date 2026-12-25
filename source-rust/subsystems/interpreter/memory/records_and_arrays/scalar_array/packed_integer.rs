// Packed integer lane execution, binary/unary lane kernels, and carryless multiply.

use super::*;

impl TerminalExecution<'_> {
    pub(crate) fn execute_packed_integer(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<(), TerminalInterpretError> {
        use semantic_vocabulary::{PackedIntegerBinaryOperation, PackedIntegerUnaryOperation};
        use terminal_psi::OperationKind;
        use terminal_semantics::PackedArrayRole;
        let result = operation.result.structural().ok_or(malformed())?;
        if !result.is_unrestricted_plain()
            || !result.additional_input_qualifications.is_empty()
            || !result.qualification_establishments.is_empty()
            || self.structural_values.contains_key(&result.place)
            || self.scalar_array_values.contains_key(&result.place)
        {
            return Err(malformed());
        }
        if let OperationKind::PackedIntegerTernary {
            operation: op,
            a,
            b,
            c,
        } = &operation.kind
        {
            return self.execute_packed_integer_ternary(result, *op, a, b, c);
        }
        if let Some(outcome) = self.try_execute_packed_int256(result, &operation.kind) {
            return outcome;
        }
        if let Some(outcome) = self.try_execute_packed_wave_z2_integer(result, &operation.kind) {
            return outcome;
        }
        let types = self.structural_types();
        if let OperationKind::PackedIntegerBinary {
            operation:
                binary_operation @ (PackedIntegerBinaryOperation::WrappingAddU32x4
                | PackedIntegerBinaryOperation::UdotU8x16ToU32x4
                | PackedIntegerBinaryOperation::BitXorU64x2
                | PackedIntegerBinaryOperation::ClmulStepU64x2
                | PackedIntegerBinaryOperation::ShuffleBytesU8x16
                | PackedIntegerBinaryOperation::AlignRightBytesU8x16 { .. }
                | PackedIntegerBinaryOperation::BitOrU8x16
                | PackedIntegerBinaryOperation::CmpEqU8x16
                | PackedIntegerBinaryOperation::CmpGtI8x16
                | PackedIntegerBinaryOperation::BitAndU8x16
                | PackedIntegerBinaryOperation::BitAndNotU8x16
                | PackedIntegerBinaryOperation::BitAndU16x8
                | PackedIntegerBinaryOperation::BitAndNotU16x8
                | PackedIntegerBinaryOperation::BitOrU16x8
                | PackedIntegerBinaryOperation::BitXorU16x8
                | PackedIntegerBinaryOperation::BitAndU32x4
                | PackedIntegerBinaryOperation::BitAndNotU32x4
                | PackedIntegerBinaryOperation::BitXorU32x4
                | PackedIntegerBinaryOperation::BitOrU32x4
                | PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4
                | PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4
                | PackedIntegerBinaryOperation::UnpackLowBytesU8x16
                | PackedIntegerBinaryOperation::UnpackHighBytesU8x16
                | PackedIntegerBinaryOperation::UnpackLowWordsU8x16
                | PackedIntegerBinaryOperation::UnpackHighWordsU8x16
                | PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16
                | PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16
                | PackedIntegerBinaryOperation::WrappingSubU8x16
                | PackedIntegerBinaryOperation::MinU8x16
                | PackedIntegerBinaryOperation::MaxU8x16
                | PackedIntegerBinaryOperation::CmpEqU32x4
                | PackedIntegerBinaryOperation::WrappingAddU64x2
                | PackedIntegerBinaryOperation::WrappingSubU64x2
                | PackedIntegerBinaryOperation::WrappingSubU32x4
                | PackedIntegerBinaryOperation::SaturatingAddU8x16
                | PackedIntegerBinaryOperation::SaturatingSubU8x16
                | PackedIntegerBinaryOperation::SaturatingAddI8x16
                | PackedIntegerBinaryOperation::SaturatingSubI8x16
                | PackedIntegerBinaryOperation::MinI8x16
                | PackedIntegerBinaryOperation::MaxI8x16
                | PackedIntegerBinaryOperation::MinU32x4
                | PackedIntegerBinaryOperation::MaxU32x4
                | PackedIntegerBinaryOperation::AvgU8x16
                | PackedIntegerBinaryOperation::AvgU8x8
                | PackedIntegerBinaryOperation::CmpEqU64x2
                | PackedIntegerBinaryOperation::CmpGtI64x2),
            left,
            right,
        } = &operation.kind
        {
            let result_int = terminal_semantics::packed_integer_array_type(
                types,
                result.structural_type,
                *binary_operation,
                PackedArrayRole::Result,
            )
            .ok_or(malformed())?;
            let input_check = |ty| {
                terminal_semantics::packed_integer_array_type(
                    types,
                    ty,
                    *binary_operation,
                    PackedArrayRole::Input,
                )
            };
            let output_values: Vec<u64> = match binary_operation {
                PackedIntegerBinaryOperation::WrappingAddU32x4 => {
                    let left_lanes: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|lane_index| {
                            u64::from(
                                (left_lanes[lane_index] as u32)
                                    .wrapping_add(right_lanes[lane_index] as u32),
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::WrappingSubU32x4 => {
                    let left_lanes: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|lane_index| {
                            u64::from(
                                (left_lanes[lane_index] as u32)
                                    .wrapping_sub(right_lanes[lane_index] as u32),
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::WrappingAddU64x2 => {
                    let left_lanes: [u64; 2] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 2] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..2)
                        .map(|lane_index| {
                            left_lanes[lane_index].wrapping_add(right_lanes[lane_index])
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::WrappingSubU64x2 => {
                    let left_lanes: [u64; 2] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 2] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..2)
                        .map(|lane_index| {
                            left_lanes[lane_index].wrapping_sub(right_lanes[lane_index])
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::SaturatingAddU8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|lane_index| {
                            u64::from(
                                (left_lanes[lane_index] as u8)
                                    .saturating_add(right_lanes[lane_index] as u8),
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::SaturatingSubU8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|lane_index| {
                            u64::from(
                                (left_lanes[lane_index] as u8)
                                    .saturating_sub(right_lanes[lane_index] as u8),
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::SaturatingAddI8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|lane_index| {
                            u64::from(
                                (left_lanes[lane_index] as u8 as i8)
                                    .saturating_add(right_lanes[lane_index] as u8 as i8)
                                    as u8,
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::SaturatingSubI8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|lane_index| {
                            u64::from(
                                (left_lanes[lane_index] as u8 as i8)
                                    .saturating_sub(right_lanes[lane_index] as u8 as i8)
                                    as u8,
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::MinI8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|lane_index| {
                            u64::from(
                                (left_lanes[lane_index] as u8 as i8)
                                    .min(right_lanes[lane_index] as u8 as i8)
                                    as u8,
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::MaxI8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|lane_index| {
                            u64::from(
                                (left_lanes[lane_index] as u8 as i8)
                                    .max(right_lanes[lane_index] as u8 as i8)
                                    as u8,
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::MinU32x4 => {
                    let left_lanes: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|lane_index| {
                            u64::from(
                                (left_lanes[lane_index] as u32).min(right_lanes[lane_index] as u32),
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::MaxU32x4 => {
                    let left_lanes: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|lane_index| {
                            u64::from(
                                (left_lanes[lane_index] as u32).max(right_lanes[lane_index] as u32),
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::AvgU8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|lane_index| {
                            u64::from(
                                ((u16::from(left_lanes[lane_index] as u8)
                                    + u16::from(right_lanes[lane_index] as u8)
                                    + 1)
                                    >> 1) as u8,
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::AvgU8x8 => {
                    let left_lanes: [u64; 8] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 8] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..8)
                        .map(|lane_index| {
                            u64::from(
                                ((u16::from(left_lanes[lane_index] as u8)
                                    + u16::from(right_lanes[lane_index] as u8)
                                    + 1)
                                    >> 1) as u8,
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::CmpEqU64x2 => {
                    let left_lanes: [u64; 2] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 2] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..2)
                        .map(|lane_index| {
                            if left_lanes[lane_index] == right_lanes[lane_index] {
                                u64::MAX
                            } else {
                                0
                            }
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::CmpGtI64x2 => {
                    let left_lanes: [u64; 2] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 2] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..2)
                        .map(|lane_index| {
                            if (left_lanes[lane_index] as i64) > (right_lanes[lane_index] as i64) {
                                u64::MAX
                            } else {
                                0
                            }
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::UdotU8x16ToU32x4 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|group_index| {
                            let base = group_index * 4;
                            let sum: u32 = (0..4)
                                .map(|inner_index| {
                                    (left_lanes[base + inner_index] as u32)
                                        * (right_lanes[base + inner_index] as u32)
                                })
                                .fold(0u32, u32::wrapping_add);
                            u64::from(sum)
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::BitXorU64x2 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|lane_index| (left_lanes[lane_index] ^ right_lanes[lane_index]) & 0xff)
                        .collect()
                }
                PackedIntegerBinaryOperation::BitOrU8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|lane_index| (left_lanes[lane_index] | right_lanes[lane_index]) & 0xff)
                        .collect()
                }
                PackedIntegerBinaryOperation::CmpEqU8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|lane_index| {
                            if (left_lanes[lane_index] as u8) == (right_lanes[lane_index] as u8) {
                                0xff
                            } else {
                                0
                            }
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::CmpGtI8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|lane_index| {
                            if (left_lanes[lane_index] as u8 as i8)
                                > (right_lanes[lane_index] as u8 as i8)
                            {
                                0xff
                            } else {
                                0
                            }
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::BitAndU8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|lane_index| (left_lanes[lane_index] & right_lanes[lane_index]) & 0xff)
                        .collect()
                }
                PackedIntegerBinaryOperation::BitAndNotU8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|lane_index| {
                            ((!left_lanes[lane_index]) & right_lanes[lane_index]) & 0xff
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::BitAndU16x8 => {
                    let left_lanes: [u64; 8] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 8] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..8)
                        .map(|lane_index| {
                            u64::from(
                                (left_lanes[lane_index] as u16) & (right_lanes[lane_index] as u16),
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::BitAndNotU16x8 => {
                    let left_lanes: [u64; 8] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 8] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..8)
                        .map(|lane_index| {
                            u64::from(
                                (!(left_lanes[lane_index] as u16))
                                    & (right_lanes[lane_index] as u16),
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::BitOrU16x8 => {
                    let left_lanes: [u64; 8] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 8] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..8)
                        .map(|lane_index| {
                            u64::from(
                                (left_lanes[lane_index] as u16) | (right_lanes[lane_index] as u16),
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::BitXorU16x8 => {
                    let left_lanes: [u64; 8] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 8] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..8)
                        .map(|lane_index| {
                            u64::from(
                                (left_lanes[lane_index] as u16) ^ (right_lanes[lane_index] as u16),
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::BitAndU32x4 => {
                    let left_lanes: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|lane_index| {
                            u64::from(
                                (left_lanes[lane_index] as u32) & (right_lanes[lane_index] as u32),
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::BitAndNotU32x4 => {
                    let left_lanes: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|lane_index| {
                            u64::from(
                                (!(left_lanes[lane_index] as u32))
                                    & (right_lanes[lane_index] as u32),
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::BitXorU32x4 => {
                    let left_lanes: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|lane_index| {
                            u64::from(
                                (left_lanes[lane_index] as u32) ^ (right_lanes[lane_index] as u32),
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::BitOrU32x4 => {
                    let left_lanes: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|lane_index| {
                            u64::from(
                                (left_lanes[lane_index] as u32) | (right_lanes[lane_index] as u32),
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::UnpackLowBytesU8x16
                | PackedIntegerBinaryOperation::UnpackHighBytesU8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    let base = if matches!(
                        binary_operation,
                        PackedIntegerBinaryOperation::UnpackLowBytesU8x16
                    ) {
                        0
                    } else {
                        8
                    };
                    let mut output_lanes = Vec::with_capacity(16);
                    for lane_index in 0..8 {
                        output_lanes.push(u64::from(left_lanes[base + lane_index] as u8));
                        output_lanes.push(u64::from(right_lanes[base + lane_index] as u8));
                    }
                    output_lanes
                }
                PackedIntegerBinaryOperation::UnpackLowWordsU8x16
                | PackedIntegerBinaryOperation::UnpackHighWordsU8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    let base = if matches!(
                        binary_operation,
                        PackedIntegerBinaryOperation::UnpackLowWordsU8x16
                    ) {
                        0
                    } else {
                        8
                    };
                    let mut output_lanes = Vec::with_capacity(16);
                    for lane_index in 0..4 {
                        let lane_offset = base + lane_index * 2;
                        output_lanes.push(u64::from(left_lanes[lane_offset] as u8));
                        output_lanes.push(u64::from(left_lanes[lane_offset + 1] as u8));
                        output_lanes.push(u64::from(right_lanes[lane_offset] as u8));
                        output_lanes.push(u64::from(right_lanes[lane_offset + 1] as u8));
                    }
                    output_lanes
                }
                PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    let base = if matches!(
                        binary_operation,
                        PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16
                    ) {
                        0
                    } else {
                        8
                    };
                    let mut output_lanes = Vec::with_capacity(16);
                    for lane_index in 0..2 {
                        let lane_offset = base + lane_index * 4;
                        for inner_index in 0..4 {
                            output_lanes
                                .push(u64::from(left_lanes[lane_offset + inner_index] as u8));
                        }
                        for inner_index in 0..4 {
                            output_lanes
                                .push(u64::from(right_lanes[lane_offset + inner_index] as u8));
                        }
                    }
                    output_lanes
                }
                PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    let base = if matches!(
                        binary_operation,
                        PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16
                    ) {
                        0
                    } else {
                        8
                    };
                    let mut output_lanes = Vec::with_capacity(16);
                    for inner_index in 0..8 {
                        output_lanes.push(u64::from(left_lanes[base + inner_index] as u8));
                    }
                    for inner_index in 0..8 {
                        output_lanes.push(u64::from(right_lanes[base + inner_index] as u8));
                    }
                    output_lanes
                }
                PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4 => {
                    let left_lanes: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    vec![
                        u64::from(left_lanes[0] as u32),
                        u64::from(right_lanes[0] as u32),
                        u64::from(left_lanes[1] as u32),
                        u64::from(right_lanes[1] as u32),
                    ]
                }
                PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4 => {
                    let left_lanes: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    vec![
                        u64::from(left_lanes[2] as u32),
                        u64::from(right_lanes[2] as u32),
                        u64::from(left_lanes[3] as u32),
                        u64::from(right_lanes[3] as u32),
                    ]
                }
                PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4 => {
                    let left_lanes: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    vec![
                        u64::from(left_lanes[0] as u32),
                        u64::from(left_lanes[1] as u32),
                        u64::from(right_lanes[0] as u32),
                        u64::from(right_lanes[1] as u32),
                    ]
                }
                PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4 => {
                    let left_lanes: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    vec![
                        u64::from(left_lanes[2] as u32),
                        u64::from(left_lanes[3] as u32),
                        u64::from(right_lanes[2] as u32),
                        u64::from(right_lanes[3] as u32),
                    ]
                }
                PackedIntegerBinaryOperation::WrappingSubU8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|lane_index| {
                            u64::from(
                                (left_lanes[lane_index] as u8)
                                    .wrapping_sub(right_lanes[lane_index] as u8),
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::MinU8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|lane_index| {
                            u64::from(
                                (left_lanes[lane_index] as u8).min(right_lanes[lane_index] as u8),
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::MaxU8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|lane_index| {
                            u64::from(
                                (left_lanes[lane_index] as u8).max(right_lanes[lane_index] as u8),
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::CmpEqU32x4 => {
                    let left_lanes: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|lane_index| {
                            if (left_lanes[lane_index] as u32) == (right_lanes[lane_index] as u32) {
                                u64::from(u32::MAX)
                            } else {
                                0
                            }
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::ShuffleBytesU8x16 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|lane_index| {
                            let source_index = (right_lanes[lane_index] & 0xff) as usize;
                            if source_index < 16 {
                                left_lanes[source_index] & 0xff
                            } else {
                                0
                            }
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::AlignRightBytesU8x16 {
                    count: byte_shift @ 0..=15,
                } => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    let shift = usize::from(*byte_shift);
                    (0..16)
                        .map(|lane_index| {
                            let source_index = lane_index + shift;
                            (if source_index < 16 {
                                right_lanes[source_index]
                            } else {
                                left_lanes[source_index - 16]
                            }) & 0xff
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::AlignRightBytesU8x16 { .. } => {
                    return Err(malformed());
                }
                PackedIntegerBinaryOperation::ClmulStepU64x2 => {
                    let left_lanes: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let right_lanes: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    let mut left_bytes = [0u8; 16];
                    let mut right_bytes = [0u8; 16];
                    for lane_index in 0..16 {
                        left_bytes[lane_index] = left_lanes[lane_index] as u8;
                        right_bytes[lane_index] = right_lanes[lane_index] as u8;
                    }
                    let left_low_word = u64::from_le_bytes(left_bytes[0..8].try_into().unwrap());
                    let left_high_word = u64::from_le_bytes(left_bytes[8..16].try_into().unwrap());
                    let right_low_word = u64::from_le_bytes(right_bytes[0..8].try_into().unwrap());
                    let right_high_word =
                        u64::from_le_bytes(right_bytes[8..16].try_into().unwrap());
                    let product = clmul64(left_low_word, right_low_word)
                        ^ clmul64(left_high_word, right_high_word);
                    product.to_le_bytes().into_iter().map(u64::from).collect()
                }
                PackedIntegerBinaryOperation::WrappingAddI16x8
                | PackedIntegerBinaryOperation::WrappingSubI16x8
                | PackedIntegerBinaryOperation::ShuffleI16x8 { .. }
                | PackedIntegerBinaryOperation::WrappingAddU8x16
                | PackedIntegerBinaryOperation::MinI16x8
                | PackedIntegerBinaryOperation::CmpGtI16x8
                | PackedIntegerBinaryOperation::BitAndI16x8
                | PackedIntegerBinaryOperation::BitAndNotI16x8
                | PackedIntegerBinaryOperation::AbsDiffI16x8
                | PackedIntegerBinaryOperation::WrappingMulI16x8
                | PackedIntegerBinaryOperation::WrappingAddI32x4
                | PackedIntegerBinaryOperation::WrappingMulI32x4
                | PackedIntegerBinaryOperation::WrappingSubI32x4
                | PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating
                | PackedIntegerBinaryOperation::ConcatU8x8
                | PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating
                | PackedIntegerBinaryOperation::CmpGtI32x4
                | PackedIntegerBinaryOperation::MulHighI16x8
                | PackedIntegerBinaryOperation::MulHighRoundScaleI16x8
                | PackedIntegerBinaryOperation::MaxI16x8
                | PackedIntegerBinaryOperation::CmpEqI16x8
                | PackedIntegerBinaryOperation::SaturatingAddI16x8
                | PackedIntegerBinaryOperation::SaturatingSubI16x8
                | PackedIntegerBinaryOperation::SaturatingAddU16x8
                | PackedIntegerBinaryOperation::SaturatingSubU16x8
                | PackedIntegerBinaryOperation::MinU16x8
                | PackedIntegerBinaryOperation::MaxU16x8
                | PackedIntegerBinaryOperation::MinI32x4
                | PackedIntegerBinaryOperation::MaxI32x4
                | PackedIntegerBinaryOperation::AvgU16x8
                | PackedIntegerBinaryOperation::MulHighU16x8
                | PackedIntegerBinaryOperation::MulAddWordsToI32x4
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
                | PackedIntegerBinaryOperation::BitAndI8x16
                | PackedIntegerBinaryOperation::BitAndNotI8x16
                | PackedIntegerBinaryOperation::BitOrI8x16
                | PackedIntegerBinaryOperation::BitXorI8x16
                | PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8
                | PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8
                | PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8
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
                | PackedIntegerBinaryOperation::Permute2x128I16x16 { .. } => unreachable!(),
            };
            let count = output_values.len() as u64;
            let elements = output_values.into_iter().map(|lane_value| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(lane_value)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                count,
                elements,
            );
        }
        if let OperationKind::PackedIntegerBinary {
            operation: binary_operation @ PackedIntegerBinaryOperation::MulAddWordsToI32x4,
            left,
            right,
        } = &operation.kind
        {
            let result_int = terminal_semantics::packed_integer_array_type(
                types,
                result.structural_type,
                *binary_operation,
                PackedArrayRole::Result,
            )
            .ok_or(malformed())?;
            let input_check = |ty| {
                terminal_semantics::packed_integer_array_type(
                    types,
                    ty,
                    *binary_operation,
                    PackedArrayRole::Input,
                )
            };
            let left_lanes = self.packed_input_i64_lanes::<8>(left, input_check)?;
            let right_lanes = self.packed_input_i64_lanes::<8>(right, input_check)?;
            let elements = (0..4).map(|group_index| {
                let even_product = (left_lanes[2 * group_index] as i16 as i32)
                    .wrapping_mul(right_lanes[2 * group_index] as i16 as i32);
                let odd_product = (left_lanes[2 * group_index + 1] as i16 as i32)
                    .wrapping_mul(right_lanes[2 * group_index + 1] as i16 as i32);
                let lane_value = even_product.wrapping_add(odd_product);
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Signed(i128::from(lane_value)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                4,
                elements,
            );
        }
        if let OperationKind::PackedIntegerBinary {
            operation:
                binary_operation @ (PackedIntegerBinaryOperation::BitAndI8x16
                | PackedIntegerBinaryOperation::BitAndNotI8x16
                | PackedIntegerBinaryOperation::BitOrI8x16
                | PackedIntegerBinaryOperation::BitXorI8x16),
            left,
            right,
        } = &operation.kind
        {
            let result_int = terminal_semantics::packed_integer_array_type(
                types,
                result.structural_type,
                *binary_operation,
                PackedArrayRole::Result,
            )
            .ok_or(malformed())?;
            let left_lanes = self.packed_input_i64_lanes::<16>(left, |ty| {
                (ty == result.structural_type).then_some(result_int)
            })?;
            let right_lanes = self.packed_input_i64_lanes::<16>(right, |ty| {
                (ty == result.structural_type).then_some(result_int)
            })?;
            let elements = (0..16).map(|lane_index| {
                let left_value = left_lanes[lane_index] as i8;
                let right_value = right_lanes[lane_index] as i8;
                let lane_value = match binary_operation {
                    PackedIntegerBinaryOperation::BitAndI8x16 => left_value & right_value,
                    PackedIntegerBinaryOperation::BitAndNotI8x16 => (!left_value) & right_value,
                    PackedIntegerBinaryOperation::BitOrI8x16 => left_value | right_value,
                    PackedIntegerBinaryOperation::BitXorI8x16 => left_value ^ right_value,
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
                    | PackedIntegerBinaryOperation::BitAndNotU8x16
                    | PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8
                    | PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8
                    | PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8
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
                    | PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16 => unreachable!(),
                };
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Signed(i128::from(lane_value)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                16,
                elements,
            );
        }
        if let OperationKind::PackedIntegerBinary {
            operation:
                binary_operation @ (PackedIntegerBinaryOperation::WrappingAddI32x4
                | PackedIntegerBinaryOperation::WrappingMulI32x4
                | PackedIntegerBinaryOperation::WrappingSubI32x4
                | PackedIntegerBinaryOperation::CmpGtI32x4
                | PackedIntegerBinaryOperation::MinI32x4
                | PackedIntegerBinaryOperation::MaxI32x4
                | PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4
                | PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4
                | PackedIntegerBinaryOperation::BitAndI32x4
                | PackedIntegerBinaryOperation::BitAndNotI32x4
                | PackedIntegerBinaryOperation::BitOrI32x4
                | PackedIntegerBinaryOperation::BitXorI32x4),
            left,
            right,
        } = &operation.kind
        {
            let result_int = terminal_semantics::packed_integer_array_type(
                types,
                result.structural_type,
                *binary_operation,
                PackedArrayRole::Result,
            )
            .ok_or(malformed())?;
            let left_lanes = self.packed_input_i64_lanes::<4>(left, |ty| {
                (ty == result.structural_type).then_some(result_int)
            })?;
            let right_lanes = self.packed_input_i64_lanes::<4>(right, |ty| {
                (ty == result.structural_type).then_some(result_int)
            })?;
            let lanes: [i32; 4] = match binary_operation {
                PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4 => [
                    left_lanes[0] as i32,
                    right_lanes[0] as i32,
                    left_lanes[1] as i32,
                    right_lanes[1] as i32,
                ],
                PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4 => [
                    left_lanes[2] as i32,
                    right_lanes[2] as i32,
                    left_lanes[3] as i32,
                    right_lanes[3] as i32,
                ],
                PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4 => [
                    left_lanes[0] as i32,
                    left_lanes[1] as i32,
                    right_lanes[0] as i32,
                    right_lanes[1] as i32,
                ],
                PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4 => [
                    left_lanes[2] as i32,
                    left_lanes[3] as i32,
                    right_lanes[2] as i32,
                    right_lanes[3] as i32,
                ],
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
                | PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8
                | PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8
                | PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8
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
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16 => {
                    std::array::from_fn(|lane_index| {
                        let left_value = left_lanes[lane_index] as i32;
                        let right_value = right_lanes[lane_index] as i32;
                        match binary_operation {
                        PackedIntegerBinaryOperation::WrappingAddI32x4 => left_value.wrapping_add(right_value),
                        PackedIntegerBinaryOperation::WrappingMulI32x4 => left_value.wrapping_mul(right_value),
                        PackedIntegerBinaryOperation::WrappingSubI32x4 => left_value.wrapping_sub(right_value),
                        PackedIntegerBinaryOperation::CmpGtI32x4 => {
                            if left_value > right_value {
                                -1
                            } else {
                                0
                            }
                        }
                        PackedIntegerBinaryOperation::MinI32x4 => left_value.min(right_value),
                        PackedIntegerBinaryOperation::MaxI32x4 => left_value.max(right_value),
                        PackedIntegerBinaryOperation::BitAndI32x4 => left_value & right_value,
                        PackedIntegerBinaryOperation::BitAndNotI32x4 => (!left_value) & right_value,
                        PackedIntegerBinaryOperation::BitOrI32x4 => left_value | right_value,
                        PackedIntegerBinaryOperation::BitXorI32x4 => left_value ^ right_value,
                        PackedIntegerBinaryOperation::WrappingAddI16x8 | PackedIntegerBinaryOperation::WrappingSubI16x8 | PackedIntegerBinaryOperation::ShuffleI16x8 { .. } | PackedIntegerBinaryOperation::WrappingAddU8x16 | PackedIntegerBinaryOperation::MinI16x8 | PackedIntegerBinaryOperation::CmpGtI16x8 | PackedIntegerBinaryOperation::BitAndI16x8 | PackedIntegerBinaryOperation::BitAndNotI16x8 | PackedIntegerBinaryOperation::WrappingAddU32x4 | PackedIntegerBinaryOperation::UdotU8x16ToU32x4 | PackedIntegerBinaryOperation::BitXorU64x2 | PackedIntegerBinaryOperation::ClmulStepU64x2 | PackedIntegerBinaryOperation::AbsDiffI16x8 | PackedIntegerBinaryOperation::WrappingMulI16x8 | PackedIntegerBinaryOperation::ShuffleBytesU8x16 | PackedIntegerBinaryOperation::BitOrU8x16 | PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating | PackedIntegerBinaryOperation::ConcatU8x8 | PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating | PackedIntegerBinaryOperation::CmpEqU8x16 | PackedIntegerBinaryOperation::CmpGtI8x16 | PackedIntegerBinaryOperation::BitAndU8x16 | PackedIntegerBinaryOperation::BitAndU32x4 | PackedIntegerBinaryOperation::BitAndNotU32x4 | PackedIntegerBinaryOperation::BitXorU32x4 | PackedIntegerBinaryOperation::BitOrU32x4 | PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4 | PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4 | PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4 | PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4 | PackedIntegerBinaryOperation::WrappingSubU8x16 | PackedIntegerBinaryOperation::MinU8x16 | PackedIntegerBinaryOperation::MaxU8x16 | PackedIntegerBinaryOperation::CmpEqU32x4 | PackedIntegerBinaryOperation::MulHighI16x8 | PackedIntegerBinaryOperation::MulHighRoundScaleI16x8 | PackedIntegerBinaryOperation::WrappingAddU64x2 | PackedIntegerBinaryOperation::WrappingSubU64x2 | PackedIntegerBinaryOperation::MaxI16x8 | PackedIntegerBinaryOperation::CmpEqI16x8 | PackedIntegerBinaryOperation::WrappingSubU32x4 | PackedIntegerBinaryOperation::SaturatingAddU8x16 | PackedIntegerBinaryOperation::SaturatingSubU8x16 | PackedIntegerBinaryOperation::SaturatingAddI8x16 | PackedIntegerBinaryOperation::SaturatingSubI8x16 | PackedIntegerBinaryOperation::SaturatingAddI16x8 | PackedIntegerBinaryOperation::SaturatingSubI16x8 | PackedIntegerBinaryOperation::SaturatingAddU16x8 | PackedIntegerBinaryOperation::SaturatingSubU16x8 | PackedIntegerBinaryOperation::MinI8x16 | PackedIntegerBinaryOperation::MaxI8x16 | PackedIntegerBinaryOperation::MinU16x8 | PackedIntegerBinaryOperation::MaxU16x8 | PackedIntegerBinaryOperation::MinU32x4 | PackedIntegerBinaryOperation::MaxU32x4 | PackedIntegerBinaryOperation::AvgU8x16 | PackedIntegerBinaryOperation::AvgU8x8 | PackedIntegerBinaryOperation::AvgU16x8 | PackedIntegerBinaryOperation::MulHighU16x8 | PackedIntegerBinaryOperation::MulAddWordsToI32x4 | PackedIntegerBinaryOperation::CmpEqU64x2 | PackedIntegerBinaryOperation::CmpGtI64x2 | PackedIntegerBinaryOperation::AlignRightBytesU8x16 { .. } | PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4 | PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4 | PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4 | PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4 | PackedIntegerBinaryOperation::BitOrI16x8 | PackedIntegerBinaryOperation::BitXorI16x8 | PackedIntegerBinaryOperation::BitAndU16x8 | PackedIntegerBinaryOperation::BitAndNotU16x8 | PackedIntegerBinaryOperation::BitOrU16x8 | PackedIntegerBinaryOperation::BitXorU16x8 | PackedIntegerBinaryOperation::BitAndI8x16 | PackedIntegerBinaryOperation::BitAndNotI8x16 | PackedIntegerBinaryOperation::BitOrI8x16 | PackedIntegerBinaryOperation::BitXorI8x16 | PackedIntegerBinaryOperation::BitAndNotU8x16 | PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8 | PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8 | PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8 | PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8 | PackedIntegerBinaryOperation::WrappingAddI16x16 | PackedIntegerBinaryOperation::WrappingSubI16x16 | PackedIntegerBinaryOperation::MulAddWordsI16x16ToI32x8 | PackedIntegerBinaryOperation::WrappingAddI32x8 | PackedIntegerBinaryOperation::WrappingSubI32x8 | PackedIntegerBinaryOperation::WrappingMulI32x8 | PackedIntegerBinaryOperation::PackI32x8PairToI16x16Saturating | PackedIntegerBinaryOperation::NarrowPairI16x16ToU8x32Saturating | PackedIntegerBinaryOperation::WrappingAddU8x32 | PackedIntegerBinaryOperation::WrappingSubU8x32 | PackedIntegerBinaryOperation::SaturatingAddU8x32 | PackedIntegerBinaryOperation::WrappingAddU16x16 | PackedIntegerBinaryOperation::WrappingSubU16x16 | PackedIntegerBinaryOperation::WrappingMulU16x16 | PackedIntegerBinaryOperation::SaturatingAddU16x16 | PackedIntegerBinaryOperation::SaturatingSubU16x16 | PackedIntegerBinaryOperation::MinU16x16 | PackedIntegerBinaryOperation::MaxU16x16 | PackedIntegerBinaryOperation::CmpEqU16x16 | PackedIntegerBinaryOperation::BitAndU16x16 | PackedIntegerBinaryOperation::BitOrU16x16 | PackedIntegerBinaryOperation::BitXorU16x16 | PackedIntegerBinaryOperation::WrappingAddI64x4 | PackedIntegerBinaryOperation::WrappingSubI64x4 | PackedIntegerBinaryOperation::CmpEqI64x4 | PackedIntegerBinaryOperation::CmpGtI64x4 | PackedIntegerBinaryOperation::BitAndI64x4 | PackedIntegerBinaryOperation::BitOrI64x4 | PackedIntegerBinaryOperation::BitXorI64x4 | PackedIntegerBinaryOperation::WrappingAddU16x32 | PackedIntegerBinaryOperation::WrappingSubU16x32 | PackedIntegerBinaryOperation::WrappingMulU16x32 | PackedIntegerBinaryOperation::SaturatingAddU16x32 | PackedIntegerBinaryOperation::SaturatingSubU16x32 | PackedIntegerBinaryOperation::MinU16x32 | PackedIntegerBinaryOperation::MaxU16x32 | PackedIntegerBinaryOperation::BitAndU16x32 | PackedIntegerBinaryOperation::BitOrU16x32 | PackedIntegerBinaryOperation::BitXorU16x32 | PackedIntegerBinaryOperation::WrappingAddI64x8 | PackedIntegerBinaryOperation::WrappingSubI64x8 | PackedIntegerBinaryOperation::BitAndI64x8 | PackedIntegerBinaryOperation::BitOrI64x8 | PackedIntegerBinaryOperation::BitXorI64x8 | PackedIntegerBinaryOperation::WrappingAddI8x64 | PackedIntegerBinaryOperation::WrappingSubI8x64 | PackedIntegerBinaryOperation::SaturatingAddI8x64 | PackedIntegerBinaryOperation::SaturatingSubI8x64 | PackedIntegerBinaryOperation::MinI8x64 | PackedIntegerBinaryOperation::MaxI8x64 | PackedIntegerBinaryOperation::BitAndI8x64 | PackedIntegerBinaryOperation::BitOrI8x64 | PackedIntegerBinaryOperation::BitXorI8x64 | PackedIntegerBinaryOperation::SaturatingAddI8x32 | PackedIntegerBinaryOperation::SaturatingSubI8x32 | PackedIntegerBinaryOperation::MinI8x32 | PackedIntegerBinaryOperation::MaxI8x32 | PackedIntegerBinaryOperation::CmpGtI8x32 | PackedIntegerBinaryOperation::BitAndNotU8x32 | PackedIntegerBinaryOperation::SaturatingSubU8x32 | PackedIntegerBinaryOperation::BitXorU8x32 | PackedIntegerBinaryOperation::BitAndU8x32 | PackedIntegerBinaryOperation::BitOrU8x32 | PackedIntegerBinaryOperation::MinU8x32 | PackedIntegerBinaryOperation::ShuffleBytesU8x32 | PackedIntegerBinaryOperation::MaxU8x32 | PackedIntegerBinaryOperation::EqualU8x32 | PackedIntegerBinaryOperation::UnpackLowWordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackHighWordsInLanesI16x16 | PackedIntegerBinaryOperation::PackI32x8PairInLanesToI16x16Saturating | PackedIntegerBinaryOperation::UnpackLowDoublewordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackHighDoublewordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackLowQuadwordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackHighQuadwordsInLanesI16x16 | PackedIntegerBinaryOperation::NarrowPairInLanesI16x16ToU8x32Saturating | PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16 | PackedIntegerBinaryOperation::ConcatPairU8x16ToU8x32 | PackedIntegerBinaryOperation::CmpGeU16x8 | PackedIntegerBinaryOperation::CmpGtU16x8 | PackedIntegerBinaryOperation::SubHalvingU16x8 | PackedIntegerBinaryOperation::ShiftLanesI16x8 | PackedIntegerBinaryOperation::ShiftLanesU16x8 | PackedIntegerBinaryOperation::WrappingMulI16x16 | PackedIntegerBinaryOperation::MulHighRoundScaleI16x16 | PackedIntegerBinaryOperation::UnpackLowDwordsInLanesI32x8 | PackedIntegerBinaryOperation::UnpackHighDwordsInLanesI32x8 | PackedIntegerBinaryOperation::UnpackLowBytesInLanesU8x32 | PackedIntegerBinaryOperation::UnpackHighBytesInLanesU8x32 | PackedIntegerBinaryOperation::UnpackLowWordsInLanesU8x32 | PackedIntegerBinaryOperation::UnpackHighWordsInLanesU8x32 | PackedIntegerBinaryOperation::MinI32x8 | PackedIntegerBinaryOperation::MaxI32x8 | PackedIntegerBinaryOperation::BitAndI32x8 | PackedIntegerBinaryOperation::BitOrI32x8 | PackedIntegerBinaryOperation::PermuteVarI32x8 | PackedIntegerBinaryOperation::MinI16x16 | PackedIntegerBinaryOperation::MaxI16x16 | PackedIntegerBinaryOperation::BitOrI16x16 | PackedIntegerBinaryOperation::CmpGtI16x16 | PackedIntegerBinaryOperation::BitAndI16x16 | PackedIntegerBinaryOperation::BitAndNotI16x16 | PackedIntegerBinaryOperation::AbsDiffI16x16 | PackedIntegerBinaryOperation::ConcatPairI16x8ToI16x16 | PackedIntegerBinaryOperation::ConcatPairI32x4ToI32x8 | PackedIntegerBinaryOperation::MulHighI16x16 | PackedIntegerBinaryOperation::MulAddBytesU8x16I8x16SaturatingToI16x8 | PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16 | PackedIntegerBinaryOperation::AlignRightBytesU8x32 { .. } | PackedIntegerBinaryOperation::Permute2x128I16x16 { .. } | PackedIntegerBinaryOperation::UnpackLowBytesU8x16 | PackedIntegerBinaryOperation::UnpackHighBytesU8x16 | PackedIntegerBinaryOperation::UnpackLowWordsU8x16 | PackedIntegerBinaryOperation::UnpackHighWordsU8x16 | PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16 | PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16 | PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16 | PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16 => unreachable!(),
                    }
                    })
                }
            };
            let elements = lanes.into_iter().map(|lane_value| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Signed(i128::from(lane_value)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                4,
                elements,
            );
        }
        if let OperationKind::PackedIntegerBinary {
            operation: PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating,
            left,
            right,
        } = &operation.kind
        {
            let result_int = terminal_semantics::packed_integer_array_type(
                types,
                result.structural_type,
                PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating,
                PackedArrayRole::Result,
            )
            .ok_or(malformed())?;
            let input_check = |ty| {
                terminal_semantics::packed_integer_array_type(
                    types,
                    ty,
                    PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating,
                    PackedArrayRole::Input,
                )
            };
            let left_lanes = self.packed_input_i64_lanes::<4>(left, input_check)?;
            let right_lanes = self.packed_input_i64_lanes::<4>(right, input_check)?;
            let elements = left_lanes.into_iter().chain(right_lanes).map(|lane_value| {
                let clamped_lane =
                    (lane_value as i32).clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16;
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Signed(i128::from(clamped_lane)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                8,
                elements,
            );
        }
        if let OperationKind::PackedIntegerBinary {
            operation: binary_operation @ PackedIntegerBinaryOperation::ConcatU8x8,
            left,
            right,
        } = &operation.kind
        {
            let result_int = terminal_semantics::packed_integer_array_type(
                types,
                result.structural_type,
                *binary_operation,
                PackedArrayRole::Result,
            )
            .ok_or(malformed())?;
            let input_check = |ty| {
                terminal_semantics::packed_integer_array_type(
                    types,
                    ty,
                    *binary_operation,
                    PackedArrayRole::Input,
                )
            };
            let right_check = |ty| {
                terminal_semantics::packed_integer_array_type(
                    types,
                    ty,
                    *binary_operation,
                    PackedArrayRole::RightInput,
                )
            };
            let left_lanes: [u64; 8] = self.packed_input_u64_lanes(left, input_check)?;
            let right_lanes: [u64; 8] = self.packed_input_u64_lanes(right, right_check)?;
            let output_values: Vec<u64> = left_lanes.into_iter().chain(right_lanes).collect();
            let count = output_values.len() as u64;
            let elements = output_values.into_iter().map(|lane_value| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(lane_value)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                count,
                elements,
            );
        }
        if let OperationKind::PackedIntegerBinary {
            operation: PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating,
            left,
            right,
        } = &operation.kind
        {
            let check = |ty, role| {
                terminal_semantics::packed_integer_array_type(
                    types,
                    ty,
                    PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating,
                    role,
                )
            };
            let result_int =
                check(result.structural_type, PackedArrayRole::Result).ok_or(malformed())?;
            let left_lanes =
                self.packed_input_i64_lanes::<8>(left, |ty| check(ty, PackedArrayRole::Input))?;
            let right_lanes =
                self.packed_input_i64_lanes::<8>(right, |ty| check(ty, PackedArrayRole::Input))?;
            let mut output_lanes = [0u64; 16];
            for lane_index in 0..8 {
                output_lanes[lane_index] = (left_lanes[lane_index] as i16).clamp(0, 255) as u64;
                output_lanes[8 + lane_index] =
                    (right_lanes[lane_index] as i16).clamp(0, 255) as u64;
            }
            let elements = output_lanes.into_iter().map(|lane_value| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(lane_value)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                16,
                elements,
            );
        }
        if let OperationKind::PackedIntegerUnary {
            operation:
                unary_operation @ (PackedIntegerUnaryOperation::MovemaskU8x16
                | PackedIntegerUnaryOperation::MovemaskU8x32
                | PackedIntegerUnaryOperation::MovemaskU32x4
                | PackedIntegerUnaryOperation::MovemaskU64x2),
            source,
        } = &operation.kind
        {
            let result_int = terminal_semantics::packed_integer_unary_array_type(
                types,
                result.structural_type,
                *unary_operation,
                PackedArrayRole::Result,
            )
            .ok_or(malformed())?;
            let mask = match *unary_operation {
                PackedIntegerUnaryOperation::MovemaskU8x16 => {
                    let source_lanes: [u64; 16] = self.packed_input_u64_lanes(source, |ty| {
                        terminal_semantics::packed_integer_unary_array_type(
                            types,
                            ty,
                            *unary_operation,
                            PackedArrayRole::Input,
                        )
                    })?;
                    let mut mask = 0u32;
                    for (lane_index, &lane) in source_lanes.iter().enumerate() {
                        if ((lane as u8) & 0x80) != 0 {
                            mask |= 1u32 << lane_index;
                        }
                    }
                    mask
                }
                PackedIntegerUnaryOperation::MovemaskU8x32 => {
                    let source_lanes: [u64; 32] = self.packed_input_u64_lanes(source, |ty| {
                        terminal_semantics::packed_integer_unary_array_type(
                            types,
                            ty,
                            *unary_operation,
                            PackedArrayRole::Input,
                        )
                    })?;
                    let mut mask = 0u32;
                    for (lane_index, &lane) in source_lanes.iter().enumerate() {
                        if ((lane as u8) & 0x80) != 0 {
                            mask |= 1u32 << lane_index;
                        }
                    }
                    mask
                }
                PackedIntegerUnaryOperation::MovemaskU32x4 => {
                    let source_lanes: [u64; 4] = self.packed_input_u64_lanes(source, |ty| {
                        terminal_semantics::packed_integer_unary_array_type(
                            types,
                            ty,
                            *unary_operation,
                            PackedArrayRole::Input,
                        )
                    })?;
                    let mut mask = 0u32;
                    for (lane_index, &lane) in source_lanes.iter().enumerate() {
                        if ((lane as u32) & 0x8000_0000) != 0 {
                            mask |= 1u32 << lane_index;
                        }
                    }
                    mask
                }
                PackedIntegerUnaryOperation::MovemaskU64x2 => {
                    let source_lanes: [u64; 2] = self.packed_input_u64_lanes(source, |ty| {
                        terminal_semantics::packed_integer_unary_array_type(
                            types,
                            ty,
                            *unary_operation,
                            PackedArrayRole::Input,
                        )
                    })?;
                    let mut mask = 0u32;
                    for (lane_index, &lane) in source_lanes.iter().enumerate() {
                        if (lane & 0x8000_0000_0000_0000) != 0 {
                            mask |= 1u32 << lane_index;
                        }
                    }
                    mask
                }
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { .. } | PackedIntegerUnaryOperation::WidenU8x8ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating | PackedIntegerUnaryOperation::LoadI16x4ZeroExtend | PackedIntegerUnaryOperation::WidenU8x4ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating | PackedIntegerUnaryOperation::AbsI16x8 | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenI16x4ToI32x4 | PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating | PackedIntegerUnaryOperation::Deinterleave3U8x16 | PackedIntegerUnaryOperation::Interleave3U8x16 | PackedIntegerUnaryOperation::Deinterleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x8 | PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 | PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 | PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 | PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. } | PackedIntegerUnaryOperation::LoadLeU32x4 | PackedIntegerUnaryOperation::ShiftLeftI16x8 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { .. } | PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. } | PackedIntegerUnaryOperation::AbsI8x16 | PackedIntegerUnaryOperation::AbsI32x4 | PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShuffleU32x4 { .. } | PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. } | PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { .. } | PackedIntegerUnaryOperation::WidenU8x16ToI16x16 | PackedIntegerUnaryOperation::WidenI16x8ToI32x8 | PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ReduceAddU8x16 | PackedIntegerUnaryOperation::ReduceMinU8x16 | PackedIntegerUnaryOperation::ReduceMaxU8x16 | PackedIntegerUnaryOperation::ReduceAddI16x8 | PackedIntegerUnaryOperation::ReduceMinI16x8 | PackedIntegerUnaryOperation::ReduceMaxI16x8 | PackedIntegerUnaryOperation::ReduceMinU16x8 | PackedIntegerUnaryOperation::ReduceMaxU16x8 | PackedIntegerUnaryOperation::ReduceAddI32x4 | PackedIntegerUnaryOperation::ReduceMinI32x4 | PackedIntegerUnaryOperation::ReduceMaxI32x4 | PackedIntegerUnaryOperation::ReduceMinU32x4 | PackedIntegerUnaryOperation::ReduceMaxU32x4 | PackedIntegerUnaryOperation::LoadLeI16x8 | PackedIntegerUnaryOperation::StoreLeI16x8 | PackedIntegerUnaryOperation::LoadLeU16x8 | PackedIntegerUnaryOperation::StoreLeU16x8 | PackedIntegerUnaryOperation::LoadLeI32x4 | PackedIntegerUnaryOperation::StoreLeI32x4 | PackedIntegerUnaryOperation::StoreLeU32x4 | PackedIntegerUnaryOperation::CastU16x8ToI16x8 | PackedIntegerUnaryOperation::CastI16x8ToU16x8 | PackedIntegerUnaryOperation::CastU32x4ToI32x4 | PackedIntegerUnaryOperation::CastI32x4ToU32x4 | PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::LowHalfU8x32 | PackedIntegerUnaryOperation::HighHalfU8x32 | PackedIntegerUnaryOperation::LowHalfI16x16 | PackedIntegerUnaryOperation::HighHalfI16x16 | PackedIntegerUnaryOperation::LowHalfI32x8 | PackedIntegerUnaryOperation::HighHalfI32x8 | PackedIntegerUnaryOperation::WidenU8x8ToI32x8 | PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { .. } | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32 | PackedIntegerUnaryOperation::ShiftLeftI16x16 { .. } | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32 | PackedIntegerUnaryOperation::AbsI8x32 | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32 | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 | PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { .. } | PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 | PackedIntegerUnaryOperation::LoadLeI32x8 | PackedIntegerUnaryOperation::CastU64x2ToU8x16 | PackedIntegerUnaryOperation::CastU8x16ToU64x2 => unreachable!(),
            };
            let elements = [Ok(TerminalScalarValue::Integer {
                scalar_type: result_int,
                value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(mask)),
            })];
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                1,
                elements,
            );
        }
        if let OperationKind::PackedIntegerUnary {
            operation:
                unary_operation @ (PackedIntegerUnaryOperation::Deinterleave3U8x16
                | PackedIntegerUnaryOperation::Interleave3U8x16
                | PackedIntegerUnaryOperation::Deinterleave4U8x16
                | PackedIntegerUnaryOperation::Interleave4U8x16
                | PackedIntegerUnaryOperation::Interleave4U8x8),
            source: input,
        } = &operation.kind
        {
            let result_int = terminal_semantics::packed_integer_unary_array_type(
                types,
                result.structural_type,
                *unary_operation,
                PackedArrayRole::Result,
            )
            .ok_or(malformed())?;
            let input_check = |ty| {
                terminal_semantics::packed_integer_unary_array_type(
                    types,
                    ty,
                    *unary_operation,
                    PackedArrayRole::Input,
                )
            };
            let result_lanes: Vec<u64> = match unary_operation {
                PackedIntegerUnaryOperation::Deinterleave3U8x16 => {
                    let input_lanes: [u64; 48] = self.packed_input_u64_lanes(input, input_check)?;
                    let mut output_lanes = Vec::with_capacity(48);
                    for channel_index in 0..3 {
                        for sample_index in 0..16 {
                            output_lanes.push(input_lanes[sample_index * 3 + channel_index] & 0xFF);
                        }
                    }
                    output_lanes
                }
                PackedIntegerUnaryOperation::Interleave3U8x16 => {
                    let input_lanes: [u64; 48] = self.packed_input_u64_lanes(input, input_check)?;
                    let mut output_lanes = Vec::with_capacity(48);
                    for sample_index in 0..16 {
                        for channel_index in 0..3 {
                            output_lanes
                                .push(input_lanes[channel_index * 16 + sample_index] & 0xFF);
                        }
                    }
                    output_lanes
                }
                PackedIntegerUnaryOperation::Deinterleave4U8x16 => {
                    let input_lanes: [u64; 64] = self.packed_input_u64_lanes(input, input_check)?;
                    let mut output_lanes = Vec::with_capacity(64);
                    for channel_index in 0..4 {
                        for sample_index in 0..16 {
                            output_lanes.push(input_lanes[sample_index * 4 + channel_index] & 0xFF);
                        }
                    }
                    output_lanes
                }
                PackedIntegerUnaryOperation::Interleave4U8x16 => {
                    let input_lanes: [u64; 64] = self.packed_input_u64_lanes(input, input_check)?;
                    let mut output_lanes = Vec::with_capacity(64);
                    for sample_index in 0..16 {
                        for channel_index in 0..4 {
                            output_lanes
                                .push(input_lanes[channel_index * 16 + sample_index] & 0xFF);
                        }
                    }
                    output_lanes
                }
                PackedIntegerUnaryOperation::Interleave4U8x8 => {
                    let input_lanes: [u64; 32] = self.packed_input_u64_lanes(input, input_check)?;
                    let mut output_lanes = Vec::with_capacity(32);
                    for sample_index in 0..8 {
                        for channel_index in 0..4 {
                            output_lanes.push(input_lanes[channel_index * 8 + sample_index] & 0xFF);
                        }
                    }
                    output_lanes
                }
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { .. } | PackedIntegerUnaryOperation::WidenU8x8ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating | PackedIntegerUnaryOperation::LoadI16x4ZeroExtend | PackedIntegerUnaryOperation::WidenU8x4ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating | PackedIntegerUnaryOperation::AbsI16x8 | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenI16x4ToI32x4 | PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating | PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 | PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 | PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 | PackedIntegerUnaryOperation::MovemaskU8x16 | PackedIntegerUnaryOperation::MovemaskU8x32 | PackedIntegerUnaryOperation::MovemaskU32x4 | PackedIntegerUnaryOperation::MovemaskU64x2 | PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. } | PackedIntegerUnaryOperation::LoadLeU32x4 | PackedIntegerUnaryOperation::ShiftLeftI16x8 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { .. } | PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. } | PackedIntegerUnaryOperation::AbsI8x16 | PackedIntegerUnaryOperation::AbsI32x4 | PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShuffleU32x4 { .. } | PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. } | PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { .. } | PackedIntegerUnaryOperation::WidenU8x16ToI16x16 | PackedIntegerUnaryOperation::WidenI16x8ToI32x8 | PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ReduceAddU8x16 | PackedIntegerUnaryOperation::ReduceMinU8x16 | PackedIntegerUnaryOperation::ReduceMaxU8x16 | PackedIntegerUnaryOperation::ReduceAddI16x8 | PackedIntegerUnaryOperation::ReduceMinI16x8 | PackedIntegerUnaryOperation::ReduceMaxI16x8 | PackedIntegerUnaryOperation::ReduceMinU16x8 | PackedIntegerUnaryOperation::ReduceMaxU16x8 | PackedIntegerUnaryOperation::ReduceAddI32x4 | PackedIntegerUnaryOperation::ReduceMinI32x4 | PackedIntegerUnaryOperation::ReduceMaxI32x4 | PackedIntegerUnaryOperation::ReduceMinU32x4 | PackedIntegerUnaryOperation::ReduceMaxU32x4 | PackedIntegerUnaryOperation::LoadLeI16x8 | PackedIntegerUnaryOperation::StoreLeI16x8 | PackedIntegerUnaryOperation::LoadLeU16x8 | PackedIntegerUnaryOperation::StoreLeU16x8 | PackedIntegerUnaryOperation::LoadLeI32x4 | PackedIntegerUnaryOperation::StoreLeI32x4 | PackedIntegerUnaryOperation::StoreLeU32x4 | PackedIntegerUnaryOperation::CastU16x8ToI16x8 | PackedIntegerUnaryOperation::CastI16x8ToU16x8 | PackedIntegerUnaryOperation::CastU32x4ToI32x4 | PackedIntegerUnaryOperation::CastI32x4ToU32x4 | PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::LowHalfU8x32 | PackedIntegerUnaryOperation::HighHalfU8x32 | PackedIntegerUnaryOperation::LowHalfI16x16 | PackedIntegerUnaryOperation::HighHalfI16x16 | PackedIntegerUnaryOperation::LowHalfI32x8 | PackedIntegerUnaryOperation::HighHalfI32x8 | PackedIntegerUnaryOperation::WidenU8x8ToI32x8 | PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { .. } | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32 | PackedIntegerUnaryOperation::ShiftLeftI16x16 { .. } | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32 | PackedIntegerUnaryOperation::AbsI8x32 | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32 | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 | PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { .. } | PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 | PackedIntegerUnaryOperation::LoadLeI32x8 | PackedIntegerUnaryOperation::CastU64x2ToU8x16 | PackedIntegerUnaryOperation::CastU8x16ToU64x2 => unreachable!(),
            };
            let count = result_lanes.len() as u64;
            let elements = result_lanes.into_iter().map(|lane_value| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(lane_value)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                count,
                elements,
            );
        }
        if let OperationKind::PackedIntegerUnary {
            operation:
                unary_operation @ (PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4
                | PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4),
            source,
        } = &operation.kind
        {
            let check = |ty, role| {
                terminal_semantics::packed_integer_unary_array_type(
                    types,
                    ty,
                    *unary_operation,
                    role,
                )
            };
            let result_int =
                check(result.structural_type, PackedArrayRole::Result).ok_or(malformed())?;
            let input_lanes =
                self.packed_input_i64_lanes::<8>(source, |ty| check(ty, PackedArrayRole::Input))?;
            let base = if matches!(
                unary_operation,
                PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4
            ) {
                4
            } else {
                0
            };
            let elements = (0..4).map(|lane_index| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Signed(i128::from(
                        input_lanes[base + lane_index] as i16 as i32,
                    )),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                4,
                elements,
            );
        }
        if let OperationKind::PackedIntegerUnary {
            operation: PackedIntegerUnaryOperation::LoadLeU32x4,
            source,
        } = &operation.kind
        {
            let check = |ty, role| {
                terminal_semantics::packed_integer_unary_array_type(
                    types,
                    ty,
                    PackedIntegerUnaryOperation::LoadLeU32x4,
                    role,
                )
            };
            let result_int =
                check(result.structural_type, PackedArrayRole::Result).ok_or(malformed())?;
            let bytes: [u64; 16] =
                self.packed_input_u64_lanes(source, |ty| check(ty, PackedArrayRole::Input))?;
            let elements = (0..4).map(|group_index| {
                let base = group_index * 4;
                let word = u32::from_le_bytes([
                    bytes[base] as u8,
                    bytes[base + 1] as u8,
                    bytes[base + 2] as u8,
                    bytes[base + 3] as u8,
                ]);
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(word)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                4,
                elements,
            );
        }
        if let OperationKind::PackedIntegerUnary {
            operation:
                PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating {
                    count,
                },
            source,
        } = &operation.kind
        {
            return self.execute_packed_uqrshrn_u16x8_to_u8x8(result, *count, source);
        }
        if let OperationKind::PackedIntegerUnary {
            operation:
                unary_operation @ (PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. }
                | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. }),
            source,
        } = &operation.kind
        {
            let check = |ty, role| {
                terminal_semantics::packed_integer_unary_array_type(
                    types,
                    ty,
                    *unary_operation,
                    role,
                )
            };
            let result_int =
                check(result.structural_type, PackedArrayRole::Result).ok_or(malformed())?;
            let input_lanes: [i64; 4] =
                self.packed_input_i64_lanes(source, |ty| check(ty, PackedArrayRole::Input))?;
            let output_values: [i32; 4] = match *unary_operation {
                PackedIntegerUnaryOperation::ShiftLeftI32x4 { count: shift_count @ 0..=31 } => {
                    std::array::from_fn(|lane_index| ((input_lanes[lane_index] as i32 as u32) << shift_count) as i32)
                }
                PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { count: shift_count @ 0..=31 } => {
                    std::array::from_fn(|lane_index| ((input_lanes[lane_index] as i32 as u32) >> shift_count) as i32)
                }
                PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. }
                | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. } => {
                    return Err(malformed());
                }
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { .. } | PackedIntegerUnaryOperation::WidenU8x8ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating | PackedIntegerUnaryOperation::LoadI16x4ZeroExtend | PackedIntegerUnaryOperation::WidenU8x4ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating | PackedIntegerUnaryOperation::AbsI16x8 | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenI16x4ToI32x4 | PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating | PackedIntegerUnaryOperation::Deinterleave3U8x16 | PackedIntegerUnaryOperation::Interleave3U8x16 | PackedIntegerUnaryOperation::Deinterleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x8 | PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 | PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 | PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 | PackedIntegerUnaryOperation::MovemaskU8x16 | PackedIntegerUnaryOperation::MovemaskU8x32 | PackedIntegerUnaryOperation::MovemaskU32x4 | PackedIntegerUnaryOperation::MovemaskU64x2 | PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. } | PackedIntegerUnaryOperation::LoadLeU32x4 | PackedIntegerUnaryOperation::ShiftLeftI16x8 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { .. } | PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. } | PackedIntegerUnaryOperation::AbsI8x16 | PackedIntegerUnaryOperation::AbsI32x4 | PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShuffleU32x4 { .. } | PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { .. } | PackedIntegerUnaryOperation::WidenU8x16ToI16x16 | PackedIntegerUnaryOperation::WidenI16x8ToI32x8 | PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ReduceAddU8x16 | PackedIntegerUnaryOperation::ReduceMinU8x16 | PackedIntegerUnaryOperation::ReduceMaxU8x16 | PackedIntegerUnaryOperation::ReduceAddI16x8 | PackedIntegerUnaryOperation::ReduceMinI16x8 | PackedIntegerUnaryOperation::ReduceMaxI16x8 | PackedIntegerUnaryOperation::ReduceMinU16x8 | PackedIntegerUnaryOperation::ReduceMaxU16x8 | PackedIntegerUnaryOperation::ReduceAddI32x4 | PackedIntegerUnaryOperation::ReduceMinI32x4 | PackedIntegerUnaryOperation::ReduceMaxI32x4 | PackedIntegerUnaryOperation::ReduceMinU32x4 | PackedIntegerUnaryOperation::ReduceMaxU32x4 | PackedIntegerUnaryOperation::LoadLeI16x8 | PackedIntegerUnaryOperation::StoreLeI16x8 | PackedIntegerUnaryOperation::LoadLeU16x8 | PackedIntegerUnaryOperation::StoreLeU16x8 | PackedIntegerUnaryOperation::LoadLeI32x4 | PackedIntegerUnaryOperation::StoreLeI32x4 | PackedIntegerUnaryOperation::StoreLeU32x4 | PackedIntegerUnaryOperation::CastU16x8ToI16x8 | PackedIntegerUnaryOperation::CastI16x8ToU16x8 | PackedIntegerUnaryOperation::CastU32x4ToI32x4 | PackedIntegerUnaryOperation::CastI32x4ToU32x4 | PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::LowHalfU8x32 | PackedIntegerUnaryOperation::HighHalfU8x32 | PackedIntegerUnaryOperation::LowHalfI16x16 | PackedIntegerUnaryOperation::HighHalfI16x16 | PackedIntegerUnaryOperation::LowHalfI32x8 | PackedIntegerUnaryOperation::HighHalfI32x8 | PackedIntegerUnaryOperation::WidenU8x8ToI32x8 | PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { .. } | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32 | PackedIntegerUnaryOperation::ShiftLeftI16x16 { .. } | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32 | PackedIntegerUnaryOperation::AbsI8x32 | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32 | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 | PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { .. } | PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 | PackedIntegerUnaryOperation::LoadLeI32x8 | PackedIntegerUnaryOperation::CastU64x2ToU8x16 | PackedIntegerUnaryOperation::CastU8x16ToU64x2 => unreachable!(),
            };
            let elements = output_values.into_iter().map(|lane_value| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Signed(i128::from(lane_value)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                4,
                elements,
            );
        }
        if let OperationKind::PackedIntegerUnary {
            operation:
                unary_operation @ (PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. }
                | PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. }
                | PackedIntegerUnaryOperation::ShuffleU32x4 { .. }),
            source,
        } = &operation.kind
        {
            let check = |ty, role| {
                terminal_semantics::packed_integer_unary_array_type(
                    types,
                    ty,
                    *unary_operation,
                    role,
                )
            };
            let result_int =
                check(result.structural_type, PackedArrayRole::Result).ok_or(malformed())?;
            let input_lanes: [u64; 4] =
                self.packed_input_u64_lanes(source, |ty| check(ty, PackedArrayRole::Input))?;
            let output_values: [u64; 4] = match *unary_operation {
                PackedIntegerUnaryOperation::ShiftLeftU32x4 { count: shift_count @ 0..=31 } => {
                    std::array::from_fn(|lane_index| u64::from((input_lanes[lane_index] as u32) << shift_count))
                }
                PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { count: shift_count @ 0..=31 } => {
                    std::array::from_fn(|lane_index| u64::from((input_lanes[lane_index] as u32) >> shift_count))
                }
                PackedIntegerUnaryOperation::ShuffleU32x4 { control } => {
                    std::array::from_fn(|lane_index| input_lanes[usize::from((control >> (lane_index * 2)) & 3)])
                }
                PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. }
                | PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. } => {
                    return Err(malformed());
                }
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { .. } | PackedIntegerUnaryOperation::WidenU8x8ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating | PackedIntegerUnaryOperation::LoadI16x4ZeroExtend | PackedIntegerUnaryOperation::WidenU8x4ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating | PackedIntegerUnaryOperation::AbsI16x8 | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenI16x4ToI32x4 | PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating | PackedIntegerUnaryOperation::Deinterleave3U8x16 | PackedIntegerUnaryOperation::Interleave3U8x16 | PackedIntegerUnaryOperation::Deinterleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x8 | PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 | PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 | PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 | PackedIntegerUnaryOperation::MovemaskU8x16 | PackedIntegerUnaryOperation::MovemaskU8x32 | PackedIntegerUnaryOperation::MovemaskU32x4 | PackedIntegerUnaryOperation::MovemaskU64x2 | PackedIntegerUnaryOperation::LoadLeU32x4 | PackedIntegerUnaryOperation::ShiftLeftI16x8 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { .. } | PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. } | PackedIntegerUnaryOperation::AbsI8x16 | PackedIntegerUnaryOperation::AbsI32x4 | PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. } | PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { .. } | PackedIntegerUnaryOperation::WidenU8x16ToI16x16 | PackedIntegerUnaryOperation::WidenI16x8ToI32x8 | PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ReduceAddU8x16 | PackedIntegerUnaryOperation::ReduceMinU8x16 | PackedIntegerUnaryOperation::ReduceMaxU8x16 | PackedIntegerUnaryOperation::ReduceAddI16x8 | PackedIntegerUnaryOperation::ReduceMinI16x8 | PackedIntegerUnaryOperation::ReduceMaxI16x8 | PackedIntegerUnaryOperation::ReduceMinU16x8 | PackedIntegerUnaryOperation::ReduceMaxU16x8 | PackedIntegerUnaryOperation::ReduceAddI32x4 | PackedIntegerUnaryOperation::ReduceMinI32x4 | PackedIntegerUnaryOperation::ReduceMaxI32x4 | PackedIntegerUnaryOperation::ReduceMinU32x4 | PackedIntegerUnaryOperation::ReduceMaxU32x4 | PackedIntegerUnaryOperation::LoadLeI16x8 | PackedIntegerUnaryOperation::StoreLeI16x8 | PackedIntegerUnaryOperation::LoadLeU16x8 | PackedIntegerUnaryOperation::StoreLeU16x8 | PackedIntegerUnaryOperation::LoadLeI32x4 | PackedIntegerUnaryOperation::StoreLeI32x4 | PackedIntegerUnaryOperation::StoreLeU32x4 | PackedIntegerUnaryOperation::CastU16x8ToI16x8 | PackedIntegerUnaryOperation::CastI16x8ToU16x8 | PackedIntegerUnaryOperation::CastU32x4ToI32x4 | PackedIntegerUnaryOperation::CastI32x4ToU32x4 | PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::LowHalfU8x32 | PackedIntegerUnaryOperation::HighHalfU8x32 | PackedIntegerUnaryOperation::LowHalfI16x16 | PackedIntegerUnaryOperation::HighHalfI16x16 | PackedIntegerUnaryOperation::LowHalfI32x8 | PackedIntegerUnaryOperation::HighHalfI32x8 | PackedIntegerUnaryOperation::WidenU8x8ToI32x8 | PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { .. } | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32 | PackedIntegerUnaryOperation::ShiftLeftI16x16 { .. } | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32 | PackedIntegerUnaryOperation::AbsI8x32 | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32 | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 | PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { .. } | PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 | PackedIntegerUnaryOperation::LoadLeI32x8 | PackedIntegerUnaryOperation::CastU64x2ToU8x16 | PackedIntegerUnaryOperation::CastU8x16ToU64x2 => unreachable!(),
            };
            let elements = output_values.into_iter().map(|lane_value| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(lane_value)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                4,
                elements,
            );
        }
        if let OperationKind::PackedIntegerUnary {
            operation:
                unary_operation @ (PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. }
                | PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. }),
            source,
        } = &operation.kind
        {
            let check = |ty, role| {
                terminal_semantics::packed_integer_unary_array_type(
                    types,
                    ty,
                    *unary_operation,
                    role,
                )
            };
            let result_int =
                check(result.structural_type, PackedArrayRole::Result).ok_or(malformed())?;
            let input_lanes: [u64; 2] =
                self.packed_input_u64_lanes(source, |ty| check(ty, PackedArrayRole::Input))?;
            let output_values: [u64; 2] = match *unary_operation {
                PackedIntegerUnaryOperation::ShiftLeftU64x2 { count: shift_count @ 0..=63 } => {
                    std::array::from_fn(|lane_index| input_lanes[lane_index] << shift_count)
                }
                PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { count: shift_count @ 0..=63 } => {
                    std::array::from_fn(|lane_index| input_lanes[lane_index] >> shift_count)
                }
                PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. }
                | PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. } => {
                    return Err(malformed());
                }
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { .. } | PackedIntegerUnaryOperation::WidenU8x8ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating | PackedIntegerUnaryOperation::LoadI16x4ZeroExtend | PackedIntegerUnaryOperation::WidenU8x4ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating | PackedIntegerUnaryOperation::AbsI16x8 | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenI16x4ToI32x4 | PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating | PackedIntegerUnaryOperation::Deinterleave3U8x16 | PackedIntegerUnaryOperation::Interleave3U8x16 | PackedIntegerUnaryOperation::Deinterleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x8 | PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 | PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 | PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 | PackedIntegerUnaryOperation::MovemaskU8x16 | PackedIntegerUnaryOperation::MovemaskU8x32 | PackedIntegerUnaryOperation::MovemaskU32x4 | PackedIntegerUnaryOperation::MovemaskU64x2 | PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. } | PackedIntegerUnaryOperation::LoadLeU32x4 | PackedIntegerUnaryOperation::ShiftLeftI16x8 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { .. } | PackedIntegerUnaryOperation::AbsI8x16 | PackedIntegerUnaryOperation::AbsI32x4 | PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShuffleU32x4 { .. } | PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. } | PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { .. } | PackedIntegerUnaryOperation::WidenU8x16ToI16x16 | PackedIntegerUnaryOperation::WidenI16x8ToI32x8 | PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ReduceAddU8x16 | PackedIntegerUnaryOperation::ReduceMinU8x16 | PackedIntegerUnaryOperation::ReduceMaxU8x16 | PackedIntegerUnaryOperation::ReduceAddI16x8 | PackedIntegerUnaryOperation::ReduceMinI16x8 | PackedIntegerUnaryOperation::ReduceMaxI16x8 | PackedIntegerUnaryOperation::ReduceMinU16x8 | PackedIntegerUnaryOperation::ReduceMaxU16x8 | PackedIntegerUnaryOperation::ReduceAddI32x4 | PackedIntegerUnaryOperation::ReduceMinI32x4 | PackedIntegerUnaryOperation::ReduceMaxI32x4 | PackedIntegerUnaryOperation::ReduceMinU32x4 | PackedIntegerUnaryOperation::ReduceMaxU32x4 | PackedIntegerUnaryOperation::LoadLeI16x8 | PackedIntegerUnaryOperation::StoreLeI16x8 | PackedIntegerUnaryOperation::LoadLeU16x8 | PackedIntegerUnaryOperation::StoreLeU16x8 | PackedIntegerUnaryOperation::LoadLeI32x4 | PackedIntegerUnaryOperation::StoreLeI32x4 | PackedIntegerUnaryOperation::StoreLeU32x4 | PackedIntegerUnaryOperation::CastU16x8ToI16x8 | PackedIntegerUnaryOperation::CastI16x8ToU16x8 | PackedIntegerUnaryOperation::CastU32x4ToI32x4 | PackedIntegerUnaryOperation::CastI32x4ToU32x4 | PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::LowHalfU8x32 | PackedIntegerUnaryOperation::HighHalfU8x32 | PackedIntegerUnaryOperation::LowHalfI16x16 | PackedIntegerUnaryOperation::HighHalfI16x16 | PackedIntegerUnaryOperation::LowHalfI32x8 | PackedIntegerUnaryOperation::HighHalfI32x8 | PackedIntegerUnaryOperation::WidenU8x8ToI32x8 | PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { .. } | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32 | PackedIntegerUnaryOperation::ShiftLeftI16x16 { .. } | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32 | PackedIntegerUnaryOperation::AbsI8x32 | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32 | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 | PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { .. } | PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 | PackedIntegerUnaryOperation::LoadLeI32x8 | PackedIntegerUnaryOperation::CastU64x2ToU8x16 | PackedIntegerUnaryOperation::CastU8x16ToU64x2 => unreachable!(),
            };
            let elements = output_values.into_iter().map(|lane_value| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(lane_value)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                2,
                elements,
            );
        }
        if let OperationKind::PackedIntegerUnary {
            operation:
                unary_operation @ (PackedIntegerUnaryOperation::AbsI8x16
                | PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. }
                | PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. }),
            source,
        } = &operation.kind
        {
            let check = |ty, role| {
                terminal_semantics::packed_integer_unary_array_type(
                    types,
                    ty,
                    *unary_operation,
                    role,
                )
            };
            let result_int =
                check(result.structural_type, PackedArrayRole::Result).ok_or(malformed())?;
            let input_lanes: [i16; 16] =
                self.packed_input_lanes(source, |ty| check(ty, PackedArrayRole::Input))?;
            let out_bytes: [u8; 16] = match *unary_operation {
                PackedIntegerUnaryOperation::AbsI8x16 => {
                    std::array::from_fn(|lane_index| (input_lanes[lane_index] as u8 as i8).wrapping_abs() as u8)
                }
                PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { count: byte_shift @ 0..=15 } => {
                    let shift = usize::from(byte_shift);
                    std::array::from_fn(|lane_index| {
                        if lane_index >= shift {
                            input_lanes[lane_index - shift] as u8
                        } else {
                            0u8
                        }
                    })
                }
                PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { count: byte_shift @ 0..=15 } => {
                    let shift = usize::from(byte_shift);
                    std::array::from_fn(|lane_index| {
                        if lane_index + shift < 16 {
                            input_lanes[lane_index + shift] as u8
                        } else {
                            0u8
                        }
                    })
                }
                PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. }
                | PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. } => {
                    return Err(malformed());
                }
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { .. } | PackedIntegerUnaryOperation::WidenU8x8ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating | PackedIntegerUnaryOperation::LoadI16x4ZeroExtend | PackedIntegerUnaryOperation::WidenU8x4ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating | PackedIntegerUnaryOperation::AbsI16x8 | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenI16x4ToI32x4 | PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating | PackedIntegerUnaryOperation::Deinterleave3U8x16 | PackedIntegerUnaryOperation::Interleave3U8x16 | PackedIntegerUnaryOperation::Deinterleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x8 | PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 | PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 | PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 | PackedIntegerUnaryOperation::MovemaskU8x16 | PackedIntegerUnaryOperation::MovemaskU8x32 | PackedIntegerUnaryOperation::MovemaskU32x4 | PackedIntegerUnaryOperation::MovemaskU64x2 | PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. } | PackedIntegerUnaryOperation::LoadLeU32x4 | PackedIntegerUnaryOperation::ShiftLeftI16x8 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { .. } | PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. } | PackedIntegerUnaryOperation::AbsI32x4 | PackedIntegerUnaryOperation::ShuffleU32x4 { .. } | PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. } | PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { .. } | PackedIntegerUnaryOperation::WidenU8x16ToI16x16 | PackedIntegerUnaryOperation::WidenI16x8ToI32x8 | PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ReduceAddU8x16 | PackedIntegerUnaryOperation::ReduceMinU8x16 | PackedIntegerUnaryOperation::ReduceMaxU8x16 | PackedIntegerUnaryOperation::ReduceAddI16x8 | PackedIntegerUnaryOperation::ReduceMinI16x8 | PackedIntegerUnaryOperation::ReduceMaxI16x8 | PackedIntegerUnaryOperation::ReduceMinU16x8 | PackedIntegerUnaryOperation::ReduceMaxU16x8 | PackedIntegerUnaryOperation::ReduceAddI32x4 | PackedIntegerUnaryOperation::ReduceMinI32x4 | PackedIntegerUnaryOperation::ReduceMaxI32x4 | PackedIntegerUnaryOperation::ReduceMinU32x4 | PackedIntegerUnaryOperation::ReduceMaxU32x4 | PackedIntegerUnaryOperation::LoadLeI16x8 | PackedIntegerUnaryOperation::StoreLeI16x8 | PackedIntegerUnaryOperation::LoadLeU16x8 | PackedIntegerUnaryOperation::StoreLeU16x8 | PackedIntegerUnaryOperation::LoadLeI32x4 | PackedIntegerUnaryOperation::StoreLeI32x4 | PackedIntegerUnaryOperation::StoreLeU32x4 | PackedIntegerUnaryOperation::CastU16x8ToI16x8 | PackedIntegerUnaryOperation::CastI16x8ToU16x8 | PackedIntegerUnaryOperation::CastU32x4ToI32x4 | PackedIntegerUnaryOperation::CastI32x4ToU32x4 | PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::LowHalfU8x32 | PackedIntegerUnaryOperation::HighHalfU8x32 | PackedIntegerUnaryOperation::LowHalfI16x16 | PackedIntegerUnaryOperation::HighHalfI16x16 | PackedIntegerUnaryOperation::LowHalfI32x8 | PackedIntegerUnaryOperation::HighHalfI32x8 | PackedIntegerUnaryOperation::WidenU8x8ToI32x8 | PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { .. } | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32 | PackedIntegerUnaryOperation::ShiftLeftI16x16 { .. } | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32 | PackedIntegerUnaryOperation::AbsI8x32 | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32 | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 | PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { .. } | PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 | PackedIntegerUnaryOperation::LoadLeI32x8 | PackedIntegerUnaryOperation::CastU64x2ToU8x16 | PackedIntegerUnaryOperation::CastU8x16ToU64x2 => unreachable!(),
            };
            let elements = out_bytes.into_iter().map(|byte| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(byte)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                16,
                elements,
            );
        }
        if let OperationKind::PackedIntegerUnary {
            operation:
                unary_operation @ (PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. }
                | PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 {
                    ..
                }
                | PackedIntegerUnaryOperation::WidenI16x4ToI32x4
                | PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating
                | PackedIntegerUnaryOperation::AbsI32x4),
            source,
        } = &operation.kind
        {
            let check = |ty, role| {
                terminal_semantics::packed_integer_unary_array_type(
                    types,
                    ty,
                    *unary_operation,
                    role,
                )
            };
            let result_int =
                check(result.structural_type, PackedArrayRole::Result).ok_or(malformed())?;
            let input_lanes =
                self.packed_input_i64_lanes::<4>(source, |ty| check(ty, PackedArrayRole::Input))?;
            let output_values: [i128; 4] = match *unary_operation {
                PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { count: shift_count @ 0..=31 } => {
                    std::array::from_fn(|lane_index| i128::from((input_lanes[lane_index] as i32) >> shift_count))
                }
                PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { count: 0 } => {
                    std::array::from_fn(|lane_index| i128::from(input_lanes[lane_index] as i32))
                }
                PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 {
                    count: shift_count @ 1..=31,
                } => {
                    let round = 1i64 << (shift_count - 1);
                    std::array::from_fn(|lane_index| {
                        i128::from(((i64::from(input_lanes[lane_index] as i32) + round) >> shift_count) as i32)
                    })
                }
                PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. }
                | PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { .. } => {
                    return Err(malformed());
                }
                PackedIntegerUnaryOperation::WidenI16x4ToI32x4 => {
                    std::array::from_fn(|lane_index| i128::from(input_lanes[lane_index] as i16 as i32))
                }
                PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating => {
                    std::array::from_fn(|lane_index| {
                        i128::from(
                            (input_lanes[lane_index] as i32).clamp(i32::from(i16::MIN), i32::from(i16::MAX))
                                as i16,
                        )
                    })
                }
                PackedIntegerUnaryOperation::AbsI32x4 => {
                    std::array::from_fn(|lane_index| i128::from((input_lanes[lane_index] as i32).wrapping_abs()))
                }
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { .. } | PackedIntegerUnaryOperation::WidenU8x8ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating | PackedIntegerUnaryOperation::LoadI16x4ZeroExtend | PackedIntegerUnaryOperation::WidenU8x4ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating | PackedIntegerUnaryOperation::AbsI16x8 | PackedIntegerUnaryOperation::Deinterleave3U8x16 | PackedIntegerUnaryOperation::Interleave3U8x16 | PackedIntegerUnaryOperation::Deinterleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x8 | PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 | PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 | PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 | PackedIntegerUnaryOperation::MovemaskU8x16 | PackedIntegerUnaryOperation::MovemaskU8x32 | PackedIntegerUnaryOperation::MovemaskU32x4 | PackedIntegerUnaryOperation::MovemaskU64x2 | PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. } | PackedIntegerUnaryOperation::LoadLeU32x4 | PackedIntegerUnaryOperation::ShiftLeftI16x8 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { .. } | PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. } | PackedIntegerUnaryOperation::AbsI8x16 | PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShuffleU32x4 { .. } | PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. } | PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { .. } | PackedIntegerUnaryOperation::WidenU8x16ToI16x16 | PackedIntegerUnaryOperation::WidenI16x8ToI32x8 | PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ReduceAddU8x16 | PackedIntegerUnaryOperation::ReduceMinU8x16 | PackedIntegerUnaryOperation::ReduceMaxU8x16 | PackedIntegerUnaryOperation::ReduceAddI16x8 | PackedIntegerUnaryOperation::ReduceMinI16x8 | PackedIntegerUnaryOperation::ReduceMaxI16x8 | PackedIntegerUnaryOperation::ReduceMinU16x8 | PackedIntegerUnaryOperation::ReduceMaxU16x8 | PackedIntegerUnaryOperation::ReduceAddI32x4 | PackedIntegerUnaryOperation::ReduceMinI32x4 | PackedIntegerUnaryOperation::ReduceMaxI32x4 | PackedIntegerUnaryOperation::ReduceMinU32x4 | PackedIntegerUnaryOperation::ReduceMaxU32x4 | PackedIntegerUnaryOperation::LoadLeI16x8 | PackedIntegerUnaryOperation::StoreLeI16x8 | PackedIntegerUnaryOperation::LoadLeU16x8 | PackedIntegerUnaryOperation::StoreLeU16x8 | PackedIntegerUnaryOperation::LoadLeI32x4 | PackedIntegerUnaryOperation::StoreLeI32x4 | PackedIntegerUnaryOperation::StoreLeU32x4 | PackedIntegerUnaryOperation::CastU16x8ToI16x8 | PackedIntegerUnaryOperation::CastI16x8ToU16x8 | PackedIntegerUnaryOperation::CastU32x4ToI32x4 | PackedIntegerUnaryOperation::CastI32x4ToU32x4 | PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::LowHalfU8x32 | PackedIntegerUnaryOperation::HighHalfU8x32 | PackedIntegerUnaryOperation::LowHalfI16x16 | PackedIntegerUnaryOperation::HighHalfI16x16 | PackedIntegerUnaryOperation::LowHalfI32x8 | PackedIntegerUnaryOperation::HighHalfI32x8 | PackedIntegerUnaryOperation::WidenU8x8ToI32x8 | PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { .. } | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32 | PackedIntegerUnaryOperation::ShiftLeftI16x16 { .. } | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32 | PackedIntegerUnaryOperation::AbsI8x32 | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32 | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 | PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { .. } | PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 | PackedIntegerUnaryOperation::LoadLeI32x8 | PackedIntegerUnaryOperation::CastU64x2ToU8x16 | PackedIntegerUnaryOperation::CastU8x16ToU64x2 => unreachable!(),
            };
            let elements = output_values.into_iter().map(|lane_value| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Signed(lane_value),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                4,
                elements,
            );
        }
        let (integer, result_count, lanes): (_, usize, [i16; 16]) = match &operation.kind {
            OperationKind::PackedIntegerBinary {
                operation: PackedIntegerBinaryOperation::WrappingAddU8x16,
                left,
                right,
            } => {
                let check = |ty| {
                    terminal_semantics::packed_integer_array_type(
                        types,
                        ty,
                        PackedIntegerBinaryOperation::WrappingAddU8x16,
                        PackedArrayRole::Result,
                    )
                };
                let integer = check(result.structural_type).ok_or(malformed())?;
                let input = |ty| (ty == result.structural_type).then_some(integer);
                let left: [i16; 16] = self.packed_input_lanes(left, input)?;
                let right: [i16; 16] = self.packed_input_lanes(right, input)?;
                let output_lanes = std::array::from_fn(|lane_index| {
                    i16::from((left[lane_index] as u8).wrapping_add(right[lane_index] as u8))
                });
                (integer, 16usize, output_lanes)
            }
            OperationKind::PackedIntegerBinary {
                operation,
                left,
                right,
            } => {
                let check = |ty| {
                    terminal_semantics::packed_integer_array_type(
                        types,
                        ty,
                        *operation,
                        PackedArrayRole::Result,
                    )
                };
                let integer = check(result.structural_type).ok_or(malformed())?;
                let input = |ty| (ty == result.structural_type).then_some(integer);
                let left: [i16; 8] = self.packed_input_lanes(left, input)?;
                let right: [i16; 8] = self.packed_input_lanes(right, input)?;
                let out8 = packed_binary_lanes(*operation, left, right)?;
                (
                    integer,
                    8usize,
                    std::array::from_fn(
                        |lane_index| if lane_index < 8 { out8[lane_index] } else { 0 },
                    ),
                )
            }
            OperationKind::PackedIntegerUnary { operation, source } => {
                let check = |ty, role| {
                    terminal_semantics::packed_integer_unary_array_type(types, ty, *operation, role)
                };
                let integer =
                    check(result.structural_type, PackedArrayRole::Result).ok_or(malformed())?;
                let input: [i16; 8] =
                    self.packed_input_lanes(source, |ty| check(ty, PackedArrayRole::Input))?;
                let count = match operation {
                    PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating => 4,
                    PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { .. } | PackedIntegerUnaryOperation::WidenU8x8ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating | PackedIntegerUnaryOperation::LoadI16x4ZeroExtend | PackedIntegerUnaryOperation::WidenU8x4ToI16x8 | PackedIntegerUnaryOperation::AbsI16x8 | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenI16x4ToI32x4 | PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating | PackedIntegerUnaryOperation::Deinterleave3U8x16 | PackedIntegerUnaryOperation::Interleave3U8x16 | PackedIntegerUnaryOperation::Deinterleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x8 | PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 | PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 | PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 | PackedIntegerUnaryOperation::MovemaskU8x16 | PackedIntegerUnaryOperation::MovemaskU8x32 | PackedIntegerUnaryOperation::MovemaskU32x4 | PackedIntegerUnaryOperation::MovemaskU64x2 | PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. } | PackedIntegerUnaryOperation::LoadLeU32x4 | PackedIntegerUnaryOperation::ShiftLeftI16x8 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { .. } | PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. } | PackedIntegerUnaryOperation::AbsI8x16 | PackedIntegerUnaryOperation::AbsI32x4 | PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShuffleU32x4 { .. } | PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. } | PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { .. } | PackedIntegerUnaryOperation::WidenU8x16ToI16x16 | PackedIntegerUnaryOperation::WidenI16x8ToI32x8 | PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ReduceAddU8x16 | PackedIntegerUnaryOperation::ReduceMinU8x16 | PackedIntegerUnaryOperation::ReduceMaxU8x16 | PackedIntegerUnaryOperation::ReduceAddI16x8 | PackedIntegerUnaryOperation::ReduceMinI16x8 | PackedIntegerUnaryOperation::ReduceMaxI16x8 | PackedIntegerUnaryOperation::ReduceMinU16x8 | PackedIntegerUnaryOperation::ReduceMaxU16x8 | PackedIntegerUnaryOperation::ReduceAddI32x4 | PackedIntegerUnaryOperation::ReduceMinI32x4 | PackedIntegerUnaryOperation::ReduceMaxI32x4 | PackedIntegerUnaryOperation::ReduceMinU32x4 | PackedIntegerUnaryOperation::ReduceMaxU32x4 | PackedIntegerUnaryOperation::LoadLeI16x8 | PackedIntegerUnaryOperation::StoreLeI16x8 | PackedIntegerUnaryOperation::LoadLeU16x8 | PackedIntegerUnaryOperation::StoreLeU16x8 | PackedIntegerUnaryOperation::LoadLeI32x4 | PackedIntegerUnaryOperation::StoreLeI32x4 | PackedIntegerUnaryOperation::StoreLeU32x4 | PackedIntegerUnaryOperation::CastU16x8ToI16x8 | PackedIntegerUnaryOperation::CastI16x8ToU16x8 | PackedIntegerUnaryOperation::CastU32x4ToI32x4 | PackedIntegerUnaryOperation::CastI32x4ToU32x4 | PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::LowHalfU8x32 | PackedIntegerUnaryOperation::HighHalfU8x32 | PackedIntegerUnaryOperation::LowHalfI16x16 | PackedIntegerUnaryOperation::HighHalfI16x16 | PackedIntegerUnaryOperation::LowHalfI32x8 | PackedIntegerUnaryOperation::HighHalfI32x8 | PackedIntegerUnaryOperation::WidenU8x8ToI32x8 | PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { .. } | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32 | PackedIntegerUnaryOperation::ShiftLeftI16x16 { .. } | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32 | PackedIntegerUnaryOperation::AbsI8x32 | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32 | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 | PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { .. } | PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 | PackedIntegerUnaryOperation::LoadLeI32x8 | PackedIntegerUnaryOperation::CastU64x2ToU8x16 | PackedIntegerUnaryOperation::CastU8x16ToU64x2 => 8,
                };
                let out8 = packed_unary_lanes(*operation, input)?;
                (
                    integer,
                    count,
                    std::array::from_fn(
                        |lane_index| if lane_index < 8 { out8[lane_index] } else { 0 },
                    ),
                )
            }
            OperationKind::CpuSupports { .. }
            | OperationKind::ActivateTaskRegister { .. }
            | OperationKind::PackedIntegerTernary { .. }
            | OperationKind::PackedFloatUnary { .. }
            | OperationKind::PackedFloatBinary { .. }
            | OperationKind::PackedFloatTernary { .. }
            | OperationKind::ReadTaskRegister { .. }
            | OperationKind::ReloadSegmentDescriptors { .. }
            | OperationKind::ReadSegmentSelector { .. }
            | OperationKind::ReadScalarApplication { .. }
            | OperationKind::EstablishNativeCodeLayout { .. }
            | OperationKind::MachineAddress { .. }
            | OperationKind::BorrowAt { .. }
            | OperationKind::UpgradeMutability { .. }
            | OperationKind::StorageAddress { .. }
            | OperationKind::StorageAlignment { .. }
            | OperationKind::FixedArrayLength { .. }
            | OperationKind::GlobalDescriptorTable { .. }
            | OperationKind::FxState { .. }
            | OperationKind::EstablishAccessReference { .. }
            | OperationKind::EstablishReference { .. }
            | OperationKind::ReleaseReference { .. }
            | OperationKind::EstablishScalarArray { .. }
            | OperationKind::EstablishActivationClaim { .. }
            | OperationKind::ReleaseActivationClaim { .. }
            | OperationKind::SplitActivationClaim { .. }
            | OperationKind::MergeActivationClaim { .. }
            | OperationKind::EstablishStructuralArray { .. }
            | OperationKind::EstablishZeroedStructural { .. }
            | OperationKind::EstablishStructuralLocal { .. }
            | OperationKind::EstablishPrimitiveLocal { .. }
            | OperationKind::PrimitiveScalarRead { .. }
            | OperationKind::StructuralByteSequenceFieldLength { .. }
            | OperationKind::StructuralByteSequenceFieldByteStore { .. }
            | OperationKind::WriteOnlyPrimitiveStore { .. }
            | OperationKind::ByteSequenceStore { .. }
            | OperationKind::StructuralByteSequenceFieldStore { .. }
            | OperationKind::StructuralByteViewFieldStore { .. }
            | OperationKind::StructuralByteSequenceFieldRead { .. }
            | OperationKind::StructuralScalarFieldStore { .. }
            | OperationKind::MoveStructuralField { .. }
            | OperationKind::StoreStructuralField { .. }
            | OperationKind::EstablishScalarCase { .. }
            | OperationKind::EstablishStructuralCase { .. }
            | OperationKind::StructuralCaseMembership { .. }
            | OperationKind::MoveStructuralValue { .. }
            | OperationKind::DecomposeStructuralValue { .. }
            | OperationKind::TransformContent { .. }
            | OperationKind::StructuralLeafCopy { .. }
            | OperationKind::StructuralCaseLeafCopy { .. }
            | OperationKind::EstablishByteSequenceConcatenation { .. }
            | OperationKind::EstablishByteSequenceLiteral { .. }
            | OperationKind::ByteSequenceLength { .. }
            | OperationKind::ByteSequenceRead { .. }
            | OperationKind::ByteSequenceWrite { .. }
            | OperationKind::ByteSequenceSubslice { .. }
            | OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. }
            | OperationKind::EstablishElementView { .. }
            | OperationKind::EstablishMutableElementView { .. }
            | OperationKind::ElementViewLength { .. }
            | OperationKind::ElementViewRead { .. }
            | OperationKind::ElementViewSubslice { .. }
            | OperationKind::ElementViewFixedArray { .. }
            | OperationKind::ElementViewWrite { .. }
            | OperationKind::EstablishTrivialAffineLocal { .. }
            | OperationKind::EstablishRecord { .. }
            | OperationKind::SelectMachine { .. }
            | OperationKind::CallMachine { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructural { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
            | OperationKind::BoundaryCall { .. }
            | OperationKind::PortWrite { .. }
            | OperationKind::RegisterAccess { .. }
            | OperationKind::IntegerConstant { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::IeeeFloatConstant { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::ScalarRepresentationView { .. }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | OperationKind::BooleanStructuralField { .. }
            | OperationKind::ScalarStructuralField { .. }
            | OperationKind::BooleanNot { .. }
            | OperationKind::BooleanEqual { .. }
            | OperationKind::IntegerEqual { .. }
            | OperationKind::IntegerLessThan { .. }
            | OperationKind::IntegerLessOrEqual { .. }
            | OperationKind::IntegerBitwiseNot { .. }
            | OperationKind::IntegerBitOp { .. }
            | OperationKind::IntegerWiden { .. }
            | OperationKind::IntegerExactCast { .. }
            | OperationKind::IntegerBitwiseAnd { .. }
            | OperationKind::IntegerBitwiseOr { .. }
            | OperationKind::IntegerBitwiseXor { .. }
            | OperationKind::WrappingIntegerShiftLeft { .. }
            | OperationKind::WrappingIntegerShiftRight { .. }
            | OperationKind::ExactIntegerShiftLeft { .. }
            | OperationKind::ExactIntegerShiftRight { .. }
            | OperationKind::ExactIntegerAdd { .. }
            | OperationKind::ExactIntegerSubtract { .. }
            | OperationKind::ExactIntegerMultiply { .. }
            | OperationKind::ExactIntegerDivide { .. }
            | OperationKind::ExactIntegerRemainder { .. }
            | OperationKind::WrappingIntegerDivide { .. }
            | OperationKind::WrappingIntegerRemainder { .. }
            | OperationKind::SaturatingIntegerDivide { .. }
            | OperationKind::SaturatingIntegerRemainder { .. }
            | OperationKind::WrappingIntegerAdd { .. }
            | OperationKind::SaturatingIntegerAdd { .. }
            | OperationKind::WrappingIntegerSubtract { .. }
            | OperationKind::SaturatingIntegerSubtract { .. }
            | OperationKind::WrappingIntegerMultiply { .. }
            | OperationKind::SaturatingIntegerMultiply { .. }
            | OperationKind::TrappingInteger { .. }
            | OperationKind::AtomicAccess { .. }
            | OperationKind::AtomicFence { .. } => return Err(malformed()),
        };
        let elements = lanes.into_iter().take(result_count).map(|value| {
            let value = match integer.sign() {
                semantic_vocabulary::IntegerSign::Signed => {
                    semantic_vocabulary::IntegerValue::Signed(i128::from(value))
                }
                semantic_vocabulary::IntegerSign::Unsigned => {
                    semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                        u8::try_from(value).map_err(|_| malformed())?,
                    ))
                }
            };
            Ok(TerminalScalarValue::Integer {
                scalar_type: integer,
                value,
            })
        });
        self.publish_packed_scalar_array(
            result.place,
            result.structural_type,
            result_count as u64,
            elements,
        )
    }
}

pub(super) fn packed_binary_lanes(
    operation: semantic_vocabulary::PackedIntegerBinaryOperation,
    left: [i16; 8],
    right: [i16; 8],
) -> Result<[i16; 8], TerminalInterpretError> {
    use semantic_vocabulary::PackedIntegerBinaryOperation::*;
    Ok(match operation {
        WrappingAddI16x8 => {
            std::array::from_fn(|lane_index| left[lane_index].wrapping_add(right[lane_index]))
        }
        WrappingSubI16x8 => {
            std::array::from_fn(|lane_index| left[lane_index].wrapping_sub(right[lane_index]))
        }
        ShuffleI16x8 { lanes } => {
            let inputs = [left, right];
            let mut shuffled = [0; 8];
            for (output_lane, index) in shuffled.iter_mut().zip(lanes.map(usize::from)) {
                *output_lane = inputs.get(index / 8).ok_or(malformed())?[index % 8];
            }
            shuffled
        }
        MinI16x8 => std::array::from_fn(|lane_index| left[lane_index].min(right[lane_index])),
        MaxI16x8 => std::array::from_fn(|lane_index| left[lane_index].max(right[lane_index])),
        CmpEqI16x8 => std::array::from_fn(|lane_index| {
            if left[lane_index] == right[lane_index] {
                -1
            } else {
                0
            }
        }),
        SaturatingAddI16x8 => {
            std::array::from_fn(|lane_index| left[lane_index].saturating_add(right[lane_index]))
        }
        SaturatingSubI16x8 => {
            std::array::from_fn(|lane_index| left[lane_index].saturating_sub(right[lane_index]))
        }
        SaturatingAddU16x8 => std::array::from_fn(|lane_index| {
            (left[lane_index] as u16).saturating_add(right[lane_index] as u16) as i16
        }),
        SaturatingSubU16x8 => std::array::from_fn(|lane_index| {
            (left[lane_index] as u16).saturating_sub(right[lane_index] as u16) as i16
        }),
        MinU16x8 => std::array::from_fn(|lane_index| {
            (left[lane_index] as u16).min(right[lane_index] as u16) as i16
        }),
        MaxU16x8 => std::array::from_fn(|lane_index| {
            (left[lane_index] as u16).max(right[lane_index] as u16) as i16
        }),
        AvgU16x8 => std::array::from_fn(|lane_index| {
            ((u32::from(left[lane_index] as u16) + u32::from(right[lane_index] as u16) + 1) >> 1)
                as u16 as i16
        }),
        MulHighU16x8 => std::array::from_fn(|lane_index| {
            ((u32::from(left[lane_index] as u16) * u32::from(right[lane_index] as u16)) >> 16)
                as u16 as i16
        }),
        CmpGtI16x8 => std::array::from_fn(|lane_index| {
            if left[lane_index] > right[lane_index] {
                -1
            } else {
                0
            }
        }),
        BitAndI16x8 => std::array::from_fn(|lane_index| left[lane_index] & right[lane_index]),
        BitAndNotI16x8 => std::array::from_fn(|lane_index| (!left[lane_index]) & right[lane_index]),
        BitOrI16x8 => std::array::from_fn(|lane_index| left[lane_index] | right[lane_index]),
        BitXorI16x8 => std::array::from_fn(|lane_index| left[lane_index] ^ right[lane_index]),
        AbsDiffI16x8 => std::array::from_fn(|lane_index| {
            (i32::from(left[lane_index]) - i32::from(right[lane_index])).unsigned_abs() as u16
                as i16
        }),
        WrappingMulI16x8 => {
            std::array::from_fn(|lane_index| left[lane_index].wrapping_mul(right[lane_index]))
        }
        MulHighI16x8 => std::array::from_fn(|lane_index| {
            ((i32::from(left[lane_index]) * i32::from(right[lane_index])) >> 16) as i16
        }),
        MulHighRoundScaleI16x8 => std::array::from_fn(|lane_index| {
            let scaled =
                (((i32::from(left[lane_index]) * i32::from(right[lane_index])) >> 14) + 1) >> 1;
            scaled.clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16
        }),
        WrappingAddU8x16
        | WrappingAddU32x4
        | UdotU8x16ToU32x4
        | BitXorU64x2
        | ClmulStepU64x2
        | ShuffleBytesU8x16
        | AlignRightBytesU8x16 { .. }
        | BitOrU8x16
        | CmpEqU8x16
        | CmpGtI8x16
        | BitAndU8x16
        | BitAndNotU8x16
        | BitAndU16x8
        | BitAndNotU16x8
        | BitOrU16x8
        | BitXorU16x8
        | BitAndI8x16
        | BitAndNotI8x16
        | BitOrI8x16
        | BitXorI8x16
        | BitAndI32x4
        | BitAndNotI32x4
        | BitOrI32x4
        | BitXorI32x4
        | BitAndU32x4
        | BitAndNotU32x4
        | BitXorU32x4
        | BitOrU32x4
        | UnpackLowDoublewordsU32x4
        | UnpackHighDoublewordsU32x4
        | UnpackLowQuadwordsU32x4
        | UnpackHighQuadwordsU32x4
        | UnpackLowDoublewordsI32x4
        | UnpackHighDoublewordsI32x4
        | UnpackLowQuadwordsI32x4
        | UnpackHighQuadwordsI32x4
        | UnpackLowBytesU8x16
        | UnpackHighBytesU8x16
        | UnpackLowWordsU8x16
        | UnpackHighWordsU8x16
        | UnpackLowDoublewordsU8x16
        | UnpackHighDoublewordsU8x16
        | UnpackLowQuadwordsU8x16
        | UnpackHighQuadwordsU8x16
        | WrappingSubU8x16
        | MinU8x16
        | MaxU8x16
        | CmpEqU32x4
        | CmpGtI32x4
        | WrappingAddI32x4
        | WrappingMulI32x4
        | WrappingSubI32x4
        | WrappingSubU32x4
        | WrappingAddU64x2
        | WrappingSubU64x2
        | SaturatingAddU8x16
        | SaturatingSubU8x16
        | SaturatingAddI8x16
        | SaturatingSubI8x16
        | MinI8x16
        | MaxI8x16
        | MinI32x4
        | MaxI32x4
        | MinU32x4
        | MaxU32x4
        | AvgU8x16
        | AvgU8x8
        | WidenAddU8x8ToI16x8
        | WidenAddLowU8x16ToI16x8
        | WidenAddHighU8x16ToI16x8
        | WidenMulU8x8ToU16x8
        | WrappingAddI16x16
        | WrappingSubI16x16
        | MulAddWordsI16x16ToI32x8
        | WrappingAddI32x8
        | WrappingSubI32x8
        | WrappingMulI32x8
        | PackI32x8PairToI16x16Saturating
        | NarrowPairI16x16ToU8x32Saturating
        | WrappingAddU8x32
        | WrappingSubU8x32
        | SaturatingAddU8x32
        | SaturatingAddI8x32
        | WrappingAddU16x16
        | WrappingSubU16x16
        | WrappingMulU16x16
        | SaturatingAddU16x16
        | SaturatingSubU16x16
        | MinU16x16
        | MaxU16x16
        | CmpEqU16x16
        | BitAndU16x16
        | BitOrU16x16
        | BitXorU16x16
        | WrappingAddI64x4
        | WrappingSubI64x4
        | CmpEqI64x4
        | CmpGtI64x4
        | BitAndI64x4
        | BitOrI64x4
        | BitXorI64x4
        | WrappingAddU16x32
        | WrappingSubU16x32
        | WrappingMulU16x32
        | SaturatingAddU16x32
        | SaturatingSubU16x32
        | MinU16x32
        | MaxU16x32
        | BitAndU16x32
        | BitOrU16x32
        | BitXorU16x32
        | WrappingAddI64x8
        | WrappingSubI64x8
        | BitAndI64x8
        | BitOrI64x8
        | BitXorI64x8
        | WrappingAddI8x64
        | WrappingSubI8x64
        | SaturatingAddI8x64
        | SaturatingSubI8x64
        | MinI8x64
        | MaxI8x64
        | BitAndI8x64
        | BitOrI8x64
        | BitXorI8x64
        | SaturatingSubI8x32
        | MinI8x32
        | MaxI8x32
        | CmpGtI8x32
        | BitAndNotU8x32
        | SaturatingSubU8x32
        | BitXorU8x32
        | BitAndU8x32
        | BitOrU8x32
        | MinU8x32
        | ShuffleBytesU8x32
        | MaxU8x32
        | EqualU8x32
        | UnpackLowWordsInLanesI16x16
        | UnpackHighWordsInLanesI16x16
        | PackI32x8PairInLanesToI16x16Saturating
        | UnpackLowDoublewordsInLanesI16x16
        | UnpackHighDoublewordsInLanesI16x16
        | UnpackLowQuadwordsInLanesI16x16
        | UnpackHighQuadwordsInLanesI16x16
        | NarrowPairInLanesI16x16ToU8x32Saturating
        | MulAddWordsToI32x4
        | CmpEqU64x2
        | CmpGtI64x2
        | PackI32x4PairToI16x8Saturating
        | ConcatU8x8
        | NarrowPairI16x8ToU8x16Saturating
        | CmpGeU16x8
        | CmpGtU16x8
        | SubHalvingU16x8
        | ShiftLanesI16x8
        | ShiftLanesU16x8
        | BroadcastPairI16x4ToI16x16
        | ConcatPairU8x16ToU8x32
        | ConcatPairI16x8ToI16x16
        | ConcatPairI32x4ToI32x8
        | WrappingMulI16x16
        | MulHighRoundScaleI16x16
        | UnpackLowDwordsInLanesI32x8
        | UnpackHighDwordsInLanesI32x8
        | UnpackLowBytesInLanesU8x32
        | UnpackHighBytesInLanesU8x32
        | UnpackLowWordsInLanesU8x32
        | UnpackHighWordsInLanesU8x32
        | MinI32x8
        | MaxI32x8
        | BitAndI32x8
        | BitOrI32x8
        | PermuteVarI32x8
        | MinI16x16
        | MaxI16x16
        | BitOrI16x16
        | CmpGtI16x16
        | BitAndI16x16
        | BitAndNotI16x16
        | AbsDiffI16x16
        | MulHighI16x16
        | MulAddBytesU8x16I8x16SaturatingToI16x8
        | MulAddBytesU8x32I8x32SaturatingToI16x16
        | AlignRightBytesU8x32 { .. }
        | Permute2x128I16x16 { .. } => {
            return Err(malformed());
        }
    })
}

fn clmul64(left: u64, right: u64) -> u128 {
    let mut product = 0u128;
    let left_wide = u128::from(left);
    for bit_index in 0..64 {
        if ((right >> bit_index) & 1) != 0 {
            product ^= left_wide << bit_index;
        }
    }
    product
}

pub(super) fn packed_unary_lanes(
    operation: semantic_vocabulary::PackedIntegerUnaryOperation,
    input: [i16; 8],
) -> Result<[i16; 8], TerminalInterpretError> {
    use semantic_vocabulary::PackedIntegerUnaryOperation::*;
    Ok(match operation {
        ShiftRightArithmeticI16x8 {
            count: count @ 0..=15,
        } => input.map(|lane| lane >> count),
        ShiftLeftI16x8 {
            count: count @ 0..=15,
        } => input.map(|lane| ((lane as u16) << count) as i16),
        ShiftRightLogicalI16x8 {
            count: count @ 0..=15,
        } => input.map(|lane| ((lane as u16) >> count) as i16),
        ShiftRightArithmeticI16x8 { .. }
        | ShiftLeftI16x8 { .. }
        | ShiftRightLogicalI16x8 { .. } => return Err(malformed()),
        WidenU8x8ToI16x8 => input,
        NarrowI16x8ToU8x8Saturating => input.map(|lane| lane.clamp(0, 255)),
        LoadI16x4ZeroExtend | WidenU8x4ToI16x8 => {
            [input[0], input[1], input[2], input[3], 0, 0, 0, 0]
        }
        WidenDupU8x4ToI16x8 => [
            input[0], input[0], input[1], input[1], input[2], input[2], input[3], input[3],
        ],
        NarrowI16x8ToU8x4Saturating => [
            input[0].clamp(0, 255),
            input[1].clamp(0, 255),
            input[2].clamp(0, 255),
            input[3].clamp(0, 255),
            0,
            0,
            0,
            0,
        ],
        AbsI16x8 => input.map(|lane| lane.wrapping_abs()),
        ShiftRightArithmeticI32x4 { .. }
        | RoundingShiftRightArithmeticI32x4 { .. }
        | WidenI16x4ToI32x4
        | WidenLowI16x8ToI32x4
        | WidenHighI16x8ToI32x4
        | NarrowI32x4ToI16x4Saturating
        | Deinterleave3U8x16
        | Interleave3U8x16
        | Deinterleave4U8x16
        | Interleave4U8x16
        | Interleave4U8x8
        | MovemaskU8x16
        | MovemaskU32x4
        | MovemaskU64x2
        | ShiftRightArithmeticI16x16 { .. }
        | ShiftRightArithmeticI32x8 { .. }
        | WidenU8x16ToI16x16
        | WidenI16x8ToI32x8
        | WidenU8x8ToI32x8
        | ShiftLeftU32x4 { .. }
        | ShiftRightLogicalU32x4 { .. }
        | ShiftLeftI32x4 { .. }
        | ShiftRightLogicalI32x4 { .. }
        | RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. }
        | ShiftLeftU64x2 { .. }
        | ShiftRightLogicalU64x2 { .. }
        | AbsI8x16
        | AbsI32x4
        | ShiftLeftBytesU8x16 { .. }
        | ShiftRightBytesU8x16 { .. }
        | ShuffleU32x4 { .. }
        | LoadLeU32x4
        | RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. }
        | ReduceAddU8x16
        | ReduceMinU8x16
        | ReduceMaxU8x16
        | ReduceAddI16x8
        | ReduceMinI16x8
        | ReduceMaxI16x8
        | ReduceMinU16x8
        | ReduceMaxU16x8
        | ReduceAddI32x4
        | ReduceMinI32x4
        | ReduceMaxI32x4
        | ReduceMinU32x4
        | ReduceMaxU32x4
        | LoadLeI16x8
        | StoreLeI16x8
        | LoadLeU16x8
        | StoreLeU16x8
        | LoadLeI32x4
        | StoreLeI32x4
        | StoreLeU32x4
        | CastU16x8ToI16x8
        | CastI16x8ToU16x8
        | CastU32x4ToI32x4
        | CastI32x4ToU32x4
        | CastU64x2ToU8x16
        | CastU8x16ToU64x2
        | WidenLowInLanesU8x32ToI16x16
        | WidenHighInLanesU8x32ToI16x16
        | LowHalfU8x32
        | HighHalfU8x32
        | LowHalfI16x16
        | HighHalfI16x16
        | LowHalfI32x8
        | HighHalfI32x8
        | ShiftRightLogicalI32x8 { .. }
        | LoadLeI32x8
        | BitcastI32x8ToU8x32
        | ShiftLeftI16x16 { .. }
        | BitcastI16x16ToU8x32
        | AbsI8x32
        | BitcastI8x32ToU8x32
        | BitcastU8x32ToI8x32
        | ShiftRightLogicalI16x16 { .. }
        | BitcastU8x32ToI16x16
        | MovemaskU8x32 => return Err(malformed()),
    })
}
