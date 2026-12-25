// Exhaustive packed integer binary SIMD dispatch across 128-, 256-, and 512-bit lanes.

use super::packed_lanes::{
    abs_diff_i16, avg_u8, avg_u16, clamp_i16_to_u8, clamp_i32_to_i16, clmul64, mul_high_i16,
    mul_high_round_scale_i16, mul_high_u16, shift_lanes_i16, shift_lanes_u16, shuffle_i16x8,
    unpack_interleave_lanes,
};
use super::*;
use semantic_vocabulary::{IntegerSign, IntegerType, PackedIntegerBinaryOperation};
use terminal_psi::StructuralOperationResult;
use terminal_semantics::PackedArrayRole;

struct BinaryContext<'exec, 'frame, 'op> {
    execution: &'exec mut TerminalExecution<'frame>,
    result: &'op StructuralOperationResult,
    result_int: IntegerType,
    binary_operation: PackedIntegerBinaryOperation,
    left: &'op StructuralArgument,
    right: &'op StructuralArgument,
}

impl BinaryContext<'_, '_, '_> {
    fn input_u64<const LANE_COUNT: usize>(
        &self,
        operand: &StructuralArgument,
        role: PackedArrayRole,
    ) -> Result<[u64; LANE_COUNT], TerminalInterpretError> {
        self.execution
            .packed_input_u64_lanes(operand, |structural_type| {
                self.execution
                    .binary_int_type(self.binary_operation, structural_type, role)
            })
    }

    fn input_i64<const LANE_COUNT: usize>(
        &self,
        operand: &StructuralArgument,
        role: PackedArrayRole,
    ) -> Result<[i64; LANE_COUNT], TerminalInterpretError> {
        self.execution
            .packed_input_i64_lanes(operand, |structural_type| {
                self.execution
                    .binary_int_type(self.binary_operation, structural_type, role)
            })
    }

    fn u64_lanes<const LANE_COUNT: usize>(
        &mut self,
        combine: impl Fn(u64, u64) -> u64,
    ) -> Result<(), TerminalInterpretError> {
        let left_lanes: [u64; LANE_COUNT] = self.input_u64(self.left, PackedArrayRole::Input)?;
        let right_lanes: [u64; LANE_COUNT] =
            self.input_u64(self.right, PackedArrayRole::RightInput)?;
        let output: [u64; LANE_COUNT] =
            std::array::from_fn(|index| combine(left_lanes[index], right_lanes[index]));
        self.execution.publish_unsigned_lanes(
            self.result,
            self.result_int,
            LANE_COUNT as u64,
            output,
        )
    }

    fn i64_lanes<const LANE_COUNT: usize>(
        &mut self,
        combine: impl Fn(i64, i64) -> i64,
    ) -> Result<(), TerminalInterpretError> {
        let left_lanes: [i64; LANE_COUNT] = self.input_i64(self.left, PackedArrayRole::Input)?;
        let right_lanes: [i64; LANE_COUNT] =
            self.input_i64(self.right, PackedArrayRole::RightInput)?;
        let output: [i64; LANE_COUNT] =
            std::array::from_fn(|index| combine(left_lanes[index], right_lanes[index]));
        self.execution
            .publish_signed_lanes(self.result, self.result_int, LANE_COUNT as u64, output)
    }

    fn i64_to_u64<const LANE_COUNT: usize>(
        &mut self,
        combine: impl Fn(i64, i64) -> u64,
    ) -> Result<(), TerminalInterpretError> {
        let left_lanes: [i64; LANE_COUNT] = self.input_i64(self.left, PackedArrayRole::Input)?;
        let right_lanes: [i64; LANE_COUNT] =
            self.input_i64(self.right, PackedArrayRole::RightInput)?;
        let output: [u64; LANE_COUNT] =
            std::array::from_fn(|index| combine(left_lanes[index], right_lanes[index]));
        self.execution.publish_unsigned_lanes(
            self.result,
            self.result_int,
            LANE_COUNT as u64,
            output,
        )
    }

    fn same_i64<const LANE_COUNT: usize>(
        &mut self,
        combine: impl Fn(i64, i64) -> i64,
    ) -> Result<(), TerminalInterpretError> {
        let same_type = |structural_type| {
            (structural_type == self.result.structural_type).then_some(self.result_int)
        };
        let left_lanes: [i64; LANE_COUNT] = self
            .execution
            .packed_input_i64_lanes(self.left, same_type)?;
        let right_lanes: [i64; LANE_COUNT] = self
            .execution
            .packed_input_i64_lanes(self.right, same_type)?;
        let output: [i64; LANE_COUNT] =
            std::array::from_fn(|index| combine(left_lanes[index], right_lanes[index]));
        self.execution
            .publish_signed_lanes(self.result, self.result_int, LANE_COUNT as u64, output)
    }

    fn same_i16<const LANE_COUNT: usize>(
        &mut self,
        combine: impl Fn(
            [i16; LANE_COUNT],
            [i16; LANE_COUNT],
        ) -> Result<[i16; LANE_COUNT], TerminalInterpretError>,
    ) -> Result<(), TerminalInterpretError> {
        let same_type = |structural_type| {
            (structural_type == self.result.structural_type).then_some(self.result_int)
        };
        let left_lanes: [i16; LANE_COUNT] =
            self.execution.packed_input_lanes(self.left, same_type)?;
        let right_lanes: [i16; LANE_COUNT] =
            self.execution.packed_input_lanes(self.right, same_type)?;
        let output = combine(left_lanes, right_lanes)?;
        match self.result_int.sign() {
            IntegerSign::Signed => self.execution.publish_signed_lanes(
                self.result,
                self.result_int,
                LANE_COUNT as u64,
                output.into_iter().map(i64::from),
            ),
            IntegerSign::Unsigned => {
                let mut unsigned_lanes = [0_u64; LANE_COUNT];
                for (destination, lane_value) in unsigned_lanes.iter_mut().zip(output) {
                    *destination = u64::from(u8::try_from(lane_value).map_err(|_| malformed())?);
                }
                self.execution.publish_unsigned_lanes(
                    self.result,
                    self.result_int,
                    LANE_COUNT as u64,
                    unsigned_lanes,
                )
            }
        }
    }

    fn u8<const LANE_COUNT: usize>(
        &mut self,
        combine: impl Fn(u8, u8) -> u8,
    ) -> Result<(), TerminalInterpretError> {
        self.u64_lanes::<LANE_COUNT>(|left, right| u64::from(combine(left as u8, right as u8)))
    }

    fn i8_u8<const LANE_COUNT: usize>(
        &mut self,
        combine: impl Fn(i8, i8) -> i8,
    ) -> Result<(), TerminalInterpretError> {
        self.u64_lanes::<LANE_COUNT>(|left, right| {
            u64::from(combine(left as u8 as i8, right as u8 as i8) as u8)
        })
    }

    fn i8<const LANE_COUNT: usize>(
        &mut self,
        combine: impl Fn(i8, i8) -> i8,
    ) -> Result<(), TerminalInterpretError> {
        self.i64_lanes::<LANE_COUNT>(|left, right| i64::from(combine(left as i8, right as i8)))
    }

    fn u16<const LANE_COUNT: usize>(
        &mut self,
        combine: impl Fn(u16, u16) -> u16,
    ) -> Result<(), TerminalInterpretError> {
        self.u64_lanes::<LANE_COUNT>(|left, right| u64::from(combine(left as u16, right as u16)))
    }

    fn i16<const LANE_COUNT: usize>(
        &mut self,
        combine: impl Fn(i16, i16) -> i16,
    ) -> Result<(), TerminalInterpretError> {
        self.i64_lanes::<LANE_COUNT>(|left, right| i64::from(combine(left as i16, right as i16)))
    }

    fn u32<const LANE_COUNT: usize>(
        &mut self,
        combine: impl Fn(u32, u32) -> u32,
    ) -> Result<(), TerminalInterpretError> {
        self.u64_lanes::<LANE_COUNT>(|left, right| u64::from(combine(left as u32, right as u32)))
    }

    fn same_i32x4(
        &mut self,
        combine: impl Fn(i32, i32) -> i32,
    ) -> Result<(), TerminalInterpretError> {
        self.same_i64::<4>(|left, right| i64::from(combine(left as i32, right as i32)))
    }

    fn i32<const LANE_COUNT: usize>(
        &mut self,
        combine: impl Fn(i32, i32) -> i32,
    ) -> Result<(), TerminalInterpretError> {
        self.i64_lanes::<LANE_COUNT>(|left, right| i64::from(combine(left as i32, right as i32)))
    }

    fn unpack_u64<const LANE_COUNT: usize>(
        &mut self,
        half_len: usize,
        group_len: usize,
        high_half: bool,
        mask: u64,
    ) -> Result<(), TerminalInterpretError> {
        let left_lanes: [u64; LANE_COUNT] = self.input_u64(self.left, PackedArrayRole::Input)?;
        let right_lanes: [u64; LANE_COUNT] = self.input_u64(self.right, PackedArrayRole::Input)?;
        let output =
            unpack_interleave_lanes(&left_lanes, &right_lanes, half_len, group_len, high_half);
        self.execution.publish_unsigned_lanes(
            self.result,
            self.result_int,
            LANE_COUNT as u64,
            output.into_iter().map(|lane| lane & mask),
        )
    }

    fn unpack_i64<const LANE_COUNT: usize>(
        &mut self,
        half_len: usize,
        group_len: usize,
        high_half: bool,
        narrow: impl Fn(i64) -> i64,
    ) -> Result<(), TerminalInterpretError> {
        let left_lanes: [i64; LANE_COUNT] = self.input_i64(self.left, PackedArrayRole::Input)?;
        let right_lanes: [i64; LANE_COUNT] = self.input_i64(self.right, PackedArrayRole::Input)?;
        let output =
            unpack_interleave_lanes(&left_lanes, &right_lanes, half_len, group_len, high_half);
        self.execution.publish_signed_lanes(
            self.result,
            self.result_int,
            LANE_COUNT as u64,
            output.into_iter().map(narrow),
        )
    }

    fn unpack_same_i32x4(
        &mut self,
        group_len: usize,
        high_half: bool,
    ) -> Result<(), TerminalInterpretError> {
        let same_type = |structural_type| {
            (structural_type == self.result.structural_type).then_some(self.result_int)
        };
        let left_lanes: [i64; 4] = self
            .execution
            .packed_input_i64_lanes(self.left, same_type)?;
        let right_lanes: [i64; 4] = self
            .execution
            .packed_input_i64_lanes(self.right, same_type)?;
        let output = unpack_interleave_lanes(&left_lanes, &right_lanes, 4, group_len, high_half);
        self.execution.publish_signed_lanes(
            self.result,
            self.result_int,
            4,
            output.into_iter().map(|raw| i64::from(raw as i32)),
        )
    }

    fn widen_add_u8<const INPUT_COUNT: usize>(
        &mut self,
        offset: usize,
    ) -> Result<(), TerminalInterpretError> {
        let left_lanes: [u64; INPUT_COUNT] = self.input_u64(self.left, PackedArrayRole::Input)?;
        let right_lanes: [u64; INPUT_COUNT] = self.input_u64(self.right, PackedArrayRole::Input)?;
        let output: [i64; 8] = std::array::from_fn(|index| {
            i64::from(
                ((left_lanes[index + offset] & 0xff) as i16)
                    + ((right_lanes[index + offset] & 0xff) as i16),
            )
        });
        self.execution
            .publish_signed_lanes(self.result, self.result_int, 8, output)
    }

    fn mul_add_words<const INPUT_COUNT: usize, const OUTPUT_COUNT: usize>(
        &mut self,
    ) -> Result<(), TerminalInterpretError> {
        let left_lanes: [i64; INPUT_COUNT] = self.input_i64(self.left, PackedArrayRole::Input)?;
        let right_lanes: [i64; INPUT_COUNT] = self.input_i64(self.right, PackedArrayRole::Input)?;
        let output: [i64; OUTPUT_COUNT] = std::array::from_fn(|pair_index| {
            let even_product = i32::from(left_lanes[2 * pair_index] as i16)
                .wrapping_mul(i32::from(right_lanes[2 * pair_index] as i16));
            let odd_product = i32::from(left_lanes[2 * pair_index + 1] as i16)
                .wrapping_mul(i32::from(right_lanes[2 * pair_index + 1] as i16));
            i64::from(even_product.wrapping_add(odd_product))
        });
        self.execution.publish_signed_lanes(
            self.result,
            self.result_int,
            OUTPUT_COUNT as u64,
            output,
        )
    }

    fn mul_add_bytes<const INPUT_COUNT: usize, const OUTPUT_COUNT: usize>(
        &mut self,
    ) -> Result<(), TerminalInterpretError> {
        let left_lanes: [u64; INPUT_COUNT] = self.input_u64(self.left, PackedArrayRole::Input)?;
        let right_lanes: [i64; INPUT_COUNT] =
            self.input_i64(self.right, PackedArrayRole::RightInput)?;
        let output: [i64; OUTPUT_COUNT] = std::array::from_fn(|pair_index| {
            let sum = i32::from(left_lanes[2 * pair_index] as u8)
                * i32::from(right_lanes[2 * pair_index] as i8)
                + i32::from(left_lanes[2 * pair_index + 1] as u8)
                    * i32::from(right_lanes[2 * pair_index + 1] as i8);
            i64::from(clamp_i32_to_i16(sum))
        });
        self.execution.publish_signed_lanes(
            self.result,
            self.result_int,
            OUTPUT_COUNT as u64,
            output,
        )
    }

    fn pack_i32_pair<const INPUT_COUNT: usize>(
        &mut self,
        in_lanes: bool,
    ) -> Result<(), TerminalInterpretError> {
        let left_lanes: [i64; INPUT_COUNT] = self.input_i64(self.left, PackedArrayRole::Input)?;
        let right_lanes: [i64; INPUT_COUNT] = self.input_i64(self.right, PackedArrayRole::Input)?;
        let half = INPUT_COUNT / 2;
        let count = (INPUT_COUNT * 2) as u64;
        if in_lanes {
            self.execution.publish_signed_lanes(
                self.result,
                self.result_int,
                count,
                left_lanes[..half]
                    .iter()
                    .chain(&right_lanes[..half])
                    .chain(&left_lanes[half..])
                    .chain(&right_lanes[half..])
                    .map(|&raw| i64::from(clamp_i32_to_i16(raw as i32))),
            )
        } else {
            self.execution.publish_signed_lanes(
                self.result,
                self.result_int,
                count,
                left_lanes
                    .iter()
                    .chain(&right_lanes)
                    .map(|&raw| i64::from(clamp_i32_to_i16(raw as i32))),
            )
        }
    }

    fn narrow_i16_pair<const INPUT_COUNT: usize>(
        &mut self,
        in_lanes: bool,
    ) -> Result<(), TerminalInterpretError> {
        let left_lanes: [i64; INPUT_COUNT] = self.input_i64(self.left, PackedArrayRole::Input)?;
        let right_lanes: [i64; INPUT_COUNT] = self.input_i64(self.right, PackedArrayRole::Input)?;
        let half = INPUT_COUNT / 2;
        let count = (INPUT_COUNT * 2) as u64;
        if in_lanes {
            self.execution.publish_unsigned_lanes(
                self.result,
                self.result_int,
                count,
                left_lanes[..half]
                    .iter()
                    .chain(&right_lanes[..half])
                    .chain(&left_lanes[half..])
                    .chain(&right_lanes[half..])
                    .map(|&raw| u64::from(clamp_i16_to_u8(raw as i16))),
            )
        } else {
            self.execution.publish_unsigned_lanes(
                self.result,
                self.result_int,
                count,
                left_lanes
                    .iter()
                    .chain(&right_lanes)
                    .map(|&raw| u64::from(clamp_i16_to_u8(raw as i16))),
            )
        }
    }

    fn concat_u64<const INPUT_COUNT: usize>(
        &mut self,
        narrow: impl Fn(u64) -> u64,
    ) -> Result<(), TerminalInterpretError> {
        let left_lanes: [u64; INPUT_COUNT] = self.input_u64(self.left, PackedArrayRole::Input)?;
        let right_lanes: [u64; INPUT_COUNT] =
            self.input_u64(self.right, PackedArrayRole::RightInput)?;
        self.execution.publish_unsigned_lanes(
            self.result,
            self.result_int,
            (INPUT_COUNT * 2) as u64,
            left_lanes
                .iter()
                .chain(&right_lanes)
                .map(|&raw| narrow(raw)),
        )
    }

    fn concat_i64<const INPUT_COUNT: usize>(
        &mut self,
        narrow: impl Fn(i64) -> i64,
    ) -> Result<(), TerminalInterpretError> {
        let left_lanes: [i64; INPUT_COUNT] = self.input_i64(self.left, PackedArrayRole::Input)?;
        let right_lanes: [i64; INPUT_COUNT] =
            self.input_i64(self.right, PackedArrayRole::RightInput)?;
        self.execution.publish_signed_lanes(
            self.result,
            self.result_int,
            (INPUT_COUNT * 2) as u64,
            left_lanes
                .iter()
                .chain(&right_lanes)
                .map(|&raw| narrow(raw)),
        )
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn execute_packed_integer_binary(
        &mut self,
        operation: &terminal_psi::Operation,
        binary_operation: PackedIntegerBinaryOperation,
        left: &StructuralArgument,
        right: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        use PackedIntegerBinaryOperation::*;
        let result = self.validate_packed_result(operation)?;
        let result_int = self
            .binary_int_type(
                binary_operation,
                result.structural_type,
                PackedArrayRole::Result,
            )
            .ok_or(malformed())?;
        let mut run = BinaryContext {
            execution: self,
            result,
            result_int,
            binary_operation,
            left,
            right,
        };
        match binary_operation {
            WrappingAddU8x16 => run.same_i16::<16>(|first, second| {
                Ok(std::array::from_fn(|index| {
                    i16::from((first[index] as u8).wrapping_add(second[index] as u8))
                }))
            }),
            WrappingSubU8x16 => run.u8::<16>(u8::wrapping_sub),
            SaturatingAddU8x16 => run.u8::<16>(u8::saturating_add),
            SaturatingSubU8x16 => run.u8::<16>(u8::saturating_sub),
            SaturatingAddI8x16 => run.i8_u8::<16>(i8::saturating_add),
            SaturatingSubI8x16 => run.i8_u8::<16>(i8::saturating_sub),
            MinU8x16 => run.u8::<16>(u8::min),
            MaxU8x16 => run.u8::<16>(u8::max),
            MinI8x16 => run.i8_u8::<16>(i8::min),
            MaxI8x16 => run.i8_u8::<16>(i8::max),
            AvgU8x16 => run.u8::<16>(avg_u8),
            CmpEqU8x16 => run.u8::<16>(|first, second| if first == second { 0xff } else { 0 }),
            CmpGtI8x16 => run.i8_u8::<16>(|first, second| if first > second { -1 } else { 0 }),
            BitAndU8x16 => run.u8::<16>(|first, second| first & second),
            BitAndNotU8x16 => run.u8::<16>(|first, second| (!first) & second),
            BitOrU8x16 => run.u8::<16>(|first, second| first | second),
            BitXorU64x2 => run.u8::<16>(|first, second| first ^ second),
            BitAndI8x16 => run.same_i64::<16>(|left_lane, right_lane| {
                i64::from((left_lane as i8) & (right_lane as i8))
            }),
            BitAndNotI8x16 => run.same_i64::<16>(|left_lane, right_lane| {
                i64::from((!(left_lane as i8)) & (right_lane as i8))
            }),
            BitOrI8x16 => run.same_i64::<16>(|left_lane, right_lane| {
                i64::from((left_lane as i8) | (right_lane as i8))
            }),
            BitXorI8x16 => run.same_i64::<16>(|left_lane, right_lane| {
                i64::from((left_lane as i8) ^ (right_lane as i8))
            }),
            ShuffleBytesU8x16 => {
                let left_lanes: [u64; 16] = run.input_u64(left, PackedArrayRole::Input)?;
                let right_lanes: [u64; 16] = run.input_u64(right, PackedArrayRole::Input)?;
                let output: [u64; 16] = std::array::from_fn(|index| {
                    let source_index = (right_lanes[index] & 0xff) as usize;
                    if source_index < 16 {
                        left_lanes[source_index] & 0xff
                    } else {
                        0
                    }
                });
                run.execution
                    .publish_unsigned_lanes(result, result_int, 16, output)
            }
            AlignRightBytesU8x16 {
                count: shift @ 0..=15,
            } => {
                let left_lanes: [u64; 16] = run.input_u64(left, PackedArrayRole::Input)?;
                let right_lanes: [u64; 16] = run.input_u64(right, PackedArrayRole::Input)?;
                let shift = usize::from(shift);
                let output: [u64; 16] = std::array::from_fn(|index| {
                    let source_index = index + shift;
                    (if source_index < 16 {
                        right_lanes[source_index]
                    } else {
                        left_lanes[source_index - 16]
                    }) & 0xff
                });
                run.execution
                    .publish_unsigned_lanes(result, result_int, 16, output)
            }
            AlignRightBytesU8x16 {
                count: 16..=u8::MAX,
            } => Err(malformed()),
            ClmulStepU64x2 => {
                let left_lanes: [u64; 16] = run.input_u64(left, PackedArrayRole::Input)?;
                let right_lanes: [u64; 16] = run.input_u64(right, PackedArrayRole::Input)?;
                let word = |lanes: &[u64; 16], base: usize| {
                    u64::from_le_bytes(std::array::from_fn(|offset| lanes[base + offset] as u8))
                };
                let product = clmul64(word(&left_lanes, 0), word(&right_lanes, 0))
                    ^ clmul64(word(&left_lanes, 8), word(&right_lanes, 8));
                run.execution.publish_unsigned_lanes(
                    result,
                    result_int,
                    16,
                    product.to_le_bytes().into_iter().map(u64::from),
                )
            }
            AvgU8x8 => run.u8::<8>(avg_u8),
            WrappingAddI16x8
            | WrappingSubI16x8
            | ShuffleI16x8 { .. }
            | MinI16x8
            | MaxI16x8
            | CmpEqI16x8
            | CmpGtI16x8
            | SaturatingAddI16x8
            | SaturatingSubI16x8
            | SaturatingAddU16x8
            | SaturatingSubU16x8
            | MinU16x8
            | MaxU16x8
            | AvgU16x8
            | MulHighU16x8
            | BitAndI16x8
            | BitAndNotI16x8
            | BitOrI16x8
            | BitXorI16x8
            | AbsDiffI16x8
            | WrappingMulI16x8
            | MulHighI16x8
            | MulHighRoundScaleI16x8 => run.same_i16::<8>(|first, second| {
                compute_i16x8_lanes(binary_operation, first, second)
            }),
            BitAndU16x8 => run.u16::<8>(|first, second| first & second),
            BitAndNotU16x8 => run.u16::<8>(|first, second| (!first) & second),
            BitOrU16x8 => run.u16::<8>(|first, second| first | second),
            BitXorU16x8 => run.u16::<8>(|first, second| first ^ second),
            CmpGeU16x8 => run.u16::<8>(|first, second| if first >= second { u16::MAX } else { 0 }),
            CmpGtU16x8 => run.u16::<8>(|first, second| if first > second { u16::MAX } else { 0 }),
            SubHalvingU16x8 => {
                run.u16::<8>(|first, second| ((i32::from(first) - i32::from(second)) >> 1) as u16)
            }
            ShiftLanesI16x8 => run.i16::<8>(shift_lanes_i16),
            ShiftLanesU16x8 => {
                let left_lanes: [u64; 8] = run.input_u64(left, PackedArrayRole::Input)?;
                let right_lanes: [i64; 8] = run.input_i64(right, PackedArrayRole::RightInput)?;
                let output: [u64; 8] = std::array::from_fn(|index| {
                    u64::from(shift_lanes_u16(
                        left_lanes[index] as u16,
                        right_lanes[index] as i16,
                    ))
                });
                run.execution
                    .publish_unsigned_lanes(result, result_int, 8, output)
            }
            WrappingAddU32x4 => run.u32::<4>(u32::wrapping_add),
            WrappingSubU32x4 => run.u32::<4>(u32::wrapping_sub),
            MinU32x4 => run.u32::<4>(u32::min),
            MaxU32x4 => run.u32::<4>(u32::max),
            CmpEqU32x4 => run.u32::<4>(|first, second| if first == second { u32::MAX } else { 0 }),
            BitAndU32x4 => run.u32::<4>(|first, second| first & second),
            BitAndNotU32x4 => run.u32::<4>(|first, second| (!first) & second),
            BitOrU32x4 => run.u32::<4>(|first, second| first | second),
            BitXorU32x4 => run.u32::<4>(|first, second| first ^ second),
            WrappingAddI32x4 => run.same_i32x4(i32::wrapping_add),
            WrappingSubI32x4 => run.same_i32x4(i32::wrapping_sub),
            WrappingMulI32x4 => run.same_i32x4(i32::wrapping_mul),
            CmpGtI32x4 => run.same_i32x4(|first, second| if first > second { -1 } else { 0 }),
            MinI32x4 => run.same_i32x4(i32::min),
            MaxI32x4 => run.same_i32x4(i32::max),
            BitAndI32x4 => run.same_i32x4(|first, second| first & second),
            BitAndNotI32x4 => run.same_i32x4(|first, second| (!first) & second),
            BitOrI32x4 => run.same_i32x4(|first, second| first | second),
            BitXorI32x4 => run.same_i32x4(|first, second| first ^ second),
            WrappingAddU64x2 => run.u64_lanes::<2>(u64::wrapping_add),
            WrappingSubU64x2 => run.u64_lanes::<2>(u64::wrapping_sub),
            CmpEqU64x2 => run.u64_lanes::<2>(
                |left_lane, right_lane| if left_lane == right_lane { u64::MAX } else { 0 },
            ),
            CmpGtI64x2 => run.u64_lanes::<2>(|left_lane, right_lane| {
                if (left_lane as i64) > (right_lane as i64) {
                    u64::MAX
                } else {
                    0
                }
            }),
            UnpackLowBytesU8x16 => run.unpack_u64::<16>(16, 1, false, 0xff),
            UnpackHighBytesU8x16 => run.unpack_u64::<16>(16, 1, true, 0xff),
            UnpackLowWordsU8x16 => run.unpack_u64::<16>(16, 2, false, 0xff),
            UnpackHighWordsU8x16 => run.unpack_u64::<16>(16, 2, true, 0xff),
            UnpackLowDoublewordsU8x16 => run.unpack_u64::<16>(16, 4, false, 0xff),
            UnpackHighDoublewordsU8x16 => run.unpack_u64::<16>(16, 4, true, 0xff),
            UnpackLowQuadwordsU8x16 => run.unpack_u64::<16>(16, 8, false, 0xff),
            UnpackHighQuadwordsU8x16 => run.unpack_u64::<16>(16, 8, true, 0xff),
            UnpackLowDoublewordsU32x4 => run.unpack_u64::<4>(4, 1, false, u64::from(u32::MAX)),
            UnpackHighDoublewordsU32x4 => run.unpack_u64::<4>(4, 1, true, u64::from(u32::MAX)),
            UnpackLowQuadwordsU32x4 => run.unpack_u64::<4>(4, 2, false, u64::from(u32::MAX)),
            UnpackHighQuadwordsU32x4 => run.unpack_u64::<4>(4, 2, true, u64::from(u32::MAX)),
            UnpackLowDoublewordsI32x4 => run.unpack_same_i32x4(1, false),
            UnpackHighDoublewordsI32x4 => run.unpack_same_i32x4(1, true),
            UnpackLowQuadwordsI32x4 => run.unpack_same_i32x4(2, false),
            UnpackHighQuadwordsI32x4 => run.unpack_same_i32x4(2, true),
            WidenAddU8x8ToI16x8 => run.widen_add_u8::<8>(0),
            WidenAddLowU8x16ToI16x8 => run.widen_add_u8::<16>(0),
            WidenAddHighU8x16ToI16x8 => run.widen_add_u8::<16>(8),
            WidenMulU8x8ToU16x8 => run.u64_lanes::<8>(|left_lane, right_lane| {
                u64::from(((left_lane & 0xff) as u16) * ((right_lane & 0xff) as u16))
            }),
            UdotU8x16ToU32x4 => {
                let left_lanes: [u64; 16] = run.input_u64(left, PackedArrayRole::Input)?;
                let right_lanes: [u64; 16] = run.input_u64(right, PackedArrayRole::Input)?;
                let output: [u64; 4] = std::array::from_fn(|group| {
                    let base = group * 4;
                    let sum: u32 = (0..4)
                        .map(|inner| {
                            (left_lanes[base + inner] as u32) * (right_lanes[base + inner] as u32)
                        })
                        .fold(0_u32, u32::wrapping_add);
                    u64::from(sum)
                });
                run.execution
                    .publish_unsigned_lanes(result, result_int, 4, output)
            }
            MulAddWordsToI32x4 => run.mul_add_words::<8, 4>(),
            MulAddBytesU8x16I8x16SaturatingToI16x8 => run.mul_add_bytes::<16, 8>(),
            PackI32x4PairToI16x8Saturating => run.pack_i32_pair::<4>(false),
            NarrowPairI16x8ToU8x16Saturating => run.narrow_i16_pair::<8>(false),
            ConcatU8x8 => run.concat_u64::<8>(|raw| raw),
            WrappingAddU8x32 => run.u8::<32>(u8::wrapping_add),
            WrappingSubU8x32 => run.u8::<32>(u8::wrapping_sub),
            SaturatingAddU8x32 => run.u8::<32>(u8::saturating_add),
            SaturatingSubU8x32 => run.u8::<32>(u8::saturating_sub),
            SaturatingAddI8x32 => run.i8_u8::<32>(i8::saturating_add),
            SaturatingSubI8x32 => run.i8_u8::<32>(i8::saturating_sub),
            MinI8x32 => run.i8_u8::<32>(i8::min),
            MaxI8x32 => run.i8_u8::<32>(i8::max),
            MinU8x32 => run.u8::<32>(u8::min),
            MaxU8x32 => run.u8::<32>(u8::max),
            CmpGtI8x32 => run.i8_u8::<32>(|first, second| if first > second { -1 } else { 0 }),
            EqualU8x32 => run.u8::<32>(|first, second| if first == second { 0xff } else { 0 }),
            BitAndU8x32 => run.u8::<32>(|first, second| first & second),
            BitAndNotU8x32 => run.u8::<32>(|first, second| (!first) & second),
            BitOrU8x32 => run.u8::<32>(|first, second| first | second),
            BitXorU8x32 => run.u8::<32>(|first, second| first ^ second),
            ShuffleBytesU8x32 => {
                let left_lanes: [u64; 32] = run.input_u64(left, PackedArrayRole::Input)?;
                let right_lanes: [u64; 32] = run.input_u64(right, PackedArrayRole::Input)?;
                let output: [u64; 32] = std::array::from_fn(|index| {
                    let control = right_lanes[index] as u8;
                    if (control & 0x80) == 0 {
                        u64::from(left_lanes[(index & !15) | usize::from(control & 15)] as u8)
                    } else {
                        0
                    }
                });
                run.execution
                    .publish_unsigned_lanes(result, result_int, 32, output)
            }
            AlignRightBytesU8x32 {
                count: shift @ 0..=15,
            } => {
                let high_lanes: [u64; 32] = run.input_u64(left, PackedArrayRole::Input)?;
                let low_lanes: [u64; 32] = run.input_u64(right, PackedArrayRole::Input)?;
                let shift = usize::from(shift);
                let output: [u64; 32] = std::array::from_fn(|index| {
                    let base = index & !15;
                    let source_index = (index & 15) + shift;
                    u64::from(if source_index < 16 {
                        low_lanes[base + source_index]
                    } else {
                        high_lanes[base + source_index - 16]
                    } as u8)
                });
                run.execution
                    .publish_unsigned_lanes(result, result_int, 32, output)
            }
            AlignRightBytesU8x32 {
                count: 16..=u8::MAX,
            } => Err(malformed()),
            WrappingAddU16x16 => run.u16::<16>(u16::wrapping_add),
            WrappingSubU16x16 => run.u16::<16>(u16::wrapping_sub),
            WrappingMulU16x16 => run.u16::<16>(u16::wrapping_mul),
            SaturatingAddU16x16 => run.u16::<16>(u16::saturating_add),
            SaturatingSubU16x16 => run.u16::<16>(u16::saturating_sub),
            MinU16x16 => run.u16::<16>(u16::min),
            MaxU16x16 => run.u16::<16>(u16::max),
            CmpEqU16x16 => run.u16::<16>(|left_lane, right_lane| {
                u16::from(left_lane == right_lane).wrapping_neg()
            }),
            BitAndU16x16 => run.u16::<16>(|left_lane, right_lane| left_lane & right_lane),
            BitOrU16x16 => run.u16::<16>(|left_lane, right_lane| left_lane | right_lane),
            BitXorU16x16 => run.u16::<16>(|left_lane, right_lane| left_lane ^ right_lane),
            WrappingAddI16x16 => run.i16::<16>(i16::wrapping_add),
            WrappingSubI16x16 => run.i16::<16>(i16::wrapping_sub),
            WrappingMulI16x16 => run.i16::<16>(i16::wrapping_mul),
            MulHighI16x16 => run.i16::<16>(mul_high_i16),
            MulHighRoundScaleI16x16 => run.i16::<16>(mul_high_round_scale_i16),
            MinI16x16 => run.i16::<16>(i16::min),
            MaxI16x16 => run.i16::<16>(i16::max),
            BitOrI16x16 => run.i16::<16>(|left_lane, right_lane| left_lane | right_lane),
            CmpGtI16x16 => {
                run.i16::<16>(|left_lane, right_lane| if left_lane > right_lane { -1 } else { 0 })
            }
            BitAndI16x16 => run.i16::<16>(|left_lane, right_lane| left_lane & right_lane),
            BitAndNotI16x16 => run.i16::<16>(|left_lane, right_lane| (!left_lane) & right_lane),
            AbsDiffI16x16 => run.i16::<16>(abs_diff_i16),
            Permute2x128I16x16 { imm } => {
                let left_lanes: [i64; 16] = run.input_i64(left, PackedArrayRole::Input)?;
                let right_lanes: [i64; 16] = run.input_i64(right, PackedArrayRole::Input)?;
                let quarters = [
                    &left_lanes[..8],
                    &left_lanes[8..],
                    &right_lanes[..8],
                    &right_lanes[8..],
                ];
                let pick = |selector: u8, offset: usize| {
                    if (selector & 8) != 0 {
                        0
                    } else {
                        i64::from(quarters[usize::from(selector & 3)][offset] as i16)
                    }
                };
                let output: [i64; 16] = std::array::from_fn(|index| {
                    if index < 8 {
                        pick(imm & 0x0f, index)
                    } else {
                        pick((imm >> 4) & 0x0f, index - 8)
                    }
                });
                run.execution
                    .publish_signed_lanes(result, result_int, 16, output)
            }
            WrappingAddI32x8 => run.i32::<8>(i32::wrapping_add),
            WrappingSubI32x8 => run.i32::<8>(i32::wrapping_sub),
            WrappingMulI32x8 => run.i32::<8>(i32::wrapping_mul),
            MinI32x8 => run.i32::<8>(i32::min),
            MaxI32x8 => run.i32::<8>(i32::max),
            BitAndI32x8 => run.i32::<8>(|left_lane, right_lane| left_lane & right_lane),
            BitOrI32x8 => run.i32::<8>(|left_lane, right_lane| left_lane | right_lane),
            PermuteVarI32x8 => {
                let values: [i64; 8] = run.input_i64(left, PackedArrayRole::Input)?;
                let indices: [i64; 8] = run.input_i64(right, PackedArrayRole::Input)?;
                let output: [i64; 8] = std::array::from_fn(|index| {
                    i64::from(values[((indices[index] as i32 as u32) & 7) as usize] as i32)
                });
                run.execution
                    .publish_signed_lanes(result, result_int, 8, output)
            }
            WrappingAddI64x4 => run.i64_lanes::<4>(i64::wrapping_add),
            WrappingSubI64x4 => run.i64_lanes::<4>(i64::wrapping_sub),
            BitAndI64x4 => run.i64_lanes::<4>(|left_lane, right_lane| left_lane & right_lane),
            BitOrI64x4 => run.i64_lanes::<4>(|left_lane, right_lane| left_lane | right_lane),
            BitXorI64x4 => run.i64_lanes::<4>(|left_lane, right_lane| left_lane ^ right_lane),
            CmpEqI64x4 => run.i64_to_u64::<4>(|left_lane, right_lane| {
                u64::from(left_lane == right_lane).wrapping_neg()
            }),
            CmpGtI64x4 => run.i64_to_u64::<4>(|left_lane, right_lane| {
                u64::from(left_lane > right_lane).wrapping_neg()
            }),
            UnpackLowWordsInLanesI16x16 => {
                run.unpack_i64::<16>(8, 1, false, |raw| i64::from(raw as i16))
            }
            UnpackHighWordsInLanesI16x16 => {
                run.unpack_i64::<16>(8, 1, true, |raw| i64::from(raw as i16))
            }
            UnpackLowDoublewordsInLanesI16x16 => {
                run.unpack_i64::<16>(8, 2, false, |raw| i64::from(raw as i16))
            }
            UnpackHighDoublewordsInLanesI16x16 => {
                run.unpack_i64::<16>(8, 2, true, |raw| i64::from(raw as i16))
            }
            UnpackLowQuadwordsInLanesI16x16 => {
                run.unpack_i64::<16>(8, 4, false, |raw| i64::from(raw as i16))
            }
            UnpackHighQuadwordsInLanesI16x16 => {
                run.unpack_i64::<16>(8, 4, true, |raw| i64::from(raw as i16))
            }
            UnpackLowDwordsInLanesI32x8 => {
                run.unpack_i64::<8>(4, 1, false, |raw| i64::from(raw as i32))
            }
            UnpackHighDwordsInLanesI32x8 => {
                run.unpack_i64::<8>(4, 1, true, |raw| i64::from(raw as i32))
            }
            UnpackLowBytesInLanesU8x32 => run.unpack_u64::<32>(16, 1, false, 0xff),
            UnpackHighBytesInLanesU8x32 => run.unpack_u64::<32>(16, 1, true, 0xff),
            UnpackLowWordsInLanesU8x32 => run.unpack_u64::<32>(16, 2, false, 0xff),
            UnpackHighWordsInLanesU8x32 => run.unpack_u64::<32>(16, 2, true, 0xff),
            MulAddWordsI16x16ToI32x8 => run.mul_add_words::<16, 8>(),
            MulAddBytesU8x32I8x32SaturatingToI16x16 => run.mul_add_bytes::<32, 16>(),
            PackI32x8PairToI16x16Saturating => run.pack_i32_pair::<8>(false),
            PackI32x8PairInLanesToI16x16Saturating => run.pack_i32_pair::<8>(true),
            NarrowPairI16x16ToU8x32Saturating => run.narrow_i16_pair::<16>(false),
            NarrowPairInLanesI16x16ToU8x32Saturating => run.narrow_i16_pair::<16>(true),
            BroadcastPairI16x4ToI16x16 => {
                let left_lanes: [i64; 4] = run.input_i64(left, PackedArrayRole::Input)?;
                let right_lanes: [i64; 4] = run.input_i64(right, PackedArrayRole::RightInput)?;
                let output: [i64; 16] = std::array::from_fn(|index| {
                    i64::from(
                        (if index < 8 {
                            left_lanes[index % 4]
                        } else {
                            right_lanes[index % 4]
                        }) as i16,
                    )
                });
                run.execution
                    .publish_signed_lanes(result, result_int, 16, output)
            }
            ConcatPairU8x16ToU8x32 => run.concat_u64::<16>(|raw| u64::from(raw as u8)),
            ConcatPairI16x8ToI16x16 => run.concat_i64::<8>(|raw| i64::from(raw as i16)),
            ConcatPairI32x4ToI32x8 => run.concat_i64::<4>(|raw| i64::from(raw as i32)),
            WrappingAddU16x32 => run.u16::<32>(u16::wrapping_add),
            WrappingSubU16x32 => run.u16::<32>(u16::wrapping_sub),
            WrappingMulU16x32 => run.u16::<32>(u16::wrapping_mul),
            SaturatingAddU16x32 => run.u16::<32>(u16::saturating_add),
            SaturatingSubU16x32 => run.u16::<32>(u16::saturating_sub),
            MinU16x32 => run.u16::<32>(u16::min),
            MaxU16x32 => run.u16::<32>(u16::max),
            BitAndU16x32 => run.u16::<32>(|left_lane, right_lane| left_lane & right_lane),
            BitOrU16x32 => run.u16::<32>(|left_lane, right_lane| left_lane | right_lane),
            BitXorU16x32 => run.u16::<32>(|left_lane, right_lane| left_lane ^ right_lane),
            WrappingAddI64x8 => run.i64_lanes::<8>(i64::wrapping_add),
            WrappingSubI64x8 => run.i64_lanes::<8>(i64::wrapping_sub),
            BitAndI64x8 => run.i64_lanes::<8>(|left_lane, right_lane| left_lane & right_lane),
            BitOrI64x8 => run.i64_lanes::<8>(|left_lane, right_lane| left_lane | right_lane),
            BitXorI64x8 => run.i64_lanes::<8>(|left_lane, right_lane| left_lane ^ right_lane),
            WrappingAddI8x64 => run.i8::<64>(i8::wrapping_add),
            WrappingSubI8x64 => run.i8::<64>(i8::wrapping_sub),
            SaturatingAddI8x64 => run.i8::<64>(i8::saturating_add),
            SaturatingSubI8x64 => run.i8::<64>(i8::saturating_sub),
            MinI8x64 => run.i8::<64>(i8::min),
            MaxI8x64 => run.i8::<64>(i8::max),
            BitAndI8x64 => run.i8::<64>(|left_lane, right_lane| left_lane & right_lane),
            BitOrI8x64 => run.i8::<64>(|left_lane, right_lane| left_lane | right_lane),
            BitXorI8x64 => run.i8::<64>(|left_lane, right_lane| left_lane ^ right_lane),
        }
    }
}

fn compute_i16x8_lanes(
    binary_operation: PackedIntegerBinaryOperation,
    left: [i16; 8],
    right: [i16; 8],
) -> Result<[i16; 8], TerminalInterpretError> {
    use PackedIntegerBinaryOperation::*;
    Ok(match binary_operation {
        WrappingAddI16x8 => std::array::from_fn(|index| left[index].wrapping_add(right[index])),
        WrappingSubI16x8 => std::array::from_fn(|index| left[index].wrapping_sub(right[index])),
        ShuffleI16x8 { lanes } => shuffle_i16x8(left, right, lanes)?,
        MinI16x8 => std::array::from_fn(|index| left[index].min(right[index])),
        MaxI16x8 => std::array::from_fn(|index| left[index].max(right[index])),
        CmpEqI16x8 => std::array::from_fn(|index| if left[index] == right[index] { -1 } else { 0 }),
        CmpGtI16x8 => std::array::from_fn(|index| if left[index] > right[index] { -1 } else { 0 }),
        SaturatingAddI16x8 => std::array::from_fn(|index| left[index].saturating_add(right[index])),
        SaturatingSubI16x8 => std::array::from_fn(|index| left[index].saturating_sub(right[index])),
        SaturatingAddU16x8 => std::array::from_fn(|index| {
            (left[index] as u16).saturating_add(right[index] as u16) as i16
        }),
        SaturatingSubU16x8 => std::array::from_fn(|index| {
            (left[index] as u16).saturating_sub(right[index] as u16) as i16
        }),
        MinU16x8 => {
            std::array::from_fn(|index| (left[index] as u16).min(right[index] as u16) as i16)
        }
        MaxU16x8 => {
            std::array::from_fn(|index| (left[index] as u16).max(right[index] as u16) as i16)
        }
        AvgU16x8 => {
            std::array::from_fn(|index| avg_u16(left[index] as u16, right[index] as u16) as i16)
        }
        MulHighU16x8 => std::array::from_fn(|index| {
            mul_high_u16(left[index] as u16, right[index] as u16) as i16
        }),
        BitAndI16x8 => std::array::from_fn(|index| left[index] & right[index]),
        BitAndNotI16x8 => std::array::from_fn(|index| (!left[index]) & right[index]),
        BitOrI16x8 => std::array::from_fn(|index| left[index] | right[index]),
        BitXorI16x8 => std::array::from_fn(|index| left[index] ^ right[index]),
        AbsDiffI16x8 => std::array::from_fn(|index| abs_diff_i16(left[index], right[index])),
        WrappingMulI16x8 => std::array::from_fn(|index| left[index].wrapping_mul(right[index])),
        MulHighI16x8 => std::array::from_fn(|index| mul_high_i16(left[index], right[index])),
        MulHighRoundScaleI16x8 => {
            std::array::from_fn(|index| mul_high_round_scale_i16(left[index], right[index]))
        }
        WrappingAddU8x16
        | WrappingAddU32x4
        | UdotU8x16ToU32x4
        | BitXorU64x2
        | ClmulStepU64x2
        | ShuffleBytesU8x16
        | BitOrU8x16
        | WrappingAddI32x4
        | WrappingMulI32x4
        | WrappingSubI32x4
        | PackI32x4PairToI16x8Saturating
        | ConcatU8x8
        | NarrowPairI16x8ToU8x16Saturating
        | CmpEqU8x16
        | CmpGtI8x16
        | BitAndU8x16
        | BitAndU32x4
        | BitAndNotU32x4
        | BitXorU32x4
        | BitOrU32x4
        | UnpackLowDoublewordsU32x4
        | UnpackHighDoublewordsU32x4
        | UnpackLowQuadwordsU32x4
        | UnpackHighQuadwordsU32x4
        | WrappingSubU8x16
        | MinU8x16
        | MaxU8x16
        | CmpEqU32x4
        | CmpGtI32x4
        | WrappingAddU64x2
        | WrappingSubU64x2
        | WrappingSubU32x4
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
        | MulAddWordsToI32x4
        | CmpEqU64x2
        | CmpGtI64x2
        | AlignRightBytesU8x16 { .. }
        | UnpackLowDoublewordsI32x4
        | UnpackHighDoublewordsI32x4
        | UnpackLowQuadwordsI32x4
        | UnpackHighQuadwordsI32x4
        | BitAndI32x4
        | BitAndNotI32x4
        | BitOrI32x4
        | BitXorI32x4
        | BitAndU16x8
        | BitAndNotU16x8
        | BitOrU16x8
        | BitXorU16x8
        | BitAndI8x16
        | BitAndNotI8x16
        | BitOrI8x16
        | BitXorI8x16
        | BitAndNotU8x16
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
        | BroadcastPairI16x4ToI16x16
        | ConcatPairU8x16ToU8x32
        | CmpGeU16x8
        | CmpGtU16x8
        | SubHalvingU16x8
        | ShiftLanesI16x8
        | ShiftLanesU16x8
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
        | ConcatPairI16x8ToI16x16
        | ConcatPairI32x4ToI32x8
        | MulHighI16x16
        | MulAddBytesU8x16I8x16SaturatingToI16x8
        | MulAddBytesU8x32I8x32SaturatingToI16x16
        | AlignRightBytesU8x32 { .. }
        | Permute2x128I16x16 { .. }
        | UnpackLowBytesU8x16
        | UnpackHighBytesU8x16
        | UnpackLowWordsU8x16
        | UnpackHighWordsU8x16
        | UnpackLowDoublewordsU8x16
        | UnpackHighDoublewordsU8x16
        | UnpackLowQuadwordsU8x16
        | UnpackHighQuadwordsU8x16 => return Err(malformed()),
    })
}

#[cfg(test)]
pub(super) fn packed_binary_lanes(
    operation: PackedIntegerBinaryOperation,
    left: [i16; 8],
    right: [i16; 8],
) -> Result<[i16; 8], TerminalInterpretError> {
    compute_i16x8_lanes(operation, left, right)
}
