// Exhaustive packed integer unary and ternary SIMD dispatch.

use super::packed_lanes::{clamp_i16_to_u8, clamp_i32_to_i16};
use super::*;
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, PackedIntegerTernaryOperation,
    PackedIntegerUnaryOperation,
};
use terminal_psi::StructuralOperationResult;
use terminal_semantics::PackedArrayRole;

struct UnaryContext<'exec, 'frame, 'op> {
    execution: &'exec mut TerminalExecution<'frame>,
    result: &'op StructuralOperationResult,
    result_int: IntegerType,
    unary_operation: PackedIntegerUnaryOperation,
    source: &'op StructuralArgument,
}

impl UnaryContext<'_, '_, '_> {
    fn input_u64<const LANE_COUNT: usize>(
        &self,
    ) -> Result<[u64; LANE_COUNT], TerminalInterpretError> {
        self.execution
            .packed_input_u64_lanes(self.source, |structural_type| {
                self.execution.unary_int_type(
                    self.unary_operation,
                    structural_type,
                    PackedArrayRole::Input,
                )
            })
    }

    fn input_i64<const LANE_COUNT: usize>(
        &self,
    ) -> Result<[i64; LANE_COUNT], TerminalInterpretError> {
        self.execution
            .packed_input_i64_lanes(self.source, |structural_type| {
                self.execution.unary_int_type(
                    self.unary_operation,
                    structural_type,
                    PackedArrayRole::Input,
                )
            })
    }

    fn u64_lanes<const LANE_COUNT: usize>(
        &mut self,
        transform: impl Fn(u64) -> u64,
    ) -> Result<(), TerminalInterpretError> {
        let lanes: [u64; LANE_COUNT] = self.input_u64()?;
        self.execution.publish_unsigned_lanes(
            self.result,
            self.result_int,
            LANE_COUNT as u64,
            lanes.into_iter().map(transform),
        )
    }

    fn i64_lanes<const LANE_COUNT: usize>(
        &mut self,
        transform: impl Fn(i64) -> i64,
    ) -> Result<(), TerminalInterpretError> {
        let lanes: [i64; LANE_COUNT] = self.input_i64()?;
        self.execution.publish_signed_lanes(
            self.result,
            self.result_int,
            LANE_COUNT as u64,
            lanes.into_iter().map(transform),
        )
    }

    fn u64_to_i64<const LANE_COUNT: usize>(
        &mut self,
        transform: impl Fn(u64) -> i64,
    ) -> Result<(), TerminalInterpretError> {
        let lanes: [u64; LANE_COUNT] = self.input_u64()?;
        self.execution.publish_signed_lanes(
            self.result,
            self.result_int,
            LANE_COUNT as u64,
            lanes.into_iter().map(transform),
        )
    }

    fn i64_to_u64<const LANE_COUNT: usize>(
        &mut self,
        transform: impl Fn(i64) -> u64,
    ) -> Result<(), TerminalInterpretError> {
        let lanes: [i64; LANE_COUNT] = self.input_i64()?;
        self.execution.publish_unsigned_lanes(
            self.result,
            self.result_int,
            LANE_COUNT as u64,
            lanes.into_iter().map(transform),
        )
    }

    fn i8x16(
        &mut self,
        compute: impl FnOnce([i16; 16]) -> [u8; 16],
    ) -> Result<(), TerminalInterpretError> {
        let lanes: [i16; 16] =
            self.execution
                .packed_input_lanes(self.source, |structural_type| {
                    self.execution.unary_int_type(
                        self.unary_operation,
                        structural_type,
                        PackedArrayRole::Input,
                    )
                })?;
        self.execution.publish_unsigned_lanes(
            self.result,
            self.result_int,
            16,
            compute(lanes).into_iter().map(u64::from),
        )
    }

    fn reduce_u64<const LANE_COUNT: usize>(
        &mut self,
        reduce: impl FnOnce([u64; LANE_COUNT]) -> u64,
    ) -> Result<(), TerminalInterpretError> {
        let lanes: [u64; LANE_COUNT] = self.input_u64()?;
        self.execution
            .publish_unsigned_lanes(self.result, self.result_int, 1, [reduce(lanes)])
    }

    fn reduce_i64_to_u64<const LANE_COUNT: usize>(
        &mut self,
        reduce: impl FnOnce([i64; LANE_COUNT]) -> u64,
    ) -> Result<(), TerminalInterpretError> {
        let lanes: [i64; LANE_COUNT] = self.input_i64()?;
        self.execution
            .publish_unsigned_lanes(self.result, self.result_int, 1, [reduce(lanes)])
    }

    fn half_u64<const INPUT_COUNT: usize, const HALF_COUNT: usize>(
        &mut self,
        offset: usize,
        narrow: impl Fn(u64) -> u64,
    ) -> Result<(), TerminalInterpretError> {
        let lanes: [u64; INPUT_COUNT] = self.input_u64()?;
        let output: [u64; HALF_COUNT] = std::array::from_fn(|index| narrow(lanes[offset + index]));
        self.execution.publish_unsigned_lanes(
            self.result,
            self.result_int,
            HALF_COUNT as u64,
            output,
        )
    }

    fn half_i64<const INPUT_COUNT: usize, const HALF_COUNT: usize>(
        &mut self,
        offset: usize,
        narrow: impl Fn(i64) -> i64,
    ) -> Result<(), TerminalInterpretError> {
        let lanes: [i64; INPUT_COUNT] = self.input_i64()?;
        let output: [i64; HALF_COUNT] = std::array::from_fn(|index| narrow(lanes[offset + index]));
        self.execution
            .publish_signed_lanes(self.result, self.result_int, HALF_COUNT as u64, output)
    }

    fn movemask<const LANE_COUNT: usize>(
        &mut self,
        sign_bit_mask: u64,
    ) -> Result<(), TerminalInterpretError> {
        let lanes: [u64; LANE_COUNT] = self.input_u64()?;
        let mut mask = 0_u32;
        for (lane_index, &lane_value) in lanes.iter().enumerate() {
            if (lane_value & sign_bit_mask) != 0 {
                mask |= 1_u32 << lane_index;
            }
        }
        self.execution
            .publish_unsigned_lanes(self.result, self.result_int, 1, [u64::from(mask)])
    }

    fn deinterleave<const CHANNELS: usize, const SAMPLES: usize, const TOTAL: usize>(
        &mut self,
    ) -> Result<(), TerminalInterpretError> {
        let lanes: [u64; TOTAL] = self.input_u64()?;
        let output: [u64; TOTAL] = std::array::from_fn(|index| {
            lanes[(index % SAMPLES) * CHANNELS + (index / SAMPLES)] & 0xff
        });
        self.execution
            .publish_unsigned_lanes(self.result, self.result_int, TOTAL as u64, output)
    }

    fn interleave<const CHANNELS: usize, const SAMPLES: usize, const TOTAL: usize>(
        &mut self,
    ) -> Result<(), TerminalInterpretError> {
        let lanes: [u64; TOTAL] = self.input_u64()?;
        let output: [u64; TOTAL] = std::array::from_fn(|index| {
            lanes[(index % CHANNELS) * SAMPLES + (index / CHANNELS)] & 0xff
        });
        self.execution
            .publish_unsigned_lanes(self.result, self.result_int, TOTAL as u64, output)
    }

    fn load_le_signed<const BYTE_COUNT: usize, const LANE_COUNT: usize>(
        &mut self,
        width: usize,
        decode: impl Fn(&[u64]) -> i64,
    ) -> Result<(), TerminalInterpretError> {
        let bytes: [u64; BYTE_COUNT] = self.input_u64()?;
        let output: [i64; LANE_COUNT] =
            std::array::from_fn(|index| decode(&bytes[(index * width)..((index + 1) * width)]));
        self.execution
            .publish_signed_lanes(self.result, self.result_int, LANE_COUNT as u64, output)
    }

    fn load_le_unsigned<const BYTE_COUNT: usize, const LANE_COUNT: usize>(
        &mut self,
        width: usize,
        decode: impl Fn(&[u64]) -> u64,
    ) -> Result<(), TerminalInterpretError> {
        let bytes: [u64; BYTE_COUNT] = self.input_u64()?;
        let output: [u64; LANE_COUNT] =
            std::array::from_fn(|index| decode(&bytes[(index * width)..((index + 1) * width)]));
        self.execution.publish_unsigned_lanes(
            self.result,
            self.result_int,
            LANE_COUNT as u64,
            output,
        )
    }

    fn store_le_i16<const LANE_COUNT: usize>(&mut self) -> Result<(), TerminalInterpretError> {
        let lanes: [i64; LANE_COUNT] = self.input_i64()?;
        self.execution.publish_packed_scalar_array(
            self.result.place,
            self.result.structural_type,
            (LANE_COUNT * 2) as u64,
            lanes.into_iter().flat_map(|lane_value| {
                (lane_value as i16).to_le_bytes().into_iter().map(|byte| {
                    Ok(TerminalScalarValue::Integer {
                        scalar_type: self.result_int,
                        value: IntegerValue::Unsigned(u128::from(byte)),
                    })
                })
            }),
        )
    }

    fn store_le_i32<const LANE_COUNT: usize, const BYTE_COUNT: usize>(
        &mut self,
    ) -> Result<(), TerminalInterpretError> {
        let lanes: [i64; LANE_COUNT] = self.input_i64()?;
        let output: [u64; BYTE_COUNT] = std::array::from_fn(|index| {
            u64::from((lanes[index / 4] as i32).to_le_bytes()[index % 4])
        });
        self.execution.publish_unsigned_lanes(
            self.result,
            self.result_int,
            BYTE_COUNT as u64,
            output,
        )
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn execute_packed_integer_unary(
        &mut self,
        operation: &terminal_psi::Operation,
        unary_operation: PackedIntegerUnaryOperation,
        source: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        use PackedIntegerUnaryOperation::*;
        let result = self.validate_packed_result(operation)?;
        let result_int = self
            .unary_int_type(
                unary_operation,
                result.structural_type,
                PackedArrayRole::Result,
            )
            .ok_or(malformed())?;
        let mut run = UnaryContext {
            execution: self,
            result,
            result_int,
            unary_operation,
            source,
        };
        match unary_operation {
            AesMixColumns | AesInverseMixColumns => {
                let input = run.input_u64::<16>()?.map(|byte| byte as u8);
                let output =
                    super::rounds::mix_columns(input, unary_operation == AesInverseMixColumns);
                run.execution
                    .publish_unsigned_lanes(result, result_int, 16, output.map(u64::from))
            }
            ShiftRightArithmeticI16x8 { .. }
            | ShiftLeftI16x8 { .. }
            | ShiftRightLogicalI16x8 { .. }
            | WidenU8x8ToI16x8
            | NarrowI16x8ToU8x8Saturating
            | LoadI16x4ZeroExtend
            | WidenU8x4ToI16x8
            | WidenDupU8x4ToI16x8
            | NarrowI16x8ToU8x4Saturating
            | AbsI16x8 => {
                let input_lanes: [i16; 8] =
                    run.execution
                        .packed_input_lanes(source, |structural_type| {
                            run.execution.unary_int_type(
                                unary_operation,
                                structural_type,
                                PackedArrayRole::Input,
                            )
                        })?;
                let output = compute_i16x8_unary_lanes(unary_operation, input_lanes)?;
                let count = if unary_operation == NarrowI16x8ToU8x4Saturating {
                    4
                } else {
                    8
                };
                match result_int.sign() {
                    IntegerSign::Signed => run.execution.publish_signed_lanes(
                        result,
                        result_int,
                        count as u64,
                        output.into_iter().take(count).map(i64::from),
                    ),
                    IntegerSign::Unsigned => {
                        let mut unsigned_lanes = [0_u64; 8];
                        for (destination, lane) in unsigned_lanes
                            .iter_mut()
                            .zip(output.into_iter().take(count))
                        {
                            *destination = u64::from(u8::try_from(lane).map_err(|_| malformed())?);
                        }
                        run.execution.publish_unsigned_lanes(
                            result,
                            result_int,
                            count as u64,
                            unsigned_lanes.into_iter().take(count),
                        )
                    }
                }
            }
            AbsI8x16 => run.i8x16(|lanes| {
                std::array::from_fn(|lane_index| {
                    (lanes[lane_index] as u8 as i8).wrapping_abs() as u8
                })
            }),
            ShiftLeftBytesU8x16 {
                count: shift @ 0..=15,
            } => {
                let shift = usize::from(shift);
                run.i8x16(|lanes| {
                    std::array::from_fn(|lane_index| {
                        if lane_index >= shift {
                            lanes[lane_index - shift] as u8
                        } else {
                            0
                        }
                    })
                })
            }
            ShiftRightBytesU8x16 {
                count: shift @ 0..=15,
            } => {
                let shift = usize::from(shift);
                run.i8x16(|lanes| {
                    std::array::from_fn(|lane_index| {
                        if lane_index + shift < 16 {
                            lanes[lane_index + shift] as u8
                        } else {
                            0
                        }
                    })
                })
            }
            AbsI8x32 => run.u64_lanes::<32>(|byte| u64::from((byte as i8).unsigned_abs())),
            BitcastU8x32ToI8x32 => run.u64_to_i64::<32>(|byte| i64::from(byte as i8)),
            BitcastI8x32ToU8x32 => run.i64_to_u64::<32>(|byte| u64::from(byte as u8)),
            ShiftLeftI32x4 {
                count: shift @ 0..=31,
            } => run.i64_lanes::<4>(|raw| i64::from(((raw as i32 as u32) << shift) as i32)),
            ShiftRightLogicalI32x4 {
                count: shift @ 0..=31,
            } => run.i64_lanes::<4>(|raw| i64::from(((raw as i32 as u32) >> shift) as i32)),
            ShiftRightArithmeticI32x4 {
                count: shift @ 0..=31,
            } => run.i64_lanes::<4>(|raw| i64::from((raw as i32) >> shift)),
            RoundingShiftRightArithmeticI32x4 { count: 0 } => {
                run.i64_lanes::<4>(|raw| i64::from(raw as i32))
            }
            RoundingShiftRightArithmeticI32x4 {
                count: shift @ 1..=31,
            } => {
                let round = 1_i64 << (shift - 1);
                run.i64_lanes::<4>(|raw| {
                    i64::from(((i64::from(raw as i32) + round) >> shift) as i32)
                })
            }
            ShiftLeftU32x4 {
                count: shift @ 0..=31,
            } => run.u64_lanes::<4>(|raw| u64::from((raw as u32) << shift)),
            ShiftRightLogicalU32x4 {
                count: shift @ 0..=31,
            } => run.u64_lanes::<4>(|raw| u64::from((raw as u32) >> shift)),
            ShiftLeftU64x2 {
                count: shift @ 0..=63,
            } => run.u64_lanes::<2>(|raw| raw << shift),
            ShiftRightLogicalU64x2 {
                count: shift @ 0..=63,
            } => run.u64_lanes::<2>(|raw| raw >> shift),
            ShiftRightArithmeticI16x16 {
                count: shift @ 0..=15,
            } => run.i64_lanes::<16>(|raw| i64::from((raw as i16) >> shift)),
            ShiftLeftI16x16 {
                count: shift @ 0..=15,
            } => run.i64_lanes::<16>(|raw| i64::from(((raw as i16 as u16) << shift) as i16)),
            ShiftRightLogicalI16x16 {
                count: shift @ 0..=15,
            } => run.i64_lanes::<16>(|raw| i64::from(((raw as i16 as u16) >> shift) as i16)),
            ShiftRightArithmeticI32x8 {
                count: shift @ 0..=31,
            } => run.i64_lanes::<8>(|raw| i64::from((raw as i32) >> shift)),
            ShiftRightLogicalI32x8 {
                count: shift @ 0..=31,
            } => run.i64_lanes::<8>(|raw| i64::from(((raw as i32 as u32) >> shift) as i32)),
            RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating {
                count: shift @ 0..=8,
            } => run.u64_lanes::<8>(|raw| {
                let lane = (raw & 0xffff) as u32;
                let shifted = if shift == 0 {
                    lane
                } else {
                    (lane + (1_u32 << (shift - 1))) >> shift
                };
                u64::from(shifted.min(255) as u8)
            }),
            RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating {
                count: shift @ 0..=8,
            } => {
                let round = if shift == 0 {
                    0_i32
                } else {
                    1_i32 << (shift - 1)
                };
                run.i64_to_u64::<8>(|raw| {
                    u64::from(((i32::from(raw as i16) + round) >> shift).clamp(0, 255) as u8)
                })
            }
            ShiftLeftBytesU8x16 {
                count: 16..=u8::MAX,
            }
            | ShiftRightBytesU8x16 {
                count: 16..=u8::MAX,
            }
            | ShiftLeftI32x4 {
                count: 32..=u8::MAX,
            }
            | ShiftRightLogicalI32x4 {
                count: 32..=u8::MAX,
            }
            | ShiftRightArithmeticI32x4 {
                count: 32..=u8::MAX,
            }
            | RoundingShiftRightArithmeticI32x4 {
                count: 32..=u8::MAX,
            }
            | ShiftLeftU32x4 {
                count: 32..=u8::MAX,
            }
            | ShiftRightLogicalU32x4 {
                count: 32..=u8::MAX,
            }
            | ShiftLeftU64x2 {
                count: 64..=u8::MAX,
            }
            | ShiftRightLogicalU64x2 {
                count: 64..=u8::MAX,
            }
            | ShiftRightArithmeticI16x16 {
                count: 16..=u8::MAX,
            }
            | ShiftLeftI16x16 {
                count: 16..=u8::MAX,
            }
            | ShiftRightLogicalI16x16 {
                count: 16..=u8::MAX,
            }
            | ShiftRightArithmeticI32x8 {
                count: 32..=u8::MAX,
            }
            | ShiftRightLogicalI32x8 {
                count: 32..=u8::MAX,
            }
            | RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { count: 9..=u8::MAX }
            | RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { count: 9..=u8::MAX } => {
                Err(malformed())
            }
            ShuffleU32x4 { control } => {
                let lanes: [u64; 4] = run.input_u64()?;
                let output: [u64; 4] = std::array::from_fn(|lane_index| {
                    lanes[usize::from((control >> (lane_index * 2)) & 3)]
                });
                run.execution
                    .publish_unsigned_lanes(result, result_int, 4, output)
            }
            AbsI32x4 => run.i64_lanes::<4>(|raw| i64::from((raw as i32).wrapping_abs())),
            WidenI16x4ToI32x4 => run.i64_lanes::<4>(|raw| i64::from(raw as i16 as i32)),
            NarrowI32x4ToI16x4Saturating => {
                run.i64_lanes::<4>(|raw| i64::from(clamp_i32_to_i16(raw as i32)))
            }
            WidenLowI16x8ToI32x4 => run.half_i64::<8, 4>(0, |raw| i64::from(raw as i16 as i32)),
            WidenHighI16x8ToI32x4 => run.half_i64::<8, 4>(4, |raw| i64::from(raw as i16 as i32)),
            WidenU8x16ToI16x16 => run.u64_to_i64::<16>(|raw| i64::from((raw & 0xff) as i16)),
            WidenI16x8ToI32x8 => run.i64_lanes::<8>(|raw| i64::from(i32::from(raw as i16))),
            WidenU8x8ToI32x8 => run.u64_to_i64::<8>(|raw| i64::from((raw & 0xff) as i32)),
            WidenLowInLanesU8x32ToI16x16 | WidenHighInLanesU8x32ToI16x16 => {
                let offset = if unary_operation == WidenHighInLanesU8x32ToI16x16 {
                    8
                } else {
                    0
                };
                let lanes: [u64; 32] = run.input_u64()?;
                run.execution.publish_signed_lanes(
                    result,
                    result_int,
                    16,
                    lanes[offset..(offset + 8)]
                        .iter()
                        .chain(&lanes[(16 + offset)..(16 + offset + 8)])
                        .map(|&raw| i64::from((raw & 0xff) as i16)),
                )
            }
            LowHalfU8x32 => run.half_u64::<32, 16>(0, |raw| u64::from(raw as u8)),
            HighHalfU8x32 => run.half_u64::<32, 16>(16, |raw| u64::from(raw as u8)),
            LowHalfI16x16 => run.half_i64::<16, 8>(0, |raw| i64::from(raw as i16)),
            HighHalfI16x16 => run.half_i64::<16, 8>(8, |raw| i64::from(raw as i16)),
            LowHalfI32x8 => run.half_i64::<8, 4>(0, |raw| i64::from(raw as i32)),
            HighHalfI32x8 => run.half_i64::<8, 4>(4, |raw| i64::from(raw as i32)),
            MovemaskU8x16 => run.movemask::<16>(0x80),
            MovemaskU8x32 => run.movemask::<32>(0x80),
            MovemaskU32x4 => run.movemask::<4>(0x8000_0000),
            MovemaskU64x2 => run.movemask::<2>(0x8000_0000_0000_0000),
            Deinterleave3U8x16 => run.deinterleave::<3, 16, 48>(),
            Interleave3U8x16 => run.interleave::<3, 16, 48>(),
            Deinterleave4U8x16 => run.deinterleave::<4, 16, 64>(),
            Interleave4U8x16 => run.interleave::<4, 16, 64>(),
            Interleave4U8x8 => run.interleave::<4, 8, 32>(),
            ReduceAddU8x16 => run.reduce_u64::<16>(|lanes| {
                u64::from(lanes.into_iter().fold(0_u8, |accumulator, lane| {
                    accumulator.wrapping_add(lane as u8)
                }))
            }),
            ReduceMinU8x16 => run.reduce_u64::<16>(|lanes| {
                u64::from(lanes.into_iter().map(|lane| lane as u8).min().unwrap_or(0))
            }),
            ReduceMaxU8x16 => run.reduce_u64::<16>(|lanes| {
                u64::from(lanes.into_iter().map(|lane| lane as u8).max().unwrap_or(0))
            }),
            ReduceAddI16x8 => run.reduce_i64_to_u64::<8>(|lanes| {
                u64::from(lanes.into_iter().fold(0_i16, |accumulator, lane| {
                    accumulator.wrapping_add(lane as i16)
                }) as u16)
            }),
            ReduceMinI16x8 => run.reduce_i64_to_u64::<8>(|lanes| {
                u64::from(lanes.into_iter().map(|lane| lane as i16).min().unwrap_or(0) as u16)
            }),
            ReduceMaxI16x8 => run.reduce_i64_to_u64::<8>(|lanes| {
                u64::from(lanes.into_iter().map(|lane| lane as i16).max().unwrap_or(0) as u16)
            }),
            ReduceMinU16x8 => run.reduce_u64::<8>(|lanes| {
                u64::from(lanes.into_iter().map(|lane| lane as u16).min().unwrap_or(0))
            }),
            ReduceMaxU16x8 => run.reduce_u64::<8>(|lanes| {
                u64::from(lanes.into_iter().map(|lane| lane as u16).max().unwrap_or(0))
            }),
            ReduceAddI32x4 => run.reduce_i64_to_u64::<4>(|lanes| {
                u64::from(lanes.into_iter().fold(0_i32, |accumulator, lane| {
                    accumulator.wrapping_add(lane as i32)
                }) as u32)
            }),
            ReduceMinI32x4 => run.reduce_i64_to_u64::<4>(|lanes| {
                u64::from(lanes.into_iter().map(|lane| lane as i32).min().unwrap_or(0) as u32)
            }),
            ReduceMaxI32x4 => run.reduce_i64_to_u64::<4>(|lanes| {
                u64::from(lanes.into_iter().map(|lane| lane as i32).max().unwrap_or(0) as u32)
            }),
            ReduceMinU32x4 => run.reduce_u64::<4>(|lanes| {
                u64::from(lanes.into_iter().map(|lane| lane as u32).min().unwrap_or(0))
            }),
            ReduceMaxU32x4 => run.reduce_u64::<4>(|lanes| {
                u64::from(lanes.into_iter().map(|lane| lane as u32).max().unwrap_or(0))
            }),
            LoadLeI16x8 => run.load_le_signed::<16, 8>(2, |bytes| {
                i64::from(i16::from_le_bytes([bytes[0] as u8, bytes[1] as u8]))
            }),
            BitcastU8x32ToI16x16 => run.load_le_signed::<32, 16>(2, |bytes| {
                i64::from(i16::from_le_bytes([bytes[0] as u8, bytes[1] as u8]))
            }),
            LoadLeU16x8 => run.load_le_unsigned::<16, 8>(2, |bytes| {
                u64::from(u16::from_le_bytes([bytes[0] as u8, bytes[1] as u8]))
            }),
            LoadLeI32x4 => run.load_le_signed::<16, 4>(4, |bytes| {
                i64::from(i32::from_le_bytes([
                    bytes[0] as u8,
                    bytes[1] as u8,
                    bytes[2] as u8,
                    bytes[3] as u8,
                ]))
            }),
            LoadLeI32x8 => run.load_le_signed::<32, 8>(4, |bytes| {
                i64::from(i32::from_le_bytes([
                    bytes[0] as u8,
                    bytes[1] as u8,
                    bytes[2] as u8,
                    bytes[3] as u8,
                ]))
            }),
            LoadLeU32x4 => run.load_le_unsigned::<16, 4>(4, |bytes| {
                u64::from(u32::from_le_bytes([
                    bytes[0] as u8,
                    bytes[1] as u8,
                    bytes[2] as u8,
                    bytes[3] as u8,
                ]))
            }),
            StoreLeI16x8 => run.store_le_i16::<8>(),
            BitcastI16x16ToU8x32 => run.store_le_i16::<16>(),
            StoreLeU16x8 => {
                let lanes: [u64; 8] = run.input_u64()?;
                let output: [u64; 16] = std::array::from_fn(|byte_index| {
                    u64::from((lanes[byte_index / 2] as u16).to_le_bytes()[byte_index % 2])
                });
                run.execution
                    .publish_unsigned_lanes(result, result_int, 16, output)
            }
            StoreLeI32x4 => run.store_le_i32::<4, 16>(),
            BitcastI32x8ToU8x32 => run.store_le_i32::<8, 32>(),
            StoreLeU32x4 => {
                let lanes: [u64; 4] = run.input_u64()?;
                let output: [u64; 16] = std::array::from_fn(|byte_index| {
                    u64::from((lanes[byte_index / 4] as u32).to_le_bytes()[byte_index % 4])
                });
                run.execution
                    .publish_unsigned_lanes(result, result_int, 16, output)
            }
            CastU16x8ToI16x8 => run.u64_to_i64::<8>(|lane| i64::from(lane as u16 as i16)),
            CastI16x8ToU16x8 => run.i64_to_u64::<8>(|lane| u64::from(lane as i16 as u16)),
            CastU32x4ToI32x4 => run.u64_to_i64::<4>(|lane| i64::from(lane as u32 as i32)),
            CastI32x4ToU32x4 => run.i64_to_u64::<4>(|lane| u64::from(lane as i32 as u32)),
            CastU64x2ToU8x16 => {
                let lanes: [u64; 2] = run.input_u64()?;
                let output: [u64; 16] = std::array::from_fn(|byte_index| {
                    u64::from(lanes[byte_index / 8].to_le_bytes()[byte_index % 8])
                });
                run.execution
                    .publish_unsigned_lanes(result, result_int, 16, output)
            }
            CastU8x16ToU64x2 => run.load_le_unsigned::<16, 2>(8, |bytes| {
                u64::from_le_bytes(std::array::from_fn(|byte_index| bytes[byte_index] as u8))
            }),
        }
    }

    pub(crate) fn execute_packed_integer_ternary(
        &mut self,
        operation: &terminal_psi::Operation,
        ternary_operation: PackedIntegerTernaryOperation,
        first: &StructuralArgument,
        second: &StructuralArgument,
        third: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        use PackedIntegerTernaryOperation::*;
        let result = self.validate_packed_result(operation)?;
        let result_int = self
            .ternary_int_type(
                ternary_operation,
                result.structural_type,
                PackedArrayRole::Result,
            )
            .ok_or(malformed())?;
        let role_check = |role| {
            let execution = &*self;
            move |structural_type| {
                execution.ternary_int_type(ternary_operation, structural_type, role)
            }
        };
        match ternary_operation {
            Sha256Rounds2 | Sha256HashUpper | Sha256HashLower | Sha256Schedule1 => {
                let state: [u64; 4] =
                    self.packed_input_u64_lanes(first, role_check(PackedArrayRole::Input))?;
                let next: [u64; 4] =
                    self.packed_input_u64_lanes(second, role_check(PackedArrayRole::RightInput))?;
                let addends: [u64; 4] =
                    self.packed_input_u64_lanes(third, role_check(PackedArrayRole::ThirdInput))?;
                let [state, next, addends] =
                    [state, next, addends].map(|words| words.map(|word| word as u32));
                let output = if ternary_operation == Sha256Rounds2 {
                    super::rounds::rounds_two(state, next, addends)
                } else if ternary_operation == Sha256Schedule1 {
                    super::rounds::schedule_accumulate(state, next, addends)
                } else if ternary_operation == Sha256HashUpper {
                    super::rounds::sha256(state, next, &addends).0
                } else {
                    super::rounds::sha256(next, state, &addends).1
                };
                self.publish_unsigned_lanes(result, result_int, 4, output.map(u64::from))
            }
            ExclusiveOr3 | BitClearExclusiveOr => {
                let bytes: [u64; 16] =
                    self.packed_input_u64_lanes(first, role_check(PackedArrayRole::Input))?;
                let middle: [u64; 16] =
                    self.packed_input_u64_lanes(second, role_check(PackedArrayRole::RightInput))?;
                let tail: [u64; 16] =
                    self.packed_input_u64_lanes(third, role_check(PackedArrayRole::ThirdInput))?;
                self.publish_unsigned_lanes(
                    result,
                    result_int,
                    16,
                    (0..16).map(|lane| {
                        let combined = if ternary_operation == ExclusiveOr3 {
                            middle[lane] ^ tail[lane]
                        } else {
                            middle[lane] & !tail[lane]
                        };
                        bytes[lane] ^ combined
                    }),
                )
            }
            TableLookup2U8x16 => {
                let first_table: [u64; 16] =
                    self.packed_input_u64_lanes(first, role_check(PackedArrayRole::Input))?;
                let second_table: [u64; 16] =
                    self.packed_input_u64_lanes(second, role_check(PackedArrayRole::Input))?;
                let indices: [u64; 16] =
                    self.packed_input_u64_lanes(third, role_check(PackedArrayRole::Input))?;
                let output: [u64; 16] = std::array::from_fn(|lane_index| {
                    let index = (indices[lane_index] & 0xff) as usize;
                    if index < 16 {
                        first_table[index] & 0xff
                    } else if index < 32 {
                        second_table[index - 16] & 0xff
                    } else {
                        0
                    }
                });
                self.publish_unsigned_lanes(result, result_int, 16, output)
            }
            MulAddI16x8 | MulSubI16x8 => {
                let first_lanes: [i64; 8] =
                    self.packed_input_i64_lanes(first, role_check(PackedArrayRole::Input))?;
                let second_lanes: [i64; 8] =
                    self.packed_input_i64_lanes(second, role_check(PackedArrayRole::Input))?;
                let third_lanes: [i64; 8] =
                    self.packed_input_i64_lanes(third, role_check(PackedArrayRole::Input))?;
                let is_sub = ternary_operation == MulSubI16x8;
                let output: [i64; 8] = std::array::from_fn(|lane_index| {
                    let product = (first_lanes[lane_index] as i16)
                        .wrapping_mul(second_lanes[lane_index] as i16);
                    let accumulator = third_lanes[lane_index] as i16;
                    i64::from(if is_sub {
                        accumulator.wrapping_sub(product)
                    } else {
                        accumulator.wrapping_add(product)
                    })
                });
                self.publish_signed_lanes(result, result_int, 8, output)
            }
            WidenMulAddU8x8ToU16x8 => {
                let first_lanes: [u64; 8] =
                    self.packed_input_u64_lanes(first, role_check(PackedArrayRole::Input))?;
                let second_lanes: [u64; 8] =
                    self.packed_input_u64_lanes(second, role_check(PackedArrayRole::Input))?;
                let third_lanes: [u64; 8] =
                    self.packed_input_u64_lanes(third, role_check(PackedArrayRole::ThirdInput))?;
                let output: [u64; 8] = std::array::from_fn(|lane_index| {
                    let product = ((first_lanes[lane_index] & 0xff) as u16)
                        * ((second_lanes[lane_index] & 0xff) as u16);
                    u64::from(((third_lanes[lane_index] & 0xffff) as u16).wrapping_add(product))
                });
                self.publish_unsigned_lanes(result, result_int, 8, output)
            }
            UdotAddU8x16ToU32x4 => {
                let first_lanes: [u64; 16] =
                    self.packed_input_u64_lanes(first, role_check(PackedArrayRole::Input))?;
                let second_lanes: [u64; 16] =
                    self.packed_input_u64_lanes(second, role_check(PackedArrayRole::Input))?;
                let third_lanes: [u64; 4] =
                    self.packed_input_u64_lanes(third, role_check(PackedArrayRole::ThirdInput))?;
                let output: [u64; 4] = std::array::from_fn(|group| {
                    let base = group * 4;
                    let sum = (0..4).fold(
                        (third_lanes[group] & 0xffff_ffff) as u32,
                        |accumulator, inner| {
                            accumulator.wrapping_add(
                                ((first_lanes[base + inner] & 0xff) as u32)
                                    * ((second_lanes[base + inner] & 0xff) as u32),
                            )
                        },
                    );
                    u64::from(sum)
                });
                self.publish_unsigned_lanes(result, result_int, 4, output)
            }
            SdotAddI8x16ToI32x4 => self.exec_dot_add_i8::<16, 4>(
                result,
                result_int,
                ternary_operation,
                [first, second, third],
                false,
            ),
            UsdotAddU8I8x16ToI32x4 => self.exec_dot_add_i8::<16, 4>(
                result,
                result_int,
                ternary_operation,
                [first, second, third],
                true,
            ),
            SdotAddI8x32ToI32x8 => self.exec_dot_add_i8::<32, 8>(
                result,
                result_int,
                ternary_operation,
                [first, second, third],
                false,
            ),
            UsdotAddU8I8x32ToI32x8 => self.exec_dot_add_i8::<32, 8>(
                result,
                result_int,
                ternary_operation,
                [first, second, third],
                true,
            ),
            UsdotAddU8I8x64ToI32x16 => self.exec_dot_add_i8::<64, 16>(
                result,
                result_int,
                ternary_operation,
                [first, second, third],
                true,
            ),
        }
    }

    fn exec_dot_add_i8<const BYTE_COUNT: usize, const GROUP_COUNT: usize>(
        &mut self,
        result: &StructuralOperationResult,
        result_int: IntegerType,
        ternary_operation: PackedIntegerTernaryOperation,
        operands: [&StructuralArgument; 3],
        unsigned_first: bool,
    ) -> Result<(), TerminalInterpretError> {
        let [first, second, third] = operands;
        let first_lanes: [i32; BYTE_COUNT] = if unsigned_first {
            self.packed_input_u64_lanes::<BYTE_COUNT>(first, |structural_type| {
                self.ternary_int_type(ternary_operation, structural_type, PackedArrayRole::Input)
            })?
            .map(|lane| i32::from(lane as u8))
        } else {
            self.packed_input_i64_lanes::<BYTE_COUNT>(first, |structural_type| {
                self.ternary_int_type(ternary_operation, structural_type, PackedArrayRole::Input)
            })?
            .map(|lane| i32::from(lane as i8))
        };
        let second_lanes = self
            .packed_input_i64_lanes::<BYTE_COUNT>(second, |structural_type| {
                self.ternary_int_type(
                    ternary_operation,
                    structural_type,
                    PackedArrayRole::RightInput,
                )
            })?
            .map(|lane| i32::from(lane as i8));
        let third_lanes: [i64; GROUP_COUNT] =
            self.packed_input_i64_lanes(third, |structural_type| {
                self.ternary_int_type(
                    ternary_operation,
                    structural_type,
                    PackedArrayRole::ThirdInput,
                )
            })?;
        let output: [i64; GROUP_COUNT] = std::array::from_fn(|group| {
            let base = group * 4;
            let sum = (0..4).fold(third_lanes[group] as i32, |accumulator, inner| {
                accumulator.wrapping_add(first_lanes[base + inner] * second_lanes[base + inner])
            });
            i64::from(sum)
        });
        self.publish_signed_lanes(result, result_int, GROUP_COUNT as u64, output)
    }
}

fn compute_i16x8_unary_lanes(
    unary_operation: PackedIntegerUnaryOperation,
    input: [i16; 8],
) -> Result<[i16; 8], TerminalInterpretError> {
    use PackedIntegerUnaryOperation::*;
    Ok(match unary_operation {
        ShiftRightArithmeticI16x8 {
            count: shift @ 0..=15,
        } => input.map(|lane| lane >> shift),
        ShiftLeftI16x8 {
            count: shift @ 0..=15,
        } => input.map(|lane| ((lane as u16) << shift) as i16),
        ShiftRightLogicalI16x8 {
            count: shift @ 0..=15,
        } => input.map(|lane| ((lane as u16) >> shift) as i16),
        ShiftRightArithmeticI16x8 {
            count: 16..=u8::MAX,
        }
        | ShiftLeftI16x8 {
            count: 16..=u8::MAX,
        }
        | ShiftRightLogicalI16x8 {
            count: 16..=u8::MAX,
        } => return Err(malformed()),
        WidenU8x8ToI16x8 => input,
        NarrowI16x8ToU8x8Saturating => input.map(|lane| i16::from(clamp_i16_to_u8(lane))),
        LoadI16x4ZeroExtend | WidenU8x4ToI16x8 => {
            [input[0], input[1], input[2], input[3], 0, 0, 0, 0]
        }
        WidenDupU8x4ToI16x8 => [
            input[0], input[0], input[1], input[1], input[2], input[2], input[3], input[3],
        ],
        NarrowI16x8ToU8x4Saturating => [
            i16::from(clamp_i16_to_u8(input[0])),
            i16::from(clamp_i16_to_u8(input[1])),
            i16::from(clamp_i16_to_u8(input[2])),
            i16::from(clamp_i16_to_u8(input[3])),
            0,
            0,
            0,
            0,
        ],
        AbsI16x8 => input.map(i16::wrapping_abs),
        ShiftRightArithmeticI32x4 { .. }
        | WidenI16x4ToI32x4
        | NarrowI32x4ToI16x4Saturating
        | Deinterleave3U8x16
        | Interleave3U8x16
        | Deinterleave4U8x16
        | Interleave4U8x16
        | Interleave4U8x8
        | RoundingShiftRightArithmeticI32x4 { .. }
        | WidenLowI16x8ToI32x4
        | WidenHighI16x8ToI32x4
        | MovemaskU8x16
        | MovemaskU32x4
        | MovemaskU64x2
        | ShiftLeftU32x4 { .. }
        | ShiftRightLogicalU32x4 { .. }
        | LoadLeU32x4
        | ShiftLeftU64x2 { .. }
        | ShiftRightLogicalU64x2 { .. }
        | AbsI8x16
        | AbsI32x4
        | ShiftLeftBytesU8x16 { .. }
        | ShiftRightBytesU8x16 { .. }
        | ShuffleU32x4 { .. }
        | ShiftLeftI32x4 { .. }
        | ShiftRightLogicalI32x4 { .. }
        | RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. }
        | ShiftRightArithmeticI16x16 { .. }
        | ShiftRightArithmeticI32x8 { .. }
        | WidenU8x16ToI16x16
        | WidenI16x8ToI32x8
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
        | WidenLowInLanesU8x32ToI16x16
        | WidenHighInLanesU8x32ToI16x16
        | LowHalfU8x32
        | HighHalfU8x32
        | LowHalfI16x16
        | HighHalfI16x16
        | LowHalfI32x8
        | HighHalfI32x8
        | WidenU8x8ToI32x8
        | ShiftRightLogicalI32x8 { .. }
        | BitcastI32x8ToU8x32
        | ShiftLeftI16x16 { .. }
        | ShiftRightLogicalI16x16 { .. }
        | BitcastI16x16ToU8x32
        | BitcastU8x32ToI16x16
        | MovemaskU8x32
        | AbsI8x32
        | BitcastI8x32ToU8x32
        | BitcastU8x32ToI8x32
        | LoadLeI32x8
        | CastU64x2ToU8x16
        | AesMixColumns
        | AesInverseMixColumns
        | CastU8x16ToU64x2 => return Err(malformed()),
    })
}

#[cfg(test)]
pub(super) fn packed_unary_lanes(
    operation: PackedIntegerUnaryOperation,
    input: [i16; 8],
) -> Result<[i16; 8], TerminalInterpretError> {
    compute_i16x8_unary_lanes(operation, input)
}
