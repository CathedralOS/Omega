// Exhaustive packed IEEE-754 floating-point binary (29), unary (30), and ternary (6) SIMD dispatch.

use super::packed_lanes::{
    expect_integer_scalar, half_to_single, ieee_max_num_f32, ieee_max_num_f64, ieee_min_num_f32,
    ieee_min_num_f64, single_to_half,
};
use super::*;
use semantic_vocabulary::{
    PackedFloatBinaryOperation, PackedFloatTernaryOperation, PackedFloatUnaryOperation,
};
use terminal_psi::StructuralOperationResult;
use terminal_semantics::PackedFloatRole;

struct FloatBinaryContext<'exec, 'frame, 'op> {
    execution: &'exec mut TerminalExecution<'frame>,
    result: &'op StructuralOperationResult,
    result_scalar: ScalarType,
    binary_operation: PackedFloatBinaryOperation,
    left: &'op StructuralArgument,
    right: &'op StructuralArgument,
}

impl FloatBinaryContext<'_, '_, '_> {
    fn f32_lanes<const LANE_COUNT: usize>(
        &mut self,
        combine: impl Fn(f32, f32) -> f32,
    ) -> Result<(), TerminalInterpretError> {
        let left_lanes: [f32; LANE_COUNT] =
            self.execution
                .packed_input_f32_lanes(self.left, |structural_type| {
                    self.execution.float_binary_type(
                        self.binary_operation,
                        structural_type,
                        PackedFloatRole::FirstInput,
                    )
                })?;
        let right_lanes: [f32; LANE_COUNT] =
            self.execution
                .packed_input_f32_lanes(self.right, |structural_type| {
                    self.execution.float_binary_type(
                        self.binary_operation,
                        structural_type,
                        PackedFloatRole::SecondInput,
                    )
                })?;
        let output: [f32; LANE_COUNT] =
            std::array::from_fn(|index| combine(left_lanes[index], right_lanes[index]));
        self.execution
            .publish_f32_lanes(self.result, LANE_COUNT as u64, output)
    }

    fn f64_lanes(
        &mut self,
        combine: impl Fn(f64, f64) -> f64,
    ) -> Result<(), TerminalInterpretError> {
        let left_lanes: [f64; 2] =
            self.execution
                .packed_input_f64_lanes(self.left, |structural_type| {
                    self.execution.float_binary_type(
                        self.binary_operation,
                        structural_type,
                        PackedFloatRole::FirstInput,
                    )
                })?;
        let right_lanes: [f64; 2] =
            self.execution
                .packed_input_f64_lanes(self.right, |structural_type| {
                    self.execution.float_binary_type(
                        self.binary_operation,
                        structural_type,
                        PackedFloatRole::SecondInput,
                    )
                })?;
        let output = [
            combine(left_lanes[0], right_lanes[0]),
            combine(left_lanes[1], right_lanes[1]),
        ];
        self.execution.publish_f64_lanes(self.result, 2, output)
    }

    fn cmp_f32<const LANE_COUNT: usize>(
        &mut self,
        predicate: impl Fn(f32, f32) -> bool,
    ) -> Result<(), TerminalInterpretError> {
        let result_int = expect_integer_scalar(self.result_scalar)?;
        let left_lanes: [f32; LANE_COUNT] =
            self.execution
                .packed_input_f32_lanes(self.left, |structural_type| {
                    self.execution.float_binary_type(
                        self.binary_operation,
                        structural_type,
                        PackedFloatRole::FirstInput,
                    )
                })?;
        let right_lanes: [f32; LANE_COUNT] =
            self.execution
                .packed_input_f32_lanes(self.right, |structural_type| {
                    self.execution.float_binary_type(
                        self.binary_operation,
                        structural_type,
                        PackedFloatRole::SecondInput,
                    )
                })?;
        let output: [u64; LANE_COUNT] = std::array::from_fn(|index| {
            if predicate(left_lanes[index], right_lanes[index]) {
                u64::from(u32::MAX)
            } else {
                0
            }
        });
        self.execution
            .publish_unsigned_lanes(self.result, result_int, LANE_COUNT as u64, output)
    }

    fn cmp_f64(
        &mut self,
        predicate: impl Fn(f64, f64) -> bool,
    ) -> Result<(), TerminalInterpretError> {
        let result_int = expect_integer_scalar(self.result_scalar)?;
        let left_lanes: [f64; 2] =
            self.execution
                .packed_input_f64_lanes(self.left, |structural_type| {
                    self.execution.float_binary_type(
                        self.binary_operation,
                        structural_type,
                        PackedFloatRole::FirstInput,
                    )
                })?;
        let right_lanes: [f64; 2] =
            self.execution
                .packed_input_f64_lanes(self.right, |structural_type| {
                    self.execution.float_binary_type(
                        self.binary_operation,
                        structural_type,
                        PackedFloatRole::SecondInput,
                    )
                })?;
        let output = [0, 1].map(|index| {
            if predicate(left_lanes[index], right_lanes[index]) {
                u64::MAX
            } else {
                0
            }
        });
        self.execution
            .publish_unsigned_lanes(self.result, result_int, 2, output)
    }
}

struct FloatUnaryContext<'exec, 'frame, 'op> {
    execution: &'exec mut TerminalExecution<'frame>,
    result: &'op StructuralOperationResult,
    result_scalar: ScalarType,
    unary_operation: PackedFloatUnaryOperation,
    source: &'op StructuralArgument,
}

impl FloatUnaryContext<'_, '_, '_> {
    fn input_f32<const LANE_COUNT: usize>(
        &self,
    ) -> Result<[f32; LANE_COUNT], TerminalInterpretError> {
        self.execution
            .packed_input_f32_lanes(self.source, |structural_type| {
                self.execution.float_unary_type(
                    self.unary_operation,
                    structural_type,
                    PackedFloatRole::FirstInput,
                )
            })
    }

    fn input_f64<const LANE_COUNT: usize>(
        &self,
    ) -> Result<[f64; LANE_COUNT], TerminalInterpretError> {
        self.execution
            .packed_input_f64_lanes(self.source, |structural_type| {
                self.execution.float_unary_type(
                    self.unary_operation,
                    structural_type,
                    PackedFloatRole::FirstInput,
                )
            })
    }

    fn convert_i32_to_f32<const LANE_COUNT: usize>(
        &mut self,
    ) -> Result<(), TerminalInterpretError> {
        let lanes: [i32; LANE_COUNT] =
            self.execution
                .packed_input_i32_lanes(self.source, |structural_type| {
                    self.execution.float_unary_type(
                        self.unary_operation,
                        structural_type,
                        PackedFloatRole::FirstInput,
                    )
                })?;
        self.execution.publish_f32_lanes(
            self.result,
            LANE_COUNT as u64,
            lanes.into_iter().map(|lane| lane as f32),
        )
    }

    fn convert_f32_to_i32_sat<const LANE_COUNT: usize>(
        &mut self,
    ) -> Result<(), TerminalInterpretError> {
        let result_int = expect_integer_scalar(self.result_scalar)?;
        let lanes: [f32; LANE_COUNT] = self.input_f32()?;
        let output = lanes.into_iter().map(|lane| {
            let converted: i32 = if lane.is_nan() {
                0
            } else if lane >= 2_147_483_648.0_f32 {
                i32::MAX
            } else if lane <= -2_147_483_648.0_f32 {
                i32::MIN
            } else {
                lane as i32
            };
            i64::from(converted)
        });
        self.execution
            .publish_signed_lanes(self.result, result_int, LANE_COUNT as u64, output)
    }

    fn convert_f16_to_f32<const LANE_COUNT: usize>(
        &mut self,
    ) -> Result<(), TerminalInterpretError> {
        let lanes: [u64; LANE_COUNT] = self
            .execution
            .packed_input_int_from_float_unary(self.source, self.unary_operation)?;
        self.execution.publish_f32_bits_lanes(
            self.result,
            LANE_COUNT as u64,
            lanes.into_iter().map(|lane| half_to_single(lane as u16)),
        )
    }

    fn convert_f32_to_f16<const LANE_COUNT: usize>(
        &mut self,
    ) -> Result<(), TerminalInterpretError> {
        let result_int = expect_integer_scalar(self.result_scalar)?;
        let lanes: [f32; LANE_COUNT] = self.input_f32()?;
        self.execution.publish_unsigned_lanes(
            self.result,
            result_int,
            LANE_COUNT as u64,
            lanes
                .into_iter()
                .map(|lane| u64::from(single_to_half(lane.to_bits()))),
        )
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn execute_packed_float_binary(
        &mut self,
        operation: &terminal_psi::Operation,
        binary_operation: PackedFloatBinaryOperation,
        left: &StructuralArgument,
        right: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        use PackedFloatBinaryOperation::*;
        let result = self.validate_packed_result(operation)?;
        let result_scalar = self
            .float_binary_type(
                binary_operation,
                result.structural_type,
                PackedFloatRole::Result,
            )
            .ok_or(malformed())?;
        let mut run = FloatBinaryContext {
            execution: self,
            result,
            result_scalar,
            binary_operation,
            left,
            right,
        };
        match binary_operation {
            AddF32x4 => run.f32_lanes::<4>(|left_lane, right_lane| left_lane + right_lane),
            SubF32x4 => run.f32_lanes::<4>(|left_lane, right_lane| left_lane - right_lane),
            MulF32x4 => run.f32_lanes::<4>(|left_lane, right_lane| left_lane * right_lane),
            DivF32x4 => run.f32_lanes::<4>(|left_lane, right_lane| left_lane / right_lane),
            MinF32x4 => run.f32_lanes::<4>(ieee_min_num_f32),
            MaxF32x4 => run.f32_lanes::<4>(ieee_max_num_f32),
            AddF32x8 => run.f32_lanes::<8>(|left_lane, right_lane| left_lane + right_lane),
            SubF32x8 => run.f32_lanes::<8>(|left_lane, right_lane| left_lane - right_lane),
            MulF32x8 => run.f32_lanes::<8>(|left_lane, right_lane| left_lane * right_lane),
            MinF32x8 => run.f32_lanes::<8>(ieee_min_num_f32),
            MaxF32x8 => run.f32_lanes::<8>(ieee_max_num_f32),
            AddF32x16 => run.f32_lanes::<16>(|left_lane, right_lane| left_lane + right_lane),
            MulF32x16 => run.f32_lanes::<16>(|left_lane, right_lane| left_lane * right_lane),
            ConcatPairF32x4ToF32x8 => {
                let left_lanes: [f32; 4] =
                    run.execution
                        .packed_input_f32_lanes(left, |structural_type| {
                            run.execution.float_binary_type(
                                binary_operation,
                                structural_type,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                let right_lanes: [f32; 4] =
                    run.execution
                        .packed_input_f32_lanes(right, |structural_type| {
                            run.execution.float_binary_type(
                                binary_operation,
                                structural_type,
                                PackedFloatRole::SecondInput,
                            )
                        })?;
                run.execution.publish_f32_lanes(
                    result,
                    8,
                    left_lanes.into_iter().chain(right_lanes),
                )
            }
            AddF64x2 => run.f64_lanes(|left_lane, right_lane| left_lane + right_lane),
            SubF64x2 => run.f64_lanes(|left_lane, right_lane| left_lane - right_lane),
            MulF64x2 => run.f64_lanes(|left_lane, right_lane| left_lane * right_lane),
            DivF64x2 => run.f64_lanes(|left_lane, right_lane| left_lane / right_lane),
            MinF64x2 => run.f64_lanes(ieee_min_num_f64),
            MaxF64x2 => run.f64_lanes(ieee_max_num_f64),
            CmpEqF32x4 => run.cmp_f32::<4>(|left_lane, right_lane| left_lane == right_lane),
            CmpLtF32x4 => run.cmp_f32::<4>(|left_lane, right_lane| left_lane < right_lane),
            CmpLeF32x4 => run.cmp_f32::<4>(|left_lane, right_lane| left_lane <= right_lane),
            CmpEqF32x8 => run.cmp_f32::<8>(|left_lane, right_lane| left_lane == right_lane),
            CmpLtF32x8 => run.cmp_f32::<8>(|left_lane, right_lane| left_lane < right_lane),
            CmpLeF32x8 => run.cmp_f32::<8>(|left_lane, right_lane| left_lane <= right_lane),
            CmpEqF64x2 => run.cmp_f64(|left_lane, right_lane| left_lane == right_lane),
            CmpLtF64x2 => run.cmp_f64(|left_lane, right_lane| left_lane < right_lane),
            CmpLeF64x2 => run.cmp_f64(|left_lane, right_lane| left_lane <= right_lane),
        }
    }

    pub(crate) fn execute_packed_float_unary(
        &mut self,
        operation: &terminal_psi::Operation,
        unary_operation: PackedFloatUnaryOperation,
        source: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        use PackedFloatUnaryOperation::*;
        let result = self.validate_packed_result(operation)?;
        let result_scalar = self
            .float_unary_type(
                unary_operation,
                result.structural_type,
                PackedFloatRole::Result,
            )
            .ok_or(malformed())?;
        let mut run = FloatUnaryContext {
            execution: self,
            result,
            result_scalar,
            unary_operation,
            source,
        };
        match unary_operation {
            SplatF32x8 => {
                let lanes: [f32; 1] = run.input_f32()?;
                run.execution.publish_f32_lanes(result, 8, [lanes[0]; 8])
            }
            HsumF32x8 => {
                let lanes: [f32; 8] = run.input_f32()?;
                let partial = [
                    lanes[0] + lanes[4],
                    lanes[1] + lanes[5],
                    lanes[2] + lanes[6],
                    lanes[3] + lanes[7],
                ];
                run.execution.publish_f32_lanes(
                    result,
                    1,
                    [(partial[0] + partial[1]) + (partial[2] + partial[3])],
                )
            }
            HsumF32x4 => {
                let lanes: [f32; 4] = run.input_f32()?;
                run.execution.publish_f32_lanes(
                    result,
                    1,
                    [(lanes[0] + lanes[1]) + (lanes[2] + lanes[3])],
                )
            }
            HminF32x4 => {
                let lanes: [f32; 4] = run.input_f32()?;
                run.execution.publish_f32_lanes(
                    result,
                    1,
                    [ieee_min_num_f32(
                        ieee_min_num_f32(lanes[0], lanes[1]),
                        ieee_min_num_f32(lanes[2], lanes[3]),
                    )],
                )
            }
            HmaxF32x4 => {
                let lanes: [f32; 4] = run.input_f32()?;
                run.execution.publish_f32_lanes(
                    result,
                    1,
                    [ieee_max_num_f32(
                        ieee_max_num_f32(lanes[0], lanes[1]),
                        ieee_max_num_f32(lanes[2], lanes[3]),
                    )],
                )
            }
            HsumF64x2 => {
                let lanes: [f64; 2] = run.input_f64()?;
                run.execution
                    .publish_f64_lanes(result, 1, [lanes[0] + lanes[1]])
            }
            HminF64x2 => {
                let lanes: [f64; 2] = run.input_f64()?;
                run.execution
                    .publish_f64_lanes(result, 1, [ieee_min_num_f64(lanes[0], lanes[1])])
            }
            HmaxF64x2 => {
                let lanes: [f64; 2] = run.input_f64()?;
                run.execution
                    .publish_f64_lanes(result, 1, [ieee_max_num_f64(lanes[0], lanes[1])])
            }
            SqrtF32x4 => {
                let lanes: [f32; 4] = run.input_f32()?;
                run.execution
                    .publish_f32_lanes(result, 4, lanes.into_iter().map(f32::sqrt))
            }
            SqrtF64x2 => {
                let lanes: [f64; 2] = run.input_f64()?;
                run.execution
                    .publish_f64_lanes(result, 2, lanes.into_iter().map(f64::sqrt))
            }
            AbsF32x4 => {
                let lanes: [f32; 4] = run.input_f32()?;
                run.execution.publish_f32_bits_lanes(
                    result,
                    4,
                    lanes.into_iter().map(|lane| lane.to_bits() & 0x7fff_ffff),
                )
            }
            NegF32x4 => {
                let lanes: [f32; 4] = run.input_f32()?;
                run.execution.publish_f32_bits_lanes(
                    result,
                    4,
                    lanes.into_iter().map(|lane| lane.to_bits() ^ 0x8000_0000),
                )
            }
            NegF32x8 => {
                let lanes: [f32; 8] = run.input_f32()?;
                run.execution.publish_f32_bits_lanes(
                    result,
                    8,
                    lanes.into_iter().map(|lane| lane.to_bits() ^ 0x8000_0000),
                )
            }
            AbsF64x2 => {
                let lanes: [f64; 2] = run.input_f64()?;
                run.execution.publish_f64_bits_lanes(
                    result,
                    2,
                    lanes
                        .into_iter()
                        .map(|lane| lane.to_bits() & 0x7fff_ffff_ffff_ffff),
                )
            }
            NegF64x2 => {
                let lanes: [f64; 2] = run.input_f64()?;
                run.execution.publish_f64_bits_lanes(
                    result,
                    2,
                    lanes
                        .into_iter()
                        .map(|lane| lane.to_bits() ^ 0x8000_0000_0000_0000),
                )
            }
            LowHalfF32x8 => {
                let lanes: [f32; 8] = run.input_f32()?;
                run.execution
                    .publish_f32_lanes(result, 4, lanes[0..4].iter().copied())
            }
            HighHalfF32x8 => {
                let lanes: [f32; 8] = run.input_f32()?;
                run.execution
                    .publish_f32_lanes(result, 4, lanes[4..8].iter().copied())
            }
            ShuffleF32x4 { control } => {
                let lanes: [f32; 4] = run.input_f32()?;
                let output: [f32; 4] = std::array::from_fn(|lane_index| {
                    lanes[usize::from((control >> (lane_index * 2)) & 3)]
                });
                run.execution.publish_f32_lanes(result, 4, output)
            }
            ConvertI32x4ToF32x4 => run.convert_i32_to_f32::<4>(),
            ConvertI32x8ToF32x8 => run.convert_i32_to_f32::<8>(),
            ConvertF32x4ToI32x4Saturating => run.convert_f32_to_i32_sat::<4>(),
            ConvertF32x8ToI32x8Saturating => run.convert_f32_to_i32_sat::<8>(),
            ConvertF16x4ToF32x4 => run.convert_f16_to_f32::<4>(),
            ConvertF16x8ToF32x8 => run.convert_f16_to_f32::<8>(),
            ConvertF32x4ToF16x4 => run.convert_f32_to_f16::<4>(),
            ConvertF32x8ToF16x8 => run.convert_f32_to_f16::<8>(),
            LoadLeF32x4 => {
                let bytes: [u64; 16] = run
                    .execution
                    .packed_input_int_from_float_unary(source, unary_operation)?;
                let output: [u32; 4] = std::array::from_fn(|byte_index| {
                    u32::from_le_bytes(std::array::from_fn(|offset| {
                        bytes[byte_index * 4 + offset] as u8
                    }))
                });
                run.execution.publish_f32_bits_lanes(result, 4, output)
            }
            StoreLeF32x4 => {
                let result_int = expect_integer_scalar(result_scalar)?;
                let lanes: [f32; 4] = run.input_f32()?;
                let output: [u64; 16] = std::array::from_fn(|byte_index| {
                    u64::from(lanes[byte_index / 4].to_bits().to_le_bytes()[byte_index % 4])
                });
                run.execution
                    .publish_unsigned_lanes(result, result_int, 16, output)
            }
            LoadLeF64x2 => {
                let bytes: [u64; 16] = run
                    .execution
                    .packed_input_int_from_float_unary(source, unary_operation)?;
                let output: [u64; 2] = std::array::from_fn(|byte_index| {
                    u64::from_le_bytes(std::array::from_fn(|offset| {
                        bytes[byte_index * 8 + offset] as u8
                    }))
                });
                run.execution.publish_f64_bits_lanes(result, 2, output)
            }
            StoreLeF64x2 => {
                let result_int = expect_integer_scalar(result_scalar)?;
                let lanes: [f64; 2] = run.input_f64()?;
                let output: [u64; 16] = std::array::from_fn(|byte_index| {
                    u64::from(lanes[byte_index / 8].to_bits().to_le_bytes()[byte_index % 8])
                });
                run.execution
                    .publish_unsigned_lanes(result, result_int, 16, output)
            }
        }
    }

    pub(crate) fn execute_packed_float_ternary(
        &mut self,
        operation: &terminal_psi::Operation,
        ternary_operation: PackedFloatTernaryOperation,
        first_operand: &StructuralArgument,
        second_operand: &StructuralArgument,
        third_operand: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        use PackedFloatTernaryOperation::*;
        let result = self.validate_packed_result(operation)?;
        self.float_ternary_type(
            ternary_operation,
            result.structural_type,
            PackedFloatRole::Result,
        )
        .ok_or(malformed())?;
        let role_check = |role| {
            let execution = &*self;
            move |structural_type| {
                execution.float_ternary_type(ternary_operation, structural_type, role)
            }
        };
        match ternary_operation {
            // `FmaF32x4` and `FmaF64x2` compute `first * second + third`.
            FmaF32x4 => {
                let first: [f32; 4] = self.packed_input_f32_lanes(
                    first_operand,
                    role_check(PackedFloatRole::FirstInput),
                )?;
                let second: [f32; 4] = self.packed_input_f32_lanes(
                    second_operand,
                    role_check(PackedFloatRole::SecondInput),
                )?;
                let third: [f32; 4] = self.packed_input_f32_lanes(
                    third_operand,
                    role_check(PackedFloatRole::ThirdInput),
                )?;
                self.publish_f32_lanes(
                    result,
                    4,
                    std::array::from_fn::<f32, 4, _>(|lane_index| {
                        first[lane_index].mul_add(second[lane_index], third[lane_index])
                    }),
                )
            }
            FmaF64x2 => {
                let first: [f64; 2] = self.packed_input_f64_lanes(
                    first_operand,
                    role_check(PackedFloatRole::FirstInput),
                )?;
                let second: [f64; 2] = self.packed_input_f64_lanes(
                    second_operand,
                    role_check(PackedFloatRole::SecondInput),
                )?;
                let third: [f64; 2] = self.packed_input_f64_lanes(
                    third_operand,
                    role_check(PackedFloatRole::ThirdInput),
                )?;
                self.publish_f64_lanes(
                    result,
                    2,
                    std::array::from_fn::<f64, 2, _>(|lane_index| {
                        first[lane_index].mul_add(second[lane_index], third[lane_index])
                    }),
                )
            }
            // `FmaF32x8` and `FmaF32x16` keep the accumulator in `first`: `second * third + first`.
            FmaF32x8 => self.exec_fma_acc_first_f32::<8>(
                result,
                ternary_operation,
                first_operand,
                second_operand,
                third_operand,
            ),
            FmaF32x16 => self.exec_fma_acc_first_f32::<16>(
                result,
                ternary_operation,
                first_operand,
                second_operand,
                third_operand,
            ),
            BitSelectF32x4 => self.exec_bit_select_f32::<4>(
                result,
                ternary_operation,
                first_operand,
                second_operand,
                third_operand,
            ),
            BitSelectF32x8 => self.exec_bit_select_f32::<8>(
                result,
                ternary_operation,
                first_operand,
                second_operand,
                third_operand,
            ),
        }
    }

    fn exec_fma_acc_first_f32<const LANE_COUNT: usize>(
        &mut self,
        result: &StructuralOperationResult,
        ternary_operation: PackedFloatTernaryOperation,
        accumulator: &StructuralArgument,
        left: &StructuralArgument,
        right: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        let acc_lanes: [f32; LANE_COUNT] =
            self.packed_input_f32_lanes(accumulator, |structural_type| {
                self.float_ternary_type(
                    ternary_operation,
                    structural_type,
                    PackedFloatRole::FirstInput,
                )
            })?;
        let left_lanes: [f32; LANE_COUNT] =
            self.packed_input_f32_lanes(left, |structural_type| {
                self.float_ternary_type(
                    ternary_operation,
                    structural_type,
                    PackedFloatRole::SecondInput,
                )
            })?;
        let right_lanes: [f32; LANE_COUNT] =
            self.packed_input_f32_lanes(right, |structural_type| {
                self.float_ternary_type(
                    ternary_operation,
                    structural_type,
                    PackedFloatRole::ThirdInput,
                )
            })?;
        let output: [f32; LANE_COUNT] = std::array::from_fn(|lane_index| {
            left_lanes[lane_index].mul_add(right_lanes[lane_index], acc_lanes[lane_index])
        });
        self.publish_f32_lanes(result, LANE_COUNT as u64, output)
    }

    fn exec_bit_select_f32<const LANE_COUNT: usize>(
        &mut self,
        result: &StructuralOperationResult,
        ternary_operation: PackedFloatTernaryOperation,
        mask_operand: &StructuralArgument,
        true_operand: &StructuralArgument,
        false_operand: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        let mask_lanes: [u32; LANE_COUNT] =
            self.packed_input_u32_lanes(mask_operand, |structural_type| {
                self.float_ternary_type(
                    ternary_operation,
                    structural_type,
                    PackedFloatRole::FirstInput,
                )
            })?;
        let true_lanes: [f32; LANE_COUNT] =
            self.packed_input_f32_lanes(true_operand, |structural_type| {
                self.float_ternary_type(
                    ternary_operation,
                    structural_type,
                    PackedFloatRole::SecondInput,
                )
            })?;
        let false_lanes: [f32; LANE_COUNT] =
            self.packed_input_f32_lanes(false_operand, |structural_type| {
                self.float_ternary_type(
                    ternary_operation,
                    structural_type,
                    PackedFloatRole::ThirdInput,
                )
            })?;
        let output: [u32; LANE_COUNT] = std::array::from_fn(|lane_index| {
            (true_lanes[lane_index].to_bits() & mask_lanes[lane_index])
                | (false_lanes[lane_index].to_bits() & !mask_lanes[lane_index])
        });
        self.publish_f32_bits_lanes(result, LANE_COUNT as u64, output)
    }
}
