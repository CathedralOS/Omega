// Shared operand validation, lane decoding, streaming publication, and pure
// scalar/IEEE-754 helpers for packed SIMD execution.

use super::*;
use semantic_vocabulary::{
    IeeeFloatValue, IntegerSign, IntegerType, IntegerValue, PackedFloatBinaryOperation,
    PackedFloatTernaryOperation, PackedFloatUnaryOperation, PackedIntegerBinaryOperation,
    PackedIntegerTernaryOperation, PackedIntegerUnaryOperation,
};
use terminal_psi::StructuralOperationResult;
use terminal_semantics::{PackedArrayRole, PackedFloatRole};

pub(super) fn expect_integer_scalar(
    scalar_type: ScalarType,
) -> Result<IntegerType, TerminalInterpretError> {
    match scalar_type {
        ScalarType::Integer(integer_type) => Ok(integer_type),
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
        | ScalarType::BooleanBits(_)
        | ScalarType::IeeeFloat(_)
        | ScalarType::Callable(_) => Err(malformed()),
    }
}

impl TerminalExecution<'_> {
    pub(super) fn validate_packed_result<'operation>(
        &self,
        operation: &'operation terminal_psi::Operation,
    ) -> Result<&'operation StructuralOperationResult, TerminalInterpretError> {
        let result = operation.result.structural().ok_or(malformed())?;
        if !result.is_unrestricted_plain()
            || !result.additional_input_qualifications.is_empty()
            || !result.qualification_establishments.is_empty()
            || self.structural_values.contains_key(&result.place)
            || self.scalar_array_values.contains_key(&result.place)
        {
            return Err(malformed());
        }
        Ok(result)
    }

    fn resolve_packed_input_type(
        &self,
        source: &StructuralArgument,
    ) -> Result<StructuralTypeId, TerminalInterpretError> {
        if source.access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        let root_type = self.live_structural_type(source.place)?;
        crate::engine::custody::resolve_structural_path_type(
            &self.structural_types(),
            root_type,
            &source.path,
        )
    }

    pub(super) fn packed_input_lanes<const LANE_COUNT: usize>(
        &self,
        source: &StructuralArgument,
        valid_type: impl FnOnce(StructuralTypeId) -> Option<IntegerType>,
    ) -> Result<[i16; LANE_COUNT], TerminalInterpretError> {
        let source_type = self.resolve_packed_input_type(source)?;
        let integer_type = valid_type(source_type).ok_or(malformed())?;
        let mut lanes = [0_i16; LANE_COUNT];
        // Keep `expected_len: None` so 4-element inputs zero-pad into `[i16; 8]`.
        self.visit_scalar_array_elements(source, source_type, None, |lane_index, element| {
            let lane = lanes.get_mut(lane_index).ok_or(malformed())?;
            let TerminalScalarValue::Integer { scalar_type, value } = element else {
                return Err(malformed());
            };
            if scalar_type != integer_type {
                return Err(malformed());
            }
            *lane = match (integer_type.sign(), value) {
                (IntegerSign::Signed, IntegerValue::Signed(signed_value)) => {
                    i16::try_from(signed_value).map_err(|_| malformed())?
                }
                (IntegerSign::Unsigned, IntegerValue::Unsigned(unsigned_value)) => {
                    i16::from(u8::try_from(unsigned_value).map_err(|_| malformed())?)
                }
                (IntegerSign::Signed, IntegerValue::Unsigned(_))
                | (IntegerSign::Unsigned, IntegerValue::Signed(_)) => return Err(malformed()),
            };
            Ok(())
        })?;
        Ok(lanes)
    }

    pub(super) fn packed_input_u64_lanes<const LANE_COUNT: usize>(
        &self,
        source: &StructuralArgument,
        valid_type: impl FnOnce(StructuralTypeId) -> Option<IntegerType>,
    ) -> Result<[u64; LANE_COUNT], TerminalInterpretError> {
        let source_type = self.resolve_packed_input_type(source)?;
        let integer_type = valid_type(source_type).ok_or(malformed())?;
        let mut lanes = [0_u64; LANE_COUNT];
        self.visit_scalar_array_elements(
            source,
            source_type,
            Some(LANE_COUNT),
            |lane_index, element| {
                let TerminalScalarValue::Integer { scalar_type, value } = element else {
                    return Err(malformed());
                };
                if scalar_type != integer_type {
                    return Err(malformed());
                }
                let IntegerValue::Unsigned(unsigned_value) = value else {
                    return Err(malformed());
                };
                lanes[lane_index] = u64::try_from(unsigned_value).map_err(|_| malformed())?;
                Ok(())
            },
        )?;
        Ok(lanes)
    }

    pub(super) fn packed_input_i64_lanes<const LANE_COUNT: usize>(
        &self,
        source: &StructuralArgument,
        valid_type: impl FnOnce(StructuralTypeId) -> Option<IntegerType>,
    ) -> Result<[i64; LANE_COUNT], TerminalInterpretError> {
        let source_type = self.resolve_packed_input_type(source)?;
        let integer_type = valid_type(source_type).ok_or(malformed())?;
        let mut lanes = [0_i64; LANE_COUNT];
        self.visit_scalar_array_elements(
            source,
            source_type,
            Some(LANE_COUNT),
            |lane_index, element| {
                let TerminalScalarValue::Integer { scalar_type, value } = element else {
                    return Err(malformed());
                };
                if scalar_type != integer_type {
                    return Err(malformed());
                }
                let IntegerValue::Signed(signed_value) = value else {
                    return Err(malformed());
                };
                lanes[lane_index] = i64::try_from(signed_value).map_err(|_| malformed())?;
                Ok(())
            },
        )?;
        Ok(lanes)
    }

    pub(super) fn packed_input_u32_lanes<const LANE_COUNT: usize>(
        &self,
        source: &StructuralArgument,
        valid_type: impl FnOnce(StructuralTypeId) -> Option<ScalarType>,
    ) -> Result<[u32; LANE_COUNT], TerminalInterpretError> {
        let source_type = self.resolve_packed_input_type(source)?;
        let integer_type = expect_integer_scalar(valid_type(source_type).ok_or(malformed())?)?;
        let mut lanes = [0_u32; LANE_COUNT];
        self.visit_scalar_array_elements(
            source,
            source_type,
            Some(LANE_COUNT),
            |lane_index, element| {
                let TerminalScalarValue::Integer { scalar_type, value } = element else {
                    return Err(malformed());
                };
                if scalar_type != integer_type {
                    return Err(malformed());
                }
                let IntegerValue::Unsigned(unsigned_value) = value else {
                    return Err(malformed());
                };
                lanes[lane_index] = u32::try_from(unsigned_value).map_err(|_| malformed())?;
                Ok(())
            },
        )?;
        Ok(lanes)
    }

    pub(super) fn packed_input_i32_lanes<const LANE_COUNT: usize>(
        &self,
        source: &StructuralArgument,
        valid_type: impl FnOnce(StructuralTypeId) -> Option<ScalarType>,
    ) -> Result<[i32; LANE_COUNT], TerminalInterpretError> {
        let source_type = self.resolve_packed_input_type(source)?;
        let integer_type = expect_integer_scalar(valid_type(source_type).ok_or(malformed())?)?;
        let mut lanes = [0_i32; LANE_COUNT];
        self.visit_scalar_array_elements(
            source,
            source_type,
            Some(LANE_COUNT),
            |lane_index, element| {
                let TerminalScalarValue::Integer { scalar_type, value } = element else {
                    return Err(malformed());
                };
                if scalar_type != integer_type {
                    return Err(malformed());
                }
                let IntegerValue::Signed(signed_value) = value else {
                    return Err(malformed());
                };
                lanes[lane_index] = i32::try_from(signed_value).map_err(|_| malformed())?;
                Ok(())
            },
        )?;
        Ok(lanes)
    }

    pub(super) fn packed_input_f32_lanes<const LANE_COUNT: usize>(
        &self,
        source: &StructuralArgument,
        valid_type: impl FnOnce(StructuralTypeId) -> Option<ScalarType>,
    ) -> Result<[f32; LANE_COUNT], TerminalInterpretError> {
        let source_type = self.resolve_packed_input_type(source)?;
        valid_type(source_type).ok_or(malformed())?;
        let mut lanes = [0.0_f32; LANE_COUNT];
        self.visit_scalar_array_elements(
            source,
            source_type,
            Some(LANE_COUNT),
            |lane_index, element| {
                let TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(bits)) = element else {
                    return Err(malformed());
                };
                lanes[lane_index] = f32::from_bits(bits);
                Ok(())
            },
        )?;
        Ok(lanes)
    }

    pub(super) fn packed_input_f64_lanes<const LANE_COUNT: usize>(
        &self,
        source: &StructuralArgument,
        valid_type: impl FnOnce(StructuralTypeId) -> Option<ScalarType>,
    ) -> Result<[f64; LANE_COUNT], TerminalInterpretError> {
        let source_type = self.resolve_packed_input_type(source)?;
        valid_type(source_type).ok_or(malformed())?;
        let mut lanes = [0.0_f64; LANE_COUNT];
        self.visit_scalar_array_elements(
            source,
            source_type,
            Some(LANE_COUNT),
            |lane_index, element| {
                let TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(bits)) = element else {
                    return Err(malformed());
                };
                lanes[lane_index] = f64::from_bits(bits);
                Ok(())
            },
        )?;
        Ok(lanes)
    }

    pub(super) fn packed_input_int_from_float_unary<const LANE_COUNT: usize>(
        &self,
        source: &StructuralArgument,
        unary_operation: PackedFloatUnaryOperation,
    ) -> Result<[u64; LANE_COUNT], TerminalInterpretError> {
        self.packed_input_u64_lanes(source, |structural_type| {
            expect_integer_scalar(self.float_unary_type(
                unary_operation,
                structural_type,
                PackedFloatRole::FirstInput,
            )?)
            .ok()
        })
    }

    pub(super) fn publish_unsigned_lanes(
        &mut self,
        result: &StructuralOperationResult,
        scalar_type: IntegerType,
        lane_count: u64,
        lanes: impl IntoIterator<Item = u64>,
    ) -> Result<(), TerminalInterpretError> {
        self.publish_packed_scalar_array(
            result.place,
            result.structural_type,
            lane_count,
            lanes.into_iter().map(|lane_value| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type,
                    value: IntegerValue::Unsigned(u128::from(lane_value)),
                })
            }),
        )
    }

    pub(super) fn publish_signed_lanes(
        &mut self,
        result: &StructuralOperationResult,
        scalar_type: IntegerType,
        lane_count: u64,
        lanes: impl IntoIterator<Item = i64>,
    ) -> Result<(), TerminalInterpretError> {
        self.publish_packed_scalar_array(
            result.place,
            result.structural_type,
            lane_count,
            lanes.into_iter().map(|lane_value| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type,
                    value: IntegerValue::Signed(i128::from(lane_value)),
                })
            }),
        )
    }

    pub(super) fn publish_f32_bits_lanes(
        &mut self,
        result: &StructuralOperationResult,
        lane_count: u64,
        lanes: impl IntoIterator<Item = u32>,
    ) -> Result<(), TerminalInterpretError> {
        self.publish_packed_scalar_array(
            result.place,
            result.structural_type,
            lane_count,
            lanes.into_iter().map(|bits| {
                Ok(TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(
                    bits,
                )))
            }),
        )
    }

    pub(super) fn publish_f32_lanes(
        &mut self,
        result: &StructuralOperationResult,
        lane_count: u64,
        lanes: impl IntoIterator<Item = f32>,
    ) -> Result<(), TerminalInterpretError> {
        self.publish_f32_bits_lanes(result, lane_count, lanes.into_iter().map(f32::to_bits))
    }

    pub(super) fn publish_f64_bits_lanes(
        &mut self,
        result: &StructuralOperationResult,
        lane_count: u64,
        lanes: impl IntoIterator<Item = u64>,
    ) -> Result<(), TerminalInterpretError> {
        self.publish_packed_scalar_array(
            result.place,
            result.structural_type,
            lane_count,
            lanes.into_iter().map(|bits| {
                Ok(TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(
                    bits,
                )))
            }),
        )
    }

    pub(super) fn publish_f64_lanes(
        &mut self,
        result: &StructuralOperationResult,
        lane_count: u64,
        lanes: impl IntoIterator<Item = f64>,
    ) -> Result<(), TerminalInterpretError> {
        self.publish_f64_bits_lanes(result, lane_count, lanes.into_iter().map(f64::to_bits))
    }

    pub(super) fn binary_int_type(
        &self,
        binary_operation: PackedIntegerBinaryOperation,
        structural_type: StructuralTypeId,
        role: PackedArrayRole,
    ) -> Option<IntegerType> {
        terminal_semantics::packed_integer_array_type(
            self.structural_types(),
            structural_type,
            binary_operation,
            role,
        )
    }

    pub(super) fn unary_int_type(
        &self,
        unary_operation: PackedIntegerUnaryOperation,
        structural_type: StructuralTypeId,
        role: PackedArrayRole,
    ) -> Option<IntegerType> {
        terminal_semantics::packed_integer_unary_array_type(
            self.structural_types(),
            structural_type,
            unary_operation,
            role,
        )
    }

    pub(super) fn ternary_int_type(
        &self,
        ternary_operation: PackedIntegerTernaryOperation,
        structural_type: StructuralTypeId,
        role: PackedArrayRole,
    ) -> Option<IntegerType> {
        terminal_semantics::packed_integer_ternary_array_type(
            self.structural_types(),
            structural_type,
            ternary_operation,
            role,
        )
    }

    pub(super) fn float_binary_type(
        &self,
        binary_operation: PackedFloatBinaryOperation,
        structural_type: StructuralTypeId,
        role: PackedFloatRole,
    ) -> Option<ScalarType> {
        terminal_semantics::packed_float_binary_operand_type(
            self.structural_types(),
            structural_type,
            binary_operation,
            role,
        )
    }

    pub(super) fn float_unary_type(
        &self,
        unary_operation: PackedFloatUnaryOperation,
        structural_type: StructuralTypeId,
        role: PackedFloatRole,
    ) -> Option<ScalarType> {
        terminal_semantics::packed_float_unary_operand_type(
            self.structural_types(),
            structural_type,
            unary_operation,
            role,
        )
    }

    pub(super) fn float_ternary_type(
        &self,
        ternary_operation: PackedFloatTernaryOperation,
        structural_type: StructuralTypeId,
        role: PackedFloatRole,
    ) -> Option<ScalarType> {
        terminal_semantics::packed_float_ternary_operand_type(
            self.structural_types(),
            structural_type,
            ternary_operation,
            role,
        )
    }
}

pub(super) fn clmul64(left: u64, right: u64) -> u128 {
    let mut product = 0_u128;
    let left_wide = u128::from(left);
    for bit_index in 0..64 {
        if ((right >> bit_index) & 1) != 0 {
            product ^= left_wide << bit_index;
        }
    }
    product
}

pub(super) fn avg_u8(left: u8, right: u8) -> u8 {
    ((u16::from(left) + u16::from(right) + 1) >> 1) as u8
}

pub(super) fn avg_u16(left: u16, right: u16) -> u16 {
    ((u32::from(left) + u32::from(right) + 1) >> 1) as u16
}

pub(super) fn mul_high_i16(left: i16, right: i16) -> i16 {
    ((i32::from(left) * i32::from(right)) >> 16) as i16
}

pub(super) fn mul_high_u16(left: u16, right: u16) -> u16 {
    ((u32::from(left) * u32::from(right)) >> 16) as u16
}

pub(super) fn mul_high_round_scale_i16(left: i16, right: i16) -> i16 {
    let scaled = (((i32::from(left) * i32::from(right)) >> 14) + 1) >> 1;
    scaled.clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16
}

pub(super) fn abs_diff_i16(left: i16, right: i16) -> i16 {
    (i32::from(left) - i32::from(right)).unsigned_abs() as u16 as i16
}

pub(super) fn clamp_i32_to_i16(value: i32) -> i16 {
    value.clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16
}

pub(super) fn clamp_i16_to_u8(value: i16) -> u8 {
    value.clamp(0, 255) as u8
}

pub(super) fn shuffle_i16x8(
    left: [i16; 8],
    right: [i16; 8],
    lane_selectors: [u8; 8],
) -> Result<[i16; 8], TerminalInterpretError> {
    let inputs = [left, right];
    let mut shuffled = [0_i16; 8];
    for (output_lane, selector) in shuffled.iter_mut().zip(lane_selectors.map(usize::from)) {
        *output_lane = inputs.get(selector / 8).ok_or(malformed())?[selector % 8];
    }
    Ok(shuffled)
}

pub(super) fn shift_lanes_i16(left_value: i16, right_value: i16) -> i16 {
    let shift_amount = (right_value as u16 as u8) as i8;
    if shift_amount >= 0 {
        if shift_amount >= 16 {
            0
        } else {
            ((left_value as u16) << shift_amount) as i16
        }
    } else {
        let right_shift = -(shift_amount as i32);
        if right_shift >= 16 {
            left_value >> 15
        } else {
            left_value >> right_shift
        }
    }
}

pub(super) fn shift_lanes_u16(left_value: u16, right_value: i16) -> u16 {
    let shift_amount = (right_value as u16 as u8) as i8;
    if shift_amount >= 0 {
        if shift_amount >= 16 {
            0
        } else {
            left_value << shift_amount
        }
    } else {
        let right_shift = -(shift_amount as i32);
        if right_shift >= 16 {
            0
        } else {
            left_value >> right_shift
        }
    }
}

pub(super) fn unpack_interleave_lanes<const LANE_COUNT: usize, Element: Copy + Default>(
    left_lanes: &[Element; LANE_COUNT],
    right_lanes: &[Element; LANE_COUNT],
    half_len: usize,
    group_len: usize,
    high_half: bool,
) -> [Element; LANE_COUNT] {
    let mut output_lanes = [Element::default(); LANE_COUNT];
    let mut write_index = 0;
    let start_offset = if high_half { half_len / 2 } else { 0 };
    let mut lane_base = 0;
    while lane_base < LANE_COUNT {
        let mut group_offset = start_offset;
        while group_offset < start_offset + half_len / 2 {
            for element_offset in 0..group_len {
                output_lanes[write_index] = left_lanes[lane_base + group_offset + element_offset];
                write_index += 1;
            }
            for element_offset in 0..group_len {
                output_lanes[write_index] = right_lanes[lane_base + group_offset + element_offset];
                write_index += 1;
            }
            group_offset += group_len;
        }
        lane_base += half_len;
    }
    output_lanes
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
