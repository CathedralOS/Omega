// Packed floating-point lane decoding and execution for scalar arrays.

use super::*;

impl TerminalExecution<'_> {
    pub(super) fn packed_input_lanes<const N: usize>(
        &self,
        source: &StructuralArgument,
        valid_type: impl FnOnce(StructuralTypeId) -> Option<semantic_vocabulary::IntegerType>,
    ) -> Result<[i16; N], TerminalInterpretError> {
        if source.access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        let root = self.live_structural_type(source.place)?;
        let source_type = crate::engine::custody::resolve_structural_path_type(
            &self.structural_types(),
            root,
            &source.path,
        )?;
        let integer = valid_type(source_type).ok_or(malformed())?;
        let mut lanes = [0_i16; N];
        self.visit_scalar_array_elements(source, source_type, None, |lane_index, value| {
            let lane = lanes.get_mut(lane_index).ok_or(malformed())?;
            let TerminalScalarValue::Integer { scalar_type, value } = value else {
                return Err(malformed());
            };
            if scalar_type != integer {
                return Err(malformed());
            }
            *lane = match (integer.sign(), value) {
                (
                    semantic_vocabulary::IntegerSign::Signed,
                    semantic_vocabulary::IntegerValue::Signed(value),
                ) => i16::try_from(value).map_err(|_| malformed())?,
                (
                    semantic_vocabulary::IntegerSign::Unsigned,
                    semantic_vocabulary::IntegerValue::Unsigned(value),
                ) => i16::from(u8::try_from(value).map_err(|_| malformed())?),
                _ => return Err(malformed()),
            };
            Ok(())
        })?;
        Ok(lanes)
    }

    pub(super) fn packed_input_u64_lanes<const N: usize>(
        &self,
        source: &StructuralArgument,
        valid_type: impl FnOnce(StructuralTypeId) -> Option<semantic_vocabulary::IntegerType>,
    ) -> Result<[u64; N], TerminalInterpretError> {
        if source.access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        let root = self.live_structural_type(source.place)?;
        let source_type = crate::engine::custody::resolve_structural_path_type(
            &self.structural_types(),
            root,
            &source.path,
        )?;
        let integer = valid_type(source_type).ok_or(malformed())?;
        let mut lanes = [0_u64; N];
        self.visit_scalar_array_elements(source, source_type, Some(N), |lane_index, value| {
            let TerminalScalarValue::Integer { scalar_type, value } = value else {
                return Err(malformed());
            };
            if scalar_type != integer {
                return Err(malformed());
            }
            let semantic_vocabulary::IntegerValue::Unsigned(v) = value else {
                return Err(malformed());
            };
            lanes[lane_index] = u64::try_from(v).map_err(|_| malformed())?;
            Ok(())
        })?;
        Ok(lanes)
    }

    pub(super) fn packed_input_f32_vec(
        &self,
        source: &StructuralArgument,
        expected_len: usize,
        valid_type: impl FnOnce(StructuralTypeId) -> Option<semantic_vocabulary::ScalarType>,
    ) -> Result<Vec<f32>, TerminalInterpretError> {
        if source.access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        let root = self.live_structural_type(source.place)?;
        let source_type = crate::engine::custody::resolve_structural_path_type(
            &self.structural_types(),
            root,
            &source.path,
        )?;
        valid_type(source_type).ok_or(malformed())?;
        let mut lanes = Vec::with_capacity(expected_len);
        self.visit_scalar_array_elements(
            source,
            source_type,
            Some(expected_len),
            |_, value| {
                let TerminalScalarValue::IeeeFloat(
                    semantic_vocabulary::IeeeFloatValue::Binary32(bits),
                ) = value
                else {
                    return Err(malformed());
                };
                lanes.push(f32::from_bits(bits));
                Ok(())
            },
        )?;
        Ok(lanes)
    }

    pub(super) fn packed_input_f32_lanes(
        &self,
        source: &StructuralArgument,
    ) -> Result<[f32; 4], TerminalInterpretError> {
        if source.access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        let root = self.live_structural_type(source.place)?;
        let source_type = crate::engine::custody::resolve_structural_path_type(
            &self.structural_types(),
            root,
            &source.path,
        )?;
        terminal_semantics::packed_float_array_type(self.structural_types(), source_type)
            .ok_or(malformed())?;
        let mut lanes = [0.0_f32; 4];
        self.visit_scalar_array_elements(source, source_type, Some(4), |lane_index, value| {
            let TerminalScalarValue::IeeeFloat(semantic_vocabulary::IeeeFloatValue::Binary32(bits)) =
                value
            else {
                return Err(malformed());
            };
            lanes[lane_index] = f32::from_bits(bits);
            Ok(())
        })?;
        Ok(lanes)
    }

    pub(super) fn packed_input_f64_lanes(
        &self,
        source: &StructuralArgument,
        valid_type: impl FnOnce(StructuralTypeId) -> Option<semantic_vocabulary::ScalarType>,
    ) -> Result<[f64; 2], TerminalInterpretError> {
        if source.access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        let root = self.live_structural_type(source.place)?;
        let source_type = crate::engine::custody::resolve_structural_path_type(
            &self.structural_types(),
            root,
            &source.path,
        )?;
        valid_type(source_type).ok_or(malformed())?;
        let mut lanes = [0.0_f64; 2];
        self.visit_scalar_array_elements(source, source_type, Some(2), |lane_index, value| {
            let TerminalScalarValue::IeeeFloat(semantic_vocabulary::IeeeFloatValue::Binary64(bits)) =
                value
            else {
                return Err(malformed());
            };
            lanes[lane_index] = f64::from_bits(bits);
            Ok(())
        })?;
        Ok(lanes)
    }

    pub(super) fn packed_input_i64_lanes<const N: usize>(
        &self,
        source: &StructuralArgument,
        valid_type: impl FnOnce(StructuralTypeId) -> Option<semantic_vocabulary::IntegerType>,
    ) -> Result<[i64; N], TerminalInterpretError> {
        if source.access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        let root = self.live_structural_type(source.place)?;
        let source_type = crate::engine::custody::resolve_structural_path_type(
            &self.structural_types(),
            root,
            &source.path,
        )?;
        let integer = valid_type(source_type).ok_or(malformed())?;
        let mut lanes = [0_i64; N];
        self.visit_scalar_array_elements(source, source_type, Some(N), |lane_index, value| {
            let TerminalScalarValue::Integer { scalar_type, value } = value else {
                return Err(malformed());
            };
            if scalar_type != integer {
                return Err(malformed());
            }
            let semantic_vocabulary::IntegerValue::Signed(v) = value else {
                return Err(malformed());
            };
            lanes[lane_index] = i64::try_from(v).map_err(|_| malformed())?;
            Ok(())
        })?;
        Ok(lanes)
    }

    pub(crate) fn execute_packed_float(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<(), TerminalInterpretError> {
        use semantic_vocabulary::{
            PackedFloatBinaryOperation, PackedFloatTernaryOperation, PackedFloatUnaryOperation,
        };
        use terminal_psi::OperationKind;
        use terminal_semantics::PackedFloatRole;
        let result = operation.result.structural().ok_or(malformed())?;
        if !result.is_unrestricted_plain()
            || !result.additional_input_qualifications.is_empty()
            || !result.qualification_establishments.is_empty()
            || self.structural_values.contains_key(&result.place)
            || self.scalar_array_values.contains_key(&result.place)
        {
            return Err(malformed());
        }
        if let OperationKind::PackedFloatBinary {
            operation:
                op @ (PackedFloatBinaryOperation::AddF64x2
                | PackedFloatBinaryOperation::SubF64x2
                | PackedFloatBinaryOperation::MulF64x2
                | PackedFloatBinaryOperation::DivF64x2
                | PackedFloatBinaryOperation::MinF64x2
                | PackedFloatBinaryOperation::MaxF64x2),
            left,
            right,
        } = &operation.kind
        {
            terminal_semantics::packed_float_binary_operand_type(
                self.structural_types(),
                result.structural_type,
                *op,
                PackedFloatRole::Result,
            )
            .ok_or(malformed())?;
            let l = self.packed_input_f64_lanes(left, |ty| {
                terminal_semantics::packed_float_binary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::FirstInput,
                )
            })?;
            let r = self.packed_input_f64_lanes(right, |ty| {
                terminal_semantics::packed_float_binary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::SecondInput,
                )
            })?;
            let out_vals = [0usize, 1].map(|i| match op {
                PackedFloatBinaryOperation::AddF64x2 => l[i] + r[i],
                PackedFloatBinaryOperation::SubF64x2 => l[i] - r[i],
                PackedFloatBinaryOperation::MulF64x2 => l[i] * r[i],
                PackedFloatBinaryOperation::DivF64x2 => l[i] / r[i],
                PackedFloatBinaryOperation::MinF64x2 => ieee_min_num_f64(l[i], r[i]),
                PackedFloatBinaryOperation::MaxF64x2 => ieee_max_num_f64(l[i], r[i]),
                PackedFloatBinaryOperation::AddF32x4
                | PackedFloatBinaryOperation::SubF32x4
                | PackedFloatBinaryOperation::MulF32x4
                | PackedFloatBinaryOperation::AddF32x8
                | PackedFloatBinaryOperation::AddF32x16
                | PackedFloatBinaryOperation::SubF32x8
                | PackedFloatBinaryOperation::MulF32x8
                | PackedFloatBinaryOperation::MulF32x16
                | PackedFloatBinaryOperation::DivF32x4
                | PackedFloatBinaryOperation::CmpEqF32x4
                | PackedFloatBinaryOperation::CmpLtF32x4
                | PackedFloatBinaryOperation::CmpLeF32x4
                | PackedFloatBinaryOperation::CmpEqF64x2
                | PackedFloatBinaryOperation::CmpLtF64x2
                | PackedFloatBinaryOperation::CmpLeF64x2
                | PackedFloatBinaryOperation::MinF32x4
                | PackedFloatBinaryOperation::MaxF32x4
                | PackedFloatBinaryOperation::MinF32x8
                | PackedFloatBinaryOperation::MaxF32x8
                | PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8
                | PackedFloatBinaryOperation::CmpEqF32x8
                | PackedFloatBinaryOperation::CmpLtF32x8
                | PackedFloatBinaryOperation::CmpLeF32x8 => unreachable!(),
            });
            let elements = out_vals.into_iter().map(|v| {
                Ok(TerminalScalarValue::IeeeFloat(
                    semantic_vocabulary::IeeeFloatValue::Binary64(v.to_bits()),
                ))
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                2,
                elements,
            );
        }
        if let OperationKind::PackedFloatBinary {
            operation:
                op @ (PackedFloatBinaryOperation::CmpEqF32x4
                | PackedFloatBinaryOperation::CmpLtF32x4
                | PackedFloatBinaryOperation::CmpLeF32x4
                | PackedFloatBinaryOperation::CmpEqF32x8
                | PackedFloatBinaryOperation::CmpLtF32x8
                | PackedFloatBinaryOperation::CmpLeF32x8),
            left,
            right,
        } = &operation.kind
        {
            let lane_count = if matches!(
                op,
                PackedFloatBinaryOperation::CmpEqF32x8
                    | PackedFloatBinaryOperation::CmpLtF32x8
                    | PackedFloatBinaryOperation::CmpLeF32x8
            ) {
                8
            } else {
                4
            };
            let ScalarType::Integer(result_int) =
                terminal_semantics::packed_float_binary_operand_type(
                    self.structural_types(),
                    result.structural_type,
                    *op,
                    PackedFloatRole::Result,
                )
                .ok_or(malformed())?
            else {
                return Err(malformed());
            };
            let l = self.packed_input_f32_vec(left, lane_count, |ty| {
                terminal_semantics::packed_float_binary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::FirstInput,
                )
            })?;
            let r = self.packed_input_f32_vec(right, lane_count, |ty| {
                terminal_semantics::packed_float_binary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::SecondInput,
                )
            })?;
            let elements = (0..lane_count).map(|i| {
                let matched = match op {
                    PackedFloatBinaryOperation::CmpEqF32x4
                    | PackedFloatBinaryOperation::CmpEqF32x8 => l[i] == r[i],
                    PackedFloatBinaryOperation::CmpLtF32x4
                    | PackedFloatBinaryOperation::CmpLtF32x8 => l[i] < r[i],
                    PackedFloatBinaryOperation::CmpLeF32x4
                    | PackedFloatBinaryOperation::CmpLeF32x8 => l[i] <= r[i],
                    PackedFloatBinaryOperation::AddF32x4
                    | PackedFloatBinaryOperation::SubF32x4
                    | PackedFloatBinaryOperation::MulF32x4
                    | PackedFloatBinaryOperation::AddF32x8
                    | PackedFloatBinaryOperation::AddF32x16
                    | PackedFloatBinaryOperation::SubF32x8
                    | PackedFloatBinaryOperation::MulF32x8
                    | PackedFloatBinaryOperation::MulF32x16
                    | PackedFloatBinaryOperation::DivF32x4
                    | PackedFloatBinaryOperation::AddF64x2
                    | PackedFloatBinaryOperation::SubF64x2
                    | PackedFloatBinaryOperation::MulF64x2
                    | PackedFloatBinaryOperation::DivF64x2
                    | PackedFloatBinaryOperation::CmpEqF64x2
                    | PackedFloatBinaryOperation::CmpLtF64x2
                    | PackedFloatBinaryOperation::CmpLeF64x2
                    | PackedFloatBinaryOperation::MinF32x4
                    | PackedFloatBinaryOperation::MaxF32x4
                    | PackedFloatBinaryOperation::MinF64x2
                    | PackedFloatBinaryOperation::MaxF64x2
                    | PackedFloatBinaryOperation::MinF32x8
                    | PackedFloatBinaryOperation::MaxF32x8
                    | PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8 => unreachable!(),
                };
                let bits = if matched { u128::from(u32::MAX) } else { 0 };
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(bits),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                lane_count as u64,
                elements,
            );
        }
        if let OperationKind::PackedFloatBinary {
            operation:
                op @ (PackedFloatBinaryOperation::CmpEqF64x2
                | PackedFloatBinaryOperation::CmpLtF64x2
                | PackedFloatBinaryOperation::CmpLeF64x2),
            left,
            right,
        } = &operation.kind
        {
            let ScalarType::Integer(result_int) =
                terminal_semantics::packed_float_binary_operand_type(
                    self.structural_types(),
                    result.structural_type,
                    *op,
                    PackedFloatRole::Result,
                )
                .ok_or(malformed())?
            else {
                return Err(malformed());
            };
            let l = self.packed_input_f64_lanes(left, |ty| {
                terminal_semantics::packed_float_binary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::FirstInput,
                )
            })?;
            let r = self.packed_input_f64_lanes(right, |ty| {
                terminal_semantics::packed_float_binary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::SecondInput,
                )
            })?;
            let elements = (0..2).map(|i| {
                let matched = match op {
                    PackedFloatBinaryOperation::CmpEqF64x2 => l[i] == r[i],
                    PackedFloatBinaryOperation::CmpLtF64x2 => l[i] < r[i],
                    PackedFloatBinaryOperation::CmpLeF64x2 => l[i] <= r[i],
                    PackedFloatBinaryOperation::AddF32x4
                    | PackedFloatBinaryOperation::SubF32x4
                    | PackedFloatBinaryOperation::MulF32x4
                    | PackedFloatBinaryOperation::AddF32x8
                    | PackedFloatBinaryOperation::AddF32x16
                    | PackedFloatBinaryOperation::SubF32x8
                    | PackedFloatBinaryOperation::MulF32x8
                    | PackedFloatBinaryOperation::MulF32x16
                    | PackedFloatBinaryOperation::DivF32x4
                    | PackedFloatBinaryOperation::AddF64x2
                    | PackedFloatBinaryOperation::SubF64x2
                    | PackedFloatBinaryOperation::MulF64x2
                    | PackedFloatBinaryOperation::DivF64x2
                    | PackedFloatBinaryOperation::CmpEqF32x4
                    | PackedFloatBinaryOperation::CmpLtF32x4
                    | PackedFloatBinaryOperation::CmpLeF32x4
                    | PackedFloatBinaryOperation::MinF32x4
                    | PackedFloatBinaryOperation::MaxF32x4
                    | PackedFloatBinaryOperation::MinF64x2
                    | PackedFloatBinaryOperation::MaxF64x2
                    | PackedFloatBinaryOperation::MinF32x8
                    | PackedFloatBinaryOperation::MaxF32x8
                    | PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8
                    | PackedFloatBinaryOperation::CmpEqF32x8
                    | PackedFloatBinaryOperation::CmpLtF32x8
                    | PackedFloatBinaryOperation::CmpLeF32x8 => unreachable!(),
                };
                let bits = if matched { u128::from(u64::MAX) } else { 0 };
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(bits),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                2,
                elements,
            );
        }
        if let Some(outcome) = self.try_execute_packed_wave_z2_float(result, &operation.kind) {
            return outcome;
        }
        if let OperationKind::PackedFloatUnary {
            operation:
                op @ (PackedFloatUnaryOperation::ConvertF32x4ToI32x4Saturating
                | PackedFloatUnaryOperation::ConvertF32x8ToI32x8Saturating),
            source,
        } = &operation.kind
        {
            let lanes = if matches!(op, PackedFloatUnaryOperation::ConvertF32x8ToI32x8Saturating) {
                8
            } else {
                4
            };
            let ScalarType::Integer(result_int) =
                terminal_semantics::packed_float_unary_operand_type(
                    self.structural_types(),
                    result.structural_type,
                    *op,
                    PackedFloatRole::Result,
                )
                .ok_or(malformed())?
            else {
                return Err(malformed());
            };
            let s = self.packed_input_f32_vec(source, lanes, |ty| {
                terminal_semantics::packed_float_unary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::FirstInput,
                )
            })?;
            let elements = (0..lanes).map(|i| {
                let v = s[i];
                let lane: i32 = if v.is_nan() {
                    0
                } else if v >= 2_147_483_648.0_f32 {
                    i32::MAX
                } else if v <= -2_147_483_648.0_f32 {
                    i32::MIN
                } else {
                    v as i32
                };
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Signed(i128::from(lane)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                lanes as u64,
                elements,
            );
        }
        if let OperationKind::PackedFloatUnary {
            operation: op @ PackedFloatUnaryOperation::SqrtF64x2,
            source,
        } = &operation.kind
        {
            terminal_semantics::packed_float_unary_operand_type(
                self.structural_types(),
                result.structural_type,
                *op,
                PackedFloatRole::Result,
            )
            .ok_or(malformed())?;
            let s = self.packed_input_f64_lanes(source, |ty| {
                terminal_semantics::packed_float_unary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::FirstInput,
                )
            })?;
            let out_vals = [s[0].sqrt(), s[1].sqrt()];
            let elements = out_vals.into_iter().map(|v| {
                Ok(TerminalScalarValue::IeeeFloat(
                    semantic_vocabulary::IeeeFloatValue::Binary64(v.to_bits()),
                ))
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                2,
                elements,
            );
        }
        if let OperationKind::PackedFloatTernary {
            operation: op @ PackedFloatTernaryOperation::FmaF64x2,
            a,
            b,
            c,
        } = &operation.kind
        {
            terminal_semantics::packed_float_ternary_operand_type(
                self.structural_types(),
                result.structural_type,
                *op,
                PackedFloatRole::Result,
            )
            .ok_or(malformed())?;
            let va = self.packed_input_f64_lanes(a, |ty| {
                terminal_semantics::packed_float_ternary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::FirstInput,
                )
            })?;
            let vb = self.packed_input_f64_lanes(b, |ty| {
                terminal_semantics::packed_float_ternary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::SecondInput,
                )
            })?;
            let vc = self.packed_input_f64_lanes(c, |ty| {
                terminal_semantics::packed_float_ternary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::ThirdInput,
                )
            })?;
            let out_vals = [va[0].mul_add(vb[0], vc[0]), va[1].mul_add(vb[1], vc[1])];
            let elements = out_vals.into_iter().map(|v| {
                Ok(TerminalScalarValue::IeeeFloat(
                    semantic_vocabulary::IeeeFloatValue::Binary64(v.to_bits()),
                ))
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                2,
                elements,
            );
        }
        let out_vals: Vec<f32> = match &operation.kind {
            OperationKind::PackedFloatBinary {
                operation: op,
                left,
                right,
            } => {
                terminal_semantics::packed_float_binary_operand_type(
                    self.structural_types(),
                    result.structural_type,
                    *op,
                    PackedFloatRole::Result,
                )
                .ok_or(malformed())?;
                match op {
                    PackedFloatBinaryOperation::AddF64x2
                    | PackedFloatBinaryOperation::SubF64x2
                    | PackedFloatBinaryOperation::MulF64x2
                    | PackedFloatBinaryOperation::DivF64x2
                    | PackedFloatBinaryOperation::CmpEqF32x4
                    | PackedFloatBinaryOperation::CmpLtF32x4
                    | PackedFloatBinaryOperation::CmpLeF32x4
                    | PackedFloatBinaryOperation::CmpEqF64x2
                    | PackedFloatBinaryOperation::CmpLtF64x2
                    | PackedFloatBinaryOperation::CmpLeF64x2
                    | PackedFloatBinaryOperation::MinF64x2
                    | PackedFloatBinaryOperation::MaxF64x2 => unreachable!(),
                    PackedFloatBinaryOperation::AddF32x4
                    | PackedFloatBinaryOperation::SubF32x4
                    | PackedFloatBinaryOperation::MulF32x4
                    | PackedFloatBinaryOperation::DivF32x4
                    | PackedFloatBinaryOperation::MinF32x4
                    | PackedFloatBinaryOperation::MaxF32x4 => {
                        let l = self.packed_input_f32_lanes(left)?;
                        let r = self.packed_input_f32_lanes(right)?;
                        let mut out = Vec::with_capacity(4);
                        for i in 0..4 {
                            out.push(match op {
                                PackedFloatBinaryOperation::AddF32x4 => l[i] + r[i],
                                PackedFloatBinaryOperation::SubF32x4 => l[i] - r[i],
                                PackedFloatBinaryOperation::MulF32x4 => l[i] * r[i],
                                PackedFloatBinaryOperation::DivF32x4 => l[i] / r[i],
                                PackedFloatBinaryOperation::MinF32x4 => {
                                    ieee_min_num_f32(l[i], r[i])
                                }
                                PackedFloatBinaryOperation::MaxF32x4 => {
                                    ieee_max_num_f32(l[i], r[i])
                                }
                                PackedFloatBinaryOperation::AddF32x8
                                | PackedFloatBinaryOperation::AddF32x16
                                | PackedFloatBinaryOperation::SubF32x8
                                | PackedFloatBinaryOperation::MulF32x8
                                | PackedFloatBinaryOperation::MulF32x16
                                | PackedFloatBinaryOperation::AddF64x2
                                | PackedFloatBinaryOperation::SubF64x2
                                | PackedFloatBinaryOperation::MulF64x2
                                | PackedFloatBinaryOperation::DivF64x2
                                | PackedFloatBinaryOperation::CmpEqF32x4
                                | PackedFloatBinaryOperation::CmpLtF32x4
                                | PackedFloatBinaryOperation::CmpLeF32x4
                                | PackedFloatBinaryOperation::CmpEqF64x2
                                | PackedFloatBinaryOperation::CmpLtF64x2
                                | PackedFloatBinaryOperation::CmpLeF64x2
                                | PackedFloatBinaryOperation::MinF64x2
                                | PackedFloatBinaryOperation::MaxF64x2
                                | PackedFloatBinaryOperation::MinF32x8
                                | PackedFloatBinaryOperation::MaxF32x8
                                | PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8
                                | PackedFloatBinaryOperation::CmpEqF32x8
                                | PackedFloatBinaryOperation::CmpLtF32x8
                                | PackedFloatBinaryOperation::CmpLeF32x8 => unreachable!(),
                            });
                        }
                        out
                    }
                    PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8 => {
                        let left_lanes = self.packed_input_f32_vec(left, 4, |ty| {
                            terminal_semantics::packed_float_binary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        let right_lanes = self.packed_input_f32_vec(right, 4, |ty| {
                            terminal_semantics::packed_float_binary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::SecondInput,
                            )
                        })?;
                        let mut result_lanes = Vec::with_capacity(8);
                        result_lanes.extend_from_slice(&left_lanes);
                        result_lanes.extend_from_slice(&right_lanes);
                        result_lanes
                    }
                    PackedFloatBinaryOperation::AddF32x16
                    | PackedFloatBinaryOperation::MulF32x16
                    | PackedFloatBinaryOperation::AddF32x8
                    | PackedFloatBinaryOperation::SubF32x8
                    | PackedFloatBinaryOperation::MulF32x8
                    | PackedFloatBinaryOperation::MinF32x8
                    | PackedFloatBinaryOperation::MaxF32x8 => {
                        let lane_count = if matches!(
                            op,
                            PackedFloatBinaryOperation::AddF32x16
                                | PackedFloatBinaryOperation::MulF32x16
                        ) {
                            16
                        } else {
                            8
                        };
                        let left_lanes = self.packed_input_f32_vec(left, lane_count, |ty| {
                            terminal_semantics::packed_float_binary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        let right_lanes = self.packed_input_f32_vec(right, lane_count, |ty| {
                            terminal_semantics::packed_float_binary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::SecondInput,
                            )
                        })?;
                        let mut result_lanes = Vec::with_capacity(lane_count);
                        for lane_index in 0..lane_count {
                            result_lanes.push(match op {
                                PackedFloatBinaryOperation::AddF32x16
                                | PackedFloatBinaryOperation::AddF32x8 => {
                                    left_lanes[lane_index] + right_lanes[lane_index]
                                }
                                PackedFloatBinaryOperation::SubF32x8 => {
                                    left_lanes[lane_index] - right_lanes[lane_index]
                                }
                                PackedFloatBinaryOperation::MulF32x16
                                | PackedFloatBinaryOperation::MulF32x8 => {
                                    left_lanes[lane_index] * right_lanes[lane_index]
                                }
                                PackedFloatBinaryOperation::MinF32x8 => ieee_min_num_f32(
                                    left_lanes[lane_index],
                                    right_lanes[lane_index],
                                ),
                                PackedFloatBinaryOperation::MaxF32x8 => ieee_max_num_f32(
                                    left_lanes[lane_index],
                                    right_lanes[lane_index],
                                ),
                                PackedFloatBinaryOperation::AddF32x4
                                | PackedFloatBinaryOperation::SubF32x4
                                | PackedFloatBinaryOperation::MulF32x4
                                | PackedFloatBinaryOperation::DivF32x4
                                | PackedFloatBinaryOperation::AddF64x2
                                | PackedFloatBinaryOperation::SubF64x2
                                | PackedFloatBinaryOperation::MulF64x2
                                | PackedFloatBinaryOperation::DivF64x2
                                | PackedFloatBinaryOperation::CmpEqF32x4
                                | PackedFloatBinaryOperation::CmpLtF32x4
                                | PackedFloatBinaryOperation::CmpLeF32x4
                                | PackedFloatBinaryOperation::CmpEqF64x2
                                | PackedFloatBinaryOperation::CmpLtF64x2
                                | PackedFloatBinaryOperation::CmpLeF64x2
                                | PackedFloatBinaryOperation::MinF32x4
                                | PackedFloatBinaryOperation::MaxF32x4
                                | PackedFloatBinaryOperation::MinF64x2
                                | PackedFloatBinaryOperation::MaxF64x2
                                | PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8
                                | PackedFloatBinaryOperation::CmpEqF32x8
                                | PackedFloatBinaryOperation::CmpLtF32x8
                                | PackedFloatBinaryOperation::CmpLeF32x8 => unreachable!(),
                            });
                        }
                        result_lanes
                    }
                    PackedFloatBinaryOperation::CmpEqF32x8
                    | PackedFloatBinaryOperation::CmpLtF32x8
                    | PackedFloatBinaryOperation::CmpLeF32x8 => return Err(malformed()),
                }
            }
            OperationKind::PackedFloatUnary {
                operation: op,
                source,
            } => {
                terminal_semantics::packed_float_unary_operand_type(
                    self.structural_types(),
                    result.structural_type,
                    *op,
                    PackedFloatRole::Result,
                )
                .ok_or(malformed())?;
                match op {
                    PackedFloatUnaryOperation::SplatF32x8 => {
                        let x = self.packed_input_f32_vec(source, 1, |ty| {
                            terminal_semantics::packed_float_unary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        vec![x[0]; 8]
                    }
                    PackedFloatUnaryOperation::HsumF32x8 => {
                        let a = self.packed_input_f32_vec(source, 8, |ty| {
                            terminal_semantics::packed_float_unary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        let s = [a[0] + a[4], a[1] + a[5], a[2] + a[6], a[3] + a[7]];
                        vec![(s[0] + s[1]) + (s[2] + s[3])]
                    }
                    PackedFloatUnaryOperation::SqrtF32x4 => {
                        let a = self.packed_input_f32_vec(source, 4, |ty| {
                            terminal_semantics::packed_float_unary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        vec![a[0].sqrt(), a[1].sqrt(), a[2].sqrt(), a[3].sqrt()]
                    }
                    PackedFloatUnaryOperation::NegF32x4 | PackedFloatUnaryOperation::NegF32x8 => {
                        let lanes = if matches!(op, PackedFloatUnaryOperation::NegF32x8) {
                            8
                        } else {
                            4
                        };
                        let a = self.packed_input_f32_vec(source, lanes, |ty| {
                            terminal_semantics::packed_float_unary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        a.into_iter()
                            .map(|lane| f32::from_bits(lane.to_bits() ^ 0x8000_0000))
                            .collect()
                    }
                    PackedFloatUnaryOperation::LowHalfF32x8 => {
                        let a = self.packed_input_f32_vec(source, 8, |ty| {
                            terminal_semantics::packed_float_unary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        a[0..4].to_vec()
                    }
                    PackedFloatUnaryOperation::HighHalfF32x8 => {
                        let a = self.packed_input_f32_vec(source, 8, |ty| {
                            terminal_semantics::packed_float_unary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        a[4..8].to_vec()
                    }
                    PackedFloatUnaryOperation::ShuffleF32x4 { control } => {
                        let a = self.packed_input_f32_vec(source, 4, |ty| {
                            terminal_semantics::packed_float_unary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        vec![
                            a[usize::from(control & 3)],
                            a[usize::from((control >> 2) & 3)],
                            a[usize::from((control >> 4) & 3)],
                            a[usize::from((control >> 6) & 3)],
                        ]
                    }
                    PackedFloatUnaryOperation::ConvertI32x4ToF32x4
                    | PackedFloatUnaryOperation::ConvertI32x8ToF32x8 => {
                        let lanes = if matches!(op, PackedFloatUnaryOperation::ConvertI32x8ToF32x8)
                        {
                            8
                        } else {
                            4
                        };
                        if source.access != StructuralAccess::SharedBorrow {
                            return Err(malformed());
                        }
                        let root = self.live_structural_type(source.place)?;
                        let source_type = crate::engine::custody::resolve_structural_path_type(
                            &self.structural_types(),
                            root,
                            &source.path,
                        )?;
                        let Some(ScalarType::Integer(integer)) =
                            terminal_semantics::packed_float_unary_operand_type(
                                self.structural_types(),
                                source_type,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        else {
                            return Err(malformed());
                        };
                        let mut out = Vec::with_capacity(lanes);
                        self.visit_scalar_array_elements(
                            source,
                            source_type,
                            Some(lanes),
                            |_, value| {
                                let TerminalScalarValue::Integer {
                                    scalar_type,
                                    value: semantic_vocabulary::IntegerValue::Signed(raw),
                                } = value
                                else {
                                    return Err(malformed());
                                };
                                if scalar_type != integer {
                                    return Err(malformed());
                                }
                                let lane = i32::try_from(raw).map_err(|_| malformed())?;
                                out.push(lane as f32);
                                Ok(())
                            },
                        )?;
                        out
                    }
                    PackedFloatUnaryOperation::SqrtF64x2
                    | PackedFloatUnaryOperation::ConvertF32x4ToI32x4Saturating
                    | PackedFloatUnaryOperation::ConvertF32x8ToI32x8Saturating
                    | PackedFloatUnaryOperation::ConvertF16x4ToF32x4
                    | PackedFloatUnaryOperation::ConvertF32x4ToF16x4
                    | PackedFloatUnaryOperation::ConvertF16x8ToF32x8
                    | PackedFloatUnaryOperation::ConvertF32x8ToF16x8
                    | PackedFloatUnaryOperation::AbsF32x4
                    | PackedFloatUnaryOperation::AbsF64x2
                    | PackedFloatUnaryOperation::NegF64x2
                    | PackedFloatUnaryOperation::HsumF32x4
                    | PackedFloatUnaryOperation::HminF32x4
                    | PackedFloatUnaryOperation::HmaxF32x4
                    | PackedFloatUnaryOperation::HsumF64x2
                    | PackedFloatUnaryOperation::HminF64x2
                    | PackedFloatUnaryOperation::HmaxF64x2
                    | PackedFloatUnaryOperation::LoadLeF32x4
                    | PackedFloatUnaryOperation::StoreLeF32x4
                    | PackedFloatUnaryOperation::LoadLeF64x2
                    | PackedFloatUnaryOperation::StoreLeF64x2 => unreachable!(),
                }
            }
            OperationKind::PackedFloatTernary {
                operation: op,
                a,
                b,
                c,
            } => {
                terminal_semantics::packed_float_ternary_operand_type(
                    self.structural_types(),
                    result.structural_type,
                    *op,
                    PackedFloatRole::Result,
                )
                .ok_or(malformed())?;
                match op {
                    PackedFloatTernaryOperation::FmaF32x4 => {
                        let va = self.packed_input_f32_lanes(a)?;
                        let vb = self.packed_input_f32_lanes(b)?;
                        let vc = self.packed_input_f32_lanes(c)?;
                        let mut out = Vec::with_capacity(4);
                        for i in 0..4 {
                            out.push(va[i].mul_add(vb[i], vc[i]));
                        }
                        out
                    }
                    PackedFloatTernaryOperation::FmaF32x8
                    | PackedFloatTernaryOperation::FmaF32x16 => {
                        let lane_count = if *op == PackedFloatTernaryOperation::FmaF32x16 {
                            16
                        } else {
                            8
                        };
                        let accumulator_lanes = self.packed_input_f32_vec(a, lane_count, |ty| {
                            terminal_semantics::packed_float_ternary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        let left_lanes = self.packed_input_f32_vec(b, lane_count, |ty| {
                            terminal_semantics::packed_float_ternary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::SecondInput,
                            )
                        })?;
                        let right_lanes = self.packed_input_f32_vec(c, lane_count, |ty| {
                            terminal_semantics::packed_float_ternary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::ThirdInput,
                            )
                        })?;
                        let mut result_lanes = Vec::with_capacity(lane_count);
                        for lane_index in 0..lane_count {
                            result_lanes.push(
                                left_lanes[lane_index].mul_add(
                                    right_lanes[lane_index],
                                    accumulator_lanes[lane_index],
                                ),
                            );
                        }
                        result_lanes
                    }
                    PackedFloatTernaryOperation::BitSelectF32x4
                    | PackedFloatTernaryOperation::BitSelectF32x8 => {
                        let lane_count =
                            if matches!(op, PackedFloatTernaryOperation::BitSelectF32x8) {
                                8
                            } else {
                                4
                            };
                        if a.access != StructuralAccess::SharedBorrow {
                            return Err(malformed());
                        }
                        let root = self.live_structural_type(a.place)?;
                        let mask_type = crate::engine::custody::resolve_structural_path_type(
                            &self.structural_types(),
                            root,
                            &a.path,
                        )?;
                        let Some(ScalarType::Integer(integer)) =
                            terminal_semantics::packed_float_ternary_operand_type(
                                self.structural_types(),
                                mask_type,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        else {
                            return Err(malformed());
                        };
                        let mut mask_bits = vec![0u32; lane_count];
                        self.visit_scalar_array_elements(
                            a,
                            mask_type,
                            Some(lane_count),
                            |lane_index, value| {
                                let TerminalScalarValue::Integer {
                                    scalar_type,
                                    value: semantic_vocabulary::IntegerValue::Unsigned(raw),
                                } = value
                                else {
                                    return Err(malformed());
                                };
                                if scalar_type != integer {
                                    return Err(malformed());
                                }
                                mask_bits[lane_index] =
                                    u32::try_from(raw).map_err(|_| malformed())?;
                                Ok(())
                            },
                        )?;
                        let vt = self.packed_input_f32_vec(b, lane_count, |ty| {
                            terminal_semantics::packed_float_ternary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::SecondInput,
                            )
                        })?;
                        let vf = self.packed_input_f32_vec(c, lane_count, |ty| {
                            terminal_semantics::packed_float_ternary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::ThirdInput,
                            )
                        })?;
                        let mut out = Vec::with_capacity(lane_count);
                        for i in 0..lane_count {
                            let m = mask_bits[i];
                            let bits = (vt[i].to_bits() & m) | (vf[i].to_bits() & !m);
                            out.push(f32::from_bits(bits));
                        }
                        out
                    }
                    PackedFloatTernaryOperation::FmaF64x2 => return Err(malformed()),
                }
            }
            OperationKind::CpuSupports { .. }
            | OperationKind::ActivateTaskRegister { .. }
            | OperationKind::PackedIntegerUnary { .. }
            | OperationKind::PackedIntegerBinary { .. }
            | OperationKind::PackedIntegerTernary { .. }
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
        let out_len = out_vals.len() as u64;
        let elements = out_vals.into_iter().map(|v| {
            Ok(TerminalScalarValue::IeeeFloat(
                semantic_vocabulary::IeeeFloatValue::Binary32(v.to_bits()),
            ))
        });
        self.publish_packed_scalar_array(result.place, result.structural_type, out_len, elements)
    }
}
