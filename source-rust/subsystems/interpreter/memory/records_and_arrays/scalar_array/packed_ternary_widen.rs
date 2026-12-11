use super::TerminalScalarArrayValue;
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
        op: PackedIntegerTernaryOperation,
        a: &StructuralArgument,
        b: &StructuralArgument,
        c: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        let types = self.structural_types();
        let result_int = terminal_semantics::packed_integer_ternary_array_type(
            types,
            result.structural_type,
            op,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_integer_ternary_array_type(
                types,
                ty,
                op,
                PackedArrayRole::Input,
            )
        };
        match op {
            PackedIntegerTernaryOperation::TableLookup2U8x16 => {
                let first_table: [u64; 16] = self.packed_input_u64_lanes(a, input_check)?;
                let second_table: [u64; 16] = self.packed_input_u64_lanes(b, input_check)?;
                let lookup_indices: [u64; 16] = self.packed_input_u64_lanes(c, input_check)?;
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
                let snapshot = TerminalScalarArrayValue::collect(
                    result.structural_type,
                    Vec::new(),
                    16,
                    elements,
                    self.account.as_ref(),
                )?;
                self.scalar_array_values.publish(result.place, snapshot)
            }
            PackedIntegerTernaryOperation::MulAddI16x8
            | PackedIntegerTernaryOperation::MulSubI16x8 => {
                let av: [i64; 8] = self.packed_input_i64_lanes(a, input_check)?;
                let bv: [i64; 8] = self.packed_input_i64_lanes(b, input_check)?;
                let cv: [i64; 8] = self.packed_input_i64_lanes(c, input_check)?;
                let is_sub = matches!(op, PackedIntegerTernaryOperation::MulSubI16x8);
                let elements = (0..8).map(|i| {
                    let prod = (av[i] as i16).wrapping_mul(bv[i] as i16);
                    let acc = cv[i] as i16;
                    let v = if is_sub {
                        acc.wrapping_sub(prod)
                    } else {
                        acc.wrapping_add(prod)
                    };
                    Ok(TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(v)),
                    })
                });
                let snapshot = TerminalScalarArrayValue::collect(
                    result.structural_type,
                    Vec::new(),
                    8,
                    elements,
                    self.account.as_ref(),
                )?;
                self.scalar_array_values.publish(result.place, snapshot)
            }
            PackedIntegerTernaryOperation::WidenMulAddU8x8ToU16x8 => {
                let third_check = |ty| {
                    terminal_semantics::packed_integer_ternary_array_type(
                        types,
                        ty,
                        op,
                        PackedArrayRole::ThirdInput,
                    )
                };
                let av: [u64; 8] = self.packed_input_u64_lanes(a, input_check)?;
                let bv: [u64; 8] = self.packed_input_u64_lanes(b, input_check)?;
                let cv: [u64; 8] = self.packed_input_u64_lanes(c, third_check)?;
                let elements = (0..8).map(|i| {
                    let prod = ((av[i] & 0xff) as u16) * ((bv[i] & 0xff) as u16);
                    let acc = (cv[i] & 0xffff) as u16;
                    let v = acc.wrapping_add(prod);
                    Ok(TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(v)),
                    })
                });
                let snapshot = TerminalScalarArrayValue::collect(
                    result.structural_type,
                    Vec::new(),
                    8,
                    elements,
                    self.account.as_ref(),
                )?;
                self.scalar_array_values.publish(result.place, snapshot)
            }
            PackedIntegerTernaryOperation::UdotAddU8x16ToU32x4 => {
                let third_check = |ty| {
                    terminal_semantics::packed_integer_ternary_array_type(
                        types,
                        ty,
                        op,
                        PackedArrayRole::ThirdInput,
                    )
                };
                let av: [u64; 16] = self.packed_input_u64_lanes(a, input_check)?;
                let bv: [u64; 16] = self.packed_input_u64_lanes(b, input_check)?;
                let cv: [u64; 4] = self.packed_input_u64_lanes(c, third_check)?;
                let elements = (0..4).map(|lane| {
                    let base = lane * 4;
                    let mut sum = (cv[lane] & 0xffff_ffff) as u32;
                    for k in 0..4 {
                        let prod = ((av[base + k] & 0xff) as u32) * ((bv[base + k] & 0xff) as u32);
                        sum = sum.wrapping_add(prod);
                    }
                    Ok(TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(sum)),
                    })
                });
                let snapshot = TerminalScalarArrayValue::collect(
                    result.structural_type,
                    Vec::new(),
                    4,
                    elements,
                    self.account.as_ref(),
                )?;
                self.scalar_array_values.publish(result.place, snapshot)
            }
            PackedIntegerTernaryOperation::SdotAddI8x16ToI32x4
            | PackedIntegerTernaryOperation::UsdotAddU8I8x16ToI32x4 => {
                let third_check = |ty| {
                    terminal_semantics::packed_integer_ternary_array_type(
                        types,
                        ty,
                        op,
                        PackedArrayRole::ThirdInput,
                    )
                };
                let right_check = |ty| {
                    terminal_semantics::packed_integer_ternary_array_type(
                        types,
                        ty,
                        op,
                        PackedArrayRole::RightInput,
                    )
                };
                let av = if op == PackedIntegerTernaryOperation::UsdotAddU8I8x16ToI32x4 {
                    self.packed_input_u64_lanes::<16>(a, input_check)?
                        .map(|lane| i32::from(lane as u8))
                } else {
                    self.packed_input_i64_lanes::<16>(a, input_check)?
                        .map(|lane| i32::from(lane as i8))
                };
                let bv = self
                    .packed_input_i64_lanes::<16>(b, right_check)?
                    .map(|lane| i32::from(lane as i8));
                let cv: [i64; 4] = self.packed_input_i64_lanes(c, third_check)?;
                let elements = (0..4).map(|lane| {
                    let base = lane * 4;
                    let mut sum = cv[lane] as i32;
                    for k in 0..4 {
                        let prod = av[base + k] * bv[base + k];
                        sum = sum.wrapping_add(prod);
                    }
                    Ok(TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(sum)),
                    })
                });
                let snapshot = TerminalScalarArrayValue::collect(
                    result.structural_type,
                    Vec::new(),
                    4,
                    elements,
                    self.account.as_ref(),
                )?;
                self.scalar_array_values.publish(result.place, snapshot)
            }
            PackedIntegerTernaryOperation::UsdotAddU8I8x64ToI32x16 => {
                let unsigned_bytes = self.packed_input_u64_lanes::<64>(a, input_check)?;
                let operand_type = |root, role| {
                    terminal_semantics::packed_integer_ternary_array_type(types, root, op, role)
                };
                let signed_bytes = self.packed_input_i64_lanes::<64>(b, |root| {
                    operand_type(root, PackedArrayRole::RightInput)
                })?;
                let accumulator = self.packed_input_i64_lanes::<16>(c, |root| {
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
                let snapshot = TerminalScalarArrayValue::collect(
                    result.structural_type,
                    Vec::new(),
                    16,
                    elements,
                    self.account.as_ref(),
                )?;
                self.scalar_array_values.publish(result.place, snapshot)
            }
            PackedIntegerTernaryOperation::SdotAddI8x32ToI32x8
            | PackedIntegerTernaryOperation::UsdotAddU8I8x32ToI32x8 => {
                let third_check = |ty| {
                    terminal_semantics::packed_integer_ternary_array_type(
                        types,
                        ty,
                        op,
                        PackedArrayRole::ThirdInput,
                    )
                };
                let right_check = |ty| {
                    terminal_semantics::packed_integer_ternary_array_type(
                        types,
                        ty,
                        op,
                        PackedArrayRole::RightInput,
                    )
                };
                let av = if op == PackedIntegerTernaryOperation::UsdotAddU8I8x32ToI32x8 {
                    self.packed_input_u64_lanes::<32>(a, input_check)?
                        .map(|lane| i32::from(lane as u8))
                } else {
                    self.packed_input_i64_lanes::<32>(a, input_check)?
                        .map(|lane| i32::from(lane as i8))
                };
                let bv = self
                    .packed_input_i64_lanes::<32>(b, right_check)?
                    .map(|lane| i32::from(lane as i8));
                let cv: [i64; 8] = self.packed_input_i64_lanes(c, third_check)?;
                let elements = (0..8).map(|lane| {
                    let base = lane * 4;
                    let mut sum = cv[lane] as i32;
                    for k in 0..4 {
                        let prod = av[base + k] * bv[base + k];
                        sum = sum.wrapping_add(prod);
                    }
                    Ok(TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(sum)),
                    })
                });
                let snapshot = TerminalScalarArrayValue::collect(
                    result.structural_type,
                    Vec::new(),
                    8,
                    elements,
                    self.account.as_ref(),
                )?;
                self.scalar_array_values.publish(result.place, snapshot)
            }
        }
    }

    pub(super) fn execute_packed_widen_add_u8_to_i16x8(
        &mut self,
        result: &StructuralOperationResult,
        op: PackedIntegerBinaryOperation,
        left: &StructuralArgument,
        right: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        let types = self.structural_types();
        let result_int = terminal_semantics::packed_integer_array_type(
            types,
            result.structural_type,
            op,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_integer_array_type(types, ty, op, PackedArrayRole::Input)
        };
        let out: [i16; 8] = match op {
            PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8 => {
                let l: [u64; 8] = self.packed_input_u64_lanes(left, input_check)?;
                let r: [u64; 8] = self.packed_input_u64_lanes(right, input_check)?;
                std::array::from_fn(|i| ((l[i] & 0xff) as i16) + ((r[i] & 0xff) as i16))
            }
            PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8 => {
                let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                std::array::from_fn(|i| ((l[i] & 0xff) as i16) + ((r[i] & 0xff) as i16))
            }
            PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8 => {
                let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                std::array::from_fn(|i| ((l[i + 8] & 0xff) as i16) + ((r[i + 8] & 0xff) as i16))
            }
            _ => return Err(malformed()),
        };
        let elements = out.into_iter().map(|v| {
            Ok(TerminalScalarValue::Integer {
                scalar_type: result_int,
                value: IntegerValue::Signed(i128::from(v)),
            })
        });
        let snapshot = TerminalScalarArrayValue::collect(
            result.structural_type,
            Vec::new(),
            8,
            elements,
            self.account.as_ref(),
        )?;
        self.scalar_array_values.publish(result.place, snapshot)
    }

    pub(super) fn execute_packed_widen_mul_u8x8_to_u16x8(
        &mut self,
        result: &StructuralOperationResult,
        left: &StructuralArgument,
        right: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        let op = PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8;
        let types = self.structural_types();
        let result_int = terminal_semantics::packed_integer_array_type(
            types,
            result.structural_type,
            op,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_integer_array_type(types, ty, op, PackedArrayRole::Input)
        };
        let l: [u64; 8] = self.packed_input_u64_lanes(left, input_check)?;
        let r: [u64; 8] = self.packed_input_u64_lanes(right, input_check)?;
        let elements = (0..8).map(|i| {
            let v = ((l[i] & 0xff) as u16) * ((r[i] & 0xff) as u16);
            Ok(TerminalScalarValue::Integer {
                scalar_type: result_int,
                value: IntegerValue::Unsigned(u128::from(v)),
            })
        });
        let snapshot = TerminalScalarArrayValue::collect(
            result.structural_type,
            Vec::new(),
            8,
            elements,
            self.account.as_ref(),
        )?;
        self.scalar_array_values.publish(result.place, snapshot)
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
        let op = semantic_vocabulary::PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { count };
        let types = self.structural_types();
        let result_int = terminal_semantics::packed_integer_unary_array_type(
            types,
            result.structural_type,
            op,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_integer_unary_array_type(
                types,
                ty,
                op,
                PackedArrayRole::Input,
            )
        };
        let lanes: [u64; 8] = self.packed_input_u64_lanes(source, input_check)?;
        let elements = (0..8).map(|i| {
            let x = (lanes[i] & 0xffff) as u32;
            let shifted = if count == 0 {
                x
            } else {
                (x + (1u32 << (count - 1))) >> count
            };
            let v = shifted.min(255) as u8;
            Ok(TerminalScalarValue::Integer {
                scalar_type: result_int,
                value: IntegerValue::Unsigned(u128::from(v)),
            })
        });
        let snapshot = TerminalScalarArrayValue::collect(
            result.structural_type,
            Vec::new(),
            8,
            elements,
            self.account.as_ref(),
        )?;
        self.scalar_array_values.publish(result.place, snapshot)
    }

    pub(super) fn try_execute_packed_int256(
        &mut self,
        result: &StructuralOperationResult,
        kind: &terminal_psi::OperationKind,
    ) -> Option<Result<(), TerminalInterpretError>> {
        use semantic_vocabulary::{
            PackedIntegerBinaryOperation as Bin, PackedIntegerUnaryOperation as Un,
        };
        match kind {
            terminal_psi::OperationKind::PackedIntegerBinary {
                operation:
                    op @ (Bin::WidenAddU8x8ToI16x8
                    | Bin::WidenAddLowU8x16ToI16x8
                    | Bin::WidenAddHighU8x16ToI16x8),
                left,
                right,
            } => Some(self.execute_packed_widen_add_u8_to_i16x8(result, *op, left, right)),
            terminal_psi::OperationKind::PackedIntegerBinary {
                operation: Bin::WidenMulU8x8ToU16x8,
                left,
                right,
            } => Some(self.execute_packed_widen_mul_u8x8_to_u16x8(result, left, right)),
            terminal_psi::OperationKind::PackedIntegerBinary {
                operation:
                    op @ (Bin::WrappingAddI16x16
                    | Bin::WrappingSubI16x16
                    | Bin::MulAddWordsI16x16ToI32x8
                    | Bin::WrappingAddI32x8
                    | Bin::WrappingSubI32x8
                    | Bin::WrappingMulI32x8
                    | Bin::PackI32x8PairToI16x16Saturating
                    | Bin::NarrowPairI16x16ToU8x32Saturating
                    | Bin::WrappingAddU8x32
                    | Bin::WrappingSubU8x32
                    | Bin::BitXorU8x32
                    | Bin::BitAndU8x32
                    | Bin::BitOrU8x32
                    | Bin::MinU8x32
                    | Bin::ShuffleBytesU8x32
                    | Bin::MaxU8x32
                    | Bin::EqualU8x32
                    | Bin::UnpackLowWordsInLanesI16x16
                    | Bin::UnpackHighWordsInLanesI16x16
                    | Bin::PackI32x8PairInLanesToI16x16Saturating
                    | Bin::UnpackLowDoublewordsInLanesI16x16
                    | Bin::UnpackHighDoublewordsInLanesI16x16
                    | Bin::UnpackLowQuadwordsInLanesI16x16
                    | Bin::UnpackHighQuadwordsInLanesI16x16
                    | Bin::NarrowPairInLanesI16x16ToU8x32Saturating
                    | Bin::BroadcastPairI16x4ToI16x16
                    | Bin::ConcatPairU8x16ToU8x32
                    | Bin::ConcatPairI16x8ToI16x16
                    | Bin::WrappingMulI16x16
                    | Bin::MulHighRoundScaleI16x16
                    | Bin::UnpackLowDwordsInLanesI32x8
                    | Bin::UnpackHighDwordsInLanesI32x8
                    | Bin::UnpackLowBytesInLanesU8x32
                    | Bin::UnpackHighBytesInLanesU8x32
                    | Bin::UnpackLowWordsInLanesU8x32
                    | Bin::UnpackHighWordsInLanesU8x32
                    | Bin::MinI32x8
                    | Bin::MaxI32x8
                    | Bin::BitAndI32x8
                    | Bin::BitOrI32x8
                    | Bin::PermuteVarI32x8
                    | Bin::MinI16x16
                    | Bin::MaxI16x16
                    | Bin::BitOrI16x16
                    | Bin::CmpGtI16x16
                    | Bin::BitAndI16x16
                    | Bin::BitAndNotI16x16
                    | Bin::AbsDiffI16x16
                    | Bin::MulHighI16x16
                    | Bin::MulAddBytesU8x16I8x16SaturatingToI16x8
                    | Bin::MulAddBytesU8x32I8x32SaturatingToI16x16
                    | Bin::AlignRightBytesU8x32 { .. }
                    | Bin::Permute2x128I16x16 { .. }),
                left,
                right,
            } => Some(self.execute_packed_int256_binary(result, *op, left, right)),
            terminal_psi::OperationKind::PackedIntegerUnary {
                operation:
                    op @ (Un::ShiftRightArithmeticI16x16 { .. }
                    | Un::ShiftLeftI16x16 { .. }
                    | Un::BitcastI16x16ToU8x32
                    | Un::ShiftRightArithmeticI32x8 { .. }
                    | Un::ShiftRightLogicalI32x8 { .. }
                    | Un::LoadLeI32x8
                    | Un::BitcastI32x8ToU8x32
                    | Un::WidenU8x16ToI16x16
                    | Un::WidenI16x8ToI32x8
                    | Un::WidenU8x8ToI32x8
                    | Un::WidenLowInLanesU8x32ToI16x16
                    | Un::WidenHighInLanesU8x32ToI16x16
                    | Un::LowHalfU8x32
                    | Un::HighHalfU8x32
                    | Un::LowHalfI16x16
                    | Un::HighHalfI16x16
                    | Un::LowHalfI32x8
                    | Un::HighHalfI32x8),
                source,
            } => Some(self.execute_packed_int256_unary(result, *op, source)),
            _ => None,
        }
    }

    pub(super) fn execute_packed_int256_binary(
        &mut self,
        result: &StructuralOperationResult,
        op: PackedIntegerBinaryOperation,
        left: &StructuralArgument,
        right: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        let types = self.structural_types();
        let result_int = terminal_semantics::packed_integer_array_type(
            types,
            result.structural_type,
            op,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_integer_array_type(types, ty, op, PackedArrayRole::Input)
        };
        let values: Vec<TerminalScalarValue> = match op {
            PackedIntegerBinaryOperation::WrappingAddI16x16
            | PackedIntegerBinaryOperation::WrappingSubI16x16
            | PackedIntegerBinaryOperation::WrappingMulI16x16
            | PackedIntegerBinaryOperation::MulHighI16x16
            | PackedIntegerBinaryOperation::MulHighRoundScaleI16x16
            | PackedIntegerBinaryOperation::MinI16x16
            | PackedIntegerBinaryOperation::MaxI16x16
            | PackedIntegerBinaryOperation::BitOrI16x16
            | PackedIntegerBinaryOperation::CmpGtI16x16
            | PackedIntegerBinaryOperation::BitAndI16x16
            | PackedIntegerBinaryOperation::BitAndNotI16x16
            | PackedIntegerBinaryOperation::AbsDiffI16x16 => {
                let l: [i64; 16] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 16] = self.packed_input_i64_lanes(right, input_check)?;
                (0..16)
                    .map(|i| {
                        let a = l[i] as i16;
                        let b = r[i] as i16;
                        let v = match op {
                            PackedIntegerBinaryOperation::WrappingAddI16x16 => a.wrapping_add(b),
                            PackedIntegerBinaryOperation::WrappingSubI16x16 => a.wrapping_sub(b),
                            PackedIntegerBinaryOperation::WrappingMulI16x16 => a.wrapping_mul(b),
                            PackedIntegerBinaryOperation::MulHighI16x16 => {
                                ((i32::from(a) * i32::from(b)) >> 16) as i16
                            }
                            PackedIntegerBinaryOperation::MulHighRoundScaleI16x16 => {
                                let scaled = (((i32::from(a) * i32::from(b)) >> 14) + 1) >> 1;
                                scaled.clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16
                            }
                            PackedIntegerBinaryOperation::MinI16x16 => a.min(b),
                            PackedIntegerBinaryOperation::MaxI16x16 => a.max(b),
                            PackedIntegerBinaryOperation::BitOrI16x16 => a | b,
                            PackedIntegerBinaryOperation::CmpGtI16x16 => {
                                if a > b {
                                    -1
                                } else {
                                    0
                                }
                            }
                            PackedIntegerBinaryOperation::BitAndI16x16 => a & b,
                            PackedIntegerBinaryOperation::BitAndNotI16x16 => (!a) & b,
                            PackedIntegerBinaryOperation::AbsDiffI16x16 => {
                                (i32::from(a) - i32::from(b)).unsigned_abs() as u16 as i16
                            }
                            _ => unreachable!(),
                        };
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::MulAddWordsI16x16ToI32x8 => {
                let l: [i64; 16] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 16] = self.packed_input_i64_lanes(right, input_check)?;
                (0..8)
                    .map(|k| {
                        let p0 =
                            i32::from(l[2 * k] as i16).wrapping_mul(i32::from(r[2 * k] as i16));
                        let p1 = i32::from(l[2 * k + 1] as i16)
                            .wrapping_mul(i32::from(r[2 * k + 1] as i16));
                        let v = p0.wrapping_add(p1);
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::MulAddBytesU8x16I8x16SaturatingToI16x8 => {
                let right_check = |ty| {
                    terminal_semantics::packed_integer_array_type(
                        types,
                        ty,
                        op,
                        PackedArrayRole::RightInput,
                    )
                };
                let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                let r: [i64; 16] = self.packed_input_i64_lanes(right, right_check)?;
                (0..8)
                    .map(|k| {
                        let sum = i32::from(l[2 * k] as u8) * i32::from(r[2 * k] as i8)
                            + i32::from(l[2 * k + 1] as u8) * i32::from(r[2 * k + 1] as i8);
                        let v = sum.clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16;
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16 => {
                let right_check = |ty| {
                    terminal_semantics::packed_integer_array_type(
                        types,
                        ty,
                        op,
                        PackedArrayRole::RightInput,
                    )
                };
                let l: [u64; 32] = self.packed_input_u64_lanes(left, input_check)?;
                let r: [i64; 32] = self.packed_input_i64_lanes(right, right_check)?;
                (0..16)
                    .map(|k| {
                        let sum = i32::from(l[2 * k] as u8) * i32::from(r[2 * k] as i8)
                            + i32::from(l[2 * k + 1] as u8) * i32::from(r[2 * k + 1] as i8);
                        let v = sum.clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16;
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::AlignRightBytesU8x32 { count: c @ 0..=15 } => {
                let high: [u64; 32] = self.packed_input_u64_lanes(left, input_check)?;
                let low: [u64; 32] = self.packed_input_u64_lanes(right, input_check)?;
                let count = usize::from(c);
                (0..32)
                    .map(|lane| {
                        let base = lane & !15;
                        let idx = (lane & 15) + count;
                        let byte = if idx < 16 {
                            low[base + idx] as u8
                        } else {
                            high[base + idx - 16] as u8
                        };
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Unsigned(u128::from(byte)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::AlignRightBytesU8x32 { .. } => {
                return Err(malformed());
            }
            PackedIntegerBinaryOperation::Permute2x128I16x16 { imm } => {
                let l: [i64; 16] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 16] = self.packed_input_i64_lanes(right, input_check)?;
                let s0 = imm & 0x0f;
                let s1 = (imm >> 4) & 0x0f;
                let pick = |sel: u8, i: usize| -> i16 {
                    if (sel & 8) != 0 {
                        0
                    } else {
                        match sel & 3 {
                            0 => l[i] as i16,
                            1 => l[8 + i] as i16,
                            2 => r[i] as i16,
                            _ => r[8 + i] as i16,
                        }
                    }
                };
                (0..16)
                    .map(|lane| {
                        let v = if lane < 8 {
                            pick(s0, lane)
                        } else {
                            pick(s1, lane - 8)
                        };
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::WrappingAddI32x8
            | PackedIntegerBinaryOperation::WrappingSubI32x8
            | PackedIntegerBinaryOperation::WrappingMulI32x8
            | PackedIntegerBinaryOperation::MinI32x8
            | PackedIntegerBinaryOperation::MaxI32x8
            | PackedIntegerBinaryOperation::BitAndI32x8
            | PackedIntegerBinaryOperation::BitOrI32x8 => {
                let l: [i64; 8] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 8] = self.packed_input_i64_lanes(right, input_check)?;
                (0..8)
                    .map(|i| {
                        let a = l[i] as i32;
                        let b = r[i] as i32;
                        let v = match op {
                            PackedIntegerBinaryOperation::WrappingAddI32x8 => a.wrapping_add(b),
                            PackedIntegerBinaryOperation::WrappingSubI32x8 => a.wrapping_sub(b),
                            PackedIntegerBinaryOperation::WrappingMulI32x8 => a.wrapping_mul(b),
                            PackedIntegerBinaryOperation::MinI32x8 => a.min(b),
                            PackedIntegerBinaryOperation::MaxI32x8 => a.max(b),
                            PackedIntegerBinaryOperation::BitAndI32x8 => a & b,
                            PackedIntegerBinaryOperation::BitOrI32x8 => a | b,
                            _ => unreachable!(),
                        };
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::PermuteVarI32x8 => {
                let values: [i64; 8] = self.packed_input_i64_lanes(left, input_check)?;
                let indices: [i64; 8] = self.packed_input_i64_lanes(right, input_check)?;
                (0..8)
                    .map(|i| {
                        let idx = ((indices[i] as i32 as u32) & 7) as usize;
                        let v = values[idx] as i32;
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::PackI32x8PairToI16x16Saturating => {
                let l: [i64; 8] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 8] = self.packed_input_i64_lanes(right, input_check)?;
                l.into_iter()
                    .chain(r)
                    .map(|raw| {
                        let v = (raw as i32).clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16;
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::NarrowPairI16x16ToU8x32Saturating => {
                let l: [i64; 16] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 16] = self.packed_input_i64_lanes(right, input_check)?;
                l.into_iter()
                    .chain(r)
                    .map(|raw| {
                        let v = (raw as i16).clamp(0, 255) as u8;
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Unsigned(u128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::WrappingAddU8x32
            | PackedIntegerBinaryOperation::WrappingSubU8x32
            | PackedIntegerBinaryOperation::BitXorU8x32
            | PackedIntegerBinaryOperation::BitAndU8x32
            | PackedIntegerBinaryOperation::BitOrU8x32
            | PackedIntegerBinaryOperation::MinU8x32
            | PackedIntegerBinaryOperation::ShuffleBytesU8x32
            | PackedIntegerBinaryOperation::MaxU8x32
            | PackedIntegerBinaryOperation::EqualU8x32 => {
                let l: [u64; 32] = self.packed_input_u64_lanes(left, input_check)?;
                let r: [u64; 32] = self.packed_input_u64_lanes(right, input_check)?;
                (0..32)
                    .map(|i| {
                        let a = l[i] as u8;
                        let b = r[i] as u8;
                        let v = match op {
                            PackedIntegerBinaryOperation::WrappingAddU8x32 => a.wrapping_add(b),
                            PackedIntegerBinaryOperation::WrappingSubU8x32 => a.wrapping_sub(b),
                            PackedIntegerBinaryOperation::BitXorU8x32 => a ^ b,
                            PackedIntegerBinaryOperation::BitAndU8x32 => a & b,
                            PackedIntegerBinaryOperation::BitOrU8x32 => a | b,
                            PackedIntegerBinaryOperation::MinU8x32 => a.min(b),
                            PackedIntegerBinaryOperation::ShuffleBytesU8x32 => {
                                if b & 0x80 == 0 {
                                    l[(i & !15) | usize::from(b & 15)] as u8
                                } else {
                                    0
                                }
                            }
                            PackedIntegerBinaryOperation::MaxU8x32 => a.max(b),
                            _ => {
                                if a == b {
                                    0xFF
                                } else {
                                    0
                                }
                            }
                        };
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Unsigned(u128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::UnpackLowWordsInLanesI16x16
            | PackedIntegerBinaryOperation::UnpackHighWordsInLanesI16x16 => {
                let l: [i64; 16] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 16] = self.packed_input_i64_lanes(right, input_check)?;
                let start = if matches!(
                    op,
                    PackedIntegerBinaryOperation::UnpackLowWordsInLanesI16x16
                ) {
                    0usize
                } else {
                    4usize
                };
                let mut out = Vec::with_capacity(16);
                for half in [0usize, 8usize] {
                    for k in start..(start + 4) {
                        for raw in [l[half + k], r[half + k]] {
                            out.push(TerminalScalarValue::Integer {
                                scalar_type: result_int,
                                value: IntegerValue::Signed(i128::from(raw as i16)),
                            });
                        }
                    }
                }
                out
            }
            PackedIntegerBinaryOperation::UnpackLowDwordsInLanesI32x8
            | PackedIntegerBinaryOperation::UnpackHighDwordsInLanesI32x8 => {
                let l: [i64; 8] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 8] = self.packed_input_i64_lanes(right, input_check)?;
                let start = if matches!(
                    op,
                    PackedIntegerBinaryOperation::UnpackLowDwordsInLanesI32x8
                ) {
                    0usize
                } else {
                    2usize
                };
                let mut out = Vec::with_capacity(8);
                for half in [0usize, 4usize] {
                    for k in start..(start + 2) {
                        for raw in [l[half + k], r[half + k]] {
                            out.push(TerminalScalarValue::Integer {
                                scalar_type: result_int,
                                value: IntegerValue::Signed(i128::from(raw as i32)),
                            });
                        }
                    }
                }
                out
            }
            PackedIntegerBinaryOperation::UnpackLowBytesInLanesU8x32
            | PackedIntegerBinaryOperation::UnpackHighBytesInLanesU8x32 => {
                let l: [u64; 32] = self.packed_input_u64_lanes(left, input_check)?;
                let r: [u64; 32] = self.packed_input_u64_lanes(right, input_check)?;
                let start =
                    if matches!(op, PackedIntegerBinaryOperation::UnpackLowBytesInLanesU8x32) {
                        0usize
                    } else {
                        8usize
                    };
                let mut out = Vec::with_capacity(32);
                for half in [0usize, 16usize] {
                    for k in start..(start + 8) {
                        for raw in [l[half + k], r[half + k]] {
                            out.push(TerminalScalarValue::Integer {
                                scalar_type: result_int,
                                value: IntegerValue::Unsigned(u128::from(raw & 0xff)),
                            });
                        }
                    }
                }
                out
            }
            PackedIntegerBinaryOperation::UnpackLowWordsInLanesU8x32
            | PackedIntegerBinaryOperation::UnpackHighWordsInLanesU8x32 => {
                let l: [u64; 32] = self.packed_input_u64_lanes(left, input_check)?;
                let r: [u64; 32] = self.packed_input_u64_lanes(right, input_check)?;
                let start =
                    if matches!(op, PackedIntegerBinaryOperation::UnpackLowWordsInLanesU8x32) {
                        0usize
                    } else {
                        8usize
                    };
                let mut out = Vec::with_capacity(32);
                for half in [0usize, 16usize] {
                    for k in (start..(start + 8)).step_by(2) {
                        for raw in [l[half + k], l[half + k + 1], r[half + k], r[half + k + 1]] {
                            out.push(TerminalScalarValue::Integer {
                                scalar_type: result_int,
                                value: IntegerValue::Unsigned(u128::from(raw & 0xff)),
                            });
                        }
                    }
                }
                out
            }
            PackedIntegerBinaryOperation::PackI32x8PairInLanesToI16x16Saturating => {
                let l: [i64; 8] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 8] = self.packed_input_i64_lanes(right, input_check)?;
                l[0..4]
                    .iter()
                    .chain(r[0..4].iter())
                    .chain(l[4..8].iter())
                    .chain(r[4..8].iter())
                    .map(|&raw| {
                        let v = (raw as i32).clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16;
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::UnpackLowDoublewordsInLanesI16x16
            | PackedIntegerBinaryOperation::UnpackHighDoublewordsInLanesI16x16 => {
                let l: [i64; 16] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 16] = self.packed_input_i64_lanes(right, input_check)?;
                let start = if matches!(
                    op,
                    PackedIntegerBinaryOperation::UnpackLowDoublewordsInLanesI16x16
                ) {
                    0usize
                } else {
                    4usize
                };
                let mut out = Vec::with_capacity(16);
                for half in [0usize, 8usize] {
                    for pair in [start, start + 2] {
                        for src in [&l, &r] {
                            for raw in [src[half + pair], src[half + pair + 1]] {
                                out.push(TerminalScalarValue::Integer {
                                    scalar_type: result_int,
                                    value: IntegerValue::Signed(i128::from(raw as i16)),
                                });
                            }
                        }
                    }
                }
                out
            }
            PackedIntegerBinaryOperation::UnpackLowQuadwordsInLanesI16x16
            | PackedIntegerBinaryOperation::UnpackHighQuadwordsInLanesI16x16 => {
                let l: [i64; 16] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 16] = self.packed_input_i64_lanes(right, input_check)?;
                let start = if matches!(
                    op,
                    PackedIntegerBinaryOperation::UnpackLowQuadwordsInLanesI16x16
                ) {
                    0usize
                } else {
                    4usize
                };
                let mut out = Vec::with_capacity(16);
                for half in [0usize, 8usize] {
                    for src in [&l, &r] {
                        for &raw in &src[(half + start)..(half + start + 4)] {
                            out.push(TerminalScalarValue::Integer {
                                scalar_type: result_int,
                                value: IntegerValue::Signed(i128::from(raw as i16)),
                            });
                        }
                    }
                }
                out
            }
            PackedIntegerBinaryOperation::NarrowPairInLanesI16x16ToU8x32Saturating => {
                let l: [i64; 16] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 16] = self.packed_input_i64_lanes(right, input_check)?;
                l[0..8]
                    .iter()
                    .chain(r[0..8].iter())
                    .chain(l[8..16].iter())
                    .chain(r[8..16].iter())
                    .map(|&raw| {
                        let v = (raw as i16).clamp(0, 255) as u8;
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Unsigned(u128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16 => {
                let right_check = |ty| {
                    terminal_semantics::packed_integer_array_type(
                        types,
                        ty,
                        op,
                        PackedArrayRole::RightInput,
                    )
                };
                let l: [i64; 4] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 4] = self.packed_input_i64_lanes(right, right_check)?;
                l.iter()
                    .chain(l.iter())
                    .chain(r.iter())
                    .chain(r.iter())
                    .map(|&raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(raw as i16)),
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::ConcatPairU8x16ToU8x32 => {
                let right_check = |ty| {
                    terminal_semantics::packed_integer_array_type(
                        types,
                        ty,
                        op,
                        PackedArrayRole::RightInput,
                    )
                };
                let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                let r: [u64; 16] = self.packed_input_u64_lanes(right, right_check)?;
                l.iter()
                    .chain(r.iter())
                    .map(|&raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(raw as u8)),
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::ConcatPairI16x8ToI16x16 => {
                let right_check = |ty| {
                    terminal_semantics::packed_integer_array_type(
                        types,
                        ty,
                        op,
                        PackedArrayRole::RightInput,
                    )
                };
                let l: [i64; 8] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 8] = self.packed_input_i64_lanes(right, right_check)?;
                l.iter()
                    .chain(r.iter())
                    .map(|&raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(raw as i16)),
                    })
                    .collect()
            }
            _ => return Err(malformed()),
        };
        let len = values.len() as u64;
        let snapshot = TerminalScalarArrayValue::collect(
            result.structural_type,
            Vec::new(),
            len,
            values.into_iter().map(Ok),
            self.account.as_ref(),
        )?;
        self.scalar_array_values.publish(result.place, snapshot)
    }

    pub(super) fn execute_packed_int256_unary(
        &mut self,
        result: &StructuralOperationResult,
        op: semantic_vocabulary::PackedIntegerUnaryOperation,
        source: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        use semantic_vocabulary::PackedIntegerUnaryOperation::*;
        let types = self.structural_types();
        let result_int = terminal_semantics::packed_integer_unary_array_type(
            types,
            result.structural_type,
            op,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_integer_unary_array_type(
                types,
                ty,
                op,
                PackedArrayRole::Input,
            )
        };
        let values: Vec<TerminalScalarValue> = match op {
            ShiftRightArithmeticI16x16 { count } => {
                if count >= 16 {
                    return Err(malformed());
                }
                let src: [i64; 16] = self.packed_input_i64_lanes(source, input_check)?;
                src.into_iter()
                    .map(|raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from((raw as i16) >> count)),
                    })
                    .collect()
            }
            ShiftLeftI16x16 { count } => {
                if count >= 16 {
                    return Err(malformed());
                }
                let src: [i64; 16] = self.packed_input_i64_lanes(source, input_check)?;
                src.into_iter()
                    .map(|raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(
                            ((raw as i16 as u16) << count) as i16,
                        )),
                    })
                    .collect()
            }
            BitcastI16x16ToU8x32 => {
                let src: [i64; 16] = self.packed_input_i64_lanes(source, input_check)?;
                src.into_iter()
                    .flat_map(|raw| (raw as i16).to_le_bytes())
                    .map(|byte| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(byte)),
                    })
                    .collect()
            }
            ShiftRightArithmeticI32x8 { count } => {
                if count >= 32 {
                    return Err(malformed());
                }
                let src: [i64; 8] = self.packed_input_i64_lanes(source, input_check)?;
                src.into_iter()
                    .map(|raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from((raw as i32) >> count)),
                    })
                    .collect()
            }
            ShiftRightLogicalI32x8 { count } => {
                if count >= 32 {
                    return Err(malformed());
                }
                let src: [i64; 8] = self.packed_input_i64_lanes(source, input_check)?;
                src.into_iter()
                    .map(|raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(
                            ((raw as i32 as u32) >> count) as i32,
                        )),
                    })
                    .collect()
            }
            LoadLeI32x8 => {
                let bytes: [u64; 32] = self.packed_input_u64_lanes(source, input_check)?;
                bytes
                    .as_chunks::<4>()
                    .0
                    .iter()
                    .map(|word| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(i32::from_le_bytes([
                            word[0] as u8,
                            word[1] as u8,
                            word[2] as u8,
                            word[3] as u8,
                        ]))),
                    })
                    .collect()
            }
            BitcastI32x8ToU8x32 => {
                let src: [i64; 8] = self.packed_input_i64_lanes(source, input_check)?;
                src.into_iter()
                    .flat_map(|raw| (raw as i32).to_le_bytes())
                    .map(|byte| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(byte)),
                    })
                    .collect()
            }
            WidenU8x16ToI16x16 => {
                let src: [u64; 16] = self.packed_input_u64_lanes(source, input_check)?;
                src.into_iter()
                    .map(|raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from((raw & 0xff) as i16)),
                    })
                    .collect()
            }
            WidenI16x8ToI32x8 => {
                let src: [i64; 8] = self.packed_input_i64_lanes(source, input_check)?;
                src.into_iter()
                    .map(|raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(i32::from(raw as i16))),
                    })
                    .collect()
            }
            WidenU8x8ToI32x8 => {
                let src: [u64; 8] = self.packed_input_u64_lanes(source, input_check)?;
                src.into_iter()
                    .map(|raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from((raw & 0xff) as i32)),
                    })
                    .collect()
            }
            WidenLowInLanesU8x32ToI16x16 | WidenHighInLanesU8x32ToI16x16 => {
                let src: [u64; 32] = self.packed_input_u64_lanes(source, input_check)?;
                let start = if matches!(op, WidenLowInLanesU8x32ToI16x16) {
                    0usize
                } else {
                    8usize
                };
                [0usize, 16usize]
                    .into_iter()
                    .flat_map(|lane| src[(lane + start)..(lane + start + 8)].iter())
                    .map(|&raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from((raw & 0xff) as i16)),
                    })
                    .collect()
            }
            LowHalfU8x32 | HighHalfU8x32 => {
                let src: [u64; 32] = self.packed_input_u64_lanes(source, input_check)?;
                let start = if matches!(op, LowHalfU8x32) {
                    0usize
                } else {
                    16usize
                };
                src[start..(start + 16)]
                    .iter()
                    .map(|&raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(raw as u8)),
                    })
                    .collect()
            }
            LowHalfI16x16 | HighHalfI16x16 => {
                let src: [i64; 16] = self.packed_input_i64_lanes(source, input_check)?;
                let start = if matches!(op, LowHalfI16x16) {
                    0usize
                } else {
                    8usize
                };
                src[start..(start + 8)]
                    .iter()
                    .map(|&raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(raw as i16)),
                    })
                    .collect()
            }
            LowHalfI32x8 | HighHalfI32x8 => {
                let src: [i64; 8] = self.packed_input_i64_lanes(source, input_check)?;
                let start = if matches!(op, LowHalfI32x8) {
                    0usize
                } else {
                    4usize
                };
                src[start..(start + 4)]
                    .iter()
                    .map(|&raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(raw as i32)),
                    })
                    .collect()
            }
            _ => return Err(malformed()),
        };
        let len = values.len() as u64;
        let snapshot = TerminalScalarArrayValue::collect(
            result.structural_type,
            Vec::new(),
            len,
            values.into_iter().map(Ok),
            self.account.as_ref(),
        )?;
        self.scalar_array_values.publish(result.place, snapshot)
    }

    pub(super) fn try_execute_packed_wave_z2_float(
        &mut self,
        result: &StructuralOperationResult,
        kind: &terminal_psi::OperationKind,
    ) -> Option<Result<(), TerminalInterpretError>> {
        use semantic_vocabulary::PackedFloatUnaryOperation::*;
        let terminal_psi::OperationKind::PackedFloatUnary {
            operation: op,
            source,
        } = kind
        else {
            return None;
        };
        if !matches!(
            op,
            AbsF32x4
                | AbsF64x2
                | NegF64x2
                | HsumF32x4
                | HminF32x4
                | HmaxF32x4
                | HsumF64x2
                | HminF64x2
                | HmaxF64x2
                | LoadLeF32x4
                | StoreLeF32x4
                | LoadLeF64x2
                | StoreLeF64x2
                | ConvertF16x4ToF32x4
                | ConvertF32x4ToF16x4
                | ConvertF16x8ToF32x8
                | ConvertF32x8ToF16x8
        ) {
            return None;
        }
        Some(self.execute_packed_wave_z2_float(result, *op, source))
    }

    fn execute_packed_wave_z2_float(
        &mut self,
        result: &StructuralOperationResult,
        op: semantic_vocabulary::PackedFloatUnaryOperation,
        source: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        use semantic_vocabulary::{IeeeFloatValue, PackedFloatUnaryOperation::*};
        use terminal_semantics::PackedFloatRole;
        let result_scalar = terminal_semantics::packed_float_unary_operand_type(
            self.structural_types(),
            result.structural_type,
            op,
            PackedFloatRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_float_unary_operand_type(
                self.structural_types(),
                ty,
                op,
                PackedFloatRole::FirstInput,
            )
        };
        let values: Vec<TerminalScalarValue> = match op {
            ConvertF16x4ToF32x4 => {
                let lanes: [u64; 4] = self.packed_input_u64_lanes(source, |ty| {
                    let semantic_vocabulary::ScalarType::Integer(integer) = input_check(ty)? else {
                        return None;
                    };
                    Some(integer)
                })?;
                lanes
                    .into_iter()
                    .map(|lane| {
                        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(half_to_single(
                            lane as u16,
                        )))
                    })
                    .collect()
            }
            ConvertF32x4ToF16x4 => {
                let semantic_vocabulary::ScalarType::Integer(result_int) = result_scalar else {
                    return Err(malformed());
                };
                let lanes = self.packed_input_f32_vec(source, 4, input_check)?;
                lanes
                    .into_iter()
                    .map(|lane| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(single_to_half(lane.to_bits()))),
                    })
                    .collect()
            }
            ConvertF16x8ToF32x8 => {
                let lanes: [u64; 8] = self.packed_input_u64_lanes(source, |ty| {
                    let semantic_vocabulary::ScalarType::Integer(integer) = input_check(ty)? else {
                        return None;
                    };
                    Some(integer)
                })?;
                lanes
                    .into_iter()
                    .map(|lane| {
                        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(half_to_single(
                            lane as u16,
                        )))
                    })
                    .collect()
            }
            ConvertF32x8ToF16x8 => {
                let semantic_vocabulary::ScalarType::Integer(result_int) = result_scalar else {
                    return Err(malformed());
                };
                let lanes = self.packed_input_f32_vec(source, 8, input_check)?;
                lanes
                    .into_iter()
                    .map(|lane| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(single_to_half(lane.to_bits()))),
                    })
                    .collect()
            }
            AbsF32x4 => {
                let a = self.packed_input_f32_vec(source, 4, input_check)?;
                a.into_iter()
                    .map(|v| {
                        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(
                            v.to_bits() & 0x7FFF_FFFF,
                        ))
                    })
                    .collect()
            }
            AbsF64x2 => {
                let a = self.packed_input_f64_lanes(source, input_check)?;
                a.into_iter()
                    .map(|v| {
                        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(
                            v.to_bits() & 0x7FFF_FFFF_FFFF_FFFF,
                        ))
                    })
                    .collect()
            }
            NegF64x2 => {
                let a = self.packed_input_f64_lanes(source, input_check)?;
                a.into_iter()
                    .map(|v| {
                        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(
                            v.to_bits() ^ 0x8000_0000_0000_0000,
                        ))
                    })
                    .collect()
            }
            HsumF32x4 => {
                let a = self.packed_input_f32_vec(source, 4, input_check)?;
                let sum = (a[0] + a[1]) + (a[2] + a[3]);
                vec![TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(
                    sum.to_bits(),
                ))]
            }
            HminF32x4 => {
                let a = self.packed_input_f32_vec(source, 4, input_check)?;
                let m =
                    ieee_min_num_f32(ieee_min_num_f32(a[0], a[1]), ieee_min_num_f32(a[2], a[3]));
                vec![TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(
                    m.to_bits(),
                ))]
            }
            HmaxF32x4 => {
                let a = self.packed_input_f32_vec(source, 4, input_check)?;
                let m =
                    ieee_max_num_f32(ieee_max_num_f32(a[0], a[1]), ieee_max_num_f32(a[2], a[3]));
                vec![TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(
                    m.to_bits(),
                ))]
            }
            HsumF64x2 => {
                let a = self.packed_input_f64_lanes(source, input_check)?;
                vec![TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(
                    (a[0] + a[1]).to_bits(),
                ))]
            }
            HminF64x2 => {
                let a = self.packed_input_f64_lanes(source, input_check)?;
                vec![TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(
                    ieee_min_num_f64(a[0], a[1]).to_bits(),
                ))]
            }
            HmaxF64x2 => {
                let a = self.packed_input_f64_lanes(source, input_check)?;
                vec![TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(
                    ieee_max_num_f64(a[0], a[1]).to_bits(),
                ))]
            }
            LoadLeF32x4 => {
                let bytes: [u64; 16] = self.packed_input_u64_lanes(source, |ty| {
                    let semantic_vocabulary::ScalarType::Integer(int_ty) = input_check(ty)? else {
                        return None;
                    };
                    Some(int_ty)
                })?;
                (0..4)
                    .map(|j| {
                        let base = j * 4;
                        let bits = u32::from_le_bytes([
                            bytes[base] as u8,
                            bytes[base + 1] as u8,
                            bytes[base + 2] as u8,
                            bytes[base + 3] as u8,
                        ]);
                        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(bits))
                    })
                    .collect()
            }
            StoreLeF32x4 => {
                let semantic_vocabulary::ScalarType::Integer(result_int) = result_scalar else {
                    return Err(malformed());
                };
                let a = self.packed_input_f32_vec(source, 4, input_check)?;
                let mut out = Vec::with_capacity(16);
                for lane in a {
                    for b in lane.to_bits().to_le_bytes() {
                        out.push(TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Unsigned(u128::from(b)),
                        });
                    }
                }
                out
            }
            LoadLeF64x2 => {
                let bytes: [u64; 16] = self.packed_input_u64_lanes(source, |ty| {
                    let semantic_vocabulary::ScalarType::Integer(int_ty) = input_check(ty)? else {
                        return None;
                    };
                    Some(int_ty)
                })?;
                (0..2)
                    .map(|j| {
                        let base = j * 8;
                        let bits = u64::from_le_bytes([
                            bytes[base] as u8,
                            bytes[base + 1] as u8,
                            bytes[base + 2] as u8,
                            bytes[base + 3] as u8,
                            bytes[base + 4] as u8,
                            bytes[base + 5] as u8,
                            bytes[base + 6] as u8,
                            bytes[base + 7] as u8,
                        ]);
                        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(bits))
                    })
                    .collect()
            }
            StoreLeF64x2 => {
                let semantic_vocabulary::ScalarType::Integer(result_int) = result_scalar else {
                    return Err(malformed());
                };
                let a = self.packed_input_f64_lanes(source, input_check)?;
                let mut out = Vec::with_capacity(16);
                for lane in a {
                    for b in lane.to_bits().to_le_bytes() {
                        out.push(TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Unsigned(u128::from(b)),
                        });
                    }
                }
                out
            }
            _ => return Err(malformed()),
        };
        let len = values.len() as u64;
        let snapshot = TerminalScalarArrayValue::collect(
            result.structural_type,
            Vec::new(),
            len,
            values.into_iter().map(Ok),
            self.account.as_ref(),
        )?;
        self.scalar_array_values.publish(result.place, snapshot)
    }

    pub(super) fn try_execute_packed_wave_z2_integer(
        &mut self,
        result: &StructuralOperationResult,
        kind: &terminal_psi::OperationKind,
    ) -> Option<Result<(), TerminalInterpretError>> {
        use semantic_vocabulary::PackedIntegerBinaryOperation as Bin;
        use semantic_vocabulary::PackedIntegerUnaryOperation as Un;
        match kind {
            terminal_psi::OperationKind::PackedIntegerBinary {
                operation:
                    op @ (Bin::CmpGeU16x8
                    | Bin::CmpGtU16x8
                    | Bin::SubHalvingU16x8
                    | Bin::ShiftLanesI16x8
                    | Bin::ShiftLanesU16x8),
                left,
                right,
            } => Some(self.execute_packed_wave_z2_binary(result, *op, left, right)),
            terminal_psi::OperationKind::PackedIntegerUnary {
                operation:
                    op @ (Un::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. }
                    | Un::ReduceAddU8x16
                    | Un::ReduceMinU8x16
                    | Un::ReduceMaxU8x16
                    | Un::ReduceAddI16x8
                    | Un::ReduceMinI16x8
                    | Un::ReduceMaxI16x8
                    | Un::ReduceMinU16x8
                    | Un::ReduceMaxU16x8
                    | Un::ReduceAddI32x4
                    | Un::ReduceMinI32x4
                    | Un::ReduceMaxI32x4
                    | Un::ReduceMinU32x4
                    | Un::ReduceMaxU32x4
                    | Un::LoadLeI16x8
                    | Un::StoreLeI16x8
                    | Un::LoadLeU16x8
                    | Un::StoreLeU16x8
                    | Un::LoadLeI32x4
                    | Un::StoreLeI32x4
                    | Un::StoreLeU32x4
                    | Un::CastU16x8ToI16x8
                    | Un::CastI16x8ToU16x8
                    | Un::CastU32x4ToI32x4
                    | Un::CastI32x4ToU32x4
                    | Un::CastU64x2ToU8x16
                    | Un::CastU8x16ToU64x2),
                source,
            } => Some(self.execute_packed_wave_z2_unary(result, *op, source)),
            _ => None,
        }
    }

    fn execute_packed_wave_z2_binary(
        &mut self,
        result: &StructuralOperationResult,
        op: semantic_vocabulary::PackedIntegerBinaryOperation,
        left: &StructuralArgument,
        right: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        use semantic_vocabulary::PackedIntegerBinaryOperation::*;
        let types = self.structural_types();
        let result_int = terminal_semantics::packed_integer_array_type(
            types,
            result.structural_type,
            op,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let left_check = |ty| {
            terminal_semantics::packed_integer_array_type(types, ty, op, PackedArrayRole::Input)
        };
        let right_check = |ty| {
            terminal_semantics::packed_integer_array_type(
                types,
                ty,
                op,
                PackedArrayRole::RightInput,
            )
        };
        let values: Vec<TerminalScalarValue> = match op {
            CmpGeU16x8 | CmpGtU16x8 | SubHalvingU16x8 => {
                let l: [u64; 8] = self.packed_input_u64_lanes(left, left_check)?;
                let r: [u64; 8] = self.packed_input_u64_lanes(right, right_check)?;
                (0..8)
                    .map(|i| {
                        let a = l[i] as u16;
                        let b = r[i] as u16;
                        let v: u16 = match op {
                            CmpGeU16x8 => {
                                if a >= b {
                                    u16::MAX
                                } else {
                                    0
                                }
                            }
                            CmpGtU16x8 => {
                                if a > b {
                                    u16::MAX
                                } else {
                                    0
                                }
                            }
                            SubHalvingU16x8 => ((i32::from(a) - i32::from(b)) >> 1) as u16,
                            _ => unreachable!(),
                        };
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Unsigned(u128::from(v)),
                        }
                    })
                    .collect()
            }
            ShiftLanesI16x8 => {
                let l: [i64; 8] = self.packed_input_i64_lanes(left, left_check)?;
                let r: [i64; 8] = self.packed_input_i64_lanes(right, right_check)?;
                (0..8)
                    .map(|i| {
                        let a = l[i] as i16;
                        let shift = (r[i] as i16 as u16 as u8) as i8;
                        let v: i16 = if shift >= 0 {
                            if shift >= 16 {
                                0
                            } else {
                                ((a as u16) << shift) as i16
                            }
                        } else {
                            let rshift = -(shift as i32);
                            if rshift >= 16 { a >> 15 } else { a >> rshift }
                        };
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            ShiftLanesU16x8 => {
                let l: [u64; 8] = self.packed_input_u64_lanes(left, left_check)?;
                let r: [i64; 8] = self.packed_input_i64_lanes(right, right_check)?;
                (0..8)
                    .map(|i| {
                        let a = l[i] as u16;
                        let shift = (r[i] as i16 as u16 as u8) as i8;
                        let v: u16 = if shift >= 0 {
                            if shift >= 16 { 0 } else { a << shift }
                        } else {
                            let rshift = -(shift as i32);
                            if rshift >= 16 { 0 } else { a >> rshift }
                        };
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Unsigned(u128::from(v)),
                        }
                    })
                    .collect()
            }
            _ => return Err(malformed()),
        };
        let len = values.len() as u64;
        let snapshot = TerminalScalarArrayValue::collect(
            result.structural_type,
            Vec::new(),
            len,
            values.into_iter().map(Ok),
            self.account.as_ref(),
        )?;
        self.scalar_array_values.publish(result.place, snapshot)
    }

    fn execute_packed_wave_z2_unary(
        &mut self,
        result: &StructuralOperationResult,
        op: semantic_vocabulary::PackedIntegerUnaryOperation,
        source: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        use semantic_vocabulary::PackedIntegerUnaryOperation::*;
        let types = self.structural_types();
        let result_int = terminal_semantics::packed_integer_unary_array_type(
            types,
            result.structural_type,
            op,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_integer_unary_array_type(
                types,
                ty,
                op,
                PackedArrayRole::Input,
            )
        };
        let uval = |v: u128| TerminalScalarValue::Integer {
            scalar_type: result_int,
            value: IntegerValue::Unsigned(v),
        };
        let sval = |v: i128| TerminalScalarValue::Integer {
            scalar_type: result_int,
            value: IntegerValue::Signed(v),
        };
        let values: Vec<TerminalScalarValue> = match op {
            RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { count } => {
                if count > 8 {
                    return Err(malformed());
                }
                let src: [i64; 8] = self.packed_input_i64_lanes(source, input_check)?;
                let round = if count == 0 {
                    0i32
                } else {
                    1i32 << (count - 1)
                };
                src.into_iter()
                    .map(|raw| {
                        let shifted = (i32::from(raw as i16) + round) >> count;
                        uval(u128::from(shifted.clamp(0, 255) as u8))
                    })
                    .collect()
            }
            ReduceAddU8x16 | ReduceMinU8x16 | ReduceMaxU8x16 => {
                let src: [u64; 16] = self.packed_input_u64_lanes(source, input_check)?;
                let acc: u8 = match op {
                    ReduceAddU8x16 => src.into_iter().fold(0u8, |a, b| a.wrapping_add(b as u8)),
                    ReduceMinU8x16 => src.into_iter().map(|b| b as u8).min().unwrap_or(0),
                    ReduceMaxU8x16 => src.into_iter().map(|b| b as u8).max().unwrap_or(0),
                    _ => unreachable!(),
                };
                vec![uval(u128::from(acc))]
            }
            ReduceAddI16x8 | ReduceMinI16x8 | ReduceMaxI16x8 => {
                let src: [i64; 8] = self.packed_input_i64_lanes(source, input_check)?;
                let acc: i16 = match op {
                    ReduceAddI16x8 => src.into_iter().fold(0i16, |a, b| a.wrapping_add(b as i16)),
                    ReduceMinI16x8 => src.into_iter().map(|b| b as i16).min().unwrap_or(0),
                    ReduceMaxI16x8 => src.into_iter().map(|b| b as i16).max().unwrap_or(0),
                    _ => unreachable!(),
                };
                vec![uval(u128::from(acc as u16))]
            }
            ReduceMinU16x8 | ReduceMaxU16x8 => {
                let src: [u64; 8] = self.packed_input_u64_lanes(source, input_check)?;
                let acc: u16 = match op {
                    ReduceMinU16x8 => src.into_iter().map(|b| b as u16).min().unwrap_or(0),
                    ReduceMaxU16x8 => src.into_iter().map(|b| b as u16).max().unwrap_or(0),
                    _ => unreachable!(),
                };
                vec![uval(u128::from(acc))]
            }
            ReduceAddI32x4 | ReduceMinI32x4 | ReduceMaxI32x4 => {
                let src: [i64; 4] = self.packed_input_i64_lanes(source, input_check)?;
                let acc: i32 = match op {
                    ReduceAddI32x4 => src.into_iter().fold(0i32, |a, b| a.wrapping_add(b as i32)),
                    ReduceMinI32x4 => src.into_iter().map(|b| b as i32).min().unwrap_or(0),
                    ReduceMaxI32x4 => src.into_iter().map(|b| b as i32).max().unwrap_or(0),
                    _ => unreachable!(),
                };
                vec![uval(u128::from(acc as u32))]
            }
            ReduceMinU32x4 | ReduceMaxU32x4 => {
                let src: [u64; 4] = self.packed_input_u64_lanes(source, input_check)?;
                let acc: u32 = match op {
                    ReduceMinU32x4 => src.into_iter().map(|b| b as u32).min().unwrap_or(0),
                    ReduceMaxU32x4 => src.into_iter().map(|b| b as u32).max().unwrap_or(0),
                    _ => unreachable!(),
                };
                vec![uval(u128::from(acc))]
            }
            LoadLeI16x8 => {
                let b: [u64; 16] = self.packed_input_u64_lanes(source, input_check)?;
                (0..8)
                    .map(|j| {
                        sval(i128::from(i16::from_le_bytes([
                            b[2 * j] as u8,
                            b[2 * j + 1] as u8,
                        ])))
                    })
                    .collect()
            }
            StoreLeI16x8 => {
                let s: [i64; 8] = self.packed_input_i64_lanes(source, input_check)?;
                let mut out = Vec::with_capacity(16);
                for v in s {
                    for byte in (v as i16).to_le_bytes() {
                        out.push(uval(u128::from(byte)));
                    }
                }
                out
            }
            LoadLeU16x8 => {
                let b: [u64; 16] = self.packed_input_u64_lanes(source, input_check)?;
                (0..8)
                    .map(|j| {
                        uval(u128::from(u16::from_le_bytes([
                            b[2 * j] as u8,
                            b[2 * j + 1] as u8,
                        ])))
                    })
                    .collect()
            }
            StoreLeU16x8 => {
                let s: [u64; 8] = self.packed_input_u64_lanes(source, input_check)?;
                let mut out = Vec::with_capacity(16);
                for v in s {
                    for byte in (v as u16).to_le_bytes() {
                        out.push(uval(u128::from(byte)));
                    }
                }
                out
            }
            LoadLeI32x4 => {
                let b: [u64; 16] = self.packed_input_u64_lanes(source, input_check)?;
                (0..4)
                    .map(|j| {
                        let k = j * 4;
                        sval(i128::from(i32::from_le_bytes([
                            b[k] as u8,
                            b[k + 1] as u8,
                            b[k + 2] as u8,
                            b[k + 3] as u8,
                        ])))
                    })
                    .collect()
            }
            StoreLeI32x4 => {
                let s: [i64; 4] = self.packed_input_i64_lanes(source, input_check)?;
                let mut out = Vec::with_capacity(16);
                for v in s {
                    for byte in (v as i32).to_le_bytes() {
                        out.push(uval(u128::from(byte)));
                    }
                }
                out
            }
            StoreLeU32x4 => {
                let s: [u64; 4] = self.packed_input_u64_lanes(source, input_check)?;
                let mut out = Vec::with_capacity(16);
                for v in s {
                    for byte in (v as u32).to_le_bytes() {
                        out.push(uval(u128::from(byte)));
                    }
                }
                out
            }
            CastU16x8ToI16x8 => {
                let s: [u64; 8] = self.packed_input_u64_lanes(source, input_check)?;
                s.into_iter()
                    .map(|v| sval(i128::from(v as u16 as i16)))
                    .collect()
            }
            CastI16x8ToU16x8 => {
                let s: [i64; 8] = self.packed_input_i64_lanes(source, input_check)?;
                s.into_iter()
                    .map(|v| uval(u128::from(v as i16 as u16)))
                    .collect()
            }
            CastU32x4ToI32x4 => {
                let s: [u64; 4] = self.packed_input_u64_lanes(source, input_check)?;
                s.into_iter()
                    .map(|v| sval(i128::from(v as u32 as i32)))
                    .collect()
            }
            CastI32x4ToU32x4 => {
                let s: [i64; 4] = self.packed_input_i64_lanes(source, input_check)?;
                s.into_iter()
                    .map(|v| uval(u128::from(v as i32 as u32)))
                    .collect()
            }
            CastU64x2ToU8x16 => {
                let s: [u64; 2] = self.packed_input_u64_lanes(source, input_check)?;
                s.into_iter()
                    .flat_map(|v| v.to_le_bytes().into_iter().map(|b| uval(u128::from(b))))
                    .collect()
            }
            CastU8x16ToU64x2 => {
                let s: [u64; 16] = self.packed_input_u64_lanes(source, input_check)?;
                let lo = u64::from_le_bytes(std::array::from_fn(|i| s[i] as u8));
                let hi = u64::from_le_bytes(std::array::from_fn(|i| s[8 + i] as u8));
                vec![uval(u128::from(lo)), uval(u128::from(hi))]
            }
            _ => return Err(malformed()),
        };
        let len = values.len() as u64;
        let snapshot = TerminalScalarArrayValue::collect(
            result.structural_type,
            Vec::new(),
            len,
            values.into_iter().map(Ok),
            self.account.as_ref(),
        )?;
        self.scalar_array_values.publish(result.place, snapshot)
    }
}

/// IEEE 754 `minNum` with deterministic signed-zero ordering (`-0.0 < +0.0`),
/// matching AArch64 `fminnm.4s` and the x86-64 `vminps` + NaN/zero fixup.
pub(super) fn ieee_min_num_f32(a: f32, b: f32) -> f32 {
    if a.is_nan() {
        b
    } else if b.is_nan() {
        a
    } else if a == 0.0 && b == 0.0 {
        if a.is_sign_negative() || b.is_sign_negative() {
            -0.0_f32
        } else {
            0.0_f32
        }
    } else if a < b {
        a
    } else {
        b
    }
}

/// IEEE 754 `maxNum` with deterministic signed-zero ordering (`+0.0 > -0.0`),
/// matching AArch64 `fmaxnm.4s` and the x86-64 `vmaxps` + NaN/zero fixup.
pub(super) fn ieee_max_num_f32(a: f32, b: f32) -> f32 {
    if a.is_nan() {
        b
    } else if b.is_nan() {
        a
    } else if a == 0.0 && b == 0.0 {
        if a.is_sign_positive() || b.is_sign_positive() {
            0.0_f32
        } else {
            -0.0_f32
        }
    } else if a > b {
        a
    } else {
        b
    }
}

/// IEEE 754 `minNum` with deterministic signed-zero ordering (`-0.0 < +0.0`),
/// matching AArch64 `fminnm.2d` and the x86-64 `vminpd` + NaN/zero fixup.
pub(super) fn ieee_min_num_f64(a: f64, b: f64) -> f64 {
    if a.is_nan() {
        b
    } else if b.is_nan() {
        a
    } else if a == 0.0 && b == 0.0 {
        if a.is_sign_negative() || b.is_sign_negative() {
            -0.0_f64
        } else {
            0.0_f64
        }
    } else if a < b {
        a
    } else {
        b
    }
}

/// IEEE 754 `maxNum` with deterministic signed-zero ordering (`+0.0 > -0.0`),
/// matching AArch64 `fmaxnm.2d` and the x86-64 `vmaxpd` + NaN/zero fixup.
pub(super) fn ieee_max_num_f64(a: f64, b: f64) -> f64 {
    if a.is_nan() {
        b
    } else if b.is_nan() {
        a
    } else if a == 0.0 && b == 0.0 {
        if a.is_sign_positive() || b.is_sign_positive() {
            0.0_f64
        } else {
            -0.0_f64
        }
    } else if a > b {
        a
    } else {
        b
    }
}

// Convert IEEE encodings directly so the result is independent of host rounding and denormal modes.
fn half_to_single(bits: u16) -> u32 {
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

fn single_to_half(bits: u32) -> u16 {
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
