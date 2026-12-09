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
            types.values(),
            result.structural_type,
            op,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_integer_ternary_array_type(
                types.values(),
                ty,
                op,
                PackedArrayRole::Input,
            )
        };
        match op {
            PackedIntegerTernaryOperation::TableLookup2U8x16 => {
                let t0: [u64; 16] = self.packed_input_u64_lanes(a, input_check)?;
                let t1: [u64; 16] = self.packed_input_u64_lanes(b, input_check)?;
                let idx: [u64; 16] = self.packed_input_u64_lanes(c, input_check)?;
                let elements = (0..16).map(|i| {
                    let k = (idx[i] & 0xff) as usize;
                    let v = if k < 16 {
                        t0[k] & 0xff
                    } else if k < 32 {
                        t1[k - 16] & 0xff
                    } else {
                        0
                    };
                    Ok(TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(v)),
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
                        types.values(),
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
                        types.values(),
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
            PackedIntegerTernaryOperation::SdotAddI8x16ToI32x4 => {
                let third_check = |ty| {
                    terminal_semantics::packed_integer_ternary_array_type(
                        types.values(),
                        ty,
                        op,
                        PackedArrayRole::ThirdInput,
                    )
                };
                let av: [i64; 16] = self.packed_input_i64_lanes(a, input_check)?;
                let bv: [i64; 16] = self.packed_input_i64_lanes(b, input_check)?;
                let cv: [i64; 4] = self.packed_input_i64_lanes(c, third_check)?;
                let elements = (0..4).map(|lane| {
                    let base = lane * 4;
                    let mut sum = cv[lane] as i32;
                    for k in 0..4 {
                        let prod = i32::from(av[base + k] as i8) * i32::from(bv[base + k] as i8);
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
            types.values(),
            result.structural_type,
            op,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_integer_array_type(
                types.values(),
                ty,
                op,
                PackedArrayRole::Input,
            )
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
            types.values(),
            result.structural_type,
            op,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_integer_array_type(
                types.values(),
                ty,
                op,
                PackedArrayRole::Input,
            )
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
            types.values(),
            result.structural_type,
            op,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_integer_unary_array_type(
                types.values(),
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
                    | Bin::MaxU8x32
                    | Bin::EqualU8x32
                    | Bin::UnpackLowWordsInLanesI16x16
                    | Bin::UnpackHighWordsInLanesI16x16
                    | Bin::PackI32x8PairInLanesToI16x16Saturating
                    | Bin::UnpackLowDoublewordsInLanesI16x16
                    | Bin::UnpackHighDoublewordsInLanesI16x16
                    | Bin::UnpackLowQuadwordsInLanesI16x16
                    | Bin::UnpackHighQuadwordsInLanesI16x16
                    | Bin::NarrowPairInLanesI16x16ToU8x32Saturating),
                left,
                right,
            } => Some(self.execute_packed_int256_binary(result, *op, left, right)),
            terminal_psi::OperationKind::PackedIntegerUnary {
                operation:
                    op @ (Un::ShiftRightArithmeticI16x16 { .. }
                    | Un::ShiftRightArithmeticI32x8 { .. }
                    | Un::WidenU8x16ToI16x16
                    | Un::WidenI16x8ToI32x8),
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
            types.values(),
            result.structural_type,
            op,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_integer_array_type(
                types.values(),
                ty,
                op,
                PackedArrayRole::Input,
            )
        };
        let values: Vec<TerminalScalarValue> = match op {
            PackedIntegerBinaryOperation::WrappingAddI16x16
            | PackedIntegerBinaryOperation::WrappingSubI16x16 => {
                let l: [i64; 16] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 16] = self.packed_input_i64_lanes(right, input_check)?;
                (0..16)
                    .map(|i| {
                        let a = l[i] as i16;
                        let b = r[i] as i16;
                        let v = if matches!(op, PackedIntegerBinaryOperation::WrappingAddI16x16) {
                            a.wrapping_add(b)
                        } else {
                            a.wrapping_sub(b)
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
            PackedIntegerBinaryOperation::WrappingAddI32x8
            | PackedIntegerBinaryOperation::WrappingSubI32x8
            | PackedIntegerBinaryOperation::WrappingMulI32x8 => {
                let l: [i64; 8] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 8] = self.packed_input_i64_lanes(right, input_check)?;
                (0..8)
                    .map(|i| {
                        let a = l[i] as i32;
                        let b = r[i] as i32;
                        let v = match op {
                            PackedIntegerBinaryOperation::WrappingAddI32x8 => a.wrapping_add(b),
                            PackedIntegerBinaryOperation::WrappingSubI32x8 => a.wrapping_sub(b),
                            _ => a.wrapping_mul(b),
                        };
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
            types.values(),
            result.structural_type,
            op,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_integer_unary_array_type(
                types.values(),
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
