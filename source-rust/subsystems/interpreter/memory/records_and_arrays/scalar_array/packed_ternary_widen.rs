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
}
