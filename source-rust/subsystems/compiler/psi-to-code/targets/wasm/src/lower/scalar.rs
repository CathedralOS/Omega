// Support helpers in `wasm::lower` that map Omega scalar types to Wasm value
// types and emit checked/wrapping integer arithmetic, shifts, and conversions.

use super::integer_arithmetic::Arithmetic;
use abstract_operations::{IntegerArithmeticOperator, IntegerShiftDirection};
use diagnostics::Diagnostic;
use semantic_vocabulary::{IeeeFloatFormat, IntegerSign, IntegerType, ScalarType};

use crate::wasm::codec::{BlockType, Instruction, ValType};

pub fn scalar_to_val_type(scalar: ScalarType, is_memory64: bool) -> ValType {
    match scalar {
        ScalarType::BooleanBits(_) => ValType::I32,
        ScalarType::Integer(int) => integer_to_val_type(int, is_memory64),
        ScalarType::IeeeFloat(fmt) => float_to_val_type(fmt),
        ScalarType::Callable(_) => ValType::I32,
    }
}

pub fn integer_to_val_type(int: IntegerType, is_memory64: bool) -> ValType {
    if int.is_address() {
        if is_memory64 {
            ValType::I64
        } else {
            ValType::I32
        }
    } else if int.bits().is_some_and(|bits| bits <= 32) {
        ValType::I32
    } else {
        ValType::I64
    }
}

pub const fn float_to_val_type(fmt: IeeeFloatFormat) -> ValType {
    match fmt {
        IeeeFloatFormat::Binary32 => ValType::F32,
        IeeeFloatFormat::Binary64 => ValType::F64,
    }
}

pub fn integer_bit_width(int: IntegerType, is_memory64: bool) -> u32 {
    if int.is_address() {
        if is_memory64 { 64 } else { 32 }
    } else {
        u32::from(int.bits().unwrap_or(64))
    }
}

pub fn emit_trapping_arithmetic(
    operator: IntegerArithmeticOperator,
    ty: IntegerType,
    memory64: bool,
    left: u32,
    right: u32,
    out: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    Arithmetic::new(operator, ty, memory64, left, right)?.emit_trapping(out);
    Ok(())
}

pub fn emit_trap_if_true(out: &mut Vec<Instruction>) {
    out.push(Instruction::If(BlockType::Empty));
    out.push(Instruction::Unreachable);
    out.push(Instruction::End);
}

/// Restore the declared carrier on the stack before another operation
/// observes the result through its wider Wasm local.
pub(super) fn emit_integer_carrier(ty: IntegerType, memory64: bool, out: &mut Vec<Instruction>) {
    let bits = integer_bit_width(ty, memory64);
    let signed = ty.sign() == IntegerSign::Signed;
    match (bits, signed) {
        (8, true) => out.push(Instruction::I32Extend8S),
        (16, true) => out.push(Instruction::I32Extend16S),
        (1..=31, true) => {
            let shift = Instruction::I32Const((32 - bits) as i32);
            out.extend([
                shift.clone(),
                Instruction::I32Shl,
                shift,
                Instruction::I32ShrS,
            ]);
        }
        (1..=31, false) => out.extend([
            Instruction::I32Const(((1u32 << bits) - 1) as i32),
            Instruction::I32And,
        ]),
        (33..=63, true) => {
            let shift = Instruction::I64Const(i64::from(64 - bits));
            out.extend([
                shift.clone(),
                Instruction::I64Shl,
                shift,
                Instruction::I64ShrS,
            ]);
        }
        (33..=63, false) => out.extend([
            Instruction::I64Const(((1u64 << bits) - 1) as i64),
            Instruction::I64And,
        ]),
        _ => {}
    }
}

pub(super) fn checked_width(ty: IntegerType, memory64: bool) -> Result<u32, Vec<Diagnostic>> {
    let bits = integer_bit_width(ty, memory64);
    if (1..=64).contains(&bits) && (ty.is_address() || ty.bits().is_some()) {
        Ok(bits)
    } else {
        Err(vec![Diagnostic::error(
            "Wasm integer operands require a closed width of 1 through 64 bits",
        )])
    }
}

#[derive(Clone, Copy)]
pub struct IntegerLocal {
    pub ty: IntegerType, // Declared Omega integer type; determines carrier width and sign extension.
    pub index: u32,      // Wasm local index holding the value in its wider `i32`/`i64` register.
}

impl IntegerLocal {
    fn load(self, memory64: bool, into: ValType, out: &mut Vec<Instruction>) {
        use Instruction::*;
        out.push(LocalGet(self.index));
        match (integer_to_val_type(self.ty, memory64), into) {
            (ValType::I32, ValType::I64) if self.ty.sign() == IntegerSign::Signed => {
                out.push(I64ExtendI32S)
            }
            (ValType::I32, ValType::I64) => out.push(I64ExtendI32U),
            (ValType::I64, ValType::I32) => out.push(I32WrapI64),
            _ => {}
        }
    }
}

pub(super) fn emit_exact_integer_shift(
    value: IntegerLocal,
    count: IntegerLocal,
    direction: IntegerShiftDirection,
    memory64: bool,
    out: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    use Instruction::*;
    checked_width(value.ty, memory64)?;
    checked_width(count.ty, memory64)?;
    let vt = integer_to_val_type(value.ty, memory64);
    out.push(LocalGet(value.index));
    count.load(memory64, vt, out);
    let signed = value.ty.sign() == IntegerSign::Signed;
    let left = direction == IntegerShiftDirection::Left;
    out.push(match (vt, left, signed) {
        (ValType::I32, true, _) => I32Shl,
        (ValType::I32, false, true) => I32ShrS,
        (ValType::I32, false, false) => I32ShrU,
        (_, true, _) => I64Shl,
        (_, false, true) => I64ShrS,
        (_, false, false) => I64ShrU,
    });
    Ok(())
}

pub(super) fn emit_exact_int_conversion(
    source: IntegerLocal,
    target: IntegerType,
    memory64: bool,
    out: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    checked_width(source.ty, memory64)?;
    checked_width(target, memory64)?;
    source.load(memory64, integer_to_val_type(target, memory64), out);
    Ok(())
}

pub fn emit_integer_shift(
    value: IntegerLocal,
    count: IntegerLocal,
    direction: IntegerShiftDirection,
    wrapping: bool,
    memory64: bool,
    out: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    use Instruction::*;
    let bits = checked_width(value.ty, memory64)?;
    checked_width(count.ty, memory64)?;
    let vt = integer_to_val_type(value.ty, memory64);
    if !wrapping {
        // Compare the original count before changing register widths.
        // An unsigned comparison also rejects every negative count.
        out.push(LocalGet(count.index));
        if integer_to_val_type(count.ty, memory64) == ValType::I32 {
            out.extend([I32Const(bits as i32), I32GeU]);
        } else {
            out.extend([I64Const(i64::from(bits)), I64GeU]);
        }
        emit_trap_if_true(out);
    }
    out.push(LocalGet(value.index));
    if wrapping {
        out.push(LocalGet(count.index));
        emit_wrapping_count(value.ty, count.ty, memory64, out);
    } else {
        count.load(memory64, vt, out);
    }
    let signed = value.ty.sign() == IntegerSign::Signed;
    let left = direction == IntegerShiftDirection::Left;
    out.push(match (vt, left, signed) {
        (ValType::I32, true, _) => I32Shl,
        (ValType::I32, false, true) => I32ShrS,
        (ValType::I32, false, false) => I32ShrU,
        (_, true, _) => I64Shl,
        (_, false, true) => I64ShrS,
        (_, false, false) => I64ShrU,
    });
    if left {
        emit_integer_carrier(value.ty, memory64, out);
    }
    Ok(())
}

/// Reduce the count modulo the shifted value's width. Keep the full count
/// until reduction, including negative counts and high bits of i64 operands.
fn emit_wrapping_count(
    value: IntegerType,
    count: IntegerType,
    memory64: bool,
    out: &mut Vec<Instruction>,
) {
    let width = integer_bit_width(value, memory64);
    let wide_value = integer_to_val_type(value, memory64) == ValType::I64;
    let wide_count = integer_to_val_type(count, memory64) == ValType::I64;
    if width.is_power_of_two() {
        match (wide_count, wide_value) {
            (true, false) => out.push(Instruction::I32WrapI64),
            (false, true) => out.push(Instruction::I64ExtendI32U),
            _ => {}
        }
        // WebAssembly already masks by the width of the register.
        if width < 32 {
            out.extend([
                Instruction::I32Const((width - 1) as i32),
                Instruction::I32And,
            ]);
        }
        return;
    }
    let signed = count.sign() == IntegerSign::Signed;
    if !wide_count {
        out.push(if signed {
            Instruction::I64ExtendI32S
        } else {
            Instruction::I64ExtendI32U
        });
    }
    let modulus = Instruction::I64Const(i64::from(width));
    if signed {
        // The signed remainder is in (-width, width).
        out.extend([
            modulus.clone(),
            Instruction::I64RemS,
            modulus.clone(),
            Instruction::I64Add,
        ]);
    }
    out.extend([modulus, Instruction::I64RemU]);
    if !wide_value {
        out.push(Instruction::I32WrapI64);
    }
}

/// Intersect the target interval with the source sign domain. Subtract
/// the lower bound modulo 2^64 so one unsigned comparison checks both ends,
/// eliding the check entirely when the source domain fits inside the target.
pub fn emit_checked_int_conversion(
    source: IntegerLocal,
    target: IntegerType,
    memory64: bool,
    out: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    use Instruction::*;
    let src_bits = checked_width(source.ty, memory64)?;
    let bits = checked_width(target, memory64)?;
    let signed = source.ty.sign() == IntegerSign::Signed;
    let target_signed = target.sign() == IntegerSign::Signed;
    let always_in_range = (signed == target_signed && src_bits <= bits)
        || (!signed && target_signed && src_bits < bits);
    if !always_in_range {
        if signed && !target_signed && src_bits <= bits {
            if integer_to_val_type(source.ty, memory64) == ValType::I32 {
                out.extend([LocalGet(source.index), I32Const(0), I32LtS]);
            } else {
                out.extend([LocalGet(source.index), I64Const(0), I64LtS]);
            }
            emit_trap_if_true(out);
        } else {
            let top = 1u64 << (bits - 1);
            let low = if signed && target_signed {
                top.wrapping_neg()
            } else {
                0
            };
            let high = if target_signed {
                top - 1
            } else if signed && bits == 64 {
                i64::MAX as u64
            } else {
                top | (top - 1)
            };
            let span = high.wrapping_sub(low);
            if span != u64::MAX {
                source.load(memory64, ValType::I64, out);
                if low != 0 {
                    out.extend([I64Const(low as i64), I64Sub]);
                }
                out.extend([I64Const(span as i64), I64GtU]);
                emit_trap_if_true(out);
            }
        }
    }
    source.load(memory64, integer_to_val_type(target, memory64), out);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int_ty(sign: IntegerSign, bits: u16) -> IntegerType {
        IntegerType::new(sign, bits).unwrap()
    }

    #[test]
    fn checked_int_conversion_elides_widening_and_tightens_signed_to_unsigned() {
        let u8_ty = int_ty(IntegerSign::Unsigned, 8);
        let i8_ty = int_ty(IntegerSign::Signed, 8);
        let u16_ty = int_ty(IntegerSign::Unsigned, 16);
        let i16_ty = int_ty(IntegerSign::Signed, 16);
        let u64_ty = int_ty(IntegerSign::Unsigned, 64);
        let i64_ty = int_ty(IntegerSign::Signed, 64);

        // Widening same-sign and unsigned->wider-signed need zero runtime traps.
        for (src, dst, expected) in [
            (u8_ty, u16_ty, vec![Instruction::LocalGet(0)]),
            (i8_ty, i16_ty, vec![Instruction::LocalGet(0)]),
            (u8_ty, i16_ty, vec![Instruction::LocalGet(0)]),
            (
                u8_ty,
                u64_ty,
                vec![Instruction::LocalGet(0), Instruction::I64ExtendI32U],
            ),
            (
                u8_ty,
                i64_ty,
                vec![Instruction::LocalGet(0), Instruction::I64ExtendI32U],
            ),
        ] {
            let mut out = Vec::new();
            emit_checked_int_conversion(IntegerLocal { ty: src, index: 0 }, dst, false, &mut out)
                .unwrap();
            assert_eq!(out, expected);
        }

        // Signed-to-wider-unsigned only needs a negative check in native i32/i64 width.
        let mut out = Vec::new();
        emit_checked_int_conversion(
            IntegerLocal {
                ty: i8_ty,
                index: 2,
            },
            u16_ty,
            false,
            &mut out,
        )
        .unwrap();
        assert_eq!(
            out,
            vec![
                Instruction::LocalGet(2),
                Instruction::I32Const(0),
                Instruction::I32LtS,
                Instruction::If(BlockType::Empty),
                Instruction::Unreachable,
                Instruction::End,
                Instruction::LocalGet(2),
            ]
        );

        // Narrowing i64 -> i8 still emits the full shifted unsigned span check.
        out.clear();
        emit_checked_int_conversion(
            IntegerLocal {
                ty: i64_ty,
                index: 1,
            },
            i8_ty,
            false,
            &mut out,
        )
        .unwrap();
        assert!(out.contains(&Instruction::I64GtU));
        assert!(out.contains(&Instruction::Unreachable));
        assert_eq!(out.last(), Some(&Instruction::I32WrapI64));
    }
}
