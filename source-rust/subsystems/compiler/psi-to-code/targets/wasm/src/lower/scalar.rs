//! Portable scalar arithmetic, checked trapping integer operations, comparisons,
//! floating-point operations, and signed/unsigned/saturating conversions for Wasm.

use super::integer_arithmetic::Arithmetic;
use abstract_operations::{IntegerArithmeticOperator, IntegerShiftDirection};
use diagnostics::Diagnostic;
use semantic_vocabulary::{IeeeFloatFormat, IntegerSign, IntegerType, ScalarType};

use crate::wasm::codec::{BlockType, Instruction, ValType};

pub fn scalar_to_val_type(scalar: ScalarType, is_memory64: bool) -> ValType {
    match scalar {
        ScalarType::Boolean => ValType::I32,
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

pub fn float_to_val_type(fmt: IeeeFloatFormat) -> ValType {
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
    op: IntegerArithmeticOperator,
    ty: IntegerType,
    memory64: bool,
    left: u32,
    right: u32,
    out: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    Arithmetic::new(op, ty, memory64, left, right)?.emit_trapping(out);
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
    pub ty: IntegerType,
    pub index: u32,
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
/// the lower bound modulo 2^64 so one unsigned comparison checks both ends.
pub fn emit_checked_int_conversion(
    source: IntegerLocal,
    target: IntegerType,
    memory64: bool,
    out: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    use Instruction::*;
    checked_width(source.ty, memory64)?;
    let bits = checked_width(target, memory64)?;
    let signed = source.ty.sign() == IntegerSign::Signed;
    let target_signed = target.sign() == IntegerSign::Signed;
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
    source.load(memory64, integer_to_val_type(target, memory64), out);
    Ok(())
}
