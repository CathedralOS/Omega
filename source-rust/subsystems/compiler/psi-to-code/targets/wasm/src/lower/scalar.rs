//! Portable scalar arithmetic, checked trapping integer operations, comparisons,
//! floating-point operations, and signed/unsigned/saturating conversions for Wasm.

use semantic_vocabulary::{IeeeFloatFormat, IntegerSign, IntegerType, ScalarType};
use terminal_psi::TrappingIntegerPrimitive;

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

/// Emits checked trapping integer operation assuming operands `[lhs, rhs]` (or `[operand]`)
/// are stored in `lhs_local` / `rhs_local` (`I32` for <=32 bits, `I64` for 64 bits), pushing the
/// result onto the Wasm stack (or executing `unreachable` on overflow / div-by-zero / out-of-range).
pub fn emit_trapping_integer_op(
    prim: TrappingIntegerPrimitive,
    int_ty: IntegerType,
    is_memory64: bool,
    lhs_local: u32,
    rhs_local: Option<u32>,
    tmp_i64_a: u32,
    tmp_i64_b: u32,
    tmp_i64_res: u32,
    out: &mut Vec<Instruction>,
) {
    let bits = integer_bit_width(int_ty, is_memory64);
    let signed = int_ty.sign() == IntegerSign::Signed;
    let wasm_ty = integer_to_val_type(int_ty, is_memory64);

    let load_as_i64 = |loc: u32, out: &mut Vec<Instruction>| {
        out.push(Instruction::LocalGet(loc));
        if wasm_ty == ValType::I32 {
            if signed {
                out.push(Instruction::I64ExtendI32S);
            } else {
                out.push(Instruction::I64ExtendI32U);
            }
        }
    };

    match prim {
        TrappingIntegerPrimitive::Add => {
            let rhs = rhs_local.expect("binary add rhs");
            if bits < 64 {
                load_as_i64(lhs_local, out);
                load_as_i64(rhs, out);
                out.push(Instruction::I64Add);
                out.push(Instruction::LocalTee(tmp_i64_res));
                emit_trap_if_out_of_range_i64(bits, signed, out);
                out.push(Instruction::LocalGet(tmp_i64_res));
                if wasm_ty == ValType::I32 {
                    out.push(Instruction::I32WrapI64);
                }
            } else if signed {
                out.push(Instruction::LocalGet(lhs_local));
                out.push(Instruction::LocalGet(rhs));
                out.push(Instruction::I64Add);
                out.push(Instruction::LocalTee(tmp_i64_res));
                out.push(Instruction::LocalGet(lhs_local));
                out.push(Instruction::LocalGet(tmp_i64_res));
                out.push(Instruction::I64Xor);
                out.push(Instruction::LocalGet(rhs));
                out.push(Instruction::LocalGet(tmp_i64_res));
                out.push(Instruction::I64Xor);
                out.push(Instruction::I64And);
                out.push(Instruction::I64Const(0));
                out.push(Instruction::I64LtS);
                emit_trap_if_true(out);
                out.push(Instruction::LocalGet(tmp_i64_res));
            } else {
                out.push(Instruction::LocalGet(lhs_local));
                out.push(Instruction::LocalGet(rhs));
                out.push(Instruction::I64Add);
                out.push(Instruction::LocalTee(tmp_i64_res));
                out.push(Instruction::LocalGet(lhs_local));
                out.push(Instruction::I64LtU);
                emit_trap_if_true(out);
                out.push(Instruction::LocalGet(tmp_i64_res));
            }
        }
        TrappingIntegerPrimitive::Subtract => {
            let rhs = rhs_local.expect("binary sub rhs");
            if bits < 64 {
                load_as_i64(lhs_local, out);
                load_as_i64(rhs, out);
                out.push(Instruction::I64Sub);
                out.push(Instruction::LocalTee(tmp_i64_res));
                emit_trap_if_out_of_range_i64(bits, signed, out);
                out.push(Instruction::LocalGet(tmp_i64_res));
                if wasm_ty == ValType::I32 {
                    out.push(Instruction::I32WrapI64);
                }
            } else if signed {
                out.push(Instruction::LocalGet(lhs_local));
                out.push(Instruction::LocalGet(rhs));
                out.push(Instruction::I64Sub);
                out.push(Instruction::LocalTee(tmp_i64_res));
                out.push(Instruction::LocalGet(lhs_local));
                out.push(Instruction::LocalGet(rhs));
                out.push(Instruction::I64Xor);
                out.push(Instruction::LocalGet(lhs_local));
                out.push(Instruction::LocalGet(tmp_i64_res));
                out.push(Instruction::I64Xor);
                out.push(Instruction::I64And);
                out.push(Instruction::I64Const(0));
                out.push(Instruction::I64LtS);
                emit_trap_if_true(out);
                out.push(Instruction::LocalGet(tmp_i64_res));
            } else {
                out.push(Instruction::LocalGet(lhs_local));
                out.push(Instruction::LocalGet(rhs));
                out.push(Instruction::I64LtU);
                emit_trap_if_true(out);
                out.push(Instruction::LocalGet(lhs_local));
                out.push(Instruction::LocalGet(rhs));
                out.push(Instruction::I64Sub);
            }
        }
        TrappingIntegerPrimitive::Multiply => {
            let rhs = rhs_local.expect("binary mul rhs");
            if bits <= 32 {
                load_as_i64(lhs_local, out);
                load_as_i64(rhs, out);
                out.push(Instruction::I64Mul);
                out.push(Instruction::LocalTee(tmp_i64_res));
                emit_trap_if_out_of_range_i64(bits, signed, out);
                out.push(Instruction::LocalGet(tmp_i64_res));
                out.push(Instruction::I32WrapI64);
            } else if signed {
                out.push(Instruction::LocalGet(lhs_local));
                out.push(Instruction::LocalGet(rhs));
                out.push(Instruction::I64Mul);
                out.push(Instruction::LocalSet(tmp_i64_res));

                out.push(Instruction::LocalGet(lhs_local));
                out.push(Instruction::I64Const(0));
                out.push(Instruction::I64Ne);
                out.push(Instruction::If(BlockType::Empty));
                {
                    out.push(Instruction::LocalGet(lhs_local));
                    out.push(Instruction::I64Const(-1));
                    out.push(Instruction::I64Eq);
                    out.push(Instruction::LocalGet(rhs));
                    out.push(Instruction::I64Const(i64::MIN));
                    out.push(Instruction::I64Eq);
                    out.push(Instruction::I32And);
                    emit_trap_if_true(out);

                    out.push(Instruction::LocalGet(tmp_i64_res));
                    out.push(Instruction::LocalGet(lhs_local));
                    out.push(Instruction::I64DivS);
                    out.push(Instruction::LocalGet(rhs));
                    out.push(Instruction::I64Ne);
                    emit_trap_if_true(out);
                }
                out.push(Instruction::End);
                out.push(Instruction::LocalGet(tmp_i64_res));
            } else {
                out.push(Instruction::LocalGet(lhs_local));
                out.push(Instruction::LocalGet(rhs));
                out.push(Instruction::I64Mul);
                out.push(Instruction::LocalSet(tmp_i64_res));

                out.push(Instruction::LocalGet(lhs_local));
                out.push(Instruction::I64Const(0));
                out.push(Instruction::I64Ne);
                out.push(Instruction::If(BlockType::Empty));
                {
                    out.push(Instruction::LocalGet(tmp_i64_res));
                    out.push(Instruction::LocalGet(lhs_local));
                    out.push(Instruction::I64DivU);
                    out.push(Instruction::LocalGet(rhs));
                    out.push(Instruction::I64Ne);
                    emit_trap_if_true(out);
                }
                out.push(Instruction::End);
                out.push(Instruction::LocalGet(tmp_i64_res));
            }
        }
        TrappingIntegerPrimitive::Divide => {
            let rhs = rhs_local.expect("binary div rhs");
            let _ = (tmp_i64_a, tmp_i64_b);
            if wasm_ty == ValType::I32 {
                out.push(Instruction::LocalGet(rhs));
                out.push(Instruction::I32Eqz);
                emit_trap_if_true(out);
                if signed {
                    load_as_i64(lhs_local, out);
                    load_as_i64(rhs, out);
                    out.push(Instruction::I64DivS);
                    out.push(Instruction::LocalTee(tmp_i64_res));
                    emit_trap_if_out_of_range_i64(bits, true, out);
                    out.push(Instruction::LocalGet(tmp_i64_res));
                    out.push(Instruction::I32WrapI64);
                } else {
                    out.push(Instruction::LocalGet(lhs_local));
                    out.push(Instruction::LocalGet(rhs));
                    out.push(Instruction::I32DivU);
                }
            } else {
                out.push(Instruction::LocalGet(lhs_local));
                out.push(Instruction::LocalGet(rhs));
                out.push(if signed {
                    Instruction::I64DivS
                } else {
                    Instruction::I64DivU
                });
            }
        }
        TrappingIntegerPrimitive::Remainder => {
            let rhs = rhs_local.expect("binary rem rhs");
            if wasm_ty == ValType::I32 {
                out.push(Instruction::LocalGet(lhs_local));
                out.push(Instruction::LocalGet(rhs));
                out.push(if signed {
                    Instruction::I32RemS
                } else {
                    Instruction::I32RemU
                });
            } else {
                out.push(Instruction::LocalGet(lhs_local));
                out.push(Instruction::LocalGet(rhs));
                out.push(if signed {
                    Instruction::I64RemS
                } else {
                    Instruction::I64RemU
                });
            }
        }
        TrappingIntegerPrimitive::ShiftLeft => {
            let rhs = rhs_local.expect("shl count");
            out.push(Instruction::LocalGet(rhs));
            out.push(if wasm_ty == ValType::I32 {
                Instruction::I32Const(bits as i32)
            } else {
                Instruction::I64Const(i64::from(bits))
            });
            out.push(if wasm_ty == ValType::I32 {
                Instruction::I32GeU
            } else {
                Instruction::I64GeU
            });
            emit_trap_if_true(out);

            out.push(Instruction::LocalGet(lhs_local));
            out.push(Instruction::LocalGet(rhs));
            out.push(if wasm_ty == ValType::I32 {
                Instruction::I32Shl
            } else {
                Instruction::I64Shl
            });
            emit_integer_carrier(int_ty, is_memory64, out);
        }
        TrappingIntegerPrimitive::ShiftRight => {
            let rhs = rhs_local.expect("shr count");
            out.push(Instruction::LocalGet(rhs));
            out.push(if wasm_ty == ValType::I32 {
                Instruction::I32Const(bits as i32)
            } else {
                Instruction::I64Const(i64::from(bits))
            });
            out.push(if wasm_ty == ValType::I32 {
                Instruction::I32GeU
            } else {
                Instruction::I64GeU
            });
            emit_trap_if_true(out);

            out.push(Instruction::LocalGet(lhs_local));
            out.push(Instruction::LocalGet(rhs));
            out.push(match (wasm_ty, signed) {
                (ValType::I32, true) => Instruction::I32ShrS,
                (ValType::I32, false) => Instruction::I32ShrU,
                (_, true) => Instruction::I64ShrS,
                (_, false) => Instruction::I64ShrU,
            });
        }
        TrappingIntegerPrimitive::Convert => {
            out.push(Instruction::LocalGet(lhs_local));
        }
    }
}

pub fn emit_trap_if_out_of_range_i64(bits: u32, signed: bool, out: &mut Vec<Instruction>) {
    if bits >= 64 {
        out.push(Instruction::Drop);
        return;
    }
    if signed {
        let min_val = -(1i64 << (bits - 1));
        let max_val = (1i64 << (bits - 1)) - 1;
        out.push(Instruction::I64Const(min_val));
        out.push(Instruction::I64Sub);
        out.push(Instruction::I64Const(max_val - min_val));
        out.push(Instruction::I64GtU);
        emit_trap_if_true(out);
    } else {
        let max_val = (1u64 << bits) - 1;
        out.push(Instruction::I64Const(max_val as i64));
        out.push(Instruction::I64GtU);
        emit_trap_if_true(out);
    }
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

/// Reduce the count modulo the shifted value's width. Keep the full count
/// until reduction, including negative counts and high bits of i64 operands.
pub(super) fn emit_wrapping_count(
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

pub fn emit_checked_int_conversion(
    src_ty: IntegerType,
    dst_ty: IntegerType,
    is_memory64: bool,
    src_local: u32,
    tmp_i64: u32,
    out: &mut Vec<Instruction>,
) {
    let src_wasm = integer_to_val_type(src_ty, is_memory64);
    let dst_wasm = integer_to_val_type(dst_ty, is_memory64);
    let dst_bits = integer_bit_width(dst_ty, is_memory64);
    let src_signed = src_ty.sign() == IntegerSign::Signed;
    let dst_signed = dst_ty.sign() == IntegerSign::Signed;

    out.push(Instruction::LocalGet(src_local));
    if src_wasm == ValType::I32 {
        out.push(if src_signed {
            Instruction::I64ExtendI32S
        } else {
            Instruction::I64ExtendI32U
        });
    }
    out.push(Instruction::LocalSet(tmp_i64));

    if src_signed && !dst_signed {
        out.push(Instruction::LocalGet(tmp_i64));
        out.push(Instruction::I64Const(0));
        out.push(Instruction::I64LtS);
        emit_trap_if_true(out);
    }
    if !src_signed && dst_signed && integer_bit_width(src_ty, is_memory64) >= 64 && dst_bits == 64 {
        out.push(Instruction::LocalGet(tmp_i64));
        out.push(Instruction::I64Const(0));
        out.push(Instruction::I64LtS);
        emit_trap_if_true(out);
    }

    if dst_bits < 64 {
        if src_signed || !dst_signed {
            out.push(Instruction::LocalGet(tmp_i64));
            emit_trap_if_out_of_range_i64(dst_bits, dst_signed, out);
        } else {
            let max_pos = (1u64 << (dst_bits - 1)) - 1;
            out.push(Instruction::LocalGet(tmp_i64));
            out.push(Instruction::I64Const(max_pos as i64));
            out.push(Instruction::I64GtU);
            emit_trap_if_true(out);
        }
    }

    out.push(Instruction::LocalGet(tmp_i64));
    if dst_wasm == ValType::I32 {
        out.push(Instruction::I32WrapI64);
    }
}
