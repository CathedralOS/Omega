// Lowering for `PackedFloatUnaryOperation`, `PackedFloatBinaryOperation`, and `PackedFloatTernaryOperation`.

use super::helpers::*;
use super::*;

/// Emits Wasm `0xFD` instructions for `PackedFloatUnaryOperation`.
pub fn emit_packed_float_unary(
    alloc: &mut impl SimdScratchAlloc,
    op: PackedFloatUnaryOperation,
    src_ptr: u32,
    dst_ptr: u32,
    out: &mut Vec<Instruction>,
) {
    match op {
        PackedFloatUnaryOperation::ConvertF16x4ToF32x4
        | PackedFloatUnaryOperation::ConvertF32x4ToF16x4
        | PackedFloatUnaryOperation::ConvertF16x8ToF32x8
        | PackedFloatUnaryOperation::ConvertF32x8ToF16x8 => {
            unreachable!("rejected by Wasm lowering")
        }
        PackedFloatUnaryOperation::SplatF32x8 => {
            let v = alloc.alloc_local(ValType::V128);
            out.extend([
                Instruction::LocalGet(src_ptr),
                v128_load32_splat(0),
                Instruction::LocalSet(v),
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(v),
                v128_store(0),
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(v),
                v128_store(16),
            ]);
        }
        PackedFloatUnaryOperation::HsumF32x8 => {
            let v = alloc.alloc_local(ValType::V128);
            let s = alloc.alloc_local(ValType::V128);
            out.extend([
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                Instruction::LocalGet(src_ptr),
                v128_load(16),
                simd_op(SUBOP_F32X4_ADD),
                Instruction::LocalTee(v),
                Instruction::LocalGet(v),
                // Step 1: pair adjacent lanes so `s` holds `[v0+v1, v2+v3, ...]`.
                i8x16_shuffle([4, 5, 6, 7, 12, 13, 14, 15, 4, 5, 6, 7, 12, 13, 14, 15]),
                Instruction::LocalSet(s),
            ]);
            out.extend([
                Instruction::LocalGet(v),
                Instruction::LocalGet(v),
                i8x16_shuffle([0, 1, 2, 3, 8, 9, 10, 11, 0, 1, 2, 3, 8, 9, 10, 11]),
                Instruction::LocalGet(s),
                simd_op(SUBOP_F32X4_ADD),
                Instruction::LocalSet(s), // lane0 = v0+v1, lane1 = v2+v3
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(s),
                Instruction::LocalGet(s),
                Instruction::LocalGet(s),
                i8x16_shuffle([4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3]),
                simd_op(SUBOP_F32X4_ADD),
                v128_store32_lane(0, 0),
            ]);
        }
        PackedFloatUnaryOperation::SqrtF32x4 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_F32X4_SQRT),
                v128_store(0),
            ]);
        }
        PackedFloatUnaryOperation::SqrtF64x2 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_F64X2_SQRT),
                v128_store(0),
            ]);
        }
        PackedFloatUnaryOperation::ConvertI32x4ToF32x4 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_F32X4_CONVERT_I32X4_S),
                v128_store(0),
            ]);
        }
        PackedFloatUnaryOperation::ConvertF32x4ToI32x4Saturating => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_I32X4_TRUNC_SAT_F32X4_S),
                v128_store(0),
            ]);
        }
        PackedFloatUnaryOperation::ConvertI32x8ToF32x8 => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(src_ptr),
                    v128_load(off),
                    simd_op(SUBOP_F32X4_CONVERT_I32X4_S),
                    v128_store(off),
                ]);
            }
        }
        PackedFloatUnaryOperation::ConvertF32x8ToI32x8Saturating => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(src_ptr),
                    v128_load(off),
                    simd_op(SUBOP_I32X4_TRUNC_SAT_F32X4_S),
                    v128_store(off),
                ]);
            }
        }
        PackedFloatUnaryOperation::NegF32x4 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_F32X4_NEG),
                v128_store(0),
            ]);
        }
        PackedFloatUnaryOperation::NegF32x8 => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(src_ptr),
                    v128_load(off),
                    simd_op(SUBOP_F32X4_NEG),
                    v128_store(off),
                ]);
            }
        }
        PackedFloatUnaryOperation::LowHalfF32x8 | PackedFloatUnaryOperation::HighHalfF32x8 => {
            let src_off = if matches!(op, PackedFloatUnaryOperation::LowHalfF32x8) {
                0u64
            } else {
                16u64
            };
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(src_off),
                v128_store(0),
            ]);
        }
        PackedFloatUnaryOperation::ShuffleF32x4 { control } => {
            emit_shuffle_4x32(alloc, control, src_ptr, dst_ptr, out);
        }
        PackedFloatUnaryOperation::AbsF32x4 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_F32X4_ABS),
                v128_store(0),
            ]);
        }
        PackedFloatUnaryOperation::AbsF64x2 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_F64X2_ABS),
                v128_store(0),
            ]);
        }
        PackedFloatUnaryOperation::NegF64x2 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_F64X2_NEG),
                v128_store(0),
            ]);
        }
        PackedFloatUnaryOperation::LoadLeF32x4
        | PackedFloatUnaryOperation::StoreLeF32x4
        | PackedFloatUnaryOperation::LoadLeF64x2
        | PackedFloatUnaryOperation::StoreLeF64x2 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                v128_store(0),
            ]);
        }
        PackedFloatUnaryOperation::HsumF32x4
        | PackedFloatUnaryOperation::HminF32x4
        | PackedFloatUnaryOperation::HmaxF32x4
        | PackedFloatUnaryOperation::HsumF64x2
        | PackedFloatUnaryOperation::HminF64x2
        | PackedFloatUnaryOperation::HmaxF64x2 => {
            emit_reduce_float_wasm(alloc, op, src_ptr, dst_ptr, out);
        }
    }
}

/// Emits Wasm `0xFD` instructions for `PackedFloatBinaryOperation`.
pub fn emit_packed_float_binary(
    alloc: &mut impl SimdScratchAlloc,
    op: PackedFloatBinaryOperation,
    left_ptr: u32,
    right_ptr: u32,
    dst_ptr: u32,
    out: &mut Vec<Instruction>,
) {
    match op {
        PackedFloatBinaryOperation::AddF32x4 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F32X4_ADD, out);
        }
        PackedFloatBinaryOperation::SubF32x4 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F32X4_SUB, out);
        }
        PackedFloatBinaryOperation::MulF32x4 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F32X4_MUL, out);
        }
        PackedFloatBinaryOperation::DivF32x4 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F32X4_DIV, out);
        }
        PackedFloatBinaryOperation::AddF32x16 | PackedFloatBinaryOperation::MulF32x16 => {
            let opcode = if matches!(op, PackedFloatBinaryOperation::AddF32x16) {
                SUBOP_F32X4_ADD
            } else {
                SUBOP_F32X4_MUL
            };
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, opcode, 64, out);
        }
        PackedFloatBinaryOperation::AddF32x8 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F32X4_ADD, out);
        }
        PackedFloatBinaryOperation::SubF32x8 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F32X4_SUB, out);
        }
        PackedFloatBinaryOperation::MulF32x8 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F32X4_MUL, out);
        }
        PackedFloatBinaryOperation::MinF32x8 | PackedFloatBinaryOperation::MaxF32x8 => {
            let minmax_subop = if matches!(op, PackedFloatBinaryOperation::MinF32x8) {
                SUBOP_F32X4_MIN
            } else {
                SUBOP_F32X4_MAX
            };
            let a = alloc.alloc_local(ValType::V128);
            let b = alloc.alloc_local(ValType::V128);
            // :WasmMinNum: Wasm `f32x4.{min,max}` propagate NaN, whereas Omega
            // requires IEEE-754 `minNum`/`maxNum` (returning the non-NaN lane
            // with `-0.0 < +0.0`):
            // `bitselect(bitselect(min_or_max(a, b), a, b == b), b, a == a)`.
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(left_ptr),
                    v128_load(off),
                    Instruction::LocalSet(a),
                    Instruction::LocalGet(right_ptr),
                    v128_load(off),
                    Instruction::LocalSet(b),
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(a),
                    Instruction::LocalGet(b),
                    simd_op(minmax_subop),
                    Instruction::LocalGet(a),
                    Instruction::LocalGet(b),
                    Instruction::LocalGet(b),
                    simd_op(SUBOP_F32X4_EQ),
                    simd_op(SUBOP_V128_BITSELECT),
                    Instruction::LocalGet(b),
                    Instruction::LocalGet(a),
                    Instruction::LocalGet(a),
                    simd_op(SUBOP_F32X4_EQ),
                    simd_op(SUBOP_V128_BITSELECT),
                    v128_store(off),
                ]);
            }
        }
        PackedFloatBinaryOperation::AddF64x2 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F64X2_ADD, out);
        }
        PackedFloatBinaryOperation::SubF64x2 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F64X2_SUB, out);
        }
        PackedFloatBinaryOperation::MulF64x2 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F64X2_MUL, out);
        }
        PackedFloatBinaryOperation::DivF64x2 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F64X2_DIV, out);
        }
        PackedFloatBinaryOperation::CmpEqF32x4 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F32X4_EQ, out);
        }
        PackedFloatBinaryOperation::CmpLtF32x4 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F32X4_LT, out);
        }
        PackedFloatBinaryOperation::CmpLeF32x4 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F32X4_LE, out);
        }
        PackedFloatBinaryOperation::CmpEqF32x8 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F32X4_EQ, out);
        }
        PackedFloatBinaryOperation::CmpLtF32x8 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F32X4_LT, out);
        }
        PackedFloatBinaryOperation::CmpLeF32x8 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F32X4_LE, out);
        }
        PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                v128_store(0),
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                v128_store(16),
            ]);
        }
        PackedFloatBinaryOperation::CmpEqF64x2 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F64X2_EQ, out);
        }
        PackedFloatBinaryOperation::CmpLtF64x2 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F64X2_LT, out);
        }
        PackedFloatBinaryOperation::CmpLeF64x2 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_F64X2_LE, out);
        }
        PackedFloatBinaryOperation::MinF32x4
        | PackedFloatBinaryOperation::MaxF32x4
        | PackedFloatBinaryOperation::MinF64x2
        | PackedFloatBinaryOperation::MaxF64x2 => {
            let (minmax_subop, eq_subop) = match op {
                PackedFloatBinaryOperation::MinF32x4 => (SUBOP_F32X4_MIN, SUBOP_F32X4_EQ),
                PackedFloatBinaryOperation::MaxF32x4 => (SUBOP_F32X4_MAX, SUBOP_F32X4_EQ),
                PackedFloatBinaryOperation::MinF64x2 => (SUBOP_F64X2_MIN, SUBOP_F64X2_EQ),
                PackedFloatBinaryOperation::MaxF64x2 => (SUBOP_F64X2_MAX, SUBOP_F64X2_EQ),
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
                | PackedFloatBinaryOperation::CmpEqF64x2
                | PackedFloatBinaryOperation::CmpLtF64x2
                | PackedFloatBinaryOperation::CmpLeF64x2
                | PackedFloatBinaryOperation::MinF32x8
                | PackedFloatBinaryOperation::MaxF32x8
                | PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8
                | PackedFloatBinaryOperation::CmpEqF32x8
                | PackedFloatBinaryOperation::CmpLtF32x8
                | PackedFloatBinaryOperation::CmpLeF32x8 => unreachable!(),
            };
            let a = alloc.alloc_local(ValType::V128);
            let b = alloc.alloc_local(ValType::V128);
            // :WasmMinNum
            out.extend([
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                Instruction::LocalSet(a),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                Instruction::LocalSet(b),
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(a),
                Instruction::LocalGet(b),
                simd_op(minmax_subop),
                Instruction::LocalGet(a),
                Instruction::LocalGet(b),
                Instruction::LocalGet(b),
                simd_op(eq_subop),
                simd_op(SUBOP_V128_BITSELECT),
                Instruction::LocalGet(b),
                Instruction::LocalGet(a),
                Instruction::LocalGet(a),
                simd_op(eq_subop),
                simd_op(SUBOP_V128_BITSELECT),
                v128_store(0),
            ]);
        }
    }
}

/// Emits Wasm `0xFD` instructions for `PackedFloatTernaryOperation`.
pub fn emit_packed_float_ternary(
    _alloc: &mut impl SimdScratchAlloc,
    op: PackedFloatTernaryOperation,
    a_ptr: u32,
    b_ptr: u32,
    c_ptr: u32,
    dst_ptr: u32,
    out: &mut Vec<Instruction>,
) {
    match op {
        PackedFloatTernaryOperation::FmaF32x4 => {
            // a * b + c
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(a_ptr),
                v128_load(0),
                Instruction::LocalGet(b_ptr),
                v128_load(0),
                simd_op(SUBOP_F32X4_MUL),
                Instruction::LocalGet(c_ptr),
                v128_load(0),
                simd_op(SUBOP_F32X4_ADD),
                v128_store(0),
            ]);
        }
        PackedFloatTernaryOperation::FmaF32x8 | PackedFloatTernaryOperation::FmaF32x16 => {
            // In PackedFloatTernaryOperation::FmaF32x8, operand 0 (`a_ptr`) is the accumulator,
            // and operands 1, 2 (`b_ptr`, `c_ptr`) are multiplied: `b * c + a`.
            let byte_count = if matches!(op, PackedFloatTernaryOperation::FmaF32x16) {
                64
            } else {
                32
            };
            for off in (0..byte_count).step_by(16) {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(b_ptr),
                    v128_load(off),
                    Instruction::LocalGet(c_ptr),
                    v128_load(off),
                    simd_op(SUBOP_F32X4_MUL),
                    Instruction::LocalGet(a_ptr),
                    v128_load(off),
                    simd_op(SUBOP_F32X4_ADD),
                    v128_store(off),
                ]);
            }
        }
        PackedFloatTernaryOperation::FmaF64x2 => {
            // a * b + c
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(a_ptr),
                v128_load(0),
                Instruction::LocalGet(b_ptr),
                v128_load(0),
                simd_op(SUBOP_F64X2_MUL),
                Instruction::LocalGet(c_ptr),
                v128_load(0),
                simd_op(SUBOP_F64X2_ADD),
                v128_store(0),
            ]);
        }
        PackedFloatTernaryOperation::BitSelectF32x4 => {
            // v128.bitselect(when_true=b, when_false=c, mask=a)
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(b_ptr),
                v128_load(0),
                Instruction::LocalGet(c_ptr),
                v128_load(0),
                Instruction::LocalGet(a_ptr),
                v128_load(0),
                simd_op(SUBOP_V128_BITSELECT),
                v128_store(0),
            ]);
        }
        PackedFloatTernaryOperation::BitSelectF32x8 => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(b_ptr),
                    v128_load(off),
                    Instruction::LocalGet(c_ptr),
                    v128_load(off),
                    Instruction::LocalGet(a_ptr),
                    v128_load(off),
                    simd_op(SUBOP_V128_BITSELECT),
                    v128_store(off),
                ]);
            }
        }
    }
}
