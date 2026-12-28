// Lowering for `PackedFloatUnaryOperation`, `PackedFloatBinaryOperation`, and `PackedFloatTernaryOperation`.

use super::sequence_emitters::*;
use super::*;

/// Emits Wasm `0xFD` instructions for `PackedFloatUnaryOperation`.
pub fn emit_packed_float_unary(
    alloc: &mut impl SimdScratchAlloc,
    operation: PackedFloatUnaryOperation,
    source_pointer: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    match operation {
        PackedFloatUnaryOperation::ConvertF16x4ToF32x4
        | PackedFloatUnaryOperation::ConvertF32x4ToF16x4
        | PackedFloatUnaryOperation::ConvertF16x8ToF32x8
        | PackedFloatUnaryOperation::ConvertF32x8ToF16x8 => {
            unreachable!("rejected by Wasm lowering")
        }
        PackedFloatUnaryOperation::SplatF32x8 => {
            let vector_local = alloc.alloc_local(ValType::V128);
            output_instructions.extend([
                Instruction::LocalGet(source_pointer),
                v128_load32_splat(0),
                Instruction::LocalSet(vector_local),
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(vector_local),
                v128_store(0),
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(vector_local),
                v128_store(16),
            ]);
        }
        PackedFloatUnaryOperation::HsumF32x8 => {
            let vector_local = alloc.alloc_local(ValType::V128);
            let scratch_local = alloc.alloc_local(ValType::V128);
            output_instructions.extend([
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                Instruction::LocalGet(source_pointer),
                v128_load(16),
                simd_op(SUBOP_F32X4_ADD),
                Instruction::LocalTee(vector_local),
                Instruction::LocalGet(vector_local),
                // Step 1: pair adjacent lanes so `s` holds `[v0+v1, v2+v3, ...]`.
                i8x16_shuffle([4, 5, 6, 7, 12, 13, 14, 15, 4, 5, 6, 7, 12, 13, 14, 15]),
                Instruction::LocalSet(scratch_local),
            ]);
            output_instructions.extend([
                Instruction::LocalGet(vector_local),
                Instruction::LocalGet(vector_local),
                i8x16_shuffle([0, 1, 2, 3, 8, 9, 10, 11, 0, 1, 2, 3, 8, 9, 10, 11]),
                Instruction::LocalGet(scratch_local),
                simd_op(SUBOP_F32X4_ADD),
                Instruction::LocalSet(scratch_local), // lane0 = v0+v1, lane1 = v2+v3
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(scratch_local),
                Instruction::LocalGet(scratch_local),
                Instruction::LocalGet(scratch_local),
                i8x16_shuffle([4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3]),
                simd_op(SUBOP_F32X4_ADD),
                v128_store32_lane(0, 0),
            ]);
        }
        PackedFloatUnaryOperation::SqrtF32x4 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_F32X4_SQRT),
                v128_store(0),
            ]);
        }
        PackedFloatUnaryOperation::SqrtF64x2 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_F64X2_SQRT),
                v128_store(0),
            ]);
        }
        PackedFloatUnaryOperation::ConvertI32x4ToF32x4 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_F32X4_CONVERT_I32X4_S),
                v128_store(0),
            ]);
        }
        PackedFloatUnaryOperation::ConvertF32x4ToI32x4Saturating => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_I32X4_TRUNC_SAT_F32X4_S),
                v128_store(0),
            ]);
        }
        PackedFloatUnaryOperation::ConvertI32x8ToF32x8 => {
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_pointer),
                    v128_load(byte_offset),
                    simd_op(SUBOP_F32X4_CONVERT_I32X4_S),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedFloatUnaryOperation::ConvertF32x8ToI32x8Saturating => {
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_pointer),
                    v128_load(byte_offset),
                    simd_op(SUBOP_I32X4_TRUNC_SAT_F32X4_S),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedFloatUnaryOperation::NegF32x4 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_F32X4_NEG),
                v128_store(0),
            ]);
        }
        PackedFloatUnaryOperation::NegF32x8 => {
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_pointer),
                    v128_load(byte_offset),
                    simd_op(SUBOP_F32X4_NEG),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedFloatUnaryOperation::LowHalfF32x8 | PackedFloatUnaryOperation::HighHalfF32x8 => {
            let source_half_offset = if matches!(operation, PackedFloatUnaryOperation::LowHalfF32x8)
            {
                0u64
            } else {
                16u64
            };
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(source_half_offset),
                v128_store(0),
            ]);
        }
        PackedFloatUnaryOperation::ShuffleF32x4 { control } => {
            emit_shuffle_4x32(
                alloc,
                control,
                source_pointer,
                destination_pointer,
                output_instructions,
            );
        }
        PackedFloatUnaryOperation::AbsF32x4 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_F32X4_ABS),
                v128_store(0),
            ]);
        }
        PackedFloatUnaryOperation::AbsF64x2 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_F64X2_ABS),
                v128_store(0),
            ]);
        }
        PackedFloatUnaryOperation::NegF64x2 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_F64X2_NEG),
                v128_store(0),
            ]);
        }
        PackedFloatUnaryOperation::LoadLeF32x4
        | PackedFloatUnaryOperation::StoreLeF32x4
        | PackedFloatUnaryOperation::LoadLeF64x2
        | PackedFloatUnaryOperation::StoreLeF64x2 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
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
            emit_reduce_float_wasm(
                alloc,
                operation,
                source_pointer,
                destination_pointer,
                output_instructions,
            );
        }
    }
}

/// Emits Wasm `0xFD` instructions for `PackedFloatBinaryOperation`.
pub fn emit_packed_float_binary(
    alloc: &mut impl SimdScratchAlloc,
    operation: PackedFloatBinaryOperation,
    left_pointer: u32,
    right_pointer: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    match operation {
        PackedFloatBinaryOperation::AddF32x4 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F32X4_ADD,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::SubF32x4 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F32X4_SUB,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::MulF32x4 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F32X4_MUL,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::DivF32x4 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F32X4_DIV,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::AddF32x16 | PackedFloatBinaryOperation::MulF32x16 => {
            let opcode = if matches!(operation, PackedFloatBinaryOperation::AddF32x16) {
                SUBOP_F32X4_ADD
            } else {
                SUBOP_F32X4_MUL
            };
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                opcode,
                64,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::AddF32x8 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F32X4_ADD,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::SubF32x8 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F32X4_SUB,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::MulF32x8 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F32X4_MUL,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::MinF32x8 | PackedFloatBinaryOperation::MaxF32x8 => {
            let minmax_subop = if matches!(operation, PackedFloatBinaryOperation::MinF32x8) {
                SUBOP_F32X4_MIN
            } else {
                SUBOP_F32X4_MAX
            };
            let left_local = alloc.alloc_local(ValType::V128);
            let right_local = alloc.alloc_local(ValType::V128);
            // :WasmMinNum: Wasm `f32x4.{min,max}` propagate NaN, whereas Omega
            // requires IEEE-754 `minNum`/`maxNum` (returning the non-NaN lane
            // with `-0.0 < +0.0`):
            // `bitselect(bitselect(min_or_max(a, b), a, b == b), b, a == a)`.
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(left_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalSet(left_local),
                    Instruction::LocalGet(right_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalSet(right_local),
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(left_local),
                    Instruction::LocalGet(right_local),
                    simd_op(minmax_subop),
                    Instruction::LocalGet(left_local),
                    Instruction::LocalGet(right_local),
                    Instruction::LocalGet(right_local),
                    simd_op(SUBOP_F32X4_EQ),
                    simd_op(SUBOP_V128_BITSELECT),
                    Instruction::LocalGet(right_local),
                    Instruction::LocalGet(left_local),
                    Instruction::LocalGet(left_local),
                    simd_op(SUBOP_F32X4_EQ),
                    simd_op(SUBOP_V128_BITSELECT),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedFloatBinaryOperation::AddF64x2 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F64X2_ADD,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::SubF64x2 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F64X2_SUB,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::MulF64x2 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F64X2_MUL,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::DivF64x2 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F64X2_DIV,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::CmpEqF32x4 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F32X4_EQ,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::CmpLtF32x4 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F32X4_LT,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::CmpLeF32x4 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F32X4_LE,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::CmpEqF32x8 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F32X4_EQ,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::CmpLtF32x8 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F32X4_LT,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::CmpLeF32x8 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F32X4_LE,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                v128_store(0),
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                v128_store(16),
            ]);
        }
        PackedFloatBinaryOperation::CmpEqF64x2 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F64X2_EQ,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::CmpLtF64x2 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F64X2_LT,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::CmpLeF64x2 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_F64X2_LE,
                output_instructions,
            );
        }
        PackedFloatBinaryOperation::MinF32x4
        | PackedFloatBinaryOperation::MaxF32x4
        | PackedFloatBinaryOperation::MinF64x2
        | PackedFloatBinaryOperation::MaxF64x2 => {
            let (minmax_subop, eq_subop) = match operation {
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
            let left_local = alloc.alloc_local(ValType::V128);
            let right_local = alloc.alloc_local(ValType::V128);
            // :WasmMinNum
            output_instructions.extend([
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                Instruction::LocalSet(left_local),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                Instruction::LocalSet(right_local),
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_local),
                Instruction::LocalGet(right_local),
                simd_op(minmax_subop),
                Instruction::LocalGet(left_local),
                Instruction::LocalGet(right_local),
                Instruction::LocalGet(right_local),
                simd_op(eq_subop),
                simd_op(SUBOP_V128_BITSELECT),
                Instruction::LocalGet(right_local),
                Instruction::LocalGet(left_local),
                Instruction::LocalGet(left_local),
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
    operation: PackedFloatTernaryOperation,
    a_ptr: u32,
    b_ptr: u32,
    c_ptr: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    match operation {
        PackedFloatTernaryOperation::FmaF32x4 => {
            // a * b + c
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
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
            let byte_count = if matches!(operation, PackedFloatTernaryOperation::FmaF32x16) {
                64
            } else {
                32
            };
            for byte_offset in (0..byte_count).step_by(16) {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(b_ptr),
                    v128_load(byte_offset),
                    Instruction::LocalGet(c_ptr),
                    v128_load(byte_offset),
                    simd_op(SUBOP_F32X4_MUL),
                    Instruction::LocalGet(a_ptr),
                    v128_load(byte_offset),
                    simd_op(SUBOP_F32X4_ADD),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedFloatTernaryOperation::FmaF64x2 => {
            // a * b + c
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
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
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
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
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(b_ptr),
                    v128_load(byte_offset),
                    Instruction::LocalGet(c_ptr),
                    v128_load(byte_offset),
                    Instruction::LocalGet(a_ptr),
                    v128_load(byte_offset),
                    simd_op(SUBOP_V128_BITSELECT),
                    v128_store(byte_offset),
                ]);
            }
        }
    }
}
