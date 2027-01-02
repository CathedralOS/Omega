// Lowering for `PackedFloatUnaryOperation`, `PackedFloatBinaryOperation`, and `PackedFloatTernaryOperation`.

use super::sequence_emitters::*;
use super::*;

fn emit_chunked_float_minmax_num(
    alloc: &mut impl SimdScratchAlloc,
    left_pointer: u32,
    right_pointer: u32,
    destination_pointer: u32,
    (minmax_subop, eq_subop): (u32, u32),
    byte_count: u64,
    output_instructions: &mut Vec<Instruction>,
) {
    let left_vector_local = alloc.alloc_local(ValType::V128);
    let right_vector_local = alloc.alloc_local(ValType::V128);
    // :WasmMinNum
    for byte_offset in (0..byte_count).step_by(16) {
        output_instructions.extend([
            Instruction::LocalGet(left_pointer),
            v128_load(byte_offset),
            Instruction::LocalSet(left_vector_local),
            Instruction::LocalGet(right_pointer),
            v128_load(byte_offset),
            Instruction::LocalSet(right_vector_local),
            Instruction::LocalGet(destination_pointer),
        ]);
        emit_float_minmax_num_pair(
            left_vector_local,
            right_vector_local,
            minmax_subop,
            eq_subop,
            output_instructions,
        );
        output_instructions.push(v128_store(byte_offset));
    }
}

fn emit_chunked_fma(
    mul_left_pointer: u32,
    mul_right_pointer: u32,
    add_pointer: u32,
    destination_pointer: u32,
    (mul_subop, add_subop): (u32, u32),
    byte_count: u64,
    output_instructions: &mut Vec<Instruction>,
) {
    for byte_offset in (0..byte_count).step_by(16) {
        output_instructions.extend([
            Instruction::LocalGet(destination_pointer),
            Instruction::LocalGet(mul_left_pointer),
            v128_load(byte_offset),
            Instruction::LocalGet(mul_right_pointer),
            v128_load(byte_offset),
            simd_op(mul_subop),
            Instruction::LocalGet(add_pointer),
            v128_load(byte_offset),
            simd_op(add_subop),
            v128_store(byte_offset),
        ]);
    }
}

fn emit_chunked_bitselect(
    mask_pointer: u32,
    when_true_pointer: u32,
    when_false_pointer: u32,
    destination_pointer: u32,
    byte_count: u64,
    output_instructions: &mut Vec<Instruction>,
) {
    for byte_offset in (0..byte_count).step_by(16) {
        output_instructions.extend([
            Instruction::LocalGet(destination_pointer),
            Instruction::LocalGet(when_true_pointer),
            v128_load(byte_offset),
            Instruction::LocalGet(when_false_pointer),
            v128_load(byte_offset),
            Instruction::LocalGet(mask_pointer),
            v128_load(byte_offset),
            simd_op(SUBOP_V128_BITSELECT),
            v128_store(byte_offset),
        ]);
    }
}

/// Emits Wasm `0xFD` instructions for `PackedFloatUnaryOperation`.
pub fn emit_packed_float_unary(
    alloc: &mut impl SimdScratchAlloc,
    operation: PackedFloatUnaryOperation,
    source_pointer: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    use PackedFloatUnaryOperation as Op;

    match operation {
        Op::ConvertF16x4ToF32x4
        | Op::ConvertF32x4ToF16x4
        | Op::ConvertF16x8ToF32x8
        | Op::ConvertF32x8ToF16x8 => unreachable!("rejected by Wasm lowering"),

        Op::SqrtF32x4 => emit_chunked_unary_op(
            source_pointer,
            destination_pointer,
            SUBOP_F32X4_SQRT,
            16,
            output_instructions,
        ),
        Op::SqrtF64x2 => emit_chunked_unary_op(
            source_pointer,
            destination_pointer,
            SUBOP_F64X2_SQRT,
            16,
            output_instructions,
        ),
        Op::ConvertI32x4ToF32x4 => emit_chunked_unary_op(
            source_pointer,
            destination_pointer,
            SUBOP_F32X4_CONVERT_I32X4_S,
            16,
            output_instructions,
        ),
        Op::ConvertF32x4ToI32x4Saturating => emit_chunked_unary_op(
            source_pointer,
            destination_pointer,
            SUBOP_I32X4_TRUNC_SAT_F32X4_S,
            16,
            output_instructions,
        ),
        Op::ConvertI32x8ToF32x8 => emit_chunked_unary_op(
            source_pointer,
            destination_pointer,
            SUBOP_F32X4_CONVERT_I32X4_S,
            32,
            output_instructions,
        ),
        Op::ConvertF32x8ToI32x8Saturating => emit_chunked_unary_op(
            source_pointer,
            destination_pointer,
            SUBOP_I32X4_TRUNC_SAT_F32X4_S,
            32,
            output_instructions,
        ),
        Op::NegF32x4 => emit_chunked_unary_op(
            source_pointer,
            destination_pointer,
            SUBOP_F32X4_NEG,
            16,
            output_instructions,
        ),
        Op::NegF32x8 => emit_chunked_unary_op(
            source_pointer,
            destination_pointer,
            SUBOP_F32X4_NEG,
            32,
            output_instructions,
        ),
        Op::AbsF32x4 => emit_chunked_unary_op(
            source_pointer,
            destination_pointer,
            SUBOP_F32X4_ABS,
            16,
            output_instructions,
        ),
        Op::AbsF64x2 => emit_chunked_unary_op(
            source_pointer,
            destination_pointer,
            SUBOP_F64X2_ABS,
            16,
            output_instructions,
        ),
        Op::NegF64x2 => emit_chunked_unary_op(
            source_pointer,
            destination_pointer,
            SUBOP_F64X2_NEG,
            16,
            output_instructions,
        ),

        Op::LoadLeF32x4
        | Op::StoreLeF32x4
        | Op::LoadLeF64x2
        | Op::StoreLeF64x2
        | Op::LowHalfF32x8 => emit_chunked_copy(
            source_pointer,
            destination_pointer,
            0,
            16,
            output_instructions,
        ),
        Op::HighHalfF32x8 => emit_chunked_copy(
            source_pointer,
            destination_pointer,
            16,
            16,
            output_instructions,
        ),

        Op::SplatF32x8 => {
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
        Op::HsumF32x8 => {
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
                // Pair adjacent lanes so `scratch_local` holds `[v0+v1, v2+v3, ...]`.
                i8x16_shuffle([4, 5, 6, 7, 12, 13, 14, 15, 4, 5, 6, 7, 12, 13, 14, 15]),
                Instruction::LocalSet(scratch_local),
                Instruction::LocalGet(vector_local),
                Instruction::LocalGet(vector_local),
                i8x16_shuffle([0, 1, 2, 3, 8, 9, 10, 11, 0, 1, 2, 3, 8, 9, 10, 11]),
                Instruction::LocalGet(scratch_local),
                simd_op(SUBOP_F32X4_ADD),
                Instruction::LocalSet(scratch_local),
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(scratch_local),
                Instruction::LocalGet(scratch_local),
                Instruction::LocalGet(scratch_local),
                i8x16_shuffle([4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3]),
                simd_op(SUBOP_F32X4_ADD),
                v128_store32_lane(0, 0),
            ]);
        }
        Op::ShuffleF32x4 { control } => emit_shuffle_4x32(
            alloc,
            control,
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::HsumF32x4 => emit_reduce_float_wasm(
            alloc,
            FloatReduceKind::SumF32x4,
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::HminF32x4 => emit_reduce_float_wasm(
            alloc,
            FloatReduceKind::MinF32x4,
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::HmaxF32x4 => emit_reduce_float_wasm(
            alloc,
            FloatReduceKind::MaxF32x4,
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::HsumF64x2 => emit_reduce_float_wasm(
            alloc,
            FloatReduceKind::SumF64x2,
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::HminF64x2 => emit_reduce_float_wasm(
            alloc,
            FloatReduceKind::MinF64x2,
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::HmaxF64x2 => emit_reduce_float_wasm(
            alloc,
            FloatReduceKind::MaxF64x2,
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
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
    use PackedFloatBinaryOperation as Op;

    let (subop, byte_count) = match operation {
        Op::AddF32x4 => (SUBOP_F32X4_ADD, 16),
        Op::SubF32x4 => (SUBOP_F32X4_SUB, 16),
        Op::MulF32x4 => (SUBOP_F32X4_MUL, 16),
        Op::DivF32x4 => (SUBOP_F32X4_DIV, 16),
        Op::AddF32x8 => (SUBOP_F32X4_ADD, 32),
        Op::SubF32x8 => (SUBOP_F32X4_SUB, 32),
        Op::MulF32x8 => (SUBOP_F32X4_MUL, 32),
        Op::AddF32x16 => (SUBOP_F32X4_ADD, 64),
        Op::MulF32x16 => (SUBOP_F32X4_MUL, 64),
        Op::AddF64x2 => (SUBOP_F64X2_ADD, 16),
        Op::SubF64x2 => (SUBOP_F64X2_SUB, 16),
        Op::MulF64x2 => (SUBOP_F64X2_MUL, 16),
        Op::DivF64x2 => (SUBOP_F64X2_DIV, 16),
        Op::CmpEqF32x4 => (SUBOP_F32X4_EQ, 16),
        Op::CmpLtF32x4 => (SUBOP_F32X4_LT, 16),
        Op::CmpLeF32x4 => (SUBOP_F32X4_LE, 16),
        Op::CmpEqF32x8 => (SUBOP_F32X4_EQ, 32),
        Op::CmpLtF32x8 => (SUBOP_F32X4_LT, 32),
        Op::CmpLeF32x8 => (SUBOP_F32X4_LE, 32),
        Op::CmpEqF64x2 => (SUBOP_F64X2_EQ, 16),
        Op::CmpLtF64x2 => (SUBOP_F64X2_LT, 16),
        Op::CmpLeF64x2 => (SUBOP_F64X2_LE, 16),
        Op::MinF32x4 => {
            emit_chunked_float_minmax_num(
                alloc,
                left_pointer,
                right_pointer,
                destination_pointer,
                (SUBOP_F32X4_MIN, SUBOP_F32X4_EQ),
                16,
                output_instructions,
            );
            return;
        }
        Op::MaxF32x4 => {
            emit_chunked_float_minmax_num(
                alloc,
                left_pointer,
                right_pointer,
                destination_pointer,
                (SUBOP_F32X4_MAX, SUBOP_F32X4_EQ),
                16,
                output_instructions,
            );
            return;
        }
        Op::MinF32x8 => {
            emit_chunked_float_minmax_num(
                alloc,
                left_pointer,
                right_pointer,
                destination_pointer,
                (SUBOP_F32X4_MIN, SUBOP_F32X4_EQ),
                32,
                output_instructions,
            );
            return;
        }
        Op::MaxF32x8 => {
            emit_chunked_float_minmax_num(
                alloc,
                left_pointer,
                right_pointer,
                destination_pointer,
                (SUBOP_F32X4_MAX, SUBOP_F32X4_EQ),
                32,
                output_instructions,
            );
            return;
        }
        Op::MinF64x2 => {
            emit_chunked_float_minmax_num(
                alloc,
                left_pointer,
                right_pointer,
                destination_pointer,
                (SUBOP_F64X2_MIN, SUBOP_F64X2_EQ),
                16,
                output_instructions,
            );
            return;
        }
        Op::MaxF64x2 => {
            emit_chunked_float_minmax_num(
                alloc,
                left_pointer,
                right_pointer,
                destination_pointer,
                (SUBOP_F64X2_MAX, SUBOP_F64X2_EQ),
                16,
                output_instructions,
            );
            return;
        }
        Op::ConcatPairF32x4ToF32x8 => {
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
            return;
        }
    };
    emit_chunked_binop(
        left_pointer,
        right_pointer,
        destination_pointer,
        subop,
        byte_count,
        output_instructions,
    );
}

/// Emits Wasm `0xFD` instructions for `PackedFloatTernaryOperation`.
pub fn emit_packed_float_ternary(
    _alloc: &mut impl SimdScratchAlloc,
    operation: PackedFloatTernaryOperation,
    first_pointer: u32,
    second_pointer: u32,
    third_pointer: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    use PackedFloatTernaryOperation as Op;

    match operation {
        // `a * b + c`
        Op::FmaF32x4 => emit_chunked_fma(
            first_pointer,
            second_pointer,
            third_pointer,
            destination_pointer,
            (SUBOP_F32X4_MUL, SUBOP_F32X4_ADD),
            16,
            output_instructions,
        ),
        Op::FmaF64x2 => emit_chunked_fma(
            first_pointer,
            second_pointer,
            third_pointer,
            destination_pointer,
            (SUBOP_F64X2_MUL, SUBOP_F64X2_ADD),
            16,
            output_instructions,
        ),
        // In `FmaF32x8`/`FmaF32x16`, operand 0 (`first_pointer`) is the accumulator
        // and operands 1, 2 (`second_pointer`, `third_pointer`) are multiplied: `b * c + a`.
        Op::FmaF32x8 => emit_chunked_fma(
            second_pointer,
            third_pointer,
            first_pointer,
            destination_pointer,
            (SUBOP_F32X4_MUL, SUBOP_F32X4_ADD),
            32,
            output_instructions,
        ),
        Op::FmaF32x16 => emit_chunked_fma(
            second_pointer,
            third_pointer,
            first_pointer,
            destination_pointer,
            (SUBOP_F32X4_MUL, SUBOP_F32X4_ADD),
            64,
            output_instructions,
        ),
        // `v128.bitselect(when_true=second, when_false=third, mask=first)`
        Op::BitSelectF32x4 => emit_chunked_bitselect(
            first_pointer,
            second_pointer,
            third_pointer,
            destination_pointer,
            16,
            output_instructions,
        ),
        Op::BitSelectF32x8 => emit_chunked_bitselect(
            first_pointer,
            second_pointer,
            third_pointer,
            destination_pointer,
            32,
            output_instructions,
        ),
    }
}
