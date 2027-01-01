// Lowering for `PackedIntegerBinaryOperation` and `PackedIntegerTernaryOperation`.

use super::sequence_emitters::*;
use super::*;

/// Emits Wasm `0xFD` instructions for `PackedIntegerBinaryOperation`.
pub fn emit_packed_integer_binary(
    alloc: &mut impl SimdScratchAlloc,
    operation: PackedIntegerBinaryOperation,
    left_pointer: u32,
    right_pointer: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) -> Result<(), &'static str> {
    match operation {
        PackedIntegerBinaryOperation::AesEncryptRound
        | PackedIntegerBinaryOperation::AesEncryptLastRound
        | PackedIntegerBinaryOperation::AesDecryptRound
        | PackedIntegerBinaryOperation::AesDecryptLastRound
        | PackedIntegerBinaryOperation::AesEncryptAfterKey
        | PackedIntegerBinaryOperation::AesDecryptAfterKey
        | PackedIntegerBinaryOperation::Sha256Message1
        | PackedIntegerBinaryOperation::Sha256Message2
        | PackedIntegerBinaryOperation::RotateAndExclusiveOr1 => {
            return Err("this vector round requires a matching x86-64 or AArch64 target");
        }
        PackedIntegerBinaryOperation::WrappingAddI16x8 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_ADD,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingSubI16x8 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_SUB,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingMulI16x8 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_MUL,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingAddU8x16 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_ADD,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MinI16x8 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_MIN_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::CmpGtI16x8 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_GT_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitAndI16x8
        | PackedIntegerBinaryOperation::BitAndU8x16
        | PackedIntegerBinaryOperation::BitAndU32x4
        | PackedIntegerBinaryOperation::BitAndI32x4
        | PackedIntegerBinaryOperation::BitAndU16x8
        | PackedIntegerBinaryOperation::BitAndI8x16 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_AND,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitAndNotI16x8
        | PackedIntegerBinaryOperation::BitAndNotU32x4
        | PackedIntegerBinaryOperation::BitAndNotI32x4
        | PackedIntegerBinaryOperation::BitAndNotU16x8
        | PackedIntegerBinaryOperation::BitAndNotI8x16
        | PackedIntegerBinaryOperation::BitAndNotU8x16 => {
            // Semantics: !left & right == v128.andnot(right, left).
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                simd_op(SUBOP_V128_ANDNOT),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::WrappingAddU32x4
        | PackedIntegerBinaryOperation::WrappingAddI32x4 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I32X4_ADD,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingSubI32x4 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I32X4_SUB,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingMulI32x4 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I32X4_MUL,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitXorU64x2
        | PackedIntegerBinaryOperation::BitXorU32x4
        | PackedIntegerBinaryOperation::BitXorI32x4
        | PackedIntegerBinaryOperation::BitXorI16x8
        | PackedIntegerBinaryOperation::BitXorU16x8
        | PackedIntegerBinaryOperation::BitXorI8x16 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_XOR,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitOrU8x16
        | PackedIntegerBinaryOperation::BitOrU32x4
        | PackedIntegerBinaryOperation::BitOrI32x4
        | PackedIntegerBinaryOperation::BitOrI16x8
        | PackedIntegerBinaryOperation::BitOrU16x8
        | PackedIntegerBinaryOperation::BitOrI8x16 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_OR,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::CmpEqU8x16 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_EQ,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::CmpGtI8x16 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_GT_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::ShuffleBytesU8x16 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_SWIZZLE,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_NARROW_I32X4_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_NARROW_I16X8_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::AbsDiffI16x8 => {
            let left_local = alloc.alloc_local(ValType::V128);
            let right_local = alloc.alloc_local(ValType::V128);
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
                simd_op(SUBOP_I16X8_MAX_S),
                Instruction::LocalGet(left_local),
                Instruction::LocalGet(right_local),
                simd_op(SUBOP_I16X8_MIN_S),
                simd_op(SUBOP_I16X8_SUB),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::ShuffleI16x8 { lanes } => {
            let mut mask = [0u8; 16];
            for (lane_index, &lane) in lanes.iter().enumerate() {
                mask[2 * lane_index] = lane * 2;
                mask[2 * lane_index + 1] = lane * 2 + 1;
            }
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                i8x16_shuffle(mask),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::UnpackLowBytesU8x16 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                i8x16_shuffle([0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::UnpackHighBytesU8x16 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                i8x16_shuffle([8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::UnpackLowWordsU8x16 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                i8x16_shuffle([0, 1, 16, 17, 2, 3, 18, 19, 4, 5, 20, 21, 6, 7, 22, 23]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::UnpackHighWordsU8x16 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                i8x16_shuffle([8, 9, 24, 25, 10, 11, 26, 27, 12, 13, 28, 29, 14, 15, 30, 31]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4
        | PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4
        | PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                i8x16_shuffle([0, 1, 2, 3, 16, 17, 18, 19, 4, 5, 6, 7, 20, 21, 22, 23]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4
        | PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4
        | PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                i8x16_shuffle([8, 9, 10, 11, 24, 25, 26, 27, 12, 13, 14, 15, 28, 29, 30, 31]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4
        | PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4
        | PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                i8x16_shuffle([0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4
        | PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4
        | PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                i8x16_shuffle([8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::ConcatU8x8 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                v128_load64_zero(0),
                Instruction::LocalGet(right_pointer),
                v128_load64_zero(0),
                i8x16_shuffle([0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::UdotU8x16ToU32x4 => {
            let left_local = alloc.alloc_local(ValType::V128);
            let right_local = alloc.alloc_local(ValType::V128);
            let low_local = alloc.alloc_local(ValType::V128);
            let high_local = alloc.alloc_local(ValType::V128);
            output_instructions.extend([
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                Instruction::LocalSet(left_local),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                Instruction::LocalSet(right_local),
                // Partial dots for bytes 0..7 -> 4 partial i32s: [d0a, d0b, d1a, d1b]
                Instruction::LocalGet(left_local),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                Instruction::LocalGet(right_local),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                simd_op(SUBOP_I32X4_DOT_I16X8_S),
                Instruction::LocalSet(low_local),
                // Partial dots for bytes 8..15 -> 4 partial i32s: [d2a, d2b, d3a, d3b]
                Instruction::LocalGet(left_local),
                simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_U),
                Instruction::LocalGet(right_local),
                simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_U),
                simd_op(SUBOP_I32X4_DOT_I16X8_S),
                Instruction::LocalSet(high_local),
                // Pairwise sum: [d0a+d0b, d1a+d1b, d2a+d2b, d3a+d3b]
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(low_local),
                Instruction::LocalGet(high_local),
                i8x16_shuffle([0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27]),
                Instruction::LocalGet(low_local),
                Instruction::LocalGet(high_local),
                i8x16_shuffle([4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31]),
                simd_op(SUBOP_I32X4_ADD),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::ClmulProductU64x2 { lanes } => {
            let offsets = (u64::from(lanes & 1) * 8, u64::from(lanes >> 1) * 8);
            emit_clmul_step_u64x2(
                alloc,
                &[offsets],
                left_pointer,
                right_pointer,
                destination_pointer,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::ClmulStepU64x2 => {
            emit_clmul_step_u64x2(
                alloc,
                &[(0, 0), (8, 8)],
                left_pointer,
                right_pointer,
                destination_pointer,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingSubU8x16 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_SUB,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MinU8x16 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_MIN_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MaxU8x16 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_MAX_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MinI8x16 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_MIN_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MaxI8x16 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_MAX_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::AvgU8x16 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_AVGR_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::AvgU8x8 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                v128_load64_zero(0),
                Instruction::LocalGet(right_pointer),
                v128_load64_zero(0),
                simd_op(SUBOP_I8X16_AVGR_U),
                v128_store64_lane(0, 0),
            ]);
        }
        PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                v128_load64_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                Instruction::LocalGet(right_pointer),
                v128_load64_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                simd_op(SUBOP_I16X8_ADD),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                simd_op(SUBOP_I16X8_ADD),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_U),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_U),
                simd_op(SUBOP_I16X8_ADD),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                v128_load64_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                Instruction::LocalGet(right_pointer),
                v128_load64_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                simd_op(SUBOP_I16X8_MUL),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::WrappingAddI16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_ADD,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingSubI16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_SUB,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MulAddWordsI16x16ToI32x8 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I32X4_DOT_I16X8_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingAddI32x8 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I32X4_ADD,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingSubI32x8 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I32X4_SUB,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingMulI32x8 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I32X4_MUL,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MinI32x8 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I32X4_MIN_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MaxI32x8 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I32X4_MAX_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitAndI32x8 | PackedIntegerBinaryOperation::BitAndI16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_AND,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitOrI32x8 | PackedIntegerBinaryOperation::BitOrI16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_OR,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MinI16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_MIN_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MaxI16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_MAX_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::CmpGtI16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_GT_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitAndNotI16x16 => {
            // Semantics: !left & right == v128.andnot(right, left).
            emit_256_binop(
                right_pointer,
                left_pointer,
                destination_pointer,
                SUBOP_V128_ANDNOT,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::AbsDiffI16x16 => {
            let left_local = alloc.alloc_local(ValType::V128);
            let right_local = alloc.alloc_local(ValType::V128);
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
                    simd_op(SUBOP_I16X8_MAX_S),
                    Instruction::LocalGet(left_local),
                    Instruction::LocalGet(right_local),
                    simd_op(SUBOP_I16X8_MIN_S),
                    simd_op(SUBOP_I16X8_SUB),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerBinaryOperation::PermuteVarI32x8 => {
            let is_mem64 = alloc.is_memory64();
            for lane in 0u64..8 {
                let byte_offset = lane * 4;
                output_instructions.push(Instruction::LocalGet(destination_pointer));
                output_instructions.push(Instruction::LocalGet(left_pointer));
                output_instructions.push(Instruction::LocalGet(right_pointer));
                output_instructions.push(Instruction::I32Load(MemArg::new(2, byte_offset)));
                output_instructions.push(Instruction::I32Const(7));
                output_instructions.push(Instruction::I32And);
                output_instructions.push(Instruction::I32Const(2));
                output_instructions.push(Instruction::I32Shl);
                if is_mem64 {
                    output_instructions.push(Instruction::I64ExtendI32U);
                    output_instructions.push(Instruction::I64Add);
                } else {
                    output_instructions.push(Instruction::I32Add);
                }
                output_instructions.push(Instruction::I32Load(MemArg::new(2, 0)));
                output_instructions.push(Instruction::I32Store(MemArg::new(2, byte_offset)));
            }
        }
        PackedIntegerBinaryOperation::WrappingMulI16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_MUL,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MulHighRoundScaleI16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_Q15MULR_SAT_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MulHighI16x16 => {
            let left_local = alloc.alloc_local(ValType::V128);
            let right_local = alloc.alloc_local(ValType::V128);
            for byte_offset in [0u64, 16] {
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
                    simd_op(SUBOP_I32X4_EXTMUL_LOW_I16X8_S),
                    Instruction::LocalGet(left_local),
                    Instruction::LocalGet(right_local),
                    simd_op(SUBOP_I32X4_EXTMUL_HIGH_I16X8_S),
                    i8x16_shuffle([2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31]),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerBinaryOperation::MulAddBytesU8x16I8x16SaturatingToI16x8
        | PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16 => {
            let left_local = alloc.alloc_local(ValType::V128);
            let right_local = alloc.alloc_local(ValType::V128);
            let p_lo = alloc.alloc_local(ValType::V128);
            let p_hi = alloc.alloc_local(ValType::V128);
            let offsets: &[u64] = if matches!(
                operation,
                PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16
            ) {
                &[0, 16]
            } else {
                &[0]
            };
            for &offset in offsets {
                output_instructions.extend([
                    Instruction::LocalGet(left_pointer),
                    v128_load(offset),
                    Instruction::LocalSet(left_local),
                    Instruction::LocalGet(right_pointer),
                    v128_load(offset),
                    Instruction::LocalSet(right_local),
                    Instruction::LocalGet(left_local),
                    simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                    Instruction::LocalGet(right_local),
                    simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_S),
                    simd_op(SUBOP_I16X8_MUL),
                    Instruction::LocalSet(p_lo),
                    Instruction::LocalGet(left_local),
                    simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_U),
                    Instruction::LocalGet(right_local),
                    simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_S),
                    simd_op(SUBOP_I16X8_MUL),
                    Instruction::LocalSet(p_hi),
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(p_lo),
                    Instruction::LocalGet(p_hi),
                    i8x16_shuffle([0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29]),
                    Instruction::LocalGet(p_lo),
                    Instruction::LocalGet(p_hi),
                    i8x16_shuffle([2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31]),
                    simd_op(SUBOP_I16X8_ADD_SAT_S),
                    v128_store(offset),
                ]);
            }
        }
        PackedIntegerBinaryOperation::PackI32x8PairToI16x16Saturating => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                Instruction::LocalGet(left_pointer),
                v128_load(16),
                simd_op(SUBOP_I16X8_NARROW_I32X4_S),
                v128_store(0),
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                Instruction::LocalGet(right_pointer),
                v128_load(16),
                simd_op(SUBOP_I16X8_NARROW_I32X4_S),
                v128_store(16),
            ]);
        }
        PackedIntegerBinaryOperation::NarrowPairI16x16ToU8x32Saturating => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                Instruction::LocalGet(left_pointer),
                v128_load(16),
                simd_op(SUBOP_I8X16_NARROW_I16X8_U),
                v128_store(0),
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                Instruction::LocalGet(right_pointer),
                v128_load(16),
                simd_op(SUBOP_I8X16_NARROW_I16X8_U),
                v128_store(16),
            ]);
        }
        PackedIntegerBinaryOperation::WrappingAddU8x32 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_ADD,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingSubU8x32 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_SUB,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::SaturatingAddI8x32 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_ADD_SAT_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingAddU16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_ADD,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingSubU16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_SUB,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingMulU16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_MUL,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::SaturatingAddU16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_ADD_SAT_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::SaturatingSubU16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_SUB_SAT_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MinU16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_MIN_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MaxU16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_MAX_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::CmpEqU16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_EQ,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitAndU16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_AND,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitOrU16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_OR,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitXorU16x16 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_XOR,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingAddI64x4 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I64X2_ADD,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingSubI64x4 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I64X2_SUB,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::CmpEqI64x4 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I64X2_EQ,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::CmpGtI64x4 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I64X2_GT_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitAndI64x4 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_AND,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitOrI64x4 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_OR,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitXorI64x4 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_XOR,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingAddU16x32 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_ADD,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingSubU16x32 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_SUB,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingMulU16x32 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_MUL,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::SaturatingAddU16x32 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_ADD_SAT_U,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::SaturatingSubU16x32 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_SUB_SAT_U,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MinU16x32 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_MIN_U,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MaxU16x32 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_MAX_U,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitAndU16x32 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_AND,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitOrU16x32 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_OR,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitXorU16x32 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_XOR,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingAddI64x8 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I64X2_ADD,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingSubI64x8 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I64X2_SUB,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitAndI64x8 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_AND,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitOrI64x8 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_OR,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitXorI64x8 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_XOR,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingAddI8x64 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_ADD,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingSubI8x64 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_SUB,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::SaturatingAddI8x64 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_ADD_SAT_S,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::SaturatingSubI8x64 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_SUB_SAT_S,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MinI8x64 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_MIN_S,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MaxI8x64 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_MAX_S,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitAndI8x64 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_AND,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitOrI8x64 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_OR,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitXorI8x64 => {
            emit_chunked_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_XOR,
                64,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::SaturatingSubI8x32 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_SUB_SAT_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MinI8x32 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_MIN_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MaxI8x32 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_MAX_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::CmpGtI8x32 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_GT_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitAndNotU8x32 => {
            emit_256_binop(
                right_pointer,
                left_pointer,
                destination_pointer,
                SUBOP_V128_ANDNOT,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::SaturatingAddU8x32 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_ADD_SAT_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::SaturatingSubU8x32 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_SUB_SAT_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitXorU8x32 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_XOR,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitAndU8x32 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_AND,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BitOrU8x32 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_V128_OR,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MinU8x32 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_MIN_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::ShuffleBytesU8x32 => {
            for offset in [0, 16] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(left_pointer),
                    v128_load(offset),
                    Instruction::LocalGet(right_pointer),
                    v128_load(offset),
                    v128_const([0x8f; 16]),
                    simd_op(SUBOP_V128_AND),
                    simd_op(SUBOP_I8X16_SWIZZLE),
                    v128_store(offset),
                ]);
            }
        }
        PackedIntegerBinaryOperation::MaxU8x32 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_MAX_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::EqualU8x32 => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_EQ,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::UnpackLowWordsInLanesI16x16
        | PackedIntegerBinaryOperation::UnpackLowWordsInLanesU8x32 => {
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(left_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalGet(right_pointer),
                    v128_load(byte_offset),
                    i8x16_shuffle([0, 1, 16, 17, 2, 3, 18, 19, 4, 5, 20, 21, 6, 7, 22, 23]),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerBinaryOperation::UnpackHighWordsInLanesI16x16
        | PackedIntegerBinaryOperation::UnpackHighWordsInLanesU8x32 => {
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(left_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalGet(right_pointer),
                    v128_load(byte_offset),
                    i8x16_shuffle([8, 9, 24, 25, 10, 11, 26, 27, 12, 13, 28, 29, 14, 15, 30, 31]),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerBinaryOperation::UnpackLowBytesInLanesU8x32 => {
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(left_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalGet(right_pointer),
                    v128_load(byte_offset),
                    i8x16_shuffle([0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23]),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerBinaryOperation::UnpackHighBytesInLanesU8x32 => {
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(left_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalGet(right_pointer),
                    v128_load(byte_offset),
                    i8x16_shuffle([8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31]),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerBinaryOperation::PackI32x8PairInLanesToI16x16Saturating => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_NARROW_I32X4_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::UnpackLowDoublewordsInLanesI16x16
        | PackedIntegerBinaryOperation::UnpackLowDwordsInLanesI32x8 => {
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(left_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalGet(right_pointer),
                    v128_load(byte_offset),
                    i8x16_shuffle([0, 1, 2, 3, 16, 17, 18, 19, 4, 5, 6, 7, 20, 21, 22, 23]),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerBinaryOperation::UnpackHighDoublewordsInLanesI16x16
        | PackedIntegerBinaryOperation::UnpackHighDwordsInLanesI32x8 => {
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(left_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalGet(right_pointer),
                    v128_load(byte_offset),
                    i8x16_shuffle([8, 9, 10, 11, 24, 25, 26, 27, 12, 13, 14, 15, 28, 29, 30, 31]),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerBinaryOperation::UnpackLowQuadwordsInLanesI16x16 => {
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(left_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalGet(right_pointer),
                    v128_load(byte_offset),
                    i8x16_shuffle([0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23]),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerBinaryOperation::UnpackHighQuadwordsInLanesI16x16 => {
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(left_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalGet(right_pointer),
                    v128_load(byte_offset),
                    i8x16_shuffle([8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31]),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerBinaryOperation::NarrowPairInLanesI16x16ToU8x32Saturating => {
            emit_256_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_NARROW_I16X8_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16 => {
            for (byte_offset, source_ptr) in [(0u64, left_pointer), (16u64, right_pointer)] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_ptr),
                    simd_instruction(
                        SUBOP_V128_LOAD64_SPLAT,
                        Some(MemArg::new(1, 0)),
                        PrefixedImm::NONE,
                    ),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerBinaryOperation::ConcatPairU8x16ToU8x32
        | PackedIntegerBinaryOperation::ConcatPairI16x8ToI16x16
        | PackedIntegerBinaryOperation::ConcatPairI32x4ToI32x8 => {
            for (byte_offset, source_ptr) in [(0u64, left_pointer), (16u64, right_pointer)] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_ptr),
                    v128_load(0),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerBinaryOperation::SaturatingAddI8x16 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_ADD_SAT_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::SaturatingAddU8x16 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_ADD_SAT_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::SaturatingSubI8x16 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_SUB_SAT_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::SaturatingSubU8x16 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I8X16_SUB_SAT_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::CmpEqI16x8 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_EQ,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MaxI16x8 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_MAX_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MinU16x8 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_MIN_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MaxU16x8 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_MAX_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::SaturatingAddI16x8 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_ADD_SAT_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::SaturatingAddU16x8 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_ADD_SAT_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::SaturatingSubI16x8 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_SUB_SAT_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::SaturatingSubU16x8 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_SUB_SAT_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::AvgU16x8 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_AVGR_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MulHighRoundScaleI16x8 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_Q15MULR_SAT_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MulHighI16x8 | PackedIntegerBinaryOperation::MulHighU16x8 => {
            let (extmul_lo, extmul_hi) =
                if matches!(operation, PackedIntegerBinaryOperation::MulHighI16x8) {
                    (
                        SUBOP_I32X4_EXTMUL_LOW_I16X8_S,
                        SUBOP_I32X4_EXTMUL_HIGH_I16X8_S,
                    )
                } else {
                    (
                        SUBOP_I32X4_EXTMUL_LOW_I16X8_U,
                        SUBOP_I32X4_EXTMUL_HIGH_I16X8_U,
                    )
                };
            let left_local = alloc.alloc_local(ValType::V128);
            let right_local = alloc.alloc_local(ValType::V128);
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
                simd_op(extmul_lo),
                Instruction::LocalGet(left_local),
                Instruction::LocalGet(right_local),
                simd_op(extmul_hi),
                i8x16_shuffle([2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::MulAddWordsToI32x4 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I32X4_DOT_I16X8_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingSubU32x4 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I32X4_SUB,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::CmpEqU32x4 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I32X4_EQ,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::CmpGtI32x4 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I32X4_GT_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MinI32x4 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I32X4_MIN_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MinU32x4 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I32X4_MIN_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MaxI32x4 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I32X4_MAX_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::MaxU32x4 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I32X4_MAX_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingAddU64x2 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I64X2_ADD,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::WrappingSubU64x2 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I64X2_SUB,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::CmpEqU64x2 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I64X2_EQ,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::CmpGtI64x2 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I64X2_GT_S,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::AlignRightBytesU8x16 { count } => {
            let shift = count.min(15);
            let mask: [u8; 16] = std::array::from_fn(|lane_index| (lane_index as u8) + shift);
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                i8x16_shuffle(mask),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::AlignRightBytesU8x32 { count } => {
            let shift = count.min(15);
            let mask: [u8; 16] = std::array::from_fn(|lane_index| (lane_index as u8) + shift);
            for byte_offset in [0u64, 16] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(right_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalGet(left_pointer),
                    v128_load(byte_offset),
                    i8x16_shuffle(mask),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerBinaryOperation::Permute2x128I16x16 { imm } => {
            let low_local = alloc.alloc_local(ValType::V128);
            let high_local = alloc.alloc_local(ValType::V128);
            for (sel, target) in [(imm & 0x0f, low_local), ((imm >> 4) & 0x0f, high_local)] {
                if (sel & 8) != 0 {
                    output_instructions.push(v128_const([0; 16]));
                } else {
                    let src_ptr = if ((sel >> 1) & 1) == 0 {
                        left_pointer
                    } else {
                        right_pointer
                    };
                    let source_half_offset = if (sel & 1) == 0 { 0u64 } else { 16u64 };
                    output_instructions.push(Instruction::LocalGet(src_ptr));
                    output_instructions.push(v128_load(source_half_offset));
                }
                output_instructions.push(Instruction::LocalSet(target));
            }
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(low_local),
                v128_store(0),
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(high_local),
                v128_store(16),
            ]);
        }
        PackedIntegerBinaryOperation::CmpGeU16x8 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_GE_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::CmpGtU16x8 => {
            emit_simple_binop(
                left_pointer,
                right_pointer,
                destination_pointer,
                SUBOP_I16X8_GT_U,
                output_instructions,
            );
        }
        PackedIntegerBinaryOperation::SubHalvingU16x8 => {
            // Compute `floor((a - b) / 2)` without unsigned underflow:
            // `(a >> 1) - (b >> 1) - ((~a & b) & 1)`.
            let first_local = alloc.alloc_local(ValType::V128);
            let second_local = alloc.alloc_local(ValType::V128);
            output_instructions.extend([
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                Instruction::LocalSet(first_local),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                Instruction::LocalSet(second_local),
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(first_local),
                Instruction::I32Const(1),
                simd_op(SUBOP_I16X8_SHR_U),
                Instruction::LocalGet(second_local),
                Instruction::I32Const(1),
                simd_op(SUBOP_I16X8_SHR_U),
                simd_op(SUBOP_I16X8_SUB),
                Instruction::LocalGet(second_local),
                Instruction::LocalGet(first_local),
                simd_op(SUBOP_V128_ANDNOT),
                Instruction::I32Const(1),
                simd_op(SUBOP_I16X8_SPLAT),
                simd_op(SUBOP_V128_AND),
                simd_op(SUBOP_I16X8_SUB),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::ShiftLanesI16x8
        | PackedIntegerBinaryOperation::ShiftLanesU16x8 => {
            let signed = matches!(operation, PackedIntegerBinaryOperation::ShiftLanesI16x8);
            emit_shift_lanes_16x8_wasm(
                alloc,
                signed,
                left_pointer,
                right_pointer,
                destination_pointer,
                output_instructions,
            );
        }
    }
    Ok(())
}

/// Emits Wasm `0xFD` instructions for `PackedIntegerTernaryOperation`.
pub fn emit_packed_integer_ternary(
    alloc: &mut impl SimdScratchAlloc,
    operation: PackedIntegerTernaryOperation,
    a_ptr: u32,
    b_ptr: u32,
    c_ptr: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) -> Result<(), &'static str> {
    match operation {
        PackedIntegerTernaryOperation::Sha256Rounds2
        | PackedIntegerTernaryOperation::Sha256HashUpper
        | PackedIntegerTernaryOperation::Sha256HashLower
        | PackedIntegerTernaryOperation::Sha256Schedule1
        | PackedIntegerTernaryOperation::ExclusiveOr3
        | PackedIntegerTernaryOperation::BitClearExclusiveOr => {
            return Err("this vector round requires a matching x86-64 or AArch64 target");
        }
        PackedIntegerTernaryOperation::TableLookup2U8x16 => {
            let index_local = alloc.alloc_local(ValType::V128);
            output_instructions.extend([
                Instruction::LocalGet(c_ptr),
                v128_load(0),
                Instruction::LocalSet(index_local),
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(a_ptr),
                v128_load(0),
                Instruction::LocalGet(index_local),
                simd_op(SUBOP_I8X16_SWIZZLE),
                Instruction::LocalGet(b_ptr),
                v128_load(0),
                Instruction::LocalGet(index_local),
                v128_const([16; 16]),
                simd_op(SUBOP_I8X16_SUB),
                simd_op(SUBOP_I8X16_SWIZZLE),
                simd_op(SUBOP_V128_OR),
                v128_store(0),
            ]);
        }
        PackedIntegerTernaryOperation::MulAddI16x8 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(c_ptr),
                v128_load(0),
                Instruction::LocalGet(a_ptr),
                v128_load(0),
                Instruction::LocalGet(b_ptr),
                v128_load(0),
                simd_op(SUBOP_I16X8_MUL),
                simd_op(SUBOP_I16X8_ADD),
                v128_store(0),
            ]);
        }
        PackedIntegerTernaryOperation::MulSubI16x8 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(c_ptr),
                v128_load(0),
                Instruction::LocalGet(a_ptr),
                v128_load(0),
                Instruction::LocalGet(b_ptr),
                v128_load(0),
                simd_op(SUBOP_I16X8_MUL),
                simd_op(SUBOP_I16X8_SUB),
                v128_store(0),
            ]);
        }
        PackedIntegerTernaryOperation::WidenMulAddU8x8ToU16x8 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(c_ptr),
                v128_load(0),
                Instruction::LocalGet(a_ptr),
                v128_load64_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                Instruction::LocalGet(b_ptr),
                v128_load64_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                simd_op(SUBOP_I16X8_MUL),
                simd_op(SUBOP_I16X8_ADD),
                v128_store(0),
            ]);
        }
        PackedIntegerTernaryOperation::UdotAddU8x16ToU32x4
        | PackedIntegerTernaryOperation::SdotAddI8x16ToI32x4
        | PackedIntegerTernaryOperation::UsdotAddU8I8x16ToI32x4
        | PackedIntegerTernaryOperation::SdotAddI8x32ToI32x8
        | PackedIntegerTernaryOperation::UsdotAddU8I8x64ToI32x16
        | PackedIntegerTernaryOperation::UsdotAddU8I8x32ToI32x8 => {
            let extensions = |signed| {
                if signed {
                    (
                        SUBOP_I16X8_EXTEND_LOW_I8X16_S,
                        SUBOP_I16X8_EXTEND_HIGH_I8X16_S,
                    )
                } else {
                    (
                        SUBOP_I16X8_EXTEND_LOW_I8X16_U,
                        SUBOP_I16X8_EXTEND_HIGH_I8X16_U,
                    )
                }
            };
            let (a_low, a_high) = extensions(matches!(
                operation,
                PackedIntegerTernaryOperation::SdotAddI8x16ToI32x4
                    | PackedIntegerTernaryOperation::SdotAddI8x32ToI32x8
            ));
            let (b_low, b_high) =
                extensions(operation != PackedIntegerTernaryOperation::UdotAddU8x16ToU32x4);
            let first_local = alloc.alloc_local(ValType::V128);
            let second_local = alloc.alloc_local(ValType::V128);
            let low_local = alloc.alloc_local(ValType::V128);
            let high_local = alloc.alloc_local(ValType::V128);
            let offsets: &[u64] = if matches!(
                operation,
                PackedIntegerTernaryOperation::UsdotAddU8I8x64ToI32x16
            ) {
                &[0, 16, 32, 48]
            } else if matches!(
                operation,
                PackedIntegerTernaryOperation::SdotAddI8x32ToI32x8
                    | PackedIntegerTernaryOperation::UsdotAddU8I8x32ToI32x8
            ) {
                &[0, 16]
            } else {
                &[0]
            };
            for &offset in offsets {
                output_instructions.extend([
                    Instruction::LocalGet(a_ptr),
                    v128_load(offset),
                    Instruction::LocalSet(first_local),
                    Instruction::LocalGet(b_ptr),
                    v128_load(offset),
                    Instruction::LocalSet(second_local),
                    Instruction::LocalGet(first_local),
                    simd_op(a_low),
                    Instruction::LocalGet(second_local),
                    simd_op(b_low),
                    simd_op(SUBOP_I32X4_DOT_I16X8_S),
                    Instruction::LocalSet(low_local),
                    Instruction::LocalGet(first_local),
                    simd_op(a_high),
                    Instruction::LocalGet(second_local),
                    simd_op(b_high),
                    simd_op(SUBOP_I32X4_DOT_I16X8_S),
                    Instruction::LocalSet(high_local),
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(c_ptr),
                    v128_load(offset),
                    Instruction::LocalGet(low_local),
                    Instruction::LocalGet(high_local),
                    i8x16_shuffle([0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27]),
                    Instruction::LocalGet(low_local),
                    Instruction::LocalGet(high_local),
                    i8x16_shuffle([4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31]),
                    simd_op(SUBOP_I32X4_ADD),
                    simd_op(SUBOP_I32X4_ADD),
                    v128_store(offset),
                ]);
            }
        }
    }
    Ok(())
}
