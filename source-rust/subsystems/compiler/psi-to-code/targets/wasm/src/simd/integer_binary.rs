// Lowering for `PackedIntegerBinaryOperation` and `PackedIntegerTernaryOperation`.

use super::helpers::*;
use super::*;

/// Emits Wasm `0xFD` instructions for `PackedIntegerBinaryOperation`.
pub fn emit_packed_integer_binary(
    alloc: &mut impl SimdScratchAlloc,
    op: PackedIntegerBinaryOperation,
    left_ptr: u32,
    right_ptr: u32,
    dst_ptr: u32,
    out: &mut Vec<Instruction>,
) {
    match op {
        PackedIntegerBinaryOperation::WrappingAddI16x8 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_ADD, out);
        }
        PackedIntegerBinaryOperation::WrappingSubI16x8 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_SUB, out);
        }
        PackedIntegerBinaryOperation::WrappingMulI16x8 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_MUL, out);
        }
        PackedIntegerBinaryOperation::WrappingAddU8x16 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_ADD, out);
        }
        PackedIntegerBinaryOperation::MinI16x8 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_MIN_S, out);
        }
        PackedIntegerBinaryOperation::CmpGtI16x8 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_GT_S, out);
        }
        PackedIntegerBinaryOperation::BitAndI16x8
        | PackedIntegerBinaryOperation::BitAndU8x16
        | PackedIntegerBinaryOperation::BitAndU32x4
        | PackedIntegerBinaryOperation::BitAndI32x4
        | PackedIntegerBinaryOperation::BitAndU16x8
        | PackedIntegerBinaryOperation::BitAndI8x16 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_AND, out);
        }
        PackedIntegerBinaryOperation::BitAndNotI16x8
        | PackedIntegerBinaryOperation::BitAndNotU32x4
        | PackedIntegerBinaryOperation::BitAndNotI32x4
        | PackedIntegerBinaryOperation::BitAndNotU16x8
        | PackedIntegerBinaryOperation::BitAndNotI8x16
        | PackedIntegerBinaryOperation::BitAndNotU8x16 => {
            // Semantics: !left & right == v128.andnot(right, left).
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                simd_op(SUBOP_V128_ANDNOT),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::WrappingAddU32x4
        | PackedIntegerBinaryOperation::WrappingAddI32x4 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I32X4_ADD, out);
        }
        PackedIntegerBinaryOperation::WrappingSubI32x4 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I32X4_SUB, out);
        }
        PackedIntegerBinaryOperation::WrappingMulI32x4 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I32X4_MUL, out);
        }
        PackedIntegerBinaryOperation::BitXorU64x2
        | PackedIntegerBinaryOperation::BitXorU32x4
        | PackedIntegerBinaryOperation::BitXorI32x4
        | PackedIntegerBinaryOperation::BitXorI16x8
        | PackedIntegerBinaryOperation::BitXorU16x8
        | PackedIntegerBinaryOperation::BitXorI8x16 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_XOR, out);
        }
        PackedIntegerBinaryOperation::BitOrU8x16
        | PackedIntegerBinaryOperation::BitOrU32x4
        | PackedIntegerBinaryOperation::BitOrI32x4
        | PackedIntegerBinaryOperation::BitOrI16x8
        | PackedIntegerBinaryOperation::BitOrU16x8
        | PackedIntegerBinaryOperation::BitOrI8x16 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_OR, out);
        }
        PackedIntegerBinaryOperation::CmpEqU8x16 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_EQ, out);
        }
        PackedIntegerBinaryOperation::CmpGtI8x16 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_GT_S, out);
        }
        PackedIntegerBinaryOperation::ShuffleBytesU8x16 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_SWIZZLE, out);
        }
        PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating => {
            emit_simple_binop(
                left_ptr,
                right_ptr,
                dst_ptr,
                SUBOP_I16X8_NARROW_I32X4_S,
                out,
            );
        }
        PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating => {
            emit_simple_binop(
                left_ptr,
                right_ptr,
                dst_ptr,
                SUBOP_I8X16_NARROW_I16X8_U,
                out,
            );
        }
        PackedIntegerBinaryOperation::AbsDiffI16x8 => {
            let l = alloc.alloc_local(ValType::V128);
            let r = alloc.alloc_local(ValType::V128);
            out.extend([
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                Instruction::LocalSet(l),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                Instruction::LocalSet(r),
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(l),
                Instruction::LocalGet(r),
                simd_op(SUBOP_I16X8_MAX_S),
                Instruction::LocalGet(l),
                Instruction::LocalGet(r),
                simd_op(SUBOP_I16X8_MIN_S),
                simd_op(SUBOP_I16X8_SUB),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::ShuffleI16x8 { lanes } => {
            let mut mask = [0u8; 16];
            for (k, &lane) in lanes.iter().enumerate() {
                mask[2 * k] = lane * 2;
                mask[2 * k + 1] = lane * 2 + 1;
            }
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                i8x16_shuffle(mask),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::UnpackLowBytesU8x16 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                i8x16_shuffle([0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::UnpackHighBytesU8x16 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                i8x16_shuffle([8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::UnpackLowWordsU8x16 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                i8x16_shuffle([0, 1, 16, 17, 2, 3, 18, 19, 4, 5, 20, 21, 6, 7, 22, 23]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::UnpackHighWordsU8x16 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                i8x16_shuffle([8, 9, 24, 25, 10, 11, 26, 27, 12, 13, 28, 29, 14, 15, 30, 31]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4
        | PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4
        | PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                i8x16_shuffle([0, 1, 2, 3, 16, 17, 18, 19, 4, 5, 6, 7, 20, 21, 22, 23]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4
        | PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4
        | PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                i8x16_shuffle([8, 9, 10, 11, 24, 25, 26, 27, 12, 13, 14, 15, 28, 29, 30, 31]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4
        | PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4
        | PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                i8x16_shuffle([0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4
        | PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4
        | PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                i8x16_shuffle([8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::ConcatU8x8 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(left_ptr),
                v128_load64_zero(0),
                Instruction::LocalGet(right_ptr),
                v128_load64_zero(0),
                i8x16_shuffle([0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::UdotU8x16ToU32x4 => {
            let l = alloc.alloc_local(ValType::V128);
            let r = alloc.alloc_local(ValType::V128);
            let lo = alloc.alloc_local(ValType::V128);
            let hi = alloc.alloc_local(ValType::V128);
            out.extend([
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                Instruction::LocalSet(l),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                Instruction::LocalSet(r),
                // Partial dots for bytes 0..7 -> 4 partial i32s: [d0a, d0b, d1a, d1b]
                Instruction::LocalGet(l),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                Instruction::LocalGet(r),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                simd_op(SUBOP_I32X4_DOT_I16X8_S),
                Instruction::LocalSet(lo),
                // Partial dots for bytes 8..15 -> 4 partial i32s: [d2a, d2b, d3a, d3b]
                Instruction::LocalGet(l),
                simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_U),
                Instruction::LocalGet(r),
                simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_U),
                simd_op(SUBOP_I32X4_DOT_I16X8_S),
                Instruction::LocalSet(hi),
                // Pairwise sum: [d0a+d0b, d1a+d1b, d2a+d2b, d3a+d3b]
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(lo),
                Instruction::LocalGet(hi),
                i8x16_shuffle([0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27]),
                Instruction::LocalGet(lo),
                Instruction::LocalGet(hi),
                i8x16_shuffle([4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31]),
                simd_op(SUBOP_I32X4_ADD),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::ClmulStepU64x2 => {
            emit_clmul_step_u64x2(alloc, left_ptr, right_ptr, dst_ptr, out);
        }
        PackedIntegerBinaryOperation::WrappingSubU8x16 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_SUB, out);
        }
        PackedIntegerBinaryOperation::MinU8x16 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_MIN_U, out);
        }
        PackedIntegerBinaryOperation::MaxU8x16 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_MAX_U, out);
        }
        PackedIntegerBinaryOperation::MinI8x16 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_MIN_S, out);
        }
        PackedIntegerBinaryOperation::MaxI8x16 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_MAX_S, out);
        }
        PackedIntegerBinaryOperation::AvgU8x16 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_AVGR_U, out);
        }
        PackedIntegerBinaryOperation::AvgU8x8 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(left_ptr),
                v128_load64_zero(0),
                Instruction::LocalGet(right_ptr),
                v128_load64_zero(0),
                simd_op(SUBOP_I8X16_AVGR_U),
                v128_store64_lane(0, 0),
            ]);
        }
        PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(left_ptr),
                v128_load64_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                Instruction::LocalGet(right_ptr),
                v128_load64_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                simd_op(SUBOP_I16X8_ADD),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                simd_op(SUBOP_I16X8_ADD),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_U),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_U),
                simd_op(SUBOP_I16X8_ADD),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(left_ptr),
                v128_load64_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                Instruction::LocalGet(right_ptr),
                v128_load64_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                simd_op(SUBOP_I16X8_MUL),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::WrappingAddI16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_ADD, out);
        }
        PackedIntegerBinaryOperation::WrappingSubI16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_SUB, out);
        }
        PackedIntegerBinaryOperation::MulAddWordsI16x16ToI32x8 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I32X4_DOT_I16X8_S, out);
        }
        PackedIntegerBinaryOperation::WrappingAddI32x8 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I32X4_ADD, out);
        }
        PackedIntegerBinaryOperation::WrappingSubI32x8 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I32X4_SUB, out);
        }
        PackedIntegerBinaryOperation::WrappingMulI32x8 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I32X4_MUL, out);
        }
        PackedIntegerBinaryOperation::MinI32x8 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I32X4_MIN_S, out);
        }
        PackedIntegerBinaryOperation::MaxI32x8 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I32X4_MAX_S, out);
        }
        PackedIntegerBinaryOperation::BitAndI32x8 | PackedIntegerBinaryOperation::BitAndI16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_AND, out);
        }
        PackedIntegerBinaryOperation::BitOrI32x8 | PackedIntegerBinaryOperation::BitOrI16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_OR, out);
        }
        PackedIntegerBinaryOperation::MinI16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_MIN_S, out);
        }
        PackedIntegerBinaryOperation::MaxI16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_MAX_S, out);
        }
        PackedIntegerBinaryOperation::CmpGtI16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_GT_S, out);
        }
        PackedIntegerBinaryOperation::BitAndNotI16x16 => {
            // Semantics: !left & right == v128.andnot(right, left).
            emit_256_binop(right_ptr, left_ptr, dst_ptr, SUBOP_V128_ANDNOT, out);
        }
        PackedIntegerBinaryOperation::AbsDiffI16x16 => {
            let l = alloc.alloc_local(ValType::V128);
            let r = alloc.alloc_local(ValType::V128);
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(left_ptr),
                    v128_load(off),
                    Instruction::LocalSet(l),
                    Instruction::LocalGet(right_ptr),
                    v128_load(off),
                    Instruction::LocalSet(r),
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(l),
                    Instruction::LocalGet(r),
                    simd_op(SUBOP_I16X8_MAX_S),
                    Instruction::LocalGet(l),
                    Instruction::LocalGet(r),
                    simd_op(SUBOP_I16X8_MIN_S),
                    simd_op(SUBOP_I16X8_SUB),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerBinaryOperation::PermuteVarI32x8 => {
            let is_mem64 = alloc.is_memory64();
            for lane in 0u64..8 {
                let off = lane * 4;
                out.push(Instruction::LocalGet(dst_ptr));
                out.push(Instruction::LocalGet(left_ptr));
                out.push(Instruction::LocalGet(right_ptr));
                out.push(Instruction::I32Load(MemArg::new(2, off)));
                out.push(Instruction::I32Const(7));
                out.push(Instruction::I32And);
                out.push(Instruction::I32Const(2));
                out.push(Instruction::I32Shl);
                if is_mem64 {
                    out.push(Instruction::I64ExtendI32U);
                    out.push(Instruction::I64Add);
                } else {
                    out.push(Instruction::I32Add);
                }
                out.push(Instruction::I32Load(MemArg::new(2, 0)));
                out.push(Instruction::I32Store(MemArg::new(2, off)));
            }
        }
        PackedIntegerBinaryOperation::WrappingMulI16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_MUL, out);
        }
        PackedIntegerBinaryOperation::MulHighRoundScaleI16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_Q15MULR_SAT_S, out);
        }
        PackedIntegerBinaryOperation::MulHighI16x16 => {
            let l = alloc.alloc_local(ValType::V128);
            let r = alloc.alloc_local(ValType::V128);
            for off in [0u64, 16] {
                out.extend([
                    Instruction::LocalGet(left_ptr),
                    v128_load(off),
                    Instruction::LocalSet(l),
                    Instruction::LocalGet(right_ptr),
                    v128_load(off),
                    Instruction::LocalSet(r),
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(l),
                    Instruction::LocalGet(r),
                    simd_op(SUBOP_I32X4_EXTMUL_LOW_I16X8_S),
                    Instruction::LocalGet(l),
                    Instruction::LocalGet(r),
                    simd_op(SUBOP_I32X4_EXTMUL_HIGH_I16X8_S),
                    i8x16_shuffle([2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31]),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerBinaryOperation::MulAddBytesU8x16I8x16SaturatingToI16x8
        | PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16 => {
            let l = alloc.alloc_local(ValType::V128);
            let r = alloc.alloc_local(ValType::V128);
            let p_lo = alloc.alloc_local(ValType::V128);
            let p_hi = alloc.alloc_local(ValType::V128);
            let offsets: &[u64] = if matches!(
                op,
                PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16
            ) {
                &[0, 16]
            } else {
                &[0]
            };
            for &off in offsets {
                out.extend([
                    Instruction::LocalGet(left_ptr),
                    v128_load(off),
                    Instruction::LocalSet(l),
                    Instruction::LocalGet(right_ptr),
                    v128_load(off),
                    Instruction::LocalSet(r),
                    Instruction::LocalGet(l),
                    simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                    Instruction::LocalGet(r),
                    simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_S),
                    simd_op(SUBOP_I16X8_MUL),
                    Instruction::LocalSet(p_lo),
                    Instruction::LocalGet(l),
                    simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_U),
                    Instruction::LocalGet(r),
                    simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_S),
                    simd_op(SUBOP_I16X8_MUL),
                    Instruction::LocalSet(p_hi),
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(p_lo),
                    Instruction::LocalGet(p_hi),
                    i8x16_shuffle([0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29]),
                    Instruction::LocalGet(p_lo),
                    Instruction::LocalGet(p_hi),
                    i8x16_shuffle([2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31]),
                    simd_op(SUBOP_I16X8_ADD_SAT_S),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerBinaryOperation::PackI32x8PairToI16x16Saturating => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                Instruction::LocalGet(left_ptr),
                v128_load(16),
                simd_op(SUBOP_I16X8_NARROW_I32X4_S),
                v128_store(0),
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                Instruction::LocalGet(right_ptr),
                v128_load(16),
                simd_op(SUBOP_I16X8_NARROW_I32X4_S),
                v128_store(16),
            ]);
        }
        PackedIntegerBinaryOperation::NarrowPairI16x16ToU8x32Saturating => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                Instruction::LocalGet(left_ptr),
                v128_load(16),
                simd_op(SUBOP_I8X16_NARROW_I16X8_U),
                v128_store(0),
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                Instruction::LocalGet(right_ptr),
                v128_load(16),
                simd_op(SUBOP_I8X16_NARROW_I16X8_U),
                v128_store(16),
            ]);
        }
        PackedIntegerBinaryOperation::WrappingAddU8x32 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_ADD, out);
        }
        PackedIntegerBinaryOperation::WrappingSubU8x32 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_SUB, out);
        }
        PackedIntegerBinaryOperation::SaturatingAddI8x32 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_ADD_SAT_S, out);
        }
        PackedIntegerBinaryOperation::WrappingAddU16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_ADD, out);
        }
        PackedIntegerBinaryOperation::WrappingSubU16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_SUB, out);
        }
        PackedIntegerBinaryOperation::WrappingMulU16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_MUL, out);
        }
        PackedIntegerBinaryOperation::SaturatingAddU16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_ADD_SAT_U, out);
        }
        PackedIntegerBinaryOperation::SaturatingSubU16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_SUB_SAT_U, out);
        }
        PackedIntegerBinaryOperation::MinU16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_MIN_U, out);
        }
        PackedIntegerBinaryOperation::MaxU16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_MAX_U, out);
        }
        PackedIntegerBinaryOperation::CmpEqU16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_EQ, out);
        }
        PackedIntegerBinaryOperation::BitAndU16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_AND, out);
        }
        PackedIntegerBinaryOperation::BitOrU16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_OR, out);
        }
        PackedIntegerBinaryOperation::BitXorU16x16 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_XOR, out);
        }
        PackedIntegerBinaryOperation::WrappingAddI64x4 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I64X2_ADD, out);
        }
        PackedIntegerBinaryOperation::WrappingSubI64x4 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I64X2_SUB, out);
        }
        PackedIntegerBinaryOperation::CmpEqI64x4 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I64X2_EQ, out);
        }
        PackedIntegerBinaryOperation::CmpGtI64x4 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I64X2_GT_S, out);
        }
        PackedIntegerBinaryOperation::BitAndI64x4 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_AND, out);
        }
        PackedIntegerBinaryOperation::BitOrI64x4 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_OR, out);
        }
        PackedIntegerBinaryOperation::BitXorI64x4 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_XOR, out);
        }
        PackedIntegerBinaryOperation::WrappingAddU16x32 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_ADD, 64, out);
        }
        PackedIntegerBinaryOperation::WrappingSubU16x32 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_SUB, 64, out);
        }
        PackedIntegerBinaryOperation::WrappingMulU16x32 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_MUL, 64, out);
        }
        PackedIntegerBinaryOperation::SaturatingAddU16x32 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_ADD_SAT_U, 64, out);
        }
        PackedIntegerBinaryOperation::SaturatingSubU16x32 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_SUB_SAT_U, 64, out);
        }
        PackedIntegerBinaryOperation::MinU16x32 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_MIN_U, 64, out);
        }
        PackedIntegerBinaryOperation::MaxU16x32 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_MAX_U, 64, out);
        }
        PackedIntegerBinaryOperation::BitAndU16x32 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_AND, 64, out);
        }
        PackedIntegerBinaryOperation::BitOrU16x32 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_OR, 64, out);
        }
        PackedIntegerBinaryOperation::BitXorU16x32 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_XOR, 64, out);
        }
        PackedIntegerBinaryOperation::WrappingAddI64x8 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I64X2_ADD, 64, out);
        }
        PackedIntegerBinaryOperation::WrappingSubI64x8 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I64X2_SUB, 64, out);
        }
        PackedIntegerBinaryOperation::BitAndI64x8 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_AND, 64, out);
        }
        PackedIntegerBinaryOperation::BitOrI64x8 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_OR, 64, out);
        }
        PackedIntegerBinaryOperation::BitXorI64x8 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_XOR, 64, out);
        }
        PackedIntegerBinaryOperation::WrappingAddI8x64 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_ADD, 64, out);
        }
        PackedIntegerBinaryOperation::WrappingSubI8x64 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_SUB, 64, out);
        }
        PackedIntegerBinaryOperation::SaturatingAddI8x64 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_ADD_SAT_S, 64, out);
        }
        PackedIntegerBinaryOperation::SaturatingSubI8x64 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_SUB_SAT_S, 64, out);
        }
        PackedIntegerBinaryOperation::MinI8x64 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_MIN_S, 64, out);
        }
        PackedIntegerBinaryOperation::MaxI8x64 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_MAX_S, 64, out);
        }
        PackedIntegerBinaryOperation::BitAndI8x64 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_AND, 64, out);
        }
        PackedIntegerBinaryOperation::BitOrI8x64 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_OR, 64, out);
        }
        PackedIntegerBinaryOperation::BitXorI8x64 => {
            emit_chunked_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_XOR, 64, out);
        }
        PackedIntegerBinaryOperation::SaturatingSubI8x32 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_SUB_SAT_S, out);
        }
        PackedIntegerBinaryOperation::MinI8x32 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_MIN_S, out);
        }
        PackedIntegerBinaryOperation::MaxI8x32 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_MAX_S, out);
        }
        PackedIntegerBinaryOperation::CmpGtI8x32 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_GT_S, out);
        }
        PackedIntegerBinaryOperation::BitAndNotU8x32 => {
            emit_256_binop(right_ptr, left_ptr, dst_ptr, SUBOP_V128_ANDNOT, out);
        }
        PackedIntegerBinaryOperation::SaturatingAddU8x32 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_ADD_SAT_U, out);
        }
        PackedIntegerBinaryOperation::SaturatingSubU8x32 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_SUB_SAT_U, out);
        }
        PackedIntegerBinaryOperation::BitXorU8x32 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_XOR, out);
        }
        PackedIntegerBinaryOperation::BitAndU8x32 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_AND, out);
        }
        PackedIntegerBinaryOperation::BitOrU8x32 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_V128_OR, out);
        }
        PackedIntegerBinaryOperation::MinU8x32 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_MIN_U, out);
        }
        PackedIntegerBinaryOperation::ShuffleBytesU8x32 => {
            for offset in [0, 16] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(left_ptr),
                    v128_load(offset),
                    Instruction::LocalGet(right_ptr),
                    v128_load(offset),
                    v128_const([0x8f; 16]),
                    simd_op(SUBOP_V128_AND),
                    simd_op(SUBOP_I8X16_SWIZZLE),
                    v128_store(offset),
                ]);
            }
        }
        PackedIntegerBinaryOperation::MaxU8x32 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_MAX_U, out);
        }
        PackedIntegerBinaryOperation::EqualU8x32 => {
            emit_256_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_EQ, out);
        }
        PackedIntegerBinaryOperation::UnpackLowWordsInLanesI16x16
        | PackedIntegerBinaryOperation::UnpackLowWordsInLanesU8x32 => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(left_ptr),
                    v128_load(off),
                    Instruction::LocalGet(right_ptr),
                    v128_load(off),
                    i8x16_shuffle([0, 1, 16, 17, 2, 3, 18, 19, 4, 5, 20, 21, 6, 7, 22, 23]),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerBinaryOperation::UnpackHighWordsInLanesI16x16
        | PackedIntegerBinaryOperation::UnpackHighWordsInLanesU8x32 => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(left_ptr),
                    v128_load(off),
                    Instruction::LocalGet(right_ptr),
                    v128_load(off),
                    i8x16_shuffle([8, 9, 24, 25, 10, 11, 26, 27, 12, 13, 28, 29, 14, 15, 30, 31]),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerBinaryOperation::UnpackLowBytesInLanesU8x32 => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(left_ptr),
                    v128_load(off),
                    Instruction::LocalGet(right_ptr),
                    v128_load(off),
                    i8x16_shuffle([0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23]),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerBinaryOperation::UnpackHighBytesInLanesU8x32 => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(left_ptr),
                    v128_load(off),
                    Instruction::LocalGet(right_ptr),
                    v128_load(off),
                    i8x16_shuffle([8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31]),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerBinaryOperation::PackI32x8PairInLanesToI16x16Saturating => {
            emit_256_binop(
                left_ptr,
                right_ptr,
                dst_ptr,
                SUBOP_I16X8_NARROW_I32X4_S,
                out,
            );
        }
        PackedIntegerBinaryOperation::UnpackLowDoublewordsInLanesI16x16
        | PackedIntegerBinaryOperation::UnpackLowDwordsInLanesI32x8 => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(left_ptr),
                    v128_load(off),
                    Instruction::LocalGet(right_ptr),
                    v128_load(off),
                    i8x16_shuffle([0, 1, 2, 3, 16, 17, 18, 19, 4, 5, 6, 7, 20, 21, 22, 23]),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerBinaryOperation::UnpackHighDoublewordsInLanesI16x16
        | PackedIntegerBinaryOperation::UnpackHighDwordsInLanesI32x8 => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(left_ptr),
                    v128_load(off),
                    Instruction::LocalGet(right_ptr),
                    v128_load(off),
                    i8x16_shuffle([8, 9, 10, 11, 24, 25, 26, 27, 12, 13, 14, 15, 28, 29, 30, 31]),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerBinaryOperation::UnpackLowQuadwordsInLanesI16x16 => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(left_ptr),
                    v128_load(off),
                    Instruction::LocalGet(right_ptr),
                    v128_load(off),
                    i8x16_shuffle([0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23]),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerBinaryOperation::UnpackHighQuadwordsInLanesI16x16 => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(left_ptr),
                    v128_load(off),
                    Instruction::LocalGet(right_ptr),
                    v128_load(off),
                    i8x16_shuffle([8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31]),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerBinaryOperation::NarrowPairInLanesI16x16ToU8x32Saturating => {
            emit_256_binop(
                left_ptr,
                right_ptr,
                dst_ptr,
                SUBOP_I8X16_NARROW_I16X8_U,
                out,
            );
        }
        PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16 => {
            for (off, src) in [(0u64, left_ptr), (16u64, right_ptr)] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(src),
                    simd_instruction(
                        SUBOP_V128_LOAD64_SPLAT,
                        Some(MemArg::new(1, 0)),
                        PrefixedImm::NONE,
                    ),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerBinaryOperation::ConcatPairU8x16ToU8x32
        | PackedIntegerBinaryOperation::ConcatPairI16x8ToI16x16
        | PackedIntegerBinaryOperation::ConcatPairI32x4ToI32x8 => {
            for (off, src) in [(0u64, left_ptr), (16u64, right_ptr)] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(src),
                    v128_load(0),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerBinaryOperation::SaturatingAddI8x16 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_ADD_SAT_S, out);
        }
        PackedIntegerBinaryOperation::SaturatingAddU8x16 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_ADD_SAT_U, out);
        }
        PackedIntegerBinaryOperation::SaturatingSubI8x16 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_SUB_SAT_S, out);
        }
        PackedIntegerBinaryOperation::SaturatingSubU8x16 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I8X16_SUB_SAT_U, out);
        }
        PackedIntegerBinaryOperation::CmpEqI16x8 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_EQ, out);
        }
        PackedIntegerBinaryOperation::MaxI16x8 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_MAX_S, out);
        }
        PackedIntegerBinaryOperation::MinU16x8 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_MIN_U, out);
        }
        PackedIntegerBinaryOperation::MaxU16x8 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_MAX_U, out);
        }
        PackedIntegerBinaryOperation::SaturatingAddI16x8 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_ADD_SAT_S, out);
        }
        PackedIntegerBinaryOperation::SaturatingAddU16x8 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_ADD_SAT_U, out);
        }
        PackedIntegerBinaryOperation::SaturatingSubI16x8 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_SUB_SAT_S, out);
        }
        PackedIntegerBinaryOperation::SaturatingSubU16x8 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_SUB_SAT_U, out);
        }
        PackedIntegerBinaryOperation::AvgU16x8 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_AVGR_U, out);
        }
        PackedIntegerBinaryOperation::MulHighRoundScaleI16x8 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_Q15MULR_SAT_S, out);
        }
        PackedIntegerBinaryOperation::MulHighI16x8 | PackedIntegerBinaryOperation::MulHighU16x8 => {
            let (extmul_lo, extmul_hi) = if matches!(op, PackedIntegerBinaryOperation::MulHighI16x8)
            {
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
            let l = alloc.alloc_local(ValType::V128);
            let r = alloc.alloc_local(ValType::V128);
            out.extend([
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                Instruction::LocalSet(l),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                Instruction::LocalSet(r),
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(l),
                Instruction::LocalGet(r),
                simd_op(extmul_lo),
                Instruction::LocalGet(l),
                Instruction::LocalGet(r),
                simd_op(extmul_hi),
                i8x16_shuffle([2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31]),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::MulAddWordsToI32x4 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I32X4_DOT_I16X8_S, out);
        }
        PackedIntegerBinaryOperation::WrappingSubU32x4 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I32X4_SUB, out);
        }
        PackedIntegerBinaryOperation::CmpEqU32x4 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I32X4_EQ, out);
        }
        PackedIntegerBinaryOperation::CmpGtI32x4 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I32X4_GT_S, out);
        }
        PackedIntegerBinaryOperation::MinI32x4 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I32X4_MIN_S, out);
        }
        PackedIntegerBinaryOperation::MinU32x4 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I32X4_MIN_U, out);
        }
        PackedIntegerBinaryOperation::MaxI32x4 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I32X4_MAX_S, out);
        }
        PackedIntegerBinaryOperation::MaxU32x4 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I32X4_MAX_U, out);
        }
        PackedIntegerBinaryOperation::WrappingAddU64x2 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I64X2_ADD, out);
        }
        PackedIntegerBinaryOperation::WrappingSubU64x2 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I64X2_SUB, out);
        }
        PackedIntegerBinaryOperation::CmpEqU64x2 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I64X2_EQ, out);
        }
        PackedIntegerBinaryOperation::CmpGtI64x2 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I64X2_GT_S, out);
        }
        PackedIntegerBinaryOperation::AlignRightBytesU8x16 { count } => {
            let shift = count.min(15);
            let mask: [u8; 16] = std::array::from_fn(|i| (i as u8) + shift);
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                i8x16_shuffle(mask),
                v128_store(0),
            ]);
        }
        PackedIntegerBinaryOperation::AlignRightBytesU8x32 { count } => {
            let shift = count.min(15);
            let mask: [u8; 16] = std::array::from_fn(|i| (i as u8) + shift);
            for off in [0u64, 16] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(right_ptr),
                    v128_load(off),
                    Instruction::LocalGet(left_ptr),
                    v128_load(off),
                    i8x16_shuffle(mask),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerBinaryOperation::Permute2x128I16x16 { imm } => {
            let lo = alloc.alloc_local(ValType::V128);
            let hi = alloc.alloc_local(ValType::V128);
            for (sel, target) in [(imm & 0x0f, lo), ((imm >> 4) & 0x0f, hi)] {
                if (sel & 8) != 0 {
                    out.push(v128_const([0; 16]));
                } else {
                    let src_ptr = if ((sel >> 1) & 1) == 0 {
                        left_ptr
                    } else {
                        right_ptr
                    };
                    let src_off = if (sel & 1) == 0 { 0u64 } else { 16u64 };
                    out.push(Instruction::LocalGet(src_ptr));
                    out.push(v128_load(src_off));
                }
                out.push(Instruction::LocalSet(target));
            }
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(lo),
                v128_store(0),
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(hi),
                v128_store(16),
            ]);
        }
        PackedIntegerBinaryOperation::CmpGeU16x8 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_GE_U, out);
        }
        PackedIntegerBinaryOperation::CmpGtU16x8 => {
            emit_simple_binop(left_ptr, right_ptr, dst_ptr, SUBOP_I16X8_GT_U, out);
        }
        PackedIntegerBinaryOperation::SubHalvingU16x8 => {
            // Compute `floor((a - b) / 2)` without unsigned underflow:
            // `(a >> 1) - (b >> 1) - ((~a & b) & 1)`.
            let a = alloc.alloc_local(ValType::V128);
            let b = alloc.alloc_local(ValType::V128);
            out.extend([
                Instruction::LocalGet(left_ptr),
                v128_load(0),
                Instruction::LocalSet(a),
                Instruction::LocalGet(right_ptr),
                v128_load(0),
                Instruction::LocalSet(b),
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(a),
                Instruction::I32Const(1),
                simd_op(SUBOP_I16X8_SHR_U),
                Instruction::LocalGet(b),
                Instruction::I32Const(1),
                simd_op(SUBOP_I16X8_SHR_U),
                simd_op(SUBOP_I16X8_SUB),
                Instruction::LocalGet(b),
                Instruction::LocalGet(a),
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
            let signed = matches!(op, PackedIntegerBinaryOperation::ShiftLanesI16x8);
            emit_shift_lanes_16x8_wasm(alloc, signed, left_ptr, right_ptr, dst_ptr, out);
        }
    }
}

/// Emits Wasm `0xFD` instructions for `PackedIntegerTernaryOperation`.
pub fn emit_packed_integer_ternary(
    alloc: &mut impl SimdScratchAlloc,
    op: PackedIntegerTernaryOperation,
    a_ptr: u32,
    b_ptr: u32,
    c_ptr: u32,
    dst_ptr: u32,
    out: &mut Vec<Instruction>,
) {
    match op {
        PackedIntegerTernaryOperation::TableLookup2U8x16 => {
            let idx = alloc.alloc_local(ValType::V128);
            out.extend([
                Instruction::LocalGet(c_ptr),
                v128_load(0),
                Instruction::LocalSet(idx),
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(a_ptr),
                v128_load(0),
                Instruction::LocalGet(idx),
                simd_op(SUBOP_I8X16_SWIZZLE),
                Instruction::LocalGet(b_ptr),
                v128_load(0),
                Instruction::LocalGet(idx),
                v128_const([16; 16]),
                simd_op(SUBOP_I8X16_SUB),
                simd_op(SUBOP_I8X16_SWIZZLE),
                simd_op(SUBOP_V128_OR),
                v128_store(0),
            ]);
        }
        PackedIntegerTernaryOperation::MulAddI16x8 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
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
            out.extend([
                Instruction::LocalGet(dst_ptr),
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
            out.extend([
                Instruction::LocalGet(dst_ptr),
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
                op,
                PackedIntegerTernaryOperation::SdotAddI8x16ToI32x4
                    | PackedIntegerTernaryOperation::SdotAddI8x32ToI32x8
            ));
            let (b_low, b_high) =
                extensions(op != PackedIntegerTernaryOperation::UdotAddU8x16ToU32x4);
            let a = alloc.alloc_local(ValType::V128);
            let b = alloc.alloc_local(ValType::V128);
            let lo = alloc.alloc_local(ValType::V128);
            let hi = alloc.alloc_local(ValType::V128);
            let offsets: &[u64] =
                if matches!(op, PackedIntegerTernaryOperation::UsdotAddU8I8x64ToI32x16) {
                    &[0, 16, 32, 48]
                } else if matches!(
                    op,
                    PackedIntegerTernaryOperation::SdotAddI8x32ToI32x8
                        | PackedIntegerTernaryOperation::UsdotAddU8I8x32ToI32x8
                ) {
                    &[0, 16]
                } else {
                    &[0]
                };
            for &offset in offsets {
                out.extend([
                    Instruction::LocalGet(a_ptr),
                    v128_load(offset),
                    Instruction::LocalSet(a),
                    Instruction::LocalGet(b_ptr),
                    v128_load(offset),
                    Instruction::LocalSet(b),
                    Instruction::LocalGet(a),
                    simd_op(a_low),
                    Instruction::LocalGet(b),
                    simd_op(b_low),
                    simd_op(SUBOP_I32X4_DOT_I16X8_S),
                    Instruction::LocalSet(lo),
                    Instruction::LocalGet(a),
                    simd_op(a_high),
                    Instruction::LocalGet(b),
                    simd_op(b_high),
                    simd_op(SUBOP_I32X4_DOT_I16X8_S),
                    Instruction::LocalSet(hi),
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(c_ptr),
                    v128_load(offset),
                    Instruction::LocalGet(lo),
                    Instruction::LocalGet(hi),
                    i8x16_shuffle([0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27]),
                    Instruction::LocalGet(lo),
                    Instruction::LocalGet(hi),
                    i8x16_shuffle([4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31]),
                    simd_op(SUBOP_I32X4_ADD),
                    simd_op(SUBOP_I32X4_ADD),
                    v128_store(offset),
                ]);
            }
        }
    }
}
