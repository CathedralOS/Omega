// Lowering for `PackedIntegerUnaryOperation` to WebAssembly `0xFD` SIMD instructions.

use super::sequence_emitters::*;
use super::*;

/// Emits Wasm `0xFD` instructions for `PackedIntegerUnaryOperation`.
/// `src_ptr` and `dst_ptr` must be locals of target address type (`i32` / `i64`).
pub fn emit_packed_integer_unary(
    alloc: &mut impl SimdScratchAlloc,
    operation: PackedIntegerUnaryOperation,
    source_pointer: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) -> Result<(), &'static str> {
    match operation {
        PackedIntegerUnaryOperation::AesMixColumns
        | PackedIntegerUnaryOperation::AesInverseMixColumns => {
            return Err("this vector round requires a matching x86-64 or AArch64 target");
        }
        PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { count } => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                Instruction::I32Const(i32::from(count)),
                simd_op(SUBOP_I16X8_SHR_S),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::WidenU8x8ToI16x8 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load64_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating => {
            let vector_local = alloc.alloc_local(ValType::V128);
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                Instruction::LocalTee(vector_local),
                Instruction::LocalGet(vector_local),
                simd_op(SUBOP_I8X16_NARROW_I16X8_U),
                v128_store64_lane(0, 0),
            ]);
        }
        PackedIntegerUnaryOperation::WidenU8x4ToI16x8 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load32_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating => {
            let vector_local = alloc.alloc_local(ValType::V128);
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                Instruction::LocalTee(vector_local),
                Instruction::LocalGet(vector_local),
                simd_op(SUBOP_I8X16_NARROW_I16X8_U),
                v128_store32_lane(0, 0),
            ]);
        }
        PackedIntegerUnaryOperation::LoadI16x4ZeroExtend => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load64_zero(0),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::AbsI16x8 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_I16X8_ABS),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { count } => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                Instruction::I32Const(i32::from(count)),
                simd_op(SUBOP_I32X4_SHR_S),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::WidenI16x4ToI32x4
        | PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 => {
            let load_op = if matches!(operation, PackedIntegerUnaryOperation::WidenI16x4ToI32x4) {
                v128_load64_zero(0)
            } else {
                v128_load(0)
            };
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                load_op,
                simd_op(SUBOP_I32X4_EXTEND_LOW_I16X8_S),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_I32X4_EXTEND_HIGH_I16X8_S),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating => {
            let vector_local = alloc.alloc_local(ValType::V128);
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                Instruction::LocalTee(vector_local),
                Instruction::LocalGet(vector_local),
                simd_op(SUBOP_I16X8_NARROW_I32X4_S),
                v128_store64_lane(0, 0),
            ]);
        }
        PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 => {
            let vector_local = alloc.alloc_local(ValType::V128);
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load32_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                Instruction::LocalTee(vector_local),
                Instruction::LocalGet(vector_local),
                i8x16_shuffle([0, 1, 0, 1, 2, 3, 2, 3, 4, 5, 4, 5, 6, 7, 6, 7]),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { count } => {
            if count == 0 {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_pointer),
                    v128_load(0),
                    v128_store(0),
                ]);
            } else {
                let vector_local = alloc.alloc_local(ValType::V128);
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_pointer),
                    v128_load(0),
                    Instruction::LocalTee(vector_local),
                    Instruction::I32Const(i32::from(count)),
                    simd_op(SUBOP_I32X4_SHR_S),
                    Instruction::LocalGet(vector_local),
                    Instruction::I32Const(32 - i32::from(count)),
                    simd_op(SUBOP_I32X4_SHL),
                    Instruction::I32Const(31),
                    simd_op(SUBOP_I32X4_SHR_U),
                    simd_op(SUBOP_I32X4_ADD),
                    v128_store(0),
                ]);
            }
        }
        PackedIntegerUnaryOperation::MovemaskU8x16 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_I8X16_BITMASK),
                Instruction::I32Store(MemArg::new(1, 0)),
            ]);
        }
        PackedIntegerUnaryOperation::MovemaskU8x32 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_I8X16_BITMASK),
                Instruction::LocalGet(source_pointer),
                v128_load(16),
                simd_op(SUBOP_I8X16_BITMASK),
                Instruction::I32Const(16),
                Instruction::I32Shl,
                Instruction::I32Or,
                Instruction::I32Store(MemArg::new(1, 0)),
            ]);
        }
        PackedIntegerUnaryOperation::MovemaskU32x4 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_I32X4_BITMASK),
                Instruction::I32Store(MemArg::new(1, 0)),
            ]);
        }
        PackedIntegerUnaryOperation::MovemaskU64x2 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_I64X2_BITMASK),
                Instruction::I32Store(MemArg::new(1, 0)),
            ]);
        }
        PackedIntegerUnaryOperation::ShiftLeftU32x4 { count }
        | PackedIntegerUnaryOperation::ShiftLeftI32x4 { count } => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                Instruction::I32Const(i32::from(count)),
                simd_op(SUBOP_I32X4_SHL),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { count }
        | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { count } => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                Instruction::I32Const(i32::from(count)),
                simd_op(SUBOP_I32X4_SHR_U),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating {
            count,
        } => {
            let shifted = alloc.alloc_local(ValType::V128);
            if count == 0 {
                output_instructions.extend([
                    Instruction::LocalGet(source_pointer),
                    v128_load(0),
                    Instruction::I32Const(255),
                    simd_op(SUBOP_I16X8_SPLAT),
                    simd_op(SUBOP_I16X8_MIN_U),
                    Instruction::LocalSet(shifted),
                ]);
            } else {
                output_instructions.extend([
                    Instruction::LocalGet(source_pointer),
                    v128_load(0),
                    Instruction::I32Const(1i32 << (count - 1)),
                    simd_op(SUBOP_I16X8_SPLAT),
                    simd_op(SUBOP_I16X8_ADD_SAT_U),
                    Instruction::I32Const(i32::from(count)),
                    simd_op(SUBOP_I16X8_SHR_U),
                    Instruction::LocalSet(shifted),
                ]);
            }
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(shifted),
                Instruction::LocalGet(shifted),
                simd_op(SUBOP_I8X16_NARROW_I16X8_U),
                v128_store64_lane(0, 0),
            ]);
        }
        PackedIntegerUnaryOperation::LoadLeU32x4
        | PackedIntegerUnaryOperation::LoadLeI16x8
        | PackedIntegerUnaryOperation::StoreLeI16x8
        | PackedIntegerUnaryOperation::LoadLeU16x8
        | PackedIntegerUnaryOperation::StoreLeU16x8
        | PackedIntegerUnaryOperation::LoadLeI32x4
        | PackedIntegerUnaryOperation::StoreLeI32x4
        | PackedIntegerUnaryOperation::StoreLeU32x4
        | PackedIntegerUnaryOperation::CastU16x8ToI16x8
        | PackedIntegerUnaryOperation::CastI16x8ToU16x8
        | PackedIntegerUnaryOperation::CastU32x4ToI32x4
        | PackedIntegerUnaryOperation::CastI32x4ToU32x4
        | PackedIntegerUnaryOperation::CastU64x2ToU8x16
        | PackedIntegerUnaryOperation::CastU8x16ToU64x2 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating {
            count,
        } => {
            let shifted = alloc.alloc_local(ValType::V128);
            if count == 0 {
                output_instructions.extend([
                    Instruction::LocalGet(source_pointer),
                    v128_load(0),
                    Instruction::LocalSet(shifted),
                ]);
            } else {
                output_instructions.extend([
                    Instruction::LocalGet(source_pointer),
                    v128_load(0),
                    v128_const([0; 16]),
                    simd_op(SUBOP_I16X8_MAX_S),
                    Instruction::I32Const(1i32 << (count - 1)),
                    simd_op(SUBOP_I16X8_SPLAT),
                    simd_op(SUBOP_I16X8_ADD),
                    Instruction::I32Const(i32::from(count)),
                    simd_op(SUBOP_I16X8_SHR_U),
                    Instruction::LocalSet(shifted),
                ]);
            }
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(shifted),
                Instruction::LocalGet(shifted),
                simd_op(SUBOP_I8X16_NARROW_I16X8_U),
                v128_store64_lane(0, 0),
            ]);
        }
        PackedIntegerUnaryOperation::ReduceAddU8x16
        | PackedIntegerUnaryOperation::ReduceMinU8x16
        | PackedIntegerUnaryOperation::ReduceMaxU8x16
        | PackedIntegerUnaryOperation::ReduceAddI16x8
        | PackedIntegerUnaryOperation::ReduceMinI16x8
        | PackedIntegerUnaryOperation::ReduceMaxI16x8
        | PackedIntegerUnaryOperation::ReduceMinU16x8
        | PackedIntegerUnaryOperation::ReduceMaxU16x8
        | PackedIntegerUnaryOperation::ReduceAddI32x4
        | PackedIntegerUnaryOperation::ReduceMinI32x4
        | PackedIntegerUnaryOperation::ReduceMaxI32x4
        | PackedIntegerUnaryOperation::ReduceMinU32x4
        | PackedIntegerUnaryOperation::ReduceMaxU32x4 => {
            emit_reduce_int_wasm(
                alloc,
                operation,
                source_pointer,
                destination_pointer,
                output_instructions,
            );
        }
        PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { count } => {
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_pointer),
                    v128_load(byte_offset),
                    Instruction::I32Const(i32::from(count)),
                    simd_op(SUBOP_I16X8_SHR_S),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { count } => {
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_pointer),
                    v128_load(byte_offset),
                    Instruction::I32Const(i32::from(count)),
                    simd_op(SUBOP_I32X4_SHR_S),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { count } => {
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_pointer),
                    v128_load(byte_offset),
                    Instruction::I32Const(i32::from(count)),
                    simd_op(SUBOP_I32X4_SHR_U),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerUnaryOperation::LoadLeI32x8
        | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32
        | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32
        | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32
        | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32
        | PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 => {
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_pointer),
                    v128_load(byte_offset),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerUnaryOperation::ShiftLeftI16x16 { count } => {
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_pointer),
                    v128_load(byte_offset),
                    Instruction::I32Const(i32::from(count)),
                    simd_op(SUBOP_I16X8_SHL),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { count } => {
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_pointer),
                    v128_load(byte_offset),
                    Instruction::I32Const(i32::from(count)),
                    simd_op(SUBOP_I16X8_SHR_U),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 => {
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_pointer),
                    v128_load(byte_offset),
                    simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 => {
            for byte_offset in [0u64, 16u64] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_pointer),
                    v128_load(byte_offset),
                    simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_U),
                    v128_store(byte_offset),
                ]);
            }
        }
        PackedIntegerUnaryOperation::LowHalfU8x32
        | PackedIntegerUnaryOperation::LowHalfI16x16
        | PackedIntegerUnaryOperation::LowHalfI32x8 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::HighHalfU8x32
        | PackedIntegerUnaryOperation::HighHalfI16x16
        | PackedIntegerUnaryOperation::HighHalfI32x8 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(16),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::WidenU8x16ToI16x16 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                v128_store(0),
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_U),
                v128_store(16),
            ]);
        }
        PackedIntegerUnaryOperation::WidenI16x8ToI32x8 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_I32X4_EXTEND_LOW_I16X8_S),
                v128_store(0),
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_I32X4_EXTEND_HIGH_I16X8_S),
                v128_store(16),
            ]);
        }
        PackedIntegerUnaryOperation::WidenU8x8ToI32x8 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load64_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                simd_op(SUBOP_I32X4_EXTEND_LOW_I16X8_U),
                v128_store(0),
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load64_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                simd_op(SUBOP_I32X4_EXTEND_HIGH_I16X8_U),
                v128_store(16),
            ]);
        }
        PackedIntegerUnaryOperation::Deinterleave3U8x16 => {
            emit_deinterleave3_u8x16(
                alloc,
                source_pointer,
                destination_pointer,
                output_instructions,
            );
        }
        PackedIntegerUnaryOperation::Interleave3U8x16 => {
            emit_interleave3_u8x16(
                alloc,
                source_pointer,
                destination_pointer,
                output_instructions,
            );
        }
        PackedIntegerUnaryOperation::Deinterleave4U8x16 => {
            emit_deinterleave4_u8x16(
                alloc,
                source_pointer,
                destination_pointer,
                output_instructions,
            );
        }
        PackedIntegerUnaryOperation::Interleave4U8x16 => {
            emit_interleave4_u8x16(
                alloc,
                source_pointer,
                destination_pointer,
                output_instructions,
            );
        }
        PackedIntegerUnaryOperation::Interleave4U8x8 => {
            emit_interleave4_u8x8(
                alloc,
                source_pointer,
                destination_pointer,
                output_instructions,
            );
        }
        PackedIntegerUnaryOperation::ShiftLeftI16x8 { count } => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                Instruction::I32Const(i32::from(count)),
                simd_op(SUBOP_I16X8_SHL),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { count } => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                Instruction::I32Const(i32::from(count)),
                simd_op(SUBOP_I16X8_SHR_U),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::ShiftLeftU64x2 { count } => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                Instruction::I32Const(i32::from(count)),
                simd_op(SUBOP_I64X2_SHL),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { count } => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                Instruction::I32Const(i32::from(count)),
                simd_op(SUBOP_I64X2_SHR_U),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::AbsI8x32 => {
            for offset in [0, 16] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_pointer),
                    v128_load(offset),
                    simd_op(SUBOP_I8X16_ABS),
                    v128_store(offset),
                ]);
            }
        }
        PackedIntegerUnaryOperation::AbsI8x16 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_I8X16_ABS),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::AbsI32x4 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                simd_op(SUBOP_I32X4_ABS),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { count } => {
            let shift = usize::from(count.min(16));
            let mask: [u8; 16] = std::array::from_fn(|lane_index| {
                if lane_index >= shift {
                    (lane_index - shift) as u8
                } else {
                    16
                }
            });
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                v128_const([0; 16]),
                i8x16_shuffle(mask),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { count } => {
            let shift = usize::from(count.min(16));
            let mask: [u8; 16] = std::array::from_fn(|lane_index| {
                if lane_index + shift < 16 {
                    (lane_index + shift) as u8
                } else {
                    16
                }
            });
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load(0),
                v128_const([0; 16]),
                i8x16_shuffle(mask),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::ShuffleU32x4 { control } => {
            emit_shuffle_4x32(
                alloc,
                control,
                source_pointer,
                destination_pointer,
                output_instructions,
            );
        }
    }
    Ok(())
}
