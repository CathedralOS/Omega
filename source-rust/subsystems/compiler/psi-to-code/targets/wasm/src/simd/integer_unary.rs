// Lowering for `PackedIntegerUnaryOperation` to WebAssembly `0xFD` SIMD instructions.

use super::sequence_emitters::*;
use super::*;

fn emit_chunked_unary_shift(
    source_pointer: u32,
    destination_pointer: u32,
    shift_count: i32,
    subop: u32,
    byte_count: u64,
    output_instructions: &mut Vec<Instruction>,
) {
    for byte_offset in (0..byte_count).step_by(16) {
        output_instructions.extend([
            Instruction::LocalGet(destination_pointer),
            Instruction::LocalGet(source_pointer),
            v128_load(byte_offset),
            Instruction::I32Const(shift_count),
            simd_op(subop),
            v128_store(byte_offset),
        ]);
    }
}

fn emit_narrow_saturating(
    alloc: &mut impl SimdScratchAlloc,
    source_pointer: u32,
    destination_pointer: u32,
    narrow_subop: u32,
    store_lane_instruction: Instruction,
    output_instructions: &mut Vec<Instruction>,
) {
    let vector_local = alloc.alloc_local(ValType::V128);
    output_instructions.extend([
        Instruction::LocalGet(destination_pointer),
        Instruction::LocalGet(source_pointer),
        v128_load(0),
        Instruction::LocalTee(vector_local),
        Instruction::LocalGet(vector_local),
        simd_op(narrow_subop),
        store_lane_instruction,
    ]);
}

fn emit_load_extend_128(
    source_pointer: u32,
    destination_pointer: u32,
    load_instruction: Instruction,
    extend_subop: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    output_instructions.extend([
        Instruction::LocalGet(destination_pointer),
        Instruction::LocalGet(source_pointer),
        load_instruction,
        simd_op(extend_subop),
        v128_store(0),
    ]);
}

fn emit_movemask_128(
    source_pointer: u32,
    destination_pointer: u32,
    bitmask_subop: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    output_instructions.extend([
        Instruction::LocalGet(destination_pointer),
        Instruction::LocalGet(source_pointer),
        v128_load(0),
        simd_op(bitmask_subop),
        Instruction::I32Store(MemArg::new(1, 0)),
    ]);
}

fn emit_widen_128_to_256(
    source_pointer: u32,
    destination_pointer: u32,
    extend_low_subop: u32,
    extend_high_subop: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    for (byte_offset, extend_subop) in [(0u64, extend_low_subop), (16u64, extend_high_subop)] {
        output_instructions.extend([
            Instruction::LocalGet(destination_pointer),
            Instruction::LocalGet(source_pointer),
            v128_load(0),
            simd_op(extend_subop),
            v128_store(byte_offset),
        ]);
    }
}

/// Emits Wasm `0xFD` instructions for `PackedIntegerUnaryOperation`.
/// `source_pointer` and `destination_pointer` must be locals of target address type (`i32` / `i64`).
pub fn emit_packed_integer_unary(
    alloc: &mut impl SimdScratchAlloc,
    operation: PackedIntegerUnaryOperation,
    source_pointer: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) -> Result<(), &'static str> {
    use PackedIntegerUnaryOperation as Op;

    match operation {
        Op::AesMixColumns | Op::AesInverseMixColumns => {
            return Err("this vector round requires a matching x86-64 or AArch64 target");
        }

        // Immediate lane shifts (128-bit and 256-bit).
        Op::ShiftRightArithmeticI16x8 { count } => emit_chunked_unary_shift(
            source_pointer,
            destination_pointer,
            i32::from(count),
            SUBOP_I16X8_SHR_S,
            16,
            output_instructions,
        ),
        Op::ShiftLeftI16x8 { count } => emit_chunked_unary_shift(
            source_pointer,
            destination_pointer,
            i32::from(count),
            SUBOP_I16X8_SHL,
            16,
            output_instructions,
        ),
        Op::ShiftRightLogicalI16x8 { count } => emit_chunked_unary_shift(
            source_pointer,
            destination_pointer,
            i32::from(count),
            SUBOP_I16X8_SHR_U,
            16,
            output_instructions,
        ),
        Op::ShiftRightArithmeticI32x4 { count } => emit_chunked_unary_shift(
            source_pointer,
            destination_pointer,
            i32::from(count),
            SUBOP_I32X4_SHR_S,
            16,
            output_instructions,
        ),
        Op::ShiftLeftU32x4 { count } | Op::ShiftLeftI32x4 { count } => emit_chunked_unary_shift(
            source_pointer,
            destination_pointer,
            i32::from(count),
            SUBOP_I32X4_SHL,
            16,
            output_instructions,
        ),
        Op::ShiftRightLogicalU32x4 { count } | Op::ShiftRightLogicalI32x4 { count } => {
            emit_chunked_unary_shift(
                source_pointer,
                destination_pointer,
                i32::from(count),
                SUBOP_I32X4_SHR_U,
                16,
                output_instructions,
            )
        }
        Op::ShiftLeftU64x2 { count } => emit_chunked_unary_shift(
            source_pointer,
            destination_pointer,
            i32::from(count),
            SUBOP_I64X2_SHL,
            16,
            output_instructions,
        ),
        Op::ShiftRightLogicalU64x2 { count } => emit_chunked_unary_shift(
            source_pointer,
            destination_pointer,
            i32::from(count),
            SUBOP_I64X2_SHR_U,
            16,
            output_instructions,
        ),
        Op::ShiftRightArithmeticI16x16 { count } => emit_chunked_unary_shift(
            source_pointer,
            destination_pointer,
            i32::from(count),
            SUBOP_I16X8_SHR_S,
            32,
            output_instructions,
        ),
        Op::ShiftLeftI16x16 { count } => emit_chunked_unary_shift(
            source_pointer,
            destination_pointer,
            i32::from(count),
            SUBOP_I16X8_SHL,
            32,
            output_instructions,
        ),
        Op::ShiftRightLogicalI16x16 { count } => emit_chunked_unary_shift(
            source_pointer,
            destination_pointer,
            i32::from(count),
            SUBOP_I16X8_SHR_U,
            32,
            output_instructions,
        ),
        Op::ShiftRightArithmeticI32x8 { count } => emit_chunked_unary_shift(
            source_pointer,
            destination_pointer,
            i32::from(count),
            SUBOP_I32X4_SHR_S,
            32,
            output_instructions,
        ),
        Op::ShiftRightLogicalI32x8 { count } => emit_chunked_unary_shift(
            source_pointer,
            destination_pointer,
            i32::from(count),
            SUBOP_I32X4_SHR_U,
            32,
            output_instructions,
        ),

        // Chunked single-instruction unary ops (abs and in-place widens).
        Op::AbsI8x16 => emit_chunked_unary_op(
            source_pointer,
            destination_pointer,
            SUBOP_I8X16_ABS,
            16,
            output_instructions,
        ),
        Op::AbsI8x32 => emit_chunked_unary_op(
            source_pointer,
            destination_pointer,
            SUBOP_I8X16_ABS,
            32,
            output_instructions,
        ),
        Op::AbsI16x8 => emit_chunked_unary_op(
            source_pointer,
            destination_pointer,
            SUBOP_I16X8_ABS,
            16,
            output_instructions,
        ),
        Op::AbsI32x4 => emit_chunked_unary_op(
            source_pointer,
            destination_pointer,
            SUBOP_I32X4_ABS,
            16,
            output_instructions,
        ),
        Op::WidenLowI16x8ToI32x4 => emit_chunked_unary_op(
            source_pointer,
            destination_pointer,
            SUBOP_I32X4_EXTEND_LOW_I16X8_S,
            16,
            output_instructions,
        ),
        Op::WidenHighI16x8ToI32x4 => emit_chunked_unary_op(
            source_pointer,
            destination_pointer,
            SUBOP_I32X4_EXTEND_HIGH_I16X8_S,
            16,
            output_instructions,
        ),
        Op::WidenLowInLanesU8x32ToI16x16 => emit_chunked_unary_op(
            source_pointer,
            destination_pointer,
            SUBOP_I16X8_EXTEND_LOW_I8X16_U,
            32,
            output_instructions,
        ),
        Op::WidenHighInLanesU8x32ToI16x16 => emit_chunked_unary_op(
            source_pointer,
            destination_pointer,
            SUBOP_I16X8_EXTEND_HIGH_I8X16_U,
            32,
            output_instructions,
        ),

        // Sub-128-bit load + extend widens.
        Op::WidenU8x8ToI16x8 => emit_load_extend_128(
            source_pointer,
            destination_pointer,
            v128_load64_zero(0),
            SUBOP_I16X8_EXTEND_LOW_I8X16_U,
            output_instructions,
        ),
        Op::WidenU8x4ToI16x8 => emit_load_extend_128(
            source_pointer,
            destination_pointer,
            v128_load32_zero(0),
            SUBOP_I16X8_EXTEND_LOW_I8X16_U,
            output_instructions,
        ),
        Op::WidenI16x4ToI32x4 => emit_load_extend_128(
            source_pointer,
            destination_pointer,
            v128_load64_zero(0),
            SUBOP_I32X4_EXTEND_LOW_I16X8_S,
            output_instructions,
        ),

        // 128-bit -> 256-bit widens.
        Op::WidenU8x16ToI16x16 => emit_widen_128_to_256(
            source_pointer,
            destination_pointer,
            SUBOP_I16X8_EXTEND_LOW_I8X16_U,
            SUBOP_I16X8_EXTEND_HIGH_I8X16_U,
            output_instructions,
        ),
        Op::WidenI16x8ToI32x8 => emit_widen_128_to_256(
            source_pointer,
            destination_pointer,
            SUBOP_I32X4_EXTEND_LOW_I16X8_S,
            SUBOP_I32X4_EXTEND_HIGH_I16X8_S,
            output_instructions,
        ),
        Op::WidenU8x8ToI32x8 => {
            for (byte_offset, extend_subop) in [
                (0u64, SUBOP_I32X4_EXTEND_LOW_I16X8_U),
                (16u64, SUBOP_I32X4_EXTEND_HIGH_I16X8_U),
            ] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_pointer),
                    v128_load64_zero(0),
                    simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                    simd_op(extend_subop),
                    v128_store(byte_offset),
                ]);
            }
        }
        Op::WidenDupU8x4ToI16x8 => {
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

        // Saturating narrows.
        Op::NarrowI16x8ToU8x8Saturating => emit_narrow_saturating(
            alloc,
            source_pointer,
            destination_pointer,
            SUBOP_I8X16_NARROW_I16X8_U,
            v128_store64_lane(0, 0),
            output_instructions,
        ),
        Op::NarrowI16x8ToU8x4Saturating => emit_narrow_saturating(
            alloc,
            source_pointer,
            destination_pointer,
            SUBOP_I8X16_NARROW_I16X8_U,
            v128_store32_lane(0, 0),
            output_instructions,
        ),
        Op::NarrowI32x4ToI16x4Saturating => emit_narrow_saturating(
            alloc,
            source_pointer,
            destination_pointer,
            SUBOP_I16X8_NARROW_I32X4_S,
            v128_store64_lane(0, 0),
            output_instructions,
        ),

        // Bitmask extraction.
        Op::MovemaskU8x16 => emit_movemask_128(
            source_pointer,
            destination_pointer,
            SUBOP_I8X16_BITMASK,
            output_instructions,
        ),
        Op::MovemaskU32x4 => emit_movemask_128(
            source_pointer,
            destination_pointer,
            SUBOP_I32X4_BITMASK,
            output_instructions,
        ),
        Op::MovemaskU64x2 => emit_movemask_128(
            source_pointer,
            destination_pointer,
            SUBOP_I64X2_BITMASK,
            output_instructions,
        ),
        Op::MovemaskU8x32 => {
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

        // Byte-level vector shifts.
        Op::ShiftLeftBytesU8x16 { count } | Op::ShiftRightBytesU8x16 { count } => {
            let shift = usize::from(count.min(16));
            let is_left = matches!(operation, Op::ShiftLeftBytesU8x16 { .. });
            let shuffle_mask: [u8; 16] = std::array::from_fn(|lane_index| {
                if is_left {
                    if lane_index >= shift {
                        (lane_index - shift) as u8
                    } else {
                        16
                    }
                } else if lane_index + shift < 16 {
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
                i8x16_shuffle(shuffle_mask),
                v128_store(0),
            ]);
        }

        // Memory-to-memory copies, casts, and half extracts.
        Op::LoadI16x4ZeroExtend => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(source_pointer),
                v128_load64_zero(0),
                v128_store(0),
            ]);
        }
        Op::LoadLeU32x4
        | Op::LoadLeI16x8
        | Op::StoreLeI16x8
        | Op::LoadLeU16x8
        | Op::StoreLeU16x8
        | Op::LoadLeI32x4
        | Op::StoreLeI32x4
        | Op::StoreLeU32x4
        | Op::CastU16x8ToI16x8
        | Op::CastI16x8ToU16x8
        | Op::CastU32x4ToI32x4
        | Op::CastI32x4ToU32x4
        | Op::CastU64x2ToU8x16
        | Op::CastU8x16ToU64x2
        | Op::LowHalfU8x32
        | Op::LowHalfI16x16
        | Op::LowHalfI32x8 => emit_chunked_copy(
            source_pointer,
            destination_pointer,
            0,
            16,
            output_instructions,
        ),
        Op::HighHalfU8x32 | Op::HighHalfI16x16 | Op::HighHalfI32x8 => emit_chunked_copy(
            source_pointer,
            destination_pointer,
            16,
            16,
            output_instructions,
        ),
        Op::LoadLeI32x8
        | Op::BitcastI32x8ToU8x32
        | Op::BitcastI8x32ToU8x32
        | Op::BitcastU8x32ToI8x32
        | Op::BitcastI16x16ToU8x32
        | Op::BitcastU8x32ToI16x16 => emit_chunked_copy(
            source_pointer,
            destination_pointer,
            0,
            32,
            output_instructions,
        ),

        // Rounding shifts.
        Op::RoundingShiftRightArithmeticI32x4 { count } => {
            if count == 0 {
                emit_chunked_copy(
                    source_pointer,
                    destination_pointer,
                    0,
                    16,
                    output_instructions,
                );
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
        Op::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { count } => {
            let shifted_local = alloc.alloc_local(ValType::V128);
            if count == 0 {
                output_instructions.extend([
                    Instruction::LocalGet(source_pointer),
                    v128_load(0),
                    Instruction::I32Const(255),
                    simd_op(SUBOP_I16X8_SPLAT),
                    simd_op(SUBOP_I16X8_MIN_U),
                    Instruction::LocalSet(shifted_local),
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
                    Instruction::LocalSet(shifted_local),
                ]);
            }
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(shifted_local),
                Instruction::LocalGet(shifted_local),
                simd_op(SUBOP_I8X16_NARROW_I16X8_U),
                v128_store64_lane(0, 0),
            ]);
        }
        Op::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { count } => {
            let shifted_local = alloc.alloc_local(ValType::V128);
            if count == 0 {
                output_instructions.extend([
                    Instruction::LocalGet(source_pointer),
                    v128_load(0),
                    Instruction::LocalSet(shifted_local),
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
                    Instruction::LocalSet(shifted_local),
                ]);
            }
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(shifted_local),
                Instruction::LocalGet(shifted_local),
                simd_op(SUBOP_I8X16_NARROW_I16X8_U),
                v128_store64_lane(0, 0),
            ]);
        }

        // Horizontal reductions.
        Op::ReduceAddU8x16 => emit_reduce_int_wasm(
            alloc,
            IntReduceSpec {
                shifts: &[8, 4, 2, 1],
                combine_subop: SUBOP_I8X16_ADD,
                extract_subop: SUBOP_I8X16_EXTRACT_LANE_U,
                result_mask: Some(0xFF),
            },
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::ReduceMinU8x16 => emit_reduce_int_wasm(
            alloc,
            IntReduceSpec {
                shifts: &[8, 4, 2, 1],
                combine_subop: SUBOP_I8X16_MIN_U,
                extract_subop: SUBOP_I8X16_EXTRACT_LANE_U,
                result_mask: Some(0xFF),
            },
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::ReduceMaxU8x16 => emit_reduce_int_wasm(
            alloc,
            IntReduceSpec {
                shifts: &[8, 4, 2, 1],
                combine_subop: SUBOP_I8X16_MAX_U,
                extract_subop: SUBOP_I8X16_EXTRACT_LANE_U,
                result_mask: Some(0xFF),
            },
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::ReduceAddI16x8 => emit_reduce_int_wasm(
            alloc,
            IntReduceSpec {
                shifts: &[8, 4, 2],
                combine_subop: SUBOP_I16X8_ADD,
                extract_subop: SUBOP_I16X8_EXTRACT_LANE_U,
                result_mask: Some(0xFFFF),
            },
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::ReduceMinI16x8 => emit_reduce_int_wasm(
            alloc,
            IntReduceSpec {
                shifts: &[8, 4, 2],
                combine_subop: SUBOP_I16X8_MIN_S,
                extract_subop: SUBOP_I16X8_EXTRACT_LANE_U,
                result_mask: Some(0xFFFF),
            },
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::ReduceMaxI16x8 => emit_reduce_int_wasm(
            alloc,
            IntReduceSpec {
                shifts: &[8, 4, 2],
                combine_subop: SUBOP_I16X8_MAX_S,
                extract_subop: SUBOP_I16X8_EXTRACT_LANE_U,
                result_mask: Some(0xFFFF),
            },
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::ReduceMinU16x8 => emit_reduce_int_wasm(
            alloc,
            IntReduceSpec {
                shifts: &[8, 4, 2],
                combine_subop: SUBOP_I16X8_MIN_U,
                extract_subop: SUBOP_I16X8_EXTRACT_LANE_U,
                result_mask: Some(0xFFFF),
            },
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::ReduceMaxU16x8 => emit_reduce_int_wasm(
            alloc,
            IntReduceSpec {
                shifts: &[8, 4, 2],
                combine_subop: SUBOP_I16X8_MAX_U,
                extract_subop: SUBOP_I16X8_EXTRACT_LANE_U,
                result_mask: Some(0xFFFF),
            },
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::ReduceAddI32x4 => emit_reduce_int_wasm(
            alloc,
            IntReduceSpec {
                shifts: &[8, 4],
                combine_subop: SUBOP_I32X4_ADD,
                extract_subop: SUBOP_I32X4_EXTRACT_LANE,
                result_mask: None,
            },
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::ReduceMinI32x4 => emit_reduce_int_wasm(
            alloc,
            IntReduceSpec {
                shifts: &[8, 4],
                combine_subop: SUBOP_I32X4_MIN_S,
                extract_subop: SUBOP_I32X4_EXTRACT_LANE,
                result_mask: None,
            },
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::ReduceMaxI32x4 => emit_reduce_int_wasm(
            alloc,
            IntReduceSpec {
                shifts: &[8, 4],
                combine_subop: SUBOP_I32X4_MAX_S,
                extract_subop: SUBOP_I32X4_EXTRACT_LANE,
                result_mask: None,
            },
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::ReduceMinU32x4 => emit_reduce_int_wasm(
            alloc,
            IntReduceSpec {
                shifts: &[8, 4],
                combine_subop: SUBOP_I32X4_MIN_U,
                extract_subop: SUBOP_I32X4_EXTRACT_LANE,
                result_mask: None,
            },
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::ReduceMaxU32x4 => emit_reduce_int_wasm(
            alloc,
            IntReduceSpec {
                shifts: &[8, 4],
                combine_subop: SUBOP_I32X4_MAX_U,
                extract_subop: SUBOP_I32X4_EXTRACT_LANE,
                result_mask: None,
            },
            source_pointer,
            destination_pointer,
            output_instructions,
        ),

        // Interleave / deinterleave and lane shuffles.
        Op::Deinterleave3U8x16 => emit_deinterleave3_u8x16(
            alloc,
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::Interleave3U8x16 => emit_interleave3_u8x16(
            alloc,
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::Deinterleave4U8x16 => emit_deinterleave4_u8x16(
            alloc,
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::Interleave4U8x16 => emit_interleave4_u8x16(
            alloc,
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::Interleave4U8x8 => emit_interleave4_u8x8(
            alloc,
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
        Op::ShuffleU32x4 { control } => emit_shuffle_4x32(
            alloc,
            control,
            source_pointer,
            destination_pointer,
            output_instructions,
        ),
    }
    Ok(())
}
