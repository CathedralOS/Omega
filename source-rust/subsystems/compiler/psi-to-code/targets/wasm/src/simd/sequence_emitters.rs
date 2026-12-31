// Shared Wasm SIMD sequence builders, shuffles, interleave/deinterleave, CLMUL, and reductions.

use super::*;

pub(super) fn emit_shuffle_4x32(
    scratch_allocator: &mut impl SimdScratchAlloc,
    control: u8,
    source_pointer_local: u32,
    destination_pointer_local: u32,
    instructions: &mut Vec<Instruction>,
) {
    let vector_local = scratch_allocator.alloc_local(ValType::V128);
    let shuffle_mask: [u8; 16] = std::array::from_fn(|byte_index| {
        let source_lane = (control >> (2 * (byte_index / 4))) & 0x03;
        source_lane * 4 + (byte_index % 4) as u8
    });
    instructions.extend([
        Instruction::LocalGet(source_pointer_local),
        v128_load(0),
        Instruction::LocalSet(vector_local),
        Instruction::LocalGet(destination_pointer_local),
        Instruction::LocalGet(vector_local),
        Instruction::LocalGet(vector_local),
        i8x16_shuffle(shuffle_mask),
        v128_store(0),
    ]);
}

pub(super) fn emit_simple_binop(
    left_pointer: u32,
    right_pointer: u32,
    destination_pointer: u32,
    subop: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    output_instructions.extend([
        Instruction::LocalGet(destination_pointer),
        Instruction::LocalGet(left_pointer),
        v128_load(0),
        Instruction::LocalGet(right_pointer),
        v128_load(0),
        simd_op(subop),
        v128_store(0),
    ]);
}

pub(super) fn emit_256_binop(
    left_pointer: u32,
    right_pointer: u32,
    destination_pointer: u32,
    subop: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    emit_chunked_binop(
        left_pointer,
        right_pointer,
        destination_pointer,
        subop,
        32,
        output_instructions,
    );
}

pub(super) fn emit_chunked_binop(
    left_pointer: u32,
    right_pointer: u32,
    destination_pointer: u32,
    subop: u32,
    byte_count: u64,
    output_instructions: &mut Vec<Instruction>,
) {
    for byte_offset in (0..byte_count).step_by(16) {
        output_instructions.extend([
            Instruction::LocalGet(destination_pointer),
            Instruction::LocalGet(left_pointer),
            v128_load(byte_offset),
            Instruction::LocalGet(right_pointer),
            v128_load(byte_offset),
            simd_op(subop),
            v128_store(byte_offset),
        ]);
    }
}

pub(super) fn emit_deinterleave3_u8x16(
    alloc: &mut impl SimdScratchAlloc,
    source_pointer: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    let c0 = alloc.alloc_local(ValType::V128);
    let c1 = alloc.alloc_local(ValType::V128);
    let c2 = alloc.alloc_local(ValType::V128);
    output_instructions.extend([
        Instruction::LocalGet(source_pointer),
        v128_load(0),
        Instruction::LocalSet(c0),
        Instruction::LocalGet(source_pointer),
        v128_load(16),
        Instruction::LocalSet(c1),
        Instruction::LocalGet(source_pointer),
        v128_load(32),
        Instruction::LocalSet(c2),
        // Channel 0 -> dst + 0
        Instruction::LocalGet(destination_pointer),
        Instruction::LocalGet(c0),
        Instruction::LocalGet(c1),
        i8x16_shuffle([0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 0, 0, 0, 0, 0]),
        Instruction::LocalGet(c2),
        i8x16_shuffle([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 20, 23, 26, 29]),
        v128_store(0),
        // Channel 1 -> dst + 16
        Instruction::LocalGet(destination_pointer),
        Instruction::LocalGet(c0),
        Instruction::LocalGet(c1),
        i8x16_shuffle([1, 4, 7, 10, 13, 16, 19, 22, 25, 28, 31, 0, 0, 0, 0, 0]),
        Instruction::LocalGet(c2),
        i8x16_shuffle([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 21, 24, 27, 30]),
        v128_store(16),
        // Channel 2 -> dst + 32
        Instruction::LocalGet(destination_pointer),
        Instruction::LocalGet(c0),
        Instruction::LocalGet(c1),
        i8x16_shuffle([2, 5, 8, 11, 14, 17, 20, 23, 26, 29, 0, 0, 0, 0, 0, 0]),
        Instruction::LocalGet(c2),
        i8x16_shuffle([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 19, 22, 25, 28, 31]),
        v128_store(32),
    ]);
}

pub(super) fn emit_interleave3_u8x16(
    alloc: &mut impl SimdScratchAlloc,
    source_pointer: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    let red_local = alloc.alloc_local(ValType::V128);
    let green_local = alloc.alloc_local(ValType::V128);
    let blue_local = alloc.alloc_local(ValType::V128);
    output_instructions.extend([
        Instruction::LocalGet(source_pointer),
        v128_load(0),
        Instruction::LocalSet(red_local),
        Instruction::LocalGet(source_pointer),
        v128_load(16),
        Instruction::LocalSet(green_local),
        Instruction::LocalGet(source_pointer),
        v128_load(32),
        Instruction::LocalSet(blue_local),
        // Chunk 0 -> dst + 0
        Instruction::LocalGet(destination_pointer),
        Instruction::LocalGet(red_local),
        Instruction::LocalGet(green_local),
        i8x16_shuffle([0, 16, 0, 1, 17, 0, 2, 18, 0, 3, 19, 0, 4, 20, 0, 5]),
        Instruction::LocalGet(blue_local),
        i8x16_shuffle([0, 1, 16, 3, 4, 17, 6, 7, 18, 9, 10, 19, 12, 13, 20, 15]),
        v128_store(0),
        // Chunk 1 -> dst + 16
        Instruction::LocalGet(destination_pointer),
        Instruction::LocalGet(red_local),
        Instruction::LocalGet(green_local),
        i8x16_shuffle([21, 0, 6, 22, 0, 7, 23, 0, 8, 24, 0, 9, 25, 0, 10, 26]),
        Instruction::LocalGet(blue_local),
        i8x16_shuffle([0, 21, 2, 3, 22, 5, 6, 23, 8, 9, 24, 11, 12, 25, 14, 15]),
        v128_store(16),
        // Chunk 2 -> dst + 32
        Instruction::LocalGet(destination_pointer),
        Instruction::LocalGet(red_local),
        Instruction::LocalGet(green_local),
        i8x16_shuffle([0, 11, 27, 0, 12, 28, 0, 13, 29, 0, 14, 30, 0, 15, 31, 0]),
        Instruction::LocalGet(blue_local),
        i8x16_shuffle([26, 1, 2, 27, 4, 5, 28, 7, 8, 29, 10, 11, 30, 13, 14, 31]),
        v128_store(32),
    ]);
}

pub(super) fn emit_deinterleave4_u8x16(
    alloc: &mut impl SimdScratchAlloc,
    source_pointer: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    let c0 = alloc.alloc_local(ValType::V128);
    let c1 = alloc.alloc_local(ValType::V128);
    let c2 = alloc.alloc_local(ValType::V128);
    let c3 = alloc.alloc_local(ValType::V128);
    output_instructions.extend([
        Instruction::LocalGet(source_pointer),
        v128_load(0),
        Instruction::LocalSet(c0),
        Instruction::LocalGet(source_pointer),
        v128_load(16),
        Instruction::LocalSet(c1),
        Instruction::LocalGet(source_pointer),
        v128_load(32),
        Instruction::LocalSet(c2),
        Instruction::LocalGet(source_pointer),
        v128_load(48),
        Instruction::LocalSet(c3),
    ]);
    for channel_index in 0..4u8 {
        output_instructions.extend([
            Instruction::LocalGet(destination_pointer),
            Instruction::LocalGet(c0),
            Instruction::LocalGet(c1),
            i8x16_shuffle([
                channel_index,
                channel_index + 4,
                channel_index + 8,
                channel_index + 12,
                16 + channel_index,
                16 + channel_index + 4,
                16 + channel_index + 8,
                16 + channel_index + 12,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
            ]),
            Instruction::LocalGet(c2),
            Instruction::LocalGet(c3),
            i8x16_shuffle([
                channel_index,
                channel_index + 4,
                channel_index + 8,
                channel_index + 12,
                16 + channel_index,
                16 + channel_index + 4,
                16 + channel_index + 8,
                16 + channel_index + 12,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
            ]),
            i8x16_shuffle([0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23]),
            v128_store(u64::from(channel_index) * 16),
        ]);
    }
}

pub(super) fn emit_interleave4_u8x16(
    alloc: &mut impl SimdScratchAlloc,
    source_pointer: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    let c0 = alloc.alloc_local(ValType::V128);
    let c1 = alloc.alloc_local(ValType::V128);
    let c2 = alloc.alloc_local(ValType::V128);
    let c3 = alloc.alloc_local(ValType::V128);
    let p02_lo = alloc.alloc_local(ValType::V128);
    let p02_hi = alloc.alloc_local(ValType::V128);
    let p13_lo = alloc.alloc_local(ValType::V128);
    let p13_hi = alloc.alloc_local(ValType::V128);
    const PAIR_LO: [u8; 16] = [0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23];
    const PAIR_HI: [u8; 16] = [8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31];
    output_instructions.extend([
        Instruction::LocalGet(source_pointer),
        v128_load(0),
        Instruction::LocalSet(c0),
        Instruction::LocalGet(source_pointer),
        v128_load(16),
        Instruction::LocalSet(c1),
        Instruction::LocalGet(source_pointer),
        v128_load(32),
        Instruction::LocalSet(c2),
        Instruction::LocalGet(source_pointer),
        v128_load(48),
        Instruction::LocalSet(c3),
        Instruction::LocalGet(c0),
        Instruction::LocalGet(c2),
        i8x16_shuffle(PAIR_LO),
        Instruction::LocalSet(p02_lo),
        Instruction::LocalGet(c0),
        Instruction::LocalGet(c2),
        i8x16_shuffle(PAIR_HI),
        Instruction::LocalSet(p02_hi),
        Instruction::LocalGet(c1),
        Instruction::LocalGet(c3),
        i8x16_shuffle(PAIR_LO),
        Instruction::LocalSet(p13_lo),
        Instruction::LocalGet(c1),
        Instruction::LocalGet(c3),
        i8x16_shuffle(PAIR_HI),
        Instruction::LocalSet(p13_hi),
        Instruction::LocalGet(destination_pointer),
        Instruction::LocalGet(p02_lo),
        Instruction::LocalGet(p13_lo),
        i8x16_shuffle(PAIR_LO),
        v128_store(0),
        Instruction::LocalGet(destination_pointer),
        Instruction::LocalGet(p02_lo),
        Instruction::LocalGet(p13_lo),
        i8x16_shuffle(PAIR_HI),
        v128_store(16),
        Instruction::LocalGet(destination_pointer),
        Instruction::LocalGet(p02_hi),
        Instruction::LocalGet(p13_hi),
        i8x16_shuffle(PAIR_LO),
        v128_store(32),
        Instruction::LocalGet(destination_pointer),
        Instruction::LocalGet(p02_hi),
        Instruction::LocalGet(p13_hi),
        i8x16_shuffle(PAIR_HI),
        v128_store(48),
    ]);
}

pub(super) fn emit_interleave4_u8x8(
    alloc: &mut impl SimdScratchAlloc,
    source_pointer: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    let p02 = alloc.alloc_local(ValType::V128);
    let p13 = alloc.alloc_local(ValType::V128);
    const PAIR_LO: [u8; 16] = [0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23];
    const PAIR_HI: [u8; 16] = [8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31];
    output_instructions.extend([
        Instruction::LocalGet(source_pointer),
        v128_load64_zero(0),
        Instruction::LocalGet(source_pointer),
        v128_load64_zero(16),
        i8x16_shuffle(PAIR_LO),
        Instruction::LocalSet(p02),
        Instruction::LocalGet(source_pointer),
        v128_load64_zero(8),
        Instruction::LocalGet(source_pointer),
        v128_load64_zero(24),
        i8x16_shuffle(PAIR_LO),
        Instruction::LocalSet(p13),
        Instruction::LocalGet(destination_pointer),
        Instruction::LocalGet(p02),
        Instruction::LocalGet(p13),
        i8x16_shuffle(PAIR_LO),
        v128_store(0),
        Instruction::LocalGet(destination_pointer),
        Instruction::LocalGet(p02),
        Instruction::LocalGet(p13),
        i8x16_shuffle(PAIR_HI),
        v128_store(16),
    ]);
}

pub(super) fn emit_clmul_step_u64x2(
    alloc: &mut impl SimdScratchAlloc,
    products: &[(u64, u64)],
    left_pointer: u32,
    right_pointer: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    let left_local = alloc.alloc_local(ValType::I64);
    let right_local = alloc.alloc_local(ValType::I64);
    let low_local = alloc.alloc_local(ValType::I64);
    let high_local = alloc.alloc_local(ValType::I64);
    let bit = alloc.alloc_local(ValType::I64);

    output_instructions.extend([
        Instruction::I64Const(0),
        Instruction::LocalSet(low_local),
        Instruction::I64Const(0),
        Instruction::LocalSet(high_local),
    ]);

    for &(left_offset, right_offset) in products {
        output_instructions.extend([
            Instruction::LocalGet(left_pointer),
            Instruction::I64Load(MemArg::new(1, left_offset)),
            Instruction::LocalSet(left_local),
            Instruction::LocalGet(right_pointer),
            Instruction::I64Load(MemArg::new(1, right_offset)),
            Instruction::LocalSet(right_local),
            // i = 0
            Instruction::LocalGet(right_local),
            Instruction::I64Const(1),
            Instruction::I64And,
            Instruction::I64Const(0),
            Instruction::I64Ne,
            Instruction::If(BlockType::Empty),
            Instruction::LocalGet(low_local),
            Instruction::LocalGet(left_local),
            Instruction::I64Xor,
            Instruction::LocalSet(low_local),
            Instruction::End,
            // i = 1..64
            Instruction::I64Const(1),
            Instruction::LocalSet(bit),
            Instruction::Loop(BlockType::Empty),
            Instruction::LocalGet(right_local),
            Instruction::LocalGet(bit),
            Instruction::I64ShrU,
            Instruction::I64Const(1),
            Instruction::I64And,
            Instruction::I64Const(0),
            Instruction::I64Ne,
            Instruction::If(BlockType::Empty),
            Instruction::LocalGet(low_local),
            Instruction::LocalGet(left_local),
            Instruction::LocalGet(bit),
            Instruction::I64Shl,
            Instruction::I64Xor,
            Instruction::LocalSet(low_local),
            Instruction::LocalGet(high_local),
            Instruction::LocalGet(left_local),
            Instruction::I64Const(64),
            Instruction::LocalGet(bit),
            Instruction::I64Sub,
            Instruction::I64ShrU,
            Instruction::I64Xor,
            Instruction::LocalSet(high_local),
            Instruction::End,
            Instruction::LocalGet(bit),
            Instruction::I64Const(1),
            Instruction::I64Add,
            Instruction::LocalTee(bit),
            Instruction::I64Const(64),
            Instruction::I64LtU,
            Instruction::BrIf(0),
            Instruction::End,
        ]);
    }

    output_instructions.extend([
        Instruction::LocalGet(destination_pointer),
        Instruction::LocalGet(low_local),
        Instruction::I64Store(MemArg::new(1, 0)),
        Instruction::LocalGet(destination_pointer),
        Instruction::LocalGet(high_local),
        Instruction::I64Store(MemArg::new(1, 8)),
    ]);
}

pub(super) fn emit_shift_lanes_16x8_wasm(
    alloc: &mut impl SimdScratchAlloc,
    signed: bool,
    left_pointer: u32,
    right_pointer: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    let vl = alloc.alloc_local(ValType::V128);
    let vr = alloc.alloc_local(ValType::V128);
    let result_local = alloc.alloc_local(ValType::V128);
    let value_local = alloc.alloc_local(ValType::I32);
    let sh = alloc.alloc_local(ValType::I32);
    let lane_out = alloc.alloc_local(ValType::I32);
    output_instructions.extend([
        Instruction::LocalGet(left_pointer),
        v128_load(0),
        Instruction::LocalSet(vl),
        Instruction::LocalGet(right_pointer),
        v128_load(0),
        Instruction::LocalSet(vr),
        v128_const([0; 16]),
        Instruction::LocalSet(result_local),
    ]);
    let extract_val = if signed {
        SUBOP_I16X8_EXTRACT_LANE_S
    } else {
        SUBOP_I16X8_EXTRACT_LANE_U
    };
    for lane in 0u8..8 {
        output_instructions.extend([
            Instruction::LocalGet(vl),
            simd_lane_op(extract_val, lane),
            Instruction::LocalSet(value_local),
            // Sign-extend low 8 bits of shift lane to i32.
            Instruction::LocalGet(vr),
            simd_lane_op(SUBOP_I16X8_EXTRACT_LANE_U, lane),
            Instruction::I32Const(24),
            Instruction::I32Shl,
            Instruction::I32Const(24),
            Instruction::I32ShrS,
            Instruction::LocalTee(sh),
            Instruction::I32Const(0),
            Instruction::I32GeS,
            Instruction::If(BlockType::Empty),
            Instruction::LocalGet(sh),
            Instruction::I32Const(16),
            Instruction::I32GeS,
            Instruction::If(BlockType::Empty),
            Instruction::I32Const(0),
            Instruction::LocalSet(lane_out),
            Instruction::Else,
            Instruction::LocalGet(value_local),
            Instruction::LocalGet(sh),
            Instruction::I32Shl,
            Instruction::LocalSet(lane_out),
            Instruction::End,
            Instruction::Else,
            Instruction::I32Const(0),
            Instruction::LocalGet(sh),
            Instruction::I32Sub,
            Instruction::LocalTee(sh),
            Instruction::I32Const(16),
            Instruction::I32GeS,
            Instruction::If(BlockType::Empty),
        ]);
        if signed {
            output_instructions.extend([
                Instruction::LocalGet(value_local),
                Instruction::I32Const(15),
                Instruction::I32ShrS,
                Instruction::LocalSet(lane_out),
            ]);
        } else {
            output_instructions.extend([Instruction::I32Const(0), Instruction::LocalSet(lane_out)]);
        }
        output_instructions.extend([
            Instruction::Else,
            Instruction::LocalGet(value_local),
            Instruction::LocalGet(sh),
            if signed {
                Instruction::I32ShrS
            } else {
                Instruction::I32ShrU
            },
            Instruction::LocalSet(lane_out),
            Instruction::End,
            Instruction::End,
            Instruction::LocalGet(result_local),
            Instruction::LocalGet(lane_out),
            simd_lane_op(SUBOP_I16X8_REPLACE_LANE, lane),
            Instruction::LocalSet(result_local),
        ]);
    }
    output_instructions.extend([
        Instruction::LocalGet(destination_pointer),
        Instruction::LocalGet(result_local),
        v128_store(0),
    ]);
}

pub(super) fn emit_reduce_int_wasm(
    alloc: &mut impl SimdScratchAlloc,
    operation: PackedIntegerUnaryOperation,
    source_pointer: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    use PackedIntegerUnaryOperation as U;
    let vector_local = alloc.alloc_local(ValType::V128);
    output_instructions.extend([
        Instruction::LocalGet(source_pointer),
        v128_load(0),
        Instruction::LocalSet(vector_local),
    ]);
    let (shifts, combine, extract, mask): (&[u8], u32, u32, Option<i32>) = match operation {
        U::ReduceAddU8x16 => (
            &[8, 4, 2, 1],
            SUBOP_I8X16_ADD,
            SUBOP_I8X16_EXTRACT_LANE_U,
            Some(0xFF),
        ),
        U::ReduceMinU8x16 => (
            &[8, 4, 2, 1],
            SUBOP_I8X16_MIN_U,
            SUBOP_I8X16_EXTRACT_LANE_U,
            Some(0xFF),
        ),
        U::ReduceMaxU8x16 => (
            &[8, 4, 2, 1],
            SUBOP_I8X16_MAX_U,
            SUBOP_I8X16_EXTRACT_LANE_U,
            Some(0xFF),
        ),
        U::ReduceAddI16x8 => (
            &[8, 4, 2],
            SUBOP_I16X8_ADD,
            SUBOP_I16X8_EXTRACT_LANE_U,
            Some(0xFFFF),
        ),
        U::ReduceMinI16x8 => (
            &[8, 4, 2],
            SUBOP_I16X8_MIN_S,
            SUBOP_I16X8_EXTRACT_LANE_U,
            Some(0xFFFF),
        ),
        U::ReduceMaxI16x8 => (
            &[8, 4, 2],
            SUBOP_I16X8_MAX_S,
            SUBOP_I16X8_EXTRACT_LANE_U,
            Some(0xFFFF),
        ),
        U::ReduceMinU16x8 => (
            &[8, 4, 2],
            SUBOP_I16X8_MIN_U,
            SUBOP_I16X8_EXTRACT_LANE_U,
            Some(0xFFFF),
        ),
        U::ReduceMaxU16x8 => (
            &[8, 4, 2],
            SUBOP_I16X8_MAX_U,
            SUBOP_I16X8_EXTRACT_LANE_U,
            Some(0xFFFF),
        ),
        U::ReduceAddI32x4 => (&[8, 4], SUBOP_I32X4_ADD, SUBOP_I32X4_EXTRACT_LANE, None),
        U::ReduceMinI32x4 => (&[8, 4], SUBOP_I32X4_MIN_S, SUBOP_I32X4_EXTRACT_LANE, None),
        U::ReduceMaxI32x4 => (&[8, 4], SUBOP_I32X4_MAX_S, SUBOP_I32X4_EXTRACT_LANE, None),
        U::ReduceMinU32x4 => (&[8, 4], SUBOP_I32X4_MIN_U, SUBOP_I32X4_EXTRACT_LANE, None),
        U::ReduceMaxU32x4 => (&[8, 4], SUBOP_I32X4_MAX_U, SUBOP_I32X4_EXTRACT_LANE, None),
        U::ShiftRightArithmeticI16x8 { .. }
        | U::WidenU8x8ToI16x8
        | U::NarrowI16x8ToU8x8Saturating
        | U::LoadI16x4ZeroExtend
        | U::WidenU8x4ToI16x8
        | U::NarrowI16x8ToU8x4Saturating
        | U::AbsI16x8
        | U::ShiftRightArithmeticI32x4 { .. }
        | U::WidenI16x4ToI32x4
        | U::NarrowI32x4ToI16x4Saturating
        | U::Deinterleave3U8x16
        | U::Interleave3U8x16
        | U::Deinterleave4U8x16
        | U::Interleave4U8x16
        | U::Interleave4U8x8
        | U::WidenDupU8x4ToI16x8
        | U::RoundingShiftRightArithmeticI32x4 { .. }
        | U::WidenLowI16x8ToI32x4
        | U::WidenHighI16x8ToI32x4
        | U::MovemaskU8x16
        | U::MovemaskU32x4
        | U::MovemaskU64x2
        | U::ShiftLeftU32x4 { .. }
        | U::ShiftRightLogicalU32x4 { .. }
        | U::LoadLeU32x4
        | U::ShiftLeftI16x8 { .. }
        | U::ShiftRightLogicalI16x8 { .. }
        | U::ShiftLeftU64x2 { .. }
        | U::ShiftRightLogicalU64x2 { .. }
        | U::AbsI8x16
        | U::AbsI32x4
        | U::ShiftLeftBytesU8x16 { .. }
        | U::ShiftRightBytesU8x16 { .. }
        | U::ShuffleU32x4 { .. }
        | U::ShiftLeftI32x4 { .. }
        | U::ShiftRightLogicalI32x4 { .. }
        | U::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. }
        | U::ShiftRightArithmeticI16x16 { .. }
        | U::ShiftRightArithmeticI32x8 { .. }
        | U::WidenU8x16ToI16x16
        | U::WidenI16x8ToI32x8
        | U::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. }
        | U::LoadLeI16x8
        | U::StoreLeI16x8
        | U::LoadLeU16x8
        | U::StoreLeU16x8
        | U::LoadLeI32x4
        | U::StoreLeI32x4
        | U::StoreLeU32x4
        | U::CastU16x8ToI16x8
        | U::CastI16x8ToU16x8
        | U::CastU32x4ToI32x4
        | U::CastI32x4ToU32x4
        | U::WidenLowInLanesU8x32ToI16x16
        | U::WidenHighInLanesU8x32ToI16x16
        | U::LowHalfU8x32
        | U::HighHalfU8x32
        | U::LowHalfI16x16
        | U::HighHalfI16x16
        | U::LowHalfI32x8
        | U::HighHalfI32x8
        | U::WidenU8x8ToI32x8
        | U::ShiftRightLogicalI32x8 { .. }
        | U::BitcastI32x8ToU8x32
        | U::ShiftLeftI16x16 { .. }
        | U::ShiftRightLogicalI16x16 { .. }
        | U::BitcastI16x16ToU8x32
        | U::BitcastU8x32ToI16x16
        | U::MovemaskU8x32
        | U::AbsI8x32
        | U::BitcastI8x32ToU8x32
        | U::BitcastU8x32ToI8x32
        | U::LoadLeI32x8
        | U::CastU64x2ToU8x16
        | U::AesMixColumns
        | U::AesInverseMixColumns
        | U::CastU8x16ToU64x2 => unreachable!(),
    };
    for &shift in shifts {
        let shuf: [u8; 16] = std::array::from_fn(|lane_index| ((lane_index as u8) + shift) & 15);
        output_instructions.extend([
            Instruction::LocalGet(vector_local),
            Instruction::LocalGet(vector_local),
            Instruction::LocalGet(vector_local),
            i8x16_shuffle(shuf),
            simd_op(combine),
            Instruction::LocalSet(vector_local),
        ]);
    }
    output_instructions.push(Instruction::LocalGet(destination_pointer));
    output_instructions.push(Instruction::LocalGet(vector_local));
    output_instructions.push(simd_lane_op(extract, 0));
    if let Some(bit_mask) = mask {
        output_instructions.push(Instruction::I32Const(bit_mask));
        output_instructions.push(Instruction::I32And);
    }
    output_instructions.push(Instruction::I32Store(MemArg::new(2, 0)));
}

pub(super) fn emit_reduce_float_wasm(
    alloc: &mut impl SimdScratchAlloc,
    operation: PackedFloatUnaryOperation,
    source_pointer: u32,
    destination_pointer: u32,
    out: &mut Vec<Instruction>,
) {
    use PackedFloatUnaryOperation as F;
    let left_local = alloc.alloc_local(ValType::V128);
    let right_local = alloc.alloc_local(ValType::V128);
    let emit_minmax_pair =
        |a_loc: u32, b_loc: u32, mm: u32, eq: u32, out: &mut Vec<Instruction>| {
            out.extend([
                Instruction::LocalGet(a_loc),
                Instruction::LocalGet(b_loc),
                simd_op(mm),
                Instruction::LocalGet(a_loc),
                Instruction::LocalGet(b_loc),
                Instruction::LocalGet(b_loc),
                simd_op(eq),
                simd_op(SUBOP_V128_BITSELECT),
                Instruction::LocalGet(b_loc),
                Instruction::LocalGet(a_loc),
                Instruction::LocalGet(a_loc),
                simd_op(eq),
                simd_op(SUBOP_V128_BITSELECT),
            ]);
        };
    out.extend([
        Instruction::LocalGet(source_pointer),
        v128_load(0),
        Instruction::LocalSet(left_local),
    ]);
    match operation {
        F::HsumF32x4 => {
            out.extend([
                Instruction::LocalGet(left_local),
                Instruction::LocalGet(left_local),
                Instruction::LocalGet(left_local),
                i8x16_shuffle([4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11]),
                simd_op(SUBOP_F32X4_ADD),
                Instruction::LocalTee(left_local),
                Instruction::LocalGet(left_local),
                Instruction::LocalGet(left_local),
                i8x16_shuffle([8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7]),
                simd_op(SUBOP_F32X4_ADD),
                Instruction::LocalSet(left_local),
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_local),
                v128_store32_lane(0, 0),
            ]);
        }
        F::HminF32x4 | F::HmaxF32x4 => {
            let mm = if matches!(operation, F::HmaxF32x4) {
                SUBOP_F32X4_MAX
            } else {
                SUBOP_F32X4_MIN
            };
            out.extend([
                Instruction::LocalGet(left_local),
                Instruction::LocalGet(left_local),
                i8x16_shuffle([4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11]),
                Instruction::LocalSet(right_local),
            ]);
            emit_minmax_pair(left_local, right_local, mm, SUBOP_F32X4_EQ, out);
            out.extend([
                Instruction::LocalTee(left_local),
                Instruction::LocalGet(left_local),
                i8x16_shuffle([8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7]),
                Instruction::LocalSet(right_local),
            ]);
            emit_minmax_pair(left_local, right_local, mm, SUBOP_F32X4_EQ, out);
            out.extend([
                Instruction::LocalSet(left_local),
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_local),
                v128_store32_lane(0, 0),
            ]);
        }
        F::HsumF64x2 => {
            out.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_local),
                Instruction::LocalGet(left_local),
                Instruction::LocalGet(left_local),
                i8x16_shuffle([8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7]),
                simd_op(SUBOP_F64X2_ADD),
                v128_store64_lane(0, 0),
            ]);
        }
        F::HminF64x2 | F::HmaxF64x2 => {
            let mm = if matches!(operation, F::HmaxF64x2) {
                SUBOP_F64X2_MAX
            } else {
                SUBOP_F64X2_MIN
            };
            out.extend([
                Instruction::LocalGet(left_local),
                Instruction::LocalGet(left_local),
                i8x16_shuffle([8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7]),
                Instruction::LocalSet(right_local),
            ]);
            out.push(Instruction::LocalGet(destination_pointer));
            emit_minmax_pair(left_local, right_local, mm, SUBOP_F64X2_EQ, out);
            out.push(v128_store64_lane(0, 0));
        }
        F::SplatF32x8
        | F::HsumF32x8
        | F::SqrtF32x4
        | F::SqrtF64x2
        | F::ConvertI32x4ToF32x4
        | F::ConvertF16x4ToF32x4
        | F::ConvertF16x8ToF32x8
        | F::ConvertF32x4ToF16x4
        | F::ConvertF32x8ToF16x8
        | F::ConvertF32x4ToI32x4Saturating
        | F::NegF32x4
        | F::ShuffleF32x4 { .. }
        | F::AbsF32x4
        | F::AbsF64x2
        | F::NegF64x2
        | F::LoadLeF32x4
        | F::StoreLeF32x4
        | F::LoadLeF64x2
        | F::StoreLeF64x2
        | F::ConvertF32x8ToI32x8Saturating
        | F::ConvertI32x8ToF32x8
        | F::LowHalfF32x8
        | F::HighHalfF32x8
        | F::NegF32x8 => unreachable!(),
    }
}
