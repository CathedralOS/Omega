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

pub(super) fn emit_chunked_copy(
    source_pointer: u32,
    destination_pointer: u32,
    source_offset_base: u64,
    byte_count: u64,
    output_instructions: &mut Vec<Instruction>,
) {
    for byte_offset in (0..byte_count).step_by(16) {
        output_instructions.extend([
            Instruction::LocalGet(destination_pointer),
            Instruction::LocalGet(source_pointer),
            v128_load(source_offset_base + byte_offset),
            v128_store(byte_offset),
        ]);
    }
}

pub(super) fn emit_chunked_unary_op(
    source_pointer: u32,
    destination_pointer: u32,
    subop: u32,
    byte_count: u64,
    output_instructions: &mut Vec<Instruction>,
) {
    for byte_offset in (0..byte_count).step_by(16) {
        output_instructions.extend([
            Instruction::LocalGet(destination_pointer),
            Instruction::LocalGet(source_pointer),
            v128_load(byte_offset),
            simd_op(subop),
            v128_store(byte_offset),
        ]);
    }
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

pub(super) fn emit_chunked_shuffle(
    left_pointer: u32,
    right_pointer: u32,
    destination_pointer: u32,
    mask: [u8; 16],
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
            i8x16_shuffle(mask),
            v128_store(byte_offset),
        ]);
    }
}

// :WasmMinNum: Wasm `f32x4.{min,max}` and `f64x2.{min,max}` propagate NaN, whereas Omega
// requires IEEE-754 `minNum`/`maxNum` (returning the non-NaN lane with `-0.0 < +0.0`):
// `bitselect(bitselect(min_or_max(a, b), a, b == b), b, a == a)`.
pub(super) fn emit_float_minmax_num_pair(
    left_vector_local: u32,
    right_vector_local: u32,
    minmax_subop: u32,
    eq_subop: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    output_instructions.extend([
        Instruction::LocalGet(left_vector_local),
        Instruction::LocalGet(right_vector_local),
        simd_op(minmax_subop),
        Instruction::LocalGet(left_vector_local),
        Instruction::LocalGet(right_vector_local),
        Instruction::LocalGet(right_vector_local),
        simd_op(eq_subop),
        simd_op(SUBOP_V128_BITSELECT),
        Instruction::LocalGet(right_vector_local),
        Instruction::LocalGet(left_vector_local),
        Instruction::LocalGet(left_vector_local),
        simd_op(eq_subop),
        simd_op(SUBOP_V128_BITSELECT),
    ]);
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

#[derive(Clone, Copy)]
pub(super) struct IntReduceSpec {
    pub shifts: &'static [u8],
    pub combine_subop: u32,
    pub extract_subop: u32,
    pub result_mask: Option<i32>,
}

pub(super) fn emit_reduce_int_wasm(
    alloc: &mut impl SimdScratchAlloc,
    spec: IntReduceSpec,
    source_pointer: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    let vector_local = alloc.alloc_local(ValType::V128);
    output_instructions.extend([
        Instruction::LocalGet(source_pointer),
        v128_load(0),
        Instruction::LocalSet(vector_local),
    ]);
    for &shift in spec.shifts {
        let shuffle_mask: [u8; 16] =
            std::array::from_fn(|lane_index| ((lane_index as u8) + shift) & 15);
        output_instructions.extend([
            Instruction::LocalGet(vector_local),
            Instruction::LocalGet(vector_local),
            Instruction::LocalGet(vector_local),
            i8x16_shuffle(shuffle_mask),
            simd_op(spec.combine_subop),
            Instruction::LocalSet(vector_local),
        ]);
    }
    output_instructions.push(Instruction::LocalGet(destination_pointer));
    output_instructions.push(Instruction::LocalGet(vector_local));
    output_instructions.push(simd_lane_op(spec.extract_subop, 0));
    if let Some(bit_mask) = spec.result_mask {
        output_instructions.push(Instruction::I32Const(bit_mask));
        output_instructions.push(Instruction::I32And);
    }
    output_instructions.push(Instruction::I32Store(MemArg::new(2, 0)));
}

#[derive(Clone, Copy)]
pub(super) enum FloatReduceKind {
    SumF32x4,
    MinF32x4,
    MaxF32x4,
    SumF64x2,
    MinF64x2,
    MaxF64x2,
}

pub(super) fn emit_reduce_float_wasm(
    alloc: &mut impl SimdScratchAlloc,
    kind: FloatReduceKind,
    source_pointer: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    const SWAP_ADJACENT_F32X4: [u8; 16] = [4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11];
    const SWAP_HALVES_128: [u8; 16] = [8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7];

    let left_vector_local = alloc.alloc_local(ValType::V128);
    let right_vector_local = alloc.alloc_local(ValType::V128);
    output_instructions.extend([
        Instruction::LocalGet(source_pointer),
        v128_load(0),
        Instruction::LocalSet(left_vector_local),
    ]);
    match kind {
        FloatReduceKind::SumF32x4 => {
            output_instructions.extend([
                Instruction::LocalGet(left_vector_local),
                Instruction::LocalGet(left_vector_local),
                Instruction::LocalGet(left_vector_local),
                i8x16_shuffle(SWAP_ADJACENT_F32X4),
                simd_op(SUBOP_F32X4_ADD),
                Instruction::LocalTee(left_vector_local),
                Instruction::LocalGet(left_vector_local),
                Instruction::LocalGet(left_vector_local),
                i8x16_shuffle(SWAP_HALVES_128),
                simd_op(SUBOP_F32X4_ADD),
                Instruction::LocalSet(left_vector_local),
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_vector_local),
                v128_store32_lane(0, 0),
            ]);
        }
        FloatReduceKind::MinF32x4 | FloatReduceKind::MaxF32x4 => {
            let minmax_subop = if matches!(kind, FloatReduceKind::MaxF32x4) {
                SUBOP_F32X4_MAX
            } else {
                SUBOP_F32X4_MIN
            };
            output_instructions.extend([
                Instruction::LocalGet(left_vector_local),
                Instruction::LocalGet(left_vector_local),
                i8x16_shuffle(SWAP_ADJACENT_F32X4),
                Instruction::LocalSet(right_vector_local),
            ]);
            emit_float_minmax_num_pair(
                left_vector_local,
                right_vector_local,
                minmax_subop,
                SUBOP_F32X4_EQ,
                output_instructions,
            );
            output_instructions.extend([
                Instruction::LocalTee(left_vector_local),
                Instruction::LocalGet(left_vector_local),
                i8x16_shuffle(SWAP_HALVES_128),
                Instruction::LocalSet(right_vector_local),
            ]);
            emit_float_minmax_num_pair(
                left_vector_local,
                right_vector_local,
                minmax_subop,
                SUBOP_F32X4_EQ,
                output_instructions,
            );
            output_instructions.extend([
                Instruction::LocalSet(left_vector_local),
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_vector_local),
                v128_store32_lane(0, 0),
            ]);
        }
        FloatReduceKind::SumF64x2 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_vector_local),
                Instruction::LocalGet(left_vector_local),
                Instruction::LocalGet(left_vector_local),
                i8x16_shuffle(SWAP_HALVES_128),
                simd_op(SUBOP_F64X2_ADD),
                v128_store64_lane(0, 0),
            ]);
        }
        FloatReduceKind::MinF64x2 | FloatReduceKind::MaxF64x2 => {
            let minmax_subop = if matches!(kind, FloatReduceKind::MaxF64x2) {
                SUBOP_F64X2_MAX
            } else {
                SUBOP_F64X2_MIN
            };
            output_instructions.extend([
                Instruction::LocalGet(left_vector_local),
                Instruction::LocalGet(left_vector_local),
                i8x16_shuffle(SWAP_HALVES_128),
                Instruction::LocalSet(right_vector_local),
            ]);
            output_instructions.push(Instruction::LocalGet(destination_pointer));
            emit_float_minmax_num_pair(
                left_vector_local,
                right_vector_local,
                minmax_subop,
                SUBOP_F64X2_EQ,
                output_instructions,
            );
            output_instructions.push(v128_store64_lane(0, 0));
        }
    }
}
