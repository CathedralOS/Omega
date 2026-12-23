// Support module in `wasm` defining `0xFD` Fixed-Width SIMD subopcodes,
// instruction constructors, and lowering for `PackedInteger*` and `PackedFloat*` ops.

use crate::wasm::codec::module::{BlockType, Instruction, MemArg, PrefixedImm, ValType};
use semantic_vocabulary::{
    PackedFloatBinaryOperation, PackedFloatTernaryOperation, PackedFloatUnaryOperation,
    PackedIntegerBinaryOperation, PackedIntegerTernaryOperation, PackedIntegerUnaryOperation,
};

// `0xFD` SIMD subopcodes (WebAssembly Fixed-Width SIMD spec).
pub const SUBOP_V128_LOAD: u32 = 0x00;
pub const SUBOP_V128_LOAD8X8_S: u32 = 0x01;
pub const SUBOP_V128_LOAD8X8_U: u32 = 0x02;
pub const SUBOP_V128_LOAD16X4_S: u32 = 0x03;
pub const SUBOP_V128_LOAD16X4_U: u32 = 0x04;
pub const SUBOP_V128_LOAD32X2_S: u32 = 0x05;
pub const SUBOP_V128_LOAD32X2_U: u32 = 0x06;
pub const SUBOP_V128_LOAD8_SPLAT: u32 = 0x07;
pub const SUBOP_V128_LOAD16_SPLAT: u32 = 0x08;
pub const SUBOP_V128_LOAD32_SPLAT: u32 = 0x09;
pub const SUBOP_V128_LOAD64_SPLAT: u32 = 0x0A;
pub const SUBOP_V128_STORE: u32 = 0x0B;
pub const SUBOP_V128_CONST: u32 = 0x0C;
pub const SUBOP_I8X16_SHUFFLE: u32 = 0x0D;
pub const SUBOP_I8X16_SWIZZLE: u32 = 0x0E;

pub const SUBOP_I8X16_SPLAT: u32 = 0x0F;
pub const SUBOP_I16X8_SPLAT: u32 = 0x10;
pub const SUBOP_I32X4_SPLAT: u32 = 0x11;
pub const SUBOP_I64X2_SPLAT: u32 = 0x12;
pub const SUBOP_F32X4_SPLAT: u32 = 0x13;
pub const SUBOP_F64X2_SPLAT: u32 = 0x14;

pub const SUBOP_I8X16_EXTRACT_LANE_S: u32 = 0x15;
pub const SUBOP_I8X16_EXTRACT_LANE_U: u32 = 0x16;
pub const SUBOP_I8X16_REPLACE_LANE: u32 = 0x17;
pub const SUBOP_I16X8_EXTRACT_LANE_S: u32 = 0x18;
pub const SUBOP_I16X8_EXTRACT_LANE_U: u32 = 0x19;
pub const SUBOP_I16X8_REPLACE_LANE: u32 = 0x1A;
pub const SUBOP_I32X4_EXTRACT_LANE: u32 = 0x1B;
pub const SUBOP_I32X4_REPLACE_LANE: u32 = 0x1C;
pub const SUBOP_I64X2_EXTRACT_LANE: u32 = 0x1D;
pub const SUBOP_I64X2_REPLACE_LANE: u32 = 0x1E;
pub const SUBOP_F32X4_EXTRACT_LANE: u32 = 0x1F;
pub const SUBOP_F32X4_REPLACE_LANE: u32 = 0x20;
pub const SUBOP_F64X2_EXTRACT_LANE: u32 = 0x21;
pub const SUBOP_F64X2_REPLACE_LANE: u32 = 0x22;

pub const SUBOP_I8X16_EQ: u32 = 0x23;
pub const SUBOP_I8X16_GT_S: u32 = 0x27;
pub const SUBOP_I16X8_EQ: u32 = 0x2D;
pub const SUBOP_I16X8_GT_S: u32 = 0x31;
pub const SUBOP_I16X8_GT_U: u32 = 0x32;
pub const SUBOP_I16X8_GE_U: u32 = 0x36;
pub const SUBOP_I32X4_EQ: u32 = 0x37;
pub const SUBOP_I32X4_GT_S: u32 = 0x3B;
pub const SUBOP_F32X4_EQ: u32 = 0x41;
pub const SUBOP_F32X4_LT: u32 = 0x43;
pub const SUBOP_F32X4_LE: u32 = 0x45;
pub const SUBOP_F64X2_EQ: u32 = 0x47;
pub const SUBOP_F64X2_LT: u32 = 0x49;
pub const SUBOP_F64X2_LE: u32 = 0x4B;

pub const SUBOP_V128_NOT: u32 = 0x4D;
pub const SUBOP_V128_AND: u32 = 0x4E;
pub const SUBOP_V128_ANDNOT: u32 = 0x4F;
pub const SUBOP_V128_OR: u32 = 0x50;
pub const SUBOP_V128_XOR: u32 = 0x51;
pub const SUBOP_V128_BITSELECT: u32 = 0x52;
pub const SUBOP_V128_ANY_TRUE: u32 = 0x53;

pub const SUBOP_V128_LOAD8_LANE: u32 = 0x54;
pub const SUBOP_V128_LOAD16_LANE: u32 = 0x55;
pub const SUBOP_V128_LOAD32_LANE: u32 = 0x56;
pub const SUBOP_V128_LOAD64_LANE: u32 = 0x57;
pub const SUBOP_V128_STORE8_LANE: u32 = 0x58;
pub const SUBOP_V128_STORE16_LANE: u32 = 0x59;
pub const SUBOP_V128_STORE32_LANE: u32 = 0x5A;
pub const SUBOP_V128_STORE64_LANE: u32 = 0x5B;
pub const SUBOP_V128_LOAD32_ZERO: u32 = 0x5C;
pub const SUBOP_V128_LOAD64_ZERO: u32 = 0x5D;

pub const SUBOP_I8X16_ABS: u32 = 0x60;
pub const SUBOP_I8X16_BITMASK: u32 = 0x64;
pub const SUBOP_I8X16_NARROW_I16X8_U: u32 = 0x66;
pub const SUBOP_I8X16_ADD: u32 = 0x6E;
pub const SUBOP_I8X16_ADD_SAT_S: u32 = 0x6F;
pub const SUBOP_I8X16_ADD_SAT_U: u32 = 0x70;
pub const SUBOP_I8X16_SUB: u32 = 0x71;
pub const SUBOP_I8X16_SUB_SAT_S: u32 = 0x72;
pub const SUBOP_I8X16_SUB_SAT_U: u32 = 0x73;
pub const SUBOP_I8X16_MIN_S: u32 = 0x76;
pub const SUBOP_I8X16_MIN_U: u32 = 0x77;
pub const SUBOP_I8X16_MAX_S: u32 = 0x78;
pub const SUBOP_I8X16_MAX_U: u32 = 0x79;
pub const SUBOP_I8X16_AVGR_U: u32 = 0x7B;
pub const SUBOP_I16X8_EXTADD_PAIRWISE_I8X16_S: u32 = 0x7C;
pub const SUBOP_I16X8_EXTADD_PAIRWISE_I8X16_U: u32 = 0x7D;
pub const SUBOP_I32X4_EXTADD_PAIRWISE_I16X8_S: u32 = 0x7E;
pub const SUBOP_I32X4_EXTADD_PAIRWISE_I16X8_U: u32 = 0x7F;

pub const SUBOP_I16X8_ABS: u32 = 0x80;
pub const SUBOP_I16X8_Q15MULR_SAT_S: u32 = 0x82;
pub const SUBOP_I16X8_NARROW_I32X4_S: u32 = 0x85;
pub const SUBOP_I16X8_EXTEND_LOW_I8X16_S: u32 = 0x87;
pub const SUBOP_I16X8_EXTEND_HIGH_I8X16_S: u32 = 0x88;
pub const SUBOP_I16X8_EXTEND_LOW_I8X16_U: u32 = 0x89;
pub const SUBOP_I16X8_EXTEND_HIGH_I8X16_U: u32 = 0x8A;
pub const SUBOP_I16X8_SHL: u32 = 0x8B;
pub const SUBOP_I16X8_SHR_S: u32 = 0x8C;
pub const SUBOP_I16X8_SHR_U: u32 = 0x8D;
pub const SUBOP_I16X8_ADD: u32 = 0x8E;
pub const SUBOP_I16X8_ADD_SAT_S: u32 = 0x8F;
pub const SUBOP_I16X8_ADD_SAT_U: u32 = 0x90;
pub const SUBOP_I16X8_SUB: u32 = 0x91;
pub const SUBOP_I16X8_SUB_SAT_S: u32 = 0x92;
pub const SUBOP_I16X8_SUB_SAT_U: u32 = 0x93;
pub const SUBOP_I16X8_MUL: u32 = 0x95;
pub const SUBOP_I16X8_MIN_S: u32 = 0x96;
pub const SUBOP_I16X8_MIN_U: u32 = 0x97;
pub const SUBOP_I16X8_MAX_S: u32 = 0x98;
pub const SUBOP_I16X8_MAX_U: u32 = 0x99;
pub const SUBOP_I16X8_AVGR_U: u32 = 0x9B;
// WebAssembly SIMD 1.0: i32x4.extmul_{low,high}_i16x8_{s,u} are 0xBC..0xBF
// (0x9C..0x9F are i16x8.extmul_*_i8x16_*).
pub const SUBOP_I32X4_EXTMUL_LOW_I16X8_S: u32 = 0xBC;
pub const SUBOP_I32X4_EXTMUL_HIGH_I16X8_S: u32 = 0xBD;
pub const SUBOP_I32X4_EXTMUL_LOW_I16X8_U: u32 = 0xBE;
pub const SUBOP_I32X4_EXTMUL_HIGH_I16X8_U: u32 = 0xBF;

pub const SUBOP_I32X4_ABS: u32 = 0xA0;
pub const SUBOP_I32X4_BITMASK: u32 = 0xA4;
pub const SUBOP_I32X4_EXTEND_LOW_I16X8_S: u32 = 0xA7;
pub const SUBOP_I32X4_EXTEND_HIGH_I16X8_S: u32 = 0xA8;
pub const SUBOP_I32X4_EXTEND_LOW_I16X8_U: u32 = 0xA9;
pub const SUBOP_I32X4_EXTEND_HIGH_I16X8_U: u32 = 0xAA;
pub const SUBOP_I32X4_SHL: u32 = 0xAB;
pub const SUBOP_I32X4_SHR_S: u32 = 0xAC;
pub const SUBOP_I32X4_SHR_U: u32 = 0xAD;
pub const SUBOP_I32X4_ADD: u32 = 0xAE;
pub const SUBOP_I32X4_SUB: u32 = 0xB1;
pub const SUBOP_I32X4_MUL: u32 = 0xB5;
pub const SUBOP_I32X4_MIN_S: u32 = 0xB6;
pub const SUBOP_I32X4_MIN_U: u32 = 0xB7;
pub const SUBOP_I32X4_MAX_S: u32 = 0xB8;
pub const SUBOP_I32X4_MAX_U: u32 = 0xB9;
pub const SUBOP_I32X4_DOT_I16X8_S: u32 = 0xBA;

pub const SUBOP_I64X2_BITMASK: u32 = 0xC4;
pub const SUBOP_I64X2_SHL: u32 = 0xCB;
pub const SUBOP_I64X2_SHR_U: u32 = 0xCD;
pub const SUBOP_I64X2_ADD: u32 = 0xCE;
pub const SUBOP_I64X2_SUB: u32 = 0xD1;
pub const SUBOP_I64X2_EQ: u32 = 0xD6;
pub const SUBOP_I64X2_GT_S: u32 = 0xDA;

pub const SUBOP_F32X4_ABS: u32 = 0xE0;
pub const SUBOP_F32X4_NEG: u32 = 0xE1;
pub const SUBOP_F32X4_SQRT: u32 = 0xE3;
pub const SUBOP_F32X4_ADD: u32 = 0xE4;
pub const SUBOP_F32X4_SUB: u32 = 0xE5;
pub const SUBOP_F32X4_MUL: u32 = 0xE6;
pub const SUBOP_F32X4_DIV: u32 = 0xE7;
pub const SUBOP_F32X4_MIN: u32 = 0xE8;
pub const SUBOP_F32X4_MAX: u32 = 0xE9;
pub const SUBOP_F64X2_ABS: u32 = 0xEC;
pub const SUBOP_F64X2_NEG: u32 = 0xED;
pub const SUBOP_F64X2_SQRT: u32 = 0xEF;
pub const SUBOP_F64X2_ADD: u32 = 0xF0;
pub const SUBOP_F64X2_SUB: u32 = 0xF1;
pub const SUBOP_F64X2_MUL: u32 = 0xF2;
pub const SUBOP_F64X2_DIV: u32 = 0xF3;
pub const SUBOP_F64X2_MIN: u32 = 0xF4;
pub const SUBOP_F64X2_MAX: u32 = 0xF5;
pub const SUBOP_I32X4_TRUNC_SAT_F32X4_S: u32 = 0xF8;
pub const SUBOP_F32X4_CONVERT_I32X4_S: u32 = 0xFA;

/// Encodes a `0xFD` Wasm SIMD instruction through `Instruction::Prefixed`.
pub const fn simd_instruction(
    subopcode: u32,
    memarg: Option<MemArg>,
    lane_or_imm: PrefixedImm,
) -> Instruction {
    Instruction::Prefixed {
        prefix: 0xFD,
        subopcode,
        memarg,
        lane_or_imm,
    }
}

pub const fn simd_op(subopcode: u32) -> Instruction {
    simd_instruction(subopcode, None, PrefixedImm::NONE)
}

pub const fn simd_lane_op(subopcode: u32, lane: u8) -> Instruction {
    simd_instruction(subopcode, None, PrefixedImm::byte(lane))
}

pub fn v128_load(offset: u64) -> Instruction {
    simd_instruction(
        SUBOP_V128_LOAD,
        Some(MemArg::new(1, offset)),
        PrefixedImm::NONE,
    )
}

pub fn v128_load8x8_s(offset: u64) -> Instruction {
    simd_instruction(
        SUBOP_V128_LOAD8X8_S,
        Some(MemArg::new(1, offset)),
        PrefixedImm::NONE,
    )
}

pub fn v128_load8x8_u(offset: u64) -> Instruction {
    simd_instruction(
        SUBOP_V128_LOAD8X8_U,
        Some(MemArg::new(1, offset)),
        PrefixedImm::NONE,
    )
}

pub fn v128_load16x4_s(offset: u64) -> Instruction {
    simd_instruction(
        SUBOP_V128_LOAD16X4_S,
        Some(MemArg::new(1, offset)),
        PrefixedImm::NONE,
    )
}

pub fn v128_load16x4_u(offset: u64) -> Instruction {
    simd_instruction(
        SUBOP_V128_LOAD16X4_U,
        Some(MemArg::new(1, offset)),
        PrefixedImm::NONE,
    )
}

pub fn v128_load32_zero(offset: u64) -> Instruction {
    simd_instruction(
        SUBOP_V128_LOAD32_ZERO,
        Some(MemArg::new(1, offset)),
        PrefixedImm::NONE,
    )
}

pub fn v128_load64_zero(offset: u64) -> Instruction {
    simd_instruction(
        SUBOP_V128_LOAD64_ZERO,
        Some(MemArg::new(1, offset)),
        PrefixedImm::NONE,
    )
}

pub fn v128_load32_splat(offset: u64) -> Instruction {
    simd_instruction(
        SUBOP_V128_LOAD32_SPLAT,
        Some(MemArg::new(1, offset)),
        PrefixedImm::NONE,
    )
}

pub fn v128_store(offset: u64) -> Instruction {
    simd_instruction(
        SUBOP_V128_STORE,
        Some(MemArg::new(1, offset)),
        PrefixedImm::NONE,
    )
}

pub fn v128_store32_lane(offset: u64, lane: u8) -> Instruction {
    simd_instruction(
        SUBOP_V128_STORE32_LANE,
        Some(MemArg::new(1, offset)),
        PrefixedImm::byte(lane),
    )
}

pub fn v128_store64_lane(offset: u64, lane: u8) -> Instruction {
    simd_instruction(
        SUBOP_V128_STORE64_LANE,
        Some(MemArg::new(1, offset)),
        PrefixedImm::byte(lane),
    )
}

pub const fn v128_const(bytes: [u8; 16]) -> Instruction {
    simd_instruction(SUBOP_V128_CONST, None, PrefixedImm::bytes16(bytes))
}

pub const fn i8x16_shuffle(lanes: [u8; 16]) -> Instruction {
    simd_instruction(SUBOP_I8X16_SHUFFLE, None, PrefixedImm::bytes16(lanes))
}

pub trait SimdScratchAlloc {
    fn alloc_local(&mut self, ty: ValType) -> u32;
    fn is_memory64(&self) -> bool;
}

/// Emits Wasm `0xFD` instructions for `PackedIntegerUnaryOperation`.
/// `src_ptr` and `dst_ptr` must be locals of target address type (`i32` / `i64`).
pub fn emit_packed_integer_unary(
    alloc: &mut impl SimdScratchAlloc,
    op: PackedIntegerUnaryOperation,
    src_ptr: u32,
    dst_ptr: u32,
    out: &mut Vec<Instruction>,
) {
    match op {
        PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { count } => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                Instruction::I32Const(i32::from(count)),
                simd_op(SUBOP_I16X8_SHR_S),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::WidenU8x8ToI16x8 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load64_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating => {
            let v = alloc.alloc_local(ValType::V128);
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                Instruction::LocalTee(v),
                Instruction::LocalGet(v),
                simd_op(SUBOP_I8X16_NARROW_I16X8_U),
                v128_store64_lane(0, 0),
            ]);
        }
        PackedIntegerUnaryOperation::WidenU8x4ToI16x8 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load32_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating => {
            let v = alloc.alloc_local(ValType::V128);
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                Instruction::LocalTee(v),
                Instruction::LocalGet(v),
                simd_op(SUBOP_I8X16_NARROW_I16X8_U),
                v128_store32_lane(0, 0),
            ]);
        }
        PackedIntegerUnaryOperation::LoadI16x4ZeroExtend => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load64_zero(0),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::AbsI16x8 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_I16X8_ABS),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { count } => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                Instruction::I32Const(i32::from(count)),
                simd_op(SUBOP_I32X4_SHR_S),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::WidenI16x4ToI32x4
        | PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 => {
            let load_op = if matches!(op, PackedIntegerUnaryOperation::WidenI16x4ToI32x4) {
                v128_load64_zero(0)
            } else {
                v128_load(0)
            };
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                load_op,
                simd_op(SUBOP_I32X4_EXTEND_LOW_I16X8_S),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_I32X4_EXTEND_HIGH_I16X8_S),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating => {
            let v = alloc.alloc_local(ValType::V128);
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                Instruction::LocalTee(v),
                Instruction::LocalGet(v),
                simd_op(SUBOP_I16X8_NARROW_I32X4_S),
                v128_store64_lane(0, 0),
            ]);
        }
        PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 => {
            let v = alloc.alloc_local(ValType::V128);
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load32_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                Instruction::LocalTee(v),
                Instruction::LocalGet(v),
                i8x16_shuffle([0, 1, 0, 1, 2, 3, 2, 3, 4, 5, 4, 5, 6, 7, 6, 7]),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { count } => {
            if count == 0 {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(src_ptr),
                    v128_load(0),
                    v128_store(0),
                ]);
            } else {
                let v = alloc.alloc_local(ValType::V128);
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(src_ptr),
                    v128_load(0),
                    Instruction::LocalTee(v),
                    Instruction::I32Const(i32::from(count)),
                    simd_op(SUBOP_I32X4_SHR_S),
                    Instruction::LocalGet(v),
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
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_I8X16_BITMASK),
                Instruction::I32Store(MemArg::new(1, 0)),
            ]);
        }
        PackedIntegerUnaryOperation::MovemaskU8x32 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_I8X16_BITMASK),
                Instruction::LocalGet(src_ptr),
                v128_load(16),
                simd_op(SUBOP_I8X16_BITMASK),
                Instruction::I32Const(16),
                Instruction::I32Shl,
                Instruction::I32Or,
                Instruction::I32Store(MemArg::new(1, 0)),
            ]);
        }
        PackedIntegerUnaryOperation::MovemaskU32x4 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_I32X4_BITMASK),
                Instruction::I32Store(MemArg::new(1, 0)),
            ]);
        }
        PackedIntegerUnaryOperation::MovemaskU64x2 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_I64X2_BITMASK),
                Instruction::I32Store(MemArg::new(1, 0)),
            ]);
        }
        PackedIntegerUnaryOperation::ShiftLeftU32x4 { count }
        | PackedIntegerUnaryOperation::ShiftLeftI32x4 { count } => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                Instruction::I32Const(i32::from(count)),
                simd_op(SUBOP_I32X4_SHL),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { count }
        | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { count } => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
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
                out.extend([
                    Instruction::LocalGet(src_ptr),
                    v128_load(0),
                    Instruction::I32Const(255),
                    simd_op(SUBOP_I16X8_SPLAT),
                    simd_op(SUBOP_I16X8_MIN_U),
                    Instruction::LocalSet(shifted),
                ]);
            } else {
                out.extend([
                    Instruction::LocalGet(src_ptr),
                    v128_load(0),
                    Instruction::I32Const(1i32 << (count - 1)),
                    simd_op(SUBOP_I16X8_SPLAT),
                    simd_op(SUBOP_I16X8_ADD_SAT_U),
                    Instruction::I32Const(i32::from(count)),
                    simd_op(SUBOP_I16X8_SHR_U),
                    Instruction::LocalSet(shifted),
                ]);
            }
            out.extend([
                Instruction::LocalGet(dst_ptr),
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
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating {
            count,
        } => {
            let shifted = alloc.alloc_local(ValType::V128);
            if count == 0 {
                out.extend([
                    Instruction::LocalGet(src_ptr),
                    v128_load(0),
                    Instruction::LocalSet(shifted),
                ]);
            } else {
                out.extend([
                    Instruction::LocalGet(src_ptr),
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
            out.extend([
                Instruction::LocalGet(dst_ptr),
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
            emit_reduce_int_wasm(alloc, op, src_ptr, dst_ptr, out);
        }
        PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { count } => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(src_ptr),
                    v128_load(off),
                    Instruction::I32Const(i32::from(count)),
                    simd_op(SUBOP_I16X8_SHR_S),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { count } => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(src_ptr),
                    v128_load(off),
                    Instruction::I32Const(i32::from(count)),
                    simd_op(SUBOP_I32X4_SHR_S),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { count } => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(src_ptr),
                    v128_load(off),
                    Instruction::I32Const(i32::from(count)),
                    simd_op(SUBOP_I32X4_SHR_U),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerUnaryOperation::LoadLeI32x8
        | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32
        | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32
        | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32
        | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32
        | PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(src_ptr),
                    v128_load(off),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerUnaryOperation::ShiftLeftI16x16 { count } => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(src_ptr),
                    v128_load(off),
                    Instruction::I32Const(i32::from(count)),
                    simd_op(SUBOP_I16X8_SHL),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { count } => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(src_ptr),
                    v128_load(off),
                    Instruction::I32Const(i32::from(count)),
                    simd_op(SUBOP_I16X8_SHR_U),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(src_ptr),
                    v128_load(off),
                    simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 => {
            for off in [0u64, 16u64] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(src_ptr),
                    v128_load(off),
                    simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_U),
                    v128_store(off),
                ]);
            }
        }
        PackedIntegerUnaryOperation::LowHalfU8x32
        | PackedIntegerUnaryOperation::LowHalfI16x16
        | PackedIntegerUnaryOperation::LowHalfI32x8 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::HighHalfU8x32
        | PackedIntegerUnaryOperation::HighHalfI16x16
        | PackedIntegerUnaryOperation::HighHalfI32x8 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(16),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::WidenU8x16ToI16x16 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                v128_store(0),
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_U),
                v128_store(16),
            ]);
        }
        PackedIntegerUnaryOperation::WidenI16x8ToI32x8 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_I32X4_EXTEND_LOW_I16X8_S),
                v128_store(0),
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_I32X4_EXTEND_HIGH_I16X8_S),
                v128_store(16),
            ]);
        }
        PackedIntegerUnaryOperation::WidenU8x8ToI32x8 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load64_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                simd_op(SUBOP_I32X4_EXTEND_LOW_I16X8_U),
                v128_store(0),
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load64_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                simd_op(SUBOP_I32X4_EXTEND_HIGH_I16X8_U),
                v128_store(16),
            ]);
        }
        PackedIntegerUnaryOperation::Deinterleave3U8x16 => {
            emit_deinterleave3_u8x16(alloc, src_ptr, dst_ptr, out);
        }
        PackedIntegerUnaryOperation::Interleave3U8x16 => {
            emit_interleave3_u8x16(alloc, src_ptr, dst_ptr, out);
        }
        PackedIntegerUnaryOperation::Deinterleave4U8x16 => {
            emit_deinterleave4_u8x16(alloc, src_ptr, dst_ptr, out);
        }
        PackedIntegerUnaryOperation::Interleave4U8x16 => {
            emit_interleave4_u8x16(alloc, src_ptr, dst_ptr, out);
        }
        PackedIntegerUnaryOperation::Interleave4U8x8 => {
            emit_interleave4_u8x8(alloc, src_ptr, dst_ptr, out);
        }
        PackedIntegerUnaryOperation::ShiftLeftI16x8 { count } => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                Instruction::I32Const(i32::from(count)),
                simd_op(SUBOP_I16X8_SHL),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { count } => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                Instruction::I32Const(i32::from(count)),
                simd_op(SUBOP_I16X8_SHR_U),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::ShiftLeftU64x2 { count } => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                Instruction::I32Const(i32::from(count)),
                simd_op(SUBOP_I64X2_SHL),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { count } => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                Instruction::I32Const(i32::from(count)),
                simd_op(SUBOP_I64X2_SHR_U),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::AbsI8x32 => {
            for offset in [0, 16] {
                out.extend([
                    Instruction::LocalGet(dst_ptr),
                    Instruction::LocalGet(src_ptr),
                    v128_load(offset),
                    simd_op(SUBOP_I8X16_ABS),
                    v128_store(offset),
                ]);
            }
        }
        PackedIntegerUnaryOperation::AbsI8x16 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_I8X16_ABS),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::AbsI32x4 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                simd_op(SUBOP_I32X4_ABS),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { count } => {
            let shift = usize::from(count.min(16));
            let mask: [u8; 16] =
                std::array::from_fn(|i| if i >= shift { (i - shift) as u8 } else { 16 });
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                v128_const([0; 16]),
                i8x16_shuffle(mask),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { count } => {
            let shift = usize::from(count.min(16));
            let mask: [u8; 16] = std::array::from_fn(|i| {
                if i + shift < 16 {
                    (i + shift) as u8
                } else {
                    16
                }
            });
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(src_ptr),
                v128_load(0),
                v128_const([0; 16]),
                i8x16_shuffle(mask),
                v128_store(0),
            ]);
        }
        PackedIntegerUnaryOperation::ShuffleU32x4 { control } => {
            emit_shuffle_4x32(alloc, control, src_ptr, dst_ptr, out);
        }
    }
}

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

fn emit_shuffle_4x32(
    alloc: &mut impl SimdScratchAlloc,
    control: u8,
    src_ptr: u32,
    dst_ptr: u32,
    out: &mut Vec<Instruction>,
) {
    let v = alloc.alloc_local(ValType::V128);
    let mask: [u8; 16] = std::array::from_fn(|i| {
        let lane = (control >> (2 * (i / 4))) & 0x03;
        lane * 4 + (i % 4) as u8
    });
    out.extend([
        Instruction::LocalGet(src_ptr),
        v128_load(0),
        Instruction::LocalSet(v),
        Instruction::LocalGet(dst_ptr),
        Instruction::LocalGet(v),
        Instruction::LocalGet(v),
        i8x16_shuffle(mask),
        v128_store(0),
    ]);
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

fn emit_simple_binop(
    left_ptr: u32,
    right_ptr: u32,
    dst_ptr: u32,
    subop: u32,
    out: &mut Vec<Instruction>,
) {
    out.extend([
        Instruction::LocalGet(dst_ptr),
        Instruction::LocalGet(left_ptr),
        v128_load(0),
        Instruction::LocalGet(right_ptr),
        v128_load(0),
        simd_op(subop),
        v128_store(0),
    ]);
}

fn emit_256_binop(
    left_ptr: u32,
    right_ptr: u32,
    dst_ptr: u32,
    subop: u32,
    out: &mut Vec<Instruction>,
) {
    emit_chunked_binop(left_ptr, right_ptr, dst_ptr, subop, 32, out);
}

fn emit_chunked_binop(
    left_ptr: u32,
    right_ptr: u32,
    dst_ptr: u32,
    subop: u32,
    byte_count: u64,
    out: &mut Vec<Instruction>,
) {
    for off in (0..byte_count).step_by(16) {
        out.extend([
            Instruction::LocalGet(dst_ptr),
            Instruction::LocalGet(left_ptr),
            v128_load(off),
            Instruction::LocalGet(right_ptr),
            v128_load(off),
            simd_op(subop),
            v128_store(off),
        ]);
    }
}

fn emit_deinterleave3_u8x16(
    alloc: &mut impl SimdScratchAlloc,
    src_ptr: u32,
    dst_ptr: u32,
    out: &mut Vec<Instruction>,
) {
    let c0 = alloc.alloc_local(ValType::V128);
    let c1 = alloc.alloc_local(ValType::V128);
    let c2 = alloc.alloc_local(ValType::V128);
    out.extend([
        Instruction::LocalGet(src_ptr),
        v128_load(0),
        Instruction::LocalSet(c0),
        Instruction::LocalGet(src_ptr),
        v128_load(16),
        Instruction::LocalSet(c1),
        Instruction::LocalGet(src_ptr),
        v128_load(32),
        Instruction::LocalSet(c2),
        // Channel 0 -> dst + 0
        Instruction::LocalGet(dst_ptr),
        Instruction::LocalGet(c0),
        Instruction::LocalGet(c1),
        i8x16_shuffle([0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 0, 0, 0, 0, 0]),
        Instruction::LocalGet(c2),
        i8x16_shuffle([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 20, 23, 26, 29]),
        v128_store(0),
        // Channel 1 -> dst + 16
        Instruction::LocalGet(dst_ptr),
        Instruction::LocalGet(c0),
        Instruction::LocalGet(c1),
        i8x16_shuffle([1, 4, 7, 10, 13, 16, 19, 22, 25, 28, 31, 0, 0, 0, 0, 0]),
        Instruction::LocalGet(c2),
        i8x16_shuffle([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 21, 24, 27, 30]),
        v128_store(16),
        // Channel 2 -> dst + 32
        Instruction::LocalGet(dst_ptr),
        Instruction::LocalGet(c0),
        Instruction::LocalGet(c1),
        i8x16_shuffle([2, 5, 8, 11, 14, 17, 20, 23, 26, 29, 0, 0, 0, 0, 0, 0]),
        Instruction::LocalGet(c2),
        i8x16_shuffle([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 19, 22, 25, 28, 31]),
        v128_store(32),
    ]);
}

fn emit_interleave3_u8x16(
    alloc: &mut impl SimdScratchAlloc,
    src_ptr: u32,
    dst_ptr: u32,
    out: &mut Vec<Instruction>,
) {
    let r = alloc.alloc_local(ValType::V128);
    let g = alloc.alloc_local(ValType::V128);
    let b = alloc.alloc_local(ValType::V128);
    out.extend([
        Instruction::LocalGet(src_ptr),
        v128_load(0),
        Instruction::LocalSet(r),
        Instruction::LocalGet(src_ptr),
        v128_load(16),
        Instruction::LocalSet(g),
        Instruction::LocalGet(src_ptr),
        v128_load(32),
        Instruction::LocalSet(b),
        // Chunk 0 -> dst + 0
        Instruction::LocalGet(dst_ptr),
        Instruction::LocalGet(r),
        Instruction::LocalGet(g),
        i8x16_shuffle([0, 16, 0, 1, 17, 0, 2, 18, 0, 3, 19, 0, 4, 20, 0, 5]),
        Instruction::LocalGet(b),
        i8x16_shuffle([0, 1, 16, 3, 4, 17, 6, 7, 18, 9, 10, 19, 12, 13, 20, 15]),
        v128_store(0),
        // Chunk 1 -> dst + 16
        Instruction::LocalGet(dst_ptr),
        Instruction::LocalGet(r),
        Instruction::LocalGet(g),
        i8x16_shuffle([21, 0, 6, 22, 0, 7, 23, 0, 8, 24, 0, 9, 25, 0, 10, 26]),
        Instruction::LocalGet(b),
        i8x16_shuffle([0, 21, 2, 3, 22, 5, 6, 23, 8, 9, 24, 11, 12, 25, 14, 15]),
        v128_store(16),
        // Chunk 2 -> dst + 32
        Instruction::LocalGet(dst_ptr),
        Instruction::LocalGet(r),
        Instruction::LocalGet(g),
        i8x16_shuffle([0, 11, 27, 0, 12, 28, 0, 13, 29, 0, 14, 30, 0, 15, 31, 0]),
        Instruction::LocalGet(b),
        i8x16_shuffle([26, 1, 2, 27, 4, 5, 28, 7, 8, 29, 10, 11, 30, 13, 14, 31]),
        v128_store(32),
    ]);
}

fn emit_deinterleave4_u8x16(
    alloc: &mut impl SimdScratchAlloc,
    src_ptr: u32,
    dst_ptr: u32,
    out: &mut Vec<Instruction>,
) {
    let c0 = alloc.alloc_local(ValType::V128);
    let c1 = alloc.alloc_local(ValType::V128);
    let c2 = alloc.alloc_local(ValType::V128);
    let c3 = alloc.alloc_local(ValType::V128);
    out.extend([
        Instruction::LocalGet(src_ptr),
        v128_load(0),
        Instruction::LocalSet(c0),
        Instruction::LocalGet(src_ptr),
        v128_load(16),
        Instruction::LocalSet(c1),
        Instruction::LocalGet(src_ptr),
        v128_load(32),
        Instruction::LocalSet(c2),
        Instruction::LocalGet(src_ptr),
        v128_load(48),
        Instruction::LocalSet(c3),
    ]);
    for c in 0..4u8 {
        out.extend([
            Instruction::LocalGet(dst_ptr),
            Instruction::LocalGet(c0),
            Instruction::LocalGet(c1),
            i8x16_shuffle([
                c,
                c + 4,
                c + 8,
                c + 12,
                16 + c,
                16 + c + 4,
                16 + c + 8,
                16 + c + 12,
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
                c,
                c + 4,
                c + 8,
                c + 12,
                16 + c,
                16 + c + 4,
                16 + c + 8,
                16 + c + 12,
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
            v128_store(u64::from(c) * 16),
        ]);
    }
}

fn emit_interleave4_u8x16(
    alloc: &mut impl SimdScratchAlloc,
    src_ptr: u32,
    dst_ptr: u32,
    out: &mut Vec<Instruction>,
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
    out.extend([
        Instruction::LocalGet(src_ptr),
        v128_load(0),
        Instruction::LocalSet(c0),
        Instruction::LocalGet(src_ptr),
        v128_load(16),
        Instruction::LocalSet(c1),
        Instruction::LocalGet(src_ptr),
        v128_load(32),
        Instruction::LocalSet(c2),
        Instruction::LocalGet(src_ptr),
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
        Instruction::LocalGet(dst_ptr),
        Instruction::LocalGet(p02_lo),
        Instruction::LocalGet(p13_lo),
        i8x16_shuffle(PAIR_LO),
        v128_store(0),
        Instruction::LocalGet(dst_ptr),
        Instruction::LocalGet(p02_lo),
        Instruction::LocalGet(p13_lo),
        i8x16_shuffle(PAIR_HI),
        v128_store(16),
        Instruction::LocalGet(dst_ptr),
        Instruction::LocalGet(p02_hi),
        Instruction::LocalGet(p13_hi),
        i8x16_shuffle(PAIR_LO),
        v128_store(32),
        Instruction::LocalGet(dst_ptr),
        Instruction::LocalGet(p02_hi),
        Instruction::LocalGet(p13_hi),
        i8x16_shuffle(PAIR_HI),
        v128_store(48),
    ]);
}

fn emit_interleave4_u8x8(
    alloc: &mut impl SimdScratchAlloc,
    src_ptr: u32,
    dst_ptr: u32,
    out: &mut Vec<Instruction>,
) {
    let p02 = alloc.alloc_local(ValType::V128);
    let p13 = alloc.alloc_local(ValType::V128);
    const PAIR_LO: [u8; 16] = [0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23];
    const PAIR_HI: [u8; 16] = [8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31];
    out.extend([
        Instruction::LocalGet(src_ptr),
        v128_load64_zero(0),
        Instruction::LocalGet(src_ptr),
        v128_load64_zero(16),
        i8x16_shuffle(PAIR_LO),
        Instruction::LocalSet(p02),
        Instruction::LocalGet(src_ptr),
        v128_load64_zero(8),
        Instruction::LocalGet(src_ptr),
        v128_load64_zero(24),
        i8x16_shuffle(PAIR_LO),
        Instruction::LocalSet(p13),
        Instruction::LocalGet(dst_ptr),
        Instruction::LocalGet(p02),
        Instruction::LocalGet(p13),
        i8x16_shuffle(PAIR_LO),
        v128_store(0),
        Instruction::LocalGet(dst_ptr),
        Instruction::LocalGet(p02),
        Instruction::LocalGet(p13),
        i8x16_shuffle(PAIR_HI),
        v128_store(16),
    ]);
}

fn emit_clmul_step_u64x2(
    alloc: &mut impl SimdScratchAlloc,
    left_ptr: u32,
    right_ptr: u32,
    dst_ptr: u32,
    out: &mut Vec<Instruction>,
) {
    let a = alloc.alloc_local(ValType::I64);
    let b = alloc.alloc_local(ValType::I64);
    let lo = alloc.alloc_local(ValType::I64);
    let hi = alloc.alloc_local(ValType::I64);
    let bit = alloc.alloc_local(ValType::I64);

    out.extend([
        Instruction::I64Const(0),
        Instruction::LocalSet(lo),
        Instruction::I64Const(0),
        Instruction::LocalSet(hi),
    ]);

    for half_off in [0u64, 8u64] {
        out.extend([
            Instruction::LocalGet(left_ptr),
            Instruction::I64Load(MemArg::new(1, half_off)),
            Instruction::LocalSet(a),
            Instruction::LocalGet(right_ptr),
            Instruction::I64Load(MemArg::new(1, half_off)),
            Instruction::LocalSet(b),
            // i = 0
            Instruction::LocalGet(b),
            Instruction::I64Const(1),
            Instruction::I64And,
            Instruction::I64Const(0),
            Instruction::I64Ne,
            Instruction::If(BlockType::Empty),
            Instruction::LocalGet(lo),
            Instruction::LocalGet(a),
            Instruction::I64Xor,
            Instruction::LocalSet(lo),
            Instruction::End,
            // i = 1..64
            Instruction::I64Const(1),
            Instruction::LocalSet(bit),
            Instruction::Loop(BlockType::Empty),
            Instruction::LocalGet(b),
            Instruction::LocalGet(bit),
            Instruction::I64ShrU,
            Instruction::I64Const(1),
            Instruction::I64And,
            Instruction::I64Const(0),
            Instruction::I64Ne,
            Instruction::If(BlockType::Empty),
            Instruction::LocalGet(lo),
            Instruction::LocalGet(a),
            Instruction::LocalGet(bit),
            Instruction::I64Shl,
            Instruction::I64Xor,
            Instruction::LocalSet(lo),
            Instruction::LocalGet(hi),
            Instruction::LocalGet(a),
            Instruction::I64Const(64),
            Instruction::LocalGet(bit),
            Instruction::I64Sub,
            Instruction::I64ShrU,
            Instruction::I64Xor,
            Instruction::LocalSet(hi),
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

    out.extend([
        Instruction::LocalGet(dst_ptr),
        Instruction::LocalGet(lo),
        Instruction::I64Store(MemArg::new(1, 0)),
        Instruction::LocalGet(dst_ptr),
        Instruction::LocalGet(hi),
        Instruction::I64Store(MemArg::new(1, 8)),
    ]);
}

fn emit_shift_lanes_16x8_wasm(
    alloc: &mut impl SimdScratchAlloc,
    signed: bool,
    left_ptr: u32,
    right_ptr: u32,
    dst_ptr: u32,
    out: &mut Vec<Instruction>,
) {
    let vl = alloc.alloc_local(ValType::V128);
    let vr = alloc.alloc_local(ValType::V128);
    let res = alloc.alloc_local(ValType::V128);
    let val = alloc.alloc_local(ValType::I32);
    let sh = alloc.alloc_local(ValType::I32);
    let lane_out = alloc.alloc_local(ValType::I32);
    out.extend([
        Instruction::LocalGet(left_ptr),
        v128_load(0),
        Instruction::LocalSet(vl),
        Instruction::LocalGet(right_ptr),
        v128_load(0),
        Instruction::LocalSet(vr),
        v128_const([0; 16]),
        Instruction::LocalSet(res),
    ]);
    let extract_val = if signed {
        SUBOP_I16X8_EXTRACT_LANE_S
    } else {
        SUBOP_I16X8_EXTRACT_LANE_U
    };
    for lane in 0u8..8 {
        out.extend([
            Instruction::LocalGet(vl),
            simd_lane_op(extract_val, lane),
            Instruction::LocalSet(val),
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
            Instruction::LocalGet(val),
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
            out.extend([
                Instruction::LocalGet(val),
                Instruction::I32Const(15),
                Instruction::I32ShrS,
                Instruction::LocalSet(lane_out),
            ]);
        } else {
            out.extend([Instruction::I32Const(0), Instruction::LocalSet(lane_out)]);
        }
        out.extend([
            Instruction::Else,
            Instruction::LocalGet(val),
            Instruction::LocalGet(sh),
            if signed {
                Instruction::I32ShrS
            } else {
                Instruction::I32ShrU
            },
            Instruction::LocalSet(lane_out),
            Instruction::End,
            Instruction::End,
            Instruction::LocalGet(res),
            Instruction::LocalGet(lane_out),
            simd_lane_op(SUBOP_I16X8_REPLACE_LANE, lane),
            Instruction::LocalSet(res),
        ]);
    }
    out.extend([
        Instruction::LocalGet(dst_ptr),
        Instruction::LocalGet(res),
        v128_store(0),
    ]);
}

fn emit_reduce_int_wasm(
    alloc: &mut impl SimdScratchAlloc,
    op: PackedIntegerUnaryOperation,
    src_ptr: u32,
    dst_ptr: u32,
    out: &mut Vec<Instruction>,
) {
    use PackedIntegerUnaryOperation as U;
    let v = alloc.alloc_local(ValType::V128);
    out.extend([
        Instruction::LocalGet(src_ptr),
        v128_load(0),
        Instruction::LocalSet(v),
    ]);
    let (shifts, combine, extract, mask): (&[u8], u32, u32, Option<i32>) = match op {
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
        | U::CastU8x16ToU64x2 => unreachable!(),
    };
    for &shift in shifts {
        let shuf: [u8; 16] = std::array::from_fn(|i| ((i as u8) + shift) & 15);
        out.extend([
            Instruction::LocalGet(v),
            Instruction::LocalGet(v),
            Instruction::LocalGet(v),
            i8x16_shuffle(shuf),
            simd_op(combine),
            Instruction::LocalSet(v),
        ]);
    }
    out.push(Instruction::LocalGet(dst_ptr));
    out.push(Instruction::LocalGet(v));
    out.push(simd_lane_op(extract, 0));
    if let Some(m) = mask {
        out.push(Instruction::I32Const(m));
        out.push(Instruction::I32And);
    }
    out.push(Instruction::I32Store(MemArg::new(2, 0)));
}

fn emit_reduce_float_wasm(
    alloc: &mut impl SimdScratchAlloc,
    op: PackedFloatUnaryOperation,
    src_ptr: u32,
    dst_ptr: u32,
    out: &mut Vec<Instruction>,
) {
    use PackedFloatUnaryOperation as F;
    let a = alloc.alloc_local(ValType::V128);
    let b = alloc.alloc_local(ValType::V128);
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
        Instruction::LocalGet(src_ptr),
        v128_load(0),
        Instruction::LocalSet(a),
    ]);
    match op {
        F::HsumF32x4 => {
            out.extend([
                Instruction::LocalGet(a),
                Instruction::LocalGet(a),
                Instruction::LocalGet(a),
                i8x16_shuffle([4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11]),
                simd_op(SUBOP_F32X4_ADD),
                Instruction::LocalTee(a),
                Instruction::LocalGet(a),
                Instruction::LocalGet(a),
                i8x16_shuffle([8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7]),
                simd_op(SUBOP_F32X4_ADD),
                Instruction::LocalSet(a),
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(a),
                v128_store32_lane(0, 0),
            ]);
        }
        F::HminF32x4 | F::HmaxF32x4 => {
            let mm = if matches!(op, F::HmaxF32x4) {
                SUBOP_F32X4_MAX
            } else {
                SUBOP_F32X4_MIN
            };
            out.extend([
                Instruction::LocalGet(a),
                Instruction::LocalGet(a),
                i8x16_shuffle([4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11]),
                Instruction::LocalSet(b),
            ]);
            emit_minmax_pair(a, b, mm, SUBOP_F32X4_EQ, out);
            out.extend([
                Instruction::LocalTee(a),
                Instruction::LocalGet(a),
                i8x16_shuffle([8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7]),
                Instruction::LocalSet(b),
            ]);
            emit_minmax_pair(a, b, mm, SUBOP_F32X4_EQ, out);
            out.extend([
                Instruction::LocalSet(a),
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(a),
                v128_store32_lane(0, 0),
            ]);
        }
        F::HsumF64x2 => {
            out.extend([
                Instruction::LocalGet(dst_ptr),
                Instruction::LocalGet(a),
                Instruction::LocalGet(a),
                Instruction::LocalGet(a),
                i8x16_shuffle([8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7]),
                simd_op(SUBOP_F64X2_ADD),
                v128_store64_lane(0, 0),
            ]);
        }
        F::HminF64x2 | F::HmaxF64x2 => {
            let mm = if matches!(op, F::HmaxF64x2) {
                SUBOP_F64X2_MAX
            } else {
                SUBOP_F64X2_MIN
            };
            out.extend([
                Instruction::LocalGet(a),
                Instruction::LocalGet(a),
                i8x16_shuffle([8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7]),
                Instruction::LocalSet(b),
            ]);
            out.push(Instruction::LocalGet(dst_ptr));
            emit_minmax_pair(a, b, mm, SUBOP_F64X2_EQ, out);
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

#[cfg(test)]
mod extmul_tests {
    use super::*;

    struct TestAlloc {
        next: u32,
    }

    impl SimdScratchAlloc for TestAlloc {
        fn alloc_local(&mut self, _ty: ValType) -> u32 {
            let idx = self.next;
            self.next += 1;
            idx
        }

        fn is_memory64(&self) -> bool {
            false
        }
    }

    fn contains_simd_subop(ops: &[Instruction], subop: u32) -> bool {
        ops.iter().any(|op| {
            matches!(
                op,
                Instruction::Prefixed {
                    prefix: 0xFD,
                    subopcode,
                    ..
                } if *subopcode == subop
            )
        })
    }

    #[test]
    fn mul_high_i16x8_and_u16x8_use_i32x4_extmul_subopcodes() {
        assert_eq!(SUBOP_I32X4_EXTMUL_LOW_I16X8_S, 0xBC);
        assert_eq!(SUBOP_I32X4_EXTMUL_HIGH_I16X8_S, 0xBD);
        assert_eq!(SUBOP_I32X4_EXTMUL_LOW_I16X8_U, 0xBE);
        assert_eq!(SUBOP_I32X4_EXTMUL_HIGH_I16X8_U, 0xBF);

        let mut alloc = TestAlloc { next: 3 };
        let mut signed_ops = Vec::new();
        emit_packed_integer_binary(
            &mut alloc,
            PackedIntegerBinaryOperation::MulHighI16x8,
            0,
            1,
            2,
            &mut signed_ops,
        );
        assert!(contains_simd_subop(&signed_ops, 0xBC));
        assert!(contains_simd_subop(&signed_ops, 0xBD));
        assert!(!contains_simd_subop(&signed_ops, 0x9C));
        assert!(!contains_simd_subop(&signed_ops, 0x9D));

        let mut unsigned_ops = Vec::new();
        emit_packed_integer_binary(
            &mut alloc,
            PackedIntegerBinaryOperation::MulHighU16x8,
            0,
            1,
            2,
            &mut unsigned_ops,
        );
        assert!(contains_simd_subop(&unsigned_ops, 0xBE));
        assert!(contains_simd_subop(&unsigned_ops, 0xBF));
        assert!(!contains_simd_subop(&unsigned_ops, 0x9E));
        assert!(!contains_simd_subop(&unsigned_ops, 0x9F));
    }
}
