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

mod float_ops;
mod integer_binary;
mod integer_unary;
mod sequence_emitters;

pub use float_ops::{emit_packed_float_binary, emit_packed_float_ternary, emit_packed_float_unary};
pub use integer_binary::{emit_packed_integer_binary, emit_packed_integer_ternary};
pub use integer_unary::emit_packed_integer_unary;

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
        ops.iter().any(|operation| {
            matches!(
                operation,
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
        )
        .unwrap();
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
        )
        .unwrap();
        assert!(contains_simd_subop(&unsigned_ops, 0xBE));
        assert!(contains_simd_subop(&unsigned_ops, 0xBF));
        assert!(!contains_simd_subop(&unsigned_ops, 0x9E));
        assert!(!contains_simd_subop(&unsigned_ops, 0x9F));
    }
}
