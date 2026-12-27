// Data-driven table of x86-64 packed SIMD (SSE/AVX/AVX-512) register constraint rows and `vzeroupper`.

use super::operation_keys::*;
use crate::register_model::physical_model::{GPR64, VECTOR128, VECTOR256, VECTOR512};
use register_model::{
    RegisterClassId, RegisterConstraintId, RegisterConstraintKey, RegisterInstructionConstraint,
    RegisterOperandAccess as Access, RegisterOperandConstraint, ValidatedPhysicalRegisterModel,
    sorted_units,
};

#[derive(Clone, Copy)]
#[repr(u8)]
enum PackedClobberSet {
    None = 0,
    Rax = 1,
    Xmm0 = 2,
    Xmm01 = 3,
    Xmm012 = 4,
    Xmm0123 = 5,
    Xmm01234 = 6,
    Xmm012345 = 7,
    Xmm0123456 = 8,
    Deinterleave3Mem = 9,
    Deinterleave3Reg = 10,
    Interleave3Reg = 11,
    Ymm0123 = 12,
}

impl PackedClobberSet {
    const COUNT: usize = 13;

    const NAMES: [&'static [&'static str]; Self::COUNT] = [
        &[],
        &["rax"],
        &["xmm0"],
        &["xmm0", "xmm1"],
        &["xmm0", "xmm1", "xmm2"],
        &["xmm0", "xmm1", "xmm2", "xmm3"],
        &["xmm0", "xmm1", "xmm2", "xmm3", "xmm4"],
        &["xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5"],
        &["xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6"],
        &[
            "rax", "r10", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7",
        ],
        &[
            "rax", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7",
        ],
        &["rax", "r10", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5"],
        &["ymm0", "ymm1", "ymm2", "ymm3"],
    ];
}

#[derive(Clone, Copy)]
struct PackedLaneSpec {
    key: RegisterConstraintKey,
    operands: u16, // Total GPR64 operands in the lane; indices `inputs..operands` are early-clobber `Def`s.
    inputs: u16,   // Leading `Use` GPR64 operands (addresses/scalars) before any `Def` outputs.
    clobbers: PackedClobberSet,
}

macro_rules! packed_lanes {
    ($(($operands:expr, $inputs:expr, $clobbers:ident) => [$($key:ident),+ $(,)?];)+) => {
        &[
            $($(PackedLaneSpec { key: $key, operands: $operands, inputs: $inputs, clobbers: PackedClobberSet::$clobbers },)+)+
        ]
    };
}

const PACKED_LANE_SPECS: &[PackedLaneSpec] = packed_lanes! {
    (3, 3, Xmm01) => [
        X86_64_PACKED_ADD_I16X8,
        X86_64_PACKED_SUB_I16X8,
        X86_64_PACKED_MUL_I16X8,
        X86_64_PACKED_SHUFFLE_I16X8,
        X86_64_PACKED_ADD_U8X16,
        X86_64_PACKED_MIN_I16X8,
        X86_64_PACKED_CMPGT_I16X8,
        X86_64_PACKED_BIT_AND_I16X8,
        X86_64_PACKED_BIT_ANDNOT_I16X8,
        X86_64_PACKED_ADD_F32X4,
        X86_64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING,
        X86_64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING,
        X86_64_PACKED_TBL_U8X16,
        X86_64_PACKED_ALIGN_RIGHT_BYTES_U8X16,
        X86_64_PACKED_CMPEQ_U8X16,
        X86_64_PACKED_SUB_U8X16,
        X86_64_PACKED_MIN_U8X16,
        X86_64_PACKED_MAX_U8X16,
        X86_64_PACKED_CMPEQ_U32X4,
        X86_64_PACKED_CMPGT_I32X4,
        X86_64_PACKED_DIV_F32X4,
        X86_64_PACKED_ADD_F64X2,
        X86_64_PACKED_SUB_F64X2,
        X86_64_PACKED_MUL_F64X2,
        X86_64_PACKED_DIV_F64X2,
        X86_64_PACKED_CMPEQ_F32X4,
        X86_64_PACKED_CMPLT_F32X4,
        X86_64_PACKED_CMPLE_F32X4,
        X86_64_PACKED_CMPEQ_F64X2,
        X86_64_PACKED_CMPLT_F64X2,
        X86_64_PACKED_CMPLE_F64X2,
        X86_64_PACKED_MUL_HIGH_I16X8,
        X86_64_PACKED_ADD_U64X2,
        X86_64_PACKED_SUB_U64X2,
        X86_64_PACKED_MAX_I16X8,
        X86_64_PACKED_CMPEQ_I16X8,
        X86_64_PACKED_SATURATING_ADD_U8X16,
        X86_64_PACKED_SATURATING_SUB_U8X16,
        X86_64_PACKED_SATURATING_ADD_I8X16,
        X86_64_PACKED_SATURATING_SUB_I8X16,
        X86_64_PACKED_SATURATING_ADD_I16X8,
        X86_64_PACKED_SATURATING_SUB_I16X8,
        X86_64_PACKED_SATURATING_ADD_U16X8,
        X86_64_PACKED_SATURATING_SUB_U16X8,
        X86_64_PACKED_MIN_I8X16,
        X86_64_PACKED_MAX_I8X16,
        X86_64_PACKED_MIN_U16X8,
        X86_64_PACKED_MAX_U16X8,
        X86_64_PACKED_MIN_I32X4,
        X86_64_PACKED_MAX_I32X4,
        X86_64_PACKED_MIN_U32X4,
        X86_64_PACKED_MAX_U32X4,
        X86_64_PACKED_AVG_U8X16,
        X86_64_PACKED_AVG_U16X8,
        X86_64_PACKED_MUL_HIGH_U16X8,
        X86_64_PACKED_MUL_ADD_WORDS_TO_I32X4,
        X86_64_PACKED_CMPEQ_U64X2,
        X86_64_PACKED_CMPGT_I64X2,
        X86_64_PACKED_CMPGT_I8X16,
        X86_64_PACKED_BIT_AND_U8X16,
        X86_64_PACKED_BIT_AND_U32X4,
        X86_64_PACKED_BIT_ANDNOT_U32X4,
        X86_64_PACKED_MUL_I32X4,
        X86_64_PACKED_SUB_I32X4,
        X86_64_PACKED_BIT_XOR_U64X2,
        X86_64_PACKED_AES_ENCRYPT_ROUND,
        X86_64_PACKED_AES_ENCRYPT_LAST_ROUND,
        X86_64_PACKED_AES_DECRYPT_ROUND,
        X86_64_PACKED_AES_DECRYPT_LAST_ROUND,
        X86_64_PACKED_SHA256_MESSAGE1,
        X86_64_PACKED_SHA256_MESSAGE2,
        X86_64_PACKED_BIT_XOR_U32X4,
        X86_64_PACKED_BIT_OR_U8X16,
        X86_64_PACKED_BIT_OR_U32X4,
        X86_64_PACKED_ADD_U32X4,
        X86_64_PACKED_SUB_F32X4,
        X86_64_PACKED_MUL_F32X4,
        X86_64_PACKED_CONCAT_U8X8,
    ];
    (4, 3, Xmm012) => [
        X86_64_PACKED_SHUFFLE_GENERAL_I16X8,
    ];
    (2, 2, Xmm0) => [
        X86_64_PACKED_SHIFT_RIGHT_I16X8,
        X86_64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING,
        X86_64_PACKED_LOAD_I16X4_ZERO_EXTEND,
        X86_64_PACKED_NARROW_I16X8_TO_U8X4_SATURATING,
        X86_64_PACKED_WIDEN_I16X4_TO_I32X4,
        X86_64_PACKED_WIDEN_LOW_I16X8_TO_I32X4,
        X86_64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4,
        X86_64_PACKED_WIDEN_DUP_U8X4_TO_I16X8,
        X86_64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING,
        X86_64_PACKED_SHIFT_LEFT_U32X4,
        X86_64_PACKED_SHIFT_RIGHT_I32X4,
        X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4,
        X86_64_PACKED_SHIFT_LEFT_I16X8,
        X86_64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8,
        X86_64_PACKED_SHIFT_LEFT_U64X2,
        X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2,
        X86_64_PACKED_SHIFT_LEFT_BYTES_U8X16,
        X86_64_PACKED_SHIFT_RIGHT_BYTES_U8X16,
        X86_64_PACKED_SHUFFLE_U32X4,
        X86_64_PACKED_ABS_I16X8,
        X86_64_PACKED_ABS_I8X16,
        X86_64_PACKED_ABS_I32X4,
        X86_64_PACKED_SQRT_F32X4,
        X86_64_PACKED_CONVERT_I32X4_TO_F32X4,
        X86_64_PACKED_SQRT_F64X2,
    ];
    (2, 2, Xmm01) => [
        X86_64_PACKED_WIDEN_U8X8_TO_I16X8,
        X86_64_PACKED_WIDEN_U8X4_TO_I16X8,
        X86_64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4,
        X86_64_PACKED_NEG_F32X4,
    ];
    (3, 3, Xmm01234) => [
        X86_64_PACKED_UDOT_U8X16_TO_U32X4,
    ];
    (3, 3, Xmm0123) => [
        X86_64_PACKED_MIN_F32X4,
        X86_64_PACKED_MAX_F32X4,
        X86_64_PACKED_MIN_F64X2,
        X86_64_PACKED_MAX_F64X2,
    ];
    (3, 2, Xmm0) => [
        X86_64_PACKED_MOVEMASK_U8X16,
        X86_64_PACKED_MOVEMASK_U32X4,
        X86_64_PACKED_MOVEMASK_U64X2,
    ];
    (3, 3, Xmm012) => [
        X86_64_PACKED_CLMUL_STEP_U64X2,
        X86_64_PACKED_ABS_DIFF_I16X8,
        X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8,
    ];
    (4, 4, Xmm012) => [
        X86_64_PACKED_SHA256_ROUNDS2,
        X86_64_PACKED_FMA_F32X4,
        X86_64_PACKED_FMA_F64X2,
        X86_64_PACKED_BIT_SELECT_F32X4,
    ];
    (4, 4, Xmm012345) => [
        X86_64_PACKED_TABLE_LOOKUP_2_U8X16,
        X86_64_PACKED_DOT_ADD_U8X16_TO_U32X4,
    ];
    (2, 2, Xmm0123) => [
        X86_64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING,
    ];
    (2, 2, Deinterleave3Mem) => [
        X86_64_PACKED_DEINTERLEAVE3_U8X16,
        X86_64_PACKED_INTERLEAVE3_U8X16,
    ];
    (2, 2, Xmm012345) => [
        X86_64_PACKED_DEINTERLEAVE4_U8X16,
        X86_64_PACKED_INTERLEAVE4_U8X16,
        X86_64_PACKED_INTERLEAVE4_U8X8,
    ];
};

#[derive(Clone, Copy)]
enum PackedRegShape {
    Vec128Zero,
    Vec256Zero,
    Vec512Zero,
    Vec128Unary,
    Vec128UnaryEarlyDef,
    Vec128Binary,
    Vec128BinaryTiedLeft,
    Vec128BinaryEarlyDef,
    Vec128Ternary,
    GprToVec128,
    GprVec128Store,
    Vec128ToGpr,
    Vec256ToGpr,
    GprPairToVec(RegisterClassId),
    GprPairVecStore(RegisterClassId),
    LoadVector512,
    StoreVector512,
    Vec256PairToVec512,
    Vec512ToVec256,
    Vec256ToVec512,
    CopyVector512,
    BinaryVector512,
    AccumulateVector512,
    GprToVec256,
    GprVec256Store,
    Vec256Unary,
    Vec256Binary,
    Vec256Ternary,
    Vec256Dot,
    Vec256DotTiedAccumulator,
    Vec128ToVec256,
    Vec128PairToVec256,
    Vec256ToVec128,
    Deinterleave3MemToRegs,
    Deinterleave4MemToRegs,
    Interleave3RegsToMem,
    Interleave4RegsToMem,
}

#[derive(Clone, Copy)]
struct PackedRegSpec {
    key: RegisterConstraintKey,
    shape: PackedRegShape,
    clobbers: PackedClobberSet,
}

macro_rules! packed_regs {
    ($(($shape:expr, $clobbers:ident) => [$($key:ident),+ $(,)?];)+) => {
        &[
            $($(PackedRegSpec { key: $key, shape: $shape, clobbers: PackedClobberSet::$clobbers },)+)+
        ]
    };
}

const PACKED_REG_SPECS: &[PackedRegSpec] = {
    use PackedRegShape::*;
    packed_regs! {
        (GprToVec128, None) => [
            X86_64_PACKED_LOAD_128,
            X86_64_PACKED_LOAD_64_ZERO_EXTEND,
            X86_64_PACKED_LOAD_32_ZERO_EXTEND,
            X86_64_PACKED_FROM_GPR64_ZERO_EXTEND,
            X86_64_PACKED_BROADCAST_GPR,
        ];
        (GprVec128Store, None) => [
            X86_64_PACKED_STORE_128,
            X86_64_PACKED_STORE_64,
            X86_64_PACKED_STORE_32,
        ];
        (Vec128Zero, None) => [
            X86_64_PACKED_MATERIALIZE_ZERO,
        ];
        (Vec128ToGpr, None) => [
            X86_64_PACKED_TO_GPR64,
            X86_64_PACKED_HIGH_TO_GPR64,
            X86_64_PACKED_MOVEMASK_U8X16_REG,
            X86_64_PACKED_MOVEMASK_U32X4_REG,
            X86_64_PACKED_MOVEMASK_U64X2_REG,
        ];
        (Vec256ToGpr, None) => [
            X86_64_PACKED_MOVEMASK_U8X32_REG,
        ];
        (GprPairToVec(VECTOR128), None) => [
            X86_64_PACKED_FROM_GPR64_PAIR,
            X86_64_PACKED_LOAD32_INDEXED,
        ];
        (Vec128Binary, None) => [
            X86_64_PACKED_ADD_I16X8_REG,
            X86_64_PACKED_SUB_I16X8_REG,
            X86_64_PACKED_MUL_I16X8_REG,
            X86_64_PACKED_SHUFFLE_I16X8_REG,
            X86_64_PACKED_ADD_U8X16_REG,
            X86_64_PACKED_MIN_I16X8_REG,
            X86_64_PACKED_CMPGT_I16X8_REG,
            X86_64_PACKED_BIT_AND_I16X8_REG,
            X86_64_PACKED_BIT_ANDNOT_I16X8_REG,
            X86_64_PACKED_ADD_F32X4_REG,
            X86_64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING_REG,
            X86_64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING_REG,
            X86_64_PACKED_TBL_U8X16_RAW_REG,
            X86_64_PACKED_CMPEQ_U8X16_REG,
            X86_64_PACKED_SUB_U8X16_REG,
            X86_64_PACKED_MIN_U8X16_REG,
            X86_64_PACKED_MAX_U8X16_REG,
            X86_64_PACKED_CMPEQ_U32X4_REG,
            X86_64_PACKED_CMPGT_I32X4_REG,
            X86_64_PACKED_DIV_F32X4_REG,
            X86_64_PACKED_ADD_F64X2_REG,
            X86_64_PACKED_SUB_F64X2_REG,
            X86_64_PACKED_MUL_F64X2_REG,
            X86_64_PACKED_DIV_F64X2_REG,
            X86_64_PACKED_CMPEQ_F32X4_REG,
            X86_64_PACKED_CMPLT_F32X4_REG,
            X86_64_PACKED_CMPLE_F32X4_REG,
            X86_64_PACKED_CMPEQ_F64X2_REG,
            X86_64_PACKED_CMPLT_F64X2_REG,
            X86_64_PACKED_CMPLE_F64X2_REG,
            X86_64_PACKED_MUL_HIGH_I16X8_REG,
            X86_64_PACKED_ADD_U64X2_REG,
            X86_64_PACKED_SUB_U64X2_REG,
            X86_64_PACKED_MAX_I16X8_REG,
            X86_64_PACKED_CMPEQ_I16X8_REG,
            X86_64_PACKED_SATURATING_ADD_U8X16_REG,
            X86_64_PACKED_SATURATING_SUB_U8X16_REG,
            X86_64_PACKED_SATURATING_ADD_I8X16_REG,
            X86_64_PACKED_SATURATING_SUB_I8X16_REG,
            X86_64_PACKED_SATURATING_ADD_I16X8_REG,
            X86_64_PACKED_SATURATING_SUB_I16X8_REG,
            X86_64_PACKED_SATURATING_ADD_U16X8_REG,
            X86_64_PACKED_SATURATING_SUB_U16X8_REG,
            X86_64_PACKED_MIN_I8X16_REG,
            X86_64_PACKED_MAX_I8X16_REG,
            X86_64_PACKED_MIN_U16X8_REG,
            X86_64_PACKED_MAX_U16X8_REG,
            X86_64_PACKED_MIN_I32X4_REG,
            X86_64_PACKED_MAX_I32X4_REG,
            X86_64_PACKED_MIN_U32X4_REG,
            X86_64_PACKED_MAX_U32X4_REG,
            X86_64_PACKED_AVG_U8X16_REG,
            X86_64_PACKED_AVG_U16X8_REG,
            X86_64_PACKED_MUL_HIGH_U16X8_REG,
            X86_64_PACKED_MUL_ADD_WORDS_TO_I32X4_REG,
            X86_64_PACKED_CMPEQ_U64X2_REG,
            X86_64_PACKED_CMPGT_I64X2_REG,
            X86_64_PACKED_CMPGT_I8X16_REG,
            X86_64_PACKED_BIT_AND_U8X16_REG,
            X86_64_PACKED_BIT_AND_U32X4_REG,
            X86_64_PACKED_BIT_ANDNOT_U32X4_REG,
            X86_64_PACKED_MUL_I32X4_REG,
            X86_64_PACKED_SUB_I32X4_REG,
            X86_64_PACKED_BIT_XOR_U64X2_REG,
            X86_64_PACKED_BIT_XOR_U32X4_REG,
            X86_64_PACKED_BIT_OR_U8X16_REG,
            X86_64_PACKED_ALIGN_RIGHT_BYTES_U8X16_REG,
            X86_64_PACKED_BIT_OR_U32X4_REG,
            X86_64_PACKED_ADD_U32X4_REG,
            X86_64_PACKED_SUB_F32X4_REG,
            X86_64_PACKED_MUL_F32X4_REG,
            X86_64_PACKED_CONCAT_U8X8_REG,
        ];
        (Vec128Unary, None) => [
            X86_64_PACKED_SHIFT_RIGHT_I16X8_REG,
            X86_64_PACKED_WIDEN_U8X8_TO_I16X8_REG,
            X86_64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING_REG,
            X86_64_PACKED_ABS_I16X8_REG,
            X86_64_PACKED_ABS_I8X16_REG,
            X86_64_PACKED_ABS_I32X4_REG,
            X86_64_PACKED_SQRT_F32X4_REG,
            X86_64_PACKED_SQRT_F64X2_REG,
            X86_64_PACKED_CONVERT_I32X4_TO_F32X4_REG,
            X86_64_PACKED_WIDEN_I16X4_TO_I32X4_REG,
            X86_64_PACKED_WIDEN_LOW_I16X8_TO_I32X4_REG,
            X86_64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4_REG,
            X86_64_PACKED_WIDEN_DUP_U8X4_TO_I16X8_REG,
            X86_64_PACKED_SHIFT_LEFT_U32X4_REG,
            X86_64_PACKED_SHIFT_LEFT_I16X8_REG,
            X86_64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8_REG,
            X86_64_PACKED_SHIFT_LEFT_U64X2_REG,
            X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2_REG,
            X86_64_PACKED_SHIFT_LEFT_BYTES_U8X16_REG,
            X86_64_PACKED_SHIFT_RIGHT_BYTES_U8X16_REG,
            X86_64_PACKED_SHUFFLE_U32X4_REG,
            X86_64_PACKED_SHIFT_RIGHT_I32X4_REG,
            X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4_REG,
            X86_64_PACKED_COPY_128_REG,
            X86_64_PACKED_NARROW_I32X4_TO_I16X4_WRAPPING_REG,
        ];
        (Vec128Unary, Xmm0123) => [
            X86_64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING_REG,
        ];
        (Vec128UnaryEarlyDef, None) => [
            X86_64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING_REG,
            X86_64_PACKED_SANITIZE_TBL_INDICES_U8X16_REG,
        ];
        (Vec128Binary, Xmm01) => [
            X86_64_PACKED_ROUNDING_SHIFT_RIGHT_NARROW_I32X4_PAIR_TO_I16X8_REG,
        ];
        (Vec128BinaryEarlyDef, None) => [
            X86_64_PACKED_TBL_U8X16_REG,
        ];
        (GprPairVecStore(VECTOR128), None) => [
            X86_64_PACKED_STORE32_INDEXED,
        ];
        (Vec128Binary, Xmm0123) => [
            X86_64_PACKED_MIN_F32X4_REG,
            X86_64_PACKED_MAX_F32X4_REG,
            X86_64_PACKED_MIN_F64X2_REG,
            X86_64_PACKED_MAX_F64X2_REG,
            X86_64_PACKED_ABS_DIFF_I16X8_REG,
            X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8_REG,
        ];
        (Vec128Unary, Xmm01) => [
            X86_64_PACKED_NEG_F32X4_REG,
            // XMM0 holds the discarded bit while XMM1 holds the signed quotient.
            X86_64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4_REG,
        ];
        (Vec128Ternary, Xmm01) => [
            X86_64_PACKED_BIT_SELECT_F32X4_REG,
        ];
        (Vec128Ternary, None) => [
            X86_64_PACKED_FMA_F32X4_REG,
            X86_64_PACKED_FMA_F64X2_REG,
        ];
        (Vec128Ternary, Xmm0123) => [
            X86_64_PACKED_MUL_ADD_I16X8_REG,
        ];
        (Vec256PairToVec512, None) => [
            X86_64_PACKED_INSERT_HIGH_256_OF_512_REG,
        ];
        (Vec512ToVec256, None) => [
            X86_64_PACKED_EXTRACT_256_OF_512_REG,
        ];
        (Vec256ToVec512, None) => [
            X86_64_PACKED_WIDEN_U8X32_TO_I16X32_REG,
        ];
        (LoadVector512, None) => [
            X86_64_PACKED_LOAD_512,
        ];
        (StoreVector512, None) => [
            X86_64_PACKED_STORE_512,
        ];
        (CopyVector512, None) => [
            X86_64_PACKED_COPY_512_REG,
        ];
        (BinaryVector512, None) => [
            X86_64_PACKED_ADD_F32X16,
            X86_64_PACKED_MUL_F32X16,
        ];
        (AccumulateVector512, None) => [
            X86_64_PACKED_FMA_F32X16,
            X86_64_PACKED_USDOT_ADD_U8_I8X64_TO_I32X16,
        ];
        (GprPairToVec(VECTOR256), None) => [
            X86_64_PACKED_LOAD_256_INDEXED,
        ];
        (GprPairVecStore(VECTOR256), None) => [
            X86_64_PACKED_STORE_256_INDEXED,
        ];
        (GprToVec256, None) => [
            X86_64_PACKED_LOAD_256,
        ];
        (GprVec256Store, None) => [
            X86_64_PACKED_STORE_256,
        ];
        (Vec256Zero, None) => [
            X86_64_PACKED_MATERIALIZE_ZERO_256,
        ];
        (Vec512Zero, None) => [
            X86_64_PACKED_MATERIALIZE_ZERO_512,
        ];
        (Vec256Unary, None) => [
            X86_64_PACKED_COPY_256_REG,
        ];
        (Vec128ToVec256, None) => [
            X86_64_PACKED_SPLAT_F32X8_REG,
            X86_64_PACKED_CONVERT_F16X8_TO_F32X8_REG,
        ];
        (Vec128PairToVec256, None) => [
            X86_64_PACKED_INSERT_HIGH_128_OF_256_REG,
        ];
        (Vec256Binary, None) => [
            X86_64_PACKED_ADD_F32X8_REG,
            X86_64_PACKED_SUB_F32X8_REG,
            X86_64_PACKED_MUL_F32X8_REG,
        ];
        (Vec256Ternary, None) => [
            X86_64_PACKED_FMA_F32X8_REG,
        ];
        (Vec256Dot, None) => [
            X86_64_PACKED_SDOT_ADD_I8X32_TO_I32X8_REG,
            X86_64_PACKED_USDOT_ADD_U8_I8X32_TO_I32X8_REG,
        ];
        (Vec256DotTiedAccumulator, None) => [
            X86_64_PACKED_AVX_VNNI_DOT_ADD_U8_I8X32_REG,
        ];
        (Vec256ToVec128, None) => [
            X86_64_PACKED_CONVERT_F32X8_TO_F16X8_REG,
            X86_64_PACKED_EXTRACT_128_OF_256_REG,
        ];
        (Vec256ToVec128, Xmm01) => [
            X86_64_PACKED_HSUM_F32X8_TO_F32_REG,
        ];
        (Vec256Binary, Ymm0123) => [
            X86_64_PACKED_BINARY_256_CLOBBER_YMM0_3_REG,
            X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X16_REG,
        ];
        (Vec256Unary, Ymm0123) => [
            X86_64_PACKED_UNARY_256_CLOBBER_YMM0_3_REG,
        ];
        (Vec128Binary, Xmm01234) => [
            X86_64_PACKED_UDOT_U8X16_TO_U32X4_REG,
        ];
        (Vec128BinaryEarlyDef, Xmm01) => [
            // The first product stays in the result while the second uses a scratch XMM.
            X86_64_PACKED_CLMUL_STEP_U64X2_REG,
        ];
        (Vec128Ternary, Xmm01234) => [
            X86_64_PACKED_BIT_SELECT_I16X8_REG,
        ];
        (Vec128Ternary, Xmm012345) => [
            X86_64_PACKED_CLMUL_XOR_U64X2_REG,
            X86_64_PACKED_TABLE_LOOKUP_2_U8X16_REG,
            X86_64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG,
        ];
        (Vec128ToGpr, Xmm0123) => [
            X86_64_PACKED_REDUCE_INT_REG,
        ];
        (Vec128Binary, Xmm012345) => [
            X86_64_PACKED_SHIFT_LANES_I16X8_REG,
        ];
        (Vec128BinaryTiedLeft, None) => [
            X86_64_PACKED_BINARY_128_TIED_LEFT_REG,
        ];
        (Vec128BinaryEarlyDef, Rax) => [
            X86_64_PACKED_SHUFFLE_GENERAL_I16X8_REG,
        ];
        (Deinterleave3MemToRegs, Deinterleave3Reg) => [
            X86_64_PACKED_DEINTERLEAVE3_U8X16_MEM_TO_REGS,
        ];
        (Deinterleave4MemToRegs, Xmm012345) => [
            X86_64_PACKED_DEINTERLEAVE4_U8X16_MEM_TO_REGS,
        ];
        (Interleave3RegsToMem, Interleave3Reg) => [
            X86_64_PACKED_INTERLEAVE3_U8X16_REGS_TO_MEM,
        ];
        (Interleave4RegsToMem, Xmm0123456) => [
            X86_64_PACKED_INTERLEAVE4_U8X16_REGS_TO_MEM,
            X86_64_PACKED_INTERLEAVE4_U8X8_REGS_TO_MEM,
        ];
    }
};

fn class_ops(
    inputs: &[RegisterClassId],
    outputs: &[RegisterClassId],
    early_clobber: bool,
) -> Vec<RegisterOperandConstraint> {
    let mut operands = Vec::with_capacity(inputs.len() + outputs.len());
    for &class in inputs {
        let index = u16::try_from(operands.len()).expect("operand index fits u16");
        operands.push(RegisterOperandConstraint::allocatable(
            index,
            Access::Use,
            class,
        ));
    }
    for &class in outputs {
        let index = u16::try_from(operands.len()).expect("operand index fits u16");
        let row = RegisterOperandConstraint::allocatable(index, Access::Def, class);
        operands.push(if early_clobber {
            super::early_clobber(row)
        } else {
            row
        });
    }
    operands
}

fn tied_ops(
    inputs: &[RegisterClassId],
    output: RegisterClassId,
    tied_to: u16,
) -> Vec<RegisterOperandConstraint> {
    let mut operands = class_ops(inputs, &[output], false);
    if let Some(last) = operands.last_mut() {
        last.tied_to = Some(tied_to);
    }
    operands
}

fn shape_operands(shape: PackedRegShape) -> Vec<RegisterOperandConstraint> {
    use PackedRegShape::*;
    match shape {
        Vec128Zero => class_ops(&[], &[VECTOR128], false),
        Vec256Zero => class_ops(&[], &[VECTOR256], false),
        Vec512Zero => class_ops(&[], &[VECTOR512], false),
        Vec128Unary => class_ops(&[VECTOR128], &[VECTOR128], false),
        Vec128UnaryEarlyDef => class_ops(&[VECTOR128], &[VECTOR128], true),
        Vec128Binary => class_ops(&[VECTOR128, VECTOR128], &[VECTOR128], false),
        Vec128BinaryTiedLeft => tied_ops(&[VECTOR128, VECTOR128], VECTOR128, 0),
        Vec128BinaryEarlyDef => class_ops(&[VECTOR128, VECTOR128], &[VECTOR128], true),
        Vec128Ternary => class_ops(&[VECTOR128; 3], &[VECTOR128], false),
        GprToVec128 => class_ops(&[GPR64], &[VECTOR128], false),
        GprVec128Store => class_ops(&[GPR64, VECTOR128], &[], false),
        Vec128ToGpr => class_ops(&[VECTOR128], &[GPR64], false),
        Vec256ToGpr => class_ops(&[VECTOR256], &[GPR64], false),
        GprPairToVec(class) => class_ops(&[GPR64, GPR64], &[class], false),
        GprPairVecStore(class) => class_ops(&[GPR64, GPR64, class], &[], false),
        LoadVector512 => class_ops(&[GPR64], &[VECTOR512], false),
        StoreVector512 => class_ops(&[GPR64, VECTOR512], &[], false),
        Vec256PairToVec512 => class_ops(&[VECTOR256, VECTOR256], &[VECTOR512], false),
        Vec512ToVec256 => class_ops(&[VECTOR512], &[VECTOR256], false),
        Vec256ToVec512 => class_ops(&[VECTOR256], &[VECTOR512], false),
        CopyVector512 => class_ops(&[VECTOR512], &[VECTOR512], false),
        BinaryVector512 => class_ops(&[VECTOR512, VECTOR512], &[VECTOR512], false),
        AccumulateVector512 => tied_ops(&[VECTOR512; 3], VECTOR512, 2),
        GprToVec256 => class_ops(&[GPR64], &[VECTOR256], false),
        GprVec256Store => class_ops(&[GPR64, VECTOR256], &[], false),
        Vec256Unary => class_ops(&[VECTOR256], &[VECTOR256], false),
        Vec256Binary => class_ops(&[VECTOR256, VECTOR256], &[VECTOR256], false),
        Vec256Ternary => class_ops(&[VECTOR256; 3], &[VECTOR256], false),
        Vec256DotTiedAccumulator => tied_ops(&[VECTOR256; 3], VECTOR256, 2),
        Vec256Dot => class_ops(&[VECTOR256; 3], &[VECTOR256; 3], true),
        Vec128ToVec256 => class_ops(&[VECTOR128], &[VECTOR256], false),
        Vec128PairToVec256 => class_ops(&[VECTOR128, VECTOR128], &[VECTOR256], false),
        Vec256ToVec128 => class_ops(&[VECTOR256], &[VECTOR128], false),
        Deinterleave3MemToRegs => class_ops(&[GPR64], &[VECTOR128; 3], true),
        Deinterleave4MemToRegs => class_ops(&[GPR64], &[VECTOR128; 4], true),
        Interleave3RegsToMem => class_ops(&[GPR64, VECTOR128, VECTOR128, VECTOR128], &[], false),
        Interleave4RegsToMem => class_ops(
            &[GPR64, VECTOR128, VECTOR128, VECTOR128, VECTOR128],
            &[],
            false,
        ),
    }
}

pub(super) fn append_constraints(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    model: &ValidatedPhysicalRegisterModel,
) {
    let physical = model.model();
    let clobber_sets: [Vec<register_model::RegisterUnitId>; PackedClobberSet::COUNT] =
        std::array::from_fn(|index| {
            let names = PackedClobberSet::NAMES[index];
            if names.is_empty() {
                return Vec::new();
            }
            sorted_units(names.iter().flat_map(|name| {
                physical
                    .view_named(name)
                    .unwrap_or_else(|| panic!("validated x86-64 model must define {name}"))
                    .units
                    .iter()
                    .copied()
            }))
        });

    constraints.reserve(PACKED_LANE_SPECS.len() + PACKED_REG_SPECS.len() + 1);
    let mut push = |key, operands, clobbers| {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands,
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers,
        });
    };
    for &spec in PACKED_LANE_SPECS {
        push(
            spec.key,
            super::operand_lane(spec.operands, spec.inputs),
            clobber_sets[spec.clobbers as usize].clone(),
        );
    }
    for &spec in PACKED_REG_SPECS {
        push(
            spec.key,
            shape_operands(spec.shape),
            clobber_sets[spec.clobbers as usize].clone(),
        );
    }
    // `vzeroupper` zeroes bits 128..511 of `zmm0..zmm15`, so we clobber
    // `ymm_high_units` and keep live 128-bit `xmm` values intact.
    push(X86_64_VZEROUPPER, Vec::new(), super::ymm_high_units());
}
