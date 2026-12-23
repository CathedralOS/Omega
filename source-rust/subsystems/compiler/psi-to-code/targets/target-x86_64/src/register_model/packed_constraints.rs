// Data-driven table of x86-64 packed SIMD (SSE/AVX/AVX-512) register constraint rows and `vzeroupper`.

use super::operation_keys::{
    X86_64_PACKED_COPY_512_REG, X86_64_PACKED_LOAD_256_INDEXED, X86_64_PACKED_LOAD_512,
    X86_64_PACKED_STORE_256_INDEXED, X86_64_PACKED_STORE_512,
};
use crate::register_model::physical_model::{GPR64, VECTOR128, VECTOR256, VECTOR512};
use crate::register_model::{
    X86_64_PACKED_ABS_DIFF_I16X8, X86_64_PACKED_ABS_DIFF_I16X8_REG, X86_64_PACKED_ABS_I8X16,
    X86_64_PACKED_ABS_I8X16_REG, X86_64_PACKED_ABS_I16X8, X86_64_PACKED_ABS_I16X8_REG,
    X86_64_PACKED_ABS_I32X4, X86_64_PACKED_ABS_I32X4_REG, X86_64_PACKED_ADD_F32X4,
    X86_64_PACKED_ADD_F32X4_REG, X86_64_PACKED_ADD_F32X8_REG, X86_64_PACKED_ADD_F32X16,
    X86_64_PACKED_ADD_F64X2, X86_64_PACKED_ADD_F64X2_REG, X86_64_PACKED_ADD_I16X8,
    X86_64_PACKED_ADD_I16X8_REG, X86_64_PACKED_ADD_U8X16, X86_64_PACKED_ADD_U8X16_REG,
    X86_64_PACKED_ADD_U32X4, X86_64_PACKED_ADD_U32X4_REG, X86_64_PACKED_ADD_U64X2,
    X86_64_PACKED_ADD_U64X2_REG, X86_64_PACKED_ALIGN_RIGHT_BYTES_U8X16,
    X86_64_PACKED_ALIGN_RIGHT_BYTES_U8X16_REG, X86_64_PACKED_AVG_U8X16,
    X86_64_PACKED_AVG_U8X16_REG, X86_64_PACKED_AVG_U16X8, X86_64_PACKED_AVG_U16X8_REG,
    X86_64_PACKED_AVX_VNNI_DOT_ADD_U8_I8X32_REG, X86_64_PACKED_BINARY_256_CLOBBER_YMM0_3_REG,
    X86_64_PACKED_BIT_AND_I16X8, X86_64_PACKED_BIT_AND_I16X8_REG, X86_64_PACKED_BIT_AND_U8X16,
    X86_64_PACKED_BIT_AND_U8X16_REG, X86_64_PACKED_BIT_AND_U32X4, X86_64_PACKED_BIT_AND_U32X4_REG,
    X86_64_PACKED_BIT_ANDNOT_I16X8, X86_64_PACKED_BIT_ANDNOT_I16X8_REG,
    X86_64_PACKED_BIT_ANDNOT_U32X4, X86_64_PACKED_BIT_ANDNOT_U32X4_REG, X86_64_PACKED_BIT_OR_U8X16,
    X86_64_PACKED_BIT_OR_U8X16_REG, X86_64_PACKED_BIT_OR_U32X4, X86_64_PACKED_BIT_OR_U32X4_REG,
    X86_64_PACKED_BIT_SELECT_F32X4, X86_64_PACKED_BIT_SELECT_F32X4_REG,
    X86_64_PACKED_BIT_SELECT_I16X8_REG, X86_64_PACKED_BIT_XOR_U32X4,
    X86_64_PACKED_BIT_XOR_U32X4_REG, X86_64_PACKED_BIT_XOR_U64X2, X86_64_PACKED_BIT_XOR_U64X2_REG,
    X86_64_PACKED_BROADCAST_GPR, X86_64_PACKED_CLMUL_STEP_U64X2,
    X86_64_PACKED_CLMUL_STEP_U64X2_REG, X86_64_PACKED_CLMUL_XOR_U64X2_REG,
    X86_64_PACKED_CMPEQ_F32X4, X86_64_PACKED_CMPEQ_F32X4_REG, X86_64_PACKED_CMPEQ_F64X2,
    X86_64_PACKED_CMPEQ_F64X2_REG, X86_64_PACKED_CMPEQ_I16X8, X86_64_PACKED_CMPEQ_I16X8_REG,
    X86_64_PACKED_CMPEQ_U8X16, X86_64_PACKED_CMPEQ_U8X16_REG, X86_64_PACKED_CMPEQ_U32X4,
    X86_64_PACKED_CMPEQ_U32X4_REG, X86_64_PACKED_CMPEQ_U64X2, X86_64_PACKED_CMPEQ_U64X2_REG,
    X86_64_PACKED_CMPGT_I8X16, X86_64_PACKED_CMPGT_I8X16_REG, X86_64_PACKED_CMPGT_I16X8,
    X86_64_PACKED_CMPGT_I16X8_REG, X86_64_PACKED_CMPGT_I32X4, X86_64_PACKED_CMPGT_I32X4_REG,
    X86_64_PACKED_CMPGT_I64X2, X86_64_PACKED_CMPGT_I64X2_REG, X86_64_PACKED_CMPLE_F32X4,
    X86_64_PACKED_CMPLE_F32X4_REG, X86_64_PACKED_CMPLE_F64X2, X86_64_PACKED_CMPLE_F64X2_REG,
    X86_64_PACKED_CMPLT_F32X4, X86_64_PACKED_CMPLT_F32X4_REG, X86_64_PACKED_CMPLT_F64X2,
    X86_64_PACKED_CMPLT_F64X2_REG, X86_64_PACKED_CONCAT_U8X8, X86_64_PACKED_CONCAT_U8X8_REG,
    X86_64_PACKED_CONVERT_F16X8_TO_F32X8_REG, X86_64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING,
    X86_64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING_REG, X86_64_PACKED_CONVERT_F32X8_TO_F16X8_REG,
    X86_64_PACKED_CONVERT_I32X4_TO_F32X4, X86_64_PACKED_CONVERT_I32X4_TO_F32X4_REG,
    X86_64_PACKED_COPY_128_REG, X86_64_PACKED_COPY_256_REG, X86_64_PACKED_DEINTERLEAVE3_U8X16,
    X86_64_PACKED_DEINTERLEAVE3_U8X16_MEM_TO_REGS, X86_64_PACKED_DEINTERLEAVE4_U8X16,
    X86_64_PACKED_DEINTERLEAVE4_U8X16_MEM_TO_REGS, X86_64_PACKED_DIV_F32X4,
    X86_64_PACKED_DIV_F32X4_REG, X86_64_PACKED_DIV_F64X2, X86_64_PACKED_DIV_F64X2_REG,
    X86_64_PACKED_DOT_ADD_U8X16_TO_U32X4, X86_64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG,
    X86_64_PACKED_EXTRACT_128_OF_256_REG, X86_64_PACKED_FMA_F32X4, X86_64_PACKED_FMA_F32X4_REG,
    X86_64_PACKED_FMA_F32X8_REG, X86_64_PACKED_FMA_F32X16, X86_64_PACKED_FMA_F64X2,
    X86_64_PACKED_FMA_F64X2_REG, X86_64_PACKED_FROM_GPR64_PAIR,
    X86_64_PACKED_FROM_GPR64_ZERO_EXTEND, X86_64_PACKED_HIGH_TO_GPR64,
    X86_64_PACKED_HSUM_F32X8_TO_F32_REG, X86_64_PACKED_INSERT_HIGH_128_OF_256_REG,
    X86_64_PACKED_INTERLEAVE3_U8X16, X86_64_PACKED_INTERLEAVE3_U8X16_REGS_TO_MEM,
    X86_64_PACKED_INTERLEAVE4_U8X8, X86_64_PACKED_INTERLEAVE4_U8X8_REGS_TO_MEM,
    X86_64_PACKED_INTERLEAVE4_U8X16, X86_64_PACKED_INTERLEAVE4_U8X16_REGS_TO_MEM,
    X86_64_PACKED_LOAD_32_ZERO_EXTEND, X86_64_PACKED_LOAD_64_ZERO_EXTEND, X86_64_PACKED_LOAD_128,
    X86_64_PACKED_LOAD_256, X86_64_PACKED_LOAD_I16X4_ZERO_EXTEND, X86_64_PACKED_LOAD32_INDEXED,
    X86_64_PACKED_MATERIALIZE_ZERO, X86_64_PACKED_MATERIALIZE_ZERO_256,
    X86_64_PACKED_MATERIALIZE_ZERO_512, X86_64_PACKED_MAX_F32X4, X86_64_PACKED_MAX_F32X4_REG,
    X86_64_PACKED_MAX_F64X2, X86_64_PACKED_MAX_F64X2_REG, X86_64_PACKED_MAX_I8X16,
    X86_64_PACKED_MAX_I8X16_REG, X86_64_PACKED_MAX_I16X8, X86_64_PACKED_MAX_I16X8_REG,
    X86_64_PACKED_MAX_I32X4, X86_64_PACKED_MAX_I32X4_REG, X86_64_PACKED_MAX_U8X16,
    X86_64_PACKED_MAX_U8X16_REG, X86_64_PACKED_MAX_U16X8, X86_64_PACKED_MAX_U16X8_REG,
    X86_64_PACKED_MAX_U32X4, X86_64_PACKED_MAX_U32X4_REG, X86_64_PACKED_MIN_F32X4,
    X86_64_PACKED_MIN_F32X4_REG, X86_64_PACKED_MIN_F64X2, X86_64_PACKED_MIN_F64X2_REG,
    X86_64_PACKED_MIN_I8X16, X86_64_PACKED_MIN_I8X16_REG, X86_64_PACKED_MIN_I16X8,
    X86_64_PACKED_MIN_I16X8_REG, X86_64_PACKED_MIN_I32X4, X86_64_PACKED_MIN_I32X4_REG,
    X86_64_PACKED_MIN_U8X16, X86_64_PACKED_MIN_U8X16_REG, X86_64_PACKED_MIN_U16X8,
    X86_64_PACKED_MIN_U16X8_REG, X86_64_PACKED_MIN_U32X4, X86_64_PACKED_MIN_U32X4_REG,
    X86_64_PACKED_MOVEMASK_U8X16, X86_64_PACKED_MOVEMASK_U8X16_REG,
    X86_64_PACKED_MOVEMASK_U8X32_REG, X86_64_PACKED_MOVEMASK_U32X4,
    X86_64_PACKED_MOVEMASK_U32X4_REG, X86_64_PACKED_MOVEMASK_U64X2,
    X86_64_PACKED_MOVEMASK_U64X2_REG, X86_64_PACKED_MUL_ADD_I16X8_REG,
    X86_64_PACKED_MUL_ADD_WORDS_TO_I32X4, X86_64_PACKED_MUL_ADD_WORDS_TO_I32X4_REG,
    X86_64_PACKED_MUL_F32X4, X86_64_PACKED_MUL_F32X4_REG, X86_64_PACKED_MUL_F32X8_REG,
    X86_64_PACKED_MUL_F32X16, X86_64_PACKED_MUL_F64X2, X86_64_PACKED_MUL_F64X2_REG,
    X86_64_PACKED_MUL_HIGH_I16X8, X86_64_PACKED_MUL_HIGH_I16X8_REG,
    X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8, X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8_REG,
    X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X16_REG, X86_64_PACKED_MUL_HIGH_U16X8,
    X86_64_PACKED_MUL_HIGH_U16X8_REG, X86_64_PACKED_MUL_I16X8, X86_64_PACKED_MUL_I16X8_REG,
    X86_64_PACKED_MUL_I32X4, X86_64_PACKED_MUL_I32X4_REG,
    X86_64_PACKED_NARROW_I16X8_TO_U8X4_SATURATING, X86_64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING,
    X86_64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING_REG,
    X86_64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING,
    X86_64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING_REG,
    X86_64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING,
    X86_64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING_REG, X86_64_PACKED_NEG_F32X4,
    X86_64_PACKED_NEG_F32X4_REG, X86_64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING,
    X86_64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING_REG, X86_64_PACKED_REDUCE_INT_REG,
    X86_64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4, X86_64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4_REG,
    X86_64_PACKED_ROUNDING_SHIFT_RIGHT_NARROW_I32X4_PAIR_TO_I16X8_REG,
    X86_64_PACKED_SANITIZE_TBL_INDICES_U8X16_REG, X86_64_PACKED_SATURATING_ADD_I8X16,
    X86_64_PACKED_SATURATING_ADD_I8X16_REG, X86_64_PACKED_SATURATING_ADD_I16X8,
    X86_64_PACKED_SATURATING_ADD_I16X8_REG, X86_64_PACKED_SATURATING_ADD_U8X16,
    X86_64_PACKED_SATURATING_ADD_U8X16_REG, X86_64_PACKED_SATURATING_ADD_U16X8,
    X86_64_PACKED_SATURATING_ADD_U16X8_REG, X86_64_PACKED_SATURATING_SUB_I8X16,
    X86_64_PACKED_SATURATING_SUB_I8X16_REG, X86_64_PACKED_SATURATING_SUB_I16X8,
    X86_64_PACKED_SATURATING_SUB_I16X8_REG, X86_64_PACKED_SATURATING_SUB_U8X16,
    X86_64_PACKED_SATURATING_SUB_U8X16_REG, X86_64_PACKED_SATURATING_SUB_U16X8,
    X86_64_PACKED_SATURATING_SUB_U16X8_REG, X86_64_PACKED_SDOT_ADD_I8X32_TO_I32X8_REG,
    X86_64_PACKED_SHIFT_LANES_I16X8_REG, X86_64_PACKED_SHIFT_LEFT_BYTES_U8X16,
    X86_64_PACKED_SHIFT_LEFT_BYTES_U8X16_REG, X86_64_PACKED_SHIFT_LEFT_I16X8,
    X86_64_PACKED_SHIFT_LEFT_I16X8_REG, X86_64_PACKED_SHIFT_LEFT_U32X4,
    X86_64_PACKED_SHIFT_LEFT_U32X4_REG, X86_64_PACKED_SHIFT_LEFT_U64X2,
    X86_64_PACKED_SHIFT_LEFT_U64X2_REG, X86_64_PACKED_SHIFT_RIGHT_BYTES_U8X16,
    X86_64_PACKED_SHIFT_RIGHT_BYTES_U8X16_REG, X86_64_PACKED_SHIFT_RIGHT_I16X8,
    X86_64_PACKED_SHIFT_RIGHT_I16X8_REG, X86_64_PACKED_SHIFT_RIGHT_I32X4,
    X86_64_PACKED_SHIFT_RIGHT_I32X4_REG, X86_64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8,
    X86_64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8_REG, X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4,
    X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4_REG, X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2,
    X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2_REG, X86_64_PACKED_SHUFFLE_GENERAL_I16X8,
    X86_64_PACKED_SHUFFLE_GENERAL_I16X8_REG, X86_64_PACKED_SHUFFLE_I16X8,
    X86_64_PACKED_SHUFFLE_I16X8_REG, X86_64_PACKED_SHUFFLE_U32X4, X86_64_PACKED_SHUFFLE_U32X4_REG,
    X86_64_PACKED_SPLAT_F32X8_REG, X86_64_PACKED_SQRT_F32X4, X86_64_PACKED_SQRT_F32X4_REG,
    X86_64_PACKED_SQRT_F64X2, X86_64_PACKED_SQRT_F64X2_REG, X86_64_PACKED_STORE_32,
    X86_64_PACKED_STORE_64, X86_64_PACKED_STORE_128, X86_64_PACKED_STORE_256,
    X86_64_PACKED_STORE32_INDEXED, X86_64_PACKED_SUB_F32X4, X86_64_PACKED_SUB_F32X4_REG,
    X86_64_PACKED_SUB_F32X8_REG, X86_64_PACKED_SUB_F64X2, X86_64_PACKED_SUB_F64X2_REG,
    X86_64_PACKED_SUB_I16X8, X86_64_PACKED_SUB_I16X8_REG, X86_64_PACKED_SUB_I32X4,
    X86_64_PACKED_SUB_I32X4_REG, X86_64_PACKED_SUB_U8X16, X86_64_PACKED_SUB_U8X16_REG,
    X86_64_PACKED_SUB_U64X2, X86_64_PACKED_SUB_U64X2_REG, X86_64_PACKED_TABLE_LOOKUP_2_U8X16,
    X86_64_PACKED_TABLE_LOOKUP_2_U8X16_REG, X86_64_PACKED_TBL_U8X16,
    X86_64_PACKED_TBL_U8X16_RAW_REG, X86_64_PACKED_TBL_U8X16_REG, X86_64_PACKED_TO_GPR64,
    X86_64_PACKED_UDOT_U8X16_TO_U32X4, X86_64_PACKED_UDOT_U8X16_TO_U32X4_REG,
    X86_64_PACKED_UNARY_256_CLOBBER_YMM0_3_REG, X86_64_PACKED_USDOT_ADD_U8_I8X32_TO_I32X8_REG,
    X86_64_PACKED_USDOT_ADD_U8_I8X64_TO_I32X16, X86_64_PACKED_WIDEN_DUP_U8X4_TO_I16X8,
    X86_64_PACKED_WIDEN_DUP_U8X4_TO_I16X8_REG, X86_64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4,
    X86_64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4_REG, X86_64_PACKED_WIDEN_I16X4_TO_I32X4,
    X86_64_PACKED_WIDEN_I16X4_TO_I32X4_REG, X86_64_PACKED_WIDEN_LOW_I16X8_TO_I32X4,
    X86_64_PACKED_WIDEN_LOW_I16X8_TO_I32X4_REG, X86_64_PACKED_WIDEN_U8X4_TO_I16X8,
    X86_64_PACKED_WIDEN_U8X8_TO_I16X8, X86_64_PACKED_WIDEN_U8X8_TO_I16X8_REG, X86_64_VZEROUPPER,
};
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

const NONE: PackedClobberSet = PackedClobberSet::None;
const RAX: PackedClobberSet = PackedClobberSet::Rax;
const XMM0: PackedClobberSet = PackedClobberSet::Xmm0;
const XMM01: PackedClobberSet = PackedClobberSet::Xmm01;
const XMM012: PackedClobberSet = PackedClobberSet::Xmm012;
const XMM0123: PackedClobberSet = PackedClobberSet::Xmm0123;
const XMM01234: PackedClobberSet = PackedClobberSet::Xmm01234;
const XMM012345: PackedClobberSet = PackedClobberSet::Xmm012345;
const XMM0123456: PackedClobberSet = PackedClobberSet::Xmm0123456;
const DEINTERLEAVE3_MEM_CLOBBERS: PackedClobberSet = PackedClobberSet::Deinterleave3Mem;
const DEINTERLEAVE3_REG_CLOBBERS: PackedClobberSet = PackedClobberSet::Deinterleave3Reg;
const INTERLEAVE3_REG_CLOBBERS: PackedClobberSet = PackedClobberSet::Interleave3Reg;
const YMM0123: PackedClobberSet = PackedClobberSet::Ymm0123;

#[derive(Clone, Copy)]
struct PackedLaneSpec {
    key: RegisterConstraintKey,
    operands: u16, // Total GPR64 operands in the lane; indices `inputs..operands` are early-clobber `Def`s.
    inputs: u16,   // Leading `Use` GPR64 operands (addresses/scalars) before any `Def` outputs.
    clobbers: PackedClobberSet,
}

const fn lane(
    key: RegisterConstraintKey,
    operands: u16,
    inputs: u16,
    clobbers: PackedClobberSet,
) -> PackedLaneSpec {
    PackedLaneSpec {
        key,
        operands,
        inputs,
        clobbers,
    }
}

const PACKED_LANE_SPECS: &[PackedLaneSpec] = &[
    lane(X86_64_PACKED_ADD_I16X8, 3, 3, XMM01),
    lane(X86_64_PACKED_SUB_I16X8, 3, 3, XMM01),
    lane(X86_64_PACKED_MUL_I16X8, 3, 3, XMM01),
    lane(X86_64_PACKED_SHUFFLE_I16X8, 3, 3, XMM01),
    lane(X86_64_PACKED_SHUFFLE_GENERAL_I16X8, 4, 3, XMM012),
    lane(X86_64_PACKED_SHIFT_RIGHT_I16X8, 2, 2, XMM0),
    lane(X86_64_PACKED_WIDEN_U8X8_TO_I16X8, 2, 2, XMM01),
    lane(X86_64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING, 2, 2, XMM0),
    lane(X86_64_PACKED_LOAD_I16X4_ZERO_EXTEND, 2, 2, XMM0),
    lane(X86_64_PACKED_WIDEN_U8X4_TO_I16X8, 2, 2, XMM01),
    lane(X86_64_PACKED_NARROW_I16X8_TO_U8X4_SATURATING, 2, 2, XMM0),
    lane(X86_64_PACKED_ADD_U8X16, 3, 3, XMM01),
    lane(X86_64_PACKED_MIN_I16X8, 3, 3, XMM01),
    lane(X86_64_PACKED_CMPGT_I16X8, 3, 3, XMM01),
    lane(X86_64_PACKED_BIT_AND_I16X8, 3, 3, XMM01),
    lane(X86_64_PACKED_BIT_ANDNOT_I16X8, 3, 3, XMM01),
    lane(X86_64_PACKED_ADD_F32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_WIDEN_I16X4_TO_I32X4, 2, 2, XMM0),
    lane(X86_64_PACKED_WIDEN_LOW_I16X8_TO_I32X4, 2, 2, XMM0),
    lane(X86_64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4, 2, 2, XMM0),
    lane(X86_64_PACKED_WIDEN_DUP_U8X4_TO_I16X8, 2, 2, XMM0),
    lane(X86_64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING, 2, 2, XMM0),
    lane(
        X86_64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING,
        3,
        3,
        XMM01,
    ),
    lane(
        X86_64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING,
        3,
        3,
        XMM01,
    ),
    lane(X86_64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4, 2, 2, XMM01),
    lane(X86_64_PACKED_UDOT_U8X16_TO_U32X4, 3, 3, XMM01234),
    lane(X86_64_PACKED_TBL_U8X16, 3, 3, XMM01),
    lane(X86_64_PACKED_ALIGN_RIGHT_BYTES_U8X16, 3, 3, XMM01),
    lane(X86_64_PACKED_CMPEQ_U8X16, 3, 3, XMM01),
    lane(X86_64_PACKED_SUB_U8X16, 3, 3, XMM01),
    lane(X86_64_PACKED_MIN_U8X16, 3, 3, XMM01),
    lane(X86_64_PACKED_MAX_U8X16, 3, 3, XMM01),
    lane(X86_64_PACKED_CMPEQ_U32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_CMPGT_I32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_DIV_F32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_ADD_F64X2, 3, 3, XMM01),
    lane(X86_64_PACKED_SUB_F64X2, 3, 3, XMM01),
    lane(X86_64_PACKED_MUL_F64X2, 3, 3, XMM01),
    lane(X86_64_PACKED_DIV_F64X2, 3, 3, XMM01),
    lane(X86_64_PACKED_MIN_F32X4, 3, 3, XMM0123),
    lane(X86_64_PACKED_MAX_F32X4, 3, 3, XMM0123),
    lane(X86_64_PACKED_MIN_F64X2, 3, 3, XMM0123),
    lane(X86_64_PACKED_MAX_F64X2, 3, 3, XMM0123),
    lane(X86_64_PACKED_CMPEQ_F32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_CMPLT_F32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_CMPLE_F32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_CMPEQ_F64X2, 3, 3, XMM01),
    lane(X86_64_PACKED_CMPLT_F64X2, 3, 3, XMM01),
    lane(X86_64_PACKED_CMPLE_F64X2, 3, 3, XMM01),
    lane(X86_64_PACKED_MUL_HIGH_I16X8, 3, 3, XMM01),
    lane(X86_64_PACKED_ADD_U64X2, 3, 3, XMM01),
    lane(X86_64_PACKED_SUB_U64X2, 3, 3, XMM01),
    lane(X86_64_PACKED_MAX_I16X8, 3, 3, XMM01),
    lane(X86_64_PACKED_CMPEQ_I16X8, 3, 3, XMM01),
    lane(X86_64_PACKED_SATURATING_ADD_U8X16, 3, 3, XMM01),
    lane(X86_64_PACKED_SATURATING_SUB_U8X16, 3, 3, XMM01),
    lane(X86_64_PACKED_SATURATING_ADD_I8X16, 3, 3, XMM01),
    lane(X86_64_PACKED_SATURATING_SUB_I8X16, 3, 3, XMM01),
    lane(X86_64_PACKED_SATURATING_ADD_I16X8, 3, 3, XMM01),
    lane(X86_64_PACKED_SATURATING_SUB_I16X8, 3, 3, XMM01),
    lane(X86_64_PACKED_SATURATING_ADD_U16X8, 3, 3, XMM01),
    lane(X86_64_PACKED_SATURATING_SUB_U16X8, 3, 3, XMM01),
    lane(X86_64_PACKED_MIN_I8X16, 3, 3, XMM01),
    lane(X86_64_PACKED_MAX_I8X16, 3, 3, XMM01),
    lane(X86_64_PACKED_MIN_U16X8, 3, 3, XMM01),
    lane(X86_64_PACKED_MAX_U16X8, 3, 3, XMM01),
    lane(X86_64_PACKED_MIN_I32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_MAX_I32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_MIN_U32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_MAX_U32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_AVG_U8X16, 3, 3, XMM01),
    lane(X86_64_PACKED_AVG_U16X8, 3, 3, XMM01),
    lane(X86_64_PACKED_MUL_HIGH_U16X8, 3, 3, XMM01),
    lane(X86_64_PACKED_MUL_ADD_WORDS_TO_I32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_CMPEQ_U64X2, 3, 3, XMM01),
    lane(X86_64_PACKED_CMPGT_I64X2, 3, 3, XMM01),
    lane(X86_64_PACKED_CMPGT_I8X16, 3, 3, XMM01),
    lane(X86_64_PACKED_BIT_AND_U8X16, 3, 3, XMM01),
    lane(X86_64_PACKED_MOVEMASK_U8X16, 3, 2, XMM0),
    lane(X86_64_PACKED_MOVEMASK_U32X4, 3, 2, XMM0),
    lane(X86_64_PACKED_MOVEMASK_U64X2, 3, 2, XMM0),
    lane(X86_64_PACKED_SHIFT_LEFT_U32X4, 2, 2, XMM0),
    lane(X86_64_PACKED_SHIFT_RIGHT_I32X4, 2, 2, XMM0),
    lane(X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4, 2, 2, XMM0),
    lane(X86_64_PACKED_SHIFT_LEFT_I16X8, 2, 2, XMM0),
    lane(X86_64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8, 2, 2, XMM0),
    lane(X86_64_PACKED_SHIFT_LEFT_U64X2, 2, 2, XMM0),
    lane(X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2, 2, 2, XMM0),
    lane(X86_64_PACKED_SHIFT_LEFT_BYTES_U8X16, 2, 2, XMM0),
    lane(X86_64_PACKED_SHIFT_RIGHT_BYTES_U8X16, 2, 2, XMM0),
    lane(X86_64_PACKED_SHUFFLE_U32X4, 2, 2, XMM0),
    lane(X86_64_PACKED_BIT_AND_U32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_BIT_ANDNOT_U32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_MUL_I32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_SUB_I32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_BIT_XOR_U64X2, 3, 3, XMM01),
    lane(X86_64_PACKED_CLMUL_STEP_U64X2, 3, 3, XMM012),
    lane(
        super::operation_keys::X86_64_PACKED_AES_ENCRYPT_ROUND,
        3,
        3,
        XMM01,
    ),
    lane(
        super::operation_keys::X86_64_PACKED_AES_ENCRYPT_LAST_ROUND,
        3,
        3,
        XMM01,
    ),
    lane(
        super::operation_keys::X86_64_PACKED_AES_DECRYPT_ROUND,
        3,
        3,
        XMM01,
    ),
    lane(
        super::operation_keys::X86_64_PACKED_AES_DECRYPT_LAST_ROUND,
        3,
        3,
        XMM01,
    ),
    lane(
        super::operation_keys::X86_64_PACKED_SHA256_MESSAGE1,
        3,
        3,
        XMM01,
    ),
    lane(
        super::operation_keys::X86_64_PACKED_SHA256_MESSAGE2,
        3,
        3,
        XMM01,
    ),
    lane(
        super::operation_keys::X86_64_PACKED_SHA256_ROUNDS2,
        4,
        4,
        XMM012,
    ),
    lane(X86_64_PACKED_BIT_XOR_U32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_ABS_DIFF_I16X8, 3, 3, XMM012),
    lane(X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8, 3, 3, XMM012),
    lane(X86_64_PACKED_BIT_OR_U8X16, 3, 3, XMM01),
    lane(X86_64_PACKED_BIT_OR_U32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_ADD_U32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_SUB_F32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_MUL_F32X4, 3, 3, XMM01),
    lane(X86_64_PACKED_FMA_F32X4, 4, 4, XMM012),
    lane(X86_64_PACKED_FMA_F64X2, 4, 4, XMM012),
    lane(X86_64_PACKED_BIT_SELECT_F32X4, 4, 4, XMM012),
    lane(X86_64_PACKED_NEG_F32X4, 2, 2, XMM01),
    lane(X86_64_PACKED_TABLE_LOOKUP_2_U8X16, 4, 4, XMM012345),
    lane(X86_64_PACKED_DOT_ADD_U8X16_TO_U32X4, 4, 4, XMM012345),
    lane(X86_64_PACKED_ABS_I16X8, 2, 2, XMM0),
    lane(X86_64_PACKED_ABS_I8X16, 2, 2, XMM0),
    lane(X86_64_PACKED_ABS_I32X4, 2, 2, XMM0),
    lane(X86_64_PACKED_SQRT_F32X4, 2, 2, XMM0),
    lane(X86_64_PACKED_CONVERT_I32X4_TO_F32X4, 2, 2, XMM0),
    lane(
        X86_64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING,
        2,
        2,
        XMM0123,
    ),
    lane(X86_64_PACKED_SQRT_F64X2, 2, 2, XMM0),
    lane(X86_64_PACKED_CONCAT_U8X8, 3, 3, XMM01),
    lane(
        X86_64_PACKED_DEINTERLEAVE3_U8X16,
        2,
        2,
        DEINTERLEAVE3_MEM_CLOBBERS,
    ),
    lane(
        X86_64_PACKED_INTERLEAVE3_U8X16,
        2,
        2,
        DEINTERLEAVE3_MEM_CLOBBERS,
    ),
    lane(X86_64_PACKED_DEINTERLEAVE4_U8X16, 2, 2, XMM012345),
    lane(X86_64_PACKED_INTERLEAVE4_U8X16, 2, 2, XMM012345),
    lane(X86_64_PACKED_INTERLEAVE4_U8X8, 2, 2, XMM012345),
];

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

const fn reg(
    key: RegisterConstraintKey,
    shape: PackedRegShape,
    clobbers: PackedClobberSet,
) -> PackedRegSpec {
    PackedRegSpec {
        key,
        shape,
        clobbers,
    }
}

const PACKED_REG_SPECS: &[PackedRegSpec] = &[
    reg(X86_64_PACKED_LOAD_128, PackedRegShape::GprToVec128, NONE),
    reg(
        X86_64_PACKED_STORE_128,
        PackedRegShape::GprVec128Store,
        NONE,
    ),
    reg(
        X86_64_PACKED_LOAD_64_ZERO_EXTEND,
        PackedRegShape::GprToVec128,
        NONE,
    ),
    reg(X86_64_PACKED_STORE_64, PackedRegShape::GprVec128Store, NONE),
    reg(
        X86_64_PACKED_LOAD_32_ZERO_EXTEND,
        PackedRegShape::GprToVec128,
        NONE,
    ),
    reg(X86_64_PACKED_STORE_32, PackedRegShape::GprVec128Store, NONE),
    reg(
        X86_64_PACKED_MATERIALIZE_ZERO,
        PackedRegShape::Vec128Zero,
        NONE,
    ),
    reg(
        X86_64_PACKED_FROM_GPR64_ZERO_EXTEND,
        PackedRegShape::GprToVec128,
        NONE,
    ),
    reg(
        X86_64_PACKED_BROADCAST_GPR,
        PackedRegShape::GprToVec128,
        NONE,
    ),
    reg(X86_64_PACKED_TO_GPR64, PackedRegShape::Vec128ToGpr, NONE),
    reg(
        X86_64_PACKED_HIGH_TO_GPR64,
        PackedRegShape::Vec128ToGpr,
        NONE,
    ),
    reg(
        X86_64_PACKED_MOVEMASK_U8X16_REG,
        PackedRegShape::Vec128ToGpr,
        NONE,
    ),
    reg(
        X86_64_PACKED_MOVEMASK_U8X32_REG,
        PackedRegShape::Vec256ToGpr,
        NONE,
    ),
    reg(
        X86_64_PACKED_MOVEMASK_U32X4_REG,
        PackedRegShape::Vec128ToGpr,
        NONE,
    ),
    reg(
        X86_64_PACKED_MOVEMASK_U64X2_REG,
        PackedRegShape::Vec128ToGpr,
        NONE,
    ),
    reg(
        X86_64_PACKED_FROM_GPR64_PAIR,
        PackedRegShape::GprPairToVec(VECTOR128),
        NONE,
    ),
    reg(
        X86_64_PACKED_ADD_I16X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SUB_I16X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MUL_I16X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SHIFT_RIGHT_I16X8_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SHUFFLE_I16X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_WIDEN_U8X8_TO_I16X8_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_ADD_U8X16_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MIN_I16X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_CMPGT_I16X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_BIT_AND_I16X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_BIT_ANDNOT_I16X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_ABS_I16X8_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_ABS_I8X16_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_ABS_I32X4_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SQRT_F32X4_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SQRT_F64X2_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_CONVERT_I32X4_TO_F32X4_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING_REG,
        PackedRegShape::Vec128Unary,
        XMM0123,
    ),
    reg(
        X86_64_PACKED_ADD_F32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_WIDEN_I16X4_TO_I32X4_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_WIDEN_LOW_I16X8_TO_I32X4_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_WIDEN_DUP_U8X4_TO_I16X8_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING_REG,
        PackedRegShape::Vec128UnaryEarlyDef,
        NONE,
    ),
    reg(
        X86_64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_ROUNDING_SHIFT_RIGHT_NARROW_I32X4_PAIR_TO_I16X8_REG,
        PackedRegShape::Vec128Binary,
        XMM01,
    ),
    reg(
        X86_64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_TBL_U8X16_REG,
        PackedRegShape::Vec128BinaryEarlyDef,
        NONE,
    ),
    reg(
        X86_64_PACKED_SANITIZE_TBL_INDICES_U8X16_REG,
        PackedRegShape::Vec128UnaryEarlyDef,
        NONE,
    ),
    reg(
        X86_64_PACKED_TBL_U8X16_RAW_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_LOAD32_INDEXED,
        PackedRegShape::GprPairToVec(VECTOR128),
        NONE,
    ),
    reg(
        X86_64_PACKED_STORE32_INDEXED,
        PackedRegShape::GprPairVecStore(VECTOR128),
        NONE,
    ),
    reg(
        X86_64_PACKED_CMPEQ_U8X16_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SUB_U8X16_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MIN_U8X16_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MAX_U8X16_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_CMPEQ_U32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_CMPGT_I32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_DIV_F32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_ADD_F64X2_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SUB_F64X2_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MUL_F64X2_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_DIV_F64X2_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MIN_F32X4_REG,
        PackedRegShape::Vec128Binary,
        XMM0123,
    ),
    reg(
        X86_64_PACKED_MAX_F32X4_REG,
        PackedRegShape::Vec128Binary,
        XMM0123,
    ),
    reg(
        X86_64_PACKED_MIN_F64X2_REG,
        PackedRegShape::Vec128Binary,
        XMM0123,
    ),
    reg(
        X86_64_PACKED_MAX_F64X2_REG,
        PackedRegShape::Vec128Binary,
        XMM0123,
    ),
    reg(
        X86_64_PACKED_NEG_F32X4_REG,
        PackedRegShape::Vec128Unary,
        XMM01,
    ),
    reg(
        X86_64_PACKED_BIT_SELECT_F32X4_REG,
        PackedRegShape::Vec128Ternary,
        XMM01,
    ),
    reg(
        X86_64_PACKED_CMPEQ_F32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_CMPLT_F32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_CMPLE_F32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_CMPEQ_F64X2_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_CMPLT_F64X2_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_CMPLE_F64X2_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MUL_HIGH_I16X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_ADD_U64X2_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SUB_U64X2_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MAX_I16X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_CMPEQ_I16X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SATURATING_ADD_U8X16_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SATURATING_SUB_U8X16_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SATURATING_ADD_I8X16_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SATURATING_SUB_I8X16_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SATURATING_ADD_I16X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SATURATING_SUB_I16X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SATURATING_ADD_U16X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SATURATING_SUB_U16X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MIN_I8X16_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MAX_I8X16_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MIN_U16X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MAX_U16X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MIN_I32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MAX_I32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MIN_U32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MAX_U32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_AVG_U8X16_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_AVG_U16X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MUL_HIGH_U16X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MUL_ADD_WORDS_TO_I32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_CMPEQ_U64X2_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_CMPGT_I64X2_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_CMPGT_I8X16_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_BIT_AND_U8X16_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SHIFT_LEFT_U32X4_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SHIFT_LEFT_I16X8_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SHIFT_LEFT_U64X2_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SHIFT_LEFT_BYTES_U8X16_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SHIFT_RIGHT_BYTES_U8X16_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SHUFFLE_U32X4_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SHIFT_RIGHT_I32X4_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_BIT_AND_U32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_BIT_ANDNOT_U32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MUL_I32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SUB_I32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_BIT_XOR_U64X2_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_BIT_XOR_U32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_BIT_OR_U8X16_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_ALIGN_RIGHT_BYTES_U8X16_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_BIT_OR_U32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_ADD_U32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SUB_F32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MUL_F32X4_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_FMA_F32X4_REG,
        PackedRegShape::Vec128Ternary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MUL_ADD_I16X8_REG,
        PackedRegShape::Vec128Ternary,
        XMM0123,
    ),
    reg(
        X86_64_PACKED_FMA_F64X2_REG,
        PackedRegShape::Vec128Ternary,
        NONE,
    ),
    reg(
        X86_64_PACKED_COPY_128_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_CONCAT_U8X8_REG,
        PackedRegShape::Vec128Binary,
        NONE,
    ),
    reg(
        crate::X86_64_PACKED_INSERT_HIGH_256_OF_512_REG,
        PackedRegShape::Vec256PairToVec512,
        NONE,
    ),
    reg(
        crate::X86_64_PACKED_EXTRACT_256_OF_512_REG,
        PackedRegShape::Vec512ToVec256,
        NONE,
    ),
    reg(
        crate::X86_64_PACKED_WIDEN_U8X32_TO_I16X32_REG,
        PackedRegShape::Vec256ToVec512,
        NONE,
    ),
    reg(X86_64_PACKED_LOAD_512, PackedRegShape::LoadVector512, NONE),
    reg(
        X86_64_PACKED_STORE_512,
        PackedRegShape::StoreVector512,
        NONE,
    ),
    reg(
        X86_64_PACKED_COPY_512_REG,
        PackedRegShape::CopyVector512,
        NONE,
    ),
    reg(
        X86_64_PACKED_ADD_F32X16,
        PackedRegShape::BinaryVector512,
        NONE,
    ),
    reg(
        X86_64_PACKED_MUL_F32X16,
        PackedRegShape::BinaryVector512,
        NONE,
    ),
    reg(
        X86_64_PACKED_FMA_F32X16,
        PackedRegShape::AccumulateVector512,
        NONE,
    ),
    reg(
        X86_64_PACKED_USDOT_ADD_U8_I8X64_TO_I32X16,
        PackedRegShape::AccumulateVector512,
        NONE,
    ),
    reg(
        X86_64_PACKED_LOAD_256_INDEXED,
        PackedRegShape::GprPairToVec(VECTOR256),
        NONE,
    ),
    reg(
        X86_64_PACKED_STORE_256_INDEXED,
        PackedRegShape::GprPairVecStore(VECTOR256),
        NONE,
    ),
    reg(X86_64_PACKED_LOAD_256, PackedRegShape::GprToVec256, NONE),
    reg(
        X86_64_PACKED_STORE_256,
        PackedRegShape::GprVec256Store,
        NONE,
    ),
    reg(
        X86_64_PACKED_MATERIALIZE_ZERO_256,
        PackedRegShape::Vec256Zero,
        NONE,
    ),
    reg(
        X86_64_PACKED_MATERIALIZE_ZERO_512,
        PackedRegShape::Vec512Zero,
        NONE,
    ),
    reg(
        X86_64_PACKED_COPY_256_REG,
        PackedRegShape::Vec256Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SPLAT_F32X8_REG,
        PackedRegShape::Vec128ToVec256,
        NONE,
    ),
    reg(
        X86_64_PACKED_INSERT_HIGH_128_OF_256_REG,
        PackedRegShape::Vec128PairToVec256,
        NONE,
    ),
    reg(
        X86_64_PACKED_ADD_F32X8_REG,
        PackedRegShape::Vec256Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SUB_F32X8_REG,
        PackedRegShape::Vec256Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_MUL_F32X8_REG,
        PackedRegShape::Vec256Binary,
        NONE,
    ),
    reg(
        X86_64_PACKED_FMA_F32X8_REG,
        PackedRegShape::Vec256Ternary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SDOT_ADD_I8X32_TO_I32X8_REG,
        PackedRegShape::Vec256Dot,
        NONE,
    ),
    reg(
        X86_64_PACKED_AVX_VNNI_DOT_ADD_U8_I8X32_REG,
        PackedRegShape::Vec256DotTiedAccumulator,
        NONE,
    ),
    reg(
        X86_64_PACKED_USDOT_ADD_U8_I8X32_TO_I32X8_REG,
        PackedRegShape::Vec256Dot,
        NONE,
    ),
    reg(
        X86_64_PACKED_CONVERT_F16X8_TO_F32X8_REG,
        PackedRegShape::Vec128ToVec256,
        NONE,
    ),
    reg(
        X86_64_PACKED_CONVERT_F32X8_TO_F16X8_REG,
        PackedRegShape::Vec256ToVec128,
        NONE,
    ),
    reg(
        X86_64_PACKED_HSUM_F32X8_TO_F32_REG,
        PackedRegShape::Vec256ToVec128,
        XMM01,
    ),
    reg(
        X86_64_PACKED_BINARY_256_CLOBBER_YMM0_3_REG,
        PackedRegShape::Vec256Binary,
        YMM0123,
    ),
    reg(
        X86_64_PACKED_UNARY_256_CLOBBER_YMM0_3_REG,
        PackedRegShape::Vec256Unary,
        YMM0123,
    ),
    reg(
        X86_64_PACKED_EXTRACT_128_OF_256_REG,
        PackedRegShape::Vec256ToVec128,
        NONE,
    ),
    reg(
        X86_64_PACKED_ABS_DIFF_I16X8_REG,
        PackedRegShape::Vec128Binary,
        XMM0123,
    ),
    reg(
        X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8_REG,
        PackedRegShape::Vec128Binary,
        XMM0123,
    ),
    reg(
        X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X16_REG,
        PackedRegShape::Vec256Binary,
        YMM0123,
    ),
    reg(
        X86_64_PACKED_UDOT_U8X16_TO_U32X4_REG,
        PackedRegShape::Vec128Binary,
        XMM01234,
    ),
    // The first product stays in the result while the second uses a scratch XMM.
    reg(
        X86_64_PACKED_CLMUL_STEP_U64X2_REG,
        PackedRegShape::Vec128BinaryEarlyDef,
        XMM01,
    ),
    // XMM0 holds the discarded bit while XMM1 holds the signed quotient.
    reg(
        X86_64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4_REG,
        PackedRegShape::Vec128Unary,
        XMM01,
    ),
    reg(
        X86_64_PACKED_BIT_SELECT_I16X8_REG,
        PackedRegShape::Vec128Ternary,
        XMM01234,
    ),
    reg(
        X86_64_PACKED_CLMUL_XOR_U64X2_REG,
        PackedRegShape::Vec128Ternary,
        XMM012345,
    ),
    reg(
        X86_64_PACKED_TABLE_LOOKUP_2_U8X16_REG,
        PackedRegShape::Vec128Ternary,
        XMM012345,
    ),
    reg(
        X86_64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG,
        PackedRegShape::Vec128Ternary,
        XMM012345,
    ),
    reg(
        X86_64_PACKED_REDUCE_INT_REG,
        PackedRegShape::Vec128ToGpr,
        XMM0123,
    ),
    reg(
        X86_64_PACKED_SHIFT_LANES_I16X8_REG,
        PackedRegShape::Vec128Binary,
        XMM012345,
    ),
    reg(
        super::X86_64_PACKED_BINARY_128_TIED_LEFT_REG,
        PackedRegShape::Vec128BinaryTiedLeft,
        NONE,
    ),
    reg(
        super::X86_64_PACKED_NARROW_I32X4_TO_I16X4_WRAPPING_REG,
        PackedRegShape::Vec128Unary,
        NONE,
    ),
    reg(
        X86_64_PACKED_SHUFFLE_GENERAL_I16X8_REG,
        PackedRegShape::Vec128BinaryEarlyDef,
        RAX,
    ),
    reg(
        X86_64_PACKED_DEINTERLEAVE3_U8X16_MEM_TO_REGS,
        PackedRegShape::Deinterleave3MemToRegs,
        DEINTERLEAVE3_REG_CLOBBERS,
    ),
    reg(
        X86_64_PACKED_DEINTERLEAVE4_U8X16_MEM_TO_REGS,
        PackedRegShape::Deinterleave4MemToRegs,
        XMM012345,
    ),
    reg(
        X86_64_PACKED_INTERLEAVE3_U8X16_REGS_TO_MEM,
        PackedRegShape::Interleave3RegsToMem,
        INTERLEAVE3_REG_CLOBBERS,
    ),
    reg(
        X86_64_PACKED_INTERLEAVE4_U8X16_REGS_TO_MEM,
        PackedRegShape::Interleave4RegsToMem,
        XMM0123456,
    ),
    reg(
        X86_64_PACKED_INTERLEAVE4_U8X8_REGS_TO_MEM,
        PackedRegShape::Interleave4RegsToMem,
        XMM0123456,
    ),
];

fn allocatable(operand: u16, access: Access, class: RegisterClassId) -> RegisterOperandConstraint {
    RegisterOperandConstraint::allocatable(operand, access, class)
}

fn shape_operands(shape: PackedRegShape) -> Vec<RegisterOperandConstraint> {
    match shape {
        PackedRegShape::Vec128Zero => vec![allocatable(0, Access::Def, VECTOR128)],
        PackedRegShape::Vec256Zero => vec![allocatable(0, Access::Def, VECTOR256)],
        PackedRegShape::Vec512Zero => vec![allocatable(0, Access::Def, VECTOR512)],
        PackedRegShape::Vec128Unary => vec![
            allocatable(0, Access::Use, VECTOR128),
            allocatable(1, Access::Def, VECTOR128),
        ],
        PackedRegShape::Vec128UnaryEarlyDef => vec![
            allocatable(0, Access::Use, VECTOR128),
            super::early_clobber(allocatable(1, Access::Def, VECTOR128)),
        ],
        PackedRegShape::Vec128Binary => vec![
            allocatable(0, Access::Use, VECTOR128),
            allocatable(1, Access::Use, VECTOR128),
            allocatable(2, Access::Def, VECTOR128),
        ],
        PackedRegShape::Vec128BinaryTiedLeft => vec![
            allocatable(0, Access::Use, VECTOR128),
            allocatable(1, Access::Use, VECTOR128),
            RegisterOperandConstraint {
                tied_to: Some(0),
                ..allocatable(2, Access::Def, VECTOR128)
            },
        ],
        PackedRegShape::Vec128BinaryEarlyDef => vec![
            allocatable(0, Access::Use, VECTOR128),
            allocatable(1, Access::Use, VECTOR128),
            super::early_clobber(allocatable(2, Access::Def, VECTOR128)),
        ],
        PackedRegShape::Vec128Ternary => vec![
            allocatable(0, Access::Use, VECTOR128),
            allocatable(1, Access::Use, VECTOR128),
            allocatable(2, Access::Use, VECTOR128),
            allocatable(3, Access::Def, VECTOR128),
        ],
        PackedRegShape::GprToVec128 => vec![
            allocatable(0, Access::Use, GPR64),
            allocatable(1, Access::Def, VECTOR128),
        ],
        PackedRegShape::GprVec128Store => vec![
            allocatable(0, Access::Use, GPR64),
            allocatable(1, Access::Use, VECTOR128),
        ],
        PackedRegShape::Vec128ToGpr => vec![
            allocatable(0, Access::Use, VECTOR128),
            allocatable(1, Access::Def, GPR64),
        ],
        PackedRegShape::Vec256ToGpr => vec![
            allocatable(0, Access::Use, VECTOR256),
            allocatable(1, Access::Def, GPR64),
        ],
        PackedRegShape::GprPairToVec(class) => vec![
            allocatable(0, Access::Use, GPR64),
            allocatable(1, Access::Use, GPR64),
            allocatable(2, Access::Def, class),
        ],
        PackedRegShape::GprPairVecStore(class) => vec![
            allocatable(0, Access::Use, GPR64),
            allocatable(1, Access::Use, GPR64),
            allocatable(2, Access::Use, class),
        ],
        PackedRegShape::LoadVector512 => vec![
            allocatable(0, Access::Use, GPR64),
            allocatable(1, Access::Def, VECTOR512),
        ],
        PackedRegShape::StoreVector512 => vec![
            allocatable(0, Access::Use, GPR64),
            allocatable(1, Access::Use, VECTOR512),
        ],
        PackedRegShape::Vec256PairToVec512 => vec![
            allocatable(0, Access::Use, VECTOR256),
            allocatable(1, Access::Use, VECTOR256),
            allocatable(2, Access::Def, VECTOR512),
        ],
        PackedRegShape::Vec512ToVec256 => vec![
            allocatable(0, Access::Use, VECTOR512),
            allocatable(1, Access::Def, VECTOR256),
        ],
        PackedRegShape::Vec256ToVec512 => vec![
            allocatable(0, Access::Use, VECTOR256),
            allocatable(1, Access::Def, VECTOR512),
        ],
        PackedRegShape::CopyVector512 => vec![
            allocatable(0, Access::Use, VECTOR512),
            allocatable(1, Access::Def, VECTOR512),
        ],
        PackedRegShape::BinaryVector512 => vec![
            allocatable(0, Access::Use, VECTOR512),
            allocatable(1, Access::Use, VECTOR512),
            allocatable(2, Access::Def, VECTOR512),
        ],
        PackedRegShape::AccumulateVector512 => vec![
            allocatable(0, Access::Use, VECTOR512),
            allocatable(1, Access::Use, VECTOR512),
            allocatable(2, Access::Use, VECTOR512),
            RegisterOperandConstraint {
                tied_to: Some(2),
                ..allocatable(3, Access::Def, VECTOR512)
            },
        ],
        PackedRegShape::GprToVec256 => vec![
            allocatable(0, Access::Use, GPR64),
            allocatable(1, Access::Def, VECTOR256),
        ],
        PackedRegShape::GprVec256Store => vec![
            allocatable(0, Access::Use, GPR64),
            allocatable(1, Access::Use, VECTOR256),
        ],
        PackedRegShape::Vec256Unary => vec![
            allocatable(0, Access::Use, VECTOR256),
            allocatable(1, Access::Def, VECTOR256),
        ],
        PackedRegShape::Vec256Binary => vec![
            allocatable(0, Access::Use, VECTOR256),
            allocatable(1, Access::Use, VECTOR256),
            allocatable(2, Access::Def, VECTOR256),
        ],
        PackedRegShape::Vec256Ternary => vec![
            allocatable(0, Access::Use, VECTOR256),
            allocatable(1, Access::Use, VECTOR256),
            allocatable(2, Access::Use, VECTOR256),
            allocatable(3, Access::Def, VECTOR256),
        ],
        PackedRegShape::Vec256DotTiedAccumulator => vec![
            allocatable(0, Access::Use, VECTOR256),
            allocatable(1, Access::Use, VECTOR256),
            allocatable(2, Access::Use, VECTOR256),
            RegisterOperandConstraint {
                tied_to: Some(2),
                ..allocatable(3, Access::Def, VECTOR256)
            },
        ],
        PackedRegShape::Vec256Dot => vec![
            allocatable(0, Access::Use, VECTOR256),
            allocatable(1, Access::Use, VECTOR256),
            allocatable(2, Access::Use, VECTOR256),
            super::early_clobber(allocatable(3, Access::Def, VECTOR256)),
            super::early_clobber(allocatable(4, Access::Def, VECTOR256)),
            super::early_clobber(allocatable(5, Access::Def, VECTOR256)),
        ],
        PackedRegShape::Vec128ToVec256 => vec![
            allocatable(0, Access::Use, VECTOR128),
            allocatable(1, Access::Def, VECTOR256),
        ],
        PackedRegShape::Vec128PairToVec256 => vec![
            allocatable(0, Access::Use, VECTOR128),
            allocatable(1, Access::Use, VECTOR128),
            allocatable(2, Access::Def, VECTOR256),
        ],
        PackedRegShape::Vec256ToVec128 => vec![
            allocatable(0, Access::Use, VECTOR256),
            allocatable(1, Access::Def, VECTOR128),
        ],
        PackedRegShape::Deinterleave3MemToRegs => vec![
            allocatable(0, Access::Use, GPR64),
            super::early_clobber(allocatable(1, Access::Def, VECTOR128)),
            super::early_clobber(allocatable(2, Access::Def, VECTOR128)),
            super::early_clobber(allocatable(3, Access::Def, VECTOR128)),
        ],
        PackedRegShape::Deinterleave4MemToRegs => vec![
            allocatable(0, Access::Use, GPR64),
            super::early_clobber(allocatable(1, Access::Def, VECTOR128)),
            super::early_clobber(allocatable(2, Access::Def, VECTOR128)),
            super::early_clobber(allocatable(3, Access::Def, VECTOR128)),
            super::early_clobber(allocatable(4, Access::Def, VECTOR128)),
        ],
        PackedRegShape::Interleave3RegsToMem => vec![
            allocatable(0, Access::Use, GPR64),
            allocatable(1, Access::Use, VECTOR128),
            allocatable(2, Access::Use, VECTOR128),
            allocatable(3, Access::Use, VECTOR128),
        ],
        PackedRegShape::Interleave4RegsToMem => vec![
            allocatable(0, Access::Use, GPR64),
            allocatable(1, Access::Use, VECTOR128),
            allocatable(2, Access::Use, VECTOR128),
            allocatable(3, Access::Use, VECTOR128),
            allocatable(4, Access::Use, VECTOR128),
        ],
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
    for &spec in PACKED_LANE_SPECS {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key: spec.key,
            operands: super::operand_lane(spec.operands, spec.inputs),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: clobber_sets[spec.clobbers as usize].clone(),
        });
    }
    for &spec in PACKED_REG_SPECS {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key: spec.key,
            operands: shape_operands(spec.shape),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: clobber_sets[spec.clobbers as usize].clone(),
        });
    }
    // `vzeroupper` zeroes bits 128..511 of `zmm0..zmm15`, so we clobber
    // `ymm_high_units` and keep live 128-bit `xmm` values intact.
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: X86_64_VZEROUPPER,
        operands: Vec::new(),
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: super::ymm_high_units(),
    });
}
