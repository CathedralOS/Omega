// Lowering for `PackedIntegerBinaryOperation` and `PackedIntegerTernaryOperation`.

use super::sequence_emitters::*;
use super::*;

const UNPACK_LOW_BYTES: [u8; 16] = [0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23];
const UNPACK_HIGH_BYTES: [u8; 16] = [8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31];
const UNPACK_LOW_WORDS: [u8; 16] = [0, 1, 16, 17, 2, 3, 18, 19, 4, 5, 20, 21, 6, 7, 22, 23];
const UNPACK_HIGH_WORDS: [u8; 16] = [8, 9, 24, 25, 10, 11, 26, 27, 12, 13, 28, 29, 14, 15, 30, 31];
const UNPACK_LOW_DWORDS: [u8; 16] = [0, 1, 2, 3, 16, 17, 18, 19, 4, 5, 6, 7, 20, 21, 22, 23];
const UNPACK_HIGH_DWORDS: [u8; 16] = [8, 9, 10, 11, 24, 25, 26, 27, 12, 13, 14, 15, 28, 29, 30, 31];
const UNPACK_LOW_QWORDS: [u8; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23];
const UNPACK_HIGH_QWORDS: [u8; 16] = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31];

enum BinaryPlan {
    UnsupportedRound,
    ChunkedBinop {
        subop: u32,
        byte_count: u64,
    },
    /// `!left & right == v128.andnot(right, left)` (operands swapped).
    BitAndNot {
        byte_count: u64,
    },
    ChunkedShuffle {
        mask: [u8; 16],
        byte_count: u64,
    },
    AlignRightBytes {
        count: u8,
        byte_count: u64,
    },
    AbsDiffI16 {
        byte_count: u64,
    },
    MulHighI16 {
        signed: bool,
        byte_count: u64,
    },
    WidenBinopU8 {
        load_64_zero: bool,
        extend_subop: u32,
        combine_subop: u32,
    },
    MulAddBytesSaturating {
        byte_count: u64,
    },
    PackOrNarrowPair256 {
        subop: u32,
    },
    ConcatPair256,
    BroadcastPairI16x4ToI16x16,
    ConcatU8x8,
    AvgU8x8,
    ShuffleI16x8 {
        lanes: [u8; 8],
    },
    ShuffleBytesU8x32,
    UdotU8x16ToU32x4,
    ClmulProductU64x2 {
        lanes: u8,
    },
    ClmulStepU64x2,
    PermuteVarI32x8,
    Permute2x128I16x16 {
        imm: u8,
    },
    SubHalvingU16x8,
    ShiftLanes16x8 {
        signed: bool,
    },
}

fn classify_binary(operation: PackedIntegerBinaryOperation) -> BinaryPlan {
    use BinaryPlan as Plan;
    use PackedIntegerBinaryOperation as Op;

    match operation {
        Op::AesEncryptRound
        | Op::AesEncryptLastRound
        | Op::AesDecryptRound
        | Op::AesDecryptLastRound
        | Op::AesEncryptAfterKey
        | Op::AesDecryptAfterKey
        | Op::Sha256Message1
        | Op::Sha256Message2
        | Op::RotateAndExclusiveOr1 => Plan::UnsupportedRound,

        // 128-bit single-instruction binary ops.
        Op::WrappingAddU8x16 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_ADD,
            byte_count: 16,
        },
        Op::WrappingSubU8x16 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_SUB,
            byte_count: 16,
        },
        Op::SaturatingAddI8x16 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_ADD_SAT_S,
            byte_count: 16,
        },
        Op::SaturatingAddU8x16 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_ADD_SAT_U,
            byte_count: 16,
        },
        Op::SaturatingSubI8x16 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_SUB_SAT_S,
            byte_count: 16,
        },
        Op::SaturatingSubU8x16 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_SUB_SAT_U,
            byte_count: 16,
        },
        Op::MinI8x16 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_MIN_S,
            byte_count: 16,
        },
        Op::MinU8x16 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_MIN_U,
            byte_count: 16,
        },
        Op::MaxI8x16 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_MAX_S,
            byte_count: 16,
        },
        Op::MaxU8x16 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_MAX_U,
            byte_count: 16,
        },
        Op::AvgU8x16 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_AVGR_U,
            byte_count: 16,
        },
        Op::CmpEqU8x16 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_EQ,
            byte_count: 16,
        },
        Op::CmpGtI8x16 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_GT_S,
            byte_count: 16,
        },
        Op::ShuffleBytesU8x16 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_SWIZZLE,
            byte_count: 16,
        },
        Op::WrappingAddI16x8 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_ADD,
            byte_count: 16,
        },
        Op::WrappingSubI16x8 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_SUB,
            byte_count: 16,
        },
        Op::WrappingMulI16x8 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_MUL,
            byte_count: 16,
        },
        Op::SaturatingAddI16x8 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_ADD_SAT_S,
            byte_count: 16,
        },
        Op::SaturatingAddU16x8 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_ADD_SAT_U,
            byte_count: 16,
        },
        Op::SaturatingSubI16x8 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_SUB_SAT_S,
            byte_count: 16,
        },
        Op::SaturatingSubU16x8 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_SUB_SAT_U,
            byte_count: 16,
        },
        Op::MinI16x8 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_MIN_S,
            byte_count: 16,
        },
        Op::MinU16x8 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_MIN_U,
            byte_count: 16,
        },
        Op::MaxI16x8 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_MAX_S,
            byte_count: 16,
        },
        Op::MaxU16x8 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_MAX_U,
            byte_count: 16,
        },
        Op::AvgU16x8 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_AVGR_U,
            byte_count: 16,
        },
        Op::MulHighRoundScaleI16x8 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_Q15MULR_SAT_S,
            byte_count: 16,
        },
        Op::CmpEqI16x8 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_EQ,
            byte_count: 16,
        },
        Op::CmpGtI16x8 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_GT_S,
            byte_count: 16,
        },
        Op::CmpGtU16x8 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_GT_U,
            byte_count: 16,
        },
        Op::CmpGeU16x8 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_GE_U,
            byte_count: 16,
        },
        Op::MulAddWordsToI32x4 => Plan::ChunkedBinop {
            subop: SUBOP_I32X4_DOT_I16X8_S,
            byte_count: 16,
        },
        Op::PackI32x4PairToI16x8Saturating => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_NARROW_I32X4_S,
            byte_count: 16,
        },
        Op::NarrowPairI16x8ToU8x16Saturating => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_NARROW_I16X8_U,
            byte_count: 16,
        },
        Op::WrappingAddU32x4 | Op::WrappingAddI32x4 => Plan::ChunkedBinop {
            subop: SUBOP_I32X4_ADD,
            byte_count: 16,
        },
        Op::WrappingSubI32x4 | Op::WrappingSubU32x4 => Plan::ChunkedBinop {
            subop: SUBOP_I32X4_SUB,
            byte_count: 16,
        },
        Op::WrappingMulI32x4 => Plan::ChunkedBinop {
            subop: SUBOP_I32X4_MUL,
            byte_count: 16,
        },
        Op::MinI32x4 => Plan::ChunkedBinop {
            subop: SUBOP_I32X4_MIN_S,
            byte_count: 16,
        },
        Op::MinU32x4 => Plan::ChunkedBinop {
            subop: SUBOP_I32X4_MIN_U,
            byte_count: 16,
        },
        Op::MaxI32x4 => Plan::ChunkedBinop {
            subop: SUBOP_I32X4_MAX_S,
            byte_count: 16,
        },
        Op::MaxU32x4 => Plan::ChunkedBinop {
            subop: SUBOP_I32X4_MAX_U,
            byte_count: 16,
        },
        Op::CmpEqU32x4 => Plan::ChunkedBinop {
            subop: SUBOP_I32X4_EQ,
            byte_count: 16,
        },
        Op::CmpGtI32x4 => Plan::ChunkedBinop {
            subop: SUBOP_I32X4_GT_S,
            byte_count: 16,
        },
        Op::WrappingAddU64x2 => Plan::ChunkedBinop {
            subop: SUBOP_I64X2_ADD,
            byte_count: 16,
        },
        Op::WrappingSubU64x2 => Plan::ChunkedBinop {
            subop: SUBOP_I64X2_SUB,
            byte_count: 16,
        },
        Op::CmpEqU64x2 => Plan::ChunkedBinop {
            subop: SUBOP_I64X2_EQ,
            byte_count: 16,
        },
        Op::CmpGtI64x2 => Plan::ChunkedBinop {
            subop: SUBOP_I64X2_GT_S,
            byte_count: 16,
        },
        Op::BitAndI16x8
        | Op::BitAndU8x16
        | Op::BitAndU32x4
        | Op::BitAndI32x4
        | Op::BitAndU16x8
        | Op::BitAndI8x16 => Plan::ChunkedBinop {
            subop: SUBOP_V128_AND,
            byte_count: 16,
        },
        Op::BitOrU8x16
        | Op::BitOrU32x4
        | Op::BitOrI32x4
        | Op::BitOrI16x8
        | Op::BitOrU16x8
        | Op::BitOrI8x16 => Plan::ChunkedBinop {
            subop: SUBOP_V128_OR,
            byte_count: 16,
        },
        Op::BitXorU64x2
        | Op::BitXorU32x4
        | Op::BitXorI32x4
        | Op::BitXorI16x8
        | Op::BitXorU16x8
        | Op::BitXorI8x16 => Plan::ChunkedBinop {
            subop: SUBOP_V128_XOR,
            byte_count: 16,
        },

        // 256-bit single-instruction binary ops.
        Op::WrappingAddU8x32 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_ADD,
            byte_count: 32,
        },
        Op::WrappingSubU8x32 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_SUB,
            byte_count: 32,
        },
        Op::SaturatingAddI8x32 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_ADD_SAT_S,
            byte_count: 32,
        },
        Op::SaturatingAddU8x32 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_ADD_SAT_U,
            byte_count: 32,
        },
        Op::SaturatingSubI8x32 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_SUB_SAT_S,
            byte_count: 32,
        },
        Op::SaturatingSubU8x32 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_SUB_SAT_U,
            byte_count: 32,
        },
        Op::MinI8x32 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_MIN_S,
            byte_count: 32,
        },
        Op::MinU8x32 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_MIN_U,
            byte_count: 32,
        },
        Op::MaxI8x32 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_MAX_S,
            byte_count: 32,
        },
        Op::MaxU8x32 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_MAX_U,
            byte_count: 32,
        },
        Op::EqualU8x32 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_EQ,
            byte_count: 32,
        },
        Op::CmpGtI8x32 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_GT_S,
            byte_count: 32,
        },
        Op::WrappingAddI16x16 | Op::WrappingAddU16x16 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_ADD,
            byte_count: 32,
        },
        Op::WrappingSubI16x16 | Op::WrappingSubU16x16 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_SUB,
            byte_count: 32,
        },
        Op::WrappingMulI16x16 | Op::WrappingMulU16x16 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_MUL,
            byte_count: 32,
        },
        Op::SaturatingAddU16x16 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_ADD_SAT_U,
            byte_count: 32,
        },
        Op::SaturatingSubU16x16 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_SUB_SAT_U,
            byte_count: 32,
        },
        Op::MinI16x16 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_MIN_S,
            byte_count: 32,
        },
        Op::MinU16x16 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_MIN_U,
            byte_count: 32,
        },
        Op::MaxI16x16 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_MAX_S,
            byte_count: 32,
        },
        Op::MaxU16x16 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_MAX_U,
            byte_count: 32,
        },
        Op::MulHighRoundScaleI16x16 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_Q15MULR_SAT_S,
            byte_count: 32,
        },
        Op::CmpEqU16x16 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_EQ,
            byte_count: 32,
        },
        Op::CmpGtI16x16 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_GT_S,
            byte_count: 32,
        },
        Op::MulAddWordsI16x16ToI32x8 => Plan::ChunkedBinop {
            subop: SUBOP_I32X4_DOT_I16X8_S,
            byte_count: 32,
        },
        Op::PackI32x8PairInLanesToI16x16Saturating => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_NARROW_I32X4_S,
            byte_count: 32,
        },
        Op::NarrowPairInLanesI16x16ToU8x32Saturating => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_NARROW_I16X8_U,
            byte_count: 32,
        },
        Op::WrappingAddI32x8 => Plan::ChunkedBinop {
            subop: SUBOP_I32X4_ADD,
            byte_count: 32,
        },
        Op::WrappingSubI32x8 => Plan::ChunkedBinop {
            subop: SUBOP_I32X4_SUB,
            byte_count: 32,
        },
        Op::WrappingMulI32x8 => Plan::ChunkedBinop {
            subop: SUBOP_I32X4_MUL,
            byte_count: 32,
        },
        Op::MinI32x8 => Plan::ChunkedBinop {
            subop: SUBOP_I32X4_MIN_S,
            byte_count: 32,
        },
        Op::MaxI32x8 => Plan::ChunkedBinop {
            subop: SUBOP_I32X4_MAX_S,
            byte_count: 32,
        },
        Op::WrappingAddI64x4 => Plan::ChunkedBinop {
            subop: SUBOP_I64X2_ADD,
            byte_count: 32,
        },
        Op::WrappingSubI64x4 => Plan::ChunkedBinop {
            subop: SUBOP_I64X2_SUB,
            byte_count: 32,
        },
        Op::CmpEqI64x4 => Plan::ChunkedBinop {
            subop: SUBOP_I64X2_EQ,
            byte_count: 32,
        },
        Op::CmpGtI64x4 => Plan::ChunkedBinop {
            subop: SUBOP_I64X2_GT_S,
            byte_count: 32,
        },
        Op::BitAndU8x32
        | Op::BitAndI16x16
        | Op::BitAndU16x16
        | Op::BitAndI32x8
        | Op::BitAndI64x4 => Plan::ChunkedBinop {
            subop: SUBOP_V128_AND,
            byte_count: 32,
        },
        Op::BitOrU8x32 | Op::BitOrI16x16 | Op::BitOrU16x16 | Op::BitOrI32x8 | Op::BitOrI64x4 => {
            Plan::ChunkedBinop {
                subop: SUBOP_V128_OR,
                byte_count: 32,
            }
        }
        Op::BitXorU8x32 | Op::BitXorU16x16 | Op::BitXorI64x4 => Plan::ChunkedBinop {
            subop: SUBOP_V128_XOR,
            byte_count: 32,
        },

        // 512-bit single-instruction binary ops.
        Op::WrappingAddI8x64 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_ADD,
            byte_count: 64,
        },
        Op::WrappingSubI8x64 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_SUB,
            byte_count: 64,
        },
        Op::SaturatingAddI8x64 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_ADD_SAT_S,
            byte_count: 64,
        },
        Op::SaturatingSubI8x64 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_SUB_SAT_S,
            byte_count: 64,
        },
        Op::MinI8x64 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_MIN_S,
            byte_count: 64,
        },
        Op::MaxI8x64 => Plan::ChunkedBinop {
            subop: SUBOP_I8X16_MAX_S,
            byte_count: 64,
        },
        Op::WrappingAddU16x32 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_ADD,
            byte_count: 64,
        },
        Op::WrappingSubU16x32 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_SUB,
            byte_count: 64,
        },
        Op::WrappingMulU16x32 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_MUL,
            byte_count: 64,
        },
        Op::SaturatingAddU16x32 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_ADD_SAT_U,
            byte_count: 64,
        },
        Op::SaturatingSubU16x32 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_SUB_SAT_U,
            byte_count: 64,
        },
        Op::MinU16x32 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_MIN_U,
            byte_count: 64,
        },
        Op::MaxU16x32 => Plan::ChunkedBinop {
            subop: SUBOP_I16X8_MAX_U,
            byte_count: 64,
        },
        Op::WrappingAddI64x8 => Plan::ChunkedBinop {
            subop: SUBOP_I64X2_ADD,
            byte_count: 64,
        },
        Op::WrappingSubI64x8 => Plan::ChunkedBinop {
            subop: SUBOP_I64X2_SUB,
            byte_count: 64,
        },
        Op::BitAndI8x64 | Op::BitAndU16x32 | Op::BitAndI64x8 => Plan::ChunkedBinop {
            subop: SUBOP_V128_AND,
            byte_count: 64,
        },
        Op::BitOrI8x64 | Op::BitOrU16x32 | Op::BitOrI64x8 => Plan::ChunkedBinop {
            subop: SUBOP_V128_OR,
            byte_count: 64,
        },
        Op::BitXorI8x64 | Op::BitXorU16x32 | Op::BitXorI64x8 => Plan::ChunkedBinop {
            subop: SUBOP_V128_XOR,
            byte_count: 64,
        },

        // BitAndNot (`!left & right == v128.andnot(right, left)`).
        Op::BitAndNotI16x8
        | Op::BitAndNotU32x4
        | Op::BitAndNotI32x4
        | Op::BitAndNotU16x8
        | Op::BitAndNotI8x16
        | Op::BitAndNotU8x16 => Plan::BitAndNot { byte_count: 16 },
        Op::BitAndNotI16x16 | Op::BitAndNotU8x32 => Plan::BitAndNot { byte_count: 32 },

        // Unpack shuffles (128-bit and 256-bit in-lane).
        Op::UnpackLowBytesU8x16 => Plan::ChunkedShuffle {
            mask: UNPACK_LOW_BYTES,
            byte_count: 16,
        },
        Op::UnpackHighBytesU8x16 => Plan::ChunkedShuffle {
            mask: UNPACK_HIGH_BYTES,
            byte_count: 16,
        },
        Op::UnpackLowWordsU8x16 => Plan::ChunkedShuffle {
            mask: UNPACK_LOW_WORDS,
            byte_count: 16,
        },
        Op::UnpackHighWordsU8x16 => Plan::ChunkedShuffle {
            mask: UNPACK_HIGH_WORDS,
            byte_count: 16,
        },
        Op::UnpackLowDoublewordsU32x4
        | Op::UnpackLowDoublewordsI32x4
        | Op::UnpackLowDoublewordsU8x16 => Plan::ChunkedShuffle {
            mask: UNPACK_LOW_DWORDS,
            byte_count: 16,
        },
        Op::UnpackHighDoublewordsU32x4
        | Op::UnpackHighDoublewordsI32x4
        | Op::UnpackHighDoublewordsU8x16 => Plan::ChunkedShuffle {
            mask: UNPACK_HIGH_DWORDS,
            byte_count: 16,
        },
        Op::UnpackLowQuadwordsU32x4 | Op::UnpackLowQuadwordsI32x4 | Op::UnpackLowQuadwordsU8x16 => {
            Plan::ChunkedShuffle {
                mask: UNPACK_LOW_QWORDS,
                byte_count: 16,
            }
        }
        Op::UnpackHighQuadwordsU32x4
        | Op::UnpackHighQuadwordsI32x4
        | Op::UnpackHighQuadwordsU8x16 => Plan::ChunkedShuffle {
            mask: UNPACK_HIGH_QWORDS,
            byte_count: 16,
        },
        Op::UnpackLowBytesInLanesU8x32 => Plan::ChunkedShuffle {
            mask: UNPACK_LOW_BYTES,
            byte_count: 32,
        },
        Op::UnpackHighBytesInLanesU8x32 => Plan::ChunkedShuffle {
            mask: UNPACK_HIGH_BYTES,
            byte_count: 32,
        },
        Op::UnpackLowWordsInLanesI16x16 | Op::UnpackLowWordsInLanesU8x32 => Plan::ChunkedShuffle {
            mask: UNPACK_LOW_WORDS,
            byte_count: 32,
        },
        Op::UnpackHighWordsInLanesI16x16 | Op::UnpackHighWordsInLanesU8x32 => {
            Plan::ChunkedShuffle {
                mask: UNPACK_HIGH_WORDS,
                byte_count: 32,
            }
        }
        Op::UnpackLowDoublewordsInLanesI16x16 | Op::UnpackLowDwordsInLanesI32x8 => {
            Plan::ChunkedShuffle {
                mask: UNPACK_LOW_DWORDS,
                byte_count: 32,
            }
        }
        Op::UnpackHighDoublewordsInLanesI16x16 | Op::UnpackHighDwordsInLanesI32x8 => {
            Plan::ChunkedShuffle {
                mask: UNPACK_HIGH_DWORDS,
                byte_count: 32,
            }
        }
        Op::UnpackLowQuadwordsInLanesI16x16 => Plan::ChunkedShuffle {
            mask: UNPACK_LOW_QWORDS,
            byte_count: 32,
        },
        Op::UnpackHighQuadwordsInLanesI16x16 => Plan::ChunkedShuffle {
            mask: UNPACK_HIGH_QWORDS,
            byte_count: 32,
        },

        // Parameterized multi-width and specialized sequences.
        Op::AlignRightBytesU8x16 { count } => Plan::AlignRightBytes {
            count,
            byte_count: 16,
        },
        Op::AlignRightBytesU8x32 { count } => Plan::AlignRightBytes {
            count,
            byte_count: 32,
        },
        Op::AbsDiffI16x8 => Plan::AbsDiffI16 { byte_count: 16 },
        Op::AbsDiffI16x16 => Plan::AbsDiffI16 { byte_count: 32 },
        Op::MulHighI16x8 => Plan::MulHighI16 {
            signed: true,
            byte_count: 16,
        },
        Op::MulHighU16x8 => Plan::MulHighI16 {
            signed: false,
            byte_count: 16,
        },
        Op::MulHighI16x16 => Plan::MulHighI16 {
            signed: true,
            byte_count: 32,
        },
        Op::WidenAddU8x8ToI16x8 => Plan::WidenBinopU8 {
            load_64_zero: true,
            extend_subop: SUBOP_I16X8_EXTEND_LOW_I8X16_U,
            combine_subop: SUBOP_I16X8_ADD,
        },
        Op::WidenAddLowU8x16ToI16x8 => Plan::WidenBinopU8 {
            load_64_zero: false,
            extend_subop: SUBOP_I16X8_EXTEND_LOW_I8X16_U,
            combine_subop: SUBOP_I16X8_ADD,
        },
        Op::WidenAddHighU8x16ToI16x8 => Plan::WidenBinopU8 {
            load_64_zero: false,
            extend_subop: SUBOP_I16X8_EXTEND_HIGH_I8X16_U,
            combine_subop: SUBOP_I16X8_ADD,
        },
        Op::WidenMulU8x8ToU16x8 => Plan::WidenBinopU8 {
            load_64_zero: true,
            extend_subop: SUBOP_I16X8_EXTEND_LOW_I8X16_U,
            combine_subop: SUBOP_I16X8_MUL,
        },
        Op::MulAddBytesU8x16I8x16SaturatingToI16x8 => {
            Plan::MulAddBytesSaturating { byte_count: 16 }
        }
        Op::MulAddBytesU8x32I8x32SaturatingToI16x16 => {
            Plan::MulAddBytesSaturating { byte_count: 32 }
        }
        Op::PackI32x8PairToI16x16Saturating => Plan::PackOrNarrowPair256 {
            subop: SUBOP_I16X8_NARROW_I32X4_S,
        },
        Op::NarrowPairI16x16ToU8x32Saturating => Plan::PackOrNarrowPair256 {
            subop: SUBOP_I8X16_NARROW_I16X8_U,
        },
        Op::ConcatPairU8x16ToU8x32 | Op::ConcatPairI16x8ToI16x16 | Op::ConcatPairI32x4ToI32x8 => {
            Plan::ConcatPair256
        }
        Op::BroadcastPairI16x4ToI16x16 => Plan::BroadcastPairI16x4ToI16x16,
        Op::ConcatU8x8 => Plan::ConcatU8x8,
        Op::AvgU8x8 => Plan::AvgU8x8,
        Op::ShuffleI16x8 { lanes } => Plan::ShuffleI16x8 { lanes },
        Op::ShuffleBytesU8x32 => Plan::ShuffleBytesU8x32,
        Op::UdotU8x16ToU32x4 => Plan::UdotU8x16ToU32x4,
        Op::ClmulProductU64x2 { lanes } => Plan::ClmulProductU64x2 { lanes },
        Op::ClmulStepU64x2 => Plan::ClmulStepU64x2,
        Op::PermuteVarI32x8 => Plan::PermuteVarI32x8,
        Op::Permute2x128I16x16 { imm } => Plan::Permute2x128I16x16 { imm },
        Op::SubHalvingU16x8 => Plan::SubHalvingU16x8,
        Op::ShiftLanesI16x8 => Plan::ShiftLanes16x8 { signed: true },
        Op::ShiftLanesU16x8 => Plan::ShiftLanes16x8 { signed: false },
    }
}

/// Emits Wasm `0xFD` instructions for `PackedIntegerBinaryOperation`.
pub fn emit_packed_integer_binary(
    alloc: &mut impl SimdScratchAlloc,
    operation: PackedIntegerBinaryOperation,
    left_pointer: u32,
    right_pointer: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) -> Result<(), &'static str> {
    match classify_binary(operation) {
        BinaryPlan::UnsupportedRound => {
            return Err("this vector round requires a matching x86-64 or AArch64 target");
        }
        BinaryPlan::ChunkedBinop { subop, byte_count } => emit_chunked_binop(
            left_pointer,
            right_pointer,
            destination_pointer,
            subop,
            byte_count,
            output_instructions,
        ),
        BinaryPlan::BitAndNot { byte_count } => {
            // Semantics: `!left & right == v128.andnot(right, left)`.
            emit_chunked_binop(
                right_pointer,
                left_pointer,
                destination_pointer,
                SUBOP_V128_ANDNOT,
                byte_count,
                output_instructions,
            );
        }
        BinaryPlan::ChunkedShuffle { mask, byte_count } => emit_chunked_shuffle(
            left_pointer,
            right_pointer,
            destination_pointer,
            mask,
            byte_count,
            output_instructions,
        ),
        BinaryPlan::AlignRightBytes { count, byte_count } => {
            let shift = count.min(15);
            let shuffle_mask: [u8; 16] =
                std::array::from_fn(|lane_index| (lane_index as u8) + shift);
            // `AlignRightBytes` concatenates `left:right` and shifts right, so `right` is first.
            emit_chunked_shuffle(
                right_pointer,
                left_pointer,
                destination_pointer,
                shuffle_mask,
                byte_count,
                output_instructions,
            );
        }
        BinaryPlan::AbsDiffI16 { byte_count } => {
            let left_vector_local = alloc.alloc_local(ValType::V128);
            let right_vector_local = alloc.alloc_local(ValType::V128);
            for byte_offset in (0..byte_count).step_by(16) {
                output_instructions.extend([
                    Instruction::LocalGet(left_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalSet(left_vector_local),
                    Instruction::LocalGet(right_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalSet(right_vector_local),
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(left_vector_local),
                    Instruction::LocalGet(right_vector_local),
                    simd_op(SUBOP_I16X8_MAX_S),
                    Instruction::LocalGet(left_vector_local),
                    Instruction::LocalGet(right_vector_local),
                    simd_op(SUBOP_I16X8_MIN_S),
                    simd_op(SUBOP_I16X8_SUB),
                    v128_store(byte_offset),
                ]);
            }
        }
        BinaryPlan::MulHighI16 { signed, byte_count } => {
            let (extmul_low, extmul_high) = if signed {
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
            let left_vector_local = alloc.alloc_local(ValType::V128);
            let right_vector_local = alloc.alloc_local(ValType::V128);
            for byte_offset in (0..byte_count).step_by(16) {
                output_instructions.extend([
                    Instruction::LocalGet(left_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalSet(left_vector_local),
                    Instruction::LocalGet(right_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalSet(right_vector_local),
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(left_vector_local),
                    Instruction::LocalGet(right_vector_local),
                    simd_op(extmul_low),
                    Instruction::LocalGet(left_vector_local),
                    Instruction::LocalGet(right_vector_local),
                    simd_op(extmul_high),
                    i8x16_shuffle([2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31]),
                    v128_store(byte_offset),
                ]);
            }
        }
        BinaryPlan::WidenBinopU8 {
            load_64_zero,
            extend_subop,
            combine_subop,
        } => {
            let load_instruction = if load_64_zero {
                v128_load64_zero(0)
            } else {
                v128_load(0)
            };
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                load_instruction.clone(),
                simd_op(extend_subop),
                Instruction::LocalGet(right_pointer),
                load_instruction,
                simd_op(extend_subop),
                simd_op(combine_subop),
                v128_store(0),
            ]);
        }
        BinaryPlan::MulAddBytesSaturating { byte_count } => {
            let left_vector_local = alloc.alloc_local(ValType::V128);
            let right_vector_local = alloc.alloc_local(ValType::V128);
            let low_products_local = alloc.alloc_local(ValType::V128);
            let high_products_local = alloc.alloc_local(ValType::V128);
            for byte_offset in (0..byte_count).step_by(16) {
                output_instructions.extend([
                    Instruction::LocalGet(left_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalSet(left_vector_local),
                    Instruction::LocalGet(right_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalSet(right_vector_local),
                    Instruction::LocalGet(left_vector_local),
                    simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                    Instruction::LocalGet(right_vector_local),
                    simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_S),
                    simd_op(SUBOP_I16X8_MUL),
                    Instruction::LocalSet(low_products_local),
                    Instruction::LocalGet(left_vector_local),
                    simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_U),
                    Instruction::LocalGet(right_vector_local),
                    simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_S),
                    simd_op(SUBOP_I16X8_MUL),
                    Instruction::LocalSet(high_products_local),
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(low_products_local),
                    Instruction::LocalGet(high_products_local),
                    i8x16_shuffle([0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29]),
                    Instruction::LocalGet(low_products_local),
                    Instruction::LocalGet(high_products_local),
                    i8x16_shuffle([2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31]),
                    simd_op(SUBOP_I16X8_ADD_SAT_S),
                    v128_store(byte_offset),
                ]);
            }
        }
        BinaryPlan::PackOrNarrowPair256 { subop } => {
            for (byte_offset, source_pointer) in [(0u64, left_pointer), (16u64, right_pointer)] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_pointer),
                    v128_load(0),
                    Instruction::LocalGet(source_pointer),
                    v128_load(16),
                    simd_op(subop),
                    v128_store(byte_offset),
                ]);
            }
        }
        BinaryPlan::ConcatPair256 => {
            for (byte_offset, source_pointer) in [(0u64, left_pointer), (16u64, right_pointer)] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_pointer),
                    v128_load(0),
                    v128_store(byte_offset),
                ]);
            }
        }
        BinaryPlan::BroadcastPairI16x4ToI16x16 => {
            for (byte_offset, source_pointer) in [(0u64, left_pointer), (16u64, right_pointer)] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(source_pointer),
                    simd_instruction(
                        SUBOP_V128_LOAD64_SPLAT,
                        Some(MemArg::new(1, 0)),
                        PrefixedImm::NONE,
                    ),
                    v128_store(byte_offset),
                ]);
            }
        }
        BinaryPlan::ConcatU8x8 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_pointer),
                v128_load64_zero(0),
                Instruction::LocalGet(right_pointer),
                v128_load64_zero(0),
                i8x16_shuffle(UNPACK_LOW_QWORDS),
                v128_store(0),
            ]);
        }
        BinaryPlan::AvgU8x8 => {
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
        BinaryPlan::ShuffleI16x8 { lanes } => {
            let mut shuffle_mask = [0u8; 16];
            for (lane_index, &lane) in lanes.iter().enumerate() {
                shuffle_mask[2 * lane_index] = lane * 2;
                shuffle_mask[2 * lane_index + 1] = lane * 2 + 1;
            }
            emit_chunked_shuffle(
                left_pointer,
                right_pointer,
                destination_pointer,
                shuffle_mask,
                16,
                output_instructions,
            );
        }
        BinaryPlan::ShuffleBytesU8x32 => {
            for byte_offset in [0u64, 16] {
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(left_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalGet(right_pointer),
                    v128_load(byte_offset),
                    v128_const([0x8f; 16]),
                    simd_op(SUBOP_V128_AND),
                    simd_op(SUBOP_I8X16_SWIZZLE),
                    v128_store(byte_offset),
                ]);
            }
        }
        BinaryPlan::UdotU8x16ToU32x4 => {
            let left_vector_local = alloc.alloc_local(ValType::V128);
            let right_vector_local = alloc.alloc_local(ValType::V128);
            let low_dots_local = alloc.alloc_local(ValType::V128);
            let high_dots_local = alloc.alloc_local(ValType::V128);
            output_instructions.extend([
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                Instruction::LocalSet(left_vector_local),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                Instruction::LocalSet(right_vector_local),
                // Partial dots for bytes 0..7 -> `[d0a, d0b, d1a, d1b]`.
                Instruction::LocalGet(left_vector_local),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                Instruction::LocalGet(right_vector_local),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                simd_op(SUBOP_I32X4_DOT_I16X8_S),
                Instruction::LocalSet(low_dots_local),
                // Partial dots for bytes 8..15 -> `[d2a, d2b, d3a, d3b]`.
                Instruction::LocalGet(left_vector_local),
                simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_U),
                Instruction::LocalGet(right_vector_local),
                simd_op(SUBOP_I16X8_EXTEND_HIGH_I8X16_U),
                simd_op(SUBOP_I32X4_DOT_I16X8_S),
                Instruction::LocalSet(high_dots_local),
                // Pairwise sum: `[d0a+d0b, d1a+d1b, d2a+d2b, d3a+d3b]`.
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(low_dots_local),
                Instruction::LocalGet(high_dots_local),
                i8x16_shuffle([0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27]),
                Instruction::LocalGet(low_dots_local),
                Instruction::LocalGet(high_dots_local),
                i8x16_shuffle([4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31]),
                simd_op(SUBOP_I32X4_ADD),
                v128_store(0),
            ]);
        }
        BinaryPlan::ClmulProductU64x2 { lanes } => {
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
        BinaryPlan::ClmulStepU64x2 => emit_clmul_step_u64x2(
            alloc,
            &[(0, 0), (8, 8)],
            left_pointer,
            right_pointer,
            destination_pointer,
            output_instructions,
        ),
        BinaryPlan::PermuteVarI32x8 => {
            let is_memory64 = alloc.is_memory64();
            for lane in 0u64..8 {
                let byte_offset = lane * 4;
                output_instructions.extend([
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(left_pointer),
                    Instruction::LocalGet(right_pointer),
                    Instruction::I32Load(MemArg::new(2, byte_offset)),
                    Instruction::I32Const(7),
                    Instruction::I32And,
                    Instruction::I32Const(2),
                    Instruction::I32Shl,
                ]);
                if is_memory64 {
                    output_instructions.push(Instruction::I64ExtendI32U);
                    output_instructions.push(Instruction::I64Add);
                } else {
                    output_instructions.push(Instruction::I32Add);
                }
                output_instructions.push(Instruction::I32Load(MemArg::new(2, 0)));
                output_instructions.push(Instruction::I32Store(MemArg::new(2, byte_offset)));
            }
        }
        BinaryPlan::Permute2x128I16x16 { imm } => {
            let low_local = alloc.alloc_local(ValType::V128);
            let high_local = alloc.alloc_local(ValType::V128);
            for (selector, target_local) in
                [(imm & 0x0f, low_local), ((imm >> 4) & 0x0f, high_local)]
            {
                if (selector & 8) != 0 {
                    output_instructions.push(v128_const([0; 16]));
                } else {
                    let source_pointer = if ((selector >> 1) & 1) == 0 {
                        left_pointer
                    } else {
                        right_pointer
                    };
                    let source_half_offset = if (selector & 1) == 0 { 0u64 } else { 16u64 };
                    output_instructions.push(Instruction::LocalGet(source_pointer));
                    output_instructions.push(v128_load(source_half_offset));
                }
                output_instructions.push(Instruction::LocalSet(target_local));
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
        BinaryPlan::SubHalvingU16x8 => {
            // Compute `floor((a - b) / 2)` without unsigned underflow:
            // `(a >> 1) - (b >> 1) - ((~a & b) & 1)`.
            let left_vector_local = alloc.alloc_local(ValType::V128);
            let right_vector_local = alloc.alloc_local(ValType::V128);
            output_instructions.extend([
                Instruction::LocalGet(left_pointer),
                v128_load(0),
                Instruction::LocalSet(left_vector_local),
                Instruction::LocalGet(right_pointer),
                v128_load(0),
                Instruction::LocalSet(right_vector_local),
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(left_vector_local),
                Instruction::I32Const(1),
                simd_op(SUBOP_I16X8_SHR_U),
                Instruction::LocalGet(right_vector_local),
                Instruction::I32Const(1),
                simd_op(SUBOP_I16X8_SHR_U),
                simd_op(SUBOP_I16X8_SUB),
                Instruction::LocalGet(right_vector_local),
                Instruction::LocalGet(left_vector_local),
                simd_op(SUBOP_V128_ANDNOT),
                Instruction::I32Const(1),
                simd_op(SUBOP_I16X8_SPLAT),
                simd_op(SUBOP_V128_AND),
                simd_op(SUBOP_I16X8_SUB),
                v128_store(0),
            ]);
        }
        BinaryPlan::ShiftLanes16x8 { signed } => emit_shift_lanes_16x8_wasm(
            alloc,
            signed,
            left_pointer,
            right_pointer,
            destination_pointer,
            output_instructions,
        ),
    }
    Ok(())
}

/// Emits Wasm `0xFD` instructions for `PackedIntegerTernaryOperation`.
pub fn emit_packed_integer_ternary(
    alloc: &mut impl SimdScratchAlloc,
    operation: PackedIntegerTernaryOperation,
    first_pointer: u32,
    second_pointer: u32,
    third_pointer: u32,
    destination_pointer: u32,
    output_instructions: &mut Vec<Instruction>,
) -> Result<(), &'static str> {
    use PackedIntegerTernaryOperation as Op;

    match operation {
        Op::Sha256Rounds2
        | Op::Sha256HashUpper
        | Op::Sha256HashLower
        | Op::Sha256Schedule1
        | Op::ExclusiveOr3
        | Op::BitClearExclusiveOr => {
            return Err("this vector round requires a matching x86-64 or AArch64 target");
        }
        Op::TableLookup2U8x16 => {
            let index_local = alloc.alloc_local(ValType::V128);
            output_instructions.extend([
                Instruction::LocalGet(third_pointer),
                v128_load(0),
                Instruction::LocalSet(index_local),
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(first_pointer),
                v128_load(0),
                Instruction::LocalGet(index_local),
                simd_op(SUBOP_I8X16_SWIZZLE),
                Instruction::LocalGet(second_pointer),
                v128_load(0),
                Instruction::LocalGet(index_local),
                v128_const([16; 16]),
                simd_op(SUBOP_I8X16_SUB),
                simd_op(SUBOP_I8X16_SWIZZLE),
                simd_op(SUBOP_V128_OR),
                v128_store(0),
            ]);
        }
        Op::MulAddI16x8 | Op::MulSubI16x8 => {
            let combine_subop = if matches!(operation, Op::MulAddI16x8) {
                SUBOP_I16X8_ADD
            } else {
                SUBOP_I16X8_SUB
            };
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(third_pointer),
                v128_load(0),
                Instruction::LocalGet(first_pointer),
                v128_load(0),
                Instruction::LocalGet(second_pointer),
                v128_load(0),
                simd_op(SUBOP_I16X8_MUL),
                simd_op(combine_subop),
                v128_store(0),
            ]);
        }
        Op::WidenMulAddU8x8ToU16x8 => {
            output_instructions.extend([
                Instruction::LocalGet(destination_pointer),
                Instruction::LocalGet(third_pointer),
                v128_load(0),
                Instruction::LocalGet(first_pointer),
                v128_load64_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                Instruction::LocalGet(second_pointer),
                v128_load64_zero(0),
                simd_op(SUBOP_I16X8_EXTEND_LOW_I8X16_U),
                simd_op(SUBOP_I16X8_MUL),
                simd_op(SUBOP_I16X8_ADD),
                v128_store(0),
            ]);
        }
        Op::UdotAddU8x16ToU32x4
        | Op::SdotAddI8x16ToI32x4
        | Op::UsdotAddU8I8x16ToI32x4
        | Op::SdotAddI8x32ToI32x8
        | Op::UsdotAddU8I8x64ToI32x16
        | Op::UsdotAddU8I8x32ToI32x8 => {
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
            let (first_low, first_high) = extensions(matches!(
                operation,
                Op::SdotAddI8x16ToI32x4 | Op::SdotAddI8x32ToI32x8
            ));
            let (second_low, second_high) = extensions(operation != Op::UdotAddU8x16ToU32x4);
            let first_vector_local = alloc.alloc_local(ValType::V128);
            let second_vector_local = alloc.alloc_local(ValType::V128);
            let low_dots_local = alloc.alloc_local(ValType::V128);
            let high_dots_local = alloc.alloc_local(ValType::V128);
            let byte_count: u64 = if matches!(operation, Op::UsdotAddU8I8x64ToI32x16) {
                64
            } else if matches!(
                operation,
                Op::SdotAddI8x32ToI32x8 | Op::UsdotAddU8I8x32ToI32x8
            ) {
                32
            } else {
                16
            };
            for byte_offset in (0..byte_count).step_by(16) {
                output_instructions.extend([
                    Instruction::LocalGet(first_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalSet(first_vector_local),
                    Instruction::LocalGet(second_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalSet(second_vector_local),
                    Instruction::LocalGet(first_vector_local),
                    simd_op(first_low),
                    Instruction::LocalGet(second_vector_local),
                    simd_op(second_low),
                    simd_op(SUBOP_I32X4_DOT_I16X8_S),
                    Instruction::LocalSet(low_dots_local),
                    Instruction::LocalGet(first_vector_local),
                    simd_op(first_high),
                    Instruction::LocalGet(second_vector_local),
                    simd_op(second_high),
                    simd_op(SUBOP_I32X4_DOT_I16X8_S),
                    Instruction::LocalSet(high_dots_local),
                    Instruction::LocalGet(destination_pointer),
                    Instruction::LocalGet(third_pointer),
                    v128_load(byte_offset),
                    Instruction::LocalGet(low_dots_local),
                    Instruction::LocalGet(high_dots_local),
                    i8x16_shuffle([0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27]),
                    Instruction::LocalGet(low_dots_local),
                    Instruction::LocalGet(high_dots_local),
                    i8x16_shuffle([4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31]),
                    simd_op(SUBOP_I32X4_ADD),
                    simd_op(SUBOP_I32X4_ADD),
                    v128_store(byte_offset),
                ]);
            }
        }
    }
    Ok(())
}
