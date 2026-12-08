/// Two eight-lane arrays supply the signed lanes for arithmetic or a constant shuffle.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PackedIntegerBinaryOperation {
    WrappingAddI16x8,
    WrappingSubI16x8,
    ShuffleI16x8 { lanes: [u8; 8] },
    WrappingAddU8x16,
    MinI16x8,
    CmpGtI16x8,
    BitAndI16x8,
    BitAndNotI16x8,
    WrappingAddU32x4,
    UdotU8x16ToU32x4,
    BitXorU64x2,
    ClmulStepU64x2,
    AbsDiffI16x8,
    WrappingMulI16x8,
    ShuffleBytesU8x16,
    BitOrU8x16,
    WrappingAddI32x4,
    WrappingMulI32x4,
    WrappingSubI32x4,
    PackI32x4PairToI16x8Saturating,
    ConcatU8x8,
    NarrowPairI16x8ToU8x16Saturating,
    CmpEqU8x16,
    CmpGtI8x16,
    BitAndU8x16,
    BitAndU32x4,
    BitAndNotU32x4,
    BitXorU32x4,
    BitOrU32x4,
    UnpackLowDoublewordsU32x4,
    UnpackHighDoublewordsU32x4,
    UnpackLowQuadwordsU32x4,
    UnpackHighQuadwordsU32x4,
    WrappingSubU8x16,
    MinU8x16,
    MaxU8x16,
    CmpEqU32x4,
    CmpGtI32x4,
    MulHighI16x8,
    MulHighRoundScaleI16x8,
    WrappingAddU64x2,
    WrappingSubU64x2,
    MaxI16x8,
    CmpEqI16x8,
    WrappingSubU32x4,
    SaturatingAddU8x16,
    SaturatingSubU8x16,
    SaturatingAddI8x16,
    SaturatingSubI8x16,
    SaturatingAddI16x8,
    SaturatingSubI16x8,
    SaturatingAddU16x8,
    SaturatingSubU16x8,
    MinI8x16,
    MaxI8x16,
    MinU16x8,
    MaxU16x8,
    MinI32x4,
    MaxI32x4,
    MinU32x4,
    MaxU32x4,
    AvgU8x16,
    AvgU16x8,
    MulHighU16x8,
    MulAddWordsToI32x4,
    CmpEqU64x2,
    CmpGtI64x2,
    AlignRightBytesU8x16 { count: u8 },
    UnpackLowDoublewordsI32x4,
    UnpackHighDoublewordsI32x4,
    UnpackLowQuadwordsI32x4,
    UnpackHighQuadwordsI32x4,
}

/// One read-only packed array produces a fresh fixed array.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PackedIntegerUnaryOperation {
    ShiftRightArithmeticI16x8 { count: u8 },
    WidenU8x8ToI16x8,
    NarrowI16x8ToU8x8Saturating,
    LoadI16x4ZeroExtend,
    WidenU8x4ToI16x8,
    NarrowI16x8ToU8x4Saturating,
    AbsI16x8,
    ShiftRightArithmeticI32x4 { count: u8 },
    WidenI16x4ToI32x4,
    NarrowI32x4ToI16x4Saturating,
    Deinterleave3U8x16,
    Interleave3U8x16,
    Deinterleave4U8x16,
    Interleave4U8x16,
    Interleave4U8x8,
    WidenDupU8x4ToI16x8,
    RoundingShiftRightArithmeticI32x4 { count: u8 },
    WidenLowI16x8ToI32x4,
    WidenHighI16x8ToI32x4,
    MovemaskU8x16,
    ShiftLeftU32x4 { count: u8 },
    ShiftRightLogicalU32x4 { count: u8 },
    LoadLeU32x4,
    ShiftLeftI16x8 { count: u8 },
    ShiftRightLogicalI16x8 { count: u8 },
    ShiftLeftU64x2 { count: u8 },
    ShiftRightLogicalU64x2 { count: u8 },
    AbsI8x16,
    AbsI32x4,
    ShiftLeftBytesU8x16 { count: u8 },
    ShiftRightBytesU8x16 { count: u8 },
    ShuffleU32x4 { control: u8 },
}

/// Ternary packed integer operations taking three fixed-array inputs and returning a fixed array.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PackedIntegerTernaryOperation {
    TableLookup2U8x16,
}

/// Unary packed IEEE-754 binary32 and binary64 operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PackedFloatUnaryOperation {
    SplatF32x8,
    HsumF32x8,
    SqrtF32x4,
    SqrtF64x2,
    ConvertI32x4ToF32x4,
    ConvertF32x4ToI32x4Saturating,
    NegF32x4,
}

/// Binary packed IEEE-754 binary32 and binary64 operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PackedFloatBinaryOperation {
    AddF32x4,
    SubF32x4,
    MulF32x4,
    AddF32x8,
    SubF32x8,
    MulF32x8,
    DivF32x4,
    AddF64x2,
    SubF64x2,
    MulF64x2,
    DivF64x2,
    CmpEqF32x4,
    CmpLtF32x4,
    CmpLeF32x4,
    CmpEqF64x2,
    CmpLtF64x2,
    CmpLeF64x2,
    MinF32x4,
    MaxF32x4,
    MinF64x2,
    MaxF64x2,
}

/// Ternary packed IEEE-754 binary32 and binary64 fused multiply-add operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PackedFloatTernaryOperation {
    FmaF32x4,
    FmaF32x8,
    FmaF64x2,
    BitSelectF32x4,
}

/// Pure scalar bit-count and byte-order operations on unqualified fixed-width
/// unsigned integers (`u32` and `u64`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ScalarBitOperation {
    TrailingZeros,
    LeadingZeros,
    SwapBytes,
}
