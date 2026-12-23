// Closed catalog of checked packed-integer and SIMD primitives, their x86-64
// `asm` mnemonics, operand/immediate arities, and interleave lane maps for
// `sealed_intrinsics`.

/// The checked packed-integer instructions. Each one is the contract of one
/// `asm` mnemonic in core `assembly_packed_integer.omg`: shared fixed arrays in,
/// one owned array out.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PackedIntegerPrimitive {
    WrappingAddI16x8,
    WrappingSubI16x8,
    UnpackLowWords,
    UnpackHighWords,
    UnpackLowDoublewords,
    UnpackHighDoublewords,
    UnpackLowQuadwords,
    UnpackHighQuadwords,
    ShiftRightI16x8,
    WidenU8x8ToI16x8,
    NarrowI16x8ToU8x8Saturating,
    WidenU8x4ToI16x8,
    NarrowI16x8ToU8x4Saturating,
    LoadI16x4ZeroExtend,
    WrappingAddU8x16,
    MinI16x8,
    CmpGtI16x8,
    BitAndI16x8,
    BitAndNotI16x8,
    AbsI16x8,
    WrappingAddU32x4,
    UdotU8x16ToU32x4,
    BitXorU64x2,
    ClmulStepU64x2,
    AddF32x4,
    SubF32x4,
    MulF32x4,
    FmaF32x4,
    AbsDiffI16x8,
    WrappingMulI16x8,
    ShuffleBytesU8x16,
    BitOrU8x16,
    WrappingAddI32x4,
    WrappingMulI32x4,
    ShiftRightI32x4,
    WidenI16x4ToI32x4,
    NarrowI32x4ToI16x4Saturating,
    WrappingSubI32x4,
    PackI32x4PairToI16x8Saturating,
    Deinterleave3U8x16,
    Interleave3U8x16,
    ConcatU8x8,
    Deinterleave4U8x16,
    Interleave4U8x16,
    Interleave4U8x8,
    NarrowPairI16x8ToU8x16Saturating,
    WidenDupU8x4ToI16x8,
    RoundingShiftRightI32x4,
    WidenLowI16x8ToI32x4,
    WidenHighI16x8ToI32x4,
    CmpEqU8x16,
    CmpGtI8x16,
    BitAndU8x16,
    MovemaskU8x16,
    MovemaskU32x4,
    MovemaskU64x2,
    ShiftLeftU32x4,
    ShiftRightLogicalU32x4,
    BitAndU32x4,
    BitAndNotU32x4,
    BitXorU32x4,
    BitOrU32x4,
    BitAndI32x4,
    BitAndNotI32x4,
    BitOrI32x4,
    BitXorI32x4,
    BitOrI16x8,
    BitXorI16x8,
    BitAndU16x8,
    BitAndNotU16x8,
    BitOrU16x8,
    BitXorU16x8,
    BitAndI8x16,
    BitAndNotI8x16,
    BitOrI8x16,
    BitXorI8x16,
    BitAndNotU8x16,
    ShiftLeftI32x4,
    ShiftRightLogicalI32x4,
    LoadLeU32x4,
    UnpackLowDoublewordsU32x4,
    UnpackHighDoublewordsU32x4,
    UnpackLowQuadwordsU32x4,
    UnpackHighQuadwordsU32x4,
    UnpackLowDoublewordsI32x4,
    UnpackHighDoublewordsI32x4,
    UnpackLowQuadwordsI32x4,
    UnpackHighQuadwordsI32x4,
    AddF32x8,
    AddF32x16,
    SubF32x8,
    MulF32x8,
    MulF32x16,
    FmaF32x8,
    FmaF32x16,
    SplatF32x8,
    HsumF32x8,
    WrappingSubU8x16,
    MinU8x16,
    MaxU8x16,
    CmpEqU32x4,
    CmpGtI32x4,
    DivF32x4,
    AddF64x2,
    SubF64x2,
    MulF64x2,
    DivF64x2,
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
    AvgU8x8,
    AvgU16x8,
    MulHighU16x8,
    MulAddWordsToI32x4,
    CmpEqU64x2,
    CmpGtI64x2,
    SqrtF32x4,
    SqrtF64x2,
    ShiftLeftI16x8,
    ShiftRightLogicalI16x8,
    ShiftLeftU64x2,
    ShiftRightLogicalU64x2,
    CmpEqF32x4,
    CmpLtF32x4,
    CmpLeF32x4,
    CmpEqF64x2,
    CmpLtF64x2,
    CmpLeF64x2,
    FmaF64x2,
    AbsI8x16,
    AbsI32x4,
    ShiftLeftBytesU8x16,
    ShiftRightBytesU8x16,
    ConvertI32x4ToF32x4,
    ConvertF16x4ToF32x4,
    ConvertF16x8ToF32x8,
    ConvertF32x4ToF16x4,
    ConvertF32x8ToF16x8,
    ConvertF32x4ToI32x4Saturating,
    AlignRightBytesU8x16,
    ShuffleU32x4,
    MinF32x4,
    MaxF32x4,
    MinF64x2,
    MaxF64x2,
    TableLookup2U8x16,
    NegF32x4,
    BitSelectF32x4,
    ShuffleF32x4,
    MulAddI16x8,
    MulSubI16x8,
    WidenAddU8x8ToI16x8,
    WidenAddLowU8x16ToI16x8,
    WidenAddHighU8x16ToI16x8,
    WidenMulU8x8ToU16x8,
    WidenMulAddU8x8ToU16x8,
    RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating,
    WrappingAddI16x16,
    WrappingSubI16x16,
    MulAddWordsI16x16ToI32x8,
    WrappingAddI32x8,
    WrappingSubI32x8,
    WrappingMulI32x8,
    PackI32x8PairToI16x16Saturating,
    NarrowPairI16x16ToU8x32Saturating,
    ShiftRightI16x16,
    ShiftRightI32x8,
    WidenU8x16ToI16x16,
    WidenI16x8ToI32x8,
    WrappingAddU8x32,
    WrappingSubU8x32,
    SaturatingAddU8x32,
    SaturatingSubU8x32,
    BitXorU8x32,
    BitAndU8x32,
    BitOrU8x32,
    MinU8x32,
    ShuffleBytesU8x32,
    MaxU8x32,
    EqualU8x32,
    UnpackLowWordsInLanesI16x16,
    UnpackHighWordsInLanesI16x16,
    PackI32x8PairInLanesToI16x16Saturating,
    UdotAddU8x16ToU32x4,
    SdotAddI8x16ToI32x4,
    SdotAddI8x32ToI32x8,
    UsdotAddU8I8x16ToI32x4,
    UsdotAddU8I8x32ToI32x8,
    UsdotAddU8I8x64ToI32x16,
    UnpackLowDoublewordsInLanesI16x16,
    UnpackHighDoublewordsInLanesI16x16,
    UnpackLowQuadwordsInLanesI16x16,
    UnpackHighQuadwordsInLanesI16x16,
    NarrowPairInLanesI16x16ToU8x32Saturating,
    BroadcastPairI16x4ToI16x16,
    ConcatPairU8x16ToU8x32,
    WidenLowInLanesU8x32ToI16x16,
    WidenHighInLanesU8x32ToI16x16,
    LowHalfU8x32,
    HighHalfU8x32,
    LowHalfI16x16,
    HighHalfI16x16,
    LowHalfI32x8,
    HighHalfI32x8,
    CmpGeU16x8,
    CmpGtU16x8,
    SubHalvingU16x8,
    ShiftLanesI16x8,
    ShiftLanesU16x8,
    RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating,
    ReduceAddU8x16,
    ReduceMinU8x16,
    ReduceMaxU8x16,
    ReduceAddI16x8,
    ReduceMinI16x8,
    ReduceMaxI16x8,
    ReduceMinU16x8,
    ReduceMaxU16x8,
    ReduceAddI32x4,
    ReduceMinI32x4,
    ReduceMaxI32x4,
    ReduceMinU32x4,
    ReduceMaxU32x4,
    LoadLeI16x8,
    StoreLeI16x8,
    LoadLeU16x8,
    StoreLeU16x8,
    LoadLeI32x4,
    StoreLeI32x4,
    StoreLeU32x4,
    CastU16x8ToI16x8,
    CastI16x8ToU16x8,
    CastU32x4ToI32x4,
    CastI32x4ToU32x4,
    AbsF32x4,
    AbsF64x2,
    NegF64x2,
    HsumF32x4,
    HminF32x4,
    HmaxF32x4,
    HsumF64x2,
    HminF64x2,
    HmaxF64x2,
    LoadLeF32x4,
    StoreLeF32x4,
    LoadLeF64x2,
    StoreLeF64x2,
    WrappingMulI16x16,
    MulHighRoundScaleI16x16,
    UnpackLowDwordsInLanesI32x8,
    UnpackHighDwordsInLanesI32x8,
    WidenU8x8ToI32x8,
    UnpackLowBytesInLanesU8x32,
    UnpackHighBytesInLanesU8x32,
    UnpackLowWordsInLanesU8x32,
    UnpackHighWordsInLanesU8x32,
    MinI32x8,
    MaxI32x8,
    BitAndI32x8,
    BitOrI32x8,
    ShiftRightLogicalI32x8,
    PermuteVarI32x8,
    BitcastI32x8ToU8x32,
    MinI16x16,
    MaxI16x16,
    BitOrI16x16,
    ShiftLeftI16x16,
    ShiftRightLogicalI16x16,
    BitcastI16x16ToU8x32,
    BitcastU8x32ToI16x16,
    MovemaskU8x32,
    MinF32x8,
    MaxF32x8,
    ConvertF32x8ToI32x8Saturating,
    ConvertI32x8ToF32x8,
    CmpGtI16x16,
    BitAndI16x16,
    BitAndNotI16x16,
    AbsDiffI16x16,
    ConcatPairI16x8ToI16x16,
    ConcatPairI32x4ToI32x8,
    MulHighI16x16,
    MulAddBytesU8x16I8x16SaturatingToI16x8,
    MulAddBytesU8x32I8x32SaturatingToI16x16,
    AlignRightBytesU8x32,
    Permute2x128I16x16,
    LoadLeI32x8,
    CastU64x2ToU8x16,
    CastU8x16ToU64x2,
    UnpackLowBytesU8x16,
    UnpackHighBytesU8x16,
    UnpackLowWordsU8x16,
    UnpackHighWordsU8x16,
    UnpackLowDoublewordsU8x16,
    UnpackHighDoublewordsU8x16,
    UnpackLowQuadwordsU8x16,
    UnpackHighQuadwordsU8x16,
    LowHalfF32x8,
    HighHalfF32x8,
    ConcatPairF32x4ToF32x8,
    NegF32x8,
    CmpEqF32x8,
    CmpLtF32x8,
    CmpLeF32x8,
    BitSelectF32x8,
    SaturatingAddI8x32,
    SaturatingSubI8x32,
    MinI8x32,
    MaxI8x32,
    CmpGtI8x32,
    BitAndNotU8x32,
    AbsI8x32,
    BitcastI8x32ToU8x32,
    BitcastU8x32ToI8x32,
    WrappingAddU16x16,
    WrappingSubU16x16,
    WrappingMulU16x16,
    SaturatingAddU16x16,
    SaturatingSubU16x16,
    MinU16x16,
    MaxU16x16,
    CmpEqU16x16,
    BitAndU16x16,
    BitOrU16x16,
    BitXorU16x16,
    WrappingAddI64x4,
    WrappingSubI64x4,
    CmpEqI64x4,
    CmpGtI64x4,
    BitAndI64x4,
    BitOrI64x4,
    BitXorI64x4,
    WrappingAddU16x32,
    WrappingSubU16x32,
    WrappingMulU16x32,
    SaturatingAddU16x32,
    SaturatingSubU16x32,
    MinU16x32,
    MaxU16x32,
    BitAndU16x32,
    BitOrU16x32,
    BitXorU16x32,
    WrappingAddI64x8,
    WrappingSubI64x8,
    BitAndI64x8,
    BitOrI64x8,
    BitXorI64x8,
    WrappingAddI8x64,
    WrappingSubI8x64,
    SaturatingAddI8x64,
    SaturatingSubI8x64,
    MinI8x64,
    MaxI8x64,
    BitAndI8x64,
    BitOrI8x64,
    BitXorI8x64,
}

macro_rules! packed_integer_mnemonics {
    ($(Self::$variant:ident => $mnemonic:literal,)+) => {
        /// The x86-64 mnemonic that spells this instruction in `asm`; it is also
        /// the name of its contract declaration.
        pub const fn mnemonic(self) -> &'static str {
            match self {
                $(Self::$variant => $mnemonic,)+
            }
        }

        pub fn from_mnemonic(mnemonic: &str) -> Option<Self> {
            match mnemonic {
                $($mnemonic => Some(Self::$variant),)+
                _ => None,
            }
        }
    };
}

impl PackedIntegerPrimitive {
    pub const ALL: [Self; 377] = [
        Self::WrappingAddI16x8,
        Self::WrappingSubI16x8,
        Self::UnpackLowWords,
        Self::UnpackHighWords,
        Self::UnpackLowDoublewords,
        Self::UnpackHighDoublewords,
        Self::UnpackLowQuadwords,
        Self::UnpackHighQuadwords,
        Self::ShiftRightI16x8,
        Self::WidenU8x8ToI16x8,
        Self::NarrowI16x8ToU8x8Saturating,
        Self::WidenU8x4ToI16x8,
        Self::NarrowI16x8ToU8x4Saturating,
        Self::LoadI16x4ZeroExtend,
        Self::WrappingAddU8x16,
        Self::MinI16x8,
        Self::CmpGtI16x8,
        Self::BitAndI16x8,
        Self::BitAndNotI16x8,
        Self::AbsI16x8,
        Self::WrappingAddU32x4,
        Self::UdotU8x16ToU32x4,
        Self::BitXorU64x2,
        Self::ClmulStepU64x2,
        Self::AddF32x4,
        Self::SubF32x4,
        Self::MulF32x4,
        Self::FmaF32x4,
        Self::AbsDiffI16x8,
        Self::WrappingMulI16x8,
        Self::ShuffleBytesU8x16,
        Self::BitOrU8x16,
        Self::WrappingAddI32x4,
        Self::WrappingMulI32x4,
        Self::ShiftRightI32x4,
        Self::WidenI16x4ToI32x4,
        Self::NarrowI32x4ToI16x4Saturating,
        Self::WrappingSubI32x4,
        Self::PackI32x4PairToI16x8Saturating,
        Self::Deinterleave3U8x16,
        Self::Interleave3U8x16,
        Self::ConcatU8x8,
        Self::Deinterleave4U8x16,
        Self::Interleave4U8x16,
        Self::Interleave4U8x8,
        Self::NarrowPairI16x8ToU8x16Saturating,
        Self::WidenDupU8x4ToI16x8,
        Self::RoundingShiftRightI32x4,
        Self::WidenLowI16x8ToI32x4,
        Self::WidenHighI16x8ToI32x4,
        Self::CmpEqU8x16,
        Self::CmpGtI8x16,
        Self::BitAndU8x16,
        Self::MovemaskU8x16,
        Self::MovemaskU32x4,
        Self::MovemaskU64x2,
        Self::ShiftLeftU32x4,
        Self::ShiftRightLogicalU32x4,
        Self::BitAndU32x4,
        Self::BitAndNotU32x4,
        Self::BitXorU32x4,
        Self::BitOrU32x4,
        Self::LoadLeU32x4,
        Self::UnpackLowDoublewordsU32x4,
        Self::UnpackHighDoublewordsU32x4,
        Self::UnpackLowQuadwordsU32x4,
        Self::UnpackHighQuadwordsU32x4,
        Self::UnpackLowDoublewordsI32x4,
        Self::UnpackHighDoublewordsI32x4,
        Self::UnpackLowQuadwordsI32x4,
        Self::UnpackHighQuadwordsI32x4,
        Self::AddF32x8,
        Self::AddF32x16,
        Self::SubF32x8,
        Self::MulF32x8,
        Self::MulF32x16,
        Self::FmaF32x8,
        Self::FmaF32x16,
        Self::SplatF32x8,
        Self::HsumF32x8,
        Self::WrappingSubU8x16,
        Self::MinU8x16,
        Self::MaxU8x16,
        Self::CmpEqU32x4,
        Self::CmpGtI32x4,
        Self::DivF32x4,
        Self::AddF64x2,
        Self::SubF64x2,
        Self::MulF64x2,
        Self::DivF64x2,
        Self::MulHighI16x8,
        Self::MulHighRoundScaleI16x8,
        Self::WrappingAddU64x2,
        Self::WrappingSubU64x2,
        Self::MaxI16x8,
        Self::CmpEqI16x8,
        Self::WrappingSubU32x4,
        Self::SaturatingAddU8x16,
        Self::SaturatingSubU8x16,
        Self::SaturatingAddI8x16,
        Self::SaturatingSubI8x16,
        Self::SaturatingAddI16x8,
        Self::SaturatingSubI16x8,
        Self::SaturatingAddU16x8,
        Self::SaturatingSubU16x8,
        Self::MinI8x16,
        Self::MaxI8x16,
        Self::MinU16x8,
        Self::MaxU16x8,
        Self::MinI32x4,
        Self::MaxI32x4,
        Self::MinU32x4,
        Self::MaxU32x4,
        Self::AvgU8x16,
        Self::AvgU8x8,
        Self::AvgU16x8,
        Self::MulHighU16x8,
        Self::MulAddWordsToI32x4,
        Self::CmpEqU64x2,
        Self::CmpGtI64x2,
        Self::SqrtF32x4,
        Self::SqrtF64x2,
        Self::ShiftLeftI16x8,
        Self::ShiftRightLogicalI16x8,
        Self::ShiftLeftU64x2,
        Self::ShiftRightLogicalU64x2,
        Self::CmpEqF32x4,
        Self::CmpLtF32x4,
        Self::CmpLeF32x4,
        Self::CmpEqF64x2,
        Self::CmpLtF64x2,
        Self::CmpLeF64x2,
        Self::FmaF64x2,
        Self::AbsI8x16,
        Self::AbsI32x4,
        Self::ShiftLeftBytesU8x16,
        Self::ShiftRightBytesU8x16,
        Self::ConvertI32x4ToF32x4,
        Self::ConvertF16x4ToF32x4,
        Self::ConvertF16x8ToF32x8,
        Self::ConvertF32x4ToF16x4,
        Self::ConvertF32x8ToF16x8,
        Self::ConvertF32x4ToI32x4Saturating,
        Self::AlignRightBytesU8x16,
        Self::ShuffleU32x4,
        Self::MinF32x4,
        Self::MaxF32x4,
        Self::MinF64x2,
        Self::MaxF64x2,
        Self::TableLookup2U8x16,
        Self::NegF32x4,
        Self::BitSelectF32x4,
        Self::BitAndI32x4,
        Self::BitAndNotI32x4,
        Self::BitOrI32x4,
        Self::BitXorI32x4,
        Self::BitOrI16x8,
        Self::BitXorI16x8,
        Self::BitAndU16x8,
        Self::BitAndNotU16x8,
        Self::BitOrU16x8,
        Self::BitXorU16x8,
        Self::BitAndI8x16,
        Self::BitAndNotI8x16,
        Self::BitOrI8x16,
        Self::BitXorI8x16,
        Self::BitAndNotU8x16,
        Self::ShiftLeftI32x4,
        Self::ShiftRightLogicalI32x4,
        Self::ShuffleF32x4,
        Self::MulAddI16x8,
        Self::MulSubI16x8,
        Self::WidenAddU8x8ToI16x8,
        Self::WidenAddLowU8x16ToI16x8,
        Self::WidenAddHighU8x16ToI16x8,
        Self::WidenMulU8x8ToU16x8,
        Self::WidenMulAddU8x8ToU16x8,
        Self::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating,
        Self::WrappingAddI16x16,
        Self::WrappingSubI16x16,
        Self::MulAddWordsI16x16ToI32x8,
        Self::WrappingAddI32x8,
        Self::WrappingSubI32x8,
        Self::WrappingMulI32x8,
        Self::PackI32x8PairToI16x16Saturating,
        Self::NarrowPairI16x16ToU8x32Saturating,
        Self::ShiftRightI16x16,
        Self::ShiftRightI32x8,
        Self::WidenU8x16ToI16x16,
        Self::WidenI16x8ToI32x8,
        Self::WrappingAddU8x32,
        Self::WrappingSubU8x32,
        Self::SaturatingAddU8x32,
        Self::SaturatingSubU8x32,
        Self::BitXorU8x32,
        Self::BitAndU8x32,
        Self::BitOrU8x32,
        Self::MinU8x32,
        Self::ShuffleBytesU8x32,
        Self::MaxU8x32,
        Self::EqualU8x32,
        Self::UnpackLowWordsInLanesI16x16,
        Self::UnpackHighWordsInLanesI16x16,
        Self::PackI32x8PairInLanesToI16x16Saturating,
        Self::UdotAddU8x16ToU32x4,
        Self::SdotAddI8x16ToI32x4,
        Self::SdotAddI8x32ToI32x8,
        Self::UsdotAddU8I8x16ToI32x4,
        Self::UsdotAddU8I8x32ToI32x8,
        Self::UsdotAddU8I8x64ToI32x16,
        Self::UnpackLowDoublewordsInLanesI16x16,
        Self::UnpackHighDoublewordsInLanesI16x16,
        Self::UnpackLowQuadwordsInLanesI16x16,
        Self::UnpackHighQuadwordsInLanesI16x16,
        Self::NarrowPairInLanesI16x16ToU8x32Saturating,
        Self::BroadcastPairI16x4ToI16x16,
        Self::ConcatPairU8x16ToU8x32,
        Self::WidenLowInLanesU8x32ToI16x16,
        Self::WidenHighInLanesU8x32ToI16x16,
        Self::LowHalfU8x32,
        Self::HighHalfU8x32,
        Self::LowHalfI16x16,
        Self::HighHalfI16x16,
        Self::LowHalfI32x8,
        Self::HighHalfI32x8,
        Self::CmpGeU16x8,
        Self::CmpGtU16x8,
        Self::SubHalvingU16x8,
        Self::ShiftLanesI16x8,
        Self::ShiftLanesU16x8,
        Self::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating,
        Self::ReduceAddU8x16,
        Self::ReduceMinU8x16,
        Self::ReduceMaxU8x16,
        Self::ReduceAddI16x8,
        Self::ReduceMinI16x8,
        Self::ReduceMaxI16x8,
        Self::ReduceMinU16x8,
        Self::ReduceMaxU16x8,
        Self::ReduceAddI32x4,
        Self::ReduceMinI32x4,
        Self::ReduceMaxI32x4,
        Self::ReduceMinU32x4,
        Self::ReduceMaxU32x4,
        Self::LoadLeI16x8,
        Self::StoreLeI16x8,
        Self::LoadLeU16x8,
        Self::StoreLeU16x8,
        Self::LoadLeI32x4,
        Self::StoreLeI32x4,
        Self::StoreLeU32x4,
        Self::CastU16x8ToI16x8,
        Self::CastI16x8ToU16x8,
        Self::CastU32x4ToI32x4,
        Self::CastI32x4ToU32x4,
        Self::AbsF32x4,
        Self::AbsF64x2,
        Self::NegF64x2,
        Self::HsumF32x4,
        Self::HminF32x4,
        Self::HmaxF32x4,
        Self::HsumF64x2,
        Self::HminF64x2,
        Self::HmaxF64x2,
        Self::LoadLeF32x4,
        Self::StoreLeF32x4,
        Self::LoadLeF64x2,
        Self::StoreLeF64x2,
        Self::WrappingMulI16x16,
        Self::MulHighRoundScaleI16x16,
        Self::UnpackLowDwordsInLanesI32x8,
        Self::UnpackHighDwordsInLanesI32x8,
        Self::WidenU8x8ToI32x8,
        Self::UnpackLowBytesInLanesU8x32,
        Self::UnpackHighBytesInLanesU8x32,
        Self::UnpackLowWordsInLanesU8x32,
        Self::UnpackHighWordsInLanesU8x32,
        Self::MinI32x8,
        Self::MaxI32x8,
        Self::BitAndI32x8,
        Self::BitOrI32x8,
        Self::ShiftRightLogicalI32x8,
        Self::PermuteVarI32x8,
        Self::BitcastI32x8ToU8x32,
        Self::MinI16x16,
        Self::MaxI16x16,
        Self::BitOrI16x16,
        Self::ShiftLeftI16x16,
        Self::ShiftRightLogicalI16x16,
        Self::BitcastI16x16ToU8x32,
        Self::BitcastU8x32ToI16x16,
        Self::MovemaskU8x32,
        Self::MinF32x8,
        Self::MaxF32x8,
        Self::ConvertF32x8ToI32x8Saturating,
        Self::ConvertI32x8ToF32x8,
        Self::CmpGtI16x16,
        Self::BitAndI16x16,
        Self::BitAndNotI16x16,
        Self::AbsDiffI16x16,
        Self::ConcatPairI16x8ToI16x16,
        Self::ConcatPairI32x4ToI32x8,
        Self::MulHighI16x16,
        Self::MulAddBytesU8x16I8x16SaturatingToI16x8,
        Self::MulAddBytesU8x32I8x32SaturatingToI16x16,
        Self::AlignRightBytesU8x32,
        Self::Permute2x128I16x16,
        Self::LoadLeI32x8,
        Self::CastU64x2ToU8x16,
        Self::CastU8x16ToU64x2,
        Self::UnpackLowBytesU8x16,
        Self::UnpackHighBytesU8x16,
        Self::UnpackLowWordsU8x16,
        Self::UnpackHighWordsU8x16,
        Self::UnpackLowDoublewordsU8x16,
        Self::UnpackHighDoublewordsU8x16,
        Self::UnpackLowQuadwordsU8x16,
        Self::UnpackHighQuadwordsU8x16,
        Self::LowHalfF32x8,
        Self::HighHalfF32x8,
        Self::ConcatPairF32x4ToF32x8,
        Self::NegF32x8,
        Self::CmpEqF32x8,
        Self::CmpLtF32x8,
        Self::CmpLeF32x8,
        Self::BitSelectF32x8,
        Self::SaturatingAddI8x32,
        Self::SaturatingSubI8x32,
        Self::MinI8x32,
        Self::MaxI8x32,
        Self::CmpGtI8x32,
        Self::BitAndNotU8x32,
        Self::AbsI8x32,
        Self::BitcastI8x32ToU8x32,
        Self::BitcastU8x32ToI8x32,
        Self::WrappingAddU16x16,
        Self::WrappingSubU16x16,
        Self::WrappingMulU16x16,
        Self::SaturatingAddU16x16,
        Self::SaturatingSubU16x16,
        Self::MinU16x16,
        Self::MaxU16x16,
        Self::CmpEqU16x16,
        Self::BitAndU16x16,
        Self::BitOrU16x16,
        Self::BitXorU16x16,
        Self::WrappingAddI64x4,
        Self::WrappingSubI64x4,
        Self::CmpEqI64x4,
        Self::CmpGtI64x4,
        Self::BitAndI64x4,
        Self::BitOrI64x4,
        Self::BitXorI64x4,
        Self::WrappingAddU16x32,
        Self::WrappingSubU16x32,
        Self::WrappingMulU16x32,
        Self::SaturatingAddU16x32,
        Self::SaturatingSubU16x32,
        Self::MinU16x32,
        Self::MaxU16x32,
        Self::BitAndU16x32,
        Self::BitOrU16x32,
        Self::BitXorU16x32,
        Self::WrappingAddI64x8,
        Self::WrappingSubI64x8,
        Self::BitAndI64x8,
        Self::BitOrI64x8,
        Self::BitXorI64x8,
        Self::WrappingAddI8x64,
        Self::WrappingSubI8x64,
        Self::SaturatingAddI8x64,
        Self::SaturatingSubI8x64,
        Self::MinI8x64,
        Self::MaxI8x64,
        Self::BitAndI8x64,
        Self::BitOrI8x64,
        Self::BitXorI8x64,
    ];

    packed_integer_mnemonics! {
        Self::WrappingAddI16x8 => "vpaddw",
            Self::WrappingSubI16x8 => "vpsubw",
            Self::UnpackLowWords => "vpunpcklwd",
            Self::UnpackHighWords => "vpunpckhwd",
            Self::UnpackLowDoublewords => "vpunpckldq",
            Self::UnpackHighDoublewords => "vpunpckhdq",
            Self::UnpackLowQuadwords => "vpunpcklqdq",
            Self::UnpackHighQuadwords => "vpunpckhqdq",
            Self::ShiftRightI16x8 => "vpsraw",
            Self::WidenU8x8ToI16x8 => "vpmovzxbw",
            Self::NarrowI16x8ToU8x8Saturating => "vpackuswb",
            // The four-byte forms are the x86-64 pairs `vmovd` + `vpmovzxbw`
            // and `vpackuswb` + `vmovd`, which read or write exactly four
            // bytes; the eight-byte mnemonics would touch eight.
            Self::WidenU8x4ToI16x8 => "vpmovzxbw_low4",
            Self::NarrowI16x8ToU8x4Saturating => "vpackuswb_low4",
            Self::LoadI16x4ZeroExtend => "vmovq",
            Self::WrappingAddU8x16 => "vpaddb",
            Self::MinI16x8 => "vpminsw",
            Self::CmpGtI16x8 => "vpcmpgtw",
            Self::BitAndI16x8 => "vpand",
            Self::BitAndNotI16x8 => "vpandn",
            Self::AbsI16x8 => "vpabsw",
            Self::WrappingAddU32x4 => "vpaddd",
            Self::UdotU8x16ToU32x4 => "vudot",
            Self::BitXorU64x2 => "vpxor",
            Self::ClmulStepU64x2 => "vclmul_step",
            Self::AddF32x4 => "vaddps",
            Self::SubF32x4 => "vsubps",
            Self::MulF32x4 => "vmulps",
            Self::FmaF32x4 => "vfmaddps",
            Self::AbsDiffI16x8 => "vpabsdiffw",
            Self::WrappingMulI16x8 => "vpmullw",
            Self::ShuffleBytesU8x16 => "vpshufb",
            Self::BitOrU8x16 => "vpor",
            Self::WrappingAddI32x4 => "vpaddd_i32",
            Self::WrappingMulI32x4 => "vpmulld",
            Self::ShiftRightI32x4 => "vpsrad",
            Self::WidenI16x4ToI32x4 => "vpmovsxwd_low4",
            Self::NarrowI32x4ToI16x4Saturating => "vpackssdw_low4",
            Self::WrappingSubI32x4 => "vpsubd_i32",
            Self::PackI32x4PairToI16x8Saturating => "vpackssdw_i16x8",
            Self::Deinterleave3U8x16 => "vdeinterleave3_u8x16",
            Self::Interleave3U8x16 => "vinterleave3_u8x16",
            Self::ConcatU8x8 => "vconcat_u8x8",
            Self::Deinterleave4U8x16 => "vdeinterleave4_u8x16",
            Self::Interleave4U8x16 => "vinterleave4_u8x16",
            Self::Interleave4U8x8 => "vinterleave4_u8x8",
            Self::NarrowPairI16x8ToU8x16Saturating => "vpackuswb_u8x16",
            Self::WidenDupU8x4ToI16x8 => "vwiden_dup_u8x4_i16x8",
            Self::RoundingShiftRightI32x4 => "vsrshrd",
            Self::WidenLowI16x8ToI32x4 => "vwiden_low_i16x8",
            Self::WidenHighI16x8ToI32x4 => "vwiden_high_i16x8",
            Self::CmpEqU8x16 => "vpcmpeqb",
            Self::CmpGtI8x16 => "vpcmpgtb",
            Self::BitAndU8x16 => "vpand_u8x16",
            Self::MovemaskU8x16 => "vpmovmskb",
            Self::MovemaskU32x4 => "vmovmskps",
            Self::MovemaskU64x2 => "vmovmskpd",
            Self::ShiftLeftU32x4 => "vpslld",
            Self::ShiftRightLogicalU32x4 => "vpsrld",
            Self::BitAndU32x4 => "vpand_u32x4",
            Self::BitAndNotU32x4 => "vpandn_u32x4",
            Self::BitXorU32x4 => "vpxor_u32x4",
            Self::BitOrU32x4 => "vpor_u32x4",
            Self::BitAndI32x4 => "vpand_i32x4",
            Self::BitAndNotI32x4 => "vpandn_i32x4",
            Self::BitOrI32x4 => "vpor_i32x4",
            Self::BitXorI32x4 => "vpxor_i32x4",
            Self::BitOrI16x8 => "vpor_i16x8",
            Self::BitXorI16x8 => "vpxor_i16x8",
            Self::BitAndU16x8 => "vpand_u16x8",
            Self::BitAndNotU16x8 => "vpandn_u16x8",
            Self::BitOrU16x8 => "vpor_u16x8",
            Self::BitXorU16x8 => "vpxor_u16x8",
            Self::BitAndI8x16 => "vpand_i8x16",
            Self::BitAndNotI8x16 => "vpandn_i8x16",
            Self::BitOrI8x16 => "vpor_i8x16",
            Self::BitXorI8x16 => "vpxor_i8x16",
            Self::BitAndNotU8x16 => "vpandn_u8x16",
            Self::ShiftLeftI32x4 => "vpslld_i32x4",
            Self::ShiftRightLogicalI32x4 => "vpsrld_i32x4",
            Self::LoadLeU32x4 => "vload_le_u32x4",
            Self::UnpackLowDoublewordsU32x4 => "vpunpckldq_u32x4",
            Self::UnpackHighDoublewordsU32x4 => "vpunpckhdq_u32x4",
            Self::UnpackLowQuadwordsU32x4 => "vpunpcklqdq_u32x4",
            Self::UnpackHighQuadwordsU32x4 => "vpunpckhqdq_u32x4",
            Self::UnpackLowDoublewordsI32x4 => "vpunpckldq_i32x4",
            Self::UnpackHighDoublewordsI32x4 => "vpunpckhdq_i32x4",
            Self::UnpackLowQuadwordsI32x4 => "vpunpcklqdq_i32x4",
            Self::UnpackHighQuadwordsI32x4 => "vpunpckhqdq_i32x4",
            Self::AddF32x8 => "add_f32x8",
            Self::AddF32x16 => "add_f32x16",
            Self::SubF32x8 => "sub_f32x8",
            Self::MulF32x8 => "mul_f32x8",
            Self::MulF32x16 => "mul_f32x16",
            Self::FmaF32x8 => "fma_f32x8",
            Self::FmaF32x16 => "fma_f32x16",
            Self::SplatF32x8 => "splat_f32x8",
            Self::HsumF32x8 => "hsum_f32x8",
            Self::WrappingSubU8x16 => "vpsubb",
            Self::MinU8x16 => "vpminub",
            Self::MaxU8x16 => "vpmaxub",
            Self::CmpEqU32x4 => "vpcmpeqd",
            Self::CmpGtI32x4 => "vpcmpgtd",
            Self::DivF32x4 => "vdivps",
            Self::AddF64x2 => "vaddpd",
            Self::SubF64x2 => "vsubpd",
            Self::MulF64x2 => "vmulpd",
            Self::DivF64x2 => "vdivpd",
            Self::MulHighI16x8 => "vpmulhw",
            Self::MulHighRoundScaleI16x8 => "vpmulhrsw",
            Self::WrappingAddU64x2 => "vpaddq",
            Self::WrappingSubU64x2 => "vpsubq",
            Self::MaxI16x8 => "vpmaxsw",
            Self::CmpEqI16x8 => "vpcmpeqw",
            Self::WrappingSubU32x4 => "vpsubd",
            Self::SaturatingAddU8x16 => "vpaddusb",
            Self::SaturatingSubU8x16 => "vpsubusb",
            Self::SaturatingAddI8x16 => "vpaddsb",
            Self::SaturatingSubI8x16 => "vpsubsb",
            Self::SaturatingAddI16x8 => "vpaddsw",
            Self::SaturatingSubI16x8 => "vpsubsw",
            Self::SaturatingAddU16x8 => "vpaddusw",
            Self::SaturatingSubU16x8 => "vpsubusw",
            Self::MinI8x16 => "vpminsb",
            Self::MaxI8x16 => "vpmaxsb",
            Self::MinU16x8 => "vpminuw",
            Self::MaxU16x8 => "vpmaxuw",
            Self::MinI32x4 => "vpminsd",
            Self::MaxI32x4 => "vpmaxsd",
            Self::MinU32x4 => "vpminud",
            Self::MaxU32x4 => "vpmaxud",
            Self::AvgU8x16 => "vpavgb",
            Self::AvgU8x8 => "vpavgb_u8x8",
            Self::AvgU16x8 => "vpavgw",
            Self::MulHighU16x8 => "vpmulhuw",
            Self::MulAddWordsToI32x4 => "vpmaddwd",
            Self::CmpEqU64x2 => "vpcmpeqq",
            Self::CmpGtI64x2 => "vpcmpgtq",
            Self::SqrtF32x4 => "vsqrtps",
            Self::SqrtF64x2 => "vsqrtpd",
            Self::ShiftLeftI16x8 => "vpsllw",
            Self::ShiftRightLogicalI16x8 => "vpsrlw",
            Self::ShiftLeftU64x2 => "vpsllq",
            Self::ShiftRightLogicalU64x2 => "vpsrlq",
            Self::CmpEqF32x4 => "vcmpeqps",
            Self::CmpLtF32x4 => "vcmpltps",
            Self::CmpLeF32x4 => "vcmpleps",
            Self::CmpEqF64x2 => "vcmpeqpd",
            Self::CmpLtF64x2 => "vcmpltpd",
            Self::CmpLeF64x2 => "vcmplepd",
            Self::FmaF64x2 => "vfmaddpd",
            Self::AbsI8x16 => "vpabsb",
            Self::AbsI32x4 => "vpabsd",
            Self::ShiftLeftBytesU8x16 => "vpslldq",
            Self::ShiftRightBytesU8x16 => "vpsrldq",
            Self::ConvertF16x4ToF32x4 => "vcvtph2ps",
            Self::ConvertF16x8ToF32x8 => "vcvtph2ps_f16x8",
            Self::ConvertF32x4ToF16x4 => "vcvtps2ph",
            Self::ConvertF32x8ToF16x8 => "vcvtps2ph_f32x8",
            Self::ConvertI32x4ToF32x4 => "vcvtdq2ps",
            Self::ConvertF32x4ToI32x4Saturating => "vcvttps2dq",
            Self::AlignRightBytesU8x16 => "vpalignr",
            Self::ShuffleU32x4 => "vpshufd",
            Self::MinF32x4 => "vminps",
            Self::MaxF32x4 => "vmaxps",
            Self::MinF64x2 => "vminpd",
            Self::MaxF64x2 => "vmaxpd",
            Self::TableLookup2U8x16 => "vtbl2_u8x16",
            Self::NegF32x4 => "vnegps",
            Self::BitSelectF32x4 => "vbslps",
            Self::ShuffleF32x4 => "vpshufd_f32x4",
            Self::MulAddI16x8 => "vpmuladdw",
            Self::MulSubI16x8 => "vpmulsubw",
            Self::WidenAddU8x8ToI16x8 => "vuaddl_u8x8",
            Self::WidenAddLowU8x16ToI16x8 => "vuaddl_low_u8x16",
            Self::WidenAddHighU8x16ToI16x8 => "vuaddl_high_u8x16",
            Self::WidenMulU8x8ToU16x8 => "vumull_u8x8",
            Self::WidenMulAddU8x8ToU16x8 => "vumlal_u8x8",
            Self::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating => "vuqrshrn_u16x8",
            Self::WrappingAddI16x16 => "vpaddw_i16x16",
            Self::WrappingSubI16x16 => "vpsubw_i16x16",
            Self::MulAddWordsI16x16ToI32x8 => "vpmaddwd_i16x16",
            Self::WrappingAddI32x8 => "vpaddd_i32x8",
            Self::WrappingSubI32x8 => "vpsubd_i32x8",
            Self::WrappingMulI32x8 => "vpmulld_i32x8",
            Self::PackI32x8PairToI16x16Saturating => "vpackssdw_i32x8",
            Self::NarrowPairI16x16ToU8x32Saturating => "vpackuswb_i16x16",
            Self::ShiftRightI16x16 => "vpsraw_i16x16",
            Self::ShiftRightI32x8 => "vpsrad_i32x8",
            Self::WidenU8x16ToI16x16 => "vpmovzxbw_u8x16",
            Self::WidenI16x8ToI32x8 => "vpmovsxwd_i16x8",
            Self::WrappingAddU8x32 => "vpaddb_u8x32",
            Self::WrappingSubU8x32 => "vpsubb_u8x32",
            Self::SaturatingAddU8x32 => "vpaddusb_u8x32",
            Self::SaturatingSubU8x32 => "vpsubusb_u8x32",
            Self::BitXorU8x32 => "vpxor_u8x32",
            Self::BitAndU8x32 => "vpand_u8x32",
            Self::BitOrU8x32 => "vpor_u8x32",
            Self::MinU8x32 => "vpminub_u8x32",
            Self::ShuffleBytesU8x32 => "vpshufb_u8x32",
            Self::MaxU8x32 => "vpmaxub_u8x32",
            Self::EqualU8x32 => "vpcmpeqb_u8x32",
            Self::UnpackLowWordsInLanesI16x16 => "vpunpcklwd_i16x16",
            Self::UnpackHighWordsInLanesI16x16 => "vpunpckhwd_i16x16",
            Self::PackI32x8PairInLanesToI16x16Saturating => "vpackssdw_in_lanes_i32x8",
            Self::UdotAddU8x16ToU32x4 => "vudot_add",
            Self::SdotAddI8x16ToI32x4 => "vsdot_add",
            Self::SdotAddI8x32ToI32x8 => "vsdot_add_i8x32",
            Self::UsdotAddU8I8x16ToI32x4 => "vusdot_add",
            Self::UsdotAddU8I8x32ToI32x8 => "vusdot_add_u8_i8_x32",
            Self::UsdotAddU8I8x64ToI32x16 => "vusdot_add_u8_i8_x64",
            Self::UnpackLowDoublewordsInLanesI16x16 => "vpunpckldq_i16x16",
            Self::UnpackHighDoublewordsInLanesI16x16 => "vpunpckhdq_i16x16",
            Self::UnpackLowQuadwordsInLanesI16x16 => "vpunpcklqdq_i16x16",
            Self::UnpackHighQuadwordsInLanesI16x16 => "vpunpckhqdq_i16x16",
            Self::NarrowPairInLanesI16x16ToU8x32Saturating => "vpackuswb_in_lanes_i16x16",
            Self::BroadcastPairI16x4ToI16x16 => "vpbroadcastq_pair_i16x16",
            Self::ConcatPairU8x16ToU8x32 => "vinserti128_u8x32",
            Self::WidenLowInLanesU8x32ToI16x16 => "vpunpcklbw_zero_u8x32",
            Self::WidenHighInLanesU8x32ToI16x16 => "vpunpckhbw_zero_u8x32",
            Self::LowHalfU8x32 => "vextracti128_low_u8x32",
            Self::HighHalfU8x32 => "vextracti128_high_u8x32",
            Self::LowHalfI16x16 => "vextracti128_low_i16x16",
            Self::HighHalfI16x16 => "vextracti128_high_i16x16",
            Self::LowHalfI32x8 => "vextracti128_low_i32x8",
            Self::HighHalfI32x8 => "vextracti128_high_i32x8",
            Self::CmpGeU16x8 => "vpcmpgeuw",
            Self::CmpGtU16x8 => "vpcmpgtuw",
            Self::SubHalvingU16x8 => "vuhsubw",
            Self::ShiftLanesI16x8 => "vsshlw",
            Self::ShiftLanesU16x8 => "vushlw",
            Self::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating => "vsqrshrun_i16x8",
            Self::ReduceAddU8x16 => "vaddv_u8x16",
            Self::ReduceMinU8x16 => "vuminv_u8x16",
            Self::ReduceMaxU8x16 => "vumaxv_u8x16",
            Self::ReduceAddI16x8 => "vaddv_i16x8",
            Self::ReduceMinI16x8 => "vsminv_i16x8",
            Self::ReduceMaxI16x8 => "vsmaxv_i16x8",
            Self::ReduceMinU16x8 => "vuminv_u16x8",
            Self::ReduceMaxU16x8 => "vumaxv_u16x8",
            Self::ReduceAddI32x4 => "vaddv_i32x4",
            Self::ReduceMinI32x4 => "vsminv_i32x4",
            Self::ReduceMaxI32x4 => "vsmaxv_i32x4",
            Self::ReduceMinU32x4 => "vuminv_u32x4",
            Self::ReduceMaxU32x4 => "vumaxv_u32x4",
            Self::LoadLeI16x8 => "vload_le_i16x8",
            Self::StoreLeI16x8 => "vstore_le_i16x8",
            Self::LoadLeU16x8 => "vload_le_u16x8",
            Self::StoreLeU16x8 => "vstore_le_u16x8",
            Self::LoadLeI32x4 => "vload_le_i32x4",
            Self::StoreLeI32x4 => "vstore_le_i32x4",
            Self::StoreLeU32x4 => "vstore_le_u32x4",
            Self::CastU16x8ToI16x8 => "vcast_u16x8_to_i16x8",
            Self::CastI16x8ToU16x8 => "vcast_i16x8_to_u16x8",
            Self::CastU32x4ToI32x4 => "vcast_u32x4_to_i32x4",
            Self::CastI32x4ToU32x4 => "vcast_i32x4_to_u32x4",
            Self::AbsF32x4 => "vabsps",
            Self::AbsF64x2 => "vabspd",
            Self::NegF64x2 => "vnegpd",
            Self::HsumF32x4 => "hsum_f32x4",
            Self::HminF32x4 => "hmin_f32x4",
            Self::HmaxF32x4 => "hmax_f32x4",
            Self::HsumF64x2 => "hsum_f64x2",
            Self::HminF64x2 => "hmin_f64x2",
            Self::HmaxF64x2 => "hmax_f64x2",
            Self::LoadLeF32x4 => "vload_le_f32x4",
            Self::StoreLeF32x4 => "vstore_le_f32x4",
            Self::LoadLeF64x2 => "vload_le_f64x2",
            Self::StoreLeF64x2 => "vstore_le_f64x2",
            Self::WrappingMulI16x16 => "vpmullw_i16x16",
            Self::MulHighRoundScaleI16x16 => "vpmulhrsw_i16x16",
            Self::UnpackLowDwordsInLanesI32x8 => "vpunpckldq_i32x8",
            Self::UnpackHighDwordsInLanesI32x8 => "vpunpckhdq_i32x8",
            Self::WidenU8x8ToI32x8 => "vpmovzxbd_u8x8",
            Self::UnpackLowBytesInLanesU8x32 => "vpunpcklbw_u8x32",
            Self::UnpackHighBytesInLanesU8x32 => "vpunpckhbw_u8x32",
            Self::UnpackLowWordsInLanesU8x32 => "vpunpcklwd_u8x32",
            Self::UnpackHighWordsInLanesU8x32 => "vpunpckhwd_u8x32",
            Self::MinI32x8 => "vpminsd_i32x8",
            Self::MaxI32x8 => "vpmaxsd_i32x8",
            Self::BitAndI32x8 => "vpand_i32x8",
            Self::BitOrI32x8 => "vpor_i32x8",
            Self::ShiftRightLogicalI32x8 => "vpsrld_i32x8",
            Self::PermuteVarI32x8 => "vpermd_i32x8",
            Self::LoadLeI32x8 => "vload_le_i32x8",
            Self::BitcastI32x8ToU8x32 => "bitcast_i32x8_to_u8x32",
            Self::MinI16x16 => "vpminsw_i16x16",
            Self::MaxI16x16 => "vpmaxsw_i16x16",
            Self::BitOrI16x16 => "vpor_i16x16",
            Self::ShiftLeftI16x16 => "vpsllw_i16x16",
            Self::ShiftRightLogicalI16x16 => "vpsrlw_i16x16",
            Self::BitcastI16x16ToU8x32 => "bitcast_i16x16_to_u8x32",
            Self::BitcastU8x32ToI16x16 => "bitcast_u8x32_to_i16x16",
            Self::MovemaskU8x32 => "vpmovmskb_u8x32",
            Self::MinF32x8 => "min_f32x8",
            Self::MaxF32x8 => "max_f32x8",
            Self::ConvertF32x8ToI32x8Saturating => "vcvttps2dq_f32x8",
            Self::ConvertI32x8ToF32x8 => "vcvtdq2ps_i32x8",
            Self::CmpGtI16x16 => "vpcmpgtw_i16x16",
            Self::BitAndI16x16 => "vpand_i16x16",
            Self::BitAndNotI16x16 => "vpandn_i16x16",
            Self::AbsDiffI16x16 => "abs_diff_i16x16",
            Self::ConcatPairI16x8ToI16x16 => "vinserti128_i16x16",
            Self::ConcatPairI32x4ToI32x8 => "vinserti128_i32x8",
            Self::MulHighI16x16 => "vpmulhw_i16x16",
            Self::MulAddBytesU8x16I8x16SaturatingToI16x8 => "vpmaddubsw",
            Self::MulAddBytesU8x32I8x32SaturatingToI16x16 => "vpmaddubsw_i16x16",
            Self::AlignRightBytesU8x32 => "vpalignr_u8x32",
            Self::Permute2x128I16x16 => "vperm2i128_i16x16",
            Self::CastU64x2ToU8x16 => "vcast_u64x2_to_u8x16",
            Self::CastU8x16ToU64x2 => "vcast_u8x16_to_u64x2",
            Self::UnpackLowBytesU8x16 => "vpunpcklbw_u8x16",
            Self::UnpackHighBytesU8x16 => "vpunpckhbw_u8x16",
            Self::UnpackLowWordsU8x16 => "vpunpcklwd_u8x16",
            Self::UnpackHighWordsU8x16 => "vpunpckhwd_u8x16",
            Self::UnpackLowDoublewordsU8x16 => "vpunpckldq_u8x16",
            Self::UnpackHighDoublewordsU8x16 => "vpunpckhdq_u8x16",
            Self::UnpackLowQuadwordsU8x16 => "vpunpcklqdq_u8x16",
            Self::UnpackHighQuadwordsU8x16 => "vpunpckhqdq_u8x16",
            Self::LowHalfF32x8 => "vextractf128_low_f32x8",
            Self::HighHalfF32x8 => "vextractf128_high_f32x8",
            Self::ConcatPairF32x4ToF32x8 => "vinsertf128_f32x8",
            Self::NegF32x8 => "vnegps_f32x8",
            Self::CmpEqF32x8 => "vcmpeqps_f32x8",
            Self::CmpLtF32x8 => "vcmpltps_f32x8",
            Self::CmpLeF32x8 => "vcmpleps_f32x8",
            Self::BitSelectF32x8 => "vbsl_f32x8",
            Self::SaturatingAddI8x32 => "vpaddsb_i8x32",
            Self::SaturatingSubI8x32 => "vpsubsb_i8x32",
            Self::MinI8x32 => "vpminsb_i8x32",
            Self::MaxI8x32 => "vpmaxsb_i8x32",
            Self::CmpGtI8x32 => "vpcmpgtb_i8x32",
            Self::BitAndNotU8x32 => "vpandn_u8x32",
            Self::AbsI8x32 => "vpabsb_i8x32",
            Self::BitcastI8x32ToU8x32 => "bitcast_i8x32_to_u8x32",
            Self::BitcastU8x32ToI8x32 => "bitcast_u8x32_to_i8x32",
            Self::WrappingAddU16x16 => "vpaddw_u16x16",
            Self::WrappingSubU16x16 => "vpsubw_u16x16",
            Self::WrappingMulU16x16 => "vpmullw_u16x16",
            Self::SaturatingAddU16x16 => "vpaddusw_u16x16",
            Self::SaturatingSubU16x16 => "vpsubusw_u16x16",
            Self::MinU16x16 => "vpminuw_u16x16",
            Self::MaxU16x16 => "vpmaxuw_u16x16",
            Self::CmpEqU16x16 => "vpcmpeqw_u16x16",
            Self::BitAndU16x16 => "vpand_u16x16",
            Self::BitOrU16x16 => "vpor_u16x16",
            Self::BitXorU16x16 => "vpxor_u16x16",
            Self::WrappingAddI64x4 => "vpaddq_i64x4",
            Self::WrappingSubI64x4 => "vpsubq_i64x4",
            Self::CmpEqI64x4 => "vpcmpeqq_i64x4",
            Self::CmpGtI64x4 => "vpcmpgtq_i64x4",
            Self::BitAndI64x4 => "vpand_i64x4",
            Self::BitOrI64x4 => "vpor_i64x4",
            Self::BitXorI64x4 => "vpxor_i64x4",
            Self::WrappingAddU16x32 => "vpaddw_u16x32",
            Self::WrappingSubU16x32 => "vpsubw_u16x32",
            Self::WrappingMulU16x32 => "vpmullw_u16x32",
            Self::SaturatingAddU16x32 => "vpaddusw_u16x32",
            Self::SaturatingSubU16x32 => "vpsubusw_u16x32",
            Self::MinU16x32 => "vpminuw_u16x32",
            Self::MaxU16x32 => "vpmaxuw_u16x32",
            Self::BitAndU16x32 => "vpand_u16x32",
            Self::BitOrU16x32 => "vpor_u16x32",
            Self::BitXorU16x32 => "vpxor_u16x32",
            Self::WrappingAddI64x8 => "vpaddq_i64x8",
            Self::WrappingSubI64x8 => "vpsubq_i64x8",
            Self::BitAndI64x8 => "vpand_i64x8",
            Self::BitOrI64x8 => "vpor_i64x8",
            Self::BitXorI64x8 => "vpxor_i64x8",
            Self::WrappingAddI8x64 => "vpaddb_i8x64",
            Self::WrappingSubI8x64 => "vpsubb_i8x64",
            Self::SaturatingAddI8x64 => "vpaddsb_i8x64",
            Self::SaturatingSubI8x64 => "vpsubsb_i8x64",
            Self::MinI8x64 => "vpminsb_i8x64",
            Self::MaxI8x64 => "vpmaxsb_i8x64",
            Self::BitAndI8x64 => "vpand_i8x64",
            Self::BitOrI8x64 => "vpor_i8x64",
            Self::BitXorI8x64 => "vpxor_i8x64",
    }

    pub fn inputs(self) -> usize {
        match self {
            Self::WrappingAddI16x8
            | Self::WrappingSubI16x8
            | Self::UnpackLowWords
            | Self::UnpackHighWords
            | Self::UnpackLowDoublewords
            | Self::UnpackHighDoublewords
            | Self::UnpackLowQuadwords
            | Self::UnpackHighQuadwords
            | Self::UnpackLowBytesU8x16
            | Self::UnpackHighBytesU8x16
            | Self::UnpackLowWordsU8x16
            | Self::UnpackHighWordsU8x16
            | Self::UnpackLowDoublewordsU8x16
            | Self::UnpackHighDoublewordsU8x16
            | Self::UnpackLowQuadwordsU8x16
            | Self::UnpackHighQuadwordsU8x16
            | Self::WrappingAddU8x16
            | Self::AlignRightBytesU8x16
            | Self::MinI16x8
            | Self::CmpGtI16x8
            | Self::BitAndI16x8
            | Self::BitAndNotI16x8
            | Self::WrappingAddU32x4
            | Self::UdotU8x16ToU32x4
            | Self::BitXorU64x2
            | Self::ClmulStepU64x2
            | Self::AddF32x4
            | Self::SubF32x4
            | Self::MulF32x4
            | Self::AbsDiffI16x8
            | Self::WrappingMulI16x8
            | Self::ShuffleBytesU8x16
            | Self::BitOrU8x16
            | Self::WrappingAddI32x4
            | Self::WrappingMulI32x4
            | Self::WrappingSubI32x4
            | Self::PackI32x4PairToI16x8Saturating
            | Self::ConcatU8x8
            | Self::NarrowPairI16x8ToU8x16Saturating
            | Self::CmpEqU8x16
            | Self::CmpGtI8x16
            | Self::BitAndU8x16
            | Self::BitAndU32x4
            | Self::BitAndNotU32x4
            | Self::BitXorU32x4
            | Self::BitOrU32x4
            | Self::BitAndI32x4
            | Self::BitAndNotI32x4
            | Self::BitOrI32x4
            | Self::BitXorI32x4
            | Self::BitOrI16x8
            | Self::BitXorI16x8
            | Self::BitAndU16x8
            | Self::BitAndNotU16x8
            | Self::BitOrU16x8
            | Self::BitXorU16x8
            | Self::BitAndI8x16
            | Self::BitAndNotI8x16
            | Self::BitOrI8x16
            | Self::BitXorI8x16
            | Self::BitAndNotU8x16
            | Self::UnpackLowDoublewordsU32x4
            | Self::UnpackHighDoublewordsU32x4
            | Self::UnpackLowQuadwordsU32x4
            | Self::UnpackHighQuadwordsU32x4
            | Self::UnpackLowDoublewordsI32x4
            | Self::UnpackHighDoublewordsI32x4
            | Self::UnpackLowQuadwordsI32x4
            | Self::UnpackHighQuadwordsI32x4
            | Self::AddF32x16
            | Self::AddF32x8
            | Self::SubF32x8
            | Self::MulF32x16
            | Self::MulF32x8
            | Self::MinF32x8
            | Self::MaxF32x8
            | Self::WrappingSubU8x16
            | Self::MinU8x16
            | Self::MaxU8x16
            | Self::CmpEqU32x4
            | Self::CmpGtI32x4
            | Self::DivF32x4
            | Self::AddF64x2
            | Self::SubF64x2
            | Self::MulF64x2
            | Self::DivF64x2
            | Self::MulHighI16x8
            | Self::MulHighRoundScaleI16x8
            | Self::WrappingAddU64x2
            | Self::WrappingSubU64x2
            | Self::MaxI16x8
            | Self::CmpEqI16x8
            | Self::WrappingSubU32x4
            | Self::SaturatingAddU8x16
            | Self::SaturatingSubU8x16
            | Self::SaturatingAddI8x16
            | Self::SaturatingSubI8x16
            | Self::SaturatingAddI16x8
            | Self::SaturatingSubI16x8
            | Self::SaturatingAddU16x8
            | Self::SaturatingSubU16x8
            | Self::MinI8x16
            | Self::MaxI8x16
            | Self::MinU16x8
            | Self::MaxU16x8
            | Self::MinI32x4
            | Self::MaxI32x4
            | Self::MinU32x4
            | Self::MaxU32x4
            | Self::AvgU8x16
            | Self::AvgU8x8
            | Self::AvgU16x8
            | Self::MulHighU16x8
            | Self::MulAddWordsToI32x4
            | Self::CmpEqU64x2
            | Self::CmpGtI64x2
            | Self::CmpEqF32x4
            | Self::CmpLtF32x4
            | Self::CmpLeF32x4
            | Self::CmpEqF64x2
            | Self::CmpLtF64x2
            | Self::CmpLeF64x2
            | Self::MinF32x4
            | Self::MaxF32x4
            | Self::MinF64x2
            | Self::MaxF64x2
            | Self::WidenAddU8x8ToI16x8
            | Self::WidenAddLowU8x16ToI16x8
            | Self::WidenAddHighU8x16ToI16x8
            | Self::WidenMulU8x8ToU16x8
            | Self::WrappingAddI16x16
            | Self::WrappingSubI16x16
            | Self::MulAddWordsI16x16ToI32x8
            | Self::WrappingAddI32x8
            | Self::WrappingSubI32x8
            | Self::WrappingMulI32x8
            | Self::PackI32x8PairToI16x16Saturating
            | Self::NarrowPairI16x16ToU8x32Saturating
            | Self::WrappingAddU8x32
            | Self::WrappingSubU8x32
            | Self::SaturatingAddU8x32
            | Self::SaturatingAddI8x32
            | Self::WrappingAddU16x16
            | Self::WrappingSubU16x16
            | Self::WrappingMulU16x16
            | Self::SaturatingAddU16x16
            | Self::SaturatingSubU16x16
            | Self::MinU16x16
            | Self::MaxU16x16
            | Self::CmpEqU16x16
            | Self::BitAndU16x16
            | Self::BitOrU16x16
            | Self::BitXorU16x16
            | Self::WrappingAddI64x4
            | Self::WrappingSubI64x4
            | Self::CmpEqI64x4
            | Self::CmpGtI64x4
            | Self::BitAndI64x4
            | Self::BitOrI64x4
            | Self::BitXorI64x4
            | Self::WrappingAddU16x32
            | Self::WrappingSubU16x32
            | Self::WrappingMulU16x32
            | Self::SaturatingAddU16x32
            | Self::SaturatingSubU16x32
            | Self::MinU16x32
            | Self::MaxU16x32
            | Self::BitAndU16x32
            | Self::BitOrU16x32
            | Self::BitXorU16x32
            | Self::WrappingAddI64x8
            | Self::WrappingSubI64x8
            | Self::BitAndI64x8
            | Self::BitOrI64x8
            | Self::BitXorI64x8
            | Self::WrappingAddI8x64
            | Self::WrappingSubI8x64
            | Self::SaturatingAddI8x64
            | Self::SaturatingSubI8x64
            | Self::MinI8x64
            | Self::MaxI8x64
            | Self::BitAndI8x64
            | Self::BitOrI8x64
            | Self::BitXorI8x64
            | Self::SaturatingSubI8x32
            | Self::MinI8x32
            | Self::MaxI8x32
            | Self::CmpGtI8x32
            | Self::BitAndNotU8x32
            | Self::SaturatingSubU8x32
            | Self::BitXorU8x32
            | Self::BitAndU8x32
            | Self::BitOrU8x32
            | Self::MinU8x32
            | Self::ShuffleBytesU8x32
            | Self::MaxU8x32
            | Self::EqualU8x32
            | Self::UnpackLowWordsInLanesI16x16
            | Self::UnpackHighWordsInLanesI16x16
            | Self::PackI32x8PairInLanesToI16x16Saturating
            | Self::UnpackLowDoublewordsInLanesI16x16
            | Self::UnpackHighDoublewordsInLanesI16x16
            | Self::UnpackLowQuadwordsInLanesI16x16
            | Self::UnpackHighQuadwordsInLanesI16x16
            | Self::NarrowPairInLanesI16x16ToU8x32Saturating
            | Self::BroadcastPairI16x4ToI16x16
            | Self::ConcatPairU8x16ToU8x32
            | Self::ConcatPairI16x8ToI16x16
            | Self::ConcatPairI32x4ToI32x8
            | Self::CmpGeU16x8
            | Self::CmpGtU16x8
            | Self::SubHalvingU16x8
            | Self::ShiftLanesI16x8
            | Self::ShiftLanesU16x8
            | Self::WrappingMulI16x16
            | Self::MulHighRoundScaleI16x16
            | Self::UnpackLowDwordsInLanesI32x8
            | Self::UnpackHighDwordsInLanesI32x8
            | Self::UnpackLowBytesInLanesU8x32
            | Self::UnpackHighBytesInLanesU8x32
            | Self::UnpackLowWordsInLanesU8x32
            | Self::UnpackHighWordsInLanesU8x32
            | Self::MinI32x8
            | Self::MaxI32x8
            | Self::BitAndI32x8
            | Self::BitOrI32x8
            | Self::PermuteVarI32x8
            | Self::MinI16x16
            | Self::MaxI16x16
            | Self::BitOrI16x16
            | Self::CmpGtI16x16
            | Self::BitAndI16x16
            | Self::BitAndNotI16x16
            | Self::AbsDiffI16x16
            | Self::MulHighI16x16
            | Self::MulAddBytesU8x16I8x16SaturatingToI16x8
            | Self::MulAddBytesU8x32I8x32SaturatingToI16x16
            | Self::AlignRightBytesU8x32
            | Self::Permute2x128I16x16
            | Self::ConcatPairF32x4ToF32x8
            | Self::CmpEqF32x8
            | Self::CmpLtF32x8
            | Self::CmpLeF32x8 => 2,
            Self::FmaF32x4
            | Self::FmaF32x16
            | Self::FmaF32x8
            | Self::FmaF64x2
            | Self::TableLookup2U8x16
            | Self::BitSelectF32x4
            | Self::BitSelectF32x8
            | Self::MulAddI16x8
            | Self::MulSubI16x8
            | Self::WidenMulAddU8x8ToU16x8
            | Self::UdotAddU8x16ToU32x4
            | Self::SdotAddI8x16ToI32x4
            | Self::SdotAddI8x32ToI32x8
            | Self::UsdotAddU8I8x16ToI32x4
            | Self::UsdotAddU8I8x64ToI32x16
            | Self::UsdotAddU8I8x32ToI32x8 => 3,
            Self::ShiftRightI16x8
            | Self::WidenU8x8ToI16x8
            | Self::NarrowI16x8ToU8x8Saturating
            | Self::WidenU8x4ToI16x8
            | Self::NarrowI16x8ToU8x4Saturating
            | Self::LoadI16x4ZeroExtend
            | Self::AbsI16x8
            | Self::AbsI8x16
            | Self::AbsI32x4
            | Self::ShiftRightI32x4
            | Self::WidenI16x4ToI32x4
            | Self::NarrowI32x4ToI16x4Saturating
            | Self::Deinterleave3U8x16
            | Self::Interleave3U8x16
            | Self::Deinterleave4U8x16
            | Self::Interleave4U8x16
            | Self::Interleave4U8x8
            | Self::WidenDupU8x4ToI16x8
            | Self::RoundingShiftRightI32x4
            | Self::WidenLowI16x8ToI32x4
            | Self::WidenHighI16x8ToI32x4
            | Self::MovemaskU8x16
            | Self::MovemaskU32x4
            | Self::MovemaskU64x2
            | Self::ShiftLeftU32x4
            | Self::ShiftRightLogicalU32x4
            | Self::ShiftLeftI32x4
            | Self::ShiftRightLogicalI32x4
            | Self::LoadLeU32x4
            | Self::SplatF32x8
            | Self::HsumF32x8
            | Self::SqrtF32x4
            | Self::SqrtF64x2
            | Self::ShiftLeftI16x8
            | Self::ShiftRightLogicalI16x8
            | Self::ShiftLeftU64x2
            | Self::ShiftRightLogicalU64x2
            | Self::ShiftLeftBytesU8x16
            | Self::ShiftRightBytesU8x16
            | Self::ConvertI32x4ToF32x4
            | Self::ConvertF16x4ToF32x4
            | Self::ConvertF16x8ToF32x8
            | Self::ConvertF32x4ToF16x4
            | Self::ConvertF32x8ToF16x8
            | Self::ConvertF32x4ToI32x4Saturating
            | Self::ShuffleU32x4
            | Self::ShuffleF32x4
            | Self::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating
            | Self::NegF32x4
            | Self::ShiftRightI16x16
            | Self::ShiftRightI32x8
            | Self::WidenU8x16ToI16x16
            | Self::WidenI16x8ToI32x8
            | Self::WidenU8x8ToI32x8
            | Self::WidenLowInLanesU8x32ToI16x16
            | Self::WidenHighInLanesU8x32ToI16x16
            | Self::LowHalfU8x32
            | Self::HighHalfU8x32
            | Self::LowHalfI16x16
            | Self::HighHalfI16x16
            | Self::LowHalfI32x8
            | Self::HighHalfI32x8
            | Self::LowHalfF32x8
            | Self::HighHalfF32x8
            | Self::NegF32x8
            | Self::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating
            | Self::ReduceAddU8x16
            | Self::ReduceMinU8x16
            | Self::ReduceMaxU8x16
            | Self::ReduceAddI16x8
            | Self::ReduceMinI16x8
            | Self::ReduceMaxI16x8
            | Self::ReduceMinU16x8
            | Self::ReduceMaxU16x8
            | Self::ReduceAddI32x4
            | Self::ReduceMinI32x4
            | Self::ReduceMaxI32x4
            | Self::ReduceMinU32x4
            | Self::ReduceMaxU32x4
            | Self::LoadLeI16x8
            | Self::StoreLeI16x8
            | Self::LoadLeU16x8
            | Self::StoreLeU16x8
            | Self::LoadLeI32x4
            | Self::StoreLeI32x4
            | Self::StoreLeU32x4
            | Self::CastU16x8ToI16x8
            | Self::CastI16x8ToU16x8
            | Self::CastU32x4ToI32x4
            | Self::CastI32x4ToU32x4
            | Self::CastU64x2ToU8x16
            | Self::CastU8x16ToU64x2
            | Self::AbsF32x4
            | Self::AbsF64x2
            | Self::NegF64x2
            | Self::HsumF32x4
            | Self::HminF32x4
            | Self::HmaxF32x4
            | Self::HsumF64x2
            | Self::HminF64x2
            | Self::HmaxF64x2
            | Self::LoadLeF32x4
            | Self::StoreLeF32x4
            | Self::LoadLeF64x2
            | Self::StoreLeF64x2
            | Self::ShiftRightLogicalI32x8
            | Self::LoadLeI32x8
            | Self::BitcastI32x8ToU8x32
            | Self::ShiftLeftI16x16
            | Self::ShiftRightLogicalI16x16
            | Self::BitcastI16x16ToU8x32
            | Self::BitcastU8x32ToI16x16
            | Self::MovemaskU8x32
            | Self::AbsI8x32
            | Self::BitcastI8x32ToU8x32
            | Self::BitcastU8x32ToI8x32
            | Self::ConvertF32x8ToI32x8Saturating
            | Self::ConvertI32x8ToF32x8 => 1,
        }
    }

    /// Constant operands after the arrays, such as the shift count.
    pub fn immediates(self) -> usize {
        usize::from(matches!(
            self,
            Self::ShiftRightI16x8
                | Self::ShiftRightI32x4
                | Self::RoundingShiftRightI32x4
                | Self::ShiftLeftU32x4
                | Self::ShiftRightLogicalU32x4
                | Self::ShiftLeftI32x4
                | Self::ShiftRightLogicalI32x4
                | Self::ShiftLeftI16x8
                | Self::ShiftRightLogicalI16x8
                | Self::ShiftLeftU64x2
                | Self::ShiftRightLogicalU64x2
                | Self::ShiftLeftBytesU8x16
                | Self::ShiftRightBytesU8x16
                | Self::AlignRightBytesU8x16
                | Self::ShuffleU32x4
                | Self::ShuffleF32x4
                | Self::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating
                | Self::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating
                | Self::ShiftRightI16x16
                | Self::ShiftRightI32x8
                | Self::ShiftRightLogicalI32x8
                | Self::ShiftLeftI16x16
                | Self::ShiftRightLogicalI16x16
                | Self::AlignRightBytesU8x32
                | Self::Permute2x128I16x16
        ))
    }

    /// Fixed lane selection for an interleave (0..7 = left input, 8..15 = right).
    pub const fn interleaved_lanes(self) -> Option<[u8; 8]> {
        if matches!(self, Self::UnpackLowWords) {
            Some([0, 8, 1, 9, 2, 10, 3, 11])
        } else if matches!(self, Self::UnpackHighWords) {
            Some([4, 12, 5, 13, 6, 14, 7, 15])
        } else if matches!(self, Self::UnpackLowDoublewords) {
            Some([0, 1, 8, 9, 2, 3, 10, 11])
        } else if matches!(self, Self::UnpackHighDoublewords) {
            Some([4, 5, 12, 13, 6, 7, 14, 15])
        } else if matches!(self, Self::UnpackLowQuadwords) {
            Some([0, 1, 2, 3, 8, 9, 10, 11])
        } else if matches!(self, Self::UnpackHighQuadwords) {
            Some([4, 5, 6, 7, 12, 13, 14, 15])
        } else {
            None
        }
    }
}
