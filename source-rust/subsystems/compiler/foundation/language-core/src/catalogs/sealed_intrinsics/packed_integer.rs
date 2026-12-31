// Closed catalog of checked packed-integer and SIMD primitives, their
// `asm` mnemonics, operand/immediate arities, and interleave lane maps for
// `sealed_intrinsics`.

// The enum's declaration order determines discriminants and Ord. The public
// ALL array visits the bitwise block later. Keep both orders while
// declaring each operation, mnemonic and operand shape together.
macro_rules! packed_integer_primitives {
    (
        $($first:ident => $first_spec:tt,)+
        @bitwise
        $($bitwise:ident => $bitwise_spec:tt,)+
        @before_bitwise_in_all
        $($earlier:ident => $earlier_spec:tt,)+
        @remaining
        $($remaining:ident => $remaining_spec:tt,)+
        @targeted
        $($targeted:ident => ($spec:tt, $target:ident, $reads_destination:literal),)+
    ) => {
        /// The checked packed-integer instructions. Each one is the contract of one
        /// `asm` mnemonic in core `assembly_packed_integer.omg`: shared fixed arrays in,
        /// one owned array out.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum PackedIntegerPrimitive {
            $($first,)+
            $($bitwise,)+
            $($earlier,)+
            $($remaining,)+
            $($targeted,)+
        }

        impl PackedIntegerPrimitive {
            pub const ALL: [Self; 398] = [
                $(Self::$first,)+
                $(Self::$earlier,)+
                $(Self::$bitwise,)+
                $(Self::$remaining,)+
                $(Self::$targeted,)+
            ];

            packed_integer_primitives! {
                @metadata
                $($first => $first_spec,)+
                $($bitwise => $bitwise_spec,)+
                $($earlier => $earlier_spec,)+
                $($remaining => $remaining_spec,)+
                $($targeted => $spec,)+
            }

            /// A targeted assembly form can consume the destination as input zero.
            pub const fn assembly_form(self) -> (crate::inline_assembly::AsmTargetApplicability, bool) {
                use crate::inline_assembly::AsmTargetApplicability as Target;
                match self {
                    $(Self::$first |)+ $(Self::$bitwise |)+ $(Self::$earlier |)+
                    $(Self::$remaining)|+ => (Target::Any, false),
                    $(Self::$targeted => (Target::$target, $reads_destination),)+
                }
            }
        }
    };
    (@metadata
        $($variant:ident => ($mnemonic:literal, $inputs:literal, $immediates:literal),)+
    ) => {
        /// The assembly mnemonic also names the contract declaration.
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

        pub fn inputs(self) -> usize {
            match self {
                $(Self::$variant => $inputs,)+
            }
        }

        /// Constant operands after the arrays, such as the shift count.
        pub fn immediates(self) -> usize {
            match self {
                $(Self::$variant => $immediates,)+
            }
        }
    };
}

packed_integer_primitives! {
    // Primitive => (assembly mnemonic, array inputs, immediate operands)
    WrappingAddI16x8 => ("vpaddw", 2, 0),
    WrappingSubI16x8 => ("vpsubw", 2, 0),
    UnpackLowWords => ("vpunpcklwd", 2, 0),
    UnpackHighWords => ("vpunpckhwd", 2, 0),
    UnpackLowDoublewords => ("vpunpckldq", 2, 0),
    UnpackHighDoublewords => ("vpunpckhdq", 2, 0),
    UnpackLowQuadwords => ("vpunpcklqdq", 2, 0),
    UnpackHighQuadwords => ("vpunpckhqdq", 2, 0),
    ShiftRightI16x8 => ("vpsraw", 1, 1),
    WidenU8x8ToI16x8 => ("vpmovzxbw", 1, 0),
    NarrowI16x8ToU8x8Saturating => ("vpackuswb", 1, 0),
    WidenU8x4ToI16x8 => ("vpmovzxbw_low4", 1, 0),
    NarrowI16x8ToU8x4Saturating => ("vpackuswb_low4", 1, 0),
    LoadI16x4ZeroExtend => ("vmovq", 1, 0),
    WrappingAddU8x16 => ("vpaddb", 2, 0),
    MinI16x8 => ("vpminsw", 2, 0),
    CmpGtI16x8 => ("vpcmpgtw", 2, 0),
    BitAndI16x8 => ("vpand", 2, 0),
    BitAndNotI16x8 => ("vpandn", 2, 0),
    AbsI16x8 => ("vpabsw", 1, 0),
    WrappingAddU32x4 => ("vpaddd", 2, 0),
    UdotU8x16ToU32x4 => ("vudot", 2, 0),
    BitXorU64x2 => ("vpxor", 2, 0),
    ClmulStepU64x2 => ("vclmul_step", 2, 0),
    AddF32x4 => ("vaddps", 2, 0),
    SubF32x4 => ("vsubps", 2, 0),
    MulF32x4 => ("vmulps", 2, 0),
    FmaF32x4 => ("vfmaddps", 3, 0),
    AbsDiffI16x8 => ("vpabsdiffw", 2, 0),
    WrappingMulI16x8 => ("vpmullw", 2, 0),
    ShuffleBytesU8x16 => ("vpshufb", 2, 0),
    BitOrU8x16 => ("vpor", 2, 0),
    WrappingAddI32x4 => ("vpaddd_i32", 2, 0),
    WrappingMulI32x4 => ("vpmulld", 2, 0),
    ShiftRightI32x4 => ("vpsrad", 1, 1),
    WidenI16x4ToI32x4 => ("vpmovsxwd_low4", 1, 0),
    NarrowI32x4ToI16x4Saturating => ("vpackssdw_low4", 1, 0),
    WrappingSubI32x4 => ("vpsubd_i32", 2, 0),
    PackI32x4PairToI16x8Saturating => ("vpackssdw_i16x8", 2, 0),
    Deinterleave3U8x16 => ("vdeinterleave3_u8x16", 1, 0),
    Interleave3U8x16 => ("vinterleave3_u8x16", 1, 0),
    ConcatU8x8 => ("vconcat_u8x8", 2, 0),
    Deinterleave4U8x16 => ("vdeinterleave4_u8x16", 1, 0),
    Interleave4U8x16 => ("vinterleave4_u8x16", 1, 0),
    Interleave4U8x8 => ("vinterleave4_u8x8", 1, 0),
    NarrowPairI16x8ToU8x16Saturating => ("vpackuswb_u8x16", 2, 0),
    WidenDupU8x4ToI16x8 => ("vwiden_dup_u8x4_i16x8", 1, 0),
    RoundingShiftRightI32x4 => ("vsrshrd", 1, 1),
    WidenLowI16x8ToI32x4 => ("vwiden_low_i16x8", 1, 0),
    WidenHighI16x8ToI32x4 => ("vwiden_high_i16x8", 1, 0),
    CmpEqU8x16 => ("vpcmpeqb", 2, 0),
    CmpGtI8x16 => ("vpcmpgtb", 2, 0),
    BitAndU8x16 => ("vpand_u8x16", 2, 0),
    MovemaskU8x16 => ("vpmovmskb", 1, 0),
    MovemaskU32x4 => ("vmovmskps", 1, 0),
    MovemaskU64x2 => ("vmovmskpd", 1, 0),
    ShiftLeftU32x4 => ("vpslld", 1, 1),
    ShiftRightLogicalU32x4 => ("vpsrld", 1, 1),
    BitAndU32x4 => ("vpand_u32x4", 2, 0),
    BitAndNotU32x4 => ("vpandn_u32x4", 2, 0),
    BitXorU32x4 => ("vpxor_u32x4", 2, 0),
    BitOrU32x4 => ("vpor_u32x4", 2, 0),

    @bitwise
    BitAndI32x4 => ("vpand_i32x4", 2, 0),
    BitAndNotI32x4 => ("vpandn_i32x4", 2, 0),
    BitOrI32x4 => ("vpor_i32x4", 2, 0),
    BitXorI32x4 => ("vpxor_i32x4", 2, 0),
    BitOrI16x8 => ("vpor_i16x8", 2, 0),
    BitXorI16x8 => ("vpxor_i16x8", 2, 0),
    BitAndU16x8 => ("vpand_u16x8", 2, 0),
    BitAndNotU16x8 => ("vpandn_u16x8", 2, 0),
    BitOrU16x8 => ("vpor_u16x8", 2, 0),
    BitXorU16x8 => ("vpxor_u16x8", 2, 0),
    BitAndI8x16 => ("vpand_i8x16", 2, 0),
    BitAndNotI8x16 => ("vpandn_i8x16", 2, 0),
    BitOrI8x16 => ("vpor_i8x16", 2, 0),
    BitXorI8x16 => ("vpxor_i8x16", 2, 0),
    BitAndNotU8x16 => ("vpandn_u8x16", 2, 0),
    ShiftLeftI32x4 => ("vpslld_i32x4", 1, 1),
    ShiftRightLogicalI32x4 => ("vpsrld_i32x4", 1, 1),

    @before_bitwise_in_all
    LoadLeU32x4 => ("vload_le_u32x4", 1, 0),
    UnpackLowDoublewordsU32x4 => ("vpunpckldq_u32x4", 2, 0),
    UnpackHighDoublewordsU32x4 => ("vpunpckhdq_u32x4", 2, 0),
    UnpackLowQuadwordsU32x4 => ("vpunpcklqdq_u32x4", 2, 0),
    UnpackHighQuadwordsU32x4 => ("vpunpckhqdq_u32x4", 2, 0),
    UnpackLowDoublewordsI32x4 => ("vpunpckldq_i32x4", 2, 0),
    UnpackHighDoublewordsI32x4 => ("vpunpckhdq_i32x4", 2, 0),
    UnpackLowQuadwordsI32x4 => ("vpunpcklqdq_i32x4", 2, 0),
    UnpackHighQuadwordsI32x4 => ("vpunpckhqdq_i32x4", 2, 0),
    AddF32x8 => ("add_f32x8", 2, 0),
    AddF32x16 => ("add_f32x16", 2, 0),
    SubF32x8 => ("sub_f32x8", 2, 0),
    MulF32x8 => ("mul_f32x8", 2, 0),
    MulF32x16 => ("mul_f32x16", 2, 0),
    FmaF32x8 => ("fma_f32x8", 3, 0),
    FmaF32x16 => ("fma_f32x16", 3, 0),
    SplatF32x8 => ("splat_f32x8", 1, 0),
    HsumF32x8 => ("hsum_f32x8", 1, 0),
    WrappingSubU8x16 => ("vpsubb", 2, 0),
    MinU8x16 => ("vpminub", 2, 0),
    MaxU8x16 => ("vpmaxub", 2, 0),
    CmpEqU32x4 => ("vpcmpeqd", 2, 0),
    CmpGtI32x4 => ("vpcmpgtd", 2, 0),
    DivF32x4 => ("vdivps", 2, 0),
    AddF64x2 => ("vaddpd", 2, 0),
    SubF64x2 => ("vsubpd", 2, 0),
    MulF64x2 => ("vmulpd", 2, 0),
    DivF64x2 => ("vdivpd", 2, 0),
    MulHighI16x8 => ("vpmulhw", 2, 0),
    MulHighRoundScaleI16x8 => ("vpmulhrsw", 2, 0),
    WrappingAddU64x2 => ("vpaddq", 2, 0),
    WrappingSubU64x2 => ("vpsubq", 2, 0),
    MaxI16x8 => ("vpmaxsw", 2, 0),
    CmpEqI16x8 => ("vpcmpeqw", 2, 0),
    WrappingSubU32x4 => ("vpsubd", 2, 0),
    SaturatingAddU8x16 => ("vpaddusb", 2, 0),
    SaturatingSubU8x16 => ("vpsubusb", 2, 0),
    SaturatingAddI8x16 => ("vpaddsb", 2, 0),
    SaturatingSubI8x16 => ("vpsubsb", 2, 0),
    SaturatingAddI16x8 => ("vpaddsw", 2, 0),
    SaturatingSubI16x8 => ("vpsubsw", 2, 0),
    SaturatingAddU16x8 => ("vpaddusw", 2, 0),
    SaturatingSubU16x8 => ("vpsubusw", 2, 0),
    MinI8x16 => ("vpminsb", 2, 0),
    MaxI8x16 => ("vpmaxsb", 2, 0),
    MinU16x8 => ("vpminuw", 2, 0),
    MaxU16x8 => ("vpmaxuw", 2, 0),
    MinI32x4 => ("vpminsd", 2, 0),
    MaxI32x4 => ("vpmaxsd", 2, 0),
    MinU32x4 => ("vpminud", 2, 0),
    MaxU32x4 => ("vpmaxud", 2, 0),
    AvgU8x16 => ("vpavgb", 2, 0),
    AvgU8x8 => ("vpavgb_u8x8", 2, 0),
    AvgU16x8 => ("vpavgw", 2, 0),
    MulHighU16x8 => ("vpmulhuw", 2, 0),
    MulAddWordsToI32x4 => ("vpmaddwd", 2, 0),
    CmpEqU64x2 => ("vpcmpeqq", 2, 0),
    CmpGtI64x2 => ("vpcmpgtq", 2, 0),
    SqrtF32x4 => ("vsqrtps", 1, 0),
    SqrtF64x2 => ("vsqrtpd", 1, 0),
    ShiftLeftI16x8 => ("vpsllw", 1, 1),
    ShiftRightLogicalI16x8 => ("vpsrlw", 1, 1),
    ShiftLeftU64x2 => ("vpsllq", 1, 1),
    ShiftRightLogicalU64x2 => ("vpsrlq", 1, 1),
    CmpEqF32x4 => ("vcmpeqps", 2, 0),
    CmpLtF32x4 => ("vcmpltps", 2, 0),
    CmpLeF32x4 => ("vcmpleps", 2, 0),
    CmpEqF64x2 => ("vcmpeqpd", 2, 0),
    CmpLtF64x2 => ("vcmpltpd", 2, 0),
    CmpLeF64x2 => ("vcmplepd", 2, 0),
    FmaF64x2 => ("vfmaddpd", 3, 0),
    AbsI8x16 => ("vpabsb", 1, 0),
    AbsI32x4 => ("vpabsd", 1, 0),
    ShiftLeftBytesU8x16 => ("vpslldq", 1, 1),
    ShiftRightBytesU8x16 => ("vpsrldq", 1, 1),
    ConvertI32x4ToF32x4 => ("vcvtdq2ps", 1, 0),
    ConvertF16x4ToF32x4 => ("vcvtph2ps", 1, 0),
    ConvertF16x8ToF32x8 => ("vcvtph2ps_f16x8", 1, 0),
    ConvertF32x4ToF16x4 => ("vcvtps2ph", 1, 0),
    ConvertF32x8ToF16x8 => ("vcvtps2ph_f32x8", 1, 0),
    ConvertF32x4ToI32x4Saturating => ("vcvttps2dq", 1, 0),
    AlignRightBytesU8x16 => ("vpalignr", 2, 1),
    ShuffleU32x4 => ("vpshufd", 1, 1),
    MinF32x4 => ("vminps", 2, 0),
    MaxF32x4 => ("vmaxps", 2, 0),
    MinF64x2 => ("vminpd", 2, 0),
    MaxF64x2 => ("vmaxpd", 2, 0),
    TableLookup2U8x16 => ("vtbl2_u8x16", 3, 0),
    NegF32x4 => ("vnegps", 1, 0),
    BitSelectF32x4 => ("vbslps", 3, 0),

    @remaining
    ShuffleF32x4 => ("vpshufd_f32x4", 1, 1),
    MulAddI16x8 => ("vpmuladdw", 3, 0),
    MulSubI16x8 => ("vpmulsubw", 3, 0),
    WidenAddU8x8ToI16x8 => ("vuaddl_u8x8", 2, 0),
    WidenAddLowU8x16ToI16x8 => ("vuaddl_low_u8x16", 2, 0),
    WidenAddHighU8x16ToI16x8 => ("vuaddl_high_u8x16", 2, 0),
    WidenMulU8x8ToU16x8 => ("vumull_u8x8", 2, 0),
    WidenMulAddU8x8ToU16x8 => ("vumlal_u8x8", 3, 0),
    RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating => ("vuqrshrn_u16x8", 1, 1),
    WrappingAddI16x16 => ("vpaddw_i16x16", 2, 0),
    WrappingSubI16x16 => ("vpsubw_i16x16", 2, 0),
    MulAddWordsI16x16ToI32x8 => ("vpmaddwd_i16x16", 2, 0),
    WrappingAddI32x8 => ("vpaddd_i32x8", 2, 0),
    WrappingSubI32x8 => ("vpsubd_i32x8", 2, 0),
    WrappingMulI32x8 => ("vpmulld_i32x8", 2, 0),
    PackI32x8PairToI16x16Saturating => ("vpackssdw_i32x8", 2, 0),
    NarrowPairI16x16ToU8x32Saturating => ("vpackuswb_i16x16", 2, 0),
    ShiftRightI16x16 => ("vpsraw_i16x16", 1, 1),
    ShiftRightI32x8 => ("vpsrad_i32x8", 1, 1),
    WidenU8x16ToI16x16 => ("vpmovzxbw_u8x16", 1, 0),
    WidenI16x8ToI32x8 => ("vpmovsxwd_i16x8", 1, 0),
    WrappingAddU8x32 => ("vpaddb_u8x32", 2, 0),
    WrappingSubU8x32 => ("vpsubb_u8x32", 2, 0),
    SaturatingAddU8x32 => ("vpaddusb_u8x32", 2, 0),
    SaturatingSubU8x32 => ("vpsubusb_u8x32", 2, 0),
    BitXorU8x32 => ("vpxor_u8x32", 2, 0),
    BitAndU8x32 => ("vpand_u8x32", 2, 0),
    BitOrU8x32 => ("vpor_u8x32", 2, 0),
    MinU8x32 => ("vpminub_u8x32", 2, 0),
    ShuffleBytesU8x32 => ("vpshufb_u8x32", 2, 0),
    MaxU8x32 => ("vpmaxub_u8x32", 2, 0),
    EqualU8x32 => ("vpcmpeqb_u8x32", 2, 0),
    UnpackLowWordsInLanesI16x16 => ("vpunpcklwd_i16x16", 2, 0),
    UnpackHighWordsInLanesI16x16 => ("vpunpckhwd_i16x16", 2, 0),
    PackI32x8PairInLanesToI16x16Saturating => ("vpackssdw_in_lanes_i32x8", 2, 0),
    UdotAddU8x16ToU32x4 => ("vudot_add", 3, 0),
    SdotAddI8x16ToI32x4 => ("vsdot_add", 3, 0),
    SdotAddI8x32ToI32x8 => ("vsdot_add_i8x32", 3, 0),
    UsdotAddU8I8x16ToI32x4 => ("vusdot_add", 3, 0),
    UsdotAddU8I8x32ToI32x8 => ("vusdot_add_u8_i8_x32", 3, 0),
    UsdotAddU8I8x64ToI32x16 => ("vusdot_add_u8_i8_x64", 3, 0),
    UnpackLowDoublewordsInLanesI16x16 => ("vpunpckldq_i16x16", 2, 0),
    UnpackHighDoublewordsInLanesI16x16 => ("vpunpckhdq_i16x16", 2, 0),
    UnpackLowQuadwordsInLanesI16x16 => ("vpunpcklqdq_i16x16", 2, 0),
    UnpackHighQuadwordsInLanesI16x16 => ("vpunpckhqdq_i16x16", 2, 0),
    NarrowPairInLanesI16x16ToU8x32Saturating => ("vpackuswb_in_lanes_i16x16", 2, 0),
    BroadcastPairI16x4ToI16x16 => ("vpbroadcastq_pair_i16x16", 2, 0),
    ConcatPairU8x16ToU8x32 => ("vinserti128_u8x32", 2, 0),
    WidenLowInLanesU8x32ToI16x16 => ("vpunpcklbw_zero_u8x32", 1, 0),
    WidenHighInLanesU8x32ToI16x16 => ("vpunpckhbw_zero_u8x32", 1, 0),
    LowHalfU8x32 => ("vextracti128_low_u8x32", 1, 0),
    HighHalfU8x32 => ("vextracti128_high_u8x32", 1, 0),
    LowHalfI16x16 => ("vextracti128_low_i16x16", 1, 0),
    HighHalfI16x16 => ("vextracti128_high_i16x16", 1, 0),
    LowHalfI32x8 => ("vextracti128_low_i32x8", 1, 0),
    HighHalfI32x8 => ("vextracti128_high_i32x8", 1, 0),
    CmpGeU16x8 => ("vpcmpgeuw", 2, 0),
    CmpGtU16x8 => ("vpcmpgtuw", 2, 0),
    SubHalvingU16x8 => ("vuhsubw", 2, 0),
    ShiftLanesI16x8 => ("vsshlw", 2, 0),
    ShiftLanesU16x8 => ("vushlw", 2, 0),
    RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating => ("vsqrshrun_i16x8", 1, 1),
    ReduceAddU8x16 => ("vaddv_u8x16", 1, 0),
    ReduceMinU8x16 => ("vuminv_u8x16", 1, 0),
    ReduceMaxU8x16 => ("vumaxv_u8x16", 1, 0),
    ReduceAddI16x8 => ("vaddv_i16x8", 1, 0),
    ReduceMinI16x8 => ("vsminv_i16x8", 1, 0),
    ReduceMaxI16x8 => ("vsmaxv_i16x8", 1, 0),
    ReduceMinU16x8 => ("vuminv_u16x8", 1, 0),
    ReduceMaxU16x8 => ("vumaxv_u16x8", 1, 0),
    ReduceAddI32x4 => ("vaddv_i32x4", 1, 0),
    ReduceMinI32x4 => ("vsminv_i32x4", 1, 0),
    ReduceMaxI32x4 => ("vsmaxv_i32x4", 1, 0),
    ReduceMinU32x4 => ("vuminv_u32x4", 1, 0),
    ReduceMaxU32x4 => ("vumaxv_u32x4", 1, 0),
    LoadLeI16x8 => ("vload_le_i16x8", 1, 0),
    StoreLeI16x8 => ("vstore_le_i16x8", 1, 0),
    LoadLeU16x8 => ("vload_le_u16x8", 1, 0),
    StoreLeU16x8 => ("vstore_le_u16x8", 1, 0),
    LoadLeI32x4 => ("vload_le_i32x4", 1, 0),
    StoreLeI32x4 => ("vstore_le_i32x4", 1, 0),
    StoreLeU32x4 => ("vstore_le_u32x4", 1, 0),
    CastU16x8ToI16x8 => ("vcast_u16x8_to_i16x8", 1, 0),
    CastI16x8ToU16x8 => ("vcast_i16x8_to_u16x8", 1, 0),
    CastU32x4ToI32x4 => ("vcast_u32x4_to_i32x4", 1, 0),
    CastI32x4ToU32x4 => ("vcast_i32x4_to_u32x4", 1, 0),
    AbsF32x4 => ("vabsps", 1, 0),
    AbsF64x2 => ("vabspd", 1, 0),
    NegF64x2 => ("vnegpd", 1, 0),
    HsumF32x4 => ("hsum_f32x4", 1, 0),
    HminF32x4 => ("hmin_f32x4", 1, 0),
    HmaxF32x4 => ("hmax_f32x4", 1, 0),
    HsumF64x2 => ("hsum_f64x2", 1, 0),
    HminF64x2 => ("hmin_f64x2", 1, 0),
    HmaxF64x2 => ("hmax_f64x2", 1, 0),
    LoadLeF32x4 => ("vload_le_f32x4", 1, 0),
    StoreLeF32x4 => ("vstore_le_f32x4", 1, 0),
    LoadLeF64x2 => ("vload_le_f64x2", 1, 0),
    StoreLeF64x2 => ("vstore_le_f64x2", 1, 0),
    WrappingMulI16x16 => ("vpmullw_i16x16", 2, 0),
    MulHighRoundScaleI16x16 => ("vpmulhrsw_i16x16", 2, 0),
    UnpackLowDwordsInLanesI32x8 => ("vpunpckldq_i32x8", 2, 0),
    UnpackHighDwordsInLanesI32x8 => ("vpunpckhdq_i32x8", 2, 0),
    WidenU8x8ToI32x8 => ("vpmovzxbd_u8x8", 1, 0),
    UnpackLowBytesInLanesU8x32 => ("vpunpcklbw_u8x32", 2, 0),
    UnpackHighBytesInLanesU8x32 => ("vpunpckhbw_u8x32", 2, 0),
    UnpackLowWordsInLanesU8x32 => ("vpunpcklwd_u8x32", 2, 0),
    UnpackHighWordsInLanesU8x32 => ("vpunpckhwd_u8x32", 2, 0),
    MinI32x8 => ("vpminsd_i32x8", 2, 0),
    MaxI32x8 => ("vpmaxsd_i32x8", 2, 0),
    BitAndI32x8 => ("vpand_i32x8", 2, 0),
    BitOrI32x8 => ("vpor_i32x8", 2, 0),
    ShiftRightLogicalI32x8 => ("vpsrld_i32x8", 1, 1),
    PermuteVarI32x8 => ("vpermd_i32x8", 2, 0),
    BitcastI32x8ToU8x32 => ("bitcast_i32x8_to_u8x32", 1, 0),
    MinI16x16 => ("vpminsw_i16x16", 2, 0),
    MaxI16x16 => ("vpmaxsw_i16x16", 2, 0),
    BitOrI16x16 => ("vpor_i16x16", 2, 0),
    ShiftLeftI16x16 => ("vpsllw_i16x16", 1, 1),
    ShiftRightLogicalI16x16 => ("vpsrlw_i16x16", 1, 1),
    BitcastI16x16ToU8x32 => ("bitcast_i16x16_to_u8x32", 1, 0),
    BitcastU8x32ToI16x16 => ("bitcast_u8x32_to_i16x16", 1, 0),
    MovemaskU8x32 => ("vpmovmskb_u8x32", 1, 0),
    MinF32x8 => ("min_f32x8", 2, 0),
    MaxF32x8 => ("max_f32x8", 2, 0),
    ConvertF32x8ToI32x8Saturating => ("vcvttps2dq_f32x8", 1, 0),
    ConvertI32x8ToF32x8 => ("vcvtdq2ps_i32x8", 1, 0),
    CmpGtI16x16 => ("vpcmpgtw_i16x16", 2, 0),
    BitAndI16x16 => ("vpand_i16x16", 2, 0),
    BitAndNotI16x16 => ("vpandn_i16x16", 2, 0),
    AbsDiffI16x16 => ("abs_diff_i16x16", 2, 0),
    ConcatPairI16x8ToI16x16 => ("vinserti128_i16x16", 2, 0),
    ConcatPairI32x4ToI32x8 => ("vinserti128_i32x8", 2, 0),
    MulHighI16x16 => ("vpmulhw_i16x16", 2, 0),
    MulAddBytesU8x16I8x16SaturatingToI16x8 => ("vpmaddubsw", 2, 0),
    MulAddBytesU8x32I8x32SaturatingToI16x16 => ("vpmaddubsw_i16x16", 2, 0),
    AlignRightBytesU8x32 => ("vpalignr_u8x32", 2, 1),
    Permute2x128I16x16 => ("vperm2i128_i16x16", 2, 1),
    LoadLeI32x8 => ("vload_le_i32x8", 1, 0),
    CastU64x2ToU8x16 => ("vcast_u64x2_to_u8x16", 1, 0),
    CastU8x16ToU64x2 => ("vcast_u8x16_to_u64x2", 1, 0),
    UnpackLowBytesU8x16 => ("vpunpcklbw_u8x16", 2, 0),
    UnpackHighBytesU8x16 => ("vpunpckhbw_u8x16", 2, 0),
    UnpackLowWordsU8x16 => ("vpunpcklwd_u8x16", 2, 0),
    UnpackHighWordsU8x16 => ("vpunpckhwd_u8x16", 2, 0),
    UnpackLowDoublewordsU8x16 => ("vpunpckldq_u8x16", 2, 0),
    UnpackHighDoublewordsU8x16 => ("vpunpckhdq_u8x16", 2, 0),
    UnpackLowQuadwordsU8x16 => ("vpunpcklqdq_u8x16", 2, 0),
    UnpackHighQuadwordsU8x16 => ("vpunpckhqdq_u8x16", 2, 0),
    LowHalfF32x8 => ("vextractf128_low_f32x8", 1, 0),
    HighHalfF32x8 => ("vextractf128_high_f32x8", 1, 0),
    ConcatPairF32x4ToF32x8 => ("vinsertf128_f32x8", 2, 0),
    NegF32x8 => ("vnegps_f32x8", 1, 0),
    CmpEqF32x8 => ("vcmpeqps_f32x8", 2, 0),
    CmpLtF32x8 => ("vcmpltps_f32x8", 2, 0),
    CmpLeF32x8 => ("vcmpleps_f32x8", 2, 0),
    BitSelectF32x8 => ("vbsl_f32x8", 3, 0),
    SaturatingAddI8x32 => ("vpaddsb_i8x32", 2, 0),
    SaturatingSubI8x32 => ("vpsubsb_i8x32", 2, 0),
    MinI8x32 => ("vpminsb_i8x32", 2, 0),
    MaxI8x32 => ("vpmaxsb_i8x32", 2, 0),
    CmpGtI8x32 => ("vpcmpgtb_i8x32", 2, 0),
    BitAndNotU8x32 => ("vpandn_u8x32", 2, 0),
    AbsI8x32 => ("vpabsb_i8x32", 1, 0),
    BitcastI8x32ToU8x32 => ("bitcast_i8x32_to_u8x32", 1, 0),
    BitcastU8x32ToI8x32 => ("bitcast_u8x32_to_i8x32", 1, 0),
    WrappingAddU16x16 => ("vpaddw_u16x16", 2, 0),
    WrappingSubU16x16 => ("vpsubw_u16x16", 2, 0),
    WrappingMulU16x16 => ("vpmullw_u16x16", 2, 0),
    SaturatingAddU16x16 => ("vpaddusw_u16x16", 2, 0),
    SaturatingSubU16x16 => ("vpsubusw_u16x16", 2, 0),
    MinU16x16 => ("vpminuw_u16x16", 2, 0),
    MaxU16x16 => ("vpmaxuw_u16x16", 2, 0),
    CmpEqU16x16 => ("vpcmpeqw_u16x16", 2, 0),
    BitAndU16x16 => ("vpand_u16x16", 2, 0),
    BitOrU16x16 => ("vpor_u16x16", 2, 0),
    BitXorU16x16 => ("vpxor_u16x16", 2, 0),
    WrappingAddI64x4 => ("vpaddq_i64x4", 2, 0),
    WrappingSubI64x4 => ("vpsubq_i64x4", 2, 0),
    CmpEqI64x4 => ("vpcmpeqq_i64x4", 2, 0),
    CmpGtI64x4 => ("vpcmpgtq_i64x4", 2, 0),
    BitAndI64x4 => ("vpand_i64x4", 2, 0),
    BitOrI64x4 => ("vpor_i64x4", 2, 0),
    BitXorI64x4 => ("vpxor_i64x4", 2, 0),
    WrappingAddU16x32 => ("vpaddw_u16x32", 2, 0),
    WrappingSubU16x32 => ("vpsubw_u16x32", 2, 0),
    WrappingMulU16x32 => ("vpmullw_u16x32", 2, 0),
    SaturatingAddU16x32 => ("vpaddusw_u16x32", 2, 0),
    SaturatingSubU16x32 => ("vpsubusw_u16x32", 2, 0),
    MinU16x32 => ("vpminuw_u16x32", 2, 0),
    MaxU16x32 => ("vpmaxuw_u16x32", 2, 0),
    BitAndU16x32 => ("vpand_u16x32", 2, 0),
    BitOrU16x32 => ("vpor_u16x32", 2, 0),
    BitXorU16x32 => ("vpxor_u16x32", 2, 0),
    WrappingAddI64x8 => ("vpaddq_i64x8", 2, 0),
    WrappingSubI64x8 => ("vpsubq_i64x8", 2, 0),
    BitAndI64x8 => ("vpand_i64x8", 2, 0),
    BitOrI64x8 => ("vpor_i64x8", 2, 0),
    BitXorI64x8 => ("vpxor_i64x8", 2, 0),
    WrappingAddI8x64 => ("vpaddb_i8x64", 2, 0),
    WrappingSubI8x64 => ("vpsubb_i8x64", 2, 0),
    SaturatingAddI8x64 => ("vpaddsb_i8x64", 2, 0),
    SaturatingSubI8x64 => ("vpsubsb_i8x64", 2, 0),
    MinI8x64 => ("vpminsb_i8x64", 2, 0),
    MaxI8x64 => ("vpmaxsb_i8x64", 2, 0),
    BitAndI8x64 => ("vpand_i8x64", 2, 0),
    BitOrI8x64 => ("vpor_i8x64", 2, 0),
    BitXorI8x64 => ("vpxor_i8x64", 2, 0),
    @targeted
    // (mnemonic, inputs, immediates), architecture, reads destination
    Pclmulqdq => (("pclmulqdq", 2, 1), X86_64, true),
    Pmull => (("pmull", 2, 0), Aarch64, false),
    Pmull2 => (("pmull2", 2, 0), Aarch64, false),
    AesEncryptRound => (("aesenc", 2, 0), X86_64, true),
    AesEncryptLastRound => (("aesenclast", 2, 0), X86_64, true),
    AesDecryptRound => (("aesdec", 2, 0), X86_64, true),
    AesDecryptLastRound => (("aesdeclast", 2, 0), X86_64, true),
    AesEncryptAfterKey => (("aese", 2, 0), Aarch64, true),
    AesDecryptAfterKey => (("aesd", 2, 0), Aarch64, true),
    AesMixColumns => (("aesmc", 1, 0), Aarch64, false),
    AesInverseMixColumns => (("aesimc", 1, 0), Any, false),
    Sha256Message1 => (("sha256msg1", 2, 0), X86_64, true),
    Sha256Schedule0 => (("sha256su0", 2, 0), Aarch64, true),
    Sha256Message2 => (("sha256msg2", 2, 0), X86_64, true),
    Sha256Rounds2 => (("sha256rnds2", 3, 0), X86_64, true),
    Sha256HashUpper => (("sha256h", 3, 0), Aarch64, true),
    Sha256HashLower => (("sha256h2", 3, 0), Aarch64, true),
    Sha256Schedule1 => (("sha256su1", 3, 0), Aarch64, true),
    ExclusiveOr3 => (("eor3", 3, 0), Aarch64, false),
    BitClearExclusiveOr => (("bcax", 3, 0), Aarch64, false),
    RotateAndExclusiveOr1 => (("rax1", 2, 0), Aarch64, false),
}

impl PackedIntegerPrimitive {
    /// A destructive form takes input zero from the old destination place.
    pub const fn reads_destination(self) -> bool {
        self.assembly_form().1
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
