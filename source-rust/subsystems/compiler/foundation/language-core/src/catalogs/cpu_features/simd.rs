// Exhaustive x86-64 and AArch64 CPU feature requirements for every
// `PackedIntegerPrimitive` in `cpu_features`.

use super::{Aarch64FeatureSet, Aarch64TargetFeature, X86FeatureSet, X86TargetFeature};
use crate::sealed_intrinsics::PackedIntegerPrimitive;

/// Minimum x86-64 and AArch64 CPU features required to execute a packed SIMD primitive.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SimdTargetFeatureRequirement {
    pub x86_64: X86FeatureSet, // Minimum x86-64 feature(s) before implication closure.
    pub aarch64: Aarch64FeatureSet, // Minimum AArch64 feature(s) before implication closure.
}

/// Exhaustive CPU feature contract for every sealed packed SIMD instruction.
pub const fn packed_primitive_features(
    primitive: PackedIntegerPrimitive,
) -> SimdTargetFeatureRequirement {
    use Aarch64TargetFeature as Arm;
    use PackedIntegerPrimitive as P;
    use X86TargetFeature as X86;

    let sse2 = X86FeatureSet::from_feature(X86::Sse2);
    let ssse3 = X86FeatureSet::from_feature(X86::Ssse3);
    let sse4_1 = X86FeatureSet::from_feature(X86::Sse4_1);
    let sse4_2 = X86FeatureSet::from_feature(X86::Sse4_2);
    let pclmul = X86FeatureSet::from_feature(X86::Pclmulqdq);
    let avx = X86FeatureSet::from_feature(X86::Avx);
    let avx2 = X86FeatureSet::from_feature(X86::Avx2);
    let fma3 = X86FeatureSet::from_feature(X86::Fma3);
    let avx2_fma = X86FeatureSet::from_slice(&[X86::Avx2, X86::Fma3]);

    let neon = Aarch64FeatureSet::from_feature(Arm::Neon);
    let dotprod = Aarch64FeatureSet::from_feature(Arm::DotProd);
    let pmull = Aarch64FeatureSet::from_feature(Arm::Pmull);

    match primitive {
        P::AesEncryptRound
        | P::AesEncryptLastRound
        | P::AesDecryptRound
        | P::AesDecryptLastRound => SimdTargetFeatureRequirement {
            x86_64: X86FeatureSet::from_feature(X86::AesNi),
            aarch64: Aarch64FeatureSet::EMPTY,
        },
        P::AesEncryptAfterKey | P::AesDecryptAfterKey | P::AesMixColumns => {
            SimdTargetFeatureRequirement {
                x86_64: X86FeatureSet::EMPTY,
                aarch64: Aarch64FeatureSet::from_feature(Arm::Aes),
            }
        }
        P::AesInverseMixColumns => SimdTargetFeatureRequirement {
            x86_64: X86FeatureSet::from_feature(X86::AesNi),
            aarch64: Aarch64FeatureSet::from_feature(Arm::Aes),
        },
        P::Sha256Message1 | P::Sha256Schedule0 => SimdTargetFeatureRequirement {
            x86_64: X86FeatureSet::from_feature(X86::ShaNi),
            aarch64: Aarch64FeatureSet::from_feature(Arm::Sha2),
        },
        P::Sha256Message2 | P::Sha256Rounds2 => SimdTargetFeatureRequirement {
            x86_64: X86FeatureSet::from_feature(X86::ShaNi),
            aarch64: Aarch64FeatureSet::EMPTY,
        },
        P::Sha256HashUpper | P::Sha256HashLower | P::Sha256Schedule1 => {
            SimdTargetFeatureRequirement {
                x86_64: X86FeatureSet::EMPTY,
                aarch64: Aarch64FeatureSet::from_feature(Arm::Sha2),
            }
        }
        P::ExclusiveOr3 | P::BitClearExclusiveOr | P::RotateAndExclusiveOr1 => {
            SimdTargetFeatureRequirement {
                x86_64: X86FeatureSet::EMPTY,
                aarch64: Aarch64FeatureSet::from_feature(Arm::Sha3),
            }
        }
        // The selected x86 form uses VEX.128 and needs AVX in addition to PCLMUL.
        P::Pclmulqdq | P::Pmull | P::Pmull2 => SimdTargetFeatureRequirement {
            x86_64: pclmul.with(X86::Avx),
            aarch64: pmull,
        },
        P::ConvertF16x4ToF32x4
        | P::ConvertF32x4ToF16x4
        | P::ConvertF16x8ToF32x8
        | P::ConvertF32x8ToF16x8 => SimdTargetFeatureRequirement {
            x86_64: X86FeatureSet::from_feature(X86::F16c),
            aarch64: neon,
        },
        P::UsdotAddU8I8x64ToI32x16 | P::SdotAddI8x32ToI32x8 | P::UsdotAddU8I8x32ToI32x8 => {
            SimdTargetFeatureRequirement {
                x86_64: avx2,
                aarch64: neon,
            }
        }
        P::UsdotAddU8I8x16ToI32x4 => SimdTargetFeatureRequirement {
            x86_64: avx,
            aarch64: neon,
        },
        // Baseline 128-bit integer and binary32 arithmetic / bitwise / unpack / compare / pack.
        P::WrappingAddI16x8
        | P::WrappingSubI16x8
        | P::UnpackLowWords
        | P::UnpackHighWords
        | P::UnpackLowDoublewords
        | P::UnpackHighDoublewords
        | P::UnpackLowQuadwords
        | P::UnpackHighQuadwords
        | P::ShiftRightI16x8
        | P::NarrowI16x8ToU8x8Saturating
        | P::NarrowI16x8ToU8x4Saturating
        | P::LoadI16x4ZeroExtend
        | P::WrappingAddU8x16
        | P::MinI16x8
        | P::CmpGtI16x8
        | P::BitAndI16x8
        | P::BitAndNotI16x8
        | P::WrappingAddU32x4
        | P::BitXorU64x2
        | P::AddF32x4
        | P::SubF32x4
        | P::MulF32x4
        | P::AbsDiffI16x8
        | P::WrappingMulI16x8
        | P::BitOrU8x16
        | P::WrappingAddI32x4
        | P::ShiftRightI32x4
        | P::NarrowI32x4ToI16x4Saturating
        | P::WrappingSubI32x4
        | P::PackI32x4PairToI16x8Saturating
        | P::Deinterleave3U8x16
        | P::Interleave3U8x16
        | P::ConcatU8x8
        | P::Deinterleave4U8x16
        | P::Interleave4U8x16
        | P::Interleave4U8x8
        | P::NarrowPairI16x8ToU8x16Saturating
        | P::RoundingShiftRightI32x4
        | P::WidenLowI16x8ToI32x4
        | P::WidenHighI16x8ToI32x4
        | P::CmpEqU8x16
        | P::CmpGtI8x16
        | P::BitAndU8x16
        | P::MovemaskU8x16
        | P::MovemaskU32x4
        | P::MovemaskU64x2
        | P::ShiftLeftU32x4
        | P::ShiftRightLogicalU32x4
        | P::ShiftLeftI32x4
        | P::ShiftRightLogicalI32x4
        | P::ShiftLeftI16x8
        | P::ShiftRightLogicalI16x8
        | P::ShiftLeftU64x2
        | P::ShiftRightLogicalU64x2
        | P::ShiftLeftBytesU8x16
        | P::ShiftRightBytesU8x16
        | P::ShuffleU32x4
        | P::BitAndU32x4
        | P::BitAndNotU32x4
        | P::BitXorU32x4
        | P::BitOrU32x4
        | P::BitAndI32x4
        | P::BitAndNotI32x4
        | P::BitOrI32x4
        | P::BitXorI32x4
        | P::BitOrI16x8
        | P::BitXorI16x8
        | P::BitAndU16x8
        | P::BitAndNotU16x8
        | P::BitOrU16x8
        | P::BitXorU16x8
        | P::BitAndI8x16
        | P::BitAndNotI8x16
        | P::BitOrI8x16
        | P::BitXorI8x16
        | P::BitAndNotU8x16
        | P::LoadLeU32x4
        | P::UnpackLowDoublewordsU32x4
        | P::UnpackHighDoublewordsU32x4
        | P::UnpackLowQuadwordsU32x4
        | P::UnpackHighQuadwordsU32x4
        | P::UnpackLowDoublewordsI32x4
        | P::UnpackHighDoublewordsI32x4
        | P::UnpackLowQuadwordsI32x4
        | P::UnpackHighQuadwordsI32x4
        | P::WrappingSubU8x16
        | P::MinU8x16
        | P::MaxU8x16
        | P::CmpEqU32x4
        | P::CmpGtI32x4
        | P::DivF32x4
        | P::AddF64x2
        | P::SubF64x2
        | P::MulF64x2
        | P::DivF64x2
        | P::SqrtF32x4
        | P::NegF32x4
        | P::ShuffleF32x4
        | P::BitSelectF32x4
        | P::SqrtF64x2
        | P::ConvertI32x4ToF32x4
        | P::ConvertF32x4ToI32x4Saturating
        | P::CmpEqF32x4
        | P::CmpLtF32x4
        | P::CmpLeF32x4
        | P::CmpEqF64x2
        | P::CmpLtF64x2
        | P::CmpLeF64x2
        | P::MinF32x4
        | P::MaxF32x4
        | P::MinF64x2
        | P::MaxF64x2
        | P::MulHighI16x8
        | P::WrappingAddU64x2
        | P::WrappingSubU64x2
        | P::MaxI16x8
        | P::CmpEqI16x8
        | P::WrappingSubU32x4
        | P::SaturatingAddU8x16
        | P::SaturatingSubU8x16
        | P::SaturatingAddI8x16
        | P::SaturatingSubI8x16
        | P::SaturatingAddI16x8
        | P::SaturatingSubI16x8
        | P::SaturatingAddU16x8
        | P::SaturatingSubU16x8
        | P::AvgU8x16
        | P::AvgU8x8
        | P::AvgU16x8
        | P::MulHighU16x8
        | P::MulAddWordsToI32x4
        | P::MulAddI16x8
        | P::MulSubI16x8
        | P::WidenMulU8x8ToU16x8
        | P::WidenMulAddU8x8ToU16x8
        | P::UdotAddU8x16ToU32x4
        | P::SdotAddI8x16ToI32x4
        | P::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating
        | P::CmpGeU16x8
        | P::CmpGtU16x8
        | P::SubHalvingU16x8
        | P::ShiftLanesI16x8
        | P::ShiftLanesU16x8
        | P::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating
        | P::ReduceAddU8x16
        | P::ReduceMinU8x16
        | P::ReduceMaxU8x16
        | P::ReduceAddI16x8
        | P::ReduceMinI16x8
        | P::ReduceMaxI16x8
        | P::ReduceMinU16x8
        | P::ReduceMaxU16x8
        | P::ReduceAddI32x4
        | P::ReduceMinI32x4
        | P::ReduceMaxI32x4
        | P::ReduceMinU32x4
        | P::ReduceMaxU32x4
        | P::LoadLeI16x8
        | P::StoreLeI16x8
        | P::LoadLeU16x8
        | P::StoreLeU16x8
        | P::LoadLeI32x4
        | P::StoreLeI32x4
        | P::StoreLeU32x4
        | P::CastU16x8ToI16x8
        | P::CastI16x8ToU16x8
        | P::CastU32x4ToI32x4
        | P::CastI32x4ToU32x4
        | P::CastU64x2ToU8x16
        | P::CastU8x16ToU64x2
        | P::UnpackLowBytesU8x16
        | P::UnpackHighBytesU8x16
        | P::UnpackLowWordsU8x16
        | P::UnpackHighWordsU8x16
        | P::UnpackLowDoublewordsU8x16
        | P::UnpackHighDoublewordsU8x16
        | P::UnpackLowQuadwordsU8x16
        | P::UnpackHighQuadwordsU8x16
        | P::AbsF32x4
        | P::AbsF64x2
        | P::NegF64x2
        | P::HsumF32x4
        | P::HminF32x4
        | P::HmaxF32x4
        | P::HsumF64x2
        | P::HminF64x2
        | P::HmaxF64x2
        | P::LoadLeF32x4
        | P::StoreLeF32x4
        | P::LoadLeF64x2
        | P::StoreLeF64x2 => SimdTargetFeatureRequirement {
            x86_64: sse2,
            aarch64: neon,
        },

        // SSSE3: pshufb / pabsb / pabsw / pabsd / pmulhrsw.
        P::AbsI16x8
        | P::AbsI8x16
        | P::AbsI32x4
        | P::ShuffleBytesU8x16
        | P::TableLookup2U8x16
        | P::AlignRightBytesU8x16
        | P::MulHighRoundScaleI16x8
        | P::MulAddBytesU8x16I8x16SaturatingToI16x8 => SimdTargetFeatureRequirement {
            x86_64: ssse3,
            aarch64: neon,
        },

        // SSE4.1: pmovzxbw / pmovsxwd / pmulld / pminsb / pmaxsb / pminuw / pmaxuw / pminsd / pmaxsd / pminud / pmaxud.
        P::WidenU8x8ToI16x8
        | P::WidenAddU8x8ToI16x8
        | P::WidenAddLowU8x16ToI16x8
        | P::WidenAddHighU8x16ToI16x8
        | P::WidenU8x4ToI16x8
        | P::WidenDupU8x4ToI16x8
        | P::WidenI16x4ToI32x4
        | P::WrappingMulI32x4
        | P::MinI8x16
        | P::MaxI8x16
        | P::MinU16x8
        | P::MaxU16x8
        | P::MinI32x4
        | P::MaxI32x4
        | P::MinU32x4
        | P::MaxU32x4
        | P::CmpEqU64x2 => SimdTargetFeatureRequirement {
            x86_64: sse4_1,
            aarch64: neon,
        },

        // SSE4.2: pcmpgtq.
        P::CmpGtI64x2 => SimdTargetFeatureRequirement {
            x86_64: sse4_2,
            aarch64: neon,
        },

        // Unsigned 8-bit dot product into 32-bit lanes (SSE4.1+SSSE3 on x86-64, DotProd on AArch64).
        P::UdotU8x16ToU32x4 => SimdTargetFeatureRequirement {
            x86_64: sse4_1,
            aarch64: dotprod,
        },

        // Carry-less polynomial multiply fold (PCLMULQDQ on x86-64, PMULL on AArch64).
        P::ClmulStepU64x2 => SimdTargetFeatureRequirement {
            x86_64: pclmul,
            aarch64: pmull,
        },

        // 128-bit IEEE-754 fused multiply-add.
        P::FmaF32x4 | P::FmaF64x2 => SimdTargetFeatureRequirement {
            x86_64: fma3,
            aarch64: neon,
        },

        // 256-bit AVX binary32 vector operations (non-FMA).
        P::AddF32x16
        | P::MulF32x16
        | P::AddF32x8
        | P::SubF32x8
        | P::MulF32x8
        | P::SplatF32x8
        | P::HsumF32x8 => SimdTargetFeatureRequirement {
            x86_64: avx,
            aarch64: neon,
        },

        // 256-bit AVX2 + FMA3 binary32 fused multiply-add.
        P::FmaF32x16 | P::FmaF32x8 => SimdTargetFeatureRequirement {
            x86_64: avx2_fma,
            aarch64: neon,
        },

        // 256-bit AVX2 packed integer operations (lowered to 2x128-bit NEON on AArch64).
        P::WrappingAddI16x16
        | P::WrappingSubI16x16
        | P::MulAddWordsI16x16ToI32x8
        | P::WrappingAddI32x8
        | P::WrappingSubI32x8
        | P::WrappingMulI32x8
        | P::PackI32x8PairToI16x16Saturating
        | P::NarrowPairI16x16ToU8x32Saturating
        | P::ShiftRightI16x16
        | P::ShiftRightI32x8
        | P::WidenU8x16ToI16x16
        | P::WidenI16x8ToI32x8
        | P::WrappingAddU8x32
        | P::WrappingSubU8x32
        | P::SaturatingAddU8x32
        | P::SaturatingAddI8x32
        | P::WrappingAddU16x16
        | P::WrappingSubU16x16
        | P::WrappingMulU16x16
        | P::SaturatingAddU16x16
        | P::SaturatingSubU16x16
        | P::MinU16x16
        | P::MaxU16x16
        | P::CmpEqU16x16
        | P::BitAndU16x16
        | P::BitOrU16x16
        | P::BitXorU16x16
        | P::WrappingAddI64x4
        | P::WrappingSubI64x4
        | P::CmpEqI64x4
        | P::CmpGtI64x4
        | P::BitAndI64x4
        | P::BitOrI64x4
        | P::BitXorI64x4
        | P::WrappingAddU16x32
        | P::WrappingSubU16x32
        | P::WrappingMulU16x32
        | P::SaturatingAddU16x32
        | P::SaturatingSubU16x32
        | P::MinU16x32
        | P::MaxU16x32
        | P::BitAndU16x32
        | P::BitOrU16x32
        | P::BitXorU16x32
        | P::WrappingAddI64x8
        | P::WrappingSubI64x8
        | P::BitAndI64x8
        | P::BitOrI64x8
        | P::BitXorI64x8
        | P::WrappingAddI8x64
        | P::WrappingSubI8x64
        | P::SaturatingAddI8x64
        | P::SaturatingSubI8x64
        | P::MinI8x64
        | P::MaxI8x64
        | P::BitAndI8x64
        | P::BitOrI8x64
        | P::BitXorI8x64
        | P::SaturatingSubI8x32
        | P::MinI8x32
        | P::MaxI8x32
        | P::CmpGtI8x32
        | P::BitAndNotU8x32
        | P::AbsI8x32
        | P::BitcastI8x32ToU8x32
        | P::BitcastU8x32ToI8x32
        | P::SaturatingSubU8x32
        | P::BitXorU8x32
        | P::BitAndU8x32
        | P::BitOrU8x32
        | P::MinU8x32
        | P::ShuffleBytesU8x32
        | P::MaxU8x32
        | P::EqualU8x32
        | P::UnpackLowWordsInLanesI16x16
        | P::UnpackHighWordsInLanesI16x16
        | P::PackI32x8PairInLanesToI16x16Saturating
        | P::UnpackLowDoublewordsInLanesI16x16
        | P::UnpackHighDoublewordsInLanesI16x16
        | P::UnpackLowQuadwordsInLanesI16x16
        | P::UnpackHighQuadwordsInLanesI16x16
        | P::NarrowPairInLanesI16x16ToU8x32Saturating
        | P::BroadcastPairI16x4ToI16x16
        | P::ConcatPairU8x16ToU8x32
        | P::WidenLowInLanesU8x32ToI16x16
        | P::WidenHighInLanesU8x32ToI16x16
        | P::LowHalfU8x32
        | P::HighHalfU8x32
        | P::LowHalfI16x16
        | P::HighHalfI16x16
        | P::LowHalfI32x8
        | P::HighHalfI32x8
        | P::WrappingMulI16x16
        | P::MulHighI16x16
        | P::MulHighRoundScaleI16x16
        | P::MulAddBytesU8x32I8x32SaturatingToI16x16
        | P::AlignRightBytesU8x32
        | P::Permute2x128I16x16
        | P::UnpackLowDwordsInLanesI32x8
        | P::UnpackHighDwordsInLanesI32x8
        | P::WidenU8x8ToI32x8
        | P::UnpackLowBytesInLanesU8x32
        | P::UnpackHighBytesInLanesU8x32
        | P::UnpackLowWordsInLanesU8x32
        | P::UnpackHighWordsInLanesU8x32
        | P::MinI32x8
        | P::MaxI32x8
        | P::BitAndI32x8
        | P::BitOrI32x8
        | P::ShiftRightLogicalI32x8
        | P::PermuteVarI32x8
        | P::LoadLeI32x8
        | P::BitcastI32x8ToU8x32
        | P::MinI16x16
        | P::MaxI16x16
        | P::BitOrI16x16
        | P::ShiftLeftI16x16
        | P::ShiftRightLogicalI16x16
        | P::BitcastI16x16ToU8x32
        | P::BitcastU8x32ToI16x16
        | P::MovemaskU8x32
        | P::MinF32x8
        | P::MaxF32x8
        | P::ConvertF32x8ToI32x8Saturating
        | P::ConvertI32x8ToF32x8
        | P::CmpGtI16x16
        | P::BitAndI16x16
        | P::BitAndNotI16x16
        | P::AbsDiffI16x16
        | P::ConcatPairI16x8ToI16x16
        | P::ConcatPairI32x4ToI32x8
        | P::LowHalfF32x8
        | P::HighHalfF32x8
        | P::ConcatPairF32x4ToF32x8
        | P::NegF32x8
        | P::CmpEqF32x8
        | P::CmpLtF32x8
        | P::CmpLeF32x8
        | P::BitSelectF32x8 => SimdTargetFeatureRequirement {
            x86_64: avx2,
            aarch64: neon,
        },
    }
}
