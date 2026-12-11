/*
We map every sealed packed SIMD instruction (`PackedIntegerPrimitive`) to its
exact architectural CPU feature requirements on x86-64 and AArch64, and define
the guaranteed baseline feature set of each hosted `TargetProfile`.
*/

use crate::{
    Aarch64FeatureSet, Aarch64TargetFeature, TargetProfile, X86FeatureSet, X86TargetFeature,
};
use language_core::sealed_intrinsics::PackedIntegerPrimitive;

/// Minimum x86-64 and AArch64 CPU features required to execute a packed SIMD primitive.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SimdTargetFeatureRequirement {
    pub x86_64: X86FeatureSet,
    pub aarch64: Aarch64FeatureSet,
}

/// Guaranteed baseline CPU feature set for a target profile without host inference.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetBaselineFeatures {
    X86_64(X86FeatureSet),
    Aarch64(Aarch64FeatureSet),
}

pub const fn target_profile_baseline_features(
    profile: TargetProfile,
) -> Option<TargetBaselineFeatures> {
    match profile {
        TargetProfile::LinuxX64
        | TargetProfile::MacosX64
        | TargetProfile::WindowsX64
        | TargetProfile::UefiX64 => Some(TargetBaselineFeatures::X86_64(
            X86FeatureSet::BASELINE_X86_64,
        )),
        TargetProfile::MacosArm64 => Some(TargetBaselineFeatures::Aarch64(
            Aarch64FeatureSet::BASELINE_MACOS_ARM64,
        )),
        TargetProfile::LinuxArm64 | TargetProfile::WindowsArm64 => Some(
            TargetBaselineFeatures::Aarch64(Aarch64FeatureSet::BASELINE_AARCH64),
        ),
        TargetProfile::CrossPlatformCli
        | TargetProfile::LocalUnchecked
        | TargetProfile::AlphaBootstrap
        | TargetProfile::Wasm32Wasi
        | TargetProfile::Wasm32Freestanding
        | TargetProfile::Wasm32WasiP2
        | TargetProfile::Wasm64Wasi
        | TargetProfile::Wasm64Freestanding => None,
    }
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
        P::ConvertF16x4ToF32x4
        | P::ConvertF32x4ToF16x4
        | P::ConvertF16x8ToF32x8
        | P::ConvertF32x8ToF16x8 => SimdTargetFeatureRequirement {
            x86_64: X86FeatureSet::from_feature(X86::F16c),
            aarch64: neon,
        },
        P::SdotAddI8x32ToI32x8 | P::UsdotAddU8I8x32ToI32x8 => SimdTargetFeatureRequirement {
            x86_64: avx2,
            aarch64: neon,
        },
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
        P::AddF32x8 | P::SubF32x8 | P::MulF32x8 | P::SplatF32x8 | P::HsumF32x8 => {
            SimdTargetFeatureRequirement {
                x86_64: avx,
                aarch64: neon,
            }
        }

        // 256-bit AVX2 + FMA3 binary32 fused multiply-add.
        P::FmaF32x8 => SimdTargetFeatureRequirement {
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
        | P::BitcastI32x8ToU8x32
        | P::MinI16x16
        | P::MaxI16x16
        | P::BitOrI16x16
        | P::ShiftLeftI16x16
        | P::BitcastI16x16ToU8x32
        | P::MinF32x8
        | P::MaxF32x8
        | P::ConvertF32x8ToI32x8Saturating
        | P::ConvertI32x8ToF32x8
        | P::CmpGtI16x16
        | P::BitAndI16x16
        | P::BitAndNotI16x16
        | P::AbsDiffI16x16
        | P::ConcatPairI16x8ToI16x16 => SimdTargetFeatureRequirement {
            x86_64: avx2,
            aarch64: neon,
        },
    }
}

/// Checks whether `available` x86-64 features satisfy `primitive`, returning missing features on refusal.
pub const fn check_packed_primitive_for_x86(
    primitive: PackedIntegerPrimitive,
    available: X86FeatureSet,
) -> Result<(), X86FeatureSet> {
    let required = packed_primitive_features(primitive).x86_64;
    let missing = available.missing_for(required);
    if missing.is_empty() {
        Ok(())
    } else {
        Err(missing)
    }
}

/// Checks whether `available` AArch64 features satisfy `primitive`, returning missing features on refusal.
pub const fn check_packed_primitive_for_aarch64(
    primitive: PackedIntegerPrimitive,
    available: Aarch64FeatureSet,
) -> Result<(), Aarch64FeatureSet> {
    let required = packed_primitive_features(primitive).aarch64;
    let missing = available.missing_for(required);
    if missing.is_empty() {
        Ok(())
    } else {
        Err(missing)
    }
}

/// Checks whether a `TargetProfile`'s guaranteed baseline features satisfy `primitive`.
pub const fn check_packed_primitive_for_profile_baseline(
    profile: TargetProfile,
    primitive: PackedIntegerPrimitive,
) -> bool {
    match target_profile_baseline_features(profile) {
        Some(TargetBaselineFeatures::X86_64(avail)) => {
            check_packed_primitive_for_x86(primitive, avail).is_ok()
        }
        Some(TargetBaselineFeatures::Aarch64(avail)) => {
            check_packed_primitive_for_aarch64(primitive, avail).is_ok()
        }
        None => false,
    }
}

#[cfg(test)]
mod tests {
    use super::{
        check_packed_primitive_for_aarch64, check_packed_primitive_for_profile_baseline,
        check_packed_primitive_for_x86, packed_primitive_features,
    };
    use crate::{
        Aarch64FeatureSet, Aarch64TargetFeature, TargetProfile, X86FeatureSet, X86TargetFeature,
    };
    use language_core::sealed_intrinsics::PackedIntegerPrimitive;

    #[test]
    fn omega_packed_catalog_matches_each_rust_mnemonic_and_feature_mask() {
        let source = include_str!(
            "../../../../../../../source/subsystems/compiler/psi-to-native/targets/target/simd_features.omg"
        );
        let count = format!(
            "public const PACKED_PRIMITIVE_COUNT: u64 = {}u64;",
            PackedIntegerPrimitive::ALL.len()
        );
        assert!(source.lines().any(|line| line == count));

        for line in source
            .lines()
            .filter_map(|line| line.strip_prefix("public const PRIM_"))
        {
            let (name, index) = line.split_once(": u64 = ").unwrap();
            let index: usize = index.trim_end_matches("u64;").parse().unwrap();
            let primitive = PackedIntegerPrimitive::ALL[index];
            assert_eq!(
                name.replace('_', ""),
                format!("{primitive:?}").to_uppercase()
            );
        }
        let (_, table) = source.split_once("const PACKED_FEATURE_MASKS:").unwrap();
        let (_, rows) = table.split_once("= [").unwrap();
        let (rows, _) = rows.split_once("];").unwrap();
        let mut rows = rows.lines().filter(|line| !line.trim().is_empty());
        for primitive in PackedIntegerPrimitive::ALL {
            let requirement = packed_primitive_features(primitive);
            fn mask(tags: impl Iterator<Item = u8>) -> u32 {
                tags.fold(0, |bits, tag| bits | (1 << (tag - 1)))
            }
            let x86 = mask(requirement.x86_64.iter().map(X86TargetFeature::tag));
            let arm = mask(requirement.aarch64.iter().map(Aarch64TargetFeature::tag));
            let (masks, mnemonic) = rows.next().unwrap().split_once("//").unwrap();
            assert_eq!(mnemonic.trim(), primitive.mnemonic());
            assert_eq!(
                masks.trim().trim_end_matches(','),
                format!("[{x86}u32, {arm}u32]"),
                "{primitive:?}"
            );
        }
        assert_eq!(rows.next(), None);
    }

    #[test]
    fn every_packed_primitive_declares_non_empty_x86_and_aarch64_requirements() {
        for primitive in PackedIntegerPrimitive::ALL {
            let req = packed_primitive_features(primitive);
            assert!(
                !req.x86_64.is_empty(),
                "{primitive:?} must declare x86-64 feature requirements"
            );
            assert!(
                !req.aarch64.is_empty(),
                "{primitive:?} must declare AArch64 feature requirements"
            );
            assert!(req.x86_64.with_implied().contains(X86TargetFeature::Sse2));
            assert!(
                req.aarch64
                    .with_implied()
                    .contains(Aarch64TargetFeature::Neon)
            );
        }
    }

    #[test]
    fn x86_feature_implication_and_missing_feature_refusals_are_exact() {
        let sse2 = X86FeatureSet::BASELINE_X86_64;
        let avx2 = X86FeatureSet::from_feature(X86TargetFeature::Avx2);
        let avx2_fma = X86FeatureSet::from_slice(&[X86TargetFeature::Avx2, X86TargetFeature::Fma3]);
        let avx512 = X86FeatureSet::from_feature(X86TargetFeature::Avx512f);

        assert!(
            check_packed_primitive_for_x86(PackedIntegerPrimitive::WrappingAddU8x16, sse2).is_ok()
        );
        assert_eq!(
            check_packed_primitive_for_x86(PackedIntegerPrimitive::ShuffleBytesU8x16, sse2),
            Err(X86FeatureSet::from_slice(&[
                X86TargetFeature::Sse3,
                X86TargetFeature::Ssse3,
            ]))
        );
        assert!(
            check_packed_primitive_for_x86(PackedIntegerPrimitive::ShuffleBytesU8x16, avx2).is_ok()
        );
        assert_eq!(
            check_packed_primitive_for_x86(PackedIntegerPrimitive::FmaF32x4, avx2),
            Err(X86FeatureSet::from_feature(X86TargetFeature::Fma3))
        );
        assert!(check_packed_primitive_for_x86(PackedIntegerPrimitive::FmaF32x8, avx2_fma).is_ok());
        assert!(check_packed_primitive_for_x86(PackedIntegerPrimitive::FmaF32x8, avx512).is_ok());
        assert_eq!(
            check_packed_primitive_for_x86(PackedIntegerPrimitive::ClmulStepU64x2, avx512),
            Err(X86FeatureSet::from_feature(X86TargetFeature::Pclmulqdq))
        );
    }

    #[test]
    fn aarch64_profile_baselines_distinguish_generic_arm64_from_apple_silicon() {
        let generic_arm = Aarch64FeatureSet::BASELINE_AARCH64;
        assert!(
            check_packed_primitive_for_aarch64(
                PackedIntegerPrimitive::WrappingAddU8x16,
                generic_arm
            )
            .is_ok()
        );
        assert_eq!(
            check_packed_primitive_for_aarch64(
                PackedIntegerPrimitive::UdotU8x16ToU32x4,
                generic_arm
            ),
            Err(Aarch64FeatureSet::from_feature(
                Aarch64TargetFeature::DotProd
            ))
        );
        assert_eq!(
            check_packed_primitive_for_aarch64(PackedIntegerPrimitive::ClmulStepU64x2, generic_arm),
            Err(Aarch64FeatureSet::from_feature(Aarch64TargetFeature::Pmull))
        );

        assert!(!check_packed_primitive_for_profile_baseline(
            TargetProfile::LinuxArm64,
            PackedIntegerPrimitive::UdotU8x16ToU32x4,
        ));
        assert!(check_packed_primitive_for_profile_baseline(
            TargetProfile::MacosArm64,
            PackedIntegerPrimitive::UdotU8x16ToU32x4,
        ));
        assert!(check_packed_primitive_for_profile_baseline(
            TargetProfile::MacosArm64,
            PackedIntegerPrimitive::ClmulStepU64x2,
        ));
        assert!(check_packed_primitive_for_profile_baseline(
            TargetProfile::WindowsX64,
            PackedIntegerPrimitive::WrappingAddU8x16,
        ));
        assert!(!check_packed_primitive_for_profile_baseline(
            TargetProfile::WindowsX64,
            PackedIntegerPrimitive::FmaF32x8,
        ));
    }
}
