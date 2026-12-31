// Maps `TargetProfile` baselines to guaranteed x86-64/AArch64 SIMD feature sets and checks packed integer primitives against available features.

use crate::{Aarch64FeatureSet, TargetProfile, X86FeatureSet};
use language_core::cpu_features::packed_primitive_features;
use language_core::sealed_intrinsics::PackedIntegerPrimitive;

pub use language_core::cpu_features::CpuFeatureSet as TargetBaselineFeatures;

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
        // Apple Silicon (macOS ARM64, iOS 17+ A12+, and Apple Silicon iOS
        // Simulator) guarantees a wider baseline (e.g. DotProd, Pmull) than
        // generic Linux/Windows AArch64 targets.
        TargetProfile::MacosArm64 | TargetProfile::IosArm64 | TargetProfile::IosArm64Simulator => {
            Some(TargetBaselineFeatures::Aarch64(
                Aarch64FeatureSet::BASELINE_MACOS_ARM64,
            ))
        }
        TargetProfile::LinuxArm64 | TargetProfile::WindowsArm64 => Some(
            TargetBaselineFeatures::Aarch64(Aarch64FeatureSet::BASELINE_AARCH64),
        ),
        TargetProfile::CrossPlatformCli
        | TargetProfile::LocalUnchecked
        | TargetProfile::LinuxRiscv64
        | TargetProfile::AlphaBootstrap
        | TargetProfile::Wasm32Wasi
        | TargetProfile::Wasm32Freestanding
        | TargetProfile::Wasm32WasiP2
        | TargetProfile::Wasm64Wasi
        | TargetProfile::Wasm64Freestanding => None,
    }
}

/// Checks whether `available` x86-64 features satisfy `primitive`, returning missing features on refusal.
pub const fn check_packed_primitive_for_x86(
    primitive: PackedIntegerPrimitive,
    available: X86FeatureSet,
) -> Result<(), X86FeatureSet> {
    let required = packed_primitive_features(primitive).x86_64;
    let missing = available.missing_for(required);
    if !required.is_empty() && missing.is_empty() {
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
    if !required.is_empty() && missing.is_empty() {
        Ok(())
    } else {
        Err(missing)
    }
}

/// Checks whether a `TargetProfile`'s guaranteed baseline features satisfy `primitive`.
#[cfg(test)]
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

    fn omega_table<'source>(
        source: &'source str,
        declaration: &str,
    ) -> impl Iterator<Item = &'source str> {
        let (_, table) = source.split_once(declaration).unwrap();
        let (_, rows) = table.split_once("= [").unwrap();
        let (rows, _) = rows.split_once("];").unwrap();
        rows.lines()
            .map(str::trim)
            .filter(|line| !line.is_empty())
            .map(|line| line.trim_end_matches(','))
    }

    #[test]
    fn omega_target_aliases_use_the_corresponding_language_primitive() {
        let source = include_str!(
            "../../../../../../../../source/subsystems/compiler/psi-to-code/targets/target/features/simd_features.omg"
        );
        for declaration in source
            .lines()
            .filter_map(|line| line.strip_prefix("public const PRIM_"))
        {
            let (name, value) = declaration.split_once(": u64 = ").unwrap();
            assert_eq!(value, format!("|primitives|::PACKED_{name} as u64;"));
        }
    }

    #[test]
    fn omega_packed_catalog_matches_each_rust_mnemonic_and_feature_mask() {
        let catalog = include_str!(
            "../../../../../../../../source/subsystems/compiler/foundation/language-core/intrinsics/packed_integer_intrinsics.omg"
        );
        let features = include_str!(
            "../../../../../../../../source/subsystems/compiler/foundation/language-core/machine/cpu_features.omg"
        );
        let count = format!(
            "public const PACKED_INTEGER_PRIMITIVE_COUNT: u64 = {}u64;",
            PackedIntegerPrimitive::ALL.len()
        );
        assert!(catalog.lines().any(|line| line == count));
        let mut ordinals = catalog.lines().filter_map(|line| {
            let declaration = line.strip_prefix("public const PACKED_")?;
            declaration.split_once(": u16 = ")
        });
        let (_, mnemonic_fn) = catalog
            .split_once("public machine packed_integer_mnemonic(")
            .unwrap();
        let (_, mnemonic_arms) = mnemonic_fn
            .split_once("transition primitive as u64 {")
            .unwrap();
        let (mnemonic_arms, _) = mnemonic_arms.split_once("_ ->").unwrap();
        let mut names = mnemonic_arms
            .lines()
            .map(str::trim)
            .filter(|line| !line.is_empty())
            .map(|line| line.trim_end_matches(','));
        let mut operands = omega_table(catalog, "const OPERAND_COUNTS:");
        let mut masks = omega_table(features, "const PACKED_FEATURE_MASKS:");
        for (ordinal, primitive) in PackedIntegerPrimitive::ALL.into_iter().enumerate() {
            let (name, index) = ordinals.next().unwrap();
            assert_eq!(index, format!("{ordinal}u16;"));
            assert_eq!(
                name.replace('_', ""),
                format!("{primitive:?}").to_uppercase()
            );
            assert_eq!(
                names.next().unwrap(),
                format!("{ordinal}u64 -> {:?}", primitive.mnemonic())
            );
            let expected_counts =
                format!("[{}u8, {}u8]", primitive.inputs(), primitive.immediates());
            let (counts, mnemonic) = operands.next().unwrap().split_once("//").unwrap();
            assert_eq!(mnemonic.trim(), primitive.mnemonic());
            assert_eq!(
                counts.trim().trim_end_matches(','),
                expected_counts,
                "{primitive:?}"
            );

            let requirement = packed_primitive_features(primitive);
            fn mask(tags: impl Iterator<Item = u8>) -> u32 {
                tags.fold(0, |bits, tag| bits | (1 << (tag - 1)))
            }
            let x86 = mask(requirement.x86_64.iter().map(X86TargetFeature::tag));
            let arm = mask(requirement.aarch64.iter().map(Aarch64TargetFeature::tag));
            let (bits, mnemonic) = masks.next().unwrap().split_once("//").unwrap();
            assert_eq!(mnemonic.trim(), primitive.mnemonic());
            assert_eq!(
                bits.trim().trim_end_matches(','),
                format!("[{x86}u32, {arm}u32]"),
                "{primitive:?}"
            );
        }
        assert_eq!(ordinals.next(), None);
        assert_eq!(names.next(), None);
        assert_eq!(operands.next(), None);
        assert_eq!(masks.next(), None);
    }

    #[test]
    fn every_packed_primitive_requires_features_on_each_supported_target() {
        use language_core::inline_assembly::AsmTargetApplicability;
        for primitive in PackedIntegerPrimitive::ALL {
            let requirements = packed_primitive_features(primitive);
            let (architecture, _) = primitive.assembly_form();
            match architecture {
                AsmTargetApplicability::X86_64 => assert!(!requirements.x86_64.is_empty()),
                AsmTargetApplicability::Aarch64 => assert!(!requirements.aarch64.is_empty()),
                AsmTargetApplicability::Any => {
                    assert!(!requirements.x86_64.is_empty());
                    assert!(!requirements.aarch64.is_empty());
                }
            }
            if requirements.x86_64.is_empty() {
                assert!(check_packed_primitive_for_x86(primitive, X86FeatureSet::EMPTY).is_err());
            }
            if requirements.aarch64.is_empty() {
                assert!(
                    check_packed_primitive_for_aarch64(primitive, Aarch64FeatureSet::EMPTY)
                        .is_err()
                );
            }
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
