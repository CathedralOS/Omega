// Profile-bound AArch64 CPU target-feature requirements (`Aarch64FeatureRequirement`) with canonical BLAKE3 identities.

use crate::digest_encoder::DomainDigestEncoder;
use crate::{Architecture, TargetProfile};

const AARCH64_FEATURE_REQUIREMENT_SCHEMA: &[u8] = b"omega.aarch64-feature-requirement.v1";

use crate::{Aarch64FeatureSet, Aarch64TargetFeature as Feature};

/// Linux arm64 UAPI asm/hwcap.h. All bits of the returned field must be
/// present, including both scalar FPHP and vector ASIMDHP for FP16.
/// The tuple gives the auxiliary vector key, first bit and field width.
pub const fn aarch64_linux_probe(feature: Feature) -> (u64, u8, u8) {
    const AT_HWCAP: u64 = 16;
    const AT_HWCAP2: u64 = 26;
    match feature {
        Feature::Neon => (AT_HWCAP, 1, 1),
        Feature::DotProd => (AT_HWCAP, 20, 1),
        Feature::Pmull => (AT_HWCAP, 4, 1),
        Feature::Sha3 => (AT_HWCAP, 17, 1),
        Feature::Sve => (AT_HWCAP, 22, 1),
        Feature::Lse => (AT_HWCAP, 8, 1),
        Feature::Fp16 => (AT_HWCAP, 9, 2),
        Feature::Rdm => (AT_HWCAP, 12, 1),
        Feature::Crc32 => (AT_HWCAP, 7, 1),
        Feature::Aes => (AT_HWCAP, 3, 1),
        Feature::Sha2 => (AT_HWCAP, 6, 1),
        Feature::I8mm => (AT_HWCAP2, 13, 1),
        Feature::Cssc => (AT_HWCAP2, 34, 1),
        Feature::Dit => (AT_HWCAP, 24, 1),
        Feature::Sb => (AT_HWCAP, 29, 1),
    }
}

/// XNU osfmk/arm/arm_features.inc. A missing key reports false.
pub const fn aarch64_macos_probe(feature: Feature) -> &'static std::ffi::CStr {
    match feature {
        Feature::Neon => c"hw.optional.neon",
        Feature::DotProd => c"hw.optional.arm.FEAT_DotProd",
        Feature::Pmull => c"hw.optional.arm.FEAT_PMULL",
        Feature::Sha3 => c"hw.optional.arm.FEAT_SHA3",
        Feature::Sve => c"hw.optional.arm.FEAT_SVE",
        Feature::Lse => c"hw.optional.arm.FEAT_LSE",
        Feature::Fp16 => c"hw.optional.arm.FEAT_FP16",
        Feature::Rdm => c"hw.optional.arm.FEAT_RDM",
        Feature::Crc32 => c"hw.optional.arm.FEAT_CRC32",
        Feature::Aes => c"hw.optional.arm.FEAT_AES",
        Feature::Sha2 => c"hw.optional.arm.FEAT_SHA256",
        Feature::I8mm => c"hw.optional.arm.FEAT_I8MM",
        Feature::Cssc => c"hw.optional.arm.FEAT_CSSC",
        Feature::Dit => c"hw.optional.arm.FEAT_DIT",
        Feature::Sb => c"hw.optional.arm.FEAT_SB",
    }
}

/// Windows SDK winnt.h PF_ARM_* identifiers. The V8 crypto flag
/// covers AES, PMULL and SHA2. No flag exists for RDM or CSSC.
pub const fn aarch64_windows_probe(feature: Feature) -> Option<u32> {
    match feature {
        Feature::Neon => Some(19),
        Feature::DotProd => Some(43),
        Feature::Pmull | Feature::Aes | Feature::Sha2 => Some(30),
        Feature::Sha3 => Some(64),
        Feature::Sve => Some(46),
        Feature::Lse => Some(34),
        Feature::Fp16 => Some(67),
        Feature::Crc32 => Some(31),
        Feature::I8mm => Some(66),
        Feature::Rdm | Feature::Cssc | Feature::Dit | Feature::Sb => None,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Aarch64FeatureRequirement {
    profile: TargetProfile,      // Always an `Architecture::Aarch64` profile.
    features: Aarch64FeatureSet, // Closed under `with_implied()` so prerequisite features are explicit.
    identity: [u8; 32], // Domain-separated digest over `profile.identity()` and sorted feature tags.
}

impl Aarch64FeatureRequirement {
    pub fn for_profile(profile: TargetProfile, features: Aarch64FeatureSet) -> Option<Self> {
        if profile.native_target().architecture != Architecture::Aarch64 {
            return None;
        }
        let canonical = features.with_implied();
        Some(Self {
            profile,
            features: canonical,
            identity: requirement_identity(profile, canonical),
        })
    }

    pub const fn profile(self) -> TargetProfile {
        self.profile
    }

    pub const fn features(self) -> Aarch64FeatureSet {
        self.features
    }

    pub const fn identity(self) -> [u8; 32] {
        self.identity
    }

    pub fn has_canonical_identity(self) -> bool {
        self.profile.native_target().architecture == Architecture::Aarch64
            && self.features == self.features.with_implied()
            && self.identity == requirement_identity(self.profile, self.features)
    }
}

fn requirement_identity(profile: TargetProfile, features: Aarch64FeatureSet) -> [u8; 32] {
    let mut digest = DomainDigestEncoder::new(AARCH64_FEATURE_REQUIREMENT_SCHEMA);
    digest.bytes(profile.identity().as_str().as_bytes());
    digest.u64(features.iter().count() as u64);
    for feature in features.iter() {
        digest.byte(feature.tag());
    }
    digest.finish()
}

#[cfg(test)]
mod tests {
    use super::{Aarch64FeatureRequirement, Aarch64FeatureSet};
    use crate::Aarch64TargetFeature;
    use crate::TargetProfile;

    #[test]
    fn macos_baseline_requires_the_common_m_series_features() {
        use Aarch64TargetFeature::*;
        assert_eq!(
            Aarch64FeatureSet::BASELINE_MACOS_ARM64,
            Aarch64FeatureSet::from_slice(&[
                Neon, DotProd, Pmull, Sha3, Lse, Fp16, Rdm, Crc32, Aes, Sha2
            ]),
        );
        assert_eq!(
            Aarch64FeatureSet::BASELINE_AARCH64,
            Aarch64FeatureSet::from_feature(Neon)
        );
    }

    #[test]
    fn aarch64_feature_set_implies_neon_and_reports_missing() {
        let dot = Aarch64FeatureSet::from_feature(Aarch64TargetFeature::DotProd);
        assert!(dot.satisfies(Aarch64FeatureSet::BASELINE_AARCH64));
        assert!(!Aarch64FeatureSet::BASELINE_AARCH64.satisfies(dot));
        assert_eq!(
            Aarch64FeatureSet::BASELINE_AARCH64.missing_for(dot),
            Aarch64FeatureSet::from_feature(Aarch64TargetFeature::DotProd)
        );
        assert!(Aarch64FeatureSet::BASELINE_MACOS_ARM64.satisfies(dot));
        assert!(
            Aarch64FeatureSet::BASELINE_MACOS_ARM64
                .satisfies(Aarch64FeatureSet::from_feature(Aarch64TargetFeature::Pmull))
        );
    }

    #[test]
    fn aarch64_feature_requirement_binds_exact_arm64_profiles() {
        let req_linux = Aarch64FeatureRequirement::for_profile(
            TargetProfile::LinuxArm64,
            Aarch64FeatureSet::from_feature(Aarch64TargetFeature::DotProd),
        )
        .unwrap();
        let req_macos = Aarch64FeatureRequirement::for_profile(
            TargetProfile::MacosArm64,
            Aarch64FeatureSet::from_feature(Aarch64TargetFeature::DotProd),
        )
        .unwrap();
        assert!(req_linux.has_canonical_identity());
        assert!(req_macos.has_canonical_identity());
        assert_ne!(req_linux.identity(), req_macos.identity());
        assert!(req_linux.features().contains(Aarch64TargetFeature::Neon));
        assert!(
            Aarch64FeatureRequirement::for_profile(
                TargetProfile::LinuxX64,
                Aarch64FeatureSet::BASELINE_AARCH64
            )
            .is_none()
        );
    }
}
