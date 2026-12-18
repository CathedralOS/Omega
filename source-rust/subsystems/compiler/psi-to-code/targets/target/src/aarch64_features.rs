// Profile-bound AArch64 CPU target-feature requirements (`Aarch64FeatureRequirement`) with canonical BLAKE3 identities.

use crate::digest_encoder::DomainDigestEncoder;
use crate::{Architecture, TargetProfile};

const AARCH64_FEATURE_REQUIREMENT_SCHEMA: &[u8] = b"omega.aarch64-feature-requirement.v1";

use crate::Aarch64FeatureSet;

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
