/*
We model closed AArch64 CPU target-feature sets and profile-bound feature
requirements (`Neon`, `DotProd`, `Pmull`, `Sha3`, `Sve`) without inferring
hardware capabilities from the build host.
*/

use crate::digest_encoder::DomainDigestEncoder;
use crate::{Architecture, TargetProfile};

const AARCH64_FEATURE_REQUIREMENT_SCHEMA: &[u8] = b"omega.aarch64-feature-requirement.v1";

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Aarch64TargetFeature {
    Neon,
    DotProd,
    Pmull,
    Sha3,
    Sve,
}

impl Aarch64TargetFeature {
    pub const ALL: [Self; 5] = [
        Self::Neon,
        Self::DotProd,
        Self::Pmull,
        Self::Sha3,
        Self::Sve,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            Self::Neon => "neon",
            Self::DotProd => "dotprod",
            Self::Pmull => "pmull",
            Self::Sha3 => "sha3",
            Self::Sve => "sve",
        }
    }

    pub const fn tag(self) -> u8 {
        match self {
            Self::Neon => 1,
            Self::DotProd => 2,
            Self::Pmull => 3,
            Self::Sha3 => 4,
            Self::Sve => 5,
        }
    }

    const fn bit(self) -> u32 {
        1u32 << (self.tag() - 1)
    }
}

/// Closed bitset of AArch64 CPU target features with ISA implication closure.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Hash)]
pub struct Aarch64FeatureSet(u32);

impl Aarch64FeatureSet {
    pub const EMPTY: Self = Self(0);
    /// Architectural AArch64 baseline (AdvSIMD / NEON is mandatory in ARMv8-A).
    pub const BASELINE_AARCH64: Self = Self::from_feature(Aarch64TargetFeature::Neon);
    /// Apple Silicon (`macos_arm64`) architectural baseline (ARMv8.4+ with DotProd, PMULL, SHA3).
    pub const BASELINE_MACOS_ARM64: Self = Self::from_slice(&[
        Aarch64TargetFeature::Neon,
        Aarch64TargetFeature::DotProd,
        Aarch64TargetFeature::Pmull,
        Aarch64TargetFeature::Sha3,
    ]);

    pub const fn from_feature(feature: Aarch64TargetFeature) -> Self {
        Self(feature.bit())
    }

    pub const fn from_slice(features: &[Aarch64TargetFeature]) -> Self {
        let mut bits = 0u32;
        let mut i = 0;
        while i < features.len() {
            bits |= features[i].bit();
            i += 1;
        }
        Self(bits)
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    pub const fn with(self, feature: Aarch64TargetFeature) -> Self {
        Self(self.0 | feature.bit())
    }

    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub const fn contains(self, feature: Aarch64TargetFeature) -> bool {
        (self.0 & feature.bit()) != 0
    }

    /// Expands this set with all features architecturally implied by its members.
    pub const fn with_implied(self) -> Self {
        let mut bits = self.0;
        if bits != 0 {
            bits |= Aarch64TargetFeature::Neon.bit();
        }
        Self(bits)
    }

    pub const fn satisfies(self, required: Self) -> bool {
        let have = self.with_implied().0;
        let need = required.with_implied().0;
        (need & !have) == 0
    }

    pub const fn missing_for(self, required: Self) -> Self {
        let have = self.with_implied().0;
        let need = required.with_implied().0;
        Self(need & !have)
    }

    pub fn iter(self) -> impl Iterator<Item = Aarch64TargetFeature> {
        Aarch64TargetFeature::ALL
            .into_iter()
            .filter(move |&f| self.contains(f))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Aarch64FeatureRequirement {
    profile: TargetProfile,
    features: Aarch64FeatureSet,
    identity: [u8; 32],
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
    let list: Vec<Aarch64TargetFeature> = features.iter().collect();
    digest.u64(list.len() as u64);
    for feature in list {
        digest.byte(feature.tag());
    }
    digest.finish()
}

#[cfg(test)]
mod tests {
    use super::{Aarch64FeatureRequirement, Aarch64FeatureSet, Aarch64TargetFeature};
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
