// AArch64 CPU target feature enum, wire tags, bitset, baselines, and ISA
// implication closure for `cpu_features`.

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum Aarch64TargetFeature {
    Neon,
    DotProd,
    Pmull,
    Sha3,
    Sve,
}

impl Aarch64TargetFeature {
    pub const fn source_case(self) -> &'static str {
        match self {
            Self::Neon => "Neon",
            Self::DotProd => "DotProd",
            Self::Pmull => "Pmull",
            Self::Sha3 => "Sha3",
            Self::Sve => "Sve",
        }
    }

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

    // 1-based wire tag so `tag() - 1` indexes the bit in `Aarch64FeatureSet(u32)`.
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
        let mut feature_bits = 0u32;
        let mut feature_index = 0;
        while feature_index < features.len() {
            feature_bits |= features[feature_index].bit();
            feature_index += 1;
        }
        Self(feature_bits)
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    pub const fn with(self, feature: Aarch64TargetFeature) -> Self {
        Self(self.0 | feature.bit())
    }

    pub const fn without(self, feature: Aarch64TargetFeature) -> Self {
        Self(self.0 & !feature.bit())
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
        // AdvSIMD/NEON is mandatory in ARMv8-A, so any non-empty AArch64
        // feature set implies NEON.
        if bits != 0 {
            bits |= Aarch64TargetFeature::Neon.bit();
        }
        Self(bits)
    }

    pub const fn satisfies(self, required: Self) -> bool {
        let available_feature_bits = self.with_implied().0;
        let required_feature_bits = required.with_implied().0;
        (required_feature_bits & !available_feature_bits) == 0
    }

    pub const fn missing_for(self, required: Self) -> Self {
        let available_feature_bits = self.with_implied().0;
        let required_feature_bits = required.with_implied().0;
        Self(required_feature_bits & !available_feature_bits)
    }

    pub fn iter(self) -> impl Iterator<Item = Aarch64TargetFeature> {
        Aarch64TargetFeature::ALL
            .into_iter()
            .filter(move |&feature| self.contains(feature))
    }
}
