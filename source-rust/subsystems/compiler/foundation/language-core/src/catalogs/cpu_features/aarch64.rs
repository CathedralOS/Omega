// AArch64 CPU target feature enum, wire tags, bitset, baselines, and ISA
// implication closure for `cpu_features`.

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum Aarch64TargetFeature {
    Neon,
    DotProd,
    Pmull,
    Sha3,
    Sve,
    Lse,
    Fp16,
    Rdm,
    Crc32,
    Aes,
    Sha2,
    I8mm,
    Cssc,
    Dit,
    Sb,
}

impl Aarch64TargetFeature {
    pub const fn source_case(self) -> &'static str {
        match self {
            Self::Neon => "Neon",
            Self::DotProd => "DotProd",
            Self::Pmull => "Pmull",
            Self::Sha3 => "Sha3",
            Self::Sve => "Sve",
            Self::Lse => "Lse",
            Self::Fp16 => "Fp16",
            Self::Rdm => "Rdm",
            Self::Crc32 => "Crc32",
            Self::Aes => "Aes",
            Self::Sha2 => "Sha2",
            Self::I8mm => "I8mm",
            Self::Cssc => "Cssc",
            Self::Dit => "Dit",
            Self::Sb => "Sb",
        }
    }

    pub const ALL: [Self; 15] = [
        Self::Neon,
        Self::DotProd,
        Self::Pmull,
        Self::Sha3,
        Self::Sve,
        Self::Lse,
        Self::Fp16,
        Self::Rdm,
        Self::Crc32,
        Self::Aes,
        Self::Sha2,
        Self::I8mm,
        Self::Cssc,
        Self::Dit,
        Self::Sb,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            Self::Neon => "neon",
            Self::DotProd => "dotprod",
            Self::Pmull => "pmull",
            Self::Sha3 => "sha3",
            Self::Sve => "sve",
            Self::Lse => "lse",
            Self::Fp16 => "fp16",
            Self::Rdm => "rdm",
            Self::Crc32 => "crc32",
            Self::Aes => "aes",
            Self::Sha2 => "sha2",
            Self::I8mm => "i8mm",
            Self::Cssc => "cssc",
            Self::Dit => "dit",
            Self::Sb => "sb",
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
            Self::Lse => 6,
            Self::Fp16 => 7,
            Self::Rdm => 8,
            Self::Crc32 => 9,
            Self::Aes => 10,
            Self::Sha2 => 11,
            Self::I8mm => 12,
            Self::Cssc => 13,
            Self::Dit => 14,
            Self::Sb => 15,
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
    /// Apple Silicon macOS starts at M1 (LLVM's apple-a14 model). Later
    /// M-series cores retain these extensions. I8MM and CSSC came later.
    pub const BASELINE_MACOS_ARM64: Self = Self::from_slice(&[
        Aarch64TargetFeature::Neon,
        Aarch64TargetFeature::DotProd,
        Aarch64TargetFeature::Pmull,
        Aarch64TargetFeature::Sha3,
        Aarch64TargetFeature::Lse,
        Aarch64TargetFeature::Fp16,
        Aarch64TargetFeature::Rdm,
        Aarch64TargetFeature::Crc32,
        Aarch64TargetFeature::Aes,
        Aarch64TargetFeature::Sha2,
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

    pub const fn raw_bits(self) -> u32 {
        self.0
    }

    pub const fn from_raw_bits(bits: u32) -> Self {
        let valid_mask = Self::from_slice(&Aarch64TargetFeature::ALL).0;
        Self(bits & valid_mask)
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

#[cfg(test)]
mod tests {
    use super::super::{CpuFeature, CpuFeatureArchitecture};
    use super::{Aarch64FeatureSet as Set, Aarch64TargetFeature as Feature};

    #[test]
    fn aarch64_tags_names_and_implications_round_trip() {
        let cases = [
            (Feature::Neon, "Neon", "neon"),
            (Feature::DotProd, "DotProd", "dotprod"),
            (Feature::Pmull, "Pmull", "pmull"),
            (Feature::Sha3, "Sha3", "sha3"),
            (Feature::Sve, "Sve", "sve"),
            (Feature::Lse, "Lse", "lse"),
            (Feature::Fp16, "Fp16", "fp16"),
            (Feature::Rdm, "Rdm", "rdm"),
            (Feature::Crc32, "Crc32", "crc32"),
            (Feature::Aes, "Aes", "aes"),
            (Feature::Sha2, "Sha2", "sha2"),
            (Feature::I8mm, "I8mm", "i8mm"),
            (Feature::Cssc, "Cssc", "cssc"),
            (Feature::Dit, "Dit", "dit"),
            (Feature::Sb, "Sb", "sb"),
        ];
        for (index, (feature, case, name)) in cases.into_iter().enumerate() {
            let tag = (index + 1) as u8;
            let cpu_feature = CpuFeature::Aarch64(feature);
            assert_eq!(Feature::ALL[index], feature);
            assert_eq!(feature.source_case(), case);
            assert_eq!(feature.name(), name);
            assert_eq!(cpu_feature.tags(), (1, tag));
            assert_eq!(CpuFeature::from_tags(1, tag), Some(cpu_feature));
            assert_eq!(
                CpuFeature::from_source_case(CpuFeatureArchitecture::Aarch64, case),
                Some(cpu_feature)
            );
            let singleton = Set::from_feature(feature);
            assert_eq!(singleton.0, 1 << index);
            assert_eq!(singleton.with_implied(), singleton.with(Feature::Neon));
        }
        assert_eq!(CpuFeature::from_tags(1, 0), None);
        assert_eq!(CpuFeature::from_tags(1, 16), None);
    }
}
