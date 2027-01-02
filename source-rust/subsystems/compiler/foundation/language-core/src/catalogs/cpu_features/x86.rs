// x86-64 CPU target feature enum, wire-compatible tags, bitset, and ISA
// implication closure for `cpu_features`.

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum X86TargetFeature {
    Sse2,
    Sse3,
    Ssse3,
    Sse4_1,
    Sse4_2,
    Avx,
    Avx2,
    Fma3,
    Pclmulqdq,
    Avx512f,
    Avx512bw,
    Avx512dq,
    Avx512vl,
    F16c,
    AvxVnni,
    AesNi,
    ShaNi,
    CompareExchange16Bytes,
    Avx512Vnni,
    Bmi2,
    Bmi1,
    Lzcnt,
    Popcnt,
    Movbe,
    Adx,
    Avx512Vbmi,
    Avx512Vbmi2,
    Avx512Bitalg,
}

impl X86TargetFeature {
    pub const fn source_case(self) -> &'static str {
        match self {
            Self::Sse2 => "Sse2",
            Self::Sse3 => "Sse3",
            Self::Ssse3 => "Ssse3",
            Self::Sse4_1 => "Sse4_1",
            Self::Sse4_2 => "Sse4_2",
            Self::Avx => "Avx",
            Self::Avx2 => "Avx2",
            Self::Fma3 => "Fma",
            Self::Pclmulqdq => "Pclmulqdq",
            Self::Avx512f => "Avx512f",
            Self::Avx512bw => "Avx512bw",
            Self::Avx512dq => "Avx512dq",
            Self::Avx512vl => "Avx512vl",
            Self::F16c => "F16c",
            Self::AvxVnni => "AvxVnni",
            Self::AesNi => "AesNi",
            Self::ShaNi => "ShaNi",
            Self::CompareExchange16Bytes => "CompareExchange16Bytes",
            Self::Avx512Vnni => "Avx512Vnni",
            Self::Bmi1 => "Bmi1",
            Self::Bmi2 => "Bmi2",
            Self::Lzcnt => "Lzcnt",
            Self::Popcnt => "Popcnt",
            Self::Movbe => "Movbe",
            Self::Adx => "Adx",
            Self::Avx512Vbmi => "Avx512Vbmi",
            Self::Avx512Vbmi2 => "Avx512Vbmi2",
            Self::Avx512Bitalg => "Avx512Bitalg",
        }
    }

    pub const ALL: [Self; 28] = [
        Self::Sse2,
        Self::Sse3,
        Self::Ssse3,
        Self::Sse4_1,
        Self::Sse4_2,
        Self::Avx,
        Self::Avx2,
        Self::Fma3,
        Self::Pclmulqdq,
        Self::Avx512f,
        Self::Avx512bw,
        Self::Avx512dq,
        Self::Avx512vl,
        Self::F16c,
        Self::AvxVnni,
        Self::AesNi,
        Self::ShaNi,
        Self::CompareExchange16Bytes,
        Self::Avx512Vnni,
        Self::Bmi2,
        Self::Bmi1,
        Self::Lzcnt,
        Self::Popcnt,
        Self::Movbe,
        Self::Adx,
        Self::Avx512Vbmi,
        Self::Avx512Vbmi2,
        Self::Avx512Bitalg,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            Self::Sse2 => "sse2",
            Self::Sse3 => "sse3",
            Self::Ssse3 => "ssse3",
            Self::Sse4_1 => "sse4_1",
            Self::Sse4_2 => "sse4_2",
            Self::Avx => "avx",
            Self::Avx2 => "avx2",
            Self::Fma3 => "fma3",
            Self::Pclmulqdq => "pclmulqdq",
            Self::Avx512f => "avx512f",
            Self::Avx512bw => "avx512bw",
            Self::Avx512dq => "avx512dq",
            Self::Avx512vl => "avx512vl",
            Self::F16c => "f16c",
            Self::AvxVnni => "avx_vnni",
            Self::Avx512Vnni => "avx512_vnni",
            Self::AesNi => "aes_ni",
            Self::ShaNi => "sha_ni",
            Self::CompareExchange16Bytes => "cmpxchg16b",
            Self::Bmi1 => "bmi1",
            Self::Bmi2 => "bmi2",
            Self::Lzcnt => "lzcnt",
            Self::Popcnt => "popcnt",
            Self::Movbe => "movbe",
            Self::Adx => "adx",
            Self::Avx512Vbmi => "avx512_vbmi",
            Self::Avx512Vbmi2 => "avx512_vbmi2",
            Self::Avx512Bitalg => "avx512_bitalg",
        }
    }

    // @Volatile: preserves legacy scalar-FMA digest tags (`Avx = 1`, `Fma3 = 2`);
    // 1-based so `tag() - 1` indexes the bit in `X86FeatureSet(u32)`.
    pub const fn tag(self) -> u8 {
        match self {
            Self::Avx => 1,
            Self::Fma3 => 2,
            Self::Sse2 => 3,
            Self::Sse3 => 4,
            Self::Ssse3 => 5,
            Self::Sse4_1 => 6,
            Self::Sse4_2 => 7,
            Self::Avx2 => 8,
            Self::Pclmulqdq => 9,
            Self::Avx512f => 10,
            Self::Avx512bw => 11,
            Self::Avx512dq => 12,
            Self::Avx512vl => 13,
            Self::F16c => 14,
            Self::AvxVnni => 15,
            Self::AesNi => 16,
            Self::ShaNi => 17,
            Self::CompareExchange16Bytes => 18,
            Self::Avx512Vnni => 19,
            Self::Bmi1 => 21,
            Self::Bmi2 => 20,
            Self::Lzcnt => 22,
            Self::Popcnt => 23,
            Self::Movbe => 24,
            Self::Adx => 25,
            Self::Avx512Vbmi => 26,
            Self::Avx512Vbmi2 => 27,
            Self::Avx512Bitalg => 28,
        }
    }

    const fn bit(self) -> u32 {
        1u32 << (self.tag() - 1)
    }
}

/// Closed bitset of x86-64 CPU target features with ISA implication closure.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Hash)]
pub struct X86FeatureSet(u32);

impl X86FeatureSet {
    pub const EMPTY: Self = Self(0);
    /// Architectural x86-64 baseline (SSE2 is mandatory in 64-bit mode).
    pub const BASELINE_X86_64: Self = Self::from_feature(X86TargetFeature::Sse2);

    pub const fn from_feature(feature: X86TargetFeature) -> Self {
        Self(feature.bit())
    }

    pub const fn from_slice(features: &[X86TargetFeature]) -> Self {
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

    pub const fn with(self, feature: X86TargetFeature) -> Self {
        Self(self.0 | feature.bit())
    }

    pub const fn without(self, feature: X86TargetFeature) -> Self {
        Self(self.0 & !feature.bit())
    }

    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub const fn contains(self, feature: X86TargetFeature) -> bool {
        (self.0 & feature.bit()) != 0
    }

    pub const fn raw_bits(self) -> u32 {
        self.0
    }

    pub const fn from_raw_bits(bits: u32) -> Self {
        let valid_mask = Self::from_slice(&X86TargetFeature::ALL).0;
        Self(bits & valid_mask)
    }

    /// Expands this set with all features architecturally implied by its members.
    pub const fn with_implied(self) -> Self {
        // Ordered strictly top-down from AVX-512 extensions to SSE2 so a single
        // pass computes the full transitive closure without a fixed-point loop.
        let mut bits = self.0;
        if (bits
            & (X86TargetFeature::Avx512Vbmi.bit()
                | X86TargetFeature::Avx512Vbmi2.bit()
                | X86TargetFeature::Avx512Bitalg.bit()))
            != 0
        {
            bits |= X86TargetFeature::Avx512bw.bit();
        }
        if (bits
            & (X86TargetFeature::Avx512bw.bit()
                | X86TargetFeature::Avx512dq.bit()
                | X86TargetFeature::Avx512Vnni.bit()
                | X86TargetFeature::Avx512vl.bit()))
            != 0
        {
            bits |= X86TargetFeature::Avx512f.bit();
        }
        if (bits & X86TargetFeature::AvxVnni.bit()) != 0 {
            bits |= X86TargetFeature::Avx2.bit();
        }
        if (bits & X86TargetFeature::Avx512f.bit()) != 0 {
            bits |= X86TargetFeature::Avx2.bit() | X86TargetFeature::Fma3.bit();
        }
        if (bits
            & (X86TargetFeature::Avx2.bit()
                | X86TargetFeature::Fma3.bit()
                | X86TargetFeature::F16c.bit()))
            != 0
        {
            bits |= X86TargetFeature::Avx.bit();
        }
        if (bits & X86TargetFeature::Avx.bit()) != 0 {
            bits |= X86TargetFeature::Sse4_2.bit();
        }
        if (bits & X86TargetFeature::Sse4_2.bit()) != 0 {
            bits |= X86TargetFeature::Sse4_1.bit() | X86TargetFeature::Popcnt.bit();
        }
        if (bits & X86TargetFeature::Sse4_1.bit()) != 0 {
            bits |= X86TargetFeature::Ssse3.bit();
        }
        if (bits & X86TargetFeature::Ssse3.bit()) != 0 {
            bits |= X86TargetFeature::Sse3.bit();
        }
        if (bits & (X86TargetFeature::Sse3.bit() | X86TargetFeature::Pclmulqdq.bit())) != 0 {
            bits |= X86TargetFeature::Sse2.bit();
        }
        Self(bits)
    }

    /// Returns true if this feature set (after implication closure) covers every
    /// feature required by `required`.
    pub const fn satisfies(self, required: Self) -> bool {
        let available_feature_bits = self.with_implied().0;
        let required_feature_bits = required.with_implied().0;
        (required_feature_bits & !available_feature_bits) == 0
    }

    /// Returns the required features not satisfied by this set.
    pub const fn missing_for(self, required: Self) -> Self {
        let available_feature_bits = self.with_implied().0;
        let required_feature_bits = required.with_implied().0;
        Self(required_feature_bits & !available_feature_bits)
    }

    pub fn iter(self) -> impl Iterator<Item = X86TargetFeature> {
        X86TargetFeature::ALL
            .into_iter()
            .filter(move |&feature| self.contains(feature))
    }
}

#[cfg(test)]
mod tests {
    use super::{X86FeatureSet, X86TargetFeature::*};
    use crate::cpu_features::{CpuFeature, CpuFeatureArchitecture};

    #[test]
    fn scalar_and_avx512_extensions_round_trip_through_source_and_wire() {
        for (feature, tag, source, name) in [
            (Lzcnt, 22, "Lzcnt", "lzcnt"),
            (Popcnt, 23, "Popcnt", "popcnt"),
            (Movbe, 24, "Movbe", "movbe"),
            (Adx, 25, "Adx", "adx"),
            (Avx512Vbmi, 26, "Avx512Vbmi", "avx512_vbmi"),
            (Avx512Vbmi2, 27, "Avx512Vbmi2", "avx512_vbmi2"),
            (Avx512Bitalg, 28, "Avx512Bitalg", "avx512_bitalg"),
        ] {
            let wrapped = CpuFeature::X86_64(feature);
            assert_eq!(wrapped.tags(), (0, tag));
            assert_eq!(CpuFeature::from_tags(0, tag), Some(wrapped));
            assert_eq!(feature.source_case(), source);
            assert_eq!(
                CpuFeature::from_source_case(CpuFeatureArchitecture::X86_64, source),
                Some(wrapped)
            );
            assert_eq!(wrapped.name(), name);
            assert_eq!(X86FeatureSet::from_feature(feature).0, 1 << (tag - 1));
        }
        assert_eq!(CpuFeature::from_tags(0, 29), None);
    }

    #[test]
    fn scalar_claims_are_independent_and_byte_extensions_require_avx512bw() {
        for feature in [Lzcnt, Popcnt, Movbe, Adx, Bmi1] {
            let set = X86FeatureSet::from_feature(feature);
            assert_eq!(set.with_implied(), set);
        }
        let sse42 = X86FeatureSet::from_feature(Sse4_2).with_implied();
        assert!(sse42.contains(Popcnt));
        assert!(
            !X86FeatureSet::from_feature(Sse4_1)
                .with_implied()
                .contains(Popcnt)
        );
        assert!(
            !X86FeatureSet::from_feature(Avx2)
                .with_implied()
                .contains(Lzcnt)
        );
        let byte_word = X86FeatureSet::from_feature(Avx512bw).with_implied();
        assert!(
            byte_word.contains(Avx512f) && byte_word.contains(Avx) && byte_word.contains(Popcnt)
        );
        for feature in [Avx512Vbmi, Avx512Vbmi2, Avx512Bitalg] {
            assert_eq!(
                X86FeatureSet::from_feature(feature).with_implied(),
                byte_word.with(feature)
            );
            assert!(!byte_word.contains(feature));
        }
    }
}
