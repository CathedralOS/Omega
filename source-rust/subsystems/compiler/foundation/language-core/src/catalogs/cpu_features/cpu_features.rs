// We define architecture-dispatched CPU feature identities (`CpuFeature`),
// runtime feature observations (`CpuFeatureSet`), and target policy resolution
// (`TargetCpuFeaturePolicies` -> `CpuFeaturePolicy`). Wire tags pair an
// architecture discriminant (`0` = x86-64, `1` = AArch64) with each ISA's
// per-feature tag. Policy resolution checks `guaranteed` directly, while
// `disabled` is checked across the queried feature's architectural implication
// closure so disabling a prerequisite (for example AVX) disables every feature
// that implies it (such as AVX2 or FMA3).

// Scope boundary: this module owns feature identities, bitsets, implication
// closures, policies, and SIMD primitive feature requirements (`simd.rs`).
// Runtime CPUID/sysctl probing and target instruction selection live in runtime
// and backend crates.

// Provenance: per-ISA feature sets live in `x86.rs` and `aarch64.rs`, and the
// exhaustive SIMD primitive feature contract lives in `simd.rs`.

mod aarch64;
mod simd;
mod x86;

pub use aarch64::{Aarch64FeatureSet, Aarch64TargetFeature};
pub use simd::{SimdTargetFeatureRequirement, packed_primitive_features};
pub use x86::{X86FeatureSet, X86TargetFeature};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CpuFeatureArchitecture {
    X86_64,
    Aarch64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum CpuFeature {
    X86_64(X86TargetFeature),
    Aarch64(Aarch64TargetFeature),
}

impl CpuFeature {
    pub const fn tags(self) -> (u8, u8) {
        match self {
            Self::X86_64(feature) => (0, feature.tag()),
            Self::Aarch64(feature) => (1, feature.tag()),
        }
    }

    pub fn from_tags(architecture: u8, tag: u8) -> Option<Self> {
        match architecture {
            0 => X86TargetFeature::ALL
                .into_iter()
                .find(|feature| feature.tag() == tag)
                .map(Self::X86_64),
            1 => Aarch64TargetFeature::ALL
                .into_iter()
                .find(|feature| feature.tag() == tag)
                .map(Self::Aarch64),
            _ => None,
        }
    }

    pub fn implied(self) -> impl Iterator<Item = Self> {
        let (x86, arm) = match self {
            Self::X86_64(feature) => (
                X86FeatureSet::from_feature(feature).with_implied(),
                Aarch64FeatureSet::EMPTY,
            ),
            Self::Aarch64(feature) => (
                X86FeatureSet::EMPTY,
                Aarch64FeatureSet::from_feature(feature).with_implied(),
            ),
        };
        x86.iter()
            .map(Self::X86_64)
            .chain(arm.iter().map(Self::Aarch64))
    }

    pub const fn architecture(self) -> CpuFeatureArchitecture {
        match self {
            Self::X86_64(_) => CpuFeatureArchitecture::X86_64,
            Self::Aarch64(_) => CpuFeatureArchitecture::Aarch64,
        }
    }

    pub fn from_source_case(architecture: CpuFeatureArchitecture, name: &str) -> Option<Self> {
        match architecture {
            CpuFeatureArchitecture::X86_64 => X86TargetFeature::ALL
                .into_iter()
                .find(|feature| feature.source_case() == name)
                .map(Self::X86_64),
            CpuFeatureArchitecture::Aarch64 => Aarch64TargetFeature::ALL
                .into_iter()
                .find(|feature| feature.source_case() == name)
                .map(Self::Aarch64),
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::X86_64(feature) => feature.name(),
            Self::Aarch64(feature) => feature.name(),
        }
    }
}

/// The feature observations supplied for one architecture at execution time.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CpuFeatureSet {
    X86_64(X86FeatureSet),
    Aarch64(Aarch64FeatureSet),
}

impl CpuFeatureSet {
    pub const fn architecture(self) -> CpuFeatureArchitecture {
        match self {
            Self::X86_64(_) => CpuFeatureArchitecture::X86_64,
            Self::Aarch64(_) => CpuFeatureArchitecture::Aarch64,
        }
    }

    pub const fn supports(self, feature: CpuFeature) -> Option<bool> {
        match (self, feature) {
            (Self::X86_64(features), CpuFeature::X86_64(feature)) => {
                Some(features.with_implied().contains(feature))
            }
            (Self::Aarch64(features), CpuFeature::Aarch64(feature)) => {
                Some(features.with_implied().contains(feature))
            }
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum CpuFeaturePolicy {
    Runtime,
    Guaranteed,
    Disabled,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetCpuFeaturePolicies {
    X86_64 {
        guaranteed: X86FeatureSet, // Assumed present at compile time; takes precedence over `disabled`.
        disabled: X86FeatureSet, // Forbidden at compile/run time, including features that imply it.
    },
    Aarch64 {
        guaranteed: Aarch64FeatureSet, // Assumed present at compile time; takes precedence over `disabled`.
        disabled: Aarch64FeatureSet, // Forbidden at compile/run time, including features that imply it.
    },
    /// Concrete target architecture with no x86-64 or AArch64 CPU features (e.g. Alpha, Wasm).
    None,
}

impl TargetCpuFeaturePolicies {
    /// Resolve a query against this policy row and the selected runtime feature set.
    /// A Runtime query with no matching observation remains unresolved.
    pub fn supports(self, feature: CpuFeature, runtime: Option<CpuFeatureSet>) -> Option<bool> {
        match self.policy(feature)? {
            CpuFeaturePolicy::Guaranteed => Some(true),
            CpuFeaturePolicy::Disabled => Some(false),
            CpuFeaturePolicy::Runtime => runtime?.supports(feature),
        }
    }

    pub fn policy(self, feature: CpuFeature) -> Option<CpuFeaturePolicy> {
        let (is_guaranteed, is_disabled) = match (self, feature) {
            (
                Self::X86_64 {
                    guaranteed,
                    disabled,
                },
                CpuFeature::X86_64(feature),
            ) => (
                guaranteed.contains(feature),
                X86FeatureSet::from_feature(feature)
                    .with_implied()
                    .iter()
                    .any(|required| disabled.contains(required)),
            ),
            (
                Self::Aarch64 {
                    guaranteed,
                    disabled,
                },
                CpuFeature::Aarch64(feature),
            ) => (
                guaranteed.contains(feature),
                Aarch64FeatureSet::from_feature(feature)
                    .with_implied()
                    .iter()
                    .any(|required| disabled.contains(required)),
            ),
            _ => return None,
        };
        Some(if is_guaranteed {
            CpuFeaturePolicy::Guaranteed
        } else if is_disabled {
            CpuFeaturePolicy::Disabled
        } else {
            CpuFeaturePolicy::Runtime
        })
    }
}
