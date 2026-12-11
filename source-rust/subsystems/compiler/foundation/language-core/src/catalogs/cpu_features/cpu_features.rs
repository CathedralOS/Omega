//! CPU feature identities, architectural implications and instruction requirements.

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

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum CpuFeature {
    X86_64(X86TargetFeature),
    Aarch64(Aarch64TargetFeature),
}

impl CpuFeature {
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
        guaranteed: X86FeatureSet,
        disabled: X86FeatureSet,
    },
    Aarch64 {
        guaranteed: Aarch64FeatureSet,
        disabled: Aarch64FeatureSet,
    },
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
